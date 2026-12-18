/**
 * @file   tm.cpp
 * @author [...]
 *
 * @section LICENSE
 *
 * [...]
 *
 * @section DESCRIPTION
 *
 * Implementation of your own transaction manager.
 * You can completely rewrite this file (and create more files) as you wish.
 * Only the interface (i.e. exported symbols and semantic) must be preserved.
 **/

// Requested features
#define _GNU_SOURCE
#define _POSIX_C_SOURCE 200809L
#ifdef __STDC_NO_ATOMICS__
#error Current C11 compiler does not support atomic operations
#endif

// External headers

// Internal headers
#include <tm.hpp>

#include "macros.h"
#include <atomic>
#include <cstdlib>
#include <vector>
#include <mutex>
#include <unordered_map>
#include <cstring>
#include <algorithm>
#include <new>
#include <sys/mman.h>

const size_t NUM_STRIPES = 1 << 20;
const size_t MAX_LINEAR_SEARCH = 32;

struct Stripe
{
    std::atomic<uint64_t> write_status{0};

    Stripe()
    {
    }

    uint64_t write_version()
    {
        return write_status.load() >> 1;
    }

    uint64_t is_locked()
    {
        return write_status.load() & 1;
    }

    bool try_lock()
    {
        uint64_t value = write_status.load();

        if (value & 1)
            return false;

        return write_status.compare_exchange_strong(value, value | 1);
    }

    void release_lock(uint64_t wv)
    {
        write_status.store(wv << 1, std::memory_order_release);
    }

    void release_lock()
    {
        write_status.fetch_and(-2);
    }

    bool read(uint64_t target, uint64_t source, size_t align, uint64_t rv)
    {
        uint64_t lock_value = write_status.load();
        if (lock_value & 1 || (lock_value >> 1) > rv)
            return false;

        memcpy((void *)target, (void *)source, align);
        std::atomic_thread_fence(std::memory_order_acquire);
        return write_status.load() == lock_value;
    }
};

struct DirtyWord
{
    uint64_t address;
    Stripe *stripe;
};

struct alignas(64) Transaction
{
    std::atomic<uint64_t> active{UINT64_MAX};
    Transaction *next = nullptr;
    uint64_t rv;
    bool is_ro;
    std::vector<Stripe *> read_memory;
    std::vector<DirtyWord> dirty_memory;
    std::vector<char> dirty_values;
    std::unordered_map<uint64_t, size_t> dirty_index;
    std::vector<Stripe *> locked_stripes;
    std::vector<std::pair<void *, size_t>> new_segments;
    std::vector<void *> freed_segments;

    bool try_start()
    {
        uint64_t expected = UINT64_MAX;
        return active.load() == UINT64_MAX && active.compare_exchange_strong(expected, 0);
    }

    char *find_dirty(uint64_t address, size_t align)
    {
        if (dirty_memory.size() <= MAX_LINEAR_SEARCH)
        {
            for (size_t i = 0; i < dirty_memory.size(); i++)
                if (dirty_memory[i].address == address)
                    return &dirty_values[i * align];
            return nullptr;
        }

        auto it = dirty_index.find(address);
        if (it == dirty_index.end())
            return nullptr;
        return &dirty_values[it->second * align];
    }

    void add_dirty(uint64_t address, Stripe *stripe, const char *source, size_t align)
    {
        dirty_memory.push_back({address, stripe});
        dirty_values.insert(dirty_values.end(), source, source + align);

        if (dirty_memory.size() == MAX_LINEAR_SEARCH + 1)
        {
            for (size_t i = 0; i < dirty_memory.size(); i++)
                dirty_index[dirty_memory[i].address] = i;
        }
        else if (dirty_memory.size() > MAX_LINEAR_SEARCH)
            dirty_index[address] = dirty_memory.size() - 1;
    }

    void finish()
    {
        read_memory.clear();
        dirty_memory.clear();
        dirty_values.clear();
        if (!dirty_index.empty())
            dirty_index.clear();
        locked_stripes.clear();
        new_segments.clear();
        freed_segments.clear();
        active.store(UINT64_MAX, std::memory_order_release);
    }

    void abort()
    {
        for (auto &segment : new_segments)
            free(segment.first);
        finish();
    }
};

struct Region
{
    size_t align;
    size_t align_log;
    size_t _size;
    void *_start;
    Stripe *stripes;
    std::atomic<Transaction *> transactions{nullptr};

    alignas(64) std::atomic<uint64_t> clock{0};

    alignas(64) std::mutex segments_lock;
    std::unordered_map<void *, size_t> segments;
    std::vector<std::pair<uint64_t, void *>> memory_to_free;

    Region(size_t size, size_t align)
    {
        this->align = align;
        this->align_log = __builtin_ctzll(align);
        this->_size = size;
        this->_start = allocate_segment(size);
        if (_start == nullptr)
            throw std::bad_alloc();

        void *mem = mmap(nullptr, NUM_STRIPES * sizeof(Stripe), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (mem == MAP_FAILED)
        {
            free(_start);
            throw std::bad_alloc();
        }
        this->stripes = static_cast<Stripe *>(mem);
    }

    ~Region()
    {
        Transaction *transaction = transactions.load();
        while (transaction != nullptr)
        {
            Transaction *next = transaction->next;
            delete transaction;
            transaction = next;
        }

        for (auto &segment : segments)
            free(segment.first);
        for (auto &entry : memory_to_free)
            free(entry.second);
        free(_start);
        munmap(stripes, NUM_STRIPES * sizeof(Stripe));
    }

    uint64_t increment_clock()
    {
        return clock.fetch_add(1) + 1;
    }

    uint64_t get_clock()
    {
        return clock.load();
    }

    Transaction *get_transaction()
    {
        Transaction *transaction = transactions.load();
        while (transaction != nullptr && !transaction->try_start())
            transaction = transaction->next;

        if (transaction == nullptr)
        {
            transaction = new Transaction();
            transaction->active.store(0);
            transaction->next = transactions.load();
            while (!transactions.compare_exchange_weak(transaction->next, transaction))
                ;
        }

        return transaction;
    }

    Stripe *get_stripe(uint64_t address)
    {
        return &stripes[((address >> align_log) + (address >> 26) * 0x9E377) & (NUM_STRIPES - 1)];
    }

    void *allocate_segment(size_t size)
    {
        void *segment = aligned_alloc(align, size);
        if (segment != nullptr)
            memset(segment, 0, size);
        return segment;
    }

    void add_segment_stripes(void *segment, std::vector<Stripe *> &locked_stripes)
    {
        size_t size = 0;
        {
            std::lock_guard<std::mutex> lock(segments_lock);

            auto it = segments.find(segment);
            if (it != segments.end())
                size = it->second;
        }

        if (size >> align_log >= NUM_STRIPES)
        {
            for (size_t i = 0; i < NUM_STRIPES; i++)
                locked_stripes.push_back(&stripes[i]);
            return;
        }

        uint64_t address = reinterpret_cast<uint64_t>(segment);
        for (size_t offset = 0; offset < size; offset += align)
            locked_stripes.push_back(get_stripe(address + offset));
    }

    void update_segments(Transaction *transaction, uint64_t wv)
    {
        std::lock_guard<std::mutex> lock(segments_lock);

        for (auto &segment : transaction->new_segments)
            segments.insert(segment);

        for (auto segment : transaction->freed_segments)
            if (segments.erase(segment) > 0)
                memory_to_free.push_back({wv, segment});
    }

    void free_segments()
    {
        std::vector<void *> to_free;
        {
            std::lock_guard<std::mutex> lock(segments_lock);

            uint64_t oldest = UINT64_MAX;
            for (Transaction *transaction = transactions.load(); transaction != nullptr; transaction = transaction->next)
                oldest = std::min(oldest, transaction->active.load());

            for (size_t i = 0; i < memory_to_free.size();)
            {
                if (memory_to_free[i].first > oldest)
                {
                    i++;
                    continue;
                }
                to_free.push_back(memory_to_free[i].second);
                memory_to_free[i] = memory_to_free.back();
                memory_to_free.pop_back();
            }
        }

        for (auto segment : to_free)
            free(segment);
    }
};

/** Create (i.e. allocate + init) a new shared memory region, with one first non-free-able allocated segment of the requested size and alignment.
 * @param size  Size of the first shared segment of memory to allocate (in bytes), must be a positive multiple of the alignment
 * @param align Alignment (in bytes, must be a power of 2) that the shared memory region must support
 * @return Opaque shared memory region handle, 'invalid_shared' on failure
 **/
shared_t
tm_create(size_t size, size_t align) noexcept
{
    try
    {
        return new Region(size, align);
    }
    catch (...)
    {
        return invalid_shared;
    }
}

/** Destroy (i.e. clean-up + free) a given shared memory region.
 * @param shared Shared memory region to destroy, with no running transaction
 **/
void tm_destroy(shared_t shared) noexcept
{
    delete static_cast<Region *>(shared);
}

/** [thread-safe] Return the start address of the first allocated segment in the shared memory region.
 * @param shared Shared memory region to query
 * @return Start address of the first allocated segment
 **/
void *tm_start(shared_t shared) noexcept
{
    return static_cast<Region *>(shared)->_start;
}

/** [thread-safe] Return the size (in bytes) of the first allocated segment of the shared memory region.
 * @param shared Shared memory region to query
 * @return First allocated segment size
 **/
size_t tm_size(shared_t shared) noexcept
{
    return static_cast<Region *>(shared)->_size;
}

/** [thread-safe] Return the alignment (in bytes) of the memory accesses on the given shared memory region.
 * @param shared Shared memory region to query
 * @return Alignment used globally
 **/
size_t tm_align(shared_t shared) noexcept
{
    return static_cast<Region *>(shared)->align;
}

/** [thread-safe] Begin a new transaction on the given shared memory region.
 * @param shared Shared memory region to start a transaction on
 * @param is_ro  Whether the transaction is read-only
 * @return Opaque transaction ID, 'invalid_tx' on failure
 **/
tx_t tm_begin(shared_t shared, bool is_ro) noexcept
{
    Region *region = static_cast<Region *>(shared);

    try
    {
        Transaction *transaction = region->get_transaction();
        transaction->is_ro = is_ro;
        transaction->rv = region->get_clock();
        transaction->active.store(transaction->rv, std::memory_order_release);
        return reinterpret_cast<tx_t>(transaction);
    }
    catch (...)
    {
        return invalid_tx;
    }
}

static void unlock_stripes(std::vector<Stripe *> &locked_stripes, size_t num_locked)
{
    for (size_t i = 0; i < num_locked; i++)
        locked_stripes[i]->release_lock();
}

/** [thread-safe] End the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to end
 * @return Whether the whole transaction committed
 **/
bool tm_end(shared_t shared, tx_t tx) noexcept
{
    Region *region = static_cast<Region *>(shared);
    Transaction *transaction = reinterpret_cast<Transaction *>(tx);

    if (transaction->dirty_memory.empty() && transaction->freed_segments.empty() && transaction->new_segments.empty())
    {
        transaction->finish();
        return true;
    }

    std::vector<Stripe *> &locked_stripes = transaction->locked_stripes;
    for (auto &dirty_word : transaction->dirty_memory)
        locked_stripes.push_back(dirty_word.stripe);
    for (auto segment : transaction->freed_segments)
        region->add_segment_stripes(segment, locked_stripes);
    std::sort(locked_stripes.begin(), locked_stripes.end());
    locked_stripes.erase(std::unique(locked_stripes.begin(), locked_stripes.end()), locked_stripes.end());

    for (size_t index = 0; index < locked_stripes.size(); index++)
    {
        bool locked = false;
        for (int i = 0; i < 100; i++)
        {
            if ((locked = locked_stripes[index]->try_lock()))
                break;
        }
        if (!locked)
        {
            unlock_stripes(locked_stripes, index);
            transaction->abort();
            return false;
        }
        if (locked_stripes[index]->write_version() > transaction->rv)
        {
            unlock_stripes(locked_stripes, index + 1);
            transaction->abort();
            return false;
        }
    }

    uint64_t wv = region->increment_clock();

    if (wv != transaction->rv + 1)
    {
        for (auto stripe : transaction->read_memory)
        {
            uint64_t lock_value = stripe->write_status.load();

            if (lock_value >> 1 > transaction->rv || (lock_value & 1 && !std::binary_search(locked_stripes.begin(), locked_stripes.end(), stripe)))
            {
                unlock_stripes(locked_stripes, locked_stripes.size());
                transaction->abort();
                return false;
            }
        }
    }

    size_t align = region->align;
    for (size_t i = 0; i < transaction->dirty_memory.size(); i++)
        memcpy((void *)transaction->dirty_memory[i].address, &transaction->dirty_values[i * align], align);

    bool has_freed = !transaction->freed_segments.empty();
    if (has_freed || !transaction->new_segments.empty())
        region->update_segments(transaction, wv);

    for (auto stripe : locked_stripes)
        stripe->release_lock(wv);

    transaction->finish();

    if (has_freed)
        region->free_segments();

    return true;
}

bool read_words(Region *region, Transaction *transaction, uint64_t source_position, size_t size, uint64_t target_position)
{
    size_t align = region->align;
    for (size_t offset = 0; offset < size; offset += align)
    {
        if (!transaction->dirty_memory.empty())
        {
            char *dirty_value = transaction->find_dirty(source_position + offset, align);
            if (dirty_value != nullptr)
            {
                memcpy((void *)(target_position + offset), dirty_value, align);
                continue;
            }
        }

        Stripe *current_stripe = region->get_stripe(source_position + offset);
        if (!current_stripe->read(target_position + offset, source_position + offset, align, transaction->rv))
        {
            transaction->abort();
            return false;
        }
        if (!transaction->is_ro)
            transaction->read_memory.push_back(current_stripe);
    }
    return true;
}

/** [thread-safe] Read operation in the given transaction, source in the shared region and target in a private region.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param source Source start address (in the shared region)
 * @param size   Length to copy (in bytes), must be a positive multiple of the alignment
 * @param target Target start address (in a private region)
 * @return Whether the whole transaction can continue
 **/
bool tm_read(shared_t shared, tx_t tx, void const *source, size_t size, void *target) noexcept
{
    Region *region = static_cast<Region *>(shared);
    Transaction *transaction = reinterpret_cast<Transaction *>(tx);

    uint64_t source_position = reinterpret_cast<uint64_t>(source);
    uint64_t target_position = reinterpret_cast<uint64_t>(target);

    if (!transaction->is_ro || region->align != 8)
        return read_words(region, transaction, source_position, size, target_position);

    for (size_t offset = 0; offset < size; offset += 8)
    {
        Stripe *current_stripe = region->get_stripe(source_position + offset);
        if (!current_stripe->read(target_position + offset, source_position + offset, 8, transaction->rv))
        {
            transaction->abort();
            return false;
        }
    }
    return true;
}

/** [thread-safe] Write operation in the given transaction, source in a private region and target in the shared region.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param source Source start address (in a private region)
 * @param size   Length to copy (in bytes), must be a positive multiple of the alignment
 * @param target Target start address (in the shared region)
 * @return Whether the whole transaction can continue
 **/
bool tm_write(shared_t shared, tx_t tx, void const *source, size_t size, void *target) noexcept
{
    Region *region = static_cast<Region *>(shared);
    Transaction *transaction = reinterpret_cast<Transaction *>(tx);

    uint64_t source_position = reinterpret_cast<uint64_t>(source);
    uint64_t target_position = reinterpret_cast<uint64_t>(target);
    size_t align = region->align;
    try
    {
        for (size_t offset = 0; offset < size; offset += align)
        {
            uint64_t address = target_position + offset;
            char *dirty_value = transaction->find_dirty(address, align);

            if (dirty_value != nullptr)
                memcpy(dirty_value, (void *)(source_position + offset), align);
            else
                transaction->add_dirty(address, region->get_stripe(address), (const char *)(source_position + offset), align);
        }
    }
    catch (const std::bad_alloc &)
    {
        transaction->abort();
        return false;
    }

    return true;
}

/** [thread-safe] Memory allocation in the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param size   Allocation requested size (in bytes), must be a positive multiple of the alignment
 * @param target Pointer in private memory receiving the address of the first byte of the newly allocated, aligned segment
 * @return Whether the whole transaction can continue (success/nomem), or not (abort_alloc)
 **/
Alloc tm_alloc(shared_t shared, tx_t tx, size_t size, void **(target)) noexcept
{
    Region *region = static_cast<Region *>(shared);
    Transaction *transaction = reinterpret_cast<Transaction *>(tx);

    void *segment = region->allocate_segment(size);
    if (segment == nullptr)
        return Alloc::nomem;

    transaction->new_segments.push_back({segment, size});
    *target = segment;
    return Alloc::success;
}

/** [thread-safe] Memory freeing in the given transaction.
 * @param shared Shared memory region associated with the transaction
 * @param tx     Transaction to use
 * @param target Address of the first byte of the previously allocated segment to deallocate
 * @return Whether the whole transaction can continue
 **/
bool tm_free(shared_t unused(shared), tx_t tx, void *target) noexcept
{
    Transaction *transaction = reinterpret_cast<Transaction *>(tx);

    transaction->freed_segments.push_back(target);
    return true;
}
