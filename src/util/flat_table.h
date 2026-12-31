/*
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <cstddef>
#include <cstdint>
#include "util/alloc.h"

namespace lean {
/* Open-addressed hash table with linear probing. We never remove entries. `std::unordered_map` allocates
   a node per entry, and uses a division to select the bucket.

   `S` is the type of the slots. It must be trivially copyable, and all bits are zero in empty slots.
   It provides `bool empty()` and `uint64_t hash()`. The most significant bits of the hash code select
   the slot. The first insertion allocates `2^log_initial` slots. */
template<typename S, unsigned log_initial>
class flat_table {
    S *      m_slots = nullptr;
    size_t   m_mask  = 0;
    unsigned m_shift = 0; // 64 - log2(m_mask + 1)
    size_t   m_size  = 0;

    __attribute__((noinline))
    void grow() {
        S * old = m_slots;
        size_t old_cap = old ? m_mask + 1 : 0;
        size_t cap = old ? 4 * old_cap : size_t(1) << log_initial;
        m_slots = static_cast<S *>(calloc_table(cap, sizeof(S)));
        m_mask  = cap - 1;
        m_shift = old ? m_shift - 2 : 64 - log_initial;
        for (size_t i = 0; i < old_cap; i++)
            if (!old[i].empty())
                *probe(old[i].hash(), [](S const &) { return false; }) = old[i];
        if (old) free_table(old, old_cap, sizeof(S));
    }
    template<typename Eq>
    S * probe(uint64_t h, Eq const & eq) const {
        size_t i = static_cast<size_t>(h >> m_shift);
        while (!m_slots[i].empty() && !eq(m_slots[i]))
            i = (i + 1) & m_mask;
        return m_slots + i;
    }
public:
    flat_table() {}
    flat_table(flat_table const &) = delete;
    flat_table & operator=(flat_table const &) = delete;
    ~flat_table() { if (m_slots) free_table(m_slots, (m_mask + 1), sizeof(S)); }
    /* The entry with hash code `h` that satisfies `eq`, or `nullptr`. It is valid until the next insertion. */
    template<typename Eq>
    S const * find(uint64_t h, Eq const & eq) const {
        if (!m_slots) return nullptr;
        S const * s = probe(h, eq);
        return s->empty() ? nullptr : s;
    }
    /* Insert `s`. The table must not contain an equivalent entry. */
    void insert_new(S const & s) {
        if (2 * (m_size + 1) > m_mask + 1) grow();
        *probe(s.hash(), [](S const &) { return false; }) = s;
        m_size++;
    }
    template<typename F>
    void for_each(F const & f) const {
        if (!m_slots) return;
        for (size_t i = 0; i <= m_mask; i++)
            if (!m_slots[i].empty()) f(m_slots[i]);
    }
};
}
