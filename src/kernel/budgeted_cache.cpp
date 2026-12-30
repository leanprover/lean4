/*
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <utility>
#include "kernel/budgeted_cache.h"

namespace lean {
void budgeted_cache::grow() {
    decltype(m_slots) slots(m_slots.empty() ? 16 : 2 * m_slots.size());
    size_t mask = slots.size() - 1;
    for (auto & s : m_slots) {
        if (!s) continue;
        size_t i = hash(s.m_key) & mask;
        while (slots[i])
            i = (i + 1) & mask;
        slots[i] = std::move(s);
    }
    m_slots.swap(slots);
    m_mask = mask;
}

size_t budgeted_cache::probe(unsigned h) const {
    size_t i = h & m_mask;
    while (m_slots[i] && hash(m_slots[i].m_key) != h)
        i = (i + 1) & m_mask;
    return i;
}

expr const * budgeted_cache::find(expr const & key) {
    if (m_slots.empty()) return nullptr;
    auto const & s = m_slots[probe(hash(key))];
    if (!s) return nullptr;
    if (is_eqp(key, s.m_key)) return &s.m_value;
    bool backing_off = m_backoff > 0;
    if (backing_off) m_backoff--;
    auto r = is_equal_budgeted(key, s.m_key, backing_off ? backoff_budget : comparison_budget);
    if (r == budgeted_eq_result::Exhausted && !backing_off) m_backoff = backoff;
    return r == budgeted_eq_result::True ? &s.m_value : nullptr;
}

void budgeted_cache::insert(expr const & key, expr const & value) {
    if (2 * m_size >= m_slots.size())
        grow();
    auto & s = m_slots[probe(hash(key))];
    if (!s) m_size++;
    s = {key, value};
}
}
