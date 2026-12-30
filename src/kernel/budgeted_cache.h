/*
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <vector>
#include "kernel/expr.h"

namespace lean {
/* Store one candidate per full hash. Budgeted equality depends on pointer sharing
   and need not be transitive, so it is only used to validate a candidate. */
class budgeted_cache {
    static constexpr size_t comparison_budget = 1024;
    /* If a comparison exhausts the budget, the next `backoff` comparisons get only
       `backoff_budget` steps, and count as misses if they need more. All of them together cost at
       most as much as the exhausted comparison. The subterms of a large term are often looked up
       next. The large ones exhaust the budget as well, and the small ones are still found. */
    static constexpr size_t backoff = 128;
    static constexpr size_t backoff_budget = comparison_budget / backoff;

    struct slot {
        // Every Expr constructor has fields, so a scalar marks an empty slot.
        expr m_key{box(0)};
        expr m_value{box(0)};
        explicit operator bool() const { return !is_scalar(m_key.raw()); }
    };
    std::vector<slot> m_slots;
    size_t m_size = 0;
    size_t m_mask = 0;
    size_t m_backoff = 0; // number of comparisons that remain with `backoff_budget`
    void grow();
    size_t probe(unsigned h) const;
public:
    // The returned value is borrowed until the next insertion.
    expr const * find(expr const & key);
    void insert(expr const & key, expr const & value);
};
}
