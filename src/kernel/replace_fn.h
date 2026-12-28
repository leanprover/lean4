/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <cstdlib>
#include <new>
#if defined(__AVX512F__) && defined(__x86_64__)
#include <immintrin.h>
#endif
#include <tuple>
#include <utility>
#include "runtime/interrupt.h"
#include "kernel/expr.h"
#include "kernel/expr_maps.h"
#include "util/alloc.h"

namespace lean {
/* The cache of `replace_rec_fn` and similar traversals maps a subterm (by address) and an offset
   to its result. The first entries are stored in a flat array, then moved to an open-addressed
   table. Keys are borrowed from the traversed term.
   `insert_new` requires the key to be absent. For an existing key, `insert` keeps the
   old value. */
template<bool own_values>
class replace_cache_core {
    struct slot {
        lean_object * m_key; // `nullptr` if empty
        unsigned      m_offset;
        lean_object * m_val;
    };
    // Keep the first eight keys contiguous so small traversals can probe them together.
    static constexpr size_t initial_capacity = 8;
    struct entry {
        unsigned      m_offset;
        lean_object * m_val;
    };
    lean_object * m_keys[initial_capacity];
    entry m_initial[initial_capacity];
    slot * m_slots = nullptr;
    size_t m_mask  = 0;
    size_t m_size  = 0;

    static size_t hash_of(lean_object * k, unsigned offset) {
        uint64_t h = reinterpret_cast<uintptr_t>(k) ^ static_cast<uint64_t>(offset);
        h *= 0xBF58476D1CE4E5B9ull;
        return static_cast<size_t>(h >> 23);
    }
    void place(lean_object * k, unsigned offset, lean_object * v) {
        size_t i = hash_of(k, offset) & m_mask;
        while (m_slots[i].m_key)
            i = (i + 1) & m_mask;
        m_slots[i] = slot{k, offset, v};
    }
    void grow() {
        slot * old = m_slots;
        size_t old_cap = old ? m_mask + 1 : initial_capacity;
        // Start hashing with room for 64 entries. Grow small tables fourfold to
        // avoid repeated rehashing, then double to bound the space overhead.
        size_t cap = !old ? 128 : (m_size < 4096 ? 8 : 4) * m_size;
        slot * slots = static_cast<slot *>(std::calloc(cap, sizeof(slot)));
        if (!slots)
            throw std::bad_alloc();
        m_slots = slots;
        m_mask = cap - 1;
        if (!old) {
            for (size_t i = 0; i < initial_capacity; i++)
                place(m_keys[i], m_initial[i].m_offset, m_initial[i].m_val);
        } else {
            for (size_t i = 0; i < old_cap; i++)
                if (old[i].m_key)
                    place(old[i].m_key, old[i].m_offset, old[i].m_val);
        }
        std::free(old);
    }
    lean_object * find_initial(lean_object * k, unsigned offset) const {
#if defined(__AVX512F__) && defined(__x86_64__)
        static_assert(initial_capacity == 8 && sizeof(m_keys) == 64);
        // Unused keys are null. The same expression may occur at multiple binder depths.
        lean_assert(k != nullptr);
        __m512i keys = _mm512_loadu_si512(m_keys);
        unsigned mask = _mm512_cmpeq_epi64_mask(keys, _mm512_set1_epi64(reinterpret_cast<intptr_t>(k)));
        while (mask) {
            unsigned i = static_cast<unsigned>(__builtin_ctz(mask));
            if (m_initial[i].m_offset == offset)
                return m_initial[i].m_val;
            mask &= mask - 1;
        }
#else
        for (size_t i = 0; i < m_size; i++)
            if (m_keys[i] == k && m_initial[i].m_offset == offset)
                return m_initial[i].m_val;
#endif
        return nullptr;
    }
public:
    replace_cache_core()
#if defined(__AVX512F__) && defined(__x86_64__)
        : m_keys{}
#endif
    {}
    replace_cache_core(replace_cache_core const &) = delete;
    ~replace_cache_core() {
        if (m_slots) {
            if constexpr (own_values) {
                for (size_t i = 0; i <= m_mask; i++)
                    if (m_slots[i].m_key)
                        lean_dec(m_slots[i].m_val);
            }
            std::free(m_slots);
        } else if constexpr (own_values) {
            for (size_t i = 0; i < m_size; i++)
                lean_dec(m_initial[i].m_val);
        }
    }
    /* The cached result for `k` at `offset`, or `nullptr`; borrowed. */
    lean_object * find(lean_object * k, unsigned offset = 0) const {
        if (!m_slots)
            return find_initial(k, offset);
        size_t i = hash_of(k, offset) & m_mask;
        while (lean_object * key = m_slots[i].m_key) {
            if (key == k && m_slots[i].m_offset == offset)
                return m_slots[i].m_val;
            i = (i + 1) & m_mask;
        }
        return nullptr;
    }
private:
    template<bool fresh>
    void insert_core(lean_object * k, unsigned offset, object_ref const & v) {
        if (!m_slots && m_size < initial_capacity) {
            if (fresh || !find_initial(k, offset)) {
                if constexpr (own_values) lean_inc(v.raw());
                m_keys[m_size] = k;
                m_initial[m_size++] = entry{offset, v.raw()};
            }
            return;
        }
        if (!m_slots || 2 * (m_size + 1) > m_mask + 1)
            grow();
        size_t i = hash_of(k, offset) & m_mask;
        while (lean_object * key = m_slots[i].m_key) {
            if (!fresh && key == k && m_slots[i].m_offset == offset)
                return;
            i = (i + 1) & m_mask;
        }
        if constexpr (own_values) lean_inc(v.raw());
        m_slots[i] = slot{k, offset, v.raw()};
        m_size++;
    }
public:
    void insert(lean_object * k, unsigned offset, object_ref const & v) {
        insert_core<false>(k, offset, v);
    }
    void insert_new(lean_object * k, unsigned offset, object_ref const & v) {
        lean_assert(!find(k, offset));
        insert_core<true>(k, offset, v);
    }
};

using replace_cache = replace_cache_core<true>;

// A single top-down replacement keeps every visited result alive. A sibling sits in a
// local variable until update_* either reuses its parent or transfers it to a new one.
// In both cases the result retains all visited children. Traversals that discard children
// (e.g. beta reduction after instantiating metavariables) must use the owning cache.
using borrowed_replace_cache = replace_cache_core<false>;

// All constructors of Expr have payloads. This applies to live traversal inputs
// and cache hits, but not to moved-from object_ref values.
inline expr retain_expr(b_obj_arg e) {
    lean_inc_ref(e);
    return expr(e);
}

/* The default `skip` of `replace_tpl`: no subterm is skipped. */
struct replace_skip_none {
    bool operator()(expr const &, unsigned) const { return false; }
};

/** \brief Top-down expression replacement with an optional cache for shared subterms.

    Both callbacks receive a subterm `e` and the number of binders `offset` crossed
    since the root. The same subterm can have different replacements at different
    depths, so the cache key includes both the address of `e` and `offset`.

    `F` is the type of the replacement function. If `f(e, offset)` returns
    `some_expr(r)`, use `r` without visiting the children of `e`. If it returns
    `none_expr()`, recursively replace the children and update `e`.

    `S` is the type of the optional shortcut `skip`. It runs before the cache lookup
    and before `f`. A Boolean shortcut can return `true` to reuse `e`. A pointer
    shortcut can return a borrowed `expr const *` to an existing result, for example
    an entry in a substitution array. The pointer must remain valid until the caller
    copies the `expr` handle. Either shortcut must agree with the full traversal.
    Returning `false` or `nullptr` continues with the usual lookup and visit. */
template<typename F, typename S>
class replace_rec_fn {
    borrowed_replace_cache m_cache;
    F const & m_f;
    S         m_skip;
    bool      m_use_cache;

    /* If `shared` is true, the lookup for `(e.raw(), offset)` missed. Since then, recursive
       calls could only have added keys for strict subterms of `e`. Expressions are acyclic,
       so none of these can be `e` itself. We can use `insert_new` without a second lookup. */
    // The recursive calls return one owned pointer. Rewrap it in an expr before visiting a sibling.
    lean_obj_res save_result(expr const & e, unsigned offset, expr r, bool shared) {
        if (shared)
            m_cache.insert_new(e.raw(), offset, r);
        return r.steal();
    }

    static expr const * reuse(expr const & e, bool skip) { return skip ? &e : nullptr; }
    static expr const * reuse(expr const &, expr const * r) { return r; }

    LEAN_ALWAYS_INLINE expr apply(expr const & e, unsigned offset) {
        if (expr const * r = reuse(e, m_skip(e, offset)))
            return retain_expr(r->raw());
        return expr(apply_core(e, offset));
    }

    lean_obj_res apply_core(expr const & e, unsigned offset) {
        bool shared = false;
        if (m_use_cache && !is_likely_unshared(e)) {
            if (lean_object * r = m_cache.find(e.raw(), offset)) {
                lean_inc_ref(r);
                return r;
            }
            shared = true;
        }
        return visit(e, offset, shared);
    }

    lean_obj_res visit(expr const & e, unsigned offset, bool shared) {
        if (optional<expr> r = m_f(e, offset)) {
            return save_result(e, offset, std::move(*r), shared);
        } else {
            switch (e.kind()) {
            case expr_kind::Const: case expr_kind::Sort:
            case expr_kind::BVar:  case expr_kind::Lit:
            case expr_kind::MVar:  case expr_kind::FVar:
                return save_result(e, offset, retain_expr(e.raw()), shared);
            case expr_kind::MData:
                return save_result(e, offset, update_mdata(e, apply(mdata_expr(e), offset)), shared);
            case expr_kind::Proj:
                return save_result(e, offset, update_proj(e, apply(proj_expr(e), offset)), shared);
            case expr_kind::App: {
                expr new_f = apply(app_fn(e), offset);
                expr new_a = apply(app_arg(e), offset);
                return save_result(e, offset, update_app(e, std::move(new_f), std::move(new_a)), shared);
            }
            case expr_kind::Pi: case expr_kind::Lambda: {
                expr new_d = apply(binding_domain(e), offset);
                expr new_b = apply(binding_body(e), offset+1);
                return save_result(e, offset, update_binding(e, std::move(new_d), std::move(new_b)), shared);
            }
            case expr_kind::Let: {
                expr new_t = apply(let_type(e), offset);
                expr new_v = apply(let_value(e), offset);
                expr new_b = apply(let_body(e), offset+1);
                return save_result(e, offset, update_let(e, std::move(new_t), std::move(new_v), std::move(new_b)), shared);
            }
            }
            lean_unreachable();
        }
    }
public:
    replace_rec_fn(F const & f, S const & skip, bool use_cache):m_f(f), m_skip(skip), m_use_cache(use_cache) {}

    /* `&&` guards against reusing a named visitor for a second root. Once the first
       input or result is released, the cache may contain dangling pointers. */
    expr operator()(expr const & e) && {
        // The root can only occur once in its own traversal.
        if (expr const * r = reuse(e, m_skip(e, 0)))
            return retain_expr(r->raw());
        return expr(visit(e, 0, false));
    }
};

/** \brief `replace` for a statically known `f`, avoiding the `std::function` indirection at every visited node.
    See `replace_rec_fn` for the contracts of `f` and `skip`. */
template<typename F, typename S = replace_skip_none>
expr replace_tpl(expr const & e, F const & f, bool use_cache = true, S const & skip = S()) {
    return replace_rec_fn<F, S>(f, skip, use_cache)(e);
}

/**
   \brief Apply <tt>f</tt> to the subexpressions of a given expression.

   f is invoked for each subexpression \c s of the input expression e.
   In a call <tt>f(s, n)</tt>, n is the scope level, i.e., the number of
   bindings operators that enclosing \c s. The replaces only visits children of \c e
   if f return none_expr.
*/
expr replace(expr const & e, std::function<optional<expr>(expr const &, unsigned)> const & f, bool use_cache = true);
inline expr replace(expr const & e, std::function<optional<expr>(expr const &)> const & f, bool use_cache = true) {
    return replace(e, [&](expr const & e, unsigned) { return f(e); }, use_cache);
}
}
