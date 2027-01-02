/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <bit>
#include <cstdlib>
#include <memory>
#include <new>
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
   `insert_new` requires the key to be absent. For an existing key, `insert` replaces
   the old value. */
template<bool own_values>
class replace_cache_core {
    struct slot {
        lean_object * m_key; // `nullptr` if empty
        unsigned      m_offset;
        lean_object * m_val;
    };
    // Small traversals need neither hashing nor a zero-initialized table.
    static constexpr size_t initial_capacity = 8;
    slot   m_initial[initial_capacity];
    slot * m_slots = nullptr;
    size_t m_mask  = 0;
    unsigned m_shift = 0; // 64 - log2(m_mask + 1)
    size_t m_size  = 0;
    // 64-bit Bloom filter (one bit per entry, selected by hash), used only while `m_initial` is active
    // (`m_slots == nullptr`). Most lookups miss, and a clear bit avoids scanning `m_initial`.
    uint64_t m_filter = 0;

    // Fibonacci hashing. Only the most significant bits of the result are well mixed.
    static uint64_t hash_of(lean_object * k, unsigned offset) {
        return (reinterpret_cast<uintptr_t>(k) + (static_cast<uint64_t>(offset) << 40)) * 0x9E3779B97F4A7C15ull;
    }
    static uint64_t filter_bit(lean_object * k, unsigned offset) { return uint64_t(1) << (hash_of(k, offset) >> 58); }
    size_t first_slot(lean_object * k, unsigned offset) const { return static_cast<size_t>(hash_of(k, offset) >> m_shift); }
    void place(lean_object * k, unsigned offset, lean_object * v) {
        size_t i = first_slot(k, offset);
        while (m_slots[i].m_key)
            i = (i + 1) & m_mask;
        m_slots[i] = slot{k, offset, v};
    }
    __attribute__((noinline))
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
        m_shift = static_cast<unsigned>(std::countl_zero(static_cast<uint64_t>(m_mask)));
        slot * entries = old ? old : m_initial;
        for (size_t i = 0; i < old_cap; i++)
            if (entries[i].m_key)
                place(entries[i].m_key, entries[i].m_offset, entries[i].m_val);
        std::free(old);
    }
    lean_object * scan_initial(lean_object * k, unsigned offset) const {
        for (size_t i = 0; i < m_size; i++)
            if (m_initial[i].m_key == k && m_initial[i].m_offset == offset)
                return m_initial[i].m_val;
        return nullptr;
    }
    LEAN_ALWAYS_INLINE lean_object * find_table(lean_object * k, unsigned offset) const {
        size_t i = first_slot(k, offset);
        while (lean_object * key = m_slots[i].m_key) {
            if (key == k && m_slots[i].m_offset == offset)
                return m_slots[i].m_val;
            i = (i + 1) & m_mask;
        }
        return nullptr;
    }
    static void set_val(slot & s, b_lean_obj_arg v) {
        if constexpr (own_values) {
            lean_inc(v);
            lean_dec(s.m_val);
        }
        s.m_val = v;
    }
    LEAN_ALWAYS_INLINE void insert_table(lean_object * k, unsigned offset, b_lean_obj_arg v) {
        if (!m_slots || 2 * (m_size + 1) > m_mask + 1)
            grow();
        place(k, offset, v);
        m_size++;
    }
public:
    replace_cache_core() {}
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
    LEAN_ALWAYS_INLINE lean_object * find(lean_object * k, unsigned offset = 0) const {
        if (m_slots)
            return find_table(k, offset);
        if (!(m_filter & filter_bit(k, offset)))
            return nullptr;
        return scan_initial(k, offset);
    }
    LEAN_ALWAYS_INLINE void insert_new(lean_object * k, unsigned offset, b_lean_obj_arg v) {
        lean_assert(!find(k, offset));
        if (!m_slots && m_size < initial_capacity) {
            m_initial[m_size++] = slot{k, offset, v};
            m_filter |= filter_bit(k, offset);
        } else {
            insert_table(k, offset, v);
        }
        if constexpr (own_values) lean_inc(v);
    }
    void insert(lean_object * k, unsigned offset, b_lean_obj_arg v) {
        if (!m_slots) {
            uint64_t bit = filter_bit(k, offset);
            if (m_filter & bit) {
                for (size_t i = 0; i < m_size; i++) {
                    if (m_initial[i].m_key == k && m_initial[i].m_offset == offset) {
                        set_val(m_initial[i], v);
                        return;
                    }
                }
            }
            if (m_size < initial_capacity) {
                m_initial[m_size++] = slot{k, offset, v};
                m_filter |= bit;
                if constexpr (own_values) lean_inc(v);
                return;
            }
        } else {
            size_t i = first_slot(k, offset);
            while (lean_object * key = m_slots[i].m_key) {
                if (key == k && m_slots[i].m_offset == offset) {
                    set_val(m_slots[i], v);
                    return;
                }
                i = (i + 1) & m_mask;
            }
            if (2 * (m_size + 1) <= m_mask + 1) {
                m_slots[i] = slot{k, offset, v};
                m_size++;
                if constexpr (own_values) lean_inc(v);
                return;
            }
        }
        insert_table(k, offset, v);
        if constexpr (own_values) lean_inc(v);
    }
};

using replace_cache = replace_cache_core<true>;

// A single top-down replacement keeps every visited result alive. Pending results
// stay in local variables until their parent takes ownership. Traversals that discard children
// (e.g. beta reduction after instantiating metavariables) must use the owning cache.
using borrowed_replace_cache = replace_cache_core<false>;

// The `expr(r, true)` constructor internally calls the generic `inc(r)`.
// A live `Expr` is always a heap object, so we can skip the scalar check.
inline expr retain_expr(b_obj_arg e) {
    lean_inc_ref(e);
    return expr(e);
}

/* Traversals that return `nullptr` for unchanged terms use this function to get an owned reference to
   the result `r` for `e`. */
inline lean_obj_res result_or(lean_object * r, b_lean_obj_arg e) {
    if (r) return r;
    lean_inc_ref(e);
    return e;
}

/* The default `skip` of `replace_rec_fn`: no subterm is skipped. */
struct replace_skip_none {
    b_lean_obj_res operator()(b_lean_obj_arg, unsigned) const { return nullptr; }
};

/** \brief Top-down expression replacement with a cache for shared subterms.

    Both callbacks receive a subterm `e` and the number of binders `offset` crossed
    since the root. The same subterm can have different replacements at different
    depths, so the cache key includes both the address of `e` and `offset`. If neither
    callback uses `offset`, set `use_offset` to false. The offset is then always 0, and
    occurrences at different depths share their result.

    `F` is the type of the replacement function. If `f(e, offset)` returns an owned
    expression, use it without visiting the children of `e`. If it returns `nullptr`,
    recursively replace the children and update `e`. If `atoms_only` is true, we call `f`
    only on expressions without children.

    `S` is the type of the shortcut `skip`. It runs before the cache lookup and before
    `f`. It can return `e` itself to keep `e` unchanged, or a borrowed pointer
    to an existing result, for example an entry in a substitution array. The pointer must
    remain valid until the traversal finishes. The shortcut must agree with the full
    traversal. Returning `nullptr` continues with the usual lookup and visit.

    The recursive functions work with plain pointers. They return an owned result, or
    `nullptr` if the subterm did not change. Most children of a visited node are unchanged,
    so this avoids touching their reference counts unless we rebuild their parent. */
template<bool atoms_only, bool use_offset, typename F, typename S>
class replace_rec_fn {
    // Keep exception cleanup out of the recursive application frame.
    struct dec_expr {
        __attribute__((noinline))
        void operator()(lean_object * e) const noexcept { lean_dec_ref(e); }
    };

    // A sibling visit or cache growth can throw before we transfer an owned result.
    using pending_result = std::unique_ptr<lean_object, dec_expr>;

    borrowed_replace_cache m_cache;
    F m_f;
    S m_skip;

    static unsigned under_binder(unsigned offset) { return use_offset ? offset+1 : 0; }

    LEAN_ALWAYS_INLINE lean_object * apply(b_lean_obj_arg e, unsigned offset) {
        if (lean_object * r = m_skip(e, offset)) {
            if (r == e) return nullptr;
            lean_inc_ref(r);
            return r;
        }
        return is_likely_unshared_core(e) ? visit(e, offset) : visit_shared(e, offset);
    }

    LEAN_ALWAYS_INLINE lean_object * visit(b_lean_obj_arg e, unsigned offset) {
        return atoms_only && LEAN_LIKELY(is_app_core(e)) ? visit_app(e, offset) : visit_core(e, offset);
    }

    __attribute__((noinline))
    lean_object * visit_shared(b_lean_obj_arg e, unsigned offset) {
        if constexpr (!use_offset) offset = 0;
        if (lean_object * r = m_cache.find(e, offset)) {
            if (r == e) return nullptr;
            lean_inc_ref(r);
            return r;
        }
        pending_result r(atoms_only && LEAN_LIKELY(is_app_core(e)) ?
                         visit_app_children(e, offset) : visit_core(e, offset));
        /* The lookup missed. Since then, recursive calls could only have added keys for strict
           subterms of `e`. Expressions are acyclic, so none of these can be `e` itself. We can
           use `insert_new` without a second lookup. */
        m_cache.insert_new(e, offset, r ? r.get() : e);
        return r.release();
    }

    LEAN_ALWAYS_INLINE lean_object * visit_app_children(b_lean_obj_arg e, unsigned offset) {
        lean_object * f = lean_ctor_get(e, 0);
        lean_object * a = lean_ctor_get(e, 1);
        pending_result new_f(apply(f, offset));
        lean_object * new_a = apply(a, offset);
        if (!new_f && !new_a) return nullptr;
        return mk_app_core(result_or(new_f.release(), f), result_or(new_a, a));
    }

    __attribute__((noinline))
    lean_object * visit_app(b_lean_obj_arg e, unsigned offset) {
        return visit_app_children(e, use_offset ? offset : 0);
    }

    __attribute__((noinline))
    lean_object * visit_core(b_lean_obj_arg e, unsigned offset) {
        if constexpr (!use_offset) offset = 0;
        if (!atoms_only || is_atomic_core(e)) {
            lean_object * r = m_f(e, offset);
            if (r == e) {
                lean_dec_ref(r);
                return nullptr;
            }
            if (atoms_only || r) return r;
        }
        return visit_children(e, offset);
    }

    LEAN_ALWAYS_INLINE lean_object * visit_children(b_lean_obj_arg e, unsigned offset) {
        expr const & e_ = TO_REF(expr, e);
        switch (expr::kind(e)) {
        case expr_kind::Const: case expr_kind::Sort:
        case expr_kind::BVar:  case expr_kind::Lit:
        case expr_kind::MVar:  case expr_kind::FVar:
            if constexpr (atoms_only) {
                lean_unreachable();
            } else {
                return nullptr;
            }
        case expr_kind::MData: {
            lean_object * new_e = apply(mdata_expr(e_).raw(), offset);
            if (!new_e) return nullptr;
            return lean_expr_mk_mdata(mdata_data(e_).to_obj_arg(), new_e);
        }
        case expr_kind::Proj: {
            lean_object * new_e = apply(proj_expr(e_).raw(), offset);
            if (!new_e) return nullptr;
            return lean_expr_mk_proj(proj_sname(e_).to_obj_arg(), proj_idx(e_).to_obj_arg(), new_e);
        }
        case expr_kind::App:
            if constexpr (atoms_only) {
                lean_unreachable();
            } else {
                return visit_app_children(e, offset);
            }
        case expr_kind::Pi: case expr_kind::Lambda: {
            lean_object * d = binding_domain(e_).raw();
            lean_object * b = binding_body(e_).raw();
            pending_result new_d(apply(d, offset));
            lean_object * new_b = apply(b, under_binder(offset));
            if (!new_d && !new_b) return nullptr;
            auto mk = is_pi(e_) ? lean_expr_mk_forall : lean_expr_mk_lambda;
            return mk(binding_name(e_).to_obj_arg(), result_or(new_d.release(), d), result_or(new_b, b),
                      static_cast<uint8>(binding_info(e_)));
        }
        case expr_kind::Let: {
            lean_object * t = let_type(e_).raw();
            lean_object * v = let_value(e_).raw();
            lean_object * b = let_body(e_).raw();
            pending_result new_t(apply(t, offset));
            pending_result new_v(apply(v, offset));
            lean_object * new_b = apply(b, under_binder(offset));
            if (!new_t && !new_v && !new_b) return nullptr;
            return lean_expr_mk_let(let_name(e_).to_obj_arg(), result_or(new_t.release(), t),
                                    result_or(new_v.release(), v), result_or(new_b, b), let_nondep(e_));
        }
        }
        lean_unreachable();
    }
public:
    replace_rec_fn(F const & f, S const & skip):m_f(f), m_skip(skip) {}

    /* `&&` guards against reusing a named visitor for a second root. Once the first
       input or result is released, the cache may contain dangling pointers. */
    expr operator()(expr const & e) && {
        // The root can only occur once in its own traversal.
        lean_object * r = m_skip(e.raw(), 0);
        if (r) return retain_expr(r);
        return expr(result_or(visit(e.raw(), 0), e.raw()));
    }
};

/** \brief Replace atomic subterms using a statically known `f`.
    See `replace_rec_fn` for the contracts of `f` and `skip`. */
template<bool use_offset = true, typename F, typename S>
expr replace_atoms(expr const & e, F const & f, S const & skip) {
    return replace_rec_fn<true, use_offset, F, S>(f, skip)(e);
}

/**
   \brief Apply <tt>f</tt> to the subexpressions of a given expression.

   f is invoked for each subexpression \c s of the input expression e.
   The replaces only visits children of \c e if f return none_expr.
*/
expr replace(expr const & e, std::function<optional<expr>(expr const &)> const & f);
}
