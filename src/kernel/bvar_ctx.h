/*
Copyright (c) 2027 Arthur Adjedj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Arthur Adjedj
*/
#pragma once
#include "runtime/buffer.h"
#include "kernel/expr.h"

namespace lean {
/** \brief The types of the bound variables in scope. Each type is in the context of the variables before it.
    The types are borrowed, so they must outlive the context. */
class bvar_ctx {
    buffer<expr const *> m_types; // innermost last
public:
    void push(expr const & type) { m_types.push_back(&type); }

    /** \brief Remove the innermost variable, and return its type. What remains is the context of that type. */
    expr const & pop() {
        expr const & type = *m_types.back();
        m_types.pop_back();
        return type;
    }

    /** \brief Remove the variables inside \c bvar, which becomes the innermost one. Return false if it is not in scope. */
    bool pop_until(expr const & bvar) {
        nat const & idx = bvar_idx(bvar);
        if (!idx.is_small() || idx.get_small_value() >= m_types.size()) return false;
        m_types.shrink(m_types.size() - idx.get_small_value());
        return true;
    }
};
}
