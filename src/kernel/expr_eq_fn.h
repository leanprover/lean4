/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <cstddef>

namespace lean {
class expr;
// =======================================
// Structural equality
/** \brief Binder information is ignored in the following predicate */
bool is_equal(expr const & a, expr const & b, bool compare_binders = false);
inline bool operator==(expr const & a, expr const & b) { return is_equal(a, b); }
inline bool operator!=(expr const & a, expr const & b) { return !operator==(a, b); }

// Constructor indices of Lean.LBool.
enum class budgeted_eq_result : unsigned char { False, True, Exhausted };
/** Ignores binder information. Exhaustion depends on pointer sharing and is inconclusive. */
budgeted_eq_result is_equal_budgeted(expr const & a, expr const & b, size_t budget);
// =======================================
}
