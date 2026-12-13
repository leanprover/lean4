/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <string>
#include "kernel/expr.h"
#include "kernel/environment.h"

namespace lean {
/** \brief A unit type in `Sort l`. */
expr mk_unit(environment const & env, level const & l);
expr mk_unit_mk(environment const & env, level const & l);

expr mk_bool_true();
expr mk_bool_false();

LEAN_EXPORT std::string const & get_short_version_string();

void initialize_library_util();
void finalize_library_util();
}
