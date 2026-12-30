/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <cstdlib>
#include <lean/lean.h>

namespace lean {
/** \brief Set maximum amount of memory in bytes */
LEAN_EXPORT void set_max_memory(size_t max);
LEAN_EXPORT void check_memory(char const * component_name);
/* The limit in bytes, or 0. For use in the runtime only, `check_memory` does nothing if it is 0. */
extern size_t g_max_memory;
}
