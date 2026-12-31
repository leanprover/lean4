/*
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Sebastian Ullrich
*/
#pragma once
#include <map>
#include "library/elab_environment.h"
#include "runtime/object.h"

namespace lean {
namespace ir {
/** \brief Run `n` using the "boxed" ABI, i.e. with all-owned parameters. */
object * run_boxed(elab_environment const & env, options const & opts, name const & fn, unsigned n, object **args);
LEAN_EXPORT uint32 run_main(elab_environment const & env, options const & opts, list_ref<string_ref> const & args);
/** \brief Forget which modules were found to have no native code, as a newly loaded library may provide it. */
void reset_non_native_modules();
/** \brief The memory of compacted regions: maps the start address of each region to its end address. */
typedef std::map<char const *, char const *> compacted_regions;
/** \brief Free the bytecode of the declarations in `rs`, before the regions are freed. Remove the regions from `rs`
    that a function outside of `rs` still needs, because it calls a declaration in the region or one that
    refers to the region. An environment that outlives `rs` must not have looked up a name that lies in `rs`,
    because the cache of imported constants keeps this name. */
void forget_regions(compacted_regions & rs);
}
void initialize_ir_interpreter();
void finalize_ir_interpreter();
}
