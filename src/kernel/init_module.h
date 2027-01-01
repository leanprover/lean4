/*
Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include "runtime/object.h"

namespace lean {
using vm_eval_fn = uint8_t (*)(b_obj_arg, b_obj_arg, size_t, b_obj_arg, b_obj_arg);
LEAN_EXPORT void set_vm_evaluator(vm_eval_fn eval);
LEAN_EXPORT void initialize_kernel_module();
LEAN_EXPORT void finalize_kernel_module();
}
