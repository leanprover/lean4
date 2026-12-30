/*
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include "runtime/object.h"
namespace lean {
LEAN_EXPORT object * curry(void * f, unsigned n, object ** as);

// The caller keeps f alive across repeated calls. A captured argument still
// needs its own reference because the callee consumes it.
inline obj_res apply_1_borrowed_fn(b_obj_arg f, obj_arg a) {
    if (!is_scalar(f)) {
        unsigned arity = closure_arity(f);
        if (arity == 1)
            return reinterpret_cast<obj_res (*)(obj_arg)>(closure_fun(f))(a);
        if (arity == 2 && closure_num_fixed(f) == 1) {
            object * x = closure_get(f, 0);
            inc(x);
            return reinterpret_cast<obj_res (*)(obj_arg, obj_arg)>(closure_fun(f))(x, a);
        }
    }
    inc(f);
    return apply_1(f, a);
}
}
