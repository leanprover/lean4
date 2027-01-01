/*
Copyright (c) 2013 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <utility>
#include "runtime/thread.h"
#include "runtime/stackinfo.h"
#include "runtime/exception.h"
#include "runtime/flet.h"

namespace lean {
/** \brief Increment thread local counter for approximating elapsed time. */
LEAN_EXPORT void inc_heartbeat();

/** \brief Reset thread local counter for approximating elapsed time. */
LEAN_EXPORT void reset_heartbeat();

/** \brief Threshold on the number of heartbeats. check_system will throw
    an exception if a thread exceeds the limit. The default is unlimited.
    The limit is checked in the check_system API.

    This is a thread local value. The class lthread uses the
    maximum of the parent thread. */
LEAN_EXPORT void set_max_heartbeat(size_t max);
LEAN_EXPORT size_t get_max_heartbeat();

/* Update the thread local max heartbeat and reset the current count to 0 for the duration of its
   scope */
class LEAN_EXPORT scope_max_heartbeat {
    flet<size_t> m_max;
    flet<size_t> m_curr;
public:
    LEAN_EXPORT scope_max_heartbeat(size_t max);
};

/* Restore the thread local allocation count reported by `IO.getNumHeartbeats` at the end of its
   scope */
class LEAN_EXPORT scope_restore_num_heartbeats {
    uint64_t m_old;
public:
    LEAN_EXPORT scope_restore_num_heartbeats();
    LEAN_EXPORT ~scope_restore_num_heartbeats();
};

LEAN_EXPORT void check_heartbeat();

/** \brief Threshold on the kernel type checker's recursion depth. `scope_rec_depth` throws a
    `stack_space_exception` when a thread exceeds the limit. `0` means unlimited (the default).

    This is a thread local value, set from the `maxRecDepth` option at the kernel entry points.
    `scope_max_rec_depth` sets it and resets the current depth to 0. */
class LEAN_EXPORT scope_max_rec_depth {
    flet<size_t> m_max;
    flet<size_t> m_curr;
public:
    LEAN_EXPORT scope_max_rec_depth(size_t max);
};

/* RAII guard that increments the thread local recursion depth for the duration of its scope,
   throwing a `stack_space_exception` if the configured maximum is exceeded. */
class LEAN_EXPORT scope_rec_depth {
public:
    LEAN_EXPORT scope_rec_depth();
    LEAN_EXPORT ~scope_rec_depth();
};

/* Update the thread local `IO.CancelToken` (`nullptr` if unset) */
class LEAN_EXPORT scope_cancel_tk : flet<lean_object *> {
public:
    LEAN_EXPORT scope_cancel_tk(lean_object *);
};

/**
   \brief Throw an interrupted exception if the current thread's cancel token is set.
*/
LEAN_EXPORT void check_interrupted();

/**
   \brief Non-throwing query returning true if the current thread's cancel token is set
   or its heartbeat limit has been exceeded.
*/
LEAN_EXPORT bool is_system_interrupted();

/**
   \brief Check system resources: stack, memory, and (if `do_check_interrupted` is true) heartbeat
   limit and interrupt flag.

   `do_check_interrupted` should only be set to `true` in places where a C++ exception is caught and
   would not bring down the entire process as interruption (via heartbeat limit or flag) should not
   be a fatal error.
*/
LEAN_EXPORT void check_system(char const * component_name, bool do_check_interrupted = false);
}
