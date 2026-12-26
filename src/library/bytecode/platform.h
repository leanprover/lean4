/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
#pragma once
/* The bytecode interpreter runs on x86-64 Linux, built with clang 19 or newer (`preserve_none`) and
   with mimalloc, the allocator that the inlined allocation paths of its handlers call. */
#if defined(__x86_64__) && defined(__linux__) && defined(__clang__) && __clang_major__ >= 19
#include <lean/config.h>
#ifdef LEAN_MIMALLOC
#define LEAN_BC_SUPPORTED 1
#endif
#endif
