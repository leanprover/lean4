/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Definitions shared by the stencil sources and the JIT runtime.
*/
#pragma once
#include <stdint.h>
#include <string.h>

/* The value stack of each thread is a reservation of `JIT_STACK_SIZE` bytes aligned to its size.
   Its first word holds the first free slot, which the JIT runtime reads when native code enters
   JIT code again. */
#define JIT_STACK_SIZE (1ull << 30)

#ifdef JIT_STENCIL
typedef uint64_t u64;
#define PN __attribute__((preserve_none))
#define OP(name) PN u64 op_##name(u64 * fp)

extern char _JIT_A[], _JIT_B[], _JIT_C[], _JIT_D[], _JIT_E[];
extern char _JIT_X0[], _JIT_X1[], _JIT_X2[], _JIT_X3[], _JIT_X4[], _JIT_X5[], _JIT_X6[], _JIT_X7[];
extern char _JIT_X8[], _JIT_X9[], _JIT_X10[], _JIT_X11[], _JIT_X12[], _JIT_X13[], _JIT_X14[], _JIT_X15[];
extern const u64 _JIT_K;
extern char _JIT_F[];
extern PN u64 _JIT_FN(u64 * fp);
extern PN u64 _JIT_CONTINUE(u64 * fp);
extern PN u64 _JIT_TARGET(u64 * fp);

#define IMM(h) ((uint32_t)(uintptr_t)(_JIT_##h))
#define SLOT(h) (*(u64 *)((char *)fp + (uintptr_t)(_JIT_##h)))
#define OBJ(h) ((lean_object *)SLOT(h))
#define NEXT() __attribute__((musttail)) return _JIT_CONTINUE(fp)
#define GOTO() __attribute__((musttail)) return _JIT_TARGET(fp)
/* records the end of the current frame, see `JIT_STACK_SIZE`; `E` is the frame size in bytes */
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))

static inline double jit_f64(u64 v) { double d; memcpy(&d, &v, 8); return d; }
static inline float jit_f32(u64 v) { float f; uint32_t w = (uint32_t)v; memcpy(&f, &w, 4); return f; }
static inline u64 jit_of_f64(double d) { u64 v; memcpy(&v, &d, 8); return v; }
static inline u64 jit_of_f32(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
#define F64(h) jit_f64(SLOT(h))
#define F32(h) jit_f32(SLOT(h))
#define SET_F64(h, v) (SLOT(h) = jit_of_f64(v))
#define SET_F32(h, v) (SLOT(h) = jit_of_f32(v))
#endif
