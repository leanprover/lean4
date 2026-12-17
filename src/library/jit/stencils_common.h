/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Definitions shared by the stencil sources and the JIT runtime.
*/
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `JIT_STACK_SIZE` bytes aligned to its size.
   Its first word holds the first free slot, which the JIT runtime reads when native code enters
   JIT code again. */
#define JIT_STACK_SIZE (64ull << 20)
/* JIT functions throw a stack space exception when their frame would end beyond this offset in the
   value stack, or when `rsp` is below the native stack limit in word 2 of the header */
#define JIT_STACK_LIMIT (JIT_STACK_SIZE - (2ull << 20))

/* the runtime record of a JIT function, shared by machine code, the bytecode interpreter and C++:
   its machine entry (0 while it runs as bytecode), bytecode and constant pool, a call counter for
   tiering, the machine address of its loop head (for on-stack replacement) and the machine stub
   that enters its bytecode. Until its first call, `code` is `link`, the bytecode of one `link`
   instruction. `consts` is written before `code`, so a reader that loads `code` first with
   acquire order sees the matching `consts`. */
typedef struct jit_rt { u64 native; const uint32_t * code; const u64 * consts; u64 count; u64 osr; u64 stub; uint32_t link[2]; } jit_rt;
#define JIT_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define JIT_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)

#ifdef JIT_INTERP
/* The threaded interpreter: the same stencil bodies, with holes read from the bytecode. An
   instruction is one word holding the op, then one word per hole of the op (in hole order, without
   `CONTINUE`). `K` and `F` index the constant pool `kp`, `FN` is a function index and `TARGET` a word
   offset relative to the instruction. */
#include "stencil_ops.h"
typedef uint64_t u64;
#define PN __attribute__((preserve_none))
/* `mask` is a constant in each handler body, so operand offsets fold */
#define OP(name) \
    static inline __attribute__((always_inline)) PN u64 op_body_##name(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp); \
    PN u64 op_##name(u64 * fp, const uint32_t * ip, uint32_t mask_in, const u64 * kp) { \
        (void)mask_in; __attribute__((musttail)) return op_body_##name(fp, ip, JIT_MASK_##name, kp); } \
    static inline __attribute__((always_inline)) PN u64 op_body_##name(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp)
#define HOLE_WORD(hid) (ip[1 + __builtin_popcount(mask & ((1u << (hid)) - 1))])
#define IMM(h) ((uint32_t)HOLE_WORD(JIT_HOLE_##h))
#define SLOT(h) (*(u64 *)((char *)fp + IMM(h)))
#define OBJ(h) ((lean_object *)SLOT(h))
#define _JIT_K (kp[HOLE_WORD(JIT_HOLE_K)])
#define _JIT_F ((char *)kp[HOLE_WORD(JIT_HOLE_F)])
typedef PN u64 (*jit_handler)(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp);
extern jit_handler jit_handlers[];
extern jit_rt * jit_rt_table;
extern u64 jit_tier_threshold;
void jit_tier_up(jit_rt * rt);
u64 jit_link_call(jit_rt * rt, u64 * fp);
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp);
/* a callee runs as machine code once it has some; machine code reads only `fp`, the first argument
   (`r12`) under `preserve_none`, so a handler can tail call it through the handler type */
#define JIT_RT_FN() (&jit_rt_table[HOLE_WORD(JIT_HOLE_FN)])
/* the third argument is unused: `undef_` costs no instruction */
#define JIT_DISPATCH(nip) do { const uint32_t * nip_ = (nip); uint32_t op_ = nip_[0]; uint32_t undef_; __asm__("" : "=r"(undef_)); \
    __attribute__((musttail)) return jit_handlers[op_](fp, nip_, undef_, kp); } while (0)
#define NEXT() JIT_DISPATCH(ip + 1 + __builtin_popcount(mask))
#define GOTO() JIT_DISPATCH(ip + (int32_t)HOLE_WORD(JIT_HOLE_TARGET))
#define _JIT_FN(x) ({ const jit_rt * rt_ = JIT_RT_FN(); rt_->native ? ((PN u64 (*)(u64 *))rt_->native)(x) \
    : ({ const uint32_t * c_ = JIT_RT_CODE(rt_); jit_interp_enter((x), c_, 0, JIT_RT_CONSTS(rt_)); }); })
#define JIT_TAILCALL(x) do { const jit_rt * rt_ = JIT_RT_FN(); \
    if (rt_->native) { __attribute__((musttail)) return ((jit_handler)rt_->native)((x), ip, 0, kp); } \
    const uint32_t * c_ = JIT_RT_CODE(rt_); \
    __attribute__((musttail)) return jit_interp_enter((x), c_, 0, JIT_RT_CONSTS(rt_)); } while (0)
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))
#endif

#if defined(JIT_STENCIL) || defined(JIT_INTERP)
static inline double jit_f64(u64 v) { double d; memcpy(&d, &v, 8); return d; }
static inline float jit_f32(u64 v) { float f; uint32_t w = (uint32_t)v; memcpy(&f, &w, 4); return f; }
static inline u64 jit_of_f64(double d) { u64 v; memcpy(&v, &d, 8); return v; }
static inline u64 jit_of_f32(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
#define F64(h) jit_f64(SLOT(h))
#define F32(h) jit_f32(SLOT(h))
#define SET_F64(h, v) (SLOT(h) = jit_of_f64(v))
#define SET_F32(h, v) (SLOT(h) = jit_of_f32(v))
#endif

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
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp);
extern PN u64 _JIT_CONTINUE(u64 * fp);
extern PN u64 _JIT_TARGET(u64 * fp);

#define IMM(h) ((uint32_t)(uintptr_t)(_JIT_##h))
#define SLOT(h) (*(u64 *)((char *)fp + (uintptr_t)(_JIT_##h)))
#define OBJ(h) ((lean_object *)SLOT(h))
#define NEXT() __attribute__((musttail)) return _JIT_CONTINUE(fp)
#define JIT_TAILCALL(x) __attribute__((musttail)) return _JIT_FN(x)
#define GOTO() __attribute__((musttail)) return _JIT_TARGET(fp)
/* records the end of the current frame, see `JIT_STACK_SIZE`; `E` is the frame size in bytes */
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))
#endif
