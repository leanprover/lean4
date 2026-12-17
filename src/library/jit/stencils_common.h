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
/* the largest frame; bytecode entries check only the start of a frame against `JIT_STACK_LIMIT` */
#define JIT_MAX_FRAME (512ull << 10)
/* The return record of a bytecode call by `pcallN`, in the last `JIT_RECORD` bytes of the caller's
   frame, right below the callee's frame: the caller's `fp` and `kp`, the address of the next
   instruction and the address of the result slot. */
#define JIT_RECORD 32
/* the words of the op field of a bytecode instruction, see `JIT_INTERP` */
#define JIT_OPW 2
/* the ops whose operand `A` is an immediate; every other op with an operand `A` reads or writes the
   slot `fp[A]` */
#define JIT_A_IMM(X) X(reti)
/* the ops that read the slot `fp[A]` and leave it unchanged */
#define JIT_A_SRC(X) X(store64) X(store32) X(store16) X(store8) X(set_tag) X(inc) X(inc_n) X(inc_ref) X(inc_ref_n) \
    X(dec) X(dec_ref) X(del) X(br_eq) X(br_ne) X(br_tag_eq) X(br_tag_ne) X(br_scalar) \
    X(dec2) X(inc_ret) X(st_jmp_mov1) X(st_jmp_mov2) X(st_jmp_mov3) X(st_jmp_mov4) \
    X(case_tag3) X(case_tag4) X(case_tag5) X(case_tag6) X(case_tag7) X(case_tag8)

/* the runtime record of a JIT function, shared by machine code, the bytecode interpreter and C++:
   its machine entry (0 while it runs as bytecode), bytecode and constant pool, a call counter for
   tiering, the machine address of its loop head (for on-stack replacement) and the machine stub
   that enters its bytecode, and the environment and options of the interpreter that compiled it
   (see `jit_apply_fast`). Until its first call, `code` is `link`, the bytecode of one `link`
   instruction. `consts` is written before `code`, so a reader that loads `code` first with
   acquire order sees the matching `consts`. */
typedef struct jit_rt { u64 native; const uint32_t * code; const u64 * consts; u64 count; u64 osr; u64 stub; u64 env; u64 opts; uint32_t link[2]; } jit_rt;
#define JIT_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define JIT_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)

#ifdef JIT_INTERP
/* The threaded interpreter: the same stencil bodies, with holes read from the bytecode. An
   instruction is the address of the handler of its op (`JIT_OPW` words), then one word per hole of
   the op (in hole order, without `CONTINUE`). `K` and `F` index the constant pool `kp`, `FN` is a function index and `TARGET` a word
   offset relative to the instruction. */
#include "stencil_ops.h"
typedef uint64_t u64;
#define PN __attribute__((preserve_none))
/* `mask` is a constant in each handler body, so operand offsets fold; its bit 31 says whether the op
   has a slot operand `A`, and its bit 30 whether the op only reads `fp[A]`, see `JIT_A_SRC`. Such an
   op receives `fp[A]` in `acc`. `base` is the frame that the current C activation of the interpreter
   entered: `ret` returns to C from `base` and to the caller's bytecode from every other frame, see
   `pcallN`. `acc` holds `fp[A]` of the previous instruction if that instruction falls through and has
   a slot operand `A`, see `JIT_A_IMM`, and is undefined otherwise.
   The high half of `mask` is 0, or the superinstruction whose first op is the body, see `fused_ops.h`. */
#define JIT_MFLAGS(name) ((u64)(JIT_MASK_##name | (jit_a_is_slot(JIT_OP_##name, JIT_MASK_##name) << 31) | (jit_a_is_src(JIT_OP_##name) << 30)))
#define JIT_ENTER_BODY(name, m) do { const u64 m_ = (m); \
    __attribute__((musttail)) return op_body_##name(fp, ip, m_, kp, base, (m_ >> 30) & 1 ? *(u64 *)((char *)fp + ip[JIT_OPW]) : acc); } while (0)
#define OP(name) \
    static inline __attribute__((always_inline)) PN u64 op_body_##name(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc); \
    PN u64 op_##name(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
        (void)mask_in; JIT_ENTER_BODY(name, JIT_MFLAGS(name)); } \
    static inline __attribute__((always_inline)) PN u64 op_body_##name(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc)
#define HOLE_WORD(hid) (ip[JIT_OPW + __builtin_popcount(mask & ((1u << (hid)) - 1))])
#define JIT_NUM_HOLES(mask) __builtin_popcount((mask) & 0x3fffffffu)
#define JIT_IWORDS(mask) (JIT_OPW + JIT_NUM_HOLES(mask))
#define IMM(h) ((uint32_t)HOLE_WORD(JIT_HOLE_##h))
#define SLOT(h) (*(u64 *)((char *)fp + IMM(h)))
#define OBJ(h) ((lean_object *)SLOT(h))
#define _JIT_K (kp[HOLE_WORD(JIT_HOLE_K)])
#define _JIT_F ((char *)kp[HOLE_WORD(JIT_HOLE_F)])
typedef PN u64 (*jit_handler)(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
#include "fused_ops.h"
#define JIT_FOP2(a, b) JIT_FOP_##a##__##b,
#define JIT_FOP3(a, b, c) JIT_FOP_##a##__##b##__##c,
enum { JIT_FOP_FIRST = JIT_OP_COUNT - 1, JIT_FUSED2(JIT_FOP2) JIT_FUSED3(JIT_FOP3) JIT_FOP_END };
#define JIT_DECL(n) PN u64 op_##n(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
#define JIT_DECL2(a, b) JIT_DECL(a##__##b)
#define JIT_DECL3(a, b, c) JIT_DECL(a##__##b##__##c)
JIT_OPS(JIT_DECL) JIT_FUSED2(JIT_DECL2) JIT_FUSED3(JIT_DECL3)
extern const jit_handler jit_handlers[];
extern jit_rt * jit_rt_table;
extern u64 jit_tier_threshold;
void jit_tier_up(jit_rt * rt);
u64 jit_link_call(jit_rt * rt, u64 * fp);
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
__attribute__((noreturn, cold)) void jit_stack_overflow(void);
extern void * const jit_cstub_table[];
/* a callee runs as machine code once it has some; machine code reads only `fp`, the first argument
   (`r12`) under `preserve_none`, so a handler can tail call it through the handler type */
#define JIT_RT_FN() (&jit_rt_table[HOLE_WORD(JIT_HOLE_FN)])
#define JIT_A_IMM_CASE(n) case JIT_OP_##n:
static inline uint32_t jit_a_is_slot(unsigned op, uint32_t mask) {
    if (!(mask & 1)) return 0;
    switch (op) { JIT_A_IMM(JIT_A_IMM_CASE) return 0; default: return 1; }
}
static inline uint32_t jit_a_is_src(unsigned op) {
    switch (op) { JIT_A_SRC(JIT_A_IMM_CASE) return 1; default: return 0; }
}
static inline __attribute__((always_inline)) u64 jit_undef(void) { u64 x; __asm__("" : "=r"(x)); return x; }
typedef jit_handler __attribute__((aligned(4))) jit_handler_u4;
/* the mask argument of a dispatch is unused: an undefined value in the register of that argument (`r14`
   under `preserve_none`) costs no instruction */
#define JIT_UNDEF_MASK(v) register u64 v __asm__("r14"); __asm__("" : "=r"(v))
#define JIT_DISPATCH_ACC(nip, a) do { const uint32_t * nip_ = (nip); JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return (*(const jit_handler_u4 *)nip_)(fp, nip_, undef_, kp, base, (a)); } while (0)
#define JIT_DISPATCH(nip) JIT_DISPATCH_ACC(nip, jit_undef())
/* in a superinstruction, the handler of the next instruction is known */
#define JIT_NEXT_CASE2(a, b) case JIT_FOP_##a##__##b: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##b(fp, nx_, undef_, kp, base, acc_); }
#define JIT_NEXT_CASE3(a, b, c) case JIT_FOP_##a##__##b##__##c: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##b##__##c(fp, nx_, undef_, kp, base, acc_); }
#define NEXT() do { const uint32_t * nx_ = ip + JIT_IWORDS(mask); \
    u64 acc_ = ((mask >> 30) & 3) == 3 ? acc : ((mask >> 31) & 1) ? SLOT(A) : jit_undef(); \
    switch ((unsigned)(mask >> 32)) { JIT_FUSED2(JIT_NEXT_CASE2) JIT_FUSED3(JIT_NEXT_CASE3) default: break; } \
    JIT_DISPATCH_ACC(nx_, acc_); } while (0)
#define GOTO() JIT_DISPATCH(ip + (int32_t)HOLE_WORD(JIT_HOLE_TARGET))
#define ACC acc
#define _JIT_FN(x) ({ const jit_rt * rt_ = JIT_RT_FN(); rt_->native ? ((PN u64 (*)(u64 *))rt_->native)(x) \
    : ({ u64 * x_ = (x); const uint32_t * c_ = JIT_RT_CODE(rt_); jit_interp_enter(x_, c_, 0, JIT_RT_CONSTS(rt_), x_, 0); }); })
/* a tail call keeps the frame, and with it `base` and the return record */
#define JIT_TAILCALL(x) do { const jit_rt * rt_ = JIT_RT_FN(); \
    if (rt_->native) { __attribute__((musttail)) return ((jit_handler)rt_->native)((x), ip, 0, kp, base, 0); } \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); \
    JIT_DISPATCH(c_); } while (0)
/* returns from bytecode called by `pcallN`, see `JIT_RECORD` */
#define JIT_RETURN(v) do { u64 v_ = (v); if (fp == base) return v_; \
    u64 * r_ = fp - JIT_RECORD / 8; fp = (u64 *)r_[0]; kp = (const u64 *)r_[1]; *(u64 *)r_[3] = v_; \
    JIT_DISPATCH_ACC((const uint32_t *)r_[2], v_); } while (0)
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
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
extern PN u64 _JIT_CONTINUE(u64 * fp);
extern PN u64 _JIT_TARGET(u64 * fp);

#define IMM(h) ((uint32_t)(uintptr_t)(_JIT_##h))
#define SLOT(h) (*(u64 *)((char *)fp + (uintptr_t)(_JIT_##h)))
#define OBJ(h) ((lean_object *)SLOT(h))
#define NEXT() __attribute__((musttail)) return _JIT_CONTINUE(fp)
#define JIT_TAILCALL(x) __attribute__((musttail)) return _JIT_FN(x)
#define GOTO() __attribute__((musttail)) return _JIT_TARGET(fp)
/* machine code never contains the ops that read `acc` */
#define ACC (*(volatile u64 *)fp)
/* records the end of the current frame, see `JIT_STACK_SIZE`; `E` is the frame size in bytes */
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))
#endif
