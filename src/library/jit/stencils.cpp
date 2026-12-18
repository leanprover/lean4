/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The handlers of the bytecode interpreter for λRC IR, a threaded interpreter.

An instruction is the address of the handler of its op (`JIT_OPW` words), then one word per operand
of the op, in the order of `jit_hole`. `OP(name, operands..)` defines the handler `op_name` and
the operand mask `jit_mask_name` of the op `name`; the operand `A` is written `A` if it is a slot,
`A_SRC` if it is a slot that the op only reads, and `A_IMM` if it is an immediate. Handlers have
the `preserve_none` calling convention and continue with a `musttail` call of the handler of the
next instruction (`NEXT`), of a branch target (`GOTO`) or of a callee. In a body, `SLOT(h)` is the
slot `fp[h]` of the operand `h`, `IMM(h)` its value, `OBJ(h)` the object in `fp[h]` and `POOL(h)` the
constant pool entry `kp[h]`.

`fp` points at the frame of the current function on the value stack: one 8-byte slot per IR
variable, followed by temporaries. `kp` is the constant pool of the current function. `base` is the
frame that the current C activation of the interpreter entered: `ret` returns to C from `base` and
to the caller's bytecode from every other frame, see `pcallN`. `acc` holds `fp[A]` of the previous
instruction if that instruction falls through and has a slot operand `A`, and is undefined otherwise;
an op with a slot operand `A_SRC` receives `fp[A]` in `acc`. `mask` is a constant in each handler
body, so operand offsets fold. Its high half is 0, or the superinstruction whose first op is the
body, see `fused_ops.h`.
*/
#include "jit_platform.h"
#ifdef LEAN_JIT_SUPPORTED
#include <lean/lean.h>
#include <string.h>
#include <tuple>
#include <type_traits>
#include <utility>
#include "stencils_common.h"

namespace jit_operand {
enum : u64 {
    A = (1u << JIT_HOLE_A) | JIT_SLOT_A, A_SRC = (1u << JIT_HOLE_A) | JIT_SLOT_A | JIT_SRC_A, A_IMM = 1u << JIT_HOLE_A,
    B = 1u << JIT_HOLE_B, C = 1u << JIT_HOLE_C, D = 1u << JIT_HOLE_D, E = 1u << JIT_HOLE_E,
    X0 = 1u << JIT_HOLE_X0, X1 = 1u << JIT_HOLE_X1, X2 = 1u << JIT_HOLE_X2, X3 = 1u << JIT_HOLE_X3,
    X4 = 1u << JIT_HOLE_X4, X5 = 1u << JIT_HOLE_X5, X6 = 1u << JIT_HOLE_X6, X7 = 1u << JIT_HOLE_X7,
    X8 = 1u << JIT_HOLE_X8, X9 = 1u << JIT_HOLE_X9, X10 = 1u << JIT_HOLE_X10, X11 = 1u << JIT_HOLE_X11,
    X12 = 1u << JIT_HOLE_X12, X13 = 1u << JIT_HOLE_X13, X14 = 1u << JIT_HOLE_X14, X15 = 1u << JIT_HOLE_X15,
    K = 1u << JIT_HOLE_K, F = 1u << JIT_HOLE_F, FN = 1u << JIT_HOLE_FN, TARGET = 1u << JIT_HOLE_TARGET
};
}
template <class... T> constexpr u64 jit_operands(T... t) { return (u64(0) | ... | u64(t)); }

#define JIT_SIG u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc
#define JIT_BODY static inline __attribute__((always_inline)) PN u64
/* the handler of op `name` runs the body with the mask `m`; an op with a slot operand `A_SRC` loads
   `fp[A]` into `acc` unless the previous instruction left it there, see `NEXT` */
#define JIT_ENTER_BODY(name, m) do { const u64 m_ = (m); \
    __attribute__((musttail)) return op_body_##name(fp, ip, m_, kp, base, (m_ >> 30) & 1 ? *(u64 *)((char *)fp + ip[JIT_OPW]) : acc); } while (0)
#define OP(name, ...) \
    static constexpr u64 jit_mask_##name = [] { using namespace jit_operand; return jit_operands(__VA_ARGS__); }(); \
    JIT_BODY op_body_##name(JIT_SIG); \
    PN u64 op_##name(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
        (void)mask_in; JIT_ENTER_BODY(name, jit_mask_##name); } \
    JIT_BODY op_body_##name(JIT_SIG)
#define HOLE_WORD(hid) (ip[JIT_OPW + __builtin_popcount(mask & ((1u << (hid)) - 1))])
#define JIT_IWORDS(mask) (JIT_OPW + JIT_NUM_HOLES(mask))
#define IMM(h) ((uint32_t)HOLE_WORD(JIT_HOLE_##h))
#define SLOT(h) (*(u64 *)((char *)fp + IMM(h)))
#define OBJ(h) ((lean_object *)SLOT(h))
/* the constant pool entry of the operand `K` or `F` */
#define POOL(h) (kp[HOLE_WORD(JIT_HOLE_##h)])
#define ACC acc
static inline __attribute__((always_inline)) u64 jit_undef() { u64 x; __asm__("" : "=r"(x)); return x; }
typedef jit_handler __attribute__((aligned(4))) jit_handler_u4;
/* The mask argument of a dispatch is unused. On x86-64, an undefined value in the register of that
   argument (`r14` under `preserve_none`) costs no instruction. */
#if defined(__x86_64__)
#define JIT_UNDEF_MASK(v) register u64 v __asm__("r14"); __asm__("" : "=r"(v))
#else
#define JIT_UNDEF_MASK(v) u64 v = jit_undef()
#endif
#define JIT_DISPATCH_ACC(nip, a) do { const uint32_t * nip_ = (nip); JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return (*(const jit_handler_u4 *)nip_)(fp, nip_, undef_, kp, base, (a)); } while (0)
#define JIT_DISPATCH(nip) JIT_DISPATCH_ACC(nip, jit_undef())
/* in a superinstruction, the handler of the next instruction is known */
#define JIT_NEXT_CASE2(a, b) case JIT_FOP_##a##__##b: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##b(fp, nx_, undef_, kp, base, acc_); }
#define JIT_NEXT_CASE3(a, b, c) case JIT_FOP_##a##__##b##__##c: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##b##__##c(fp, nx_, undef_, kp, base, acc_); }
#define JIT_NEXT_CASEH(a, h) case JIT_FOP_##a##__then__##h: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##h(fp, nx_, undef_, kp, base, acc_); }
#define NEXT() do { const uint32_t * nx_ = ip + JIT_IWORDS(mask); \
    u64 acc_ = ((mask >> 30) & 3) == 3 ? acc : ((mask >> 31) & 1) ? SLOT(A) : jit_undef(); \
    switch ((unsigned)(mask >> 32)) { JIT_FUSED2(JIT_NEXT_CASE2) JIT_FUSED3(JIT_NEXT_CASE3) JIT_HFUSED(JIT_NEXT_CASEH) default: break; } \
    JIT_DISPATCH_ACC(nx_, acc_); } while (0)
/* in `a__to__h`, the handler of the jump target is `h` */
#define JIT_GOTO_CASE(a, h) case JIT_FOP_##a##__to__##h: { JIT_UNDEF_MASK(undef_); \
    __attribute__((musttail)) return op_##h(fp, nx_, undef_, kp, base, jit_undef()); }
#define GOTO() do { const uint32_t * nx_ = ip + (int32_t)HOLE_WORD(JIT_HOLE_TARGET); \
    switch ((unsigned)(mask >> 32)) { JIT_JFUSED(JIT_GOTO_CASE) default: break; } \
    JIT_DISPATCH(nx_); } while (0)
#define JIT_RT_FN() (&jit_rt_table[HOLE_WORD(JIT_HOLE_FN)])
/* a call of the function `FN` on the frame `x` */
#define JIT_CALL(x) ({ const jit_rt * rt_ = JIT_RT_FN(); \
    u64 * x_ = (x); const uint32_t * c_ = JIT_RT_CODE(rt_); jit_interp_enter(x_, c_, 0, JIT_RT_CONSTS(rt_), x_, 0); })
/* a tail call keeps the frame, and with it `base` and the return record */
#define JIT_TAILCALL() do { const jit_rt * rt_ = JIT_RT_FN(); \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); \
    JIT_DISPATCH(c_); } while (0)
/* returns from bytecode called by `pcallN`, see `JIT_RECORD` */
#define JIT_RETURN(v) do { u64 v_ = (v); if (fp == base) return v_; \
    u64 * r_ = fp - JIT_RECORD / 8; fp = (u64 *)r_[0]; kp = (const u64 *)r_[1]; *(u64 *)r_[3] = v_; \
    JIT_DISPATCH_ACC((const uint32_t *)r_[2], v_); } while (0)
/* records the end of the current frame in the value stack header; `E` is the frame size in bytes */
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))
static inline double jit_f64(u64 v) { double d; memcpy(&d, &v, 8); return d; }
static inline float jit_f32(u64 v) { float f; uint32_t w = (uint32_t)v; memcpy(&f, &w, 4); return f; }
static inline u64 jit_of_f64(double d) { u64 v; memcpy(&v, &d, 8); return v; }
static inline u64 jit_of_f32(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
#define F64(h) jit_f64(SLOT(h))
#define F32(h) jit_f32(SLOT(h))
#define SET_F64(h, v) (SLOT(h) = jit_of_f64(v))
#define SET_F32(h, v) (SLOT(h) = jit_of_f32(v))
/* every handler, so that a handler can continue with any other */
#define JIT_DECL(n) extern "C" PN u64 op_##n(JIT_SIG);
#define JIT_DECL_INLINE(n) extern "C" inline PN u64 op_##n(JIT_SIG);
#define JIT_DECL_EXT(f) JIT_EXT_VARIANTS(JIT_DECL_INLINE, f)
#define JIT_DECL2(a, b) JIT_DECL(a##__##b)
#define JIT_DECL3(a, b, c) JIT_DECL(a##__##b##__##c)
#define JIT_DECLJ(a, h) JIT_DECL(a##__to__##h)
#define JIT_DECLH(a, h) JIT_DECL(a##__then__##h)
JIT_OPS(JIT_DECL) JIT_EXT_FNS(JIT_DECL_EXT) JIT_FUSED2(JIT_DECL2) JIT_FUSED3(JIT_DECL3) JIT_JFUSED(JIT_DECLJ) JIT_HFUSED(JIT_DECLH)
#define JIT_XS1 X0
#define JIT_XS2 JIT_XS1, X1
#define JIT_XS3 JIT_XS2, X2
#define JIT_XS4 JIT_XS3, X3
#define JIT_XS5 JIT_XS4, X4
#define JIT_XS6 JIT_XS5, X5
#define JIT_XS7 JIT_XS6, X6
#define JIT_XS8 JIT_XS7, X7
#define JIT_XS9 JIT_XS8, X8
#define JIT_XS10 JIT_XS9, X9
#define JIT_XS11 JIT_XS10, X10
#define JIT_XS12 JIT_XS11, X11

/* moves */
OP(mov, A, B)     { SLOT(A) = SLOT(B); NEXT(); }
OP(movi, A, B)    { SLOT(A) = IMM(B); NEXT(); }
OP(movk, A, K)    { SLOT(A) = POOL(K); NEXT(); }
/* `*(T*)K`: native constants */
OP(ldabs64, A, K) { SLOT(A) = *(u64 *)POOL(K); NEXT(); }
OP(ldabs32, A, K) { SLOT(A) = *(uint32_t *)POOL(K); NEXT(); }
OP(ldabs16, A, K) { SLOT(A) = *(uint16_t *)POOL(K); NEXT(); }
OP(ldabs8, A, K)  { SLOT(A) = *(uint8_t *)POOL(K); NEXT(); }

/* object fields: `fp[A] = *(T*)(fp[B] + C)` and `*(T*)(fp[A] + B) = fp[C]` */
OP(load64, A, B, C) { SLOT(A) = *(u64 *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load32, A, B, C) { SLOT(A) = *(uint32_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load16, A, B, C) { SLOT(A) = *(uint16_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load8, A, B, C)  { SLOT(A) = *(uint8_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(store64, A_SRC, B, C) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); NEXT(); }
OP(store32, A_SRC, B, C) { *(uint32_t *)((char *)SLOT(A) + IMM(B)) = (uint32_t)SLOT(C); NEXT(); }
OP(store16, A_SRC, B, C) { *(uint16_t *)((char *)SLOT(A) + IMM(B)) = (uint16_t)SLOT(C); NEXT(); }
OP(store8, A_SRC, B, C)  { *(uint8_t *)((char *)SLOT(A) + IMM(B)) = (uint8_t)SLOT(C); NEXT(); }
/* `fp[A] = lean_ctor_get(fp[B], C)` fused with `lean_inc` of the result */
OP(proj_inc, A, B, C) {
    lean_object * o = *(lean_object **)((char *)SLOT(B) + IMM(C));
    lean_inc(o);
    SLOT(A) = (u64)o;
    NEXT();
}

/* constructors */
OP(alloc_ctor, A, B, C, D) { SLOT(A) = (u64)lean_alloc_ctor(IMM(B), IMM(C), IMM(D)); NEXT(); }
OP(set_tag, A_SRC, B)    { lean_ctor_set_tag(OBJ(A), (uint8_t)IMM(B)); NEXT(); }
OP(reset, A, B, C) {
    lean_object * o = OBJ(B);
    if (lean_is_exclusive(o)) {
        unsigned n = IMM(C);
        for (unsigned i = 0; i < n; i++)
            lean_ctor_release(o, i);
        SLOT(A) = (u64)o;
    } else {
        lean_dec_ref(o);
        SLOT(A) = (u64)lean_box(0);
    }
    NEXT();
}

/* reference counting */
OP(inc, A_SRC)       { lean_inc(OBJ(A)); NEXT(); }
OP(inc_n, A_SRC, B)     { lean_inc_n(OBJ(A), IMM(B)); NEXT(); }
OP(inc_ref, A_SRC)   { lean_inc_ref(OBJ(A)); NEXT(); }
OP(inc_ref_n, A_SRC, B) { lean_inc_ref_n(OBJ(A), IMM(B)); NEXT(); }
OP(dec, A_SRC)       { lean_dec(OBJ(A)); NEXT(); }
OP(dec_ref, A_SRC)   { lean_dec_ref(OBJ(A)); NEXT(); }
OP(del, A_SRC)       { lean_del_object(OBJ(A)); NEXT(); }
OP(is_shared, A, B)     { SLOT(A) = !lean_is_exclusive(OBJ(B)); NEXT(); }
OP(is_tagged_ptr, A, B) { SLOT(A) = !lean_is_scalar(OBJ(B)); NEXT(); }
OP(box, A, B)   { SLOT(A) = (u64)lean_box(SLOT(B)); NEXT(); }
OP(unbox, A, B) { SLOT(A) = lean_unbox(OBJ(B)); NEXT(); }

/* control */
OP(jmp, TARGET)       { GOTO(); }
OP(br_eq, A_SRC, B, TARGET)     { if (SLOT(A) == IMM(B)) GOTO(); NEXT(); }
OP(br_ne, A_SRC, B, TARGET)     { if (SLOT(A) != IMM(B)) GOTO(); NEXT(); }
OP(br_tag_eq, A_SRC, B, TARGET) { if (lean_obj_tag(OBJ(A)) == IMM(B)) GOTO(); NEXT(); }
OP(br_tag_ne, A_SRC, B, TARGET) { if (lean_obj_tag(OBJ(A)) != IMM(B)) GOTO(); NEXT(); }
/* `reuse`: branch to the allocation if `reset` released nothing */
OP(br_scalar, A_SRC, TARGET) { if (lean_is_scalar(OBJ(A))) GOTO(); NEXT(); }
/* the same ops with the operand `A` (or `B` of `is_shared`, `is_tagged_ptr`, `unbox`) in `acc`, which
   the previous instruction wrote */
OP(br_eq_r, B, TARGET)     { if (ACC == IMM(B)) GOTO(); NEXT(); }
OP(br_ne_r, B, TARGET)     { if (ACC != IMM(B)) GOTO(); NEXT(); }
OP(br_tag_eq_r, B, TARGET) { if (lean_obj_tag((lean_object *)ACC) == IMM(B)) GOTO(); NEXT(); }
OP(br_tag_ne_r, B, TARGET) { if (lean_obj_tag((lean_object *)ACC) != IMM(B)) GOTO(); NEXT(); }
OP(br_scalar_r, TARGET) { if (lean_is_scalar((lean_object *)ACC)) GOTO(); NEXT(); }
OP(inc_r)       { lean_inc((lean_object *)ACC); NEXT(); }
OP(inc_ref_r)   { lean_inc_ref((lean_object *)ACC); NEXT(); }
OP(dec_r)       { lean_dec((lean_object *)ACC); NEXT(); }
OP(dec_ref_r)   { lean_dec_ref((lean_object *)ACC); NEXT(); }
OP(load64_r, A, C)  { SLOT(A) = *(u64 *)((char *)ACC + IMM(C)); NEXT(); }
OP(load8_r, A, C)   { SLOT(A) = *(uint8_t *)((char *)ACC + IMM(C)); NEXT(); }
OP(store64_r, B, C) { *(u64 *)((char *)ACC + IMM(B)) = SLOT(C); NEXT(); }
OP(store8_r, B, C)  { *(uint8_t *)((char *)ACC + IMM(B)) = (uint8_t)SLOT(C); NEXT(); }
OP(is_shared_r, A)     { SLOT(A) = !lean_is_exclusive((lean_object *)ACC); NEXT(); }
OP(is_tagged_ptr_r, A) { SLOT(A) = !lean_is_scalar((lean_object *)ACC); NEXT(); }
OP(unbox_r, A)         { SLOT(A) = lean_unbox((lean_object *)ACC); NEXT(); }
OP(ret, A)       { JIT_RETURN(SLOT(A)); }
OP(reti, A_IMM)      { JIT_RETURN(IMM(A)); }
OP(ret_r)     { JIT_RETURN(ACC); }
OP(unreachable) { lean_internal_panic_unreachable(); }

/* calls of JIT functions; the callee frame starts at byte offset B */
OP(call, A, B, FN) {
    SLOT(A) = JIT_CALL((u64 *)((char *)fp + IMM(B)));
    NEXT();
}
OP(tailcall, FN) { JIT_TAILCALL(); }
#define CA_LD1 u64 a0 = SLOT(X0);
#define CA_LD2 CA_LD1 u64 a1 = SLOT(X1);
#define CA_LD3 CA_LD2 u64 a2 = SLOT(X2);
#define CA_LD4 CA_LD3 u64 a3 = SLOT(X3);
#define CA_LD5 CA_LD4 u64 a4 = SLOT(X4);
#define CA_LD6 CA_LD5 u64 a5 = SLOT(X5);
#define CA_LD7 CA_LD6 u64 a6 = SLOT(X6);
#define CA_LD8 CA_LD7 u64 a7 = SLOT(X7);
#define CA_ST1(p) (p)[0] = a0;
#define CA_ST2(p) CA_ST1(p) (p)[1] = a1;
#define CA_ST3(p) CA_ST2(p) (p)[2] = a2;
#define CA_ST4(p) CA_ST3(p) (p)[3] = a3;
#define CA_ST5(p) CA_ST4(p) (p)[4] = a4;
#define CA_ST6(p) CA_ST5(p) (p)[5] = a5;
#define CA_ST7(p) CA_ST6(p) (p)[6] = a6;
#define CA_ST8(p) CA_ST7(p) (p)[7] = a7;
/* `pcallN` calls bytecode without a C call: it writes the return record (see `JIT_RECORD`) and
   continues with the callee, whose `ret` continues with the caller. The arguments `fp[X0] ..` go to
   the callee frame at byte offset `B`. */
#define PCALL(k) OP(pcall##k, A, B, JIT_XS##k, FN) { \
    u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) \
    const jit_rt * rt_ = JIT_RT_FN(); \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); fp = cfp; \
    JIT_DISPATCH(c_); }
/* `pcallselfN`: a call of the current function, whose head is `TARGET` */
#define PCALLSELF(k) OP(pcallself##k, A, B, JIT_XS##k, TARGET) { \
    u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    fp = cfp; GOTO(); }
#define CALLS(k) PCALL(k) PCALLSELF(k)
CALLS(1) CALLS(2) CALLS(3) CALLS(4) CALLS(5) CALLS(6) CALLS(7) CALLS(8)

/* closures */
OP(apply_n, A, B, C, D, E) {
    SYNC();
    SLOT(A) = (u64)lean_apply_n(OBJ(B), IMM(C), (lean_object **)((char *)fp + IMM(D)));
    NEXT();
}
/* `papplyN`: the application of a closure `f` of a JIT function to all its missing arguments `as`
   enters the function's bytecode like `pcallN`, if the closure belongs to the environment and options
   of the current interpreter (words 4 and 5 of the value stack header). The fixed arguments of `f`
   are `[index, env, opts, args...]`, see `jit_call_closure`. The closure is consumed as by
   `lean_apply_n`. */
#define JIT_APPLY_FAST(k, ...) do { \
    lean_object * f_ = OBJ(B); \
    if (lean_is_scalar(f_)) break; \
    unsigned ar_ = lean_closure_arity(f_), nf_ = lean_closure_num_fixed(f_); \
    if (ar_ != nf_ + k || ar_ > 16 || lean_closure_fun(f_) != jit_cstub_table[ar_]) break; \
    lean_object ** fx_ = lean_closure_arg_cptr(f_); \
    const u64 * hdr_ = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)); \
    if ((u64)fx_[1] != hdr_[4] || (u64)fx_[2] != hdr_[5]) break; \
    jit_rt * rt_ = &jit_rt_table[lean_unbox(fx_[0])]; \
    u64 * cfp = (u64 *)((char *)fp + IMM(E)); \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 as_[] = { __VA_ARGS__ }; \
    for (unsigned i = 3; i < nf_; i++) cfp[i - 3] = (u64)fx_[i]; \
    for (unsigned i = 0; i < k; i++) cfp[nf_ - 3 + i] = as_[i]; \
    if (lean_is_exclusive(f_)) { lean_dec(fx_[1]); lean_dec(fx_[2]); lean_free_object(f_); } \
    else { for (unsigned i = 3; i < nf_; i++) lean_inc(fx_[i]); lean_dec_ref(f_); } \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); fp = cfp; \
    JIT_DISPATCH(c_); } while (0)
#define APPLY(k, ...) \
    OP(papply_##k, A, B, E, JIT_XS##k) { JIT_APPLY_FAST(k, CA_SLOTS##k); SYNC(); SLOT(A) = (u64)lean_apply_##k(OBJ(B), __VA_ARGS__); NEXT(); }
#define CA_SLOTS1 SLOT(X0)
#define CA_SLOTS2 CA_SLOTS1, SLOT(X1)
#define CA_SLOTS3 CA_SLOTS2, SLOT(X2)
#define CA_SLOTS4 CA_SLOTS3, SLOT(X3)
APPLY(1, OBJ(X0))
APPLY(2, OBJ(X0), OBJ(X1))
APPLY(3, OBJ(X0), OBJ(X1), OBJ(X2))
APPLY(4, OBJ(X0), OBJ(X1), OBJ(X2), OBJ(X3))

/* `fp[A] = lean_alloc_closure(K, B, C)` */
OP(alloc_closure, A, B, C, K) { SLOT(A) = (u64)lean_alloc_closure((void *)POOL(K), IMM(B), IMM(C)); NEXT(); }

/* stores the environment and options of the current interpreter (words 4 and 5 of the value stack
   header) as the fixed arguments 1 and 2 of the closure `fp[A]`, see `jit_call_closure` */
OP(set_ctx, A_SRC) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    lean_object ** fx = lean_closure_arg_cptr((lean_object *)ACC);
    lean_inc((lean_object *)hdr[4]);
    lean_inc((lean_object *)hdr[5]);
    fx[1] = (lean_object *)hdr[4];
    fx[2] = (lean_object *)hdr[5];
    NEXT();
}

/* a constant load: `B` indexes the constant table of the current interpreter, whose address and
   length are in words 1 and 3 of the value stack header; entries are `{loaded, value}` pairs */
OP(ldconst, A, B, E, K, F) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    const u64 * t = (const u64 *)hdr[1] + 2 * (u64)IMM(B);
    if (__builtin_expect(IMM(B) < hdr[3] && t[0] != 0, 1)) {
        SLOT(A) = t[1];
        NEXT();
    }
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))POOL(F))(POOL(K), fp);
    NEXT();
}

/* The bytecode of a function without bytecode, inside its `jit_rt`: enters the code of the function
   if it has some by now, else calls the function through the tree interpreter, which counts the call
   and links the function at `LEAN_JIT_LINK_THRESHOLD` calls. */
OP(link) {
    jit_rt * rt = (jit_rt *)((char *)ip - offsetof(jit_rt, link));
    const uint32_t * c = JIT_RT_CODE(rt);
    if (c != rt->link) { kp = JIT_RT_CONSTS(rt); JIT_DISPATCH(c); }
    JIT_RETURN(jit_link_call(rt, fp));
}

/* `*K += 1`: execution counter of `LEAN_JIT_STATS` */
OP(count, K) { (*(u64 *)POOL(K))++; NEXT(); }

/* `fp[A] = F(K, fp)`: calls of C++ helpers with a call-site record */
OP(helper, A, E, K, F) {
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))POOL(F))(POOL(K), fp);
    NEXT();
}

/* Coarse ops: one op per IR instruction, operands in the instruction.
   `jmp_movN`/`tailcall_movN`: the parallel move `fp[Xi] = fp[X(i+8)]` for `i < N`, then the jump or
   the tail call.
   `ctorN`: a constructor with tag B, N object fields `fp[Xi]` and C bytes of scalars. `reuseN`:
   the same in the cell of `fp[B]` unless it is a scalar, with tag `C & 0xff`, setting the tag if
   `C >> 8`, and D bytes of scalars. */
/* `ldkN`: `fp[Xi] = X(i+8)` for `i < N`, the constants that a function writes on entry */
OP(ldk1, X0, X8) { SLOT(X0) = IMM(X8); NEXT(); }
OP(ldk2, X0, X1, X8, X9) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); NEXT(); }
OP(ldk3, X0, X1, X2, X8, X9, X10) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); NEXT(); }
OP(ldk4, X0, X1, X2, X3, X8, X9, X10, X11) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); NEXT(); }
OP(ldk5, X0, X1, X2, X3, X4, X8, X9, X10, X11, X12) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); NEXT(); }
OP(ldk6, X0, X1, X2, X3, X4, X5, X8, X9, X10, X11, X12, X13) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); NEXT(); }
OP(ldk7, X0, X1, X2, X3, X4, X5, X6, X8, X9, X10, X11, X12, X13, X14) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14); NEXT(); }
OP(ldk8, X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14); SLOT(X7) = IMM(X15); NEXT(); }
/* two fields of one object: `fp[A] = *(u64*)(fp[B] + C)`, `fp[X0] = *(u64*)(fp[B] + X1)` */
OP(load64x2, A, B, C, X0, X1) { char * o = (char *)SLOT(B); u64 a = *(u64 *)(o + IMM(C)), b = *(u64 *)(o + IMM(X1)); SLOT(A) = a; SLOT(X0) = b; NEXT(); }
/* superinstructions from the op pair profile */
OP(dec2, A_SRC, B) { lean_dec(OBJ(A)); lean_dec(OBJ(B)); NEXT(); }
OP(inc_ret, A_SRC) { lean_object * o = OBJ(A); lean_inc(o); JIT_RETURN((u64)o); }
OP(ldconst_inc, A, B, E, K, F) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    const u64 * t = (const u64 *)hdr[1] + 2 * (u64)IMM(B);
    lean_object * o;
    if (__builtin_expect(IMM(B) < hdr[3] && t[0] != 0, 1)) {
        o = (lean_object *)t[1];
    } else {
        SYNC();
        o = (lean_object *)((u64 (*)(u64, u64 *))POOL(F))(POOL(K), fp);
    }
    lean_inc(o);
    SLOT(A) = (u64)o;
    NEXT();
}
OP(st_jmp_mov1, A_SRC, B, C, X0, X8, TARGET) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); SLOT(X0) = v0; GOTO(); }
OP(st_jmp_mov2, A_SRC, B, C, X0, X1, X8, X9, TARGET) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(st_jmp_mov3, A_SRC, B, C, X0, X1, X2, X8, X9, X10, TARGET) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(st_jmp_mov4, A_SRC, B, C, X0, X1, X2, X3, X8, X9, X10, X11, TARGET) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
/* `case_tagN`: jumps by the tag `t` of `fp[A]` to the word offset `Xt` if `t < N`, else continues. */
OP(case_tag3, A_SRC, X0, X1, X2) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 3) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag4, A_SRC, X0, X1, X2, X3) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 4) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag5, A_SRC, X0, X1, X2, X3, X4) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 5) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag6, A_SRC, X0, X1, X2, X3, X4, X5) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 6) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag7, A_SRC, X0, X1, X2, X3, X4, X5, X6) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 7) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag8, A_SRC, X0, X1, X2, X3, X4, X5, X6, X7) {
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 8) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(is_shared_br, A, B, X0, TARGET) { u64 r = !lean_is_exclusive(OBJ(X0)); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(is_tagged_ptr_br, A, B, X0, TARGET) { u64 r = !lean_is_scalar(OBJ(X0)); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
/* the coarse ops with one operand in `acc`, see `use_acc`: `A` of `case_tagN_r`, `dec2_r`, `inc_ret_r`; `B` of
   `load64x2_r`, `proj_inc_r`; `X0` of `is_shared_br_r`, `is_tagged_ptr_br_r`; the first source `X8` of
   `jmp_movN_r`, `tailcall_movN_r` */
OP(proj_inc_r, A, C) { lean_object * o = *(lean_object **)((char *)ACC + IMM(C)); lean_inc(o); SLOT(A) = (u64)o; NEXT(); }
OP(load64x2_r, A, C, X0, X1) { char * o = (char *)ACC; u64 a = *(u64 *)(o + IMM(C)), b = *(u64 *)(o + IMM(X1)); SLOT(A) = a; SLOT(X0) = b; NEXT(); }
OP(dec2_r, B) { lean_dec((lean_object *)ACC); lean_dec(OBJ(B)); NEXT(); }
OP(inc_ret_r) { lean_object * o = (lean_object *)ACC; lean_inc(o); JIT_RETURN((u64)o); }
OP(is_shared_br_r, A, B, TARGET) { u64 r = !lean_is_exclusive((lean_object *)ACC); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(is_tagged_ptr_br_r, A, B, TARGET) { u64 r = !lean_is_scalar((lean_object *)ACC); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(case_tag3_r, X0, X1, X2) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 3) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag4_r, X0, X1, X2, X3) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 4) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag5_r, X0, X1, X2, X3, X4) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 5) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag6_r, X0, X1, X2, X3, X4, X5) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 6) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag7_r, X0, X1, X2, X3, X4, X5, X6) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 7) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(case_tag8_r, X0, X1, X2, X3, X4, X5, X6, X7) {
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 8) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
}
OP(jmp_mov1_r, X0, TARGET) { u64 v0 = ACC; SLOT(X0) = v0; GOTO(); }
OP(jmp_mov2_r, X0, X1, X9, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(jmp_mov3_r, X0, X1, X2, X9, X10, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(jmp_mov4_r, X0, X1, X2, X3, X9, X10, X11, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
OP(jmp_mov5_r, X0, X1, X2, X3, X4, X9, X10, X11, X12, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; GOTO(); }
OP(jmp_mov6_r, X0, X1, X2, X3, X4, X5, X9, X10, X11, X12, X13, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; GOTO(); }
OP(jmp_mov7_r, X0, X1, X2, X3, X4, X5, X6, X9, X10, X11, X12, X13, X14, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; GOTO(); }
OP(jmp_mov8_r, X0, X1, X2, X3, X4, X5, X6, X7, X9, X10, X11, X12, X13, X14, X15, TARGET) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; GOTO(); }
OP(tailcall_mov1_r, X0, FN) { u64 v0 = ACC; SLOT(X0) = v0; JIT_TAILCALL(); }
OP(tailcall_mov2_r, X0, X1, X9, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; JIT_TAILCALL(); }
OP(tailcall_mov3_r, X0, X1, X2, X9, X10, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; JIT_TAILCALL(); }
OP(tailcall_mov4_r, X0, X1, X2, X3, X9, X10, X11, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; JIT_TAILCALL(); }
OP(tailcall_mov5_r, X0, X1, X2, X3, X4, X9, X10, X11, X12, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; JIT_TAILCALL(); }
OP(tailcall_mov6_r, X0, X1, X2, X3, X4, X5, X9, X10, X11, X12, X13, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; JIT_TAILCALL(); }
OP(tailcall_mov7_r, X0, X1, X2, X3, X4, X5, X6, X9, X10, X11, X12, X13, X14, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; JIT_TAILCALL(); }
OP(tailcall_mov8_r, X0, X1, X2, X3, X4, X5, X6, X7, X9, X10, X11, X12, X13, X14, X15, FN) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; JIT_TAILCALL(); }
OP(jmp_mov1, X0, X8, TARGET) { u64 v0 = SLOT(X8); SLOT(X0) = v0; GOTO(); }
OP(jmp_mov2, X0, X1, X8, X9, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(jmp_mov3, X0, X1, X2, X8, X9, X10, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(jmp_mov4, X0, X1, X2, X3, X8, X9, X10, X11, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
OP(jmp_mov5, X0, X1, X2, X3, X4, X8, X9, X10, X11, X12, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; GOTO(); }
OP(jmp_mov6, X0, X1, X2, X3, X4, X5, X8, X9, X10, X11, X12, X13, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; GOTO(); }
OP(jmp_mov7, X0, X1, X2, X3, X4, X5, X6, X8, X9, X10, X11, X12, X13, X14, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; GOTO(); }
OP(jmp_mov8, X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; GOTO(); }
OP(tailcall_mov1, X0, X8, FN) { u64 v0 = SLOT(X8); SLOT(X0) = v0; JIT_TAILCALL(); }
OP(tailcall_mov2, X0, X1, X8, X9, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; JIT_TAILCALL(); }
OP(tailcall_mov3, X0, X1, X2, X8, X9, X10, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; JIT_TAILCALL(); }
OP(tailcall_mov4, X0, X1, X2, X3, X8, X9, X10, X11, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; JIT_TAILCALL(); }
OP(tailcall_mov5, X0, X1, X2, X3, X4, X8, X9, X10, X11, X12, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; JIT_TAILCALL(); }
OP(tailcall_mov6, X0, X1, X2, X3, X4, X5, X8, X9, X10, X11, X12, X13, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; JIT_TAILCALL(); }
OP(tailcall_mov7, X0, X1, X2, X3, X4, X5, X6, X8, X9, X10, X11, X12, X13, X14, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; JIT_TAILCALL(); }
OP(tailcall_mov8, X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; JIT_TAILCALL(); }
/* `pmovN`, `pmovN_r`, `st_pmovN`: `jmp_movN`, `jmp_movN_r`, `st_jmp_movN` whose jump lands at the next
   instruction */
#define PM_DST1 X0
#define PM_DST2 PM_DST1, X1
#define PM_DST3 PM_DST2, X2
#define PM_DST4 PM_DST3, X3
#define PM_DST5 PM_DST4, X4
#define PM_DST6 PM_DST5, X5
#define PM_DST7 PM_DST6, X6
#define PM_DST8 PM_DST7, X7
#define PM_SRC2 X9
#define PM_SRC3 PM_SRC2, X10
#define PM_SRC4 PM_SRC3, X11
#define PM_SRC5 PM_SRC4, X12
#define PM_SRC6 PM_SRC5, X13
#define PM_SRC7 PM_SRC6, X14
#define PM_SRC8 PM_SRC7, X15
#define PM_LD2 u64 v1 = SLOT(X9);
#define PM_LD3 PM_LD2 u64 v2 = SLOT(X10);
#define PM_LD4 PM_LD3 u64 v3 = SLOT(X11);
#define PM_LD5 PM_LD4 u64 v4 = SLOT(X12);
#define PM_LD6 PM_LD5 u64 v5 = SLOT(X13);
#define PM_LD7 PM_LD6 u64 v6 = SLOT(X14);
#define PM_LD8 PM_LD7 u64 v7 = SLOT(X15);
#define PM_ST1 SLOT(X0) = v0;
#define PM_ST2 PM_ST1 SLOT(X1) = v1;
#define PM_ST3 PM_ST2 SLOT(X2) = v2;
#define PM_ST4 PM_ST3 SLOT(X3) = v3;
#define PM_ST5 PM_ST4 SLOT(X4) = v4;
#define PM_ST6 PM_ST5 SLOT(X5) = v5;
#define PM_ST7 PM_ST6 SLOT(X6) = v6;
#define PM_ST8 PM_ST7 SLOT(X7) = v7;
#define PMOV(k) \
    OP(pmov##k, PM_DST##k, X8, PM_SRC##k) { u64 v0 = SLOT(X8); PM_LD##k PM_ST##k NEXT(); } \
    OP(pmov##k##_r, PM_DST##k, PM_SRC##k) { u64 v0 = ACC; PM_LD##k PM_ST##k NEXT(); }
OP(pmov1, X0, X8) { u64 v0 = SLOT(X8); PM_ST1 NEXT(); }
OP(pmov1_r, X0) { u64 v0 = ACC; PM_ST1 NEXT(); }
PMOV(2) PMOV(3) PMOV(4) PMOV(5) PMOV(6) PMOV(7) PMOV(8)
#define ST_PMOV(k) OP(st_pmov##k, A_SRC, B, C, PM_DST##k, X8, PM_SRC##k) { \
    *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); PM_LD##k PM_ST##k NEXT(); }
OP(st_pmov1, A_SRC, B, C, X0, X8) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); PM_ST1 NEXT(); }
ST_PMOV(2) ST_PMOV(3) ST_PMOV(4)
OP(ctor1, A, B, C, X0) { lean_object * o = lean_alloc_ctor(IMM(B), 1, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor2, A, B, C, X0, X1) { lean_object * o = lean_alloc_ctor(IMM(B), 2, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor3, A, B, C, X0, X1, X2) { lean_object * o = lean_alloc_ctor(IMM(B), 3, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor4, A, B, C, X0, X1, X2, X3) { lean_object * o = lean_alloc_ctor(IMM(B), 4, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor5, A, B, C, X0, X1, X2, X3, X4) { lean_object * o = lean_alloc_ctor(IMM(B), 5, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor6, A, B, C, X0, X1, X2, X3, X4, X5) { lean_object * o = lean_alloc_ctor(IMM(B), 6, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor7, A, B, C, X0, X1, X2, X3, X4, X5, X6) { lean_object * o = lean_alloc_ctor(IMM(B), 7, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor8, A, B, C, X0, X1, X2, X3, X4, X5, X6, X7) { lean_object * o = lean_alloc_ctor(IMM(B), 8, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); lean_ctor_set(o, 7, OBJ(X7)); SLOT(A) = (u64)o; NEXT(); }
OP(reuse1, A, B, C, D, X0) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 1, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse2, A, B, C, D, X0, X1) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 2, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse3, A, B, C, D, X0, X1, X2) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 3, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse4, A, B, C, D, X0, X1, X2, X3) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 4, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse5, A, B, C, D, X0, X1, X2, X3, X4) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 5, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse6, A, B, C, D, X0, X1, X2, X3, X4, X5) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 6, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse7, A, B, C, D, X0, X1, X2, X3, X4, X5, X6) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 7, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse8, A, B, C, D, X0, X1, X2, X3, X4, X5, X6, X7) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 8, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); lean_ctor_set(o, 7, OBJ(X7)); SLOT(A) = (u64)o; NEXT();
}

/* floats */
OP(box_float, A, B)   { SLOT(A) = (u64)lean_box_float(F64(B)); NEXT(); }
OP(unbox_float, A, B) { SET_F64(A, lean_unbox_float(OBJ(B))); NEXT(); }
OP(box_float32, A, B)   { SLOT(A) = (u64)lean_box_float32(F32(B)); NEXT(); }
OP(unbox_float32, A, B) { SET_F32(A, lean_unbox_float32(OBJ(B))); NEXT(); }

/* calls of native functions with integer-class arguments: `fp[A] = F(fp[X0], ..)`,
   with the result type `T` */
#define JIT_NC_XS0
#define JIT_NC_XS1 , JIT_XS1
#define JIT_NC_XS2 , JIT_XS2
#define JIT_NC_XS3 , JIT_XS3
#define JIT_NC_XS4 , JIT_XS4
#define JIT_NC_XS5 , JIT_XS5
#define JIT_NC_XS6 , JIT_XS6
#define JIT_NC_XS7 , JIT_XS7
#define JIT_NC_XS8 , JIT_XS8
#define JIT_NC_XS9 , JIT_XS9
#define JIT_NC_XS10 , JIT_XS10
#define JIT_NC_XS11 , JIT_XS11
#define JIT_NC_XS12 , JIT_XS12
#define NC_ARGS0
#define NC_ARGS1 SLOT(X0)
#define NC_ARGS2 NC_ARGS1, SLOT(X1)
#define NC_ARGS3 NC_ARGS2, SLOT(X2)
#define NC_ARGS4 NC_ARGS3, SLOT(X3)
#define NC_ARGS5 NC_ARGS4, SLOT(X4)
#define NC_ARGS6 NC_ARGS5, SLOT(X5)
#define NC_ARGS7 NC_ARGS6, SLOT(X6)
#define NC_ARGS8 NC_ARGS7, SLOT(X7)
#define NC_ARGS9 NC_ARGS8, SLOT(X8)
#define NC_ARGS10 NC_ARGS9, SLOT(X9)
#define NC_ARGS11 NC_ARGS10, SLOT(X10)
#define NC_ARGS12 NC_ARGS11, SLOT(X11)
#define NC_TYS0 void
#define NC_TYS1 u64
#define NC_TYS2 NC_TYS1, u64
#define NC_TYS3 NC_TYS2, u64
#define NC_TYS4 NC_TYS3, u64
#define NC_TYS5 NC_TYS4, u64
#define NC_TYS6 NC_TYS5, u64
#define NC_TYS7 NC_TYS6, u64
#define NC_TYS8 NC_TYS7, u64
#define NC_TYS9 NC_TYS8, u64
#define NC_TYS10 NC_TYS9, u64
#define NC_TYS11 NC_TYS10, u64
#define NC_TYS12 NC_TYS11, u64
#define NCALL(k, T, sfx) \
    OP(ncall##k##_##sfx, A, E, F JIT_NC_XS##k) { SYNC(); SLOT(A) = (u64)((T (*)(NC_TYS##k))POOL(F))(NC_ARGS##k); NEXT(); }
#define NCALLS(k) NCALL(k, u64, u64) NCALL(k, uint32_t, u32) NCALL(k, uint16_t, u16) NCALL(k, uint8_t, u8)
NCALLS(0) NCALLS(1) NCALLS(2) NCALLS(3) NCALLS(4) NCALLS(5) NCALLS(6)
NCALLS(7) NCALLS(8) NCALLS(9) NCALLS(10) NCALLS(11) NCALLS(12)

/* The ops of the functions `f` of `JIT_EXT_FNS`, see `JIT_EXT_VARIANTS`:
   - `ext_f`: `fp[A] = f(fp[X0], ..)`, or `f(fp[X0], ..)` if `f` returns nothing;
   - `extbr_f`: the same for a test `f` with integer-class parameters, then a jump to `TARGET` if
     `fp[A] == B`;
   - `ext_f_r0`, `ext_f_r1`, `extbr_f_r0`, `extbr_f_r1`: the same with the argument `X0` or `X1` in
     `acc`, for the functions of `JIT_EXT_ACC`, see `use_acc` in `ir_jit.h`.
   The ops of the functions of `JIT_EXT_SYNC`, which can run Lean code, record the end of the frame. */
#define JIT_EXT_SYNC(X) \
    X(lean_to_closure) X(lean_to_thunk) X(lean_to_task) X(lean_closure_fun) X(lean_closure_arity) \
    X(lean_closure_num_fixed) X(lean_closure_arg_cptr) X(lean_alloc_closure) X(lean_closure_get) \
    X(lean_closure_set) X(lean_closure_byte_size) X(lean_closure_data_byte_size) X(lean_mk_thunk) \
    X(lean_thunk_pure) X(lean_thunk_get) X(lean_thunk_get_own) X(lean_task_prio_of_nat) \
    X(lean_task_spawn) X(lean_task_bind) X(lean_task_map) X(lean_task_get_own) X(lean_io_mk_world) \
    X(lean_io_result_get_value) X(lean_io_result_get_error) X(lean_io_result_take_value) \
    X(lean_io_result_mk_ok) X(lean_io_result_mk_error)
#define JIT_EXT_ACC(X) \
    X(lean_array_size) X(lean_array_get_size) X(lean_array_uget_borrowed) \
    X(lean_array_fget_borrowed) X(lean_array_get_borrowed) X(lean_string_length) \
    X(lean_string_utf8_byte_size) X(lean_usize_to_nat) X(lean_nat_add) X(lean_nat_sub) \
    X(lean_nat_mul) X(lean_nat_div) X(lean_nat_mod) X(lean_nat_dec_eq) X(lean_nat_dec_le) \
    X(lean_nat_dec_lt) X(lean_uint32_to_nat) X(lean_uint32_add) X(lean_uint32_sub) \
    X(lean_uint32_dec_eq) X(lean_uint32_dec_lt) X(lean_uint32_dec_le) X(lean_uint64_add) \
    X(lean_uint64_sub) X(lean_uint64_dec_eq) X(lean_uint64_dec_lt) X(lean_uint64_dec_le) \
    X(lean_usize_add) X(lean_usize_sub) X(lean_usize_dec_eq) X(lean_usize_dec_lt) \
    X(lean_usize_dec_le)
template <auto F> constexpr bool jit_ext_sync = false;
template <auto F> constexpr bool jit_ext_acc = false;
#define JIT_EXT_SYNC_SET(f) template <> constexpr bool jit_ext_sync<&f> = true;
#define JIT_EXT_ACC_SET(f) template <> constexpr bool jit_ext_acc<&f> = true;
JIT_EXT_SYNC(JIT_EXT_SYNC_SET)
JIT_EXT_ACC(JIT_EXT_ACC_SET)

template <class T> struct jit_fn_type;
template <class R, class... As> struct jit_fn_type<R (*)(As...)> {
    using ret = R;
    template <size_t I> using arg = std::tuple_element_t<I, std::tuple<As...>>;
    static constexpr unsigned arity = sizeof...(As);
    static constexpr bool int_args = (... && !std::is_floating_point_v<As>);
};
/* the variants of `JIT_EXT_VARIANTS` */
enum jit_ext_variant { JIT_EXT, JIT_EXTBR, JIT_EXT_R0, JIT_EXT_R1, JIT_EXTBR_R0, JIT_EXTBR_R1 };
constexpr bool jit_ext_is_br(unsigned v) { return v == JIT_EXTBR || v == JIT_EXTBR_R0 || v == JIT_EXTBR_R1; }
/* the argument that variant `v` reads from `acc`, or -1 */
constexpr int jit_ext_acc_arg(unsigned v) {
    return v == JIT_EXT_R0 || v == JIT_EXTBR_R0 ? 0 : v == JIT_EXT_R1 || v == JIT_EXTBR_R1 ? 1 : -1;
}
template <auto F, unsigned V> constexpr bool jit_ext_exists() {
    using T = jit_fn_type<decltype(F)>;
    using R = typename T::ret;
    if (jit_ext_is_br(V) && (jit_ext_sync<F> || !(std::is_same_v<R, bool> || std::is_same_v<R, uint8_t>) || !T::int_args)) return false;
    constexpr int r = jit_ext_acc_arg(V);
    if constexpr (r >= 0) {
        if constexpr (r < (int)T::arity) return jit_ext_acc<F> && !std::is_floating_point_v<typename T::template arg<r>>;
        else return false;
    }
    return true;
}
template <auto F, unsigned V> constexpr u64 jit_ext_mask() {
    using T = jit_fn_type<decltype(F)>;
    if (!jit_ext_exists<F, V>()) return 0;
    u64 m = std::is_void_v<typename T::ret> ? 0 : jit_operand::A;
    for (unsigned i = 0; i < T::arity; i++)
        if ((int)i != jit_ext_acc_arg(V)) m |= 1u << (JIT_HOLE_X0 + i);
    if (jit_ext_sync<F>) m |= jit_operand::E;
    if (jit_ext_is_br(V)) m |= jit_operand::B | jit_operand::TARGET;
    return m;
}
template <class P> static inline __attribute__((always_inline)) P jit_from_u64(u64 v) {
    if constexpr (std::is_same_v<P, double>) return jit_f64(v);
    else if constexpr (std::is_same_v<P, float>) return jit_f32(v);
    else if constexpr (std::is_pointer_v<P>) return (P)(uintptr_t)v;
    else return (P)v;
}
template <class R> static inline __attribute__((always_inline)) u64 jit_to_u64(R r) {
    if constexpr (std::is_same_v<R, double>) return jit_of_f64(r);
    else if constexpr (std::is_same_v<R, float>) return jit_of_f32(r);
    else if constexpr (std::is_pointer_v<R>) return (u64)(uintptr_t)r;
    else if constexpr (std::is_same_v<R, bool>) return (u64)r;
    else return (u64)(std::make_unsigned_t<R>)r;
}
/* `Nat` addition (`1`) and subtraction (`2`) of two scalars without unboxing: for `a = 2x+1` and
   `b = 2y+1`, `a + (b - 1) = 2(x+y)+1` overflows exactly if `x + y` is not a scalar, and
   `a - b + 1 = 2(x-y)+1` */
template <auto F> constexpr int jit_nat_fast = 0;
template <> constexpr int jit_nat_fast<&lean_nat_add> = 1;
template <> constexpr int jit_nat_fast<&lean_nat_sub> = 2;
template <int K> static inline __attribute__((always_inline)) bool jit_nat_scalar(u64 a, u64 b, u64 & r) {
    if (!(a & b & 1)) return false;
    if constexpr (K == 1) return !__builtin_add_overflow(a, b - 1, &r);
    r = a >= b ? a - b + 1 : 1;
    return true;
}
template <auto F, unsigned V> JIT_BODY jit_ext_body(JIT_SIG) {
    using T = jit_fn_type<decltype(F)>;
    using R = typename T::ret;
    if constexpr (!jit_ext_exists<F, V>()) {
        __builtin_trap();
    } else {
        constexpr int r = jit_ext_acc_arg(V);
        auto call = [&]<size_t... I>(std::index_sequence<I...>) __attribute__((always_inline)) {
            return F(jit_from_u64<typename T::template arg<I>>((int)I == r ? acc : SLOT(X0 + I))...);
        };
        constexpr auto args = std::make_index_sequence<T::arity>();
        if constexpr (jit_nat_fast<F> != 0) {
            u64 a0, a1, v;
            if constexpr (r == 0) a0 = acc; else a0 = SLOT(X0);
            if constexpr (r == 1) a1 = acc; else a1 = SLOT(X1);
            if (__builtin_expect(jit_nat_scalar<jit_nat_fast<F>>(a0, a1, v), 1)) {
                SLOT(A) = v;
                NEXT();
            }
        }
        if constexpr (jit_ext_sync<F>) SYNC();
        if constexpr (jit_ext_is_br(V)) {
            u64 r_ = (u64)(uint8_t)call(args);
            SLOT(A) = r_;
            if (r_ == IMM(B)) GOTO();
        } else if constexpr (std::is_void_v<R>) {
            call(args);
        } else {
            SLOT(A) = jit_to_u64<R>(call(args));
        }
        NEXT();
    }
}
#define JIT_EXT_OP(n, f, v) \
    static constexpr u64 jit_mask_##n = jit_ext_mask<&f, v>(); \
    JIT_BODY op_body_##n(JIT_SIG) { return jit_ext_body<&f, v>(fp, ip, mask, kp, base, acc); } \
    inline PN u64 op_##n(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
        (void)mask_in; JIT_ENTER_BODY(n, jit_mask_##n); }
#define JIT_EXT_OPS(f) JIT_EXT_OP(ext_##f, f, JIT_EXT) JIT_EXT_OP(extbr_##f, f, JIT_EXTBR) \
    JIT_EXT_OP(ext_##f##_r0, f, JIT_EXT_R0) JIT_EXT_OP(ext_##f##_r1, f, JIT_EXT_R1) \
    JIT_EXT_OP(extbr_##f##_r0, f, JIT_EXTBR_R0) JIT_EXT_OP(extbr_##f##_r1, f, JIT_EXTBR_R1)
JIT_EXT_FNS(JIT_EXT_OPS)

/* `a__b`: the body of `a`, then the handler of `b` without a dispatch; `a__b__c`: the same with `b__c` */
#define JIT_FUSE2(a, b) PN u64 op_##a##__##b(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, jit_mask_##a | (u64)JIT_FOP_##a##__##b << 32); }
#define JIT_FUSE3(a, b, c) PN u64 op_##a##__##b##__##c(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, jit_mask_##a | (u64)JIT_FOP_##a##__##b##__##c << 32); }
#define JIT_JFUSE(a, h) PN u64 op_##a##__to__##h(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, jit_mask_##a | (u64)JIT_FOP_##a##__to__##h << 32); }
JIT_FUSED2(JIT_FUSE2)
JIT_FUSED3(JIT_FUSE3)
JIT_JFUSED(JIT_JFUSE)
#define JIT_HFUSE(a, h) PN u64 op_##a##__then__##h(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, jit_mask_##a | (u64)JIT_FOP_##a##__then__##h << 32); }
JIT_HFUSED(JIT_HFUSE)

#define JIT_HANDLER(n) op_##n,
#define JIT_EXT_HANDLER1(n, f, v) jit_ext_exists<&f, v>() ? op_##n : nullptr,
#define JIT_EXT_HANDLER(f) JIT_EXT_HANDLER1(ext_##f, f, JIT_EXT) JIT_EXT_HANDLER1(extbr_##f, f, JIT_EXTBR) \
    JIT_EXT_HANDLER1(ext_##f##_r0, f, JIT_EXT_R0) JIT_EXT_HANDLER1(ext_##f##_r1, f, JIT_EXT_R1) \
    JIT_EXT_HANDLER1(extbr_##f##_r0, f, JIT_EXTBR_R0) JIT_EXT_HANDLER1(extbr_##f##_r1, f, JIT_EXTBR_R1)
#define JIT_HANDLER2(a, b) op_##a##__##b,
#define JIT_HANDLER3(a, b, c) op_##a##__##b##__##c,
#define JIT_HANDLERJ(a, h) op_##a##__to__##h,
#define JIT_HANDLERH(a, h) op_##a##__then__##h,
extern "C" const jit_handler jit_handlers[] = { JIT_OPS(JIT_HANDLER) JIT_EXT_FNS(JIT_EXT_HANDLER) JIT_FUSED2(JIT_HANDLER2) JIT_FUSED3(JIT_HANDLER3) JIT_JFUSED(JIT_HANDLERJ) JIT_HFUSED(JIT_HANDLERH) };
static_assert(sizeof(jit_handlers) / sizeof(jit_handlers[0]) == JIT_FOP_END);
#define JIT_MASK(n) (uint32_t)jit_mask_##n,
#define JIT_EXT_MASK(f) JIT_EXT_VARIANTS(JIT_MASK, f)
extern "C" const uint32_t jit_op_masks[] = { JIT_OPS(JIT_MASK) JIT_EXT_FNS(JIT_EXT_MASK) };

extern "C" PN u64 jit_counting(JIT_SIG) {
    jit_handler h = jit_count_op(ip);
    __attribute__((musttail)) return h(fp, ip, mask, kp, base, acc);
}
extern "C" { jit_rt * jit_rt_table; }
/* every entry into bytecode checks both stacks; a frame is smaller than the distance between
   `JIT_STACK_LIMIT` and the guard at the end of the value stack */
extern "C" PN u64 jit_interp_enter(JIT_SIG) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
#elif defined(__aarch64__)
    __asm__ volatile("mov %0, sp" : "=r"(sp));
#else
    sp = (uintptr_t)__builtin_frame_address(0);
#endif
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT || sp < hdr[2], 0))
        jit_stack_overflow();
    JIT_DISPATCH(ip);
}
#endif
