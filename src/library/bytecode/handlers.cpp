/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The handlers of the bytecode interpreter for λRC IR, a threaded interpreter.

An instruction is the address of the handler of its op (`BC_OPW` words), then one word per operand
of the op, in the order of `bc_opnd`. `OP(name, operands..)` defines the handler `op_name` and
the operand mask `bc_mask_name` of the op `name`. Handlers have the `preserve_none` calling
convention and continue with a `musttail` call of the handler of the next instruction (`NEXT`), of a
branch target (`GOTO`) or of a callee. In a body, `SLOT(h)` is the slot of the operand `h`, `IMM(h)`
its value, `OBJ(h)` the object in `SLOT(h)` and `POOL(h)` the constant pool entry `kp[IMM(h)]`.

`fp` points at the frame of the current function on the value stack: one 8-byte slot per IR
variable, followed by temporaries. `kp` is the constant pool of the current function. `base` is the
frame that the current C activation of the interpreter entered: `ret` returns to C from `base` and
to the caller's bytecode from every other frame, see `pcallN`. `mask` is a constant in each handler
body, so operand offsets fold.
*/
#include "platform.h"
#ifdef LEAN_BC_SUPPORTED
#include <lean/lean.h>
#include <string.h>
#include <tuple>
#include <type_traits>
#include <utility>
#include "common.h"

namespace bc_operand {
enum : u64 {
    A = 1u << BC_OPND_A, B = 1u << BC_OPND_B, C = 1u << BC_OPND_C, D = 1u << BC_OPND_D, E = 1u << BC_OPND_E,
    X0 = 1u << BC_OPND_X0, X1 = 1u << BC_OPND_X1, X2 = 1u << BC_OPND_X2, X3 = 1u << BC_OPND_X3,
    X4 = 1u << BC_OPND_X4, X5 = 1u << BC_OPND_X5, X6 = 1u << BC_OPND_X6, X7 = 1u << BC_OPND_X7,
    X8 = 1u << BC_OPND_X8, X9 = 1u << BC_OPND_X9, X10 = 1u << BC_OPND_X10, X11 = 1u << BC_OPND_X11,
    X12 = 1u << BC_OPND_X12, X13 = 1u << BC_OPND_X13, X14 = 1u << BC_OPND_X14, X15 = 1u << BC_OPND_X15,
    K = 1u << BC_OPND_K, F = 1u << BC_OPND_F, FN = 1u << BC_OPND_FN, TARGET = 1u << BC_OPND_TARGET
};
}
template <class... T> constexpr u64 bc_operands(T... t) { return (u64(0) | ... | u64(t)); }

#define BC_SIG u64 * fp, const uint32_t * ip, const u64 * kp, u64 * base
#define BC_BODY static inline __attribute__((always_inline)) PN u64
/* the handler of op `name` runs the body with its operand mask `mask` as a constant */
#define OP(name, ...) \
    static constexpr u64 bc_mask_##name = [] { using namespace bc_operand; return bc_operands(__VA_ARGS__); }(); \
    template <u64 mask> BC_BODY op_body_##name(BC_SIG); \
    extern "C" PN u64 op_##name(BC_SIG) { __attribute__((musttail)) return op_body_##name<bc_mask_##name>(fp, ip, kp, base); } \
    template <u64 mask> BC_BODY op_body_##name(BC_SIG)
#define OPND_WORD(o) (ip[BC_OPW + __builtin_popcount(mask & ((1u << (o)) - 1))])
#define BC_IWORDS(mask) (BC_OPW + BC_NUM_OPNDS(mask))
#define IMM(h) ((uint32_t)OPND_WORD(BC_OPND_##h))
#define SLOT(h) (*(u64 *)((char *)fp + IMM(h)))
#define OBJ(h) ((lean_object *)SLOT(h))
/* the constant pool entry of the operand `K` or `F` */
#define POOL(h) (kp[OPND_WORD(BC_OPND_##h)])
typedef bc_handler __attribute__((aligned(4))) bc_handler_u4;
#define BC_DISPATCH(nip) do { const uint32_t * nip_ = (nip); \
    __attribute__((musttail)) return (*(const bc_handler_u4 *)nip_)(fp, nip_, kp, base); } while (0)
#define NEXT() BC_DISPATCH(ip + BC_IWORDS(mask))
#define GOTO() BC_DISPATCH(ip + (int32_t)OPND_WORD(BC_OPND_TARGET))
#define BC_RT_FN() (&bc_rt_table[OPND_WORD(BC_OPND_FN)])
/* a call of the function `FN` on the frame `x` */
#define BC_CALL(x) ({ const bc_rt * rt_ = BC_RT_FN(); \
    u64 * x_ = (x); const uint32_t * c_ = BC_RT_CODE(rt_); bc_interp_enter(x_, c_, BC_RT_CONSTS(rt_), x_); })
/* a tail call keeps the frame, and with it `base` and the return record */
#define BC_TAILCALL() do { const bc_rt * rt_ = BC_RT_FN(); \
    const uint32_t * c_ = BC_RT_CODE(rt_); kp = BC_RT_CONSTS(rt_); \
    BC_DISPATCH(c_); } while (0)
/* returns from bytecode called by `pcallN`, see `BC_RECORD` */
#define BC_RETURN(v) do { u64 v_ = (v); if (fp == base) return v_; \
    u64 * r_ = fp - BC_RECORD / 8; fp = (u64 *)r_[0]; kp = (const u64 *)r_[1]; *(u64 *)r_[3] = v_; \
    BC_DISPATCH((const uint32_t *)r_[2]); } while (0)
/* records the end of the current frame in the value stack header; `E` is the frame size in bytes */
#define SYNC() (*(u64 **)((uintptr_t)fp & ~(uintptr_t)(BC_STACK_SIZE - 1)) = (u64 *)((char *)fp + IMM(E)))
static inline double bc_f64(u64 v) { double d; memcpy(&d, &v, 8); return d; }
static inline float bc_f32(u64 v) { float f; uint32_t w = (uint32_t)v; memcpy(&f, &w, 4); return f; }
static inline u64 bc_of_f64(double d) { u64 v; memcpy(&v, &d, 8); return v; }
static inline u64 bc_of_f32(float f) { uint32_t w; memcpy(&w, &f, 4); return w; }
#define F64(h) bc_f64(SLOT(h))
#define F32(h) bc_f32(SLOT(h))
#define SET_F64(h, v) (SLOT(h) = bc_of_f64(v))
#define SET_F32(h, v) (SLOT(h) = bc_of_f32(v))
#define BC_XS1 X0
#define BC_XS2 BC_XS1, X1
#define BC_XS3 BC_XS2, X2
#define BC_XS4 BC_XS3, X3
#define BC_XS5 BC_XS4, X4
#define BC_XS6 BC_XS5, X5
#define BC_XS7 BC_XS6, X6
#define BC_XS8 BC_XS7, X7
#define BC_XS9 BC_XS8, X8
#define BC_XS10 BC_XS9, X9
#define BC_XS11 BC_XS10, X10
#define BC_XS12 BC_XS11, X11

/* moves */
OP(mov, A, B)     { SLOT(A) = SLOT(B); NEXT(); }
OP(movi, A, B)    { SLOT(A) = IMM(B); NEXT(); }
OP(movk, A, K)    { SLOT(A) = POOL(K); NEXT(); }

/* object fields: `fp[A] = *(T*)(fp[B] + C)` and `*(T*)(fp[A] + B) = fp[C]` */
OP(load64, A, B, C) { SLOT(A) = *(u64 *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load32, A, B, C) { SLOT(A) = *(uint32_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load16, A, B, C) { SLOT(A) = *(uint16_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load8, A, B, C)  { SLOT(A) = *(uint8_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(store64, A, B, C) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); NEXT(); }
OP(store32, A, B, C) { *(uint32_t *)((char *)SLOT(A) + IMM(B)) = (uint32_t)SLOT(C); NEXT(); }
OP(store16, A, B, C) { *(uint16_t *)((char *)SLOT(A) + IMM(B)) = (uint16_t)SLOT(C); NEXT(); }
OP(store8, A, B, C)  { *(uint8_t *)((char *)SLOT(A) + IMM(B)) = (uint8_t)SLOT(C); NEXT(); }
/* `fp[A] = lean_ctor_get(fp[B], C)`, then `lean_inc` of the result */
OP(proj_inc, A, B, C) {
    lean_object * o = *(lean_object **)((char *)SLOT(B) + IMM(C));
    lean_inc(o);
    SLOT(A) = (u64)o;
    NEXT();
}

/* constructors */
OP(alloc_ctor, A, B, C, D) { SLOT(A) = (u64)lean_alloc_ctor(IMM(B), IMM(C), IMM(D)); NEXT(); }
OP(set_tag, A, B)    { lean_ctor_set_tag(OBJ(A), (uint8_t)IMM(B)); NEXT(); }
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
OP(inc, A)       { lean_inc(OBJ(A)); NEXT(); }
OP(inc_n, A, B)     { lean_inc_n(OBJ(A), IMM(B)); NEXT(); }
OP(inc_ref, A)   { lean_inc_ref(OBJ(A)); NEXT(); }
OP(inc_ref_n, A, B) { lean_inc_ref_n(OBJ(A), IMM(B)); NEXT(); }
OP(dec, A)       { lean_dec(OBJ(A)); NEXT(); }
OP(dec_ref, A)   { lean_dec_ref(OBJ(A)); NEXT(); }
OP(del, A)       { lean_del_object(OBJ(A)); NEXT(); }
OP(is_shared, A, B)     { SLOT(A) = !lean_is_exclusive(OBJ(B)); NEXT(); }
OP(is_tagged_ptr, A, B) { SLOT(A) = !lean_is_scalar(OBJ(B)); NEXT(); }
OP(box, A, B)   { SLOT(A) = (u64)lean_box(SLOT(B)); NEXT(); }
OP(unbox, A, B) { SLOT(A) = lean_unbox(OBJ(B)); NEXT(); }

/* control */
OP(jmp, TARGET)       { GOTO(); }
OP(br_eq, A, B, TARGET)     { if (SLOT(A) == IMM(B)) GOTO(); NEXT(); }
OP(br_ne, A, B, TARGET)     { if (SLOT(A) != IMM(B)) GOTO(); NEXT(); }
OP(br_tag_eq, A, B, TARGET) { if (lean_obj_tag(OBJ(A)) == IMM(B)) GOTO(); NEXT(); }
OP(br_tag_ne, A, B, TARGET) { if (lean_obj_tag(OBJ(A)) != IMM(B)) GOTO(); NEXT(); }
/* `reuse`: branch to the allocation if `reset` released nothing */
OP(br_scalar, A, TARGET) { if (lean_is_scalar(OBJ(A))) GOTO(); NEXT(); }
OP(ret, A)       { BC_RETURN(SLOT(A)); }
OP(reti, A)      { BC_RETURN(IMM(A)); }
OP(unreachable) { lean_internal_panic_unreachable(); }

/* calls of bytecode functions; the callee frame starts at byte offset B */
OP(call, A, B, FN) {
    SLOT(A) = BC_CALL((u64 *)((char *)fp + IMM(B)));
    NEXT();
}
OP(tailcall, FN) { BC_TAILCALL(); }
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
/* `pcallN` calls bytecode without a C call: it writes the return record (see `BC_RECORD`) and
   continues with the callee, whose `ret` continues with the caller. The arguments `fp[X0] ..` go to
   the callee frame at byte offset `B`. */
#define PCALL(k) OP(pcall##k, A, B, BC_XS##k, FN) { \
    u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) \
    const bc_rt * rt_ = BC_RT_FN(); \
    if (__builtin_expect(((uintptr_t)cfp & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT, 0)) bc_stack_overflow(); \
    u64 * r_ = cfp - BC_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + BC_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = BC_RT_CODE(rt_); kp = BC_RT_CONSTS(rt_); fp = cfp; \
    BC_DISPATCH(c_); }
PCALL(1) PCALL(2) PCALL(3) PCALL(4) PCALL(5) PCALL(6) PCALL(7) PCALL(8)

/* closures */
OP(apply_n, A, B, C, D, E) {
    SYNC();
    SLOT(A) = (u64)lean_apply_n(OBJ(B), IMM(C), (lean_object **)((char *)fp + IMM(D)));
    NEXT();
}
/* `papplyN`: the application of a closure `f` of a bytecode function to all its missing arguments `as`
   enters the function's bytecode like `pcallN`, if the closure belongs to the environment and options
   of the current interpreter (words 4 and 5 of the value stack header). The fixed arguments of `f`
   are `[index, env, opts, args...]`, see `bc_call_closure`. The closure is consumed as by
   `lean_apply_n`. `bc_apply_fn` is the function of `f` if the application can enter its bytecode,
   `bc_apply_enter` writes the callee frame and the return record. */
template <unsigned k, u64 mask> static inline __attribute__((always_inline)) bc_rt * bc_apply_fn(u64 * fp, const uint32_t * ip) {
    lean_object * f_ = OBJ(B);
    if (lean_is_scalar(f_)) return nullptr;
    unsigned ar_ = lean_closure_arity(f_), nf_ = lean_closure_num_fixed(f_);
    if (ar_ != nf_ + k || ar_ > 16 || lean_closure_fun(f_) != bc_cstub_table[ar_]) return nullptr;
    lean_object ** fx_ = lean_closure_arg_cptr(f_);
    const u64 * hdr_ = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(BC_STACK_SIZE - 1));
    if ((u64)fx_[1] != hdr_[4] || (u64)fx_[2] != hdr_[5]) return nullptr;
    return &bc_rt_table[lean_unbox(fx_[0])];
}
template <unsigned k, u64 mask> static inline __attribute__((always_inline)) void bc_apply_enter(u64 * fp, const uint32_t * ip, const u64 * kp) {
    lean_object * f_ = OBJ(B);
    unsigned nf_ = lean_closure_num_fixed(f_);
    lean_object ** fx_ = lean_closure_arg_cptr(f_);
    u64 * cfp = (u64 *)((char *)fp + IMM(E));
    if (__builtin_expect(((uintptr_t)cfp & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT, 0)) bc_stack_overflow();
    u64 as_[k];
    for (unsigned i = 0; i < k; i++) as_[i] = SLOT(X0 + i);
    for (unsigned i = 3; i < nf_; i++) cfp[i - 3] = (u64)fx_[i];
    for (unsigned i = 0; i < k; i++) cfp[nf_ - 3 + i] = as_[i];
    if (lean_is_exclusive(f_)) { lean_dec(fx_[1]); lean_dec(fx_[2]); lean_free_object(f_); }
    else { for (unsigned i = 3; i < nf_; i++) lean_inc(fx_[i]); lean_dec_ref(f_); }
    u64 * r_ = cfp - BC_RECORD / 8;
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + BC_IWORDS(mask)); r_[3] = (u64)&SLOT(A);
}
#define BC_APPLY_FAST(k) do { if (bc_rt * rt_ = bc_apply_fn<k, mask>(fp, ip)) { bc_apply_enter<k, mask>(fp, ip, kp); \
    const uint32_t * c_ = BC_RT_CODE(rt_); kp = BC_RT_CONSTS(rt_); fp = (u64 *)((char *)fp + IMM(E)); \
    BC_DISPATCH(c_); } } while (0)
#define APPLY(k, ...) \
    OP(papply_##k, A, B, E, BC_XS##k) { BC_APPLY_FAST(k); SYNC(); SLOT(A) = (u64)lean_apply_##k(OBJ(B), __VA_ARGS__); NEXT(); }
APPLY(1, OBJ(X0))
APPLY(2, OBJ(X0), OBJ(X1))
APPLY(3, OBJ(X0), OBJ(X1), OBJ(X2))
APPLY(4, OBJ(X0), OBJ(X1), OBJ(X2), OBJ(X3))

/* `fp[A] = lean_alloc_closure(K, B, C)` */
OP(alloc_closure, A, B, C, K) { SLOT(A) = (u64)lean_alloc_closure((void *)POOL(K), IMM(B), IMM(C)); NEXT(); }

/* stores the environment and options of the current interpreter (words 4 and 5 of the value stack
   header) as the fixed arguments 1 and 2 of the closure `fp[A]`, see `bc_call_closure` */
OP(set_ctx, A) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(BC_STACK_SIZE - 1));
    lean_object ** fx = lean_closure_arg_cptr(OBJ(A));
    lean_inc((lean_object *)hdr[4]);
    lean_inc((lean_object *)hdr[5]);
    fx[1] = (lean_object *)hdr[4];
    fx[2] = (lean_object *)hdr[5];
    NEXT();
}

/* a constant load: `B` indexes the constant table of the current interpreter, whose address and
   length are in words 1 and 3 of the value stack header; entries are `{loaded, value}` pairs */
OP(ldconst, A, B, E, K, F) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(BC_STACK_SIZE - 1));
    const u64 * t = (const u64 *)hdr[1] + 2 * (u64)IMM(B);
    if (__builtin_expect(IMM(B) < hdr[3] && t[0] != 0, 1)) {
        SLOT(A) = t[1];
        NEXT();
    }
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))POOL(F))(POOL(K), fp);
    NEXT();
}

/* The code of a function before it is linked, inside its `bc_rt`: enters the code of the function if
   another call linked it by now, else links it, see `bc_link_call`. */
OP(link) {
    bc_rt * rt = (bc_rt *)((char *)ip - offsetof(bc_rt, link));
    const uint32_t * c = BC_RT_CODE(rt);
    if (c != rt->link) { kp = BC_RT_CONSTS(rt); BC_DISPATCH(c); }
    BC_RETURN(bc_link_call(rt, fp));
}

/* `fp[A] = F(K, fp)`: calls of C++ helpers with a call-site record */
OP(helper, A, E, K, F) {
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))POOL(F))(POOL(K), fp);
    NEXT();
}

/* `jmp_movN`/`tailcall_movN`: the parallel move `fp[Xi] = fp[X(i+8)]` for `i < N`, then the jump or
   the tail call.
   `ctorN`: a constructor with tag B, N object fields `fp[Xi]` and C bytes of scalars. `reuseN`:
   the same in the cell of `fp[B]` unless it is a scalar, with tag `C & 0xff`, setting the tag if
   `C >> 8`, and D bytes of scalars. */
OP(jmp_mov1, X0, X8, TARGET) { u64 v0 = SLOT(X8); SLOT(X0) = v0; GOTO(); }
OP(jmp_mov2, X0, X1, X8, X9, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(jmp_mov3, X0, X1, X2, X8, X9, X10, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(jmp_mov4, X0, X1, X2, X3, X8, X9, X10, X11, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
OP(jmp_mov5, X0, X1, X2, X3, X4, X8, X9, X10, X11, X12, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; GOTO(); }
OP(jmp_mov6, X0, X1, X2, X3, X4, X5, X8, X9, X10, X11, X12, X13, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; GOTO(); }
OP(jmp_mov7, X0, X1, X2, X3, X4, X5, X6, X8, X9, X10, X11, X12, X13, X14, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; GOTO(); }
OP(jmp_mov8, X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, TARGET) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; GOTO(); }
OP(tailcall_mov1, X0, X8, FN) { u64 v0 = SLOT(X8); SLOT(X0) = v0; BC_TAILCALL(); }
OP(tailcall_mov2, X0, X1, X8, X9, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; BC_TAILCALL(); }
OP(tailcall_mov3, X0, X1, X2, X8, X9, X10, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; BC_TAILCALL(); }
OP(tailcall_mov4, X0, X1, X2, X3, X8, X9, X10, X11, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; BC_TAILCALL(); }
OP(tailcall_mov5, X0, X1, X2, X3, X4, X8, X9, X10, X11, X12, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; BC_TAILCALL(); }
OP(tailcall_mov6, X0, X1, X2, X3, X4, X5, X8, X9, X10, X11, X12, X13, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; BC_TAILCALL(); }
OP(tailcall_mov7, X0, X1, X2, X3, X4, X5, X6, X8, X9, X10, X11, X12, X13, X14, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; BC_TAILCALL(); }
OP(tailcall_mov8, X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15, FN) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; BC_TAILCALL(); }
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
#define BC_NC_XS0
#define BC_NC_XS1 , BC_XS1
#define BC_NC_XS2 , BC_XS2
#define BC_NC_XS3 , BC_XS3
#define BC_NC_XS4 , BC_XS4
#define BC_NC_XS5 , BC_XS5
#define BC_NC_XS6 , BC_XS6
#define BC_NC_XS7 , BC_XS7
#define BC_NC_XS8 , BC_XS8
#define BC_NC_XS9 , BC_XS9
#define BC_NC_XS10 , BC_XS10
#define BC_NC_XS11 , BC_XS11
#define BC_NC_XS12 , BC_XS12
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
    OP(ncall##k##_##sfx, A, E, F BC_NC_XS##k) { SYNC(); SLOT(A) = (u64)((T (*)(NC_TYS##k))POOL(F))(NC_ARGS##k); NEXT(); }
#define NCALLS(k) NCALL(k, u64, u64) NCALL(k, uint32_t, u32) NCALL(k, uint16_t, u16) NCALL(k, uint8_t, u8)
NCALLS(0) NCALLS(1) NCALLS(2) NCALLS(3) NCALLS(4) NCALLS(5) NCALLS(6)
NCALLS(7) NCALLS(8) NCALLS(9) NCALLS(10) NCALLS(11) NCALLS(12)

/* `ext_f`, the op of a function `f` of `BC_EXT_FNS`: `fp[A] = f(fp[X0], ..)`, or `f(fp[X0], ..)` if `f`
   returns nothing. The ops of the functions of `BC_EXT_SYNC`, which can run Lean code, record the end
   of the frame. */
#define BC_EXT_SYNC(X) \
    X(lean_to_closure) X(lean_to_thunk) X(lean_to_task) X(lean_closure_fun) X(lean_closure_arity) \
    X(lean_closure_num_fixed) X(lean_closure_arg_cptr) X(lean_alloc_closure) X(lean_closure_get) \
    X(lean_closure_set) X(lean_closure_byte_size) X(lean_closure_data_byte_size) X(lean_mk_thunk) \
    X(lean_thunk_pure) X(lean_thunk_get) X(lean_thunk_get_own) X(lean_task_prio_of_nat) \
    X(lean_task_spawn) X(lean_task_bind) X(lean_task_map) X(lean_task_get_own) X(lean_io_mk_world) \
    X(lean_io_result_get_value) X(lean_io_result_get_error) X(lean_io_result_take_value) \
    X(lean_io_result_mk_ok) X(lean_io_result_mk_error)
template <auto F> constexpr bool bc_ext_sync = false;
#define BC_EXT_SYNC_SET(f) template <> constexpr bool bc_ext_sync<&f> = true;
BC_EXT_SYNC(BC_EXT_SYNC_SET)

template <class T> struct bc_fn_type;
template <class R, class... As> struct bc_fn_type<R (*)(As...)> {
    using ret = R;
    template <size_t I> using arg = std::tuple_element_t<I, std::tuple<As...>>;
    static constexpr unsigned arity = sizeof...(As);
    static constexpr bool int_args = (... && !std::is_floating_point_v<As>);
};
template <auto F> constexpr u64 bc_ext_mask() {
    using T = bc_fn_type<decltype(F)>;
    u64 m = std::is_void_v<typename T::ret> ? 0 : bc_operand::A;
    for (unsigned i = 0; i < T::arity; i++) m |= 1u << (BC_OPND_X0 + i);
    if (bc_ext_sync<F>) m |= bc_operand::E;
    return m;
}
template <class P> static inline __attribute__((always_inline)) P bc_from_u64(u64 v) {
    if constexpr (std::is_same_v<P, double>) return bc_f64(v);
    else if constexpr (std::is_same_v<P, float>) return bc_f32(v);
    else if constexpr (std::is_pointer_v<P>) return (P)(uintptr_t)v;
    else return (P)v;
}
template <class R> static inline __attribute__((always_inline)) u64 bc_to_u64(R r) {
    if constexpr (std::is_same_v<R, double>) return bc_of_f64(r);
    else if constexpr (std::is_same_v<R, float>) return bc_of_f32(r);
    else if constexpr (std::is_pointer_v<R>) return (u64)(uintptr_t)r;
    else if constexpr (std::is_same_v<R, bool>) return (u64)r;
    else return (u64)(std::make_unsigned_t<R>)r;
}
template <auto F, u64 mask> static inline __attribute__((always_inline)) void bc_ext_run(u64 * fp, const uint32_t * ip) {
    using T = bc_fn_type<decltype(F)>;
    using R = typename T::ret;
    auto call = [&]<size_t... I>(std::index_sequence<I...>) __attribute__((always_inline)) {
        return F(bc_from_u64<typename T::template arg<I>>(SLOT(X0 + I))...);
    };
    constexpr auto args = std::make_index_sequence<T::arity>();
    if constexpr (bc_ext_sync<F>) SYNC();
    if constexpr (std::is_void_v<R>) call(args);
    else SLOT(A) = bc_to_u64<R>(call(args));
}
template <auto F, u64 mask> BC_BODY bc_ext_body(BC_SIG) {
    bc_ext_run<F, mask>(fp, ip);
    NEXT();
}
#define BC_EXT_OP(f) \
    static constexpr u64 bc_mask_ext_##f = bc_ext_mask<&f>(); \
    extern "C" PN u64 op_ext_##f(BC_SIG) { __attribute__((musttail)) return bc_ext_body<&f, bc_mask_ext_##f>(fp, ip, kp, base); }
BC_EXT_FNS(BC_EXT_OP)

#define BC_HANDLER(n) op_##n,
#define BC_EXT_HANDLER(f) op_ext_##f,
extern "C" const bc_handler bc_handlers[] = { BC_OPS(BC_HANDLER) BC_EXT_FNS(BC_EXT_HANDLER) };
#define BC_MASK(n) (uint32_t)bc_mask_##n,
#define BC_EXT_MASK(f) BC_MASK(ext_##f)
extern "C" const uint32_t bc_op_masks[] = { BC_OPS(BC_MASK) BC_EXT_FNS(BC_EXT_MASK) };

extern "C" { bc_rt * bc_rt_table; }
/* every entry into bytecode checks both stacks; a frame is smaller than the distance between
   `BC_STACK_LIMIT` and the guard at the end of the value stack */
extern "C" PN u64 bc_interp_enter(BC_SIG) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(BC_STACK_SIZE - 1));
    uintptr_t sp;
#if defined(__x86_64__)
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
#elif defined(__aarch64__)
    __asm__ volatile("mov %0, sp" : "=r"(sp));
#else
    sp = (uintptr_t)__builtin_frame_address(0);
#endif
    if (__builtin_expect(((uintptr_t)fp & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT || sp < hdr[2], 0))
        bc_stack_overflow();
    BC_DISPATCH(ip);
}

/* The C part of the loop `Lean.IR.BytecodeLoop.run` (the default, see `g_bc_l1`), which takes and returns
   addresses as `size_t`. */
extern "C" size_t lean_bc_run_l1(size_t fp, size_t ip, size_t kp, size_t base);
/* `call`: checks the stacks as `bc_interp_enter` */
extern "C" size_t lean_bc_l1_enter(size_t fp, size_t ip, size_t kp) {
    const u64 * hdr = (const u64 *)(fp & ~(uintptr_t)(BC_STACK_SIZE - 1));
    if (__builtin_expect((fp & (BC_STACK_SIZE - 1)) > BC_STACK_LIMIT || (uintptr_t)__builtin_frame_address(0) < hdr[2], 0))
        bc_stack_overflow();
    return lean_bc_run_l1(fp, ip, kp, fp);
}
#define BC_L1_PAPPLY(F) switch (k) { case 1: F(1); case 2: F(2); case 3: F(3); default: F(4); }
extern "C" size_t lean_bc_l1_papply_rt(size_t fp, size_t ip, size_t k) {
#define BC_L1_FN(n) return (size_t)bc_apply_fn<n, bc_mask_papply_##n>((u64 *)fp, (const uint32_t *)ip)
    BC_L1_PAPPLY(BC_L1_FN)
}
extern "C" size_t lean_bc_l1_papply_enter(size_t fp, size_t ip, size_t kp, size_t k) {
#define BC_L1_ENTER(n) { bc_rt * rt = bc_apply_fn<n, bc_mask_papply_##n>((u64 *)fp, (const uint32_t *)ip); \
    bc_apply_enter<n, bc_mask_papply_##n>((u64 *)fp, (const uint32_t *)ip, (const u64 *)kp); return (size_t)rt; }
    BC_L1_PAPPLY(BC_L1_ENTER)
}
/* runs the `ext_f` op at `ip`, whose op number is the second word of the op field, and returns the
   next instruction */
extern "C" size_t lean_bc_l1_ext(size_t fp, size_t ip) {
    u64 * f = (u64 *)fp; const uint32_t * i = (const uint32_t *)ip;
    switch (i[1]) {
#define BC_L1_EXT(fn) case BC_OP_ext_##fn: bc_ext_run<&fn, bc_mask_ext_##fn>(f, i); return (size_t)(i + BC_IWORDS(bc_mask_ext_##fn));
    BC_EXT_FNS(BC_L1_EXT)
    default: lean_internal_panic_unreachable();
    }
}
#else
/* the symbols that `Lean.IR.BytecodeLoop.run` refers to; without the bytecode interpreter, nothing calls them */
#include <lean/lean.h>
extern "C" {
char * bc_rt_table = nullptr;
[[noreturn]] void bc_stack_overflow() { lean_internal_panic_unreachable(); }
uint64_t bc_link_call(void *, uint64_t *) { lean_internal_panic_unreachable(); }
size_t lean_bc_l1_enter(size_t, size_t, size_t) { lean_internal_panic_unreachable(); }
size_t lean_bc_l1_papply_rt(size_t, size_t, size_t) { lean_internal_panic_unreachable(); }
size_t lean_bc_l1_papply_enter(size_t, size_t, size_t, size_t) { lean_internal_panic_unreachable(); }
size_t lean_bc_l1_ext(size_t, size_t) { lean_internal_panic_unreachable(); }
lean_object * lean_bc_symbol(lean_object *, lean_object *) { lean_internal_panic_unreachable(); }
uint32_t lean_bc_fn_index(lean_object *) { lean_internal_panic_unreachable(); }
uint64_t lean_bc_site(lean_object *, lean_object *, lean_object *) { lean_internal_panic_unreachable(); }
uint64_t lean_bc_const_site(lean_object *, lean_object *, lean_object *) { lean_internal_panic_unreachable(); }
uint32_t lean_bc_const_index(uint64_t) { lean_internal_panic_unreachable(); }
uint64_t lean_bc_interp_site(uint32_t) { lean_internal_panic_unreachable(); }
uint32_t lean_bc_ext_op(lean_object *) { return 0; } // initializes constants of `Lean.IR.BytecodeLower`
uint64_t lean_bc_cstub_addr(uint32_t) { lean_internal_panic_unreachable(); }
uint64_t lean_bc_helper_addr(uint8_t) { lean_internal_panic_unreachable(); }
}
#endif
