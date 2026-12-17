/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Stencils of the copy-and-patch JIT for λRC IR.

Every stencil has the signature `u64 op(u64 * fp)` under the `preserve_none` calling convention.
`fp` points at the frame of the current function: one 8-byte slot per IR variable, followed by
temporaries. A stencil continues with a `musttail` call of `_JIT_CONTINUE` (the next stencil) or
`_JIT_TARGET` (a branch target). The JIT copies the machine code of each stencil and patches the
relocations of the hole symbols below; `gen_stencils.py` extracts code and relocations.

Holes:
- `_JIT_A` .. `_JIT_E`, `_JIT_X0` .. `_JIT_X15`: 32-bit operands (slot byte offsets, immediates).
- `_JIT_K`: a 64-bit constant, read from a pool word next to the code.
- `_JIT_F`: the address of a C function.
- `_JIT_FN`: the entry of a JIT function.
*/
#include "jit_platform.h"
#ifdef LEAN_JIT_SUPPORTED
#include <lean/lean.h>
#include "stencils_common.h"

/* moves */
OP(mov)     { SLOT(A) = SLOT(B); NEXT(); }
OP(movi)    { SLOT(A) = IMM(B); NEXT(); }
OP(movk)    { SLOT(A) = _JIT_K; NEXT(); }
/* `*(T*)K`: native constants */
OP(ldabs64) { SLOT(A) = *(u64 *)_JIT_K; NEXT(); }
OP(ldabs32) { SLOT(A) = *(uint32_t *)_JIT_K; NEXT(); }
OP(ldabs16) { SLOT(A) = *(uint16_t *)_JIT_K; NEXT(); }
OP(ldabs8)  { SLOT(A) = *(uint8_t *)_JIT_K; NEXT(); }

/* object fields: `fp[A] = *(T*)(fp[B] + C)` and `*(T*)(fp[A] + B) = fp[C]` */
OP(load64) { SLOT(A) = *(u64 *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load32) { SLOT(A) = *(uint32_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load16) { SLOT(A) = *(uint16_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(load8)  { SLOT(A) = *(uint8_t *)((char *)SLOT(B) + IMM(C)); NEXT(); }
OP(store64) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); NEXT(); }
OP(store32) { *(uint32_t *)((char *)SLOT(A) + IMM(B)) = (uint32_t)SLOT(C); NEXT(); }
OP(store16) { *(uint16_t *)((char *)SLOT(A) + IMM(B)) = (uint16_t)SLOT(C); NEXT(); }
OP(store8)  { *(uint8_t *)((char *)SLOT(A) + IMM(B)) = (uint8_t)SLOT(C); NEXT(); }
/* `fp[A] = lean_ctor_get(fp[B], C)` fused with `lean_inc` of the result */
OP(proj_inc) {
    lean_object * o = *(lean_object **)((char *)SLOT(B) + IMM(C));
    lean_inc(o);
    SLOT(A) = (u64)o;
    NEXT();
}

/* constructors */
OP(alloc_ctor) { SLOT(A) = (u64)lean_alloc_ctor(IMM(B), IMM(C), IMM(D)); NEXT(); }
OP(set_tag)    { lean_ctor_set_tag(OBJ(A), (uint8_t)IMM(B)); NEXT(); }
OP(reset) {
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
OP(inc)       { lean_inc(OBJ(A)); NEXT(); }
OP(inc_n)     { lean_inc_n(OBJ(A), IMM(B)); NEXT(); }
OP(inc_ref)   { lean_inc_ref(OBJ(A)); NEXT(); }
OP(inc_ref_n) { lean_inc_ref_n(OBJ(A), IMM(B)); NEXT(); }
OP(dec)       { lean_dec(OBJ(A)); NEXT(); }
OP(dec_ref)   { lean_dec_ref(OBJ(A)); NEXT(); }
OP(del)       { lean_del_object(OBJ(A)); NEXT(); }
OP(is_shared)     { SLOT(A) = !lean_is_exclusive(OBJ(B)); NEXT(); }
OP(is_tagged_ptr) { SLOT(A) = !lean_is_scalar(OBJ(B)); NEXT(); }
OP(box)   { SLOT(A) = (u64)lean_box(SLOT(B)); NEXT(); }
OP(unbox) { SLOT(A) = lean_unbox(OBJ(B)); NEXT(); }

/* control */
OP(jmp)       { GOTO(); }
OP(br_eq)     { if (SLOT(A) == IMM(B)) GOTO(); NEXT(); }
OP(br_ne)     { if (SLOT(A) != IMM(B)) GOTO(); NEXT(); }
OP(br_tag_eq) { if (lean_obj_tag(OBJ(A)) == IMM(B)) GOTO(); NEXT(); }
OP(br_tag_ne) { if (lean_obj_tag(OBJ(A)) != IMM(B)) GOTO(); NEXT(); }
/* `reuse`: branch to the allocation if `reset` released nothing */
OP(br_scalar) { if (lean_is_scalar(OBJ(A))) GOTO(); NEXT(); }
/* the same ops with the operand `A` (or `B` of `is_shared`, `is_tagged_ptr`, `unbox`) in `acc`, which
   the previous instruction wrote */
OP(br_eq_r)     { if (ACC == IMM(B)) GOTO(); NEXT(); }
OP(br_ne_r)     { if (ACC != IMM(B)) GOTO(); NEXT(); }
OP(br_tag_eq_r) { if (lean_obj_tag((lean_object *)ACC) == IMM(B)) GOTO(); NEXT(); }
OP(br_tag_ne_r) { if (lean_obj_tag((lean_object *)ACC) != IMM(B)) GOTO(); NEXT(); }
OP(br_scalar_r) { if (lean_is_scalar((lean_object *)ACC)) GOTO(); NEXT(); }
OP(inc_r)       { lean_inc((lean_object *)ACC); NEXT(); }
OP(inc_ref_r)   { lean_inc_ref((lean_object *)ACC); NEXT(); }
OP(dec_r)       { lean_dec((lean_object *)ACC); NEXT(); }
OP(dec_ref_r)   { lean_dec_ref((lean_object *)ACC); NEXT(); }
OP(load64_r)  { SLOT(A) = *(u64 *)((char *)ACC + IMM(C)); NEXT(); }
OP(load8_r)   { SLOT(A) = *(uint8_t *)((char *)ACC + IMM(C)); NEXT(); }
OP(store64_r) { *(u64 *)((char *)ACC + IMM(B)) = SLOT(C); NEXT(); }
OP(store8_r)  { *(uint8_t *)((char *)ACC + IMM(B)) = (uint8_t)SLOT(C); NEXT(); }
OP(is_shared_r)     { SLOT(A) = !lean_is_exclusive((lean_object *)ACC); NEXT(); }
OP(is_tagged_ptr_r) { SLOT(A) = !lean_is_scalar((lean_object *)ACC); NEXT(); }
OP(unbox_r)         { SLOT(A) = lean_unbox((lean_object *)ACC); NEXT(); }
#ifdef JIT_INTERP
OP(ret)       { JIT_RETURN(SLOT(A)); }
OP(reti)      { JIT_RETURN(IMM(A)); }
OP(ret_r)     { JIT_RETURN(ACC); }
#else
OP(ret)       { return SLOT(A); }
OP(reti)      { return IMM(A); }
OP(ret_r)     { return ACC; }
#endif
OP(unreachable) { lean_internal_panic_unreachable(); }

/* calls of JIT functions; the callee frame starts at byte offset B */
OP(call) {
    SLOT(A) = _JIT_FN((u64 *)((char *)fp + IMM(B)));
    NEXT();
}
OP(tailcall) { JIT_TAILCALL(fp); }
/* the same with the arguments `fp[X0] ..`: `callN` copies them to the callee frame, `tailcallN` and
   `selfcallN` move them to the parameter slots of the current frame at once; `selfcallN` jumps to
   the function head */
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
   continues with the callee, whose `ret` continues with the caller. It exists only in `LEAN_JIT=interp`,
   where no function has machine code. */
#ifdef JIT_INTERP
#define PCALL(k) OP(pcall##k) { \
    u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) \
    const jit_rt * rt_ = JIT_RT_FN(); \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); fp = cfp; \
    JIT_DISPATCH(c_); }
/* `pcallselfN`: a call of the current function, whose head is `TARGET` */
#define PCALLSELF(k) OP(pcallself##k) { \
    u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = ip + (int32_t)HOLE_WORD(JIT_HOLE_TARGET); fp = cfp; \
    JIT_DISPATCH(c_); }
#else
#define PCALL(k) OP(pcall##k) { u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) SLOT(A) = _JIT_FN(cfp); NEXT(); }
#define PCALLSELF(k) OP(pcallself##k) { u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) SLOT(A) = 0; GOTO(); }
#endif
#define CALLS(k) PCALL(k) PCALLSELF(k) \
    OP(call##k) { u64 * cfp = (u64 *)((char *)fp + IMM(B)); CA_LD##k CA_ST##k(cfp) SLOT(A) = _JIT_FN(cfp); NEXT(); }
CALLS(1) CALLS(2) CALLS(3) CALLS(4) CALLS(5) CALLS(6) CALLS(7) CALLS(8)

/* closures */
OP(apply_n) {
    SYNC();
    SLOT(A) = (u64)lean_apply_n(OBJ(B), IMM(C), (lean_object **)((char *)fp + IMM(D)));
    NEXT();
}
#ifdef JIT_INTERP
/* `papplyN`, the `applyN` of `LEAN_JIT=interp`: the application of a closure `f` of a JIT function to
   all its missing arguments `as` enters the function's bytecode like `pcallN`, if the function belongs to the environment and options of the
   current interpreter (words 4 and 5 of the value stack header). The first fixed argument of `f` is
   the function index, see `lower_pap`. The closure is consumed as by `lean_apply_n`. */
#define JIT_APPLY_FAST(k, ...) do { \
    lean_object * f_ = OBJ(B); \
    if (lean_is_scalar(f_)) break; \
    unsigned ar_ = lean_closure_arity(f_), nf_ = lean_closure_num_fixed(f_); \
    if (ar_ != nf_ + k || ar_ > 16 || lean_closure_fun(f_) != jit_cstub_table[ar_]) break; \
    lean_object ** fx_ = lean_closure_arg_cptr(f_); \
    jit_rt * rt_ = &jit_rt_table[lean_unbox(fx_[0])]; \
    const u64 * hdr_ = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1)); \
    if (rt_->env != hdr_[4] || rt_->opts != hdr_[5] || rt_->native) break; \
    u64 * cfp = (u64 *)((char *)fp + IMM(E)); \
    if (__builtin_expect(((uintptr_t)cfp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT, 0)) jit_stack_overflow(); \
    u64 as_[] = { __VA_ARGS__ }; \
    for (unsigned i = 1; i < nf_; i++) cfp[i - 1] = (u64)fx_[i]; \
    for (unsigned i = 0; i < k; i++) cfp[nf_ - 1 + i] = as_[i]; \
    if (lean_is_exclusive(f_)) { lean_free_object(f_); } \
    else { for (unsigned i = 1; i < nf_; i++) lean_inc(fx_[i]); lean_dec_ref(f_); } \
    u64 * r_ = cfp - JIT_RECORD / 8; \
    r_[0] = (u64)fp; r_[1] = (u64)kp; r_[2] = (u64)(ip + JIT_IWORDS(mask)); r_[3] = (u64)&SLOT(A); \
    const uint32_t * c_ = JIT_RT_CODE(rt_); kp = JIT_RT_CONSTS(rt_); fp = cfp; \
    JIT_DISPATCH(c_); } while (0)
#else
#define JIT_APPLY_FAST(k, ...)
#endif
#define APPLY(k, ...) \
    OP(apply_##k) { SYNC(); SLOT(A) = (u64)lean_apply_##k(OBJ(B), __VA_ARGS__); NEXT(); } \
    OP(papply_##k) { JIT_APPLY_FAST(k, CA_SLOTS##k); SYNC(); SLOT(A) = (u64)lean_apply_##k(OBJ(B), __VA_ARGS__); NEXT(); }
#define CA_SLOTS1 SLOT(X0)
#define CA_SLOTS2 CA_SLOTS1, SLOT(X1)
#define CA_SLOTS3 CA_SLOTS2, SLOT(X2)
#define CA_SLOTS4 CA_SLOTS3, SLOT(X3)
APPLY(1, OBJ(X0))
APPLY(2, OBJ(X0), OBJ(X1))
APPLY(3, OBJ(X0), OBJ(X1), OBJ(X2))
APPLY(4, OBJ(X0), OBJ(X1), OBJ(X2), OBJ(X3))

/* `fp[A] = lean_alloc_closure(K, B, C)` */
OP(alloc_closure) { SLOT(A) = (u64)lean_alloc_closure((void *)_JIT_K, IMM(B), IMM(C)); NEXT(); }

/* a constant load: `B` indexes the constant table of the current interpreter, whose address and
   length are in words 1 and 3 of the value stack header; entries are `{loaded, value}` pairs */
OP(ldconst) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    const u64 * t = (const u64 *)hdr[1] + 2 * (u64)IMM(B);
    if (__builtin_expect(IMM(B) < hdr[3] && t[0] != 0, 1)) {
        SLOT(A) = t[1];
        NEXT();
    }
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))_JIT_F)(_JIT_K, fp);
    NEXT();
}

/* Tiering. `tier` sits at the loop head of a function running as bytecode, with `K` its `jit_rt`: it
   counts entries and self tail calls, compiles the function at the threshold and continues in machine
   code at the same point, as the frame layouts agree. Machine code contains `tier` without effect. */
OP(tier) {
#ifdef JIT_INTERP
    jit_rt * rt = (jit_rt *)_JIT_K;
    if (__builtin_expect(rt->osr == 0, 1)) {
        if (__builtin_expect(++rt->count < jit_tier_threshold, 1)) NEXT();
        jit_tier_up(rt);
        if (!rt->osr) NEXT();
    }
    __attribute__((musttail)) return ((jit_handler)rt->osr)(fp, ip, 0, kp, base, 0);
#else
    __asm__ volatile("" : : "r"(_JIT_K));
    NEXT();
#endif
}

/* The bytecode of a function without bytecode, inside its `jit_rt`: enters the code of the function
   if it has some by now, else calls the function through the tree interpreter, which counts the call
   and links the function at `LEAN_JIT_LINK_THRESHOLD` calls. Machine code never contains `link`. */
OP(link) {
#ifdef JIT_INTERP
    jit_rt * rt = (jit_rt *)((char *)ip - offsetof(jit_rt, link));
    if (rt->native) { __attribute__((musttail)) return ((jit_handler)rt->native)(fp, ip, 0, kp, base, 0); }
    const uint32_t * c = JIT_RT_CODE(rt);
    if (c != rt->link) { kp = JIT_RT_CONSTS(rt); JIT_DISPATCH(c); }
    JIT_RETURN(jit_link_call(rt, fp));
#else
    NEXT();
#endif
}

/* the machine entry of a function that runs as bytecode, `K` its `jit_rt` */
OP(bc_entry) {
#ifdef JIT_INTERP
    __builtin_trap();
#else
    const jit_rt * rt = (const jit_rt *)_JIT_K;
    if (rt->native) { __attribute__((musttail)) return ((PN u64 (*)(u64 *))rt->native)(fp); }
    const uint32_t * c = JIT_RT_CODE(rt);
    return jit_interp_enter(fp, c, 0, JIT_RT_CONSTS(rt), fp, 0);
#endif
}

/* `*K += 1`: execution counter of `LEAN_JIT_STATS` */
OP(count) { (*(u64 *)_JIT_K)++; NEXT(); }

/* function prologue: checks both stacks, `F` throws */
OP(enter) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    NEXT();
}

/* `fp[A] = F(K, fp)`: calls of C++ helpers with a call-site record */
OP(helper) {
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))_JIT_F)(_JIT_K, fp);
    NEXT();
}

/* Coarse ops for the bytecode interpreter: one op per IR instruction, operands in the instruction.
   `jmp_movN`/`tailcall_movN`: the parallel move `fp[Xi] = fp[X(i+8)]` for `i < N`, then the jump or
   the tail call.
   `ctorN`: a constructor with tag B, N object fields `fp[Xi]` and C bytes of scalars. `reuseN`:
   the same in the cell of `fp[B]` unless it is a scalar, with tag `C & 0xff`, setting the tag if
   `C >> 8`, and D bytes of scalars. */
/* `enter_kN`: `enter` and `fp[Xi] = X(i+8)` for `i < N` */
OP(enter_k1) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8);
    NEXT();
}
OP(enter_k2) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9);
    NEXT();
}
OP(enter_k3) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10);
    NEXT();
}
OP(enter_k4) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11);
    NEXT();
}
OP(enter_k5) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12);
    NEXT();
}
OP(enter_k6) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13);
    NEXT();
}
OP(enter_k7) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14);
    NEXT();
}
OP(enter_k8) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) + IMM(E) > JIT_STACK_LIMIT || sp < hdr[2], 0)) {
        SYNC();
        ((void (*)(void))_JIT_F)();
    }
    SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14); SLOT(X7) = IMM(X15);
    NEXT();
}
/* `ldkN`: `enter_kN` without the stack checks, for bytecode, which checks the stacks on entry */
OP(ldk1) { SLOT(X0) = IMM(X8); NEXT(); }
OP(ldk2) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); NEXT(); }
OP(ldk3) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); NEXT(); }
OP(ldk4) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); NEXT(); }
OP(ldk5) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); NEXT(); }
OP(ldk6) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); NEXT(); }
OP(ldk7) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14); NEXT(); }
OP(ldk8) { SLOT(X0) = IMM(X8); SLOT(X1) = IMM(X9); SLOT(X2) = IMM(X10); SLOT(X3) = IMM(X11); SLOT(X4) = IMM(X12); SLOT(X5) = IMM(X13); SLOT(X6) = IMM(X14); SLOT(X7) = IMM(X15); NEXT(); }
/* two fields of one object: `fp[A] = *(u64*)(fp[B] + C)`, `fp[X0] = *(u64*)(fp[B] + X1)` */
OP(load64x2) { char * o = (char *)SLOT(B); u64 a = *(u64 *)(o + IMM(C)), b = *(u64 *)(o + IMM(X1)); SLOT(A) = a; SLOT(X0) = b; NEXT(); }
/* superinstructions from the op pair profile */
OP(dec2) { lean_dec(OBJ(A)); lean_dec(OBJ(B)); NEXT(); }
#ifdef JIT_INTERP
OP(inc_ret) { lean_object * o = OBJ(A); lean_inc(o); JIT_RETURN((u64)o); }
#else
OP(inc_ret) { lean_object * o = OBJ(A); lean_inc(o); return (u64)o; }
#endif
OP(ldconst_inc) {
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    const u64 * t = (const u64 *)hdr[1] + 2 * (u64)IMM(B);
    lean_object * o;
    if (__builtin_expect(IMM(B) < hdr[3] && t[0] != 0, 1)) {
        o = (lean_object *)t[1];
    } else {
        SYNC();
        o = (lean_object *)((u64 (*)(u64, u64 *))_JIT_F)(_JIT_K, fp);
    }
    lean_inc(o);
    SLOT(A) = (u64)o;
    NEXT();
}
OP(st_jmp_mov1) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); SLOT(X0) = v0; GOTO(); }
OP(st_jmp_mov2) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(st_jmp_mov3) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(st_jmp_mov4) { *(u64 *)((char *)SLOT(A) + IMM(B)) = SLOT(C); u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
/* `case_tagN`: jumps by the tag `t` of `fp[A]` to the word offset `Xt` if `t < N`, else continues.
   Bytecode only: machine code never contains it. */
OP(case_tag3) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 3) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)));
    __builtin_trap();
#endif
}
OP(case_tag4) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 4) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)));
    __builtin_trap();
#endif
}
OP(case_tag5) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 5) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)));
    __builtin_trap();
#endif
}
OP(case_tag6) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 6) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)));
    __builtin_trap();
#endif
}
OP(case_tag7) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 7) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)), "r"(IMM(X6)));
    __builtin_trap();
#endif
}
OP(case_tag8) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag(OBJ(A));
    if (t < 8) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(IMM(A)), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)), "r"(IMM(X6)), "r"(IMM(X7)));
    __builtin_trap();
#endif
}
OP(is_shared_br) { u64 r = !lean_is_exclusive(OBJ(X0)); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(is_tagged_ptr_br) { u64 r = !lean_is_scalar(OBJ(X0)); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
/* the coarse ops with one operand in `acc`, see `use_acc`: `A` of `case_tagN_r`, `dec2_r`, `inc_ret_r`; `B` of
   `load64x2_r`, `proj_inc_r`; `X0` of `is_shared_br_r`, `is_tagged_ptr_br_r`; the first source `X8` of
   `jmp_movN_r`, `tailcall_movN_r` */
OP(proj_inc_r) { lean_object * o = *(lean_object **)((char *)ACC + IMM(C)); lean_inc(o); SLOT(A) = (u64)o; NEXT(); }
OP(load64x2_r) { char * o = (char *)ACC; u64 a = *(u64 *)(o + IMM(C)), b = *(u64 *)(o + IMM(X1)); SLOT(A) = a; SLOT(X0) = b; NEXT(); }
OP(dec2_r) { lean_dec((lean_object *)ACC); lean_dec(OBJ(B)); NEXT(); }
#ifdef JIT_INTERP
OP(inc_ret_r) { lean_object * o = (lean_object *)ACC; lean_inc(o); JIT_RETURN((u64)o); }
#else
OP(inc_ret_r) { lean_object * o = (lean_object *)ACC; lean_inc(o); return (u64)o; }
#endif
OP(is_shared_br_r) { u64 r = !lean_is_exclusive((lean_object *)ACC); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(is_tagged_ptr_br_r) { u64 r = !lean_is_scalar((lean_object *)ACC); SLOT(A) = r; if (r == IMM(B)) GOTO(); NEXT(); }
OP(case_tag3_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 3) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)));
    __builtin_trap();
#endif
}
OP(case_tag4_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 4) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)));
    __builtin_trap();
#endif
}
OP(case_tag5_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 5) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)));
    __builtin_trap();
#endif
}
OP(case_tag6_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 6) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)));
    __builtin_trap();
#endif
}
OP(case_tag7_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 7) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)), "r"(IMM(X6)));
    __builtin_trap();
#endif
}
OP(case_tag8_r) {
#ifdef JIT_INTERP
    unsigned t = lean_obj_tag((lean_object *)ACC);
    if (t < 8) JIT_DISPATCH(ip + (int32_t)(&HOLE_WORD(JIT_HOLE_X0))[t]);
    NEXT();
#else
    __asm__ volatile("" : : "r"(ACC), "r"(IMM(X0)), "r"(IMM(X1)), "r"(IMM(X2)), "r"(IMM(X3)), "r"(IMM(X4)), "r"(IMM(X5)), "r"(IMM(X6)), "r"(IMM(X7)));
    __builtin_trap();
#endif
}
OP(jmp_mov1_r) { u64 v0 = ACC; SLOT(X0) = v0; GOTO(); }
OP(jmp_mov2_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(jmp_mov3_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(jmp_mov4_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
OP(jmp_mov5_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; GOTO(); }
OP(jmp_mov6_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; GOTO(); }
OP(jmp_mov7_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; GOTO(); }
OP(jmp_mov8_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; GOTO(); }
OP(tailcall_mov1_r) { u64 v0 = ACC; SLOT(X0) = v0; JIT_TAILCALL(fp); }
OP(tailcall_mov2_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; JIT_TAILCALL(fp); }
OP(tailcall_mov3_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; JIT_TAILCALL(fp); }
OP(tailcall_mov4_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; JIT_TAILCALL(fp); }
OP(tailcall_mov5_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; JIT_TAILCALL(fp); }
OP(tailcall_mov6_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; JIT_TAILCALL(fp); }
OP(tailcall_mov7_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; JIT_TAILCALL(fp); }
OP(tailcall_mov8_r) { u64 v0 = ACC; u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; JIT_TAILCALL(fp); }
OP(jmp_mov1) { u64 v0 = SLOT(X8); SLOT(X0) = v0; GOTO(); }
OP(jmp_mov2) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; GOTO(); }
OP(jmp_mov3) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; GOTO(); }
OP(jmp_mov4) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; GOTO(); }
OP(jmp_mov5) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; GOTO(); }
OP(jmp_mov6) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; GOTO(); }
OP(jmp_mov7) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; GOTO(); }
OP(jmp_mov8) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; GOTO(); }
OP(tailcall_mov1) { u64 v0 = SLOT(X8); SLOT(X0) = v0; JIT_TAILCALL(fp); }
OP(tailcall_mov2) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); SLOT(X0) = v0; SLOT(X1) = v1; JIT_TAILCALL(fp); }
OP(tailcall_mov3) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; JIT_TAILCALL(fp); }
OP(tailcall_mov4) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; JIT_TAILCALL(fp); }
OP(tailcall_mov5) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; JIT_TAILCALL(fp); }
OP(tailcall_mov6) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; JIT_TAILCALL(fp); }
OP(tailcall_mov7) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; JIT_TAILCALL(fp); }
OP(tailcall_mov8) { u64 v0 = SLOT(X8); u64 v1 = SLOT(X9); u64 v2 = SLOT(X10); u64 v3 = SLOT(X11); u64 v4 = SLOT(X12); u64 v5 = SLOT(X13); u64 v6 = SLOT(X14); u64 v7 = SLOT(X15); SLOT(X0) = v0; SLOT(X1) = v1; SLOT(X2) = v2; SLOT(X3) = v3; SLOT(X4) = v4; SLOT(X5) = v5; SLOT(X6) = v6; SLOT(X7) = v7; JIT_TAILCALL(fp); }
OP(ctor1) { lean_object * o = lean_alloc_ctor(IMM(B), 1, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor2) { lean_object * o = lean_alloc_ctor(IMM(B), 2, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor3) { lean_object * o = lean_alloc_ctor(IMM(B), 3, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor4) { lean_object * o = lean_alloc_ctor(IMM(B), 4, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor5) { lean_object * o = lean_alloc_ctor(IMM(B), 5, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor6) { lean_object * o = lean_alloc_ctor(IMM(B), 6, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor7) { lean_object * o = lean_alloc_ctor(IMM(B), 7, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); SLOT(A) = (u64)o; NEXT(); }
OP(ctor8) { lean_object * o = lean_alloc_ctor(IMM(B), 8, IMM(C)); lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); lean_ctor_set(o, 7, OBJ(X7)); SLOT(A) = (u64)o; NEXT(); }
OP(reuse1) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 1, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse2) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 2, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse3) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 3, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse4) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 4, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse5) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 5, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse6) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 6, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse7) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 7, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); SLOT(A) = (u64)o; NEXT();
}
OP(reuse8) {
    lean_object * o = OBJ(B); unsigned c = IMM(C);
    if (lean_is_scalar(o)) o = lean_alloc_ctor(c & 0xff, 8, IMM(D)); else if (c >> 8) lean_ctor_set_tag(o, (uint8_t)c);
    lean_ctor_set(o, 0, OBJ(X0)); lean_ctor_set(o, 1, OBJ(X1)); lean_ctor_set(o, 2, OBJ(X2)); lean_ctor_set(o, 3, OBJ(X3)); lean_ctor_set(o, 4, OBJ(X4)); lean_ctor_set(o, 5, OBJ(X5)); lean_ctor_set(o, 6, OBJ(X6)); lean_ctor_set(o, 7, OBJ(X7)); SLOT(A) = (u64)o; NEXT();
}

/* floats */
OP(box_float)   { SLOT(A) = (u64)lean_box_float(F64(B)); NEXT(); }
OP(unbox_float) { SET_F64(A, lean_unbox_float(OBJ(B))); NEXT(); }
OP(box_float32)   { SLOT(A) = (u64)lean_box_float32(F32(B)); NEXT(); }
OP(unbox_float32) { SET_F32(A, lean_unbox_float32(OBJ(B))); NEXT(); }

/* calls of native functions with integer-class arguments: `fp[A] = F(fp[X0], ..)`,
   with the result type `T` */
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
    OP(ncall##k##_##sfx) { SYNC(); SLOT(A) = (u64)((T (*)(NC_TYS##k))_JIT_F)(NC_ARGS##k); NEXT(); }
#define NCALLS(k) NCALL(k, u64, u64) NCALL(k, uint32_t, u32) NCALL(k, uint16_t, u16) NCALL(k, uint8_t, u8)
NCALLS(0) NCALLS(1) NCALLS(2) NCALLS(3) NCALLS(4) NCALLS(5) NCALLS(6)
NCALLS(7) NCALLS(8) NCALLS(9) NCALLS(10) NCALLS(11) NCALLS(12)

#include "ext_stencils.inc"

#ifdef JIT_INTERP
#define JIT_HANDLER(n) op_##n,
/* `a__b`: the body of `a`, then the handler of `b` without a dispatch; `a__b__c`: the same with `b__c` */
#define JIT_FUSE2(a, b) PN u64 op_##a##__##b(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, JIT_MFLAGS(a) | (u64)JIT_FOP_##a##__##b << 32); }
#define JIT_FUSE3(a, b, c) PN u64 op_##a##__##b##__##c(u64 * fp, const uint32_t * ip, u64 mask_in, const u64 * kp, u64 * base, u64 acc) { \
    (void)mask_in; JIT_ENTER_BODY(a, JIT_MFLAGS(a) | (u64)JIT_FOP_##a##__##b##__##c << 32); }
JIT_FUSED2(JIT_FUSE2)
JIT_FUSED3(JIT_FUSE3)
#define JIT_HANDLER2(a, b) op_##a##__##b,
#define JIT_HANDLER3(a, b, c) op_##a##__##b##__##c,
/* the handlers of the ops of `stencil_ops.h`, then of the superinstructions */
const jit_handler jit_handlers[] = { JIT_OPS(JIT_HANDLER) JIT_FUSED2(JIT_HANDLER2) JIT_FUSED3(JIT_HANDLER3) };
/* `LEAN_JIT_OPCOUNT`: the handler of every instruction, which counts it and runs its op */
jit_handler jit_count_op(const uint32_t * ip);
PN u64 jit_counting(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc) {
    jit_handler h = jit_count_op(ip);
    __attribute__((musttail)) return h(fp, ip, mask, kp, base, acc);
}
jit_rt * jit_rt_table;
u64 jit_tier_threshold = ~(u64)0;
/* every entry into bytecode checks both stacks; a frame is smaller than the distance between
   `JIT_STACK_LIMIT` and the guard at the end of the value stack */
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc) {
    (void)mask; (void)acc;
    const u64 * hdr = (const u64 *)((uintptr_t)fp & ~(uintptr_t)(JIT_STACK_SIZE - 1));
    uintptr_t sp;
    __asm__ volatile("mov %%rsp, %0" : "=r"(sp));
    if (__builtin_expect(((uintptr_t)fp & (JIT_STACK_SIZE - 1)) > JIT_STACK_LIMIT || sp < hdr[2], 0))
        jit_stack_overflow();
    JIT_DISPATCH(ip);
}
#endif
#endif
