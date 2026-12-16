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
OP(ret)       { return SLOT(A); }
OP(reti)      { return IMM(A); }
OP(unreachable) { lean_internal_panic_unreachable(); }

/* calls of JIT functions; the callee frame starts at byte offset B */
OP(call) {
    SLOT(A) = _JIT_FN((u64 *)((char *)fp + IMM(B)));
    NEXT();
}
OP(tailcall) { JIT_TAILCALL(fp); }

/* closures */
OP(apply_n) {
    SYNC();
    SLOT(A) = (u64)lean_apply_n(OBJ(B), IMM(C), (lean_object **)((char *)fp + IMM(D)));
    NEXT();
}
OP(apply_1) { SYNC(); SLOT(A) = (u64)lean_apply_1(OBJ(B), OBJ(X0)); NEXT(); }
OP(apply_2) { SYNC(); SLOT(A) = (u64)lean_apply_2(OBJ(B), OBJ(X0), OBJ(X1)); NEXT(); }
OP(apply_3) { SYNC(); SLOT(A) = (u64)lean_apply_3(OBJ(B), OBJ(X0), OBJ(X1), OBJ(X2)); NEXT(); }
OP(apply_4) { SYNC(); SLOT(A) = (u64)lean_apply_4(OBJ(B), OBJ(X0), OBJ(X1), OBJ(X2), OBJ(X3)); NEXT(); }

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
    __attribute__((musttail)) return ((jit_handler)rt->osr)(fp, ip, 0, kp);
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
    if (rt->native) { __attribute__((musttail)) return ((jit_handler)rt->native)(fp, ip, 0, kp); }
    const uint32_t * c = JIT_RT_CODE(rt);
    if (c != rt->link) { __attribute__((musttail)) return jit_interp_enter(fp, c, 0, JIT_RT_CONSTS(rt)); }
    return jit_link_call(rt, fp);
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
    return jit_interp_enter(fp, c, 0, JIT_RT_CONSTS(rt));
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

/* records the end of the frame before a stencil whose callee can enter compiled code again */
OP(sync) { SYNC(); NEXT(); }

/* `fp[A] = F(K, fp)`: calls of C++ helpers with a call-site record */
OP(helper) {
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))_JIT_F)(_JIT_K, fp);
    NEXT();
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
const jit_handler jit_handlers[] = { JIT_OPS(JIT_HANDLER) };
jit_rt * jit_rt_table;
u64 jit_tier_threshold = ~(u64)0;
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp) {
    (void)mask;
    JIT_DISPATCH(ip);
}
#endif
