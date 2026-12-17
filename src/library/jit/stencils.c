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

/* `fp[A] = F(K, fp)`: calls of C++ helpers with a call-site record */
OP(helper) {
    SYNC();
    SLOT(A) = ((u64 (*)(u64, u64 *))_JIT_F)(_JIT_K, fp);
    NEXT();
}

/* Coarse ops for the bytecode interpreter: one op per IR instruction, operands in the instruction.
   `jmp_movN`/`tailcall_movN`: the parallel move `fp[Xi] = fp[X(i+8)]` for `i < N`, then the jump or
   the tail call. `callN`: arguments `fp[Xi]` into the callee frame at byte offset B, then the call.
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
/* two fields of one object: `fp[A] = *(u64*)(fp[B] + C)`, `fp[X0] = *(u64*)(fp[B] + X1)` */
OP(load64x2) { char * o = (char *)SLOT(B); u64 a = *(u64 *)(o + IMM(C)), b = *(u64 *)(o + IMM(X1)); SLOT(A) = a; SLOT(X0) = b; NEXT(); }
/* superinstructions from the op pair profile */
OP(dec2) { lean_dec(OBJ(A)); lean_dec(OBJ(B)); NEXT(); }
OP(inc_ret) { lean_object * o = OBJ(A); lean_inc(o); return (u64)o; }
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
OP(call1) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call2) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call3) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call4) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); cf[3] = SLOT(X3); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call5) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); cf[3] = SLOT(X3); cf[4] = SLOT(X4); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call6) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); cf[3] = SLOT(X3); cf[4] = SLOT(X4); cf[5] = SLOT(X5); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call7) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); cf[3] = SLOT(X3); cf[4] = SLOT(X4); cf[5] = SLOT(X5); cf[6] = SLOT(X6); SLOT(A) = _JIT_FN(cf); NEXT(); }
OP(call8) { u64 * cf = (u64 *)((char *)fp + IMM(B)); cf[0] = SLOT(X0); cf[1] = SLOT(X1); cf[2] = SLOT(X2); cf[3] = SLOT(X3); cf[4] = SLOT(X4); cf[5] = SLOT(X5); cf[6] = SLOT(X6); cf[7] = SLOT(X7); SLOT(A) = _JIT_FN(cf); NEXT(); }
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
jit_handler jit_handlers[] = { JIT_OPS(JIT_HANDLER) };
/* `LEAN_JIT_OPCOUNT`: every dispatch goes through `jit_counting`, which counts the instruction */
static const jit_handler jit_real_handlers[] = { JIT_OPS(JIT_HANDLER) };
void jit_count_op(const uint32_t * ip);
static PN u64 jit_counting(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp) {
    jit_count_op(ip);
    __attribute__((musttail)) return jit_real_handlers[ip[0]](fp, ip, mask, kp);
}
void jit_count_ops_enable(void) {
    for (unsigned i = 0; i < JIT_OP_COUNT; i++) jit_handlers[i] = jit_counting;
}
jit_rt * jit_rt_table;
u64 jit_tier_threshold = ~(u64)0;
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, uint32_t mask, const u64 * kp) {
    (void)mask;
    JIT_DISPATCH(ip);
}
#endif
#endif
