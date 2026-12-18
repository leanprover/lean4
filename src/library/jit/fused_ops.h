/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Superinstructions of the bytecode interpreter. `X(a, b)` in `JIT_FUSED2` is the op `a__b`: the body
of `a`, then a direct jump to the handler of `b`, which reads the next instruction. `X(a, b, c)` in
`JIT_FUSED3` is `a__b__c`: the body of `a`, then a direct jump to the handler of `b__c`, which must
be in `JIT_FUSED2`. The encoder writes `a__b` in place of the op of an instruction `a` whose next
instruction is `b`, so the instruction keeps its operands and `b` keeps its op for jumps to it.
*/
#pragma once
/* ordered by the mean share of dispatches of each pair (or triple) that runs in sequence, over the
   compile_bench programs and two elab_bench files; `LEAN_JIT_FUSE=n,m` uses the first `n` pairs and
   the first `m` triples */
#define JIT_FUSED2(X) \
    X(ext_lean_nat_add, dec) \
    X(br_tag_eq, load64x2_r) \
    X(load64, is_shared_br) \
    X(dec, jmp_mov3) \
    X(load64, dec_r) \
    X(dec, ext_lean_nat_add) \
    X(dec_r, jmp_mov2) \
    X(store64, st_jmp_mov1) \
    X(ldk2, br_tag_eq) \
    X(dec_ref, ext_lean_nat_add) \
    X(ext_lean_string_length_r0, dec_ref) \
    X(ncall1_u64, ext_lean_string_length_r0) \
    X(extbr_lean_nat_dec_lt, ncall1_u64) \
    X(proj_inc, dec_ref) \
    X(ldconst, ext_lean_array_get_borrowed_r0) \
    X(ext_lean_uint32_add_r1, ret_r) \
    X(dec_ref, br_eq) \
    X(dec, br_eq) \
    X(ncall2_u64, ldconst) \
    X(helper, dec_ref) \
    X(load64_r, inc_r) \
    X(load64x2_r, load64_r) \
    X(inc_r, ncall2_u64) \
    X(ldconst, helper) \
    X(ctor2, ret_r) \
    X(ldk1, case_tag6) \
    X(proj_inc, dec) \
    X(load64x2, is_shared_br) \
    X(ext_lean_nat_add, br_eq) \
    X(br_tag_eq_r, load64) \
    X(load64x2_r, is_shared_br) \
    X(ldk1, br_tag_eq) \
    X(ldk8, br_tag_eq) \
    X(ncall2_u64, br_eq) \
    X(dec, ncall2_u64) \
    X(ncall2_u8, br_eq_r) \
    X(load64x2_r, ncall2_u8) \
    X(ldk2, extbr_lean_uint32_dec_eq) \
    X(ext_lean_uint32_add_r1, pcallself1) \
    X(load64x2_r, pcallself1) \
    X(dec, pmov3) \
    X(dec_r, pmov2) \
    X(store64, st_pmov1)
/* `X(a, h)` in `JIT_JFUSED` is the op `a__to__h` of an op `a` with a jump: the body of `a`, then, if it
   jumps, a direct jump to the handler `h` (an op or a superinstruction) of the jump target. The
   encoder writes `a__to__h` in place of the op of an instruction `a` whose jump target has the
   handler `h`. */
#define JIT_JFUSED(X) \
    X(br_eq, st_pmov1) \
    X(is_shared_br, pmov2) \
    X(is_shared_br, load64__dec_r__pmov2) \
    X(pcallself1, ldk2__then__br_tag_eq__load64x2_r) \
    X(jmp_mov3, extbr_lean_nat_dec_lt__ncall1_u64__ext_lean_string_length_r0) \
    X(br_tag_eq, ret) \
    X(pcallself1, ldk1__then__case_tag6__then__ret) \
    X(br_eq, store64__st_pmov1) \
    X(jmp_mov2_r, extbr_lean_usize_dec_lt) \
    X(pcallself2, ldk2__extbr_lean_uint32_dec_eq) \
    X(pcallself3, ldk8__br_tag_eq) \
    X(br_tag_eq, load8) \
    X(br_tag_eq, ctor1) \
    X(br_tag_eq, load64x2) \
    X(jmp_mov2_r, pcallself1) \
    X(jmp_mov2, proj_inc) \
    X(br_tag_eq, load64) \
    X(extbr_lean_usize_dec_eq, ext_lean_array_uget_borrowed) \
    X(jmp_mov1, proj_inc) \
    X(br_eq, jmp_mov1) \
    X(br_eq, st_pmov1__then__br_eq__to__st_pmov1) \
    X(br_eq, st_pmov1__then__ext_lean_nat_add) \
    X(br_eq, jmp_mov1__to__proj_inc) \
    X(jmp_mov2, proj_inc__then__proj_inc_r) \
    X(br_eq, st_pmov1__then__br_eq) \
    X(br_tag_eq, load8__then__br_eq_r) \
    X(jmp_mov2_r, extbr_lean_usize_dec_lt__then__ext_lean_array_uget_borrowed) \
    X(br_tag_eq, ctor1__then__ret_r) \
    X(br_eq, st_pmov1__then__ret) \
    X(jmp_mov2_r, pcallself1__to__ldk1__then__case_tag6__then__ret)
/* `X(a, h)` in `JIT_HFUSED` is the op `a__then__h`: the body of `a`, then a direct jump to the handler
   `h` (an op or a superinstruction) of the next instruction. The encoder writes `a__then__h` in place
   of the op of an instruction `a` whose next instruction has the handler `h`, before it tries
   `JIT_FUSED2` and `JIT_FUSED3`. */
#define JIT_HFUSED(X) \
    X(load64, is_shared_br__to__pmov2) \
    X(load64, is_shared_br__to__load64__dec_r__pmov2) \
    X(mov, mov) \
    X(mov, mov__then__mov) \
    X(ldk2, br_tag_eq__load64x2_r) \
    X(ext_lean_nat_add, dec__ext_lean_nat_add__dec) \
    X(dec, ext_lean_nat_add__dec__jmp_mov3) \
    X(pmov2, load64__is_shared_br) \
    X(ncall1_u64, ext_lean_string_length_r0__dec_ref__ext_lean_nat_add) \
    X(dec_ref, ext_lean_nat_add__dec__ext_lean_nat_add) \
    X(extbr_lean_nat_dec_lt, ncall1_u64__ext_lean_string_length_r0__dec_ref) \
    X(ext_lean_string_length_r0, dec_ref__ext_lean_nat_add__dec) \
    X(dec, jmp_mov3__to__extbr_lean_nat_dec_lt__ncall1_u64__ext_lean_string_length_r0) \
    X(st_pmov1, br_eq) \
    X(st_pmov1, br_eq__to__st_pmov1) \
    X(br_tag_eq_r, load64__is_shared_br) \
    X(load64x2, is_shared_br__to__pmov2) \
    X(br_tag_eq_r, proj_inc__dec_ref) \
    X(load64x2_r, pcallself1__to__ldk2__then__br_tag_eq__load64x2_r) \
    X(br_tag_eq, load64x2_r__then__pcallself1__to__ldk2__then__br_tag_eq__load64x2_r) \
    X(ext_lean_uint32_add_r1, pcallself1__to__ldk2__then__br_tag_eq__load64x2_r) \
    X(ctor1, ret_r) \
    X(st_pmov1, ret) \
    X(dec_ref, ext_lean_usize_add) \
    X(ext_lean_uint32_to_nat, ldconst__ext_lean_array_get_borrowed_r0) \
    X(ext_lean_uint64_shift_right, ext_lean_uint64_xor) \
    X(extbr_lean_usize_dec_lt, ext_lean_array_uget_borrowed) \
    X(ext_lean_nat_add, dec2) \
    X(inc, inc) \
    X(ldk1, br_tag_eq__load64x2_r) \
    X(ext_lean_usize_add, jmp_mov2_r__to__extbr_lean_usize_dec_lt) \
    X(ldconst, extbr_lean_int_dec_eq) \
    X(load64x2, load64) \
    X(load64x2, load8) \
    X(load8, load64__is_shared_br) \
    X(load8, br_eq_r) \
    X(dec, jmp_mov2) \
    X(ext_lean_array_get_size, extbr_lean_nat_dec_lt_r1) \
    X(st_pmov1, ext_lean_nat_add) \
    X(case_tag6, ret) \
    X(load64x2, jmp_mov2_r__to__pcallself1) \
    X(extbr_lean_nat_dec_lt, ext_lean_nat_add__br_eq) \
    X(proj_inc, proj_inc_r) \
    X(dec2, jmp_mov2__to__proj_inc__then__proj_inc_r) \
    X(ldconst_inc, ret_r) \
    X(store8_r, store8) \
    X(ctor3, store8_r) \
    X(ext_lean_nat_add, dec__then__ext_lean_nat_add__dec__jmp_mov3) \
    X(ext_lean_string_length_r0, dec_ref__then__ext_lean_nat_add__dec__ext_lean_nat_add) \
    X(ext_lean_nat_add, dec__then__jmp_mov3__to__extbr_lean_nat_dec_lt__ncall1_u64__ext_lean_string_length_r0) \
    X(extbr_lean_nat_dec_lt, ncall1_u64__then__ext_lean_string_length_r0__dec_ref__ext_lean_nat_add) \
    X(ldk1, case_tag6__then__ret) \
    X(pmov2, load64__then__is_shared_br__to__pmov2) \
    X(br_tag_eq_r, load64__then__is_shared_br__to__load64__dec_r__pmov2) \
    X(ext_lean_usize_add, jmp_mov2_r__to__extbr_lean_usize_dec_lt__then__ext_lean_array_uget_borrowed) \
    X(proj_inc, dec_ref__then__ext_lean_usize_add) \
    X(load8, load64__then__is_shared_br__to__pmov2) \
    X(mov, mov__then__mov__then__mov) \
    X(st_pmov1, ext_lean_nat_add__then__dec2) \
    X(pmov2, load64__then__is_shared_br__to__load64__dec_r__pmov2) \
    X(ctor3, store8_r__then__store8) \
    X(extbr_lean_uint32_dec_lt, ext_lean_uint32_to_nat__then__ldconst__ext_lean_array_get_borrowed_r0) \
    X(ext_lean_array_get_borrowed_r0, unbox_r) \
    X(unbox_r, extbr_lean_uint32_dec_lt_r0) \
    X(pmov2, extbr_lean_nat_dec_lt__then__ext_lean_nat_add__br_eq) \
    X(pmov2, ext_lean_unbox_uint64) \
    X(proj_inc_r, br_tag_eq_r__load64) \
    X(proj_inc, proj_inc_r__then__br_tag_eq_r__load64) \
    X(store8, ret_r) \
    X(pmov2, br_eq)
#define JIT_FUSED3(X) \
    X(ext_lean_nat_add, dec, jmp_mov3) \
    X(load64, dec_r, jmp_mov2) \
    X(dec, ext_lean_nat_add, dec) \
    X(ext_lean_nat_add, dec, ext_lean_nat_add) \
    X(dec_ref, ext_lean_nat_add, dec) \
    X(ext_lean_string_length_r0, dec_ref, ext_lean_nat_add) \
    X(ncall1_u64, ext_lean_string_length_r0, dec_ref) \
    X(extbr_lean_nat_dec_lt, ncall1_u64, ext_lean_string_length_r0) \
    X(inc_r, ncall2_u64, ldconst) \
    X(load64_r, inc_r, ncall2_u64) \
    X(ext_lean_nat_add, dec, pmov3) \
    X(load64, dec_r, pmov2)
