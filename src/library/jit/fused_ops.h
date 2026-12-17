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
    X(load64x2_r, pcallself1)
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
    X(load64_r, inc_r, ncall2_u64)
