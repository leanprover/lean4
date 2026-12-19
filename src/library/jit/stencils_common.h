/*
Copyright (c) 2026 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Definitions shared by the handlers of the bytecode interpreter (`stencils.cpp`) and the JIT runtime
(`ir_jit.h`).
*/
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "jit_ops.h"
#include "fused_ops.h"

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `JIT_STACK_SIZE` bytes aligned to its size.
   Its first word holds the first free slot, which the JIT runtime reads when native code enters
   bytecode again. */
#define JIT_STACK_SIZE (64ull << 20)
/* JIT functions throw a stack space exception when their frame would end beyond this offset in the
   value stack, or when the native stack pointer is below the limit in word 2 of the header */
#define JIT_STACK_LIMIT (JIT_STACK_SIZE - (2ull << 20))
/* the largest frame; bytecode entries check only the start of a frame against `JIT_STACK_LIMIT` */
#define JIT_MAX_FRAME (512ull << 10)
/* The return record of a bytecode call by `pcallN`, in the last `JIT_RECORD` bytes of the caller's
   frame, right below the callee's frame: the caller's `fp` and `kp`, the address of the next
   instruction and the address of the result slot. */
#define JIT_RECORD 32
/* the words of the op field of an instruction: the address of the handler of its op */
#define JIT_OPW 2

/* the runtime record of a JIT function, shared by the bytecode interpreter and C++: its bytecode and
   constant pool. Until its first call, `code` is `link`, the bytecode of one `link`
   instruction. `consts` is written before `code`, so a reader that loads `code` first with
   acquire order sees the matching `consts`. */
typedef struct jit_rt { const uint32_t * code; const u64 * consts; uint32_t link[2]; } jit_rt;
#define JIT_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define JIT_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)

/* The operands of an instruction, in this order; an op has a subset of them, see `jit_op_masks`.
   `A` .. `E`, `X0` .. `X15` are 32-bit operands (slot byte offsets, immediates, word offsets of
   branch targets), `K` and `F` index the constant pool `kp`, `FN` is a function index and `TARGET`
   the word offset of a branch target relative to the instruction. */
enum jit_hole {
    JIT_HOLE_A, JIT_HOLE_B, JIT_HOLE_C, JIT_HOLE_D, JIT_HOLE_E,
    JIT_HOLE_X0, JIT_HOLE_X1, JIT_HOLE_X2, JIT_HOLE_X3, JIT_HOLE_X4, JIT_HOLE_X5, JIT_HOLE_X6, JIT_HOLE_X7,
    JIT_HOLE_X8, JIT_HOLE_X9, JIT_HOLE_X10, JIT_HOLE_X11, JIT_HOLE_X12, JIT_HOLE_X13, JIT_HOLE_X14, JIT_HOLE_X15,
    JIT_HOLE_K, JIT_HOLE_F, JIT_HOLE_FN, JIT_HOLE_TARGET
};
/* flags of an operand mask: the operand `A` is a slot `fp[A]`; the op only reads `fp[A]` */
#define JIT_SLOT_A (1u << 31)
#define JIT_SRC_A (1u << 30)
#define JIT_NUM_HOLES(mask) __builtin_popcount((uint32_t)(mask) & 0x3fffffffu)

#define JIT_OP_ENUM(n) JIT_OP_##n,
#define JIT_OP_ENUM_EXT(f) JIT_EXT_VARIANTS(JIT_OP_ENUM, f)
enum jit_op { JIT_OPS(JIT_OP_ENUM) JIT_EXT_FNS(JIT_OP_ENUM_EXT) JIT_OP_COUNT };
/* the superinstructions of `fused_ops.h`; superinstruction `JIT_FOP_a__b` has the handler with the
   same index */
#define JIT_FOP2(a, b) JIT_FOP_##a##__##b,
#define JIT_FOP3(a, b, c) JIT_FOP_##a##__##b##__##c,
#define JIT_JFOP(a, h) JIT_FOP_##a##__to__##h,
#define JIT_HFOP(a, h) JIT_FOP_##a##__then__##h,
enum { JIT_FOP_FIRST = JIT_OP_COUNT - 1, JIT_FUSED2(JIT_FOP2) JIT_FUSED3(JIT_FOP3) JIT_JFUSED(JIT_JFOP) JIT_HFUSED(JIT_HFOP) JIT_FOP_END };
/* the index of each handler in `jit_handlers`: `JIT_H_h` for an op or superinstruction `h` */
#define JIT_H_OP(n) JIT_H_##n = JIT_OP_##n,
#define JIT_H_OP_EXT(f) JIT_EXT_VARIANTS(JIT_H_OP, f)
#define JIT_H_FOP2(a, b) JIT_H_##a##__##b = JIT_FOP_##a##__##b,
#define JIT_H_FOP3(a, b, c) JIT_H_##a##__##b##__##c = JIT_FOP_##a##__##b##__##c,
#define JIT_H_JFOP(a, h) JIT_H_##a##__to__##h = JIT_FOP_##a##__to__##h,
#define JIT_H_HFOP(a, h) JIT_H_##a##__then__##h = JIT_FOP_##a##__then__##h,
enum { JIT_OPS(JIT_H_OP) JIT_EXT_FNS(JIT_H_OP_EXT) JIT_FUSED2(JIT_H_FOP2) JIT_FUSED3(JIT_H_FOP3) JIT_JFUSED(JIT_H_JFOP)
       JIT_HFUSED(JIT_H_HFOP) };

#define PN __attribute__((preserve_none))
extern "C" {
/* A handler runs the instruction at `ip` on the frame `fp` with the constant pool `kp`, see
   `stencils.cpp`. */
typedef PN u64 (*jit_handler)(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
/* the handler of each op (`nullptr` for an op of `JIT_EXT_VARIANTS` that `stencils.cpp` does not
   define), then of each superinstruction */
extern const jit_handler jit_handlers[];
/* the operands of each op: bit `h` for operand `h`, and the flags `JIT_SLOT_A` and `JIT_SRC_A` */
extern const uint32_t jit_op_masks[];
extern jit_rt * jit_rt_table;
/* the C function of a closure of a JIT function by arity (the index included), see `JIT_APPLY_FAST` */
extern void * const jit_cstub_table[];
PN u64 jit_interp_enter(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
/* `LEAN_JIT_OPCOUNT`: the handler of every instruction, which counts it and runs its op */
PN u64 jit_counting(u64 * fp, const uint32_t * ip, u64 mask, const u64 * kp, u64 * base, u64 acc);
jit_handler jit_count_op(const uint32_t * ip);
u64 jit_link_call(jit_rt * rt, u64 * fp);
[[noreturn]] __attribute__((cold)) void jit_stack_overflow();
}
