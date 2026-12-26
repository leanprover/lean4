/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Definitions shared by the handlers of the bytecode interpreter (`handlers.cpp`) and its C++ part
(`ir_bytecode.h`).
*/
#pragma once
#include <stddef.h>
#include <stdint.h>
#include "ops.h"

typedef uint64_t u64;

/* The value stack of each thread is a reservation of `BC_STACK_SIZE` bytes aligned to its size.
   Its first word holds the first free slot, which `bc_entry_scope` reads when native code enters
   bytecode again. */
#define BC_STACK_SIZE (64ull << 20)
/* Bytecode functions throw a stack space exception when their frame would end beyond this offset in the
   value stack, or when the native stack pointer is below the limit in word 2 of the header */
#define BC_STACK_LIMIT (BC_STACK_SIZE - (2ull << 20))
/* the largest frame; bytecode entries check only the start of a frame against `BC_STACK_LIMIT` */
#define BC_MAX_FRAME (512ull << 10)
/* The return record of a bytecode call by `pcallN`, in the last `BC_RECORD` bytes of the caller's
   frame, right below the callee's frame: the caller's `fp` and `kp`, the address of the next
   instruction and the address of the result slot. */
#define BC_RECORD 32
/* the words of the op field of an instruction: the address of the handler of its op */
#define BC_OPW 2

/* the runtime record of a bytecode function, shared by the bytecode interpreter and C++: its bytecode and
   constant pool. Until its first call, `code` is `link`, the bytecode of one `link`
   instruction. `consts` is written before `code`, so a reader that loads `code` first with
   acquire order sees the matching `consts`. */
typedef struct bc_rt { const uint32_t * code; const u64 * consts; uint32_t link[2]; } bc_rt;
#define BC_RT_CODE(rt) __atomic_load_n(&(rt)->code, __ATOMIC_ACQUIRE)
#define BC_RT_CONSTS(rt) __atomic_load_n(&(rt)->consts, __ATOMIC_ACQUIRE)

/* The operands of an instruction, in this order; an op has a subset of them, see `bc_op_masks`.
   `A` .. `E`, `X0` .. `X15` are 32-bit operands (slot byte offsets, immediates, word offsets of
   branch targets), `K` and `F` index the constant pool `kp`, `FN` is a function index and `TARGET`
   the word offset of a branch target relative to the instruction. */
enum bc_opnd {
    BC_OPND_A, BC_OPND_B, BC_OPND_C, BC_OPND_D, BC_OPND_E,
    BC_OPND_X0, BC_OPND_X1, BC_OPND_X2, BC_OPND_X3, BC_OPND_X4, BC_OPND_X5, BC_OPND_X6, BC_OPND_X7,
    BC_OPND_X8, BC_OPND_X9, BC_OPND_X10, BC_OPND_X11, BC_OPND_X12, BC_OPND_X13, BC_OPND_X14, BC_OPND_X15,
    BC_OPND_K, BC_OPND_F, BC_OPND_FN, BC_OPND_TARGET
};
#define BC_NUM_OPNDS(mask) __builtin_popcount((uint32_t)(mask))

#define BC_OP_ENUM(n) BC_OP_##n,
#define BC_OP_ENUM_EXT(f) BC_OP_ENUM(ext_##f)
enum bc_op { BC_OPS(BC_OP_ENUM) BC_EXT_FNS(BC_OP_ENUM_EXT) BC_OP_COUNT };

#define PN __attribute__((preserve_none))
extern "C" {
/* A handler runs the instruction at `ip` on the frame `fp` with the constant pool `kp`, see
   `handlers.cpp`. */
typedef PN u64 (*bc_handler)(u64 * fp, const uint32_t * ip, const u64 * kp, u64 * base);
/* the handler of each op */
extern const bc_handler bc_handlers[];
/* the operands of each op: bit `o` for operand `o` */
extern const uint32_t bc_op_masks[];
extern bc_rt * bc_rt_table;
/* the C function of a closure of a bytecode function by arity (the index included), see `BC_APPLY_FAST` */
extern void * const bc_cstub_table[];
PN u64 bc_interp_enter(u64 * fp, const uint32_t * ip, const u64 * kp, u64 * base);
u64 bc_link_call(bc_rt * rt, u64 * fp);
[[noreturn]] __attribute__((cold)) void bc_stack_overflow();
}
