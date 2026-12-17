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
#define JIT_FUSED2(X)
#define JIT_FUSED3(X)
