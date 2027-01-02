/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich
-/
module

prelude
public import Init.Data.Nat.Big.Basic
public import Init.Data.Nat.Big.Tuning
public import Init.Data.Nat.Big.Mul
public import Init.Data.Nat.Big.Div
public import Init.Data.Nat.Big.Decimal
public import Init.Data.Nat.Big.Gcd
public import Init.Data.Nat.Big.Sqrt
public import Init.Data.Nat.Big.Int

/-!
# Big natural numbers

The runtime represents a natural number that does not fit into a scalar as a `ByteArray` of
little-endian 64-bit digits without leading zero digits, a `BigNat`. The modules
`Init.Data.Nat.Big.Basic`, `Init.Data.Nat.Big.Mul`, `Init.Data.Nat.Big.Div`,
`Init.Data.Nat.Big.Gcd`, `Init.Data.Nat.Big.Sqrt` and `Init.Data.Nat.Big.Decimal` implement
arithmetic on `BigNat`s, and `Init.Data.Nat.Big.Int` extends it to signed integers;
`Init.Data.Nat.BigRuntime` builds the runtime's big `Nat` and `Int` primitives on top of them, and
`Verif.Init.Data.Nat.Big` in `tests/verif` proves the operations correct.

A `BigNat` bounds its size so that digit offsets never overflow `USize`, and digit accesses carry
their bounds as proofs, which are erased at runtime. The operations must not create big `Nat`s
themselves, as that would call back into them, so all counting at runtime uses `USize`. They are
called while `Init.Prelude` is being initialized, so they must not refer to module-level constants;
closed terms are therefore not extracted.

The modules are layered: `Basic` (the representation and the out-of-memory monad `Res`), `Word`
(operations on single digits), `Tuning` (the thresholds and fuels of multiplication and division),
`Linear` (whole-number comparison, addition, subtraction, shifts and bit operations), `Kernel`
(in-place loops over windows of digits), then one directory per algorithm family, `Mul`, `Ntt`,
`Div` and `Sqrt`, whose top module chooses between the algorithms by size, the single modules `Gcd`,
and `Decimal` for strings. The proofs in `tests/verif/Verif/Init/Data/Nat/Big` follow the same
layout.

## Trusted surface

Everything in `Init.Data.Nat.Big` and the glue in `Init.Data.Nat.BigRuntime` is Lean code with a
proof in `tests/verif`; `tests/verif/Verif/Init/Data/Nat/BigExports.lean` checks that every function
that `BigRuntime` exports to C has a correctness theorem. The proofs do not cover:

* The runtime representation. `Lean.Runtime.rt` implements the primitives of a `NumRepr` by
  `lean_is_scalar`, `lean_box`, `lean_unbox` and `lean_int64_to_int_sint`, and reinterprets big
  `Nat` and `Int` objects as their `ByteArray`s and back by `unsafeCast`. It is trusted to satisfy
  `NumRepr.Lawful`; the proofs hold for every lawful `NumRepr`, and `NumRepr.model` shows that the
  contracts are consistent.
* The C side of the primitives: their declarations in `lean.h`, the scalar fast paths there that
  decide when to call into Lean, and the wrappers in `object.cpp` around the `lean_bignum_*` exports,
  which convert arguments and results and decide some comparisons.
* The extern bindings. `Nat.sqrt` is `@[extern "lean_nat_sqrt"]` and `USize.repr`, which printing
  uses below `2^64`, is `@[extern "lean_string_of_usize"]`; the first is implemented by the export
  `natSqrt` (proved by `NumRepr.natSqrt_spec`), the second by C code in `object.cpp`.
* The aborts. `outOfMemory` is `@[extern "lean_bignum_panic_out_of_memory"]`, declared
  `LEAN_NORETURN`: a computation whose `Res` is not `ok` never returns a result. Every theorem with
  an `ok` hypothesis relies on this; the `…_ok` theorems give size bounds under which the
  hypothesis holds. The same goes for `lean_bignum_panic_exponent_too_big` and
  `lean_bignum_panic_invalid_numeral`, the aborts of `NumRepr`.
* The word-level primitives implemented in C: `UInt64.mulHi` and `UInt64.divWide` (their portable
  versions are modelled in `tests/verif/Verif/runtime/Wide.lean`), and `UInt8.log2` through
  `USize.log2`.
* The `ByteArray` and `String` primitives that the code reads and writes digits and characters
  with, as everywhere else in Lean.
-/
