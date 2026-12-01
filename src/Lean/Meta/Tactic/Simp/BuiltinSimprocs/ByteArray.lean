/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Char
import Lean.Meta.StringLitProof
import Lean.Meta.LitValues

public section

namespace ByteArray
open Lean Meta Simp

set_option linter.coreInternal.internalModule false in -- User-facing builtin simprocs are fine
builtin_simproc [simp, seval] reduceEq (( _ : ByteArray) = _) := fun e => do
  unless e.isAppOfArity ``Eq 3 do return .continue
  let some n := getByteArrayValue? e.appFn!.appArg! | return .continue
  let some m := getByteArrayValue? e.appArg! | return .continue
  evalEqPropStep e (n == m) (return mkByteArrayLitNeProof n m)

set_option linter.coreInternal.internalModule false in -- User-facing builtin simprocs are fine
builtin_simproc [simp, seval] reduceNe (( _ : ByteArray) ≠ _) := fun e => do
  unless e.isAppOfArity ``Ne 3 do return .continue
  let some n := getByteArrayValue? e.appFn!.appArg! | return .continue
  let some m := getByteArrayValue? e.appArg! | return .continue
  evalNePropStep e (n != m) (return mkByteArrayLitNeProof n m)

set_option linter.coreInternal.internalModule false in -- User-facing builtin simprocs are fine
builtin_dsimproc [simp, seval] reduceSize (ByteArray.size _) := fun e => do
  unless e.isAppOfArity ``ByteArray.size 1 do return .continue
  let some b := getByteArrayValue? e.appArg! | return .continue
  return .done <| toExpr b.size

end ByteArray
