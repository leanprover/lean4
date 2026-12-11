/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.AppBuilder
import Init.Data.String.Csimp

public section

namespace Lean.Meta

/--
Builds a proof of `a ≠ b` from the byte arrays `ba` and `bb` (for byte array literals, the
literals; for string literals, their UTF-8 encodings), which must be different. It applies
`sizeThm` to `Eq.refl false` if their sizes differ, and `idxThm i` otherwise, where `i` is the first
index where they differ. The kernel checks it in constant time, evaluating `ByteArray.size` and
`ByteArray.getAsNat!` natively on the literals.
-/
private def mkLitNeProof (sizeThm idxThm : Name) (a b : Expr) (ba bb : ByteArray) : Expr :=
  let h := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)
  if ba.size != bb.size then
    mkApp3 (mkConst sizeThm) a b h
  else
    mkApp4 (mkConst idxThm) a b (mkRawNatLit (firstDiff 0)) h
where
  firstDiff (i : Nat) : Nat :=
    if h : i < ba.size then
      if ba[i] == bb[i]! then firstDiff (i + 1) else i
    else i
  termination_by ba.size - i

/-- Builds a proof of `s₁ ≠ s₂` for two distinct string literals, see `mkLitNeProof`. -/
def mkStringLitNeProof (s₁ s₂ : String) : MetaM Expr :=
  return mkLitNeProof ``String.Internal.ne_of_toByteArray_size_beq_false ``String.Internal.ne_of_toByteArray_getAsNat!_beq_false
    (mkStrLit s₁) (mkStrLit s₂) s₁.toUTF8 s₂.toUTF8

/-- Builds a proof of `a ≠ b` for two distinct byte array literals, see `mkLitNeProof`. -/
def mkByteArrayLitNeProof (a b : ByteArray) : Expr :=
  mkLitNeProof ``ByteArray.Internal.ne_of_size_beq_false ``ByteArray.Internal.ne_of_getAsNat!_beq_false
    (.lit (.byteArrayVal a)) (.lit (.byteArrayVal b)) a b

end Lean.Meta
