/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Spec

/-!
# Standard `Init` layout validation and `Eq.rec` structural head comparison

`checkStdInit` verifies once per environment that all built-in types unboxed or special-cased by
the VM (`Bool`, `Nat`, `Int`, `Fin`, `BitVec`, `UInt8..64`, `Int8..64`, `List`, `Array`, `Vector`,
`PProd`, `ByteArray`, `String`, and `Eq.rec`) have their standard kernel constructor layouts;
the positive result is cached in `Cache.stdInit`, and non-standard environments bypass the VM.

Because `Run.packCtor` eagerly normalizes every non-stuck built-in constructor into its canonical
unboxed `Value`, `compareHead` compares canonical representations directly without per-step
environment lookups or cross-representation unpacking.
-/

namespace Lean.Kernel.VM.Compare

@[expose] public section

def hasStandardCtor (env : Decls) (indName ctorName : Name)
    (numLevels numParams numFields dataCount : Nat) : Bool :=
  match env.find? indName, env.find? ctorName with
  | some (.inductInfo _), some (.ctorInfo c) =>
    c.levelParams.length == numLevels &&
      c.induct == indName && c.numParams == numParams && c.numFields == numFields &&
      Spec.dataFields env ctorName numFields == dataCount
  | _, _ => false

def hasStandardQuot (env : Decls) : Bool :=
  match env.find? ``Quot.mk, env.find? ``Quot.lift with
  | some (.quotInfo mkInfo), some (.quotInfo liftInfo) =>
    mkInfo.kind == .ctor && mkInfo.levelParams.length == 1 &&
      liftInfo.kind == .lift && liftInfo.levelParams.length == 2
  | _, _ => false

/-- Check once per environment that standard `Init` types have their expected constructor layouts. -/
def checkStdInit (env : Decls) : Bool :=
  -- Check late `Init` declarations first so pre-`Init` environments fail in one lookup.
  hasStandardCtor env ``Vector ``Vector.mk 1 2 2 1 &&
  hasStandardCtor env ``Int64 ``Int64.ofUInt64 0 0 1 1 &&
  hasStandardCtor env ``Int32 ``Int32.ofUInt32 0 0 1 1 &&
  hasStandardCtor env ``Int16 ``Int16.ofUInt16 0 0 1 1 &&
  hasStandardCtor env ``Int8 ``Int8.ofUInt8 0 0 1 1 &&
  hasStandardCtor env ``UInt64 ``UInt64.ofBitVec 0 0 1 1 &&
  hasStandardCtor env ``UInt32 ``UInt32.ofBitVec 0 0 1 1 &&
  hasStandardCtor env ``UInt16 ``UInt16.ofBitVec 0 0 1 1 &&
  hasStandardCtor env ``UInt8 ``UInt8.ofBitVec 0 0 1 1 &&
  hasStandardCtor env ``BitVec ``BitVec.ofFin 0 1 1 1 &&
  hasStandardCtor env ``Fin ``Fin.mk 0 1 2 1 &&
  hasStandardCtor env ``Int ``Int.ofNat 0 0 1 1 &&
  hasStandardCtor env ``Int ``Int.negSucc 0 0 1 1 &&
  hasStandardCtor env ``Array ``Array.mk 1 1 1 1 &&
  hasStandardCtor env ``List ``List.nil 1 1 0 0 &&
  hasStandardCtor env ``List ``List.cons 1 1 2 2 &&
  hasStandardCtor env ``PProd ``PProd.mk 2 2 2 2 &&
  hasStandardCtor env ``Nat ``Nat.zero 0 0 0 0 &&
  hasStandardCtor env ``Nat ``Nat.succ 0 0 1 1 &&
  hasStandardCtor env ``Bool ``Bool.false 0 0 0 0 &&
  hasStandardCtor env ``Bool ``Bool.true 0 0 0 0 &&
  Spec.literalLayout env ``ByteArray ``ByteArray.mk 1 &&
  Spec.literalLayout env ``String ``String.ofByteArray 2 &&
  Spec.hasEqRec env &&
  hasStandardQuot env

def compareHead (env : Decls) (a b : Value) : Option (List (Value × Value)) :=
  match a, b with
  | .nat x, .nat y => if x == y then some [] else none
  | .int x, .int y => if x == y then some [] else none
  | .word k₁ x, .word k₂ y => if k₁ == k₂ && x == y then some [] else none
  | .array v₁ xs₁, .array v₂ xs₂ =>
    if v₁ == v₂ && xs₁.size == xs₂.size then
      some (xs₁.toList.zip xs₂.toList)
    else
      none
  | .quot x, .quot y => some [(x, y)]
  | .type h₁ as₁, .type h₂ as₂ =>
    if h₁ == h₂ && as₁.size == as₂.size then
      some (as₁.toList.zip as₂.toList)
    else
      none
  | .ctor c₁ _ fs₁, .ctor c₂ _ fs₂ =>
    if c₁ == c₂ && fs₁.size == fs₂.size then
      let n := Spec.dataFields env c₁ fs₁.size
      some ((fs₁.extract 0 n).toList.zip (fs₂.extract 0 n).toList)
    else
      none
  | _, _ => none

end

end Lean.Kernel.VM.Compare
