/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Meta.LitValues

public section

namespace Lean.Meta

/-- Return true is `e` is a term that should be processed by the `match`-compiler using `casesValues` -/
def isMatchValue (e : Expr) : MetaM Bool := do
  let e ← instantiateMVars e
  if (← getNatValue? e).isSome then return true
  if (← getIntValue? e).isSome then return true
  if (← getFinValue? e).isSome then return true
  if (← getBitVecValue? e).isSome then return true
  if (getStringValue? e).isSome then return true
  if (getByteArrayValue? e).isSome then return true
  if (← getCharValue? e).isSome then return true
  if (← getUInt8Value? e).isSome then return true
  if (← getUInt16Value? e).isSome then return true
  if (← getUInt32Value? e).isSome then return true
  if (← getUInt64Value? e).isSome then return true
  if (← getInt8Value? e).isSome then return true
  if (← getInt16Value? e).isSome then return true
  if (← getInt32Value? e).isSome then return true
  if (← getInt64Value? e).isSome then return true
  if (← getFloatValue? e).isSome then return true
  if (← getFloat32Value? e).isSome then return true
  return false

private def floatKey (x : Float) : Expr :=
  mkApp (mkConst ``Float.ofBits) (mkRawNatLit x.toBits.toNat)

private def float32Key (x : Float32) : Expr :=
  mkApp (mkConst ``Float32.ofBits) (mkRawNatLit x.toBits.toNat)

private def natLit? (e : Expr) : Option Nat := do
  if let some n := e.rawNatLit? then return n
  let n ← e.nat?
  guard (e == mkNatLit n)
  return n

private def bitVecKey (w n : Nat) : Expr :=
  -- Only construct `2^w` when it is bounded by the input numeral.
  let n := if n == 0 || n.log2 < w then n else n % 2^w
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)

/--
Compute the `toExpr` representation of a literal without reducing any part of the
expression. Recognize the built-in instances by name. A local `OfNat UInt8 5` instance
can denote a different value, and even the width in `BitVec 8` can use an instance
that is expensive to unfold.
-/
private def normMatchLiteral? (e : Expr) : Option Expr := do
  if let .lit (.natVal n) := e then return mkNatLit n
  if e.isLit then return e
  match_expr (meta := false) e with
  | Char.ofNat n => return toExpr (Char.ofNat (← natLit? n))
  | BitVec.ofNat w v => return bitVecKey (← natLit? w) (← natLit? v)
  | BitVec.ofNatLT w v _ => return bitVecKey (← natLit? w) (← natLit? v)
  | Neg.neg _ inst a =>
    guard (inst.isConstOf ``Int.instNegInt || inst.isConstOf ``Int8.instNeg ||
      inst.isConstOf ``Int16.instNeg || inst.isConstOf ``Int32.instNeg || inst.isConstOf ``Int64.instNeg)
    let_expr OfNat.ofNat _ n inst := a | none
    signed inst (-↑(← n.rawNatLit?))
  | OfNat.ofNat _ n inst =>
    let n ← n.rawNatLit?
    match_expr (meta := false) inst with
    | instOfNatNat _ => return toExpr n
    | UInt8.instOfNat _ => return toExpr (UInt8.ofNat n)
    | UInt16.instOfNat _ => return toExpr (UInt16.ofNat n)
    | UInt32.instOfNat _ => return toExpr (UInt32.ofNat n)
    | UInt64.instOfNat _ => return toExpr (UInt64.ofNat n)
    | Fin.instOfNat w _ _ =>
      let w ← natLit? w
      if h : 0 < w then return toExpr (⟨n % w, Nat.mod_lt _ h⟩ : Fin w) else none
    | BitVec.instOfNat w _ => return bitVecKey (← natLit? w) n
    | _ => signed inst n
  | _ => none
where
  signed (inst : Expr) (i : Int) : Option Expr :=
    match_expr inst with
    | instOfNat _ => some (toExpr i)
    | Int8.instOfNat _ => some (toExpr (Int8.ofInt i))
    | Int16.instOfNat _ => some (toExpr (Int16.ofInt i))
    | Int32.instOfNat _ => some (toExpr (Int32.ofInt i))
    | Int64.instOfNat _ => some (toExpr (Int64.ofInt i))
    | _ => none

/-- Recognize literals already in the representation produced by `toExpr`. -/
def getCanonicalMatchValue? (e : Expr) : Option Expr :=
  (normMatchLiteral? e).filter (· == e)

/--
A key for comparing literal patterns and discriminants of the same type.
`Float` and `Float32` have no `ToExpr` instance. Use their bit patterns, as in
`normMatchValue`, so that e.g. `5` and `5.0` have the same key.
-/
def getMatchValueKey? (e : Expr) : Option Expr := do
  if let some v := normMatchLiteral? e then return v
  let (neg, a) := match_expr e with
    | Neg.neg _ inst a => (some inst, a)
    | _ => (none, e)
  if let some inst := neg then
    guard (inst.isConstOf ``instNegFloat || inst.isConstOf ``instNegFloat32)
  let neg := neg.isSome
  match_expr (meta := false) a with
  | OfNat.ofNat _ n inst =>
    let n ← n.rawNatLit?
    match_expr (meta := false) inst with
    | instOfNatFloat _ => return floatKey (if neg then -Float.ofNat n else Float.ofNat n)
    | instOfNatFloat32 _ => return float32Key (if neg then -Float32.ofNat n else Float32.ofNat n)
    | _ => none
  | OfScientific.ofScientific _ inst m s exp =>
    let m ← natLit? m
    let exp ← natLit? exp
    let s ← if s.isConstOf ``true then some true else if s.isConstOf ``false then some false else none
    if inst.isConstOf ``instOfScientificFloat then
      let v := Float.ofScientific m s exp
      return floatKey (if neg then -v else v)
    if inst.isConstOf ``instOfScientificFloat32 then
      let v := Float32.ofScientific m s exp
      return float32Key (if neg then -v else v)
    none
  | _ => none

/--
Returns a normal form of the match value `e`, such that two match values denote the same value iff
their normal forms are structurally equal. Distinct `Float`/`Float32` literals can denote the same
value (e.g. `5` and `5.0`), so these are normalized to their bit patterns, consistent with their
`DecidableEq` instances. Other values are returned unchanged.
-/
def normMatchValue (e : Expr) : MetaM Expr := do
  if let some x ← getFloatValue? e then
    return floatKey x
  if let some x ← getFloat32Value? e then
    return float32Key x
  return e

end Lean.Meta
