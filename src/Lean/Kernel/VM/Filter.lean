/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Expr

/-! Recognize closed decisions that take a few kernel reductions. -/

namespace Lean.Kernel.VM
open Lean

-- A user-defined OfNat instance can compute an arbitrary value.
def smallOfNat? (ty inst : Name) (e : @& Expr) : Option Nat :=
  match e with
  | .app (.app (.app (.const ``OfNat.ofNat [.zero]) a) (.lit (.natVal n)))
      (.app (.const i []) (.lit (.natVal m))) => do
    let .const t [] := (match a with | .mdata _ t => t | t => t) | none
    if t == ty && i == inst && n < 2^63 && n == m then some n else none
  | _ => none

def smallNat? (e : @& Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => if n < 2^63 then some n else none
  | .const ``Nat.zero [] => some 0
  | _ => smallOfNat? ``Nat ``instOfNatNat e

-- Only unwrap a word when its literal value is already in range.
def operand? (e : @& Expr) : Option Nat :=
  match e with
  | .app (.const ``UInt8.toNat []) (.app (.const ``UInt8.ofNat []) x) => (smallNat? x).filter (· < 2^8)
  | .app (.const ``UInt16.toNat []) (.app (.const ``UInt16.ofNat []) x) => (smallNat? x).filter (· < 2^16)
  | .app (.const ``UInt32.toNat []) (.app (.const ``UInt32.ofNat []) x) => (smallNat? x).filter (· < 2^32)
  | .app (.const ``UInt64.toNat []) (.app (.const ``UInt64.ofNat []) x) => smallNat? x
  | _ => smallNat? e

def boolLit (e : @& Expr) : Bool := e.isConstOf ``Bool.true || e.isConstOf ``Bool.false

def directInstance (d : @& Expr) : Bool :=
  match d with
  | .const ``instDecidableTrue [] | .const ``instDecidableFalse [] => true
  | .app (.app (.app (.const ``Decidable.intro []) _) b) _ => boolLit b
  | .app (.app (.const n []) x) y =>
    if n == ``Nat.decLt || n == ``Nat.decLe || n == ``Nat.decEq || n == ``instDecidableEqNat then
      (operand? x).isSome && (operand? y).isSome
    else if n == ``Int.instDecidableEq then
      (smallOfNat? ``Int ``instOfNat x).isSome && (smallOfNat? ``Int ``instOfNat y).isSome
    else if n == ``Bool.decEq || n == ``instDecidableEqBool then
      boolLit x && boolLit y
    else n == ``Decidable.isTrue || n == ``Decidable.isFalse
  | _ => false

def comparison? (d : @& Expr) : Option Bool := do
  let .app (.app (.const n []) x) y := d | none
  let a ← operand? x
  let b ← operand? y
  if n == ``Nat.decLt then return a < b
  if n == ``Nat.decLe then return a ≤ b
  guard (n == ``Nat.decEq || n == ``instDecidableEqNat)
  return a == b

-- One or two literal comparisons can establish that the standard
-- instance skips its second operand. The kernel still computes the answer.
def shortCircuit (d : @& Expr) : Bool := Id.run do
  let .app (.app (.app (.app (.const n []) _) _) p) _ := d | return false
  if n == ``instDecidableOr then return comparison? p == some true
  unless n == ``forall_prop_decidable || n == ``exists_prop_decidable || n == ``instDecidableAnd do return false
  if let .app (.app (.app (.app (.const ``instDecidableAnd []) _) _) a) b := p then
    match comparison? a with
    | none => return false
    | some ok => return !ok || comparison? b == some false
  return comparison? p == some false

def cheapInstance (d : @& Expr) : Bool :=
  match d with
  | .app (.app (.const ``instDecidableNot []) _) q => directInstance q
  | _ => directInstance d || shortCircuit d

/-- Let the caller use ordinary reduction for these decisions. Inspect only
the instance, since the proposition and proof fields do not affect the result. -/
public def preferKernel (e : @& Expr) : Bool :=
  match e with
  | .app (.app (.const ``Decidable.decide []) _) d =>
    !e.hasFVar && !e.hasMVar && !e.hasLooseBVars && cheapInstance d
  | _ => false

end Lean.Kernel.VM
