/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Grind.Order.OrderM
import Lean.Meta.Tactic.Grind.Arith.Util
public section
namespace Lean.Meta.Grind.Order

def Cnstr.pp (c : Cnstr NodeId) : OrderM MessageData := do
  let u ← getExpr c.u
  let v ← getExpr c.v
  let op := match c.kind with
    | .le => "≤"
    | .lt => "<"
  if c.k != 0 then
    return m!"{Arith.quoteIfArithTerm u} {op} {Arith.quoteIfArithTerm v} + {c.k}"
  else
    return m!"{Arith.quoteIfArithTerm u} {op} {Arith.quoteIfArithTerm v}"

def Weight.compare (a b : Weight) : Ordering :=
  if a.k < b.k then
    .lt
  else if a.k > b.k then
    .gt
  else if a.strict == b.strict then
    .eq
  else if a.strict && !b.strict then
    /-
    **Note**: Recall that we view a constraint of the
    form `x < y + k` as `x ≤ y + (k - ε)` where `ε` is
    an "infinitesimal" positive value.
    Thus, `k - ε < k`
    -/
    .lt
  else
    .gt

instance : Ord Weight where
  compare := Weight.compare

instance : LE Weight where
  le a b := compare a b ≠ .gt

instance : LT Weight where
  lt a b := compare a b = .lt

instance : DecidableLE Weight :=
  fun a b => inferInstanceAs (Decidable (compare a b ≠ .gt))

instance : DecidableLT Weight :=
  fun a b => inferInstanceAs (Decidable (compare a b = .lt))

def Weight.add (a b : Weight) : Weight :=
  { k := a.k + b.k, strict := a.strict || b.strict }

instance : Add Weight where
  add := Weight.add

def Weight.isNeg (a : Weight) : Bool :=
  a.k < 0 || (a.k == 0 && a.strict)

def Weight.isZero (a : Weight) : Bool :=
  a.k == 0 && !a.strict

/-- Returns the weight of the shortest path from `u` to `v`. -/
def getDist? (u v : NodeId) : OrderM (Option Weight) := do
  let s ← getStruct
  let k? := s.targets[u]!.find? v
  let some z := s.zero? | return k?
  if u == z || v == z then return k?
  let some k₁ := s.targets[u]!.find? z | return k?
  let some k₂ := s.targets[z]!.find? v | return k?
  let k' := k₁ + k₂
  match k? with
  | some k => return some (if k' < k then k' else k)
  | none => return some k'

/--
Returns `true` if the shortest path from `u` to `v` goes through `zero?`, i.e., it is shorter than
the one stored in the tables.
-/
def isPathViaZero (u v : NodeId) : OrderM Bool := do
  let s ← getStruct
  let some z := s.zero? | return false
  if u == z || v == z then return false
  let some k₁ := s.targets[u]!.find? z | return false
  let some k₂ := s.targets[z]!.find? v | return false
  let some k := s.targets[u]!.find? v | return true
  return k₁ + k₂ < k

instance : ToString Weight where
  toString a := if a.strict then s!"{a.k}-ε" else s!"{a.k}"

def ToPropagate.pp (todo : ToPropagate) : OrderM MessageData := do
  match todo with
  | .eqTrue _ e u v k' => return m!"eqTrue: {e}, {← getExpr u}, {← getExpr v}, {k'}"
  | .eqFalse _ e u v k' => return m!"eqFalse: {e}, {← getExpr u}, {← getExpr v}, {k'}"
  | .eq u v => return m!"eq: {← getExpr u}, {← getExpr v}"

def Cnstr.getWeight (c : Cnstr α) : Weight :=
  match c.kind with
  | .le => { k := c.k }
  | .lt => { k := c.k, strict := true }

end Lean.Meta.Grind.Order
