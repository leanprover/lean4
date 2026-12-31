/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec

/-! Compare evaluated endpoints of `Eq.rec` at a common type. -/

namespace Lean.Kernel.VM
open Lean

abbrev Pending := List (Value × Value)

def pushPairs (xs ys : Array Value) (count : Nat) (rest : Pending) : Pending := Id.run do
  let mut rest := rest
  for i in [:count] do
    let j := count - 1 - i
    rest := (xs[j]!, ys[j]!) :: rest
  return rest

-- Charge an upper bound on the number of pairs inspected by Spec.sameData.
-- A scalar can represent five nodes (Int8, UInt8, BitVec, Fin, Nat). Arrays
-- contain a list in the specification and may also represent a Vector.
def compareHead (env : Decls) (rest : Pending) :
    Value → Value → Option (Nat × Pending)
  | .nat x, .nat y => if x == y then some (5, rest) else none
  | .int x, .int y => if x == y then some (2, rest) else none
  | .bytes x, .bytes y => if x == y then some (3 + 5*x.size, rest) else none
  | .str x, .str y => if x == y then some (4 + 5*x.utf8ByteSize, rest) else none
  | .array xs, .array ys => do
    guard (xs.size == ys.size && xs.size ≤ Spec.maxDataChecks)
    return (3 + xs.size, pushPairs xs ys xs.size rest)
  | .type c xs, .type d ys => do
    guard (c == d && xs.size == ys.size)
    return (1, pushPairs xs ys xs.size rest)
  | .ctor c _ xs, .ctor d _ ys => do
    guard (c == d && xs.size == ys.size)
    -- The common type fixes the parameters. After comparing the earlier
    -- fields we can skip trailing proofs, including erased proofs.
    let n := Spec.dataFields env c xs.size
    return (1, pushPairs xs ys n rest)
  | _, _ => none

def sameData (env : Decls) (fuel : Nat) (pending : Pending) : Bool :=
  match pending with
  | [] => true
  | (x, y)::rest =>
    match compareHead env rest x.consView y.consView with
    | none => false
    | some (cost, next) =>
      if 0 < cost ∧ cost ≤ fuel then sameData env (fuel - cost) next else false
termination_by fuel
decreasing_by omega

public def transport (env : Decls) (a : Array Value) : Value :=
  if sameData env Spec.maxDataChecks [(a[1]!, a[4]!)] then a[3]! else .stuck ``Eq.rec

end Lean.Kernel.VM
