/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Scalar

/-! Sum natural numbers in the runtime list representation. -/

public section
namespace Lean.Kernel.VM.ListSum
open Lean

def scan : Nat → Nat → Value → Value
  | 0, _, _ => .stuck ``List.sum
  | fuel+1, n, v => match v.consView with
    | .ctor ``List.nil 0 _ => .nat n
    | .ctor ``List.cons 1 xs =>
      match xs[0]! with
      | .nat x => scan fuel (n+x) xs[1]!
      | .stuck why => .stuck why
      | _ => .stuck ``List.sum
    | .stuck why => .stuck why
    | _ => .stuck ``List.sum

def encode : List Nat → Value
  | [] => .ctor ``List.nil 0 #[]
  | x :: xs => .ctor ``List.cons 1 #[.nat x, encode xs]

theorem scan_eq_sum (xs : List Nat) (fuel n : Nat) (h : xs.length < fuel) :
    scan fuel n (encode xs) = .nat (n + xs.sum) := by
  induction xs generalizing fuel n with
  | nil => cases fuel <;> simp_all [scan, encode, Value.consView]
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      rw [List.sum_cons, ← Nat.add_assoc]
      exact ih k (n+x) h

def prim := Prim.unary fun xs =>
  match scan 1048576 0 xs with
  | .nat x => if Scalar.bounded x then .nat x else .stuck `scalarLimit
  | other => other

def standard (args : Array Expr) : Bool :=
  match args with
  | #[.const ``Nat _, .const ``instAddNat _,
      .app (.app (.const ``Zero.ofOfNat0 _) (.const ``Nat _))
        (.app (.const ``instOfNatNat _) (.lit (.natVal 0))), _] => true
  | _ => false

end Lean.Kernel.VM.ListSum
