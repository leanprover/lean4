/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Scalar

/-! Batch consecutive divisions by a fixed natural number in a countdown loop. -/

public section
namespace Lean.Kernel.VM.Division
open Lean

inductive Exit where
  | current
  | const (n : Nat)

def Exit.value : Exit → Nat → Nat
  | .current, x => x
  | .const n, _ => n

structure Loop where
  threshold : Nat
  divisor : Nat
  increment : Nat
  exhausted : Exit
  done : Exit

def plain (p : Loop) : Nat → Nat → Nat
  | 0, x => p.exhausted.value x
  | f+1, x =>
    if x < p.threshold then p.done.value x
    else plain p f (x / p.divisor) + p.increment

private def finish (p : Loop) : Nat → Nat → Nat → Nat
  | 0, x, acc => p.exhausted.value x + acc
  | f+1, x, acc =>
    if x < p.threshold then p.done.value x + acc
    else finish p f (x / p.divisor) (acc + p.increment)

private theorem finish_eq (p : Loop) (f x acc : Nat) :
    finish p f x acc = plain p f x + acc := by
  induction f generalizing x acc with
  | zero => rfl
  | succ f ih =>
    simp only [finish, plain]
    split
    · rfl
    · rw [ih]; omega

-- Each quotient is at most its dividend. Checking the last quotient
-- establishes the guard for every step being skipped.
theorem batch_eq (p : Loop) (n f x : Nat) (hf : n ≤ f) (hg : p.threshold ≤ x / p.divisor ^ n) :
    plain p f x =
      plain p (f - n) (x / p.divisor ^ n) + n * p.increment := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      have h := Nat.le_trans hg (Nat.div_le_self ..)
      rw [plain, ite_eq_right (Nat.not_lt.mpr h)]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hg ⊢
      rw [ih f (x / p.divisor) (by omega) hg, Nat.succ_mul, Nat.succ_sub_succ_eq_sub]
      omega

-- Estimate log₂(divisor) with six fractional bits. The estimate only affects
-- performance. A failed guard resumes from the original arguments.
private def estimate (p : Loop) (x : Nat) : Nat :=
  if p.divisor < 2 || p.divisor ≥ 2^32 || x.log2 < 128 then 0 else
  let bits := (p.divisor ^ 64 - 1).log2 + 1
  (x.log2 - (p.threshold.log2 + 1)) * 64 / bits

def run (p : Loop) (f x : Nat) : Nat :=
  let n := min f (estimate p x)
  if n ≥ 8 then
    let y := x / p.divisor ^ n
    if p.threshold ≤ y then finish p (f - n) y (n * p.increment)
    else finish p f x 0
  else finish p f x 0

theorem run_eq_plain (p : Loop) (f x : Nat) : run p f x = plain p f x := by
  unfold run
  dsimp only
  split
  · split
    · rw [finish_eq, ← batch_eq p _ _ _ (Nat.min_le_left ..) (by assumption)]
    · rw [finish_eq, Nat.add_zero]
  · rw [finish_eq, Nat.add_zero]

def Loop.prim (p : Loop) (name : Name) (mask : Nat) : Prim :=
  Prim.general 3 mask fun args =>
    match args[0]!, args[2]! with
    | .nat 0, x =>
      -- A constant base case does not demand the dividend.
      match p.exhausted with
      | .current => x
      | .const n => .nat n
    | .nat f, .nat x =>
      let n := run p f x
      if Scalar.bounded n then .nat n else .stuck `scalarLimit
    | _, _ => .stuck name

end Lean.Kernel.VM.Division
