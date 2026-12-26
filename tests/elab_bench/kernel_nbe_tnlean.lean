module
public meta import Lean.Elab.Command

/-!
Measure `by decide` on TNLean's RVB site tensor, the inverse and pentagon
equations for Rep(S₃), and the Fibonacci pentagon equation. Tests fix some
indices. Benchmarks quantify over every index.

Adapted from TNLean's PEPS/Examples/RVB, RepS3SingleBlockUniqueness,
FibonacciCoupledPentagonClassification, and QICLean's Algebra/Matrix/GoldenInt.
Copyright (c) 2026 TNLean and QICLean contributors. Apache-2.0.
https://github.com/LionSR/QICLean/tree/cff50360f68396060637644ebdfa42b055428dd7
https://github.com/LionSR/TNLean/tree/06238bbb0eb7381acc66709c5dd648b8936c9dd3/TNLean
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
local elab "#bench " name:ident " : " p:term " small " sample:term : command => do
  let full := (← IO.getEnv "TEST_BENCH") == some "1"
  let goal := if full then p else sample
  let start ← IO.monoNanosNow
  elabCommand (← `(theorem $name : $goal := by decide))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: {name.getId} {elapsed.toFloat / 1e9} s"

namespace RVB

def singlet : Fin 3 → Fin 3 → Int
  | 0, 1 => -1
  | 1, 0 | 2, 2 => 1
  | _, _ => 0

def projector (s : Fin 2) (u r d l : Fin 3) : Int :=
  if [u, r, d, l].filter (· ≠ 2) = [s.castSucc] then 1 else 0

def sum3 (f : Fin 3 → Int) : Int := f 0 + f 1 + f 2

def siteTensor (s : Fin 2) (u r d l : Fin 3) : Int :=
  sum3 fun d' => sum3 fun l' => projector s u r d' l' * singlet d' d * singlet l' l

def flip : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

abbrev entry (s : Fin 2) (u r d l : Fin 3) : Prop :=
  siteTensor s u r d l =
    if [u, r, flip d, flip l].filter (· ≠ 2) = [s.castSucc] then
      (if d = 1 ∨ l = 1 then -1 else 1) else 0

#bench rvbTensor : ∀ s u r d l, entry s u r d l
  small ∀ d l, entry 0 2 2 d l

end RVB

namespace RepS3

-- Twice the F-symbols and the integer entries of the canonical fusion tensors.
def repS3FInt (a b c e v f : Fin 3) : Int :=
  match a.val, b.val, c.val, e.val, v.val, f.val with
  | 1, 1, 1, 1, 0, 0 | 1, 1, 1, 1, 0, 1 | 1, 1, 1, 1, 2, 0 => 1
  | 1, 1, 1, 1, 0, 2 | 1, 1, 1, 1, 2, 1 | 1, 1, 1, 1, 2, 2 => -1
  | 1, 1, 1, 1, 1, 1 => 0
  | 1, 1, 1, 2, 1, 1 | 1, 1, 2, 0, 2, 1 | 1, 1, 2, 1, 1, 1 | 1, 1, 2, 2, 0, 1
  | 1, 2, 1, 0, 1, 1 | 1, 2, 1, 2, 1, 1 | 2, 1, 1, 1, 1, 1 => -2
  | _, _, _, _, _, _ => 2

def repS3CanInt (a b : Fin 3) (i j : Nat) (c : Fin 3) (k : Nat) : Int :=
  match a.val, b.val, c.val, i, j, k with
  | 0, 0, 0, 0, 0, 0 | 0, 1, 1, 0, 0, 0 | 0, 1, 1, 0, 1, 1 | 0, 2, 2, 0, 0, 0
  | 1, 0, 1, 0, 0, 0 | 1, 0, 1, 1, 0, 1 | 2, 0, 2, 0, 0, 0 | 2, 2, 0, 0, 0, 0
  | 2, 1, 1, 0, 0, 0 | 1, 2, 1, 0, 0, 0 | 1, 1, 0, 0, 1, 0 | 1, 1, 0, 1, 0, 0
  | 1, 1, 2, 0, 1, 0 | 1, 1, 1, 1, 1, 0 | 1, 1, 1, 0, 0, 1 => 1
  | 2, 1, 1, 0, 1, 1 | 1, 2, 1, 1, 0, 1 | 1, 1, 2, 1, 0, 0 => -1
  | _, _, _, _, _, _ => 0

def repS3CanInv2Int (a b c : Fin 3) (k i j : Nat) : Int :=
  match a.val, b.val, c.val, k, i, j with
  | 1, 1, 0, 0, 0, 1 | 1, 1, 0, 0, 1, 0 | 1, 1, 2, 0, 0, 1 => 1
  | 1, 1, 2, 0, 1, 0 => -1
  | 1, 1, 1, 0, 1, 1 | 1, 1, 1, 1, 0, 0 => 2
  | _, _, _, _, _, _ => 2 * repS3CanInt a b i j c k

abbrev repS3M (a : Fin 3) : Nat := if a = 1 then 2 else 1

def repS3FusionB (a b c : Fin 3) : Bool :=
  match a with
  | 0 => b == c
  | 1 => b == 1 || c == 1
  | 2 => b.val + c.val == 2

def repS3LMCheckInt (a b : Fin 3) (i₁ j₁ i₂ j₂ : Fin 2) : Int :=
  let t (v : Fin 3) (k : Fin 2) : Int := if decide (k.val < repS3M v) && repS3FusionB a b v then
    repS3CanInt a b i₁.val j₁.val v k.val * repS3CanInv2Int a b v k.val i₂.val j₂.val else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1) + (t 2 0 + t 2 1)

def repS3MLCheckInt (a b c₁ c₂ : Fin 3) (k₁ k₂ : Fin 2) : Int :=
  let t (i j : Fin 2) : Int := if decide (i.val < repS3M a) && decide (j.val < repS3M b) then
    repS3CanInv2Int a b c₁ k₁.val i.val j.val * repS3CanInt a b i.val j.val c₂ k₂.val else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1)

def repS3PentLHSInt (a b c e f : Fin 3) (i j k l' : Fin 2) : Int :=
  let t (v : Fin 3) (n : Fin 2) : Int :=
    if decide (n.val < repS3M v) && (repS3FusionB a b v && repS3FusionB v c e) then
      repS3CanInt a b i.val j.val v n.val * repS3CanInt v c n.val k.val e l'.val *
        repS3FInt a b c e v f else 0
  (t 0 0 + t 0 1) + (t 1 0 + t 1 1) + (t 2 0 + t 2 1)

def repS3PentRHSInt (a b c e f : Fin 3) (i j k l' : Fin 2) : Int :=
  let t (l : Fin 2) : Int := if decide (l.val < repS3M f) then
    repS3CanInt b c j.val k.val f l.val * repS3CanInt a f i.val l.val e l'.val else 0
  2 * (t 0 + t 1)

abbrev lm (a b : Fin 3) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin 2, i₁.val < repS3M a → j₁.val < repS3M b →
    i₂.val < repS3M a → j₂.val < repS3M b →
    repS3LMCheckInt a b i₁ j₁ i₂ j₂ = if i₁ = i₂ ∧ j₁ = j₂ then 2 else 0

abbrev ml (a b : Fin 3) : Prop :=
  ∀ (c₁ c₂ : Fin 3) (k₁ k₂ : Fin 2), k₁.val < repS3M c₁ → k₂.val < repS3M c₂ →
    repS3FusionB a b c₁ = true → repS3FusionB a b c₂ = true →
    repS3MLCheckInt a b c₁ c₂ k₁ k₂ = if c₁ = c₂ ∧ k₁ = k₂ then 2 else 0

#bench repS3LM : ∀ a b, lm a b
  small lm 1 1

#bench repS3ML : ∀ a b, ml a b
  small ml 1 1

def repS3PentAllOk (labels : List (Fin 3)) : Bool :=
  labels.all fun a => (List.finRange 3).all fun b => (List.finRange 3).all fun c =>
  (List.finRange 3).all fun e => (List.finRange 3).all fun f =>
    !(repS3FusionB b c f && repS3FusionB a f e) ||
    (List.finRange 2).all fun i => !decide (i.val < repS3M a) ||
    (List.finRange 2).all fun j => !decide (j.val < repS3M b) ||
    (List.finRange 2).all fun k => !decide (k.val < repS3M c) ||
    (List.finRange 2).all fun l' => !decide (l'.val < repS3M e) ||
      decide (repS3PentLHSInt a b c e f i j k l' = repS3PentRHSInt a b c e f i j k l')

#bench repS3Pentagon : repS3PentAllOk (List.finRange 3) = true
  small repS3PentAllOk [1] = true

end RepS3

namespace Fibonacci

-- Coefficients in the basis 1, σ, σ², σ³ with σ⁴ = 1 - σ².
structure GoldenInt where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

instance : OfNat GoldenInt 0 := ⟨⟨0, 0, 0, 0⟩⟩

instance : Add GoldenInt :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩

instance : Mul GoldenInt :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0 + (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) - x.c3 * y.c3,
      x.c0 * y.c1 + x.c1 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2),
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) +
        2 * (x.c3 * y.c3),
      x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2)⟩⟩

def fibUnitGolden (a b c e u v : Fin 2) : GoldenInt :=
  if a = 1 ∧ b = 1 ∧ c = 1 ∧ e = 1 then
    match u.val, v.val with
    | 0, 0 => ⟨0, 0, 1, 0⟩
    | 0, 1 => ⟨0, 1, 0, 0⟩
    | 1, 0 => ⟨0, 1, 0, 0⟩
    | _, _ => ⟨0, 0, -1, 0⟩
  else ⟨1, 0, 0, 0⟩

def fibB (a b c : Fin 2) : Bool :=
  match a.val, b.val, c.val with
  | 0, b, c => b == c
  | 1, 0, c => c == 1
  | _, _, _ => true

def fibUnitPentAllOk (labels : List (Fin 2)) : Bool :=
  labels.all fun a => (List.finRange 2).all fun b => (List.finRange 2).all fun c =>
  (List.finRange 2).all fun e => (List.finRange 2).all fun f =>
    !(fibB b c f && fibB a f e) ||
    (List.finRange 2).all fun x => (List.finRange 2).all fun y =>
    (List.finRange 2).all fun z => (List.finRange 2).all fun w =>
      !(fibB a z y && fibB b w z && fibB c x w && fibB e x y) ||
      decide (
        ((if fibB 0 w y && fibB a b 0 && fibB 0 c e then
            fibUnitGolden a b w y z 0 * fibUnitGolden 0 c x y w e * fibUnitGolden a b c e 0 f
          else 0) +
         (if fibB 1 w y && fibB a b 1 && fibB 1 c e then
            fibUnitGolden a b w y z 1 * fibUnitGolden 1 c x y w e * fibUnitGolden a b c e 1 f
          else 0)) =
        if fibB f x z then fibUnitGolden b c x z w f * fibUnitGolden a f x y z e else 0)

#bench fibPentagon : fibUnitPentAllOk (List.finRange 2) = true
  small fibUnitPentAllOk [1] = true

end Fibonacci
