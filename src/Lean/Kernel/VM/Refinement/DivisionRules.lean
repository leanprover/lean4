/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.DivisionBasic
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! Check the guard, exits and recursive call of a division loop by symbolic reduction. -/
namespace Lean.Kernel.VM.Refinement.Divide
open Lean Derive
open Soundness (Closed Gives fill run_ok job holds)
open Lean.Kernel.VM.Division (Exit)

-- The holes are the predecessor, countdown, recursion history and dividend.
def zero : Case := [⟨.call 1 [],``Nat.zero,[]⟩]
def step : Case := [⟨.call 1 [],``Nat.succ,[.hole 0]⟩]
def branch (a b : Pattern) (flag : Bool) : Case :=
  ⟨.op ``Nat.ble [a,b],if flag then ``Bool.true else ``Bool.false,[]⟩ :: step

def endHead : Exit → Head
  | .current => .call 3 []
  | .const n => .num n

variable {c : Context} {σ : Nat → Spec.Term} {t a b : Pattern} {x n : Nat}

abbrev Read (c : Context) (σ : Nat → Spec.Term) (t : Pattern) (x : Nat) :=
  Returns c (fill σ t) [] (.nat x)

def Lit (c : Context) (t : Pattern) (n : Nat) :=
  ∀ {σ}, (∀ i, Closed (σ i)) → EnoughBytes c → Read c σ t n

def lit (c : Context) (t : Pattern) (n : Nat) : Option (PLift (Lit c t n)) := do
  if eq : Derive.run c.env c.limit [] t = some (.num n) then
    return ⟨fun cl _ => Returns.of_gives (run_ok cl (by simp [holds]) eq ⟨0,fun _ _ => rfl⟩)⟩
  match eq : Derive.run c.env c.limit [] t with
  | some (.op ``Nat.succ [a]) =>
    if ok : n > 0 ∧ Scalar.bounded n ∧ Derive.run c.env c.limit [] a = some (.num (n-1)) then
      return ⟨fun {σ} cl limit => by
        have prev : Read c σ a (n-1) := Returns.of_gives
          (run_ok cl (by simp [holds]) ok.2.2 ⟨0,fun _ _ => rfl⟩)
        have succ := prev.succ limit (by rw [Nat.sub_add_cancel ok.1]; exact ok.2.1)
        rw [Nat.sub_add_cancel ok.1] at succ
        exact Returns.of_gives (run_ok cl (by simp [holds]) eq succ.unapp.gives)⟩
    else none
  | _ => none

def Guard (c : Context) (p : Division.Loop) (a b : Pattern) (stop : Bool) :=
  ∀ {σ x}, (∀ i, Closed (σ i)) → EnoughBytes c → Scalar.bounded x →
    Returns c (σ 3) [] (.nat x) →
    Gives (job c.model σ (.op ``Nat.ble [a,b])) (boolHead (if x < p.threshold then stop else !stop))

theorem ble {m : Nat} {flag : Bool}
    (ha : Read c σ a m) (hb : Read c σ b n) (eq : decide (m ≤ n) = flag) :
    Gives (job c.model σ (.op ``Nat.ble [a,b])) (boolHead flag) := by
  subst flag
  exact (Returns.binary (op := fun u v => Spec.bool (u ≤ v)) rfl ha hb rfl).unapp.unapp.gives

def guardRule (c : Context) (p : Division.Loop) (a b : Pattern) :
    Option {stop : Bool // Guard c p a b stop} := do
  if eq : a = .app (.const ``Nat.succ 0) (.hole 3) then
    let k ← lit c b p.threshold
    return ⟨true,fun {σ x} cl limit small arg => by
      have inc : Read c σ a (x+1) := by
        subst a
        obtain ⟨j,hj⟩ := arg
        apply Returns.app
        refine ⟨j+1, ?_⟩
        simp [fill, Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hj, Spec.numeral,
          ArrayDefault.succBytes limit small]
      apply ble inc (k.down cl limit)
      split <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.not_true] <;> omega⟩
  if eq : a = .hole 3 ∧ 0 < p.threshold then
    let k ← lit c b (p.threshold-1)
    return ⟨true,fun {σ x} cl limit _ arg => by
      obtain ⟨rfl,pos⟩ := eq
      apply ble (show Read c σ (.hole 3) x from arg) (k.down cl limit)
      split <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.not_true] <;> omega⟩
  if eq : b = .hole 3 then
    let k ← lit c a p.threshold
    return ⟨false,fun {σ x} cl limit _ arg => by
      subst b
      apply ble (k.down cl limit) (show Read c σ (.hole 3) x from arg)
      split <;> simp only [decide_eq_true_eq,decide_eq_false_iff_not,Bool.not_false] <;> omega⟩
  none

-- A recursive call projects the first component of the history and
-- applies it to the quotient. The dividend need only reduce to x.
def Previous (c : Context) (p : Division.Loop) (σ : Nat → Spec.Term) (x n : Nat) :=
  ∀ t, Closed t → Returns c t [] (.nat (x / p.divisor)) →
    Returns c (.app (.proj ``PProd 0 (σ 2)) t) [] (.nat n)

structure Inputs (c : Context) (p : Division.Loop) (σ : Nat → Spec.Term) (x n : Nat) : Prop where
  closed : ∀ i, Closed (σ i)
  limit : EnoughBytes c
  small : Scalar.bounded x
  arg : Returns c (σ 3) [] (.nat x)
  prev : Previous c p σ x n

def recurse (c : Context) (p : Division.Loop) (t : Pattern) :
    Option (PLift (∀ {σ x n}, Inputs c p σ x n → Read c σ t n)) := do
  match (dependent := true) t with
  | .app (.proj ``PProd 0 (.hole 2)) d =>
    match eq : Derive.run c.env c.limit [] d with
    | some (.op ``Nat.div [.hole 3,u]) =>
      if ok : d.bounded 0 then
        let k ← lit c u p.divisor
        return ⟨fun input => by
          apply input.prev _ (Soundness.fill_closed input.closed ok)
          refine Returns.of_gives (run_ok input.closed (by simp [holds]) eq ?_)
          have fit := bounded_of_le input.small (Nat.div_le_self _ p.divisor)
          exact (Returns.binary (n := ``Nat.div) (op := fun a b => Spec.numeral c.limit (a / b)) rfl
            input.arg (k.down input.closed input.limit) (numeral_ok input.limit fit)).unapp.unapp.gives⟩
      else none
    | _ => none
  | _ => none

def Result (c : Context) (p : Division.Loop) (h : Head) :=
  ∀ {σ x n}, Inputs c p σ x n → Scalar.bounded (n + p.increment) →
    Gives (job c.model σ h) (.nat (n + p.increment))

def increase (c : Context) (p : Division.Loop) (h : Head) :
    Option (PLift (Result c p h)) := do
  match (dependent := true) h with
  | .jump t =>
    let r ← recurse c p t
    if eq : p.increment = 0 then
      return ⟨fun input _ => by rw [eq]; exact (r.down input).gives⟩
    else none
  | .inc t =>
    let r ← recurse c p t
    if eq : p.increment = 1 then
      return ⟨fun input bound => by
        rw [eq] at bound ⊢
        obtain ⟨k,ret⟩ := (r.down input).gives
        refine ⟨k,fun i hi => ?_⟩
        simp [job,ret i hi,numeral_ok input.limit bound]⟩
    else none
  | .op ``Nat.succ [t] =>
    let r ← recurse c p t
    if eq : p.increment = 1 then
      return ⟨fun input bound => by
        rw [eq] at bound ⊢
        exact ((r.down input).succ input.limit bound).unapp.gives⟩
    else none
  | .op ``Nat.add [a,b] =>
    if let some r := recurse c p a then
      let k ← lit c b p.increment
      return ⟨fun input bound => (Returns.binary (n := ``Nat.add) (op := fun a b => Spec.numeral c.limit (a+b)) rfl
        (r.down input) (k.down input.closed input.limit) (numeral_ok input.limit bound)).unapp.unapp.gives⟩
    let k ← lit c a p.increment
    let r ← recurse c p b
    return ⟨fun input bound => by
      rw [Nat.add_comm] at bound ⊢
      exact (Returns.binary (n := ``Nat.add) (op := fun a b => Spec.numeral c.limit (a+b)) rfl
        (k.down input.closed input.limit) (r.down input) (numeral_ok input.limit bound)).unapp.unapp.gives⟩
  | _ => none

def source (f : Spec.Term) (σ : Nat → Spec.Term) :=
  Spec.Term.app (.app (.app f (σ 1)) (σ 2)) (σ 3)

def body (f : Spec.Term) :=
  Pattern.app (.app (.app (quoteTerm f) (.hole 1)) (.hole 2)) (.hole 3)

theorem evaluate {f : Spec.Term} {cs : Case} {h : Head}
    (cl : ∀ i, Closed (σ i)) (obs : holds c.model σ cs)
    (ok : Derive.run c.env c.limit cs (body f) = some h)
    (done : Gives (job c.model σ h) (.nat n)) : Returns c (source f σ) [] (.nat n) := by
  have ret := Returns.of_gives (c := c) (run_ok cl obs ok done)
  simpa only [body,source,fill,Soundness.fill_quote] using ret

theorem finish {result : Exit} (arg : result = .current → Returns c (σ 3) [] (.nat x)) :
    Gives (job c.model σ (endHead result)) (.nat (result.value x)) := by
  cases result with
  | current => exact (arg rfl).gives
  | const => exact ⟨0,fun _ _ => rfl⟩

theorem takeBranch {flag : Bool} (obs : holds c.model σ step)
    (test : Gives (job c.model σ (.op ``Nat.ble [a,b])) (boolHead flag)) :
    holds c.model σ (branch a b flag) := by
  intro h mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact ⟨_,test,by cases flag <;> intro <;> rfl⟩
  · exact obs h m

structure Rules (c : Context) (p : Division.Loop) (f : Spec.Term) : Prop where
  empty : ∀ {σ x}, (∀ i, Closed (σ i)) → holds c.model σ zero →
    (p.exhausted = .current → Returns c (σ 3) [] (.nat x)) →
    Returns c (source f σ) [] (.nat (p.exhausted.value x))
  done : ∀ {σ x}, (∀ i, Closed (σ i)) → holds c.model σ step → EnoughBytes c →
    Scalar.bounded x → Returns c (σ 3) [] (.nat x) → x < p.threshold →
    Returns c (source f σ) [] (.nat (p.done.value x))
  more : ∀ {σ x n}, Inputs c p σ x n → holds c.model σ step → ¬x < p.threshold →
    Scalar.bounded (n + p.increment) → Returns c (source f σ) [] (.nat (n + p.increment))

def check (c : Context) (p : Division.Loop) (f : Spec.Term) : Option (PLift (Rules c p f)) := do
  let some (.test ``Nat.ble [a,b]) := Derive.run c.env c.limit step (body f) | none
  let ⟨stop,guardProof⟩ ← guardRule c p a b
  if eq : Derive.run c.env c.limit zero (body f) = some (endHead p.exhausted) ∧
      Derive.run c.env c.limit (branch a b stop) (body f) = some (endHead p.done) then
    match recEq : Derive.run c.env c.limit (branch a b (!stop)) (body f) with
    | none => none
    | some h =>
      let result ← increase c p h
      return ⟨{
        empty := fun cl obs arg => evaluate cl obs eq.1 (finish arg)
        done := fun cl obs limit small arg lt => by
          have test := guardProof cl limit small arg
          rw [ite_eq_left lt] at test
          exact evaluate cl (takeBranch obs test) eq.2 (finish (fun _ => arg))
        more := fun input obs ge bound => by
          have test := guardProof input.closed input.limit input.small input.arg
          rw [ite_eq_right ge] at test
          exact evaluate input.closed (takeBranch obs test) recEq (result.down input bound)
      }⟩
  else none

end Lean.Kernel.VM.Refinement.Divide
