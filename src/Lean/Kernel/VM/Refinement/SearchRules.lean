/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Validate the empty, matching and recursive equations of a first-match search. -/

namespace Lean.Kernel.VM.Refinement.SearchRule
open Lean Derive Soundness

abbrev Mode := Find.Result

instance : DecidableEq Mode := by
  intro x y
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

-- Holes 0–2 are the element type, motive and captured key. Hole 3 is the
-- counter or the first component of a pair. Holes 4–7 contain the list,
-- head, tail and second component of a pair.
def withIndex (m : Mode) (f i : Pattern) : Pattern :=
  match m with
  | .index => .app f i
  | _ => f

-- The key can be captured by the step or passed to the function it returns.
def start (m : Mode) (f : Expr) (after : Bool) : Pattern :=
  let step := (operator 0 f).replace fun i => .hole (i+8)
  let loop := Pattern.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) (.hole 1)) (.hole 4)
  withIndex m (if after then .app (.app loop step) (.hole 2)
    else .app loop (.app step (.hole 2))) (.hole 3)

-- Higher holes carry the free variables of the step, including its type parameters.
def inputs (ρ : Locals) (a b k z xs : Spec.Term) (x t y : Spec.Term := .stuck) : Nat → Spec.Term
  | i+8 => holeValues ρ (.sort .zero) (.sort .zero) i
  | i => slots a b k z xs x t y i

theorem inputs_closed (ρ : Locals) {a b k z xs x t : Spec.Term}
    (ca : Closed a) (cb : Closed b) (ck : Closed k) (cz : Closed z) (ct : Closed xs)
    (cx : Closed x) (cu : Closed t) (y : Spec.Term := .stuck) (cy : Closed y := by intro _ _; rfl) :
    ∀ i, Closed (inputs ρ a b k z xs x t y i) := by
  intro i
  unfold inputs
  split
  · exact holeValues_closed ρ _ _ _
  · exact slots_closed ca cb ck cz ct cx cu y cy _

theorem step_eq (ρ : Locals) (f : Expr) (a b k z xs x t y : Spec.Term) :
    fill (inputs ρ a b k z xs x t y) ((operator 0 f).replace fun i => .hole (i+8)) = ρ.read f := by
  rw [fill_replace]
  exact operator_fill ρ (.sort .zero) (.sort .zero) f 0

def rename (n : Nat) : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 6 => .hole n
  | i+8 => .hole (i+8)
  | _ => .stuck

def body (m : Mode) (h : Pattern) := withIndex m (h.replace (rename 4)) (.hole 3)
def tail (m : Mode) (h inc : Pattern) := withIndex m (h.replace (rename 6)) inc

def field : Mode → Nat
  | .payload => 3
  | _ => 5

def pick : Mode → Nat
  | .item => 5
  | .payload => 7
  | .index => 3

def pair : Mode → Case
  | .payload => [⟨.call 5 [], ``Prod.mk, [.hole 3,.hole 7]⟩]
  | _ => []

structure Keys where
  read : Option Name := none
  needle : Option Name := none

def project (name : Option Name) (t : Spec.Term) : Spec.Term :=
  match name with
  | none => t
  | some n => .app (.const n 0) t

def projected (name : Option Name) (i : Nat) : Pattern :=
  match name with
  | none => .hole i
  | some n => .app (.const n 0) (.hole i)

theorem fill_projected (σ : Nat → Spec.Term) (n i) :
    fill σ (projected n i) = project n (σ i) := by cases n <;> rfl

def test (m : Mode) (keys : Keys) (flip b : Bool) : Case :=
  let here := projected keys.read (field m)
  let needle := projected keys.needle 2
  let args := if flip then [needle,here] else [here,needle]
  ⟨.op ``Nat.beq args, if b then ``Bool.true else ``Bool.false, []⟩ :: Loop.consInput :: pair m

def Step (c : Context) (m : Mode) (keys : Keys) (flip : Bool) (next p : Pattern) :=
  Derive.run c.env c.limit [Loop.nilInput] p = some (.ctor ``Option.none []) ∧
  Derive.run c.env c.limit (test m keys flip true) p = some (.ctor ``Option.some [.hole (pick m)]) ∧
  Derive.run c.env c.limit (test m keys flip false) p = some (.jump next)

instance (c : Context) (m : Mode) (keys : Keys) (flip : Bool) (next p : Pattern) : Decidable (Step c m keys flip next p) := by
  unfold Step
  infer_instance

structure Rules (c : Context) (m : Mode) (keys : Keys) (p : Pattern) where
  hist : Pattern
  inc : Pattern
  flip : Bool
  first : Step c m keys flip (tail m hist inc) p
  rest : Step c m keys flip (tail m hist inc) (body m hist)
  bounded : inc.bounded 0
  succ : m = .index → Derive.run c.env c.limit [] inc = some (.inc (.hole 3))

def detect (c : Context) (m : Mode) (keys : Keys) (p : Pattern) (flip : Bool) : Option (Rules c m keys p) := do
  let jump := Derive.run c.env c.limit (test m keys flip false) p
  let some (.jump t) := jump | none
  let (h,inc) ← match m,t with
    | .index, .app f x => some (f,x)
    | .index, _ => none
    | _, _ => some (t,.hole 3)
  -- Use the jump we already derived when checking the first step.
  letI : Decidable (Step c m keys flip (tail m h inc) p) := by
    unfold Step
    change Decidable (_ ∧ _ ∧ jump = _)
    infer_instance
  if ok : Step c m keys flip (tail m h inc) p ∧ Step c m keys flip (tail m h inc) (body m h) ∧
      inc.bounded 0 ∧ (m = .index → Derive.run c.env c.limit [] inc = some (.inc (.hole 3))) then
    return ⟨h, inc, flip, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2⟩
  else none

def check (c : Context) (m : Mode) (keys : Keys) (p : Pattern) : Option (Rules c m keys p) :=
  detect c m keys p false <|> detect c m keys p true

variable {c : Context} {m : Mode} {a b k z xs x t y v : Spec.Term}

def indexArg (m : Mode) (z left : Spec.Term) : Spec.Term :=
  match m with
  | .payload => left
  | _ => z

def Fresh (ρ : Locals) (m : Mode) (p : Pattern) : Prop :=
  ∀ a b k z xs x t y v, fill (inputs ρ a b k (indexArg m z v) xs x t y) p =
    fill (inputs ρ a b k z xs) p

variable {ρ : Locals}

theorem start_fresh (m : Mode) (f after) : Fresh ρ m (start m f after) := by
  cases m <;> cases after <;> intro _ _ _ _ _ _ _ _ _ <;>
    simp only [start,withIndex,Bool.false_eq_true,ite_false,ite_true,fill,step_eq] <;> rfl

theorem body_fresh (m : Mode) (h : Pattern) : Fresh ρ m (body m h) := by
  intro a b k z xs x t y v
  cases m <;> simp only [body, withIndex, fill, fill_replace]
  case' index => congr 1 <;> try rfl
  all_goals congr 1; funext i; unfold rename; split <;> rfl

theorem next (m : Mode) (h inc : Pattern) :
    fill (inputs ρ a b k z xs x t y) (tail m h inc) =
      fill (inputs ρ a b k (fill (inputs ρ a b k z xs x t y) inc) t) (body m h) := by
  cases m <;> simp only [body, tail, withIndex, fill, fill_replace]
  case' index => congr 1 <;> try rfl
  all_goals congr 1; funext i; unfold rename; split <;> rfl

theorem facts {keys : Keys} {σ : Nat → Spec.Term} {i j : Nat} {flip : Bool}
    (needle : Returns c (project keys.needle (σ 2)) [] (.nat i))
    (key : Returns c (project keys.read (σ (field m))) [] (.nat j))
    (cons : Gives (Soundness.call c.model (σ 4) []) (.ctor ``List.cons [σ 5,σ 6]))
    (prod : m = .payload → Returns c (σ 5) [] (.ctor ``Prod.mk [σ 3,σ 7])) :
    holds c.model σ (test m keys flip (j == i)) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · have eq : ∀ {a b : Nat} {t u : Spec.Term}, Returns c t [] (.nat a) → Returns c u [] (.nat b) →
        Returns c (bin ``Nat.beq t u) [] (boolHead (a == b)) := fun hx hy =>
      Returns.binary (op := fun x y => Spec.bool (x == y)) rfl hx hy rfl
    refine ⟨boolHead (j == i),?_,fun _ => rfl⟩
    cases flip <;>
      simp only [job, Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil, fill_projected]
    · exact (eq key needle).unapp.unapp.gives
    · rw [show (j == i) = (i == j) by simp [Bool.beq_eq_decide_eq,eq_comm]]
      exact (eq needle key).unapp.unapp.gives
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨_,cons,fun _ => rfl⟩
  cases m <;> simp [pair] at hr
  subst r
  exact ⟨_,(prod rfl).gives,fun _ => rfl⟩

theorem advance {σ : Nat → Spec.Term} {cs : Case} {inc x : Pattern} {s : Store} {n : Value}
    (limit : EnoughBytes c) (closed : ∀ i, Closed (σ i))
    (facts : holds c.model σ cs)
    (run : Derive.run c.env c.limit cs inc = some (.inc x))
    (h : (NatRep c).holds (n,s) (fill σ x)) :
    (NatRep c).holds (Find.advance n,s) (fill σ inc) := by
  rcases h with ⟨i,h,_,ret⟩|⟨why,h⟩
  · change n = .nat i at h
    subst n
    by_cases q : Scalar.bounded (i+1)
    · refine .inl ⟨i+1,ite_eq_left q,q,Returns.of_gives ?_⟩
      apply run_ok closed facts run
      obtain ⟨d,hd⟩ := ret.gives
      refine ⟨d,fun j hj => ?_⟩
      simp only [job,hd j hj]
      exact numeral_ok limit q
    · exact .inr ⟨``Nat.add,ite_eq_right q⟩
  · change n = .stuck why at h
    subst n
    exact .inr ⟨_,rfl⟩

end Lean.Kernel.VM.Refinement.SearchRule
