/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Symbolic

/-!
The VM stores the first field of a scalar wrapper. Check the constructor
and every projection against the environment before using this representation.
-/

namespace Lean.Kernel.VM.Refinement.Wrapper
open Lean Derive
open Soundness (Closed Gives fill run_ok holds)

def fin : Layer := ⟨``Fin, ``Fin.mk⟩
def bv : Layer := ⟨``BitVec, ``BitVec.ofFin⟩

variable {c : Context} {P : ValueRep c} {L : Layer} {s : Store} {v : Value}
  {t : Spec.Term} {σ : Nat → Spec.Term} {p : Pattern}

-- A case split needs the exact field list. The runtime view of a word is unary.
def Layer.single (L : Layer) : Bool :=
  match scalarFields? L.ind (.nat 0) with
  | some (name, fs) => name == L.ctor && fs.size == 1
  | _ => false

-- These constructors carry a payload and a proof. Recursors inspect both slots.
def Layer.indexed (L : Layer) : Bool :=
  match L.ctor with
  | ``Fin.mk | ``Vector.mk => true
  | _ => false

structure Fields (L : Layer) (u : Spec.Term) (rest : List Spec.Term) : Prop where
  index : L.indexed → Closed u ∧ ∃ h, rest = [h] ∧ Closed h
  single : L.single → Closed u ∧ rest = []

theorem Fields.mkFin {u h : Spec.Term} (cu : Closed u) (ch : Closed h) : Fields fin u [h] :=
  ⟨fun _ => ⟨cu,_,rfl,ch⟩,by simp [fin,Layer.single,scalarFields?]⟩

theorem Fields.one {u : Spec.Term} (ne : ¬L.indexed) (cu : Closed u) : Fields L u [] :=
  ⟨fun h => False.elim (ne h),fun _ => ⟨cu,rfl⟩⟩

def validFields (L : Layer) (a : Pattern) (rest : List Pattern) : Bool :=
  (!L.indexed || (match rest with
    | [h] => a.bounded 0 && h.bounded 0
    | _ => false)) && (!L.single || (a.bounded 0 && rest.isEmpty))

theorem fields {a : Pattern} {rest : List Pattern} (closed : ∀ i, Closed (σ i))
    (ok : validFields L a rest) : Fields L (fill σ a) (rest.map (fill σ)) := by
  obtain ⟨idx,one⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro eq
    simp only [eq,Bool.not_true,Bool.false_or] at idx
    split at idx <;> try contradiction
    exact ⟨Soundness.fill_closed closed (Bool.and_eq_true_iff.mp idx).1,
      _,rfl,Soundness.fill_closed closed (Bool.and_eq_true_iff.mp idx).2⟩
  · intro yes
    simp [yes] at one
    exact ⟨Soundness.fill_closed closed one.1,by rw [one.2]; rfl⟩

def Wrapped (L : Layer) (P : ValueRep c) : ValueRep c where
  holds x t :=
    (∃ u rest, Returns c t [] (.ctor L.ctor (u :: rest)) ∧ Fields L u rest ∧ P.holds x u) ∨ ∃ e, x.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨u, rest, hv, fs, hu⟩ => ⟨u, rest, red hv, fs, hu⟩

theorem independent (h : Independent P) : Independent (Wrapped L P) := by
  intro v s t hv s'
  exact hv.imp_left fun ⟨u, rest, ret, fs, arg⟩ => ⟨u, rest, ret, fs, h arg s'⟩

def construct (c : Context) (L : Layer) (p : Pattern) : Bool :=
  match Derive.run c.env c.limit [] p with
  | some (.ctor n (.hole 4 :: fs)) => n == L.ctor && validFields L (.hole 4) fs
  | _ => false

def Layer.valid (c : Context) (L : Layer) : Bool :=
  match c.env.find? L.ctor with
  | some (.ctorInfo info) => info.induct == L.ind
  | _ => false

def projected (ls : List Layer) (x : Pattern) := ls.foldl (fun x l => .proj l.ind 0 x) x

def check (c : Context) (ls : List Layer) (p : Pattern) : Bool :=
  ls.all (Layer.valid c) &&
    decide (Derive.run c.env c.limit [] p = some (.jump (projected ls (.hole 4))))

def stack (ls : List Layer) (P : ValueRep c) := ls.foldr Wrapped P

theorem construct_sound (ok : construct c L p) (closed : ∀ i, Closed (σ i))
    (arg : P.holds (v,s) (σ 4)) : (Wrapped L P).holds (v,s) (fill σ p) := by
  unfold construct at ok
  split at ok
  · rename_i n rest he
    obtain ⟨same,fs⟩ := Bool.and_eq_true_iff.mp ok
    have e := beq_iff_eq.mp same
    subst n
    exact .inl ⟨σ 4, rest.map (fill σ), .of_gives
      (run_ok (ctx := c.model) closed (by simp [holds]) he ⟨0,fun _ _ => rfl⟩), fields closed fs, arg⟩
  · contradiction

theorem peel (valid : Layer.valid c L) (arg : (Wrapped L P).holds (v,s) t)
    (live : ∀ e, v ≠ .stuck e) : P.holds (v,s) (.proj L.ind 0 t) := by
  rcases arg with ⟨a, rest, ret, _, ha⟩ | ⟨e, he⟩
  · unfold Layer.valid at valid
    split at valid
    · rename_i info he
      exact P.expand (Reduces.proj ret he (beq_iff_eq.mp valid) (by rfl)) ha
    · contradiction
  · exact False.elim (live e he)

theorem peelAll {ls : List Layer} {x : Pattern} (valid : ls.all (Layer.valid c))
    (arg : (stack ls P).holds (v,s) (fill σ x)) (live : ∀ e, v ≠ .stuck e) :
    P.holds (v,s) (fill σ (projected ls x)) := by
  induction ls generalizing x with
  | nil => exact arg
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    exact ih (x := .proj l.ind 0 x) valid.2 (peel valid.1 arg live)

theorem check_sound {ls : List Layer} (ok : check c ls p) (closed : ∀ i, Closed (σ i))
    (arg : (stack ls P).holds (v,s) (σ 4)) (live : ∀ e, v ≠ .stuck e)
    (head : ∀ ⦃t u⦄, (∀ w, Returns c u [] w → Returns c t [] w) → P.holds (v,s) u → P.holds (v,s) t) :
    P.holds (v,s) (fill σ p) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  refine head ?_ (peelAll (σ := σ) (x := .hole 4) ok.1 arg live)
  intro w hw
  exact .of_gives (run_ok (ctx := c.model) closed (by simp [holds]) ok.2 hw.gives)


def extract (c : Context) : List Layer → Pattern → Option Pattern
  | [], pat => some pat
  | l :: ls, pat => do
    let some (.ctor name (a :: fs)) := Derive.run c.env c.limit [] pat | none
    guard (name == l.ctor && validFields l a fs)
    extract c ls a

theorem pack {ls : List Layer} {q : Pattern} (ok : extract c ls p = some q)
    (closed : ∀ i, Closed (σ i)) (arg : P.holds (v,s) (fill σ q)) :
    (stack ls P).holds (v,s) (fill σ p) := by
  induction ls generalizing p with
  | nil =>
    simp only [extract, Option.some.injEq] at ok
    exact ok.symm ▸ arg
  | cons l ls ih =>
    simp only [extract] at ok
    split at ok <;> try contradiction
    rename_i name a fs h
    by_cases same : name = l.ctor
    · subst name
      by_cases good : validFields l a fs
      · simp only [BEq.rfl,good,Bool.true_and,guard,↓reduceIte,pure_bind] at ok
        exact .inl ⟨_, fs.map (fill σ), .of_gives
          (run_ok (ctx := c.model) closed (by simp [holds]) h ⟨0,fun _ _ => rfl⟩),
          fields closed good, ih (p := a) ok⟩
      · simp [guard, good, failure, Option.bind] at ok
    · simp [guard, same, failure, Option.bind] at ok
end Lean.Kernel.VM.Refinement.Wrapper
