/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.WordCons
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.RangeScan
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.DefinitionCheck
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Validate the entry and recursive equations of the bitvector quantifier.
The zero branch inspects the decision on the empty bitvector. The successor
branch checks the high bit first and stops if the first quantifier is false.
-/

namespace Lean.Kernel.VM.Refinement.ForallWord
open Lean hiding Term
open Derive Ranges
open Soundness (fill Closed holds run_ok)

def root : Pattern :=
  .app (.app (.app (.const ``BitVec.instDecidableForallBitVec 0) (.hole 0)) (.hole 1)) (.hole 2)

def task (g n p f : Pattern) := Pattern.app (.app (.proj ``PProd 0 (.app g n)) p) f

def body (g : Pattern) := task g (.hole 0) (.hole 1) (.hole 2)

def push (b : Bool) (i : Nat) : Pattern :=
  .lam (.app (.hole i) (Word.cons (.hole 3) (Word.digit b) (.var 0)))

def child (g : Pattern) (b : Bool) := task g (.hole 3) (push b 1) (push b 2)

def atZero (b : Bool) : Case :=
  zero 0 ++ [⟨.call 2 [Word.zero],``Decidable.intro,[.hole 4,.hole 5]⟩,
    ⟨.call 4 [],boolName b,[]⟩]

def branch (g : Pattern) (b : Bool) : Pattern → Bool
  | .app (.app (.const ``Decidable.decide 0) _) (.app (.lam t) v) =>
    decide (Pattern.subst v 0 t = child g b)
  | _ => false

def checkZero (c : Context) (p : Pattern) (b : Bool) : Bool := Id.run do
  let some (.ctor ``Decidable.intro [x,h]) := probe c (atZero b) p | return false
  return x.bounded 0 && h.bounded 0 && decide (probe c [] x = some (.ctor (boolName b) []))

def checkSucc (c : Context) (p g : Pattern) : Bool := Id.run do
  let some (.ctor ``Decidable.intro [x,h]) := probe c (succ 0 3) p | return false
  let some (.apply ``Bool.and 0 [l,r]) := probe c [] x | return false
  return x.bounded 0 && h.bounded 0 && l.bounded 0 && r.bounded 0 && branch g true l && branch g false r

structure Equations (c : Context) (p g : Pattern) : Prop where
  empty : ∀ b, checkZero c p b
  next : checkSucc c p g

structure Rules (c : Context) (g : Pattern) : Prop where
  first : Equations c root g
  rest : Equations c (body g) g
  fixed : g.replace (fun _ => .stuck) = g
  base : Word.checkZero c
  cons : ∀ b, Word.checkCons c b
  and : checkShort c (.app (.app (.const ``Bool.and 0) (.hole 0)) (.hole 1)) false false
  decide : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  decision : Layout c.env ``Decidable.intro ``Decidable 0 1 2

def equations (c : Context) (p g : Pattern) : Option (PLift (Equations c p g)) := do
  if ok : checkZero c p false ∧ checkZero c p true ∧ checkSucc c p g then
    return ⟨⟨by intro b; cases b; exact ok.1; exact ok.2.1,ok.2.2⟩⟩
  else none

def check (c : Context) : Option { g // Rules c g } := do
  let some (.ctor _ [x,_]) := probe c (succ 0 3) root | none
  let some (.apply _ _ [.app _ (.app (.lam (.app (.app (.proj _ _ (.app g _)) _) _)) _),_]) :=
    probe c [] x | none
  let first ← equations c root g
  let rest ← equations c (body g) g
  let dec ← Definition.checkBody c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0))))
  let ctor ← Definition.checkLayout c.env ``Decidable.intro ``Decidable 0 1 2
  if ok : g.replace (fun _ => .stuck) = g ∧ Word.checkZero c ∧
      Word.checkCons c false ∧ Word.checkCons c true ∧
      checkShort c (.app (.app (.const ``Bool.and 0) (.hole 0)) (.hole 1)) false false then
    return ⟨g,first.down,rest.down,ok.1,ok.2.1,by
      intro b; cases b; exact ok.2.2.1; exact ok.2.2.2.1, ok.2.2.2.2,dec.down,ctor.down⟩
  else none

variable {c : Context} {σ : Nat → Spec.Term} {p g : Pattern} {b v : Bool}

theorem Rules.branch_ok (r : Rules c g) (cl : ∀ i, Closed (σ i)) (ok : branch g b p)
    (test : ForallFin.Decides c (fill σ (child g b)) v) :
    Returns c (fill σ p) [] (boolHead v) := by
  unfold branch at ok
  split at ok <;> try contradiction
  rename_i prop t bit
  obtain ⟨x,pf,_,_,obj,ret⟩ := test
  rw [← of_decide_eq_true ok,Soundness.fill_subst cl] at obj
  have pair : Returns c (fill σ (.app (.lam t) bit)) [] (.ctor ``Decidable.intro [x,pf]) := Reduces.raw obj
  have red : Reduces c (bin ``Decidable.decide (fill σ prop) (fill σ (.app (.lam t) bit)))
      (.proj ``Decidable 0 (fill σ (.app (.lam t) bit))) := Reduces.pair (r.decide.reduces rfl)
  obtain ⟨info,lookup,_,ind,_⟩ := r.decision
  exact (red.trans (Reduces.proj pair lookup ind rfl)) ret

theorem Rules.next (r : Rules c g) (ok : checkSucc c p g)
    (cl : ∀ i, Closed (σ i)) (ass : holds c.model σ (succ 0 3))
    (trace : (ForallFin.Decides c (fill σ (child g true)) false ∧ b = false) ∨
      (ForallFin.Decides c (fill σ (child g true)) true ∧ ForallFin.Decides c (fill σ (child g false)) b)) :
    ForallFin.Decides c (fill σ p) b := by
  simp only [checkSucc, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i x h init
  split at ok <;> try contradiction
  rename_i l r' split
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨cx,ch⟩,cl'⟩,cr⟩,bl⟩,br⟩ := ok
  refine ⟨_,_,Soundness.fill_closed cl cx,Soundness.fill_closed cl ch,
    probe_ok cl ass init ⟨0,fun _ _ => rfl⟩,
    combine_ok (halt := false) r.and cl (by simp [holds]) split cl' cr ?_⟩
  rcases trace with ⟨first,rfl⟩|⟨first,last⟩
  · exact .inl ⟨r.branch_ok cl bl first,rfl⟩
  · exact .inr ⟨r.branch_ok cl bl first,r.branch_ok cl br last⟩

end Lean.Kernel.VM.Refinement.ForallWord
