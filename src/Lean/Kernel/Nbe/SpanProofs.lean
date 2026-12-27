/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.CharacterBasicProofs
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.TreeRecProofs
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.Span

/-! Soundness of the loop counting an initial segment. -/

namespace Lean.Kernel.Nbe.Soundness.SpanProof
open Machine Derive NumericProof Machine.Span

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {f z xs x t : Spec.Term} {fn prev arg c : Closure} {s : Name} {i : Nat} {j : Job}
  {p q : Pattern} {fallback : Args → Action}

def someTerm (t : Spec.Term) : Spec.Term := .app (.app (.const ``Option.some 1) (.const ``Char 0)) t

theorem next_ok (hc : Related w c x) : Related w (.mk Span.next #[c]) (someTerm x) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push hc
  exact Related.expr (e := Span.next) l.closed l.bound

theorem fresh (p : Pattern) (x t : Spec.Term) :
    fill (slots f f f z xs x t) (Span.body p) = fill (slots f f f z xs) (Span.body p) := by
  simp only [Span.body,fill,fill_replace]
  congr 1
  · congr 1
    funext i
    simp only [Span.rename,fill]
    split <;> try rfl
    split <;> rfl

theorem update (p : Pattern) :
    fill (slots f f f z xs x t) (Span.tail p) =
      fill (slots f f f (someTerm x) t) (Span.body p) := by
  simp only [Span.tail,Span.body,Pattern.replace,fill,fill_replace]
  congr 2
  funext i
  unfold Span.rename
  split <;> try rfl
  split <;> rfl

theorem loop_ok (hw : w.ctx = ctx)
    (lit : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : Span.step ctx (Span.body p) p) (hfn : Related w fn f) (hz : Related w prev z) (hx : Related w arg xs)
    (first : Span.step ctx q p)
    (fq : ∀ x t, fill (slots f f f z xs x t) q = fill (slots f f f z xs) q)
    (fuel acc : Nat)
    (done : ∀ n, numBytes (n+acc) ≤ ctx.maxBytes →
      Gives (call ctx (fill (slots f f f z xs) q) []) (.nat n) → Gives j (.nat (n+acc))) :
    Sim ctx w (Span.loop ctx fn fuel acc prev arg) j := by
  induction fuel generalizing w prev arg z xs q acc with
  | zero => exact .stuck
  | succ fuel ih =>
    simp only [Span.step, Bool.and_eq_true, decide_eq_true_eq] at first
    obtain ⟨⟨hn,hstop⟩,hgo⟩ := first
    rw [Span.loop]
    refine CharacterProof.readList_ok hw lit hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      unfold numeral
      split <;> try exact .stuck
      rename_i hsize
      have hc := slots_closed hfn.closed hfn.closed hfn.closed hz.closed hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      have hl : holds ctx (slots f f f z xs) [Loop.nilInput] := by
        intro x h
        cases List.mem_singleton.mp h
        exact ⟨_,he,fun _ => rfl⟩
      have h := done 0 (by simpa using hsize) (run_ok hc hl hn ⟨0,fun _ _ => rfl⟩)
      rw [Nat.zero_add] at h
      exact .done .nat h
    rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    have hc := slots_closed hfn.closed hfn.closed hfn.closed hz.closed hx.closed hh.closed ht.closed
    refine .force (related_foldHead (hfn.ext g) (hz.ext g) hh) ?_
    intro u' v d' e hv' hr
    cases hv' <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    all_goals
      rename_i h; cases h; cases fields
      have hv := hr.unapp.unapp
    · unfold numeral
      split <;> try exact .stuck
      rename_i hsize
      have h := done 0 (by simpa using hsize) (by
        rw [← fq x t]
        refine run_ok hc ?_ hstop ⟨0,fun _ _ => rfl⟩
        intro a ha
        simp [Span.branch] at ha
        rcases ha with rfl | rfl
        · exact ⟨_,he,fun _ => rfl⟩
        · exact ⟨_,hv,fun _ => rfl⟩)
      rw [Nat.zero_add] at h
      exact .done .nat h
    · refine ih ((g.trans e).1.symm.trans hw) (hfn.ext (g.trans e)) (next_ok (hh.ext e)) (ht.ext e) inv (fresh _) (acc+1) ?_
      intro n hsize hg
      rw [show n+(acc+1) = n+1+acc by omega] at hsize ⊢
      apply done _ hsize
      rw [← fq x t]
      refine run_ok hc ?_ hgo ?_
      · intro a ha
        simp [Span.branch] at ha
        rcases ha with rfl | rfl
        · exact ⟨_,he,fun _ => rfl⟩
        · exact ⟨_,hv,fun _ => rfl⟩
      apply add_one_ok
      · rw [update]; exact hg
      · exact Nat.le_trans (Number.numBytes_mono (Nat.le_add_right _ _)) hsize

theorem sim (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (h : Span.check ctx s i)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (Span.apply ctx fallback cs) (call ctx (.const s i) ts) := by
  rcases ha with _ | ⟨f, _ | ⟨a, _ | ⟨x, _ | _⟩⟩⟩ <;> try exact slow
  simp only [Span.check, Id.run, pure] at h
  split at h <;> try contradiction
  rename_i hi
  obtain rfl := beq_iff_eq.mp hi
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine loop_ok hw h.2 h.1.2 f a x h.1.1 (fun _ _ => rfl) 10000000 0 ?_
  intro n _ g
  exact g.unapp.unapp.unapp

end Lean.Kernel.Nbe.Soundness.SpanProof
