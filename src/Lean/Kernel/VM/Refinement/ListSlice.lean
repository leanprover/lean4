/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Number

/-! Preserve source list spines across append, take and drop, including indices past the end. -/

namespace Lean.Kernel.VM.Refinement.Spine
open Lean Derive Soundness
open ArrayOps (Spine)

variable {α : Type} {ctx : Model} {R : α → Spec.Term → Prop} {xs ys : List α}
  {a t z b : Spec.Term} {p q : Pattern} {n : Nat}

theorem append {tail rest : Option α} (spec : LoopSpec ctx .append p) (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (left : Spine ctx R xs tail t) (right : Spine ctx R ys rest z)
    (blocked : ∀ a, tail = some a → ∀ u, R a u)
    (nil : Derive.run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.call 3 []))
    (cons : Derive.run ctx.env ctx.maxBytes [Loop.consInput] q =
      some (.ctor ``List.cons [.hole 5,tailPattern .append p]))
    (fresh : ∀ x y, fill (slots a a a z t x y) q = fill (slots a a a z t) q) :
    Spine ctx R (xs ++ if tail.isSome then [] else ys) (tail <|> rest) (fill (slots a a a z t) q) := by
  induction xs generalizing t q with
  | nil =>
    cases left with
    | more _ _ => exact .more (blocked _ rfl _) (fun _ h => h)
    | nil hg =>
      apply right.lift
      intro v hv
      apply run_ok (ArrayOps.slots_default ca ca cz ct) _ nil hv
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons x xs ih =>
    cases left with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      have tail := ih cw hr spec.nil spec.cons (fun _ _ => spec.fresh ..)
      rw [← fresh v w]
      have h := run_ok (slots_closed ca ca ca cz ct cv cw)
        (v := .ctor ``List.cons [v,fill (slots a a a z t v w) (tailPattern .append p)])
        (by
          intro k hk
          simp only [List.mem_singleton] at hk
          subst k
          exact ⟨_,hg,fun _ => rfl⟩) cons ⟨0,fun _ _ => rfl⟩
      rw [tailPattern_eq spec] at h
      exact .cons hv cv (fill_closed (ArrayOps.slots_default ca ca cz cw) spec.closed) h tail

theorem succ {σ : Nat → Spec.Term} (hn : Gives (Soundness.call ctx (σ 2) []) (.nat (n+1)))
    (small : numBytes (n+1) ≤ ctx.maxBytes) (eq : σ 7 = .lit (.natVal n)) :
    holds ctx σ Loop.succCase := by
  intro k hk
  simp [Loop.succCase] at hk
  rcases hk with rfl|rfl
  · exact ⟨_,hn,fun _ => by simp [fill, eq]; rfl⟩
  · refine ⟨.nat (n+1),⟨2,fun j hj => ?_⟩,fun _ => by simp [fill,eq]; rfl⟩
    obtain _ | _ | j := j <;> try omega
    simp only [job,Soundness.call]
    rw [eq]
    change Spec.numeral ctx.maxBytes (n+1) = some (.nat (n+1))
    exact ite_eq_left small


theorem slice {tail : Option α} {op : Derive.Loop} (which : op = .take ∨ op = .drop) (spec : LoopSpec ctx op p)
    (ca : Closed a) (ct : Closed t) (cb : Closed b)
    (src : Spine ctx R xs tail t) (blocked : ∀ a, tail = some a → ∀ u, R a u)
    (hn : Gives (Soundness.call ctx b []) (.nat n)) (small : numBytes n ≤ ctx.maxBytes)
    (nil : Derive.run ctx.env ctx.maxBytes op.nilCase q = some op.nil)
    (cons : Derive.run ctx.env ctx.maxBytes op.consCase q = some (op.cons (tailPattern op p)))
    (zero : Derive.run ctx.env ctx.maxBytes Loop.zeroCase q = some op.zero)
    (fresh : ∀ x y k, fill (slots a a b a t x y k) q = fill (slots a a b a t) q) :
    Spine ctx R (if op = .take then xs.take n else xs.drop n)
      (if op = .take ∧ n ≤ xs.length then none else tail)
      (fill (slots a a b a t) q) := by
  have sliced : op.slice := by rcases which with rfl|rfl <;> rfl
  induction n generalizing xs t b q with
  | zero =>
    have cl := ArrayOps.slots_default ca cb ca ct
    have hc : holds ctx (slots a a b a t) Loop.zeroCase := by
      intro k hk
      simp [Loop.zeroCase] at hk
      rcases hk with rfl|rfl
      · exact ⟨_,hn,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    rcases which with rfl|rfl
    · simp only [↓reduceIte,List.take_zero,Nat.zero_le,and_self]
      exact .nil (run_ok cl hc zero ⟨0,fun _ _ => rfl⟩)
    · simp only [reduceCtorEq,↓reduceIte,List.drop_zero,false_and]
      exact src.lift fun _ => run_ok cl hc zero
  | succ n ih =>
    let k := Spec.Term.lit (.natVal n)
    have ck : Closed k := fun _ _ => rfl
    cases src with
    | more _ _ =>
      simp only [List.take_nil, List.drop_nil, List.length_nil, show ¬ n+1 ≤ 0 by omega, and_false,
        ↓reduceIte, ite_self]
      exact .more (blocked _ rfl _) (fun _ h => h)
    | nil hg =>
      have cl := slots_closed ca ca cb ca ct ca ca k ck
      have hc : holds ctx (slots a a b a t a a k) op.nilCase := by
        intro w hw
        rw [Loop.nilCase, ite_eq_left sliced, List.mem_cons] at hw
        rcases hw with rfl|hw
        · exact ⟨_,hg,fun _ => rfl⟩
        · exact succ hn small rfl w hw
      rw [← fresh a a k]
      simp only [List.take_nil,List.drop_nil,ite_self]
      rcases which with rfl|rfl <;> exact .nil (run_ok cl hc nil ⟨0,fun _ _ => rfl⟩)
    | @cons x xs _ _ v w hv cv cw hg hr =>
      have cl := slots_closed ca ca cb ca ct cv cw k ck
      have hc : holds ctx (slots a a b a t v w k) op.consCase := by
        intro d hd
        have eq : op.consCase = Loop.consInput :: Loop.succCase := by
          rcases which with rfl|rfl <;> rfl
        rw [eq, List.mem_cons] at hd
        rcases hd with rfl|hd
        · exact ⟨_,hg,fun _ => rfl⟩
        · exact succ hn small rfl d hd
      have tail := ih cw ck hr (.step ⟨0,fun _ _ => rfl⟩)
        (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) small)
        spec.nil spec.cons (spec.zero sliced) (fun _ _ _ => spec.fresh ..)
      have hr := fun u => run_ok (v := u) cl hc cons
      rw [← fresh v w k]
      rcases which with rfl|rfl
      · simp only [job, Loop.cons, List.map_cons, List.map_nil, fill, tailPattern_eq spec,
          Loop.slice, updated, ↓reduceIte] at hr
        simp only [↓reduceIte,List.take_succ_cons,List.length_cons,Nat.succ_le_succ_iff,true_and] at tail ⊢
        exact .cons hv cv (fill_closed (ArrayOps.slots_default ca ck ca cw) spec.closed)
          (hr _ ⟨0,fun _ _ => rfl⟩) tail
      · simp only [job, Loop.cons, tailPattern_eq spec, Loop.slice, updated, ↓reduceIte] at hr
        simp only [reduceCtorEq,↓reduceIte,List.drop_succ_cons,false_and] at tail ⊢
        exact tail.lift hr


end Lean.Kernel.VM.Refinement.Spine
