/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.ArrayOps
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Number
import Init.Data.List.Lemmas
import Init.Data.Option.Lemmas
import Init.ByCases

/-!
A prefix records the cells of a list without forcing any elements. A missing
cursor means the spine ended in nil. These proofs use only reductions checked
in the current environment and work for any representation of a delayed cell.
-/

namespace Lean.Kernel.Nbe.ArrayOps
open Machine Soundness Derive

variable {ctx : Context} {α : Type} {R : α → Spec.Term → Prop} {xs : List α}
  {a t u z b : Spec.Term} {x : α} {r : Option α} {op : Op} {p q : Pattern}

def Reduces (ctx : Context) (t u : Spec.Term) :=
  ∀ v, Gives (call ctx u []) v → Gives (call ctx t []) v

inductive Spine (ctx : Context) (R : α → Spec.Term → Prop) : List α → Option α → Spec.Term → Prop
  | more {a : α} {t u : Spec.Term} : R a u → Reduces ctx t u → Spine ctx R [] (some a) t
  | nil {t : Spec.Term} : Gives (call ctx t []) (.ctor ``List.nil []) → Spine ctx R [] none t
  | cons {x : α} {xs : List α} {r : Option α} {t v w : Spec.Term} : R x v → Closed v → Closed w →
      Gives (call ctx t []) (.ctor ``List.cons [v,w]) →
      Spine ctx R xs r w → Spine ctx R (x::xs) r t

theorem Spine.lift (h : Spine ctx R xs r u) (e : Reduces ctx t u) : Spine ctx R xs r t := by
  cases h with
  | more hr he => exact .more hr fun v g => e v (he v g)
  | nil hn => exact .nil (e _ hn)
  | cons hx hv hw hg hs => exact .cons hx hv hw (e _ hg) hs

theorem Spine.extend {c : α} {ys : List α} (h : Spine ctx R xs (some c) t)
    (k : ∀ u, R c u → Spine ctx R ys r u) : Spine ctx R (xs ++ ys) r t := by
  induction xs generalizing t with
  | nil => cases h with | more hr he => exact (k _ hr).lift he
  | cons x xs ih =>
    cases h with
    | cons hx hv hw hg hs => exact .cons hx hv hw hg (ih hs)

theorem projection (h : toList ctx) (ha : Closed a) (ht : Closed t)
    (hg : Gives (call ctx t []) (.ctor ``Array.mk [u])) :
    Reduces ctx (.app (.app (.const ``Array.toList 1) a) t) u := by
  unfold toList at h
  split at h <;> try contradiction
  rename_i info he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro v hv
  have hc := slots_closed ha ha ha ha ht ha ha
  apply run_ok hc (by simp [holds]) h.2
  change Gives (call ctx (.proj ``Array 0 t) []) v
  obtain ⟨k,hk⟩ := hg
  obtain ⟨l,hl⟩ := hv
  apply Gives.step
  refine ⟨max l k,fun n hn => ?_⟩
  simp only [call] at hk hl
  simp [Spec.step, hk n (by omega), Spec.project, he, h.1, guard, hl n (by omega), bind, Option.bind]

def Fresh (p : Pattern) := ∀ a b n z t x y i,
  fill (slots a b n z t x y i) p = fill (slots a a n z t) p

def Next (op : Op) (p : Pattern) := p.replace (update op)

theorem next_eq (op : Op) (p : Pattern) (a b n z t x y i : Spec.Term) :
    fill (slots a b n z t x y i) (Next op (p.replace (rename op))) =
      fill (slots a a (if counted op then i else a) z y) (p.replace (rename op)) := by
  simp only [Next,fill_replace]
  congr 1
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => cases op <;> rfl

theorem fresh (op : Op) (p : Pattern) : Fresh (p.replace (rename op)) := by
  intro a b n z t x y i
  simp only [fill_replace]
  congr 1
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => cases op <;> rfl

theorem checked (h : check ctx op) :
    ∃ p : Pattern, (p.replace (rename op)).bounded 0 ∧ equations ctx op (start op) (Next op (p.replace (rename op))) ∧
      equations ctx op (p.replace (rename op)) (Next op (p.replace (rename op))) ∧
      (op = .push → run ctx.env ctx.maxBytes [] nil = some (.ctor ``List.nil [])) := by
  unfold check at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_,h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem slots_default (ha : Closed a) (hb : Closed b) (hz : Closed z) (ht : Closed t) :
    ∀ i, Closed (slots a a b z t .stuck .stuck .stuck i) :=
  slots_closed (x := .stuck) (t := .stuck) ha ha hb hz ht (fun _ _ => rfl) (fun _ _ => rfl)

theorem Spine.setAux {n : Nat} (h : Spine ctx R xs r t) (ha : Closed a) (ht : Closed t)
    (hb : Closed b) (hz : Closed z) (hx : R x z) (hn : Gives (call ctx b []) (.nat n))
    (hi : n < xs.length)
    (bd : (p.replace (rename .set)).bounded 0)
    (inv : equations ctx .set (p.replace (rename .set)) (Next .set (p.replace (rename .set))))
    (eq : equations ctx .set q (Next .set (p.replace (rename .set)))) (fq : Fresh q) :
    Spine ctx R (xs.set n x) r (fill (slots a a b z t) q) := by
  induction xs generalizing n t b q with
  | nil => simp at hi
  | cons c cs ih =>
    cases h with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
      cases n with
      | zero =>
        rw [← fq a a b z t v w .stuck]
        refine .cons hx hz cw (run_ok (slots_closed ha ha hb hz ht cv cw) ?_ eq.1.2 ⟨0,fun _ _ => rfl⟩) hr
        intro k hk
        simp [stop] at hk
        rcases hk with rfl|rfl
        · exact ⟨_,hg,fun _ => rfl⟩
        · exact ⟨_,hn,fun _ => rfl⟩
      | succ n =>
        let l := Spec.Term.lit (.natVal n)
        have hl : Closed l := fun _ _ => rfl
        have tail := ih hr cw hl (.step ⟨0,fun _ _ => rfl⟩) (by simpa using hi) inv (fresh _ _)
        rw [← fq a a b z t v w l]
        have g := run_ok (slots_closed ha ha hb hz ht cv cw l hl) (v := .ctor ``List.cons
          [v,fill (slots a a b z t v w l) (Next .set (p.replace (rename .set)))])
          (by
            intro k hk
            simp [advance] at hk
            rcases hk with rfl|rfl
            · exact ⟨_,hg,fun _ => rfl⟩
            · exact ⟨_,hn,fun _ => rfl⟩) eq.1.1 ⟨0,fun _ _ => rfl⟩
        rw [next_eq] at g
        exact .cons hv cv (fill_closed (slots_default ha hl hz cw) bd) g tail

theorem Spine.pushAux (h : Spine ctx R xs none t) (ha : Closed a) (ht : Closed t)
    (hz : Closed z) (hx : R x z) (hn : run ctx.env ctx.maxBytes [] ArrayOps.nil = some (.ctor ``List.nil []))
    (bd : (p.replace (rename .push)).bounded 0)
    (inv : equations ctx .push (p.replace (rename .push)) (Next .push (p.replace (rename .push))))
    (eq : equations ctx .push q (Next .push (p.replace (rename .push)))) (fq : Fresh q) :
    Spine ctx R (xs ++ [x]) none (fill (slots a a a z t) q) := by
  induction xs generalizing t q with
  | nil =>
    cases h with
    | nil hg =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
      have hc := slots_default ha ha hz ht
      refine .cons hx hz (w := fill (slots a a a z t) ArrayOps.nil) ?_ (run_ok hc ?_ eq.1.2
        ⟨0,fun _ _ => rfl⟩) (.nil (run_ok hc (by simp [holds]) hn ⟨0,fun _ _ => rfl⟩))
      · exact fill_closed hc (by rfl)
      · intro k hk
        simp [stop] at hk
        subst k
        exact ⟨_,hg,fun _ => rfl⟩
  | cons c cs ih =>
    cases h with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
      rw [← fq a a a z t v w a]
      have g := run_ok (slots_closed ha ha ha hz ht cv cw a ha) (v := .ctor ``List.cons
        [v,fill (slots a a a z t v w a) (Next .push (p.replace (rename .push)))])
        (by
          intro k hk
          simp [advance] at hk
          subst k
          exact ⟨_,hg,fun _ => rfl⟩) eq.1.1 ⟨0,fun _ _ => rfl⟩
      rw [next_eq] at g
      exact .cons hv cv (fill_closed (slots_default ha ha hz cw) bd) g (ih hr cw inv (fresh _ _))

theorem Spine.popAux (h : Spine ctx R xs none t) (ha : Closed a) (ht : Closed t)
    (bd : (p.replace (rename .pop)).bounded 0)
    (inv : equations ctx .pop (p.replace (rename .pop)) (Next .pop (p.replace (rename .pop))))
    (eq : equations ctx .pop q (Next .pop (p.replace (rename .pop)))) (fq : Fresh q) :
    Spine ctx R xs.dropLast none (fill (slots a a a a t) q) := by
  induction xs generalizing t q with
  | nil =>
    cases h with
    | nil hg =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
      refine .nil (run_ok (slots_default ha ha ha ht) ?_ (eq.2 trivial) ⟨0,fun _ _ => rfl⟩)
      intro k hk
      simp at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons c cs ih =>
    cases h with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
      have tail := ih hr cw inv (fresh _ _)
      cases hr with
      | nil hn =>
        rw [← fq a a a a t v w a]
        refine .nil (run_ok (slots_closed ha ha ha ha ht cv cw a ha) ?_ eq.1.2 ⟨0,fun _ _ => rfl⟩)
        intro k hk
        simp [stop] at hk
        rcases hk with rfl|rfl
        · exact ⟨_,hg,fun _ => rfl⟩
        · exact ⟨_,hn,fun _ => rfl⟩
      | @cons _ _ _ _ y ys _ cy cys hmore _ =>
        rw [← fq a y a a t v w ys]
        have g := run_ok (slots_closed ha cy ha ha ht cv cw ys cys) (v := .ctor ``List.cons
          [v,fill (slots a y a a t v w ys) (Next .pop (p.replace (rename .pop)))])
          (by
            intro k hk
            simp [advance] at hk
            rcases hk with rfl|rfl
            · exact ⟨_,hg,fun _ => rfl⟩
            · exact ⟨_,hmore,fun _ => rfl⟩) eq.1.1 ⟨0,fun _ _ => rfl⟩
        rw [next_eq] at g
        exact .cons hv cv (fill_closed (slots_default ha ha ha cw) bd) g tail

theorem Spine.replicate {n : Nat} (ha : Closed a) (hb : Closed b) (hz : Closed z)
    (hx : R x z) (hn : Gives (call ctx b []) (.nat n)) (sz : numBytes n ≤ ctx.maxBytes)
    (bd : (p.replace (rename .replicate)).bounded 0)
    (inv : equations ctx .replicate (p.replace (rename .replicate)) (Next .replicate (p.replace (rename .replicate))))
    (eq : equations ctx .replicate q (Next .replicate (p.replace (rename .replicate)))) (fq : Fresh q) :
    Spine ctx R (List.replicate n x) none (fill (slots a a b z a) q) := by
  induction n generalizing b q with
  | zero =>
    simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
    refine .nil (run_ok (slots_default ha hb hz ha) ?_ eq.1.2 ⟨0,fun _ _ => rfl⟩)
    intro k hk
    simp [stop, Loop.zeroCase] at hk
    rcases hk with rfl|rfl
    · exact ⟨_,hn,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n ih =>
    let l := Spec.Term.lit (.natVal n)
    have hl : Closed l := fun _ _ => rfl
    have tail := ih hl (.step ⟨0,fun _ _ => rfl⟩)
      (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) sz) inv (fresh _ _)
    simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at eq
    rw [← fq a a b z a a a l]
    have g := run_ok (slots_closed ha ha hb hz ha ha ha l hl)
      (v := .ctor ``List.cons [z,fill (slots a a b z a a a l) (Next .replicate (p.replace (rename .replicate)))])
      (by
        intro k hk
        simp [advance, Loop.succCase] at hk
        rcases hk with rfl|rfl
        · exact ⟨_,hn,fun _ => rfl⟩
        · refine ⟨.nat (n+1),⟨2,fun j hj => ?_⟩,fun _ => rfl⟩
          obtain _ | _ | j := j <;> try omega
          change Spec.numeral ctx.maxBytes (n+1) = some (.nat (n+1))
          exact ite_eq_left sz) eq.1.1 ⟨0,fun _ _ => rfl⟩
    rw [next_eq] at g
    exact .cons hx hz (fill_closed (slots_default ha hl hz ha) bd) g tail

theorem Spine.lengthAux (h : Spine ctx R xs none t) (ha : Closed a) (ht : Closed t)
    (sz : numBytes xs.length ≤ ctx.maxBytes) (spec : LoopSpec ctx .length p)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.num 0))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.inc (tailPattern .length p)))
    (fq : ∀ x y, fill (slots a a a a t x y) q = fill (slots a a a a t) q) :
    Gives (call ctx (fill (slots a a a a t) q) []) (.nat xs.length) := by
  induction xs generalizing t q with
  | nil =>
    cases h with
    | nil hg =>
      apply run_ok (slots_default ha ha ha ht) _ hn ⟨0,fun _ _ => rfl⟩
      intro k hk
      simp at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons c cs ih =>
    cases h with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      have ⟨k,hk⟩ := ih hr cw (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) sz)
        spec.nil spec.cons (fun _ _ => spec.fresh ..)
      rw [← fq v w]
      apply run_ok (slots_closed ha ha ha ha ht cv cw) _ hs
      · refine ⟨k,fun n h => ?_⟩
        simp only [List.length_cons] at sz
        simp only [job,tailPattern_eq spec, Loop.slice, updated, Bool.false_eq_true, ↓reduceIte,
          hk n h,bind,Option.bind,Spec.numeral,show Spec.numBytes = numBytes from rfl,sz,List.length_cons]
      · intro l hl
        simp at hl
        subst l
        exact ⟨_,hg,fun _ => rfl⟩

end Lean.Kernel.Nbe.ArrayOps
