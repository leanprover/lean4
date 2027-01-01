/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! Check the root and recursive equations of a recursor applied to extra arguments. -/

namespace Lean.Kernel.VM.Refinement.BRec.Accumulator
open Lean Derive
open Soundness (Closed Gives fill run_ok)

-- Slots 0–7 describe the motive, major, step function, and constructor fields.
def extra (k : Nat) := (List.range k).map fun i => Pattern.hole (i+8)

def applied (p : Pattern) (k : Nat) := (extra k).foldl Pattern.app p

def extend (k : Nat) : Head → Head
  | .call id args => .call id (args ++ extra k)
  | h => h

def scheme (k : Nat) (sch : Scheme) : Scheme :=
  { sch with root := applied sch.root k, base := extend k sch.base, step := fun go => extend k (sch.step go) }

structure Laws (c : Context) (go : Pattern) (k : Nat) (sch : Scheme := natural) : Prop where
  start : Rules c go (applied sch.root k) (scheme k sch)
  step : Rules c go (applied (child go) k) (scheme k sch)

def check (c : Context) (k : Nat) (sch : Scheme := natural) : Option {go : Pattern // Laws c go k sch} := do
  let some (.call 4 (_ :: .app go _ :: _)) := Derive.run c.env c.limit sch.full (applied sch.root k) | none
  let ok := fun p => Derive.run c.env c.limit sch.empty (applied p k) = some (scheme k sch).base ∧
    Derive.run c.env c.limit sch.full (applied p k) = some ((scheme k sch).step go)
  if h : ok sch.root ∧ ok (child go) ∧ go.replace keep = go ∧ go.bounded 0 = true then
    return ⟨go,⟨h.1.1,h.1.2,h.2.2.1,h.2.2.2⟩,⟨h.2.1.1,h.2.1.2,h.2.2.1,h.2.2.2⟩⟩
  else none

def assign (σ : Nat → Spec.Term) (us : List Spec.Term) : Nat → Spec.Term
  | i+8 => us[i]?.getD .stuck
  | i => σ i

variable {c : Context} {go : Pattern} {k : Nat} {m f n : Spec.Term} {us : List Spec.Term} {sch : Scheme}

theorem assignClosed {σ : Nat → Spec.Term} (cl : ∀ i, Closed (σ i)) (hu : ∀ t ∈ us, Closed t) :
    ∀ i, Closed (assign σ us i) := by
  intro i
  match i with
  | i+8 =>
    rw [assign]
    cases h : us[i]? with
    | none => intro _ _; rfl
    | some t => exact hu t (List.mem_of_getElem? h)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact cl _

theorem assigned (σ : Nat → Spec.Term) (len : us.length = k) :
    (extra k).map (fill (assign σ us)) = us := by
  apply List.ext_getElem (by simp [extra, len])
  intro i _ hi
  simp [extra,fill,assign,hi]

theorem Laws.filled (r : Laws c go k sch) (m f n j a x : Spec.Term) (us : List Spec.Term) :
    fill (assign (input m f n j a x) us) go = fill (input m f .stuck .stuck a) go := by
  conv => lhs; arg 2; rw [← r.start.fresh]
  rw [Soundness.fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

def recur (go : Pattern) (initial : Bool) (m f n : Spec.Term)
    (sch : Scheme := natural) (a : Spec.Term := .stuck) :=
  if initial then task sch.root m f n a else .proj ``PProd 0 (history go m f n a)

theorem Laws.rules (r : Laws c go k sch) (initial : Bool) (m f n j : Spec.Term) (len : us.length = k)
    (a x : Spec.Term := .stuck)
    (base : task sch.root m f n a = fill (assign (input m f n j a x) us) sch.root := by rfl) :
    ∃ pat, Rules c go pat (scheme k sch) ∧
      apps (recur go initial m f n sch a) us = fill (assign (input m f n j a x) us) pat := by
  let σ := assign (input m f n j a x) us
  have eq (p : Pattern) : fill σ (applied p k) = apps (fill σ p) us := by
    conv => rhs; arg 2; rw [← assigned (input m f n j a x) len]
    unfold applied
    induction extra k generalizing p with
    | nil => rfl
    | cons a xs ih => exact ih (.app p a)
  cases initial with
  | true =>
    refine ⟨_,r.start,?_⟩
    rw [eq]
    exact congrArg (fun t => apps t us) base
  | false =>
    refine ⟨_,r.step,?_⟩
    rw [eq]
    change apps (.proj _ _ (history go m f n a)) us = apps (.proj _ _ (.app (fill _ go) n)) us
    rw [r.filled]
    rfl

theorem Laws.empty (r : Laws c go k) (initial : Bool) (hm : Closed m) (hf : Closed f)
    (hn : Closed n) (hu : ∀ t ∈ us, Closed t) (len : us.length = k) (ret : Returns c n [] (.nat 0)) :
    Observes c (apps (recur go initial m f n) us)
      (apps (.app (.app f (.const ``Nat.zero 0)) (.const ``PUnit.unit 1)) us) := by
  obtain ⟨pat,rules,eq⟩ := r.rules initial m f n .stuck len
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn) hu) ?_ rules.base ?_)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    change Gives (Soundness.call c.model f (.const ``Nat.zero 0 :: .const ``PUnit.unit 1 ::
      (extra k).map (fill (assign (input m f n) us)))) v
    rw [assigned _ len]
    exact result.unapp.unapp.gives

theorem Laws.full (r : Laws c go k) (initial : Bool) (hm : Closed m) (hf : Closed f)
    (hn : Closed n) (hu : ∀ t ∈ us, Closed t) (len : us.length = k) {i : Nat}
    (ret : Returns c n [] (.nat (i+1))) :
    Observes c (apps (recur go initial m f n) us)
      (apps (.app (.app f (.app (.const ``Nat.succ 0) (.lit (.natVal i))))
        (history go m f (.lit (.natVal i)))) us) := by
  let j := Spec.Term.lit (.natVal i)
  obtain ⟨pat,rules,eq⟩ := r.rules initial m f n j len
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn j (by intro _ _; rfl)) hu) ?_ rules.step ?_)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    change Gives (Soundness.call c.model f (.app (.const ``Nat.succ 0) j ::
      .app (fill (assign (input m f n j) us) go) j :: (extra k).map (fill (assign (input m f n j) us)))) v
    rw [r.filled,assigned _ len]
    exact result.unapp.unapp.gives

theorem Laws.nil {α : Spec.Term} (r : Laws c go k list) (b : Bool) (hm : Closed m) (hf : Closed f) (hn : Closed n)
    (hu : ∀ t ∈ us, Closed t) (len : us.length = k) (hα : Closed α)
    (ret : Returns c n [] (.ctor ``List.nil [])) :
    Observes c (apps (recur go b m f n list α) us)
      (apps (.app (.app f (.app (.const ``List.nil 1) α)) (.const ``PUnit.unit 1)) us) := by
  obtain ⟨pat,rules,eq⟩ := r.rules b m f n .stuck len α
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn (a := α) (ha := hα)) hu) ?_ rules.base ?_)
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    change Gives (Soundness.call c.model f (.app (.const ``List.nil 1) α :: .const ``PUnit.unit 1 ::
      (extra k).map (fill (assign (input m f n .stuck α) us)))) v
    rw [assigned _ len]
    exact result.unapp.unapp.gives

theorem Laws.cons {α x xs : Spec.Term} (r : Laws c go k list) (b : Bool)
    (hm : Closed m) (hf : Closed f) (hn : Closed n) (hu : ∀ t ∈ us, Closed t) (len : us.length = k)
    (hα : Closed α) (hx : Closed x) (hxs : Closed xs)
    (ret : Returns c n [] (.ctor ``List.cons [x,xs])) :
    Observes c (apps (recur go b m f n list α) us)
      (apps (.app (.app f (.app (.app (.app (.const ``List.cons 1) α) x) xs))
        (history go m f xs α)) us) := by
  obtain ⟨pat,rules,eq⟩ := r.rules b m f n xs len α x
  rw [eq]
  intro v hv
  refine Returns.of_gives (run_ok (assignClosed (input_closed hm hf hn xs hxs α hα x hx) hu) ?_ rules.step ?_)
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · have result := (Returns.apps_iff us).mp hv
    rw [List.append_nil] at result
    let σ := assign (input m f n xs α x) us
    change Gives (Soundness.call c.model f (.app (.app (.app (.const ``List.cons 1) α) x) xs ::
      .app (fill σ go) xs :: (extra k).map (fill σ))) v
    unfold σ
    rw [r.filled,assigned _ len]
    exact result.unapp.unapp.gives

end Lean.Kernel.VM.Refinement.BRec.Accumulator
