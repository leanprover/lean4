/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import all Lean.Kernel.Nbe.Spec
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
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.Character

/-! Soundness of character construction, projections and equality. -/

namespace Lean.Kernel.Nbe.Soundness.CharacterProof
open Machine Derive Machine.Character NumericProof

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a b d x y t : Spec.Term} {c f : Closure} {n : Nat} {s : Name} {arity : Nat} {j : Job}
  {σ : Nat → Spec.Term} {p q : Pattern} {fallback : Args → Action}

theorem ground_ok (hs : ∀ i, Closed (σ i)) (h : ground ctx p = some n) :
    Computes ctx (fill σ p) n := by
  simp only [ground,Bind.bind,Option.bind] at h
  split at h <;> try contradiction
  rename_i a ha
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact reduce_ok hs (by simp [holds]) ha ⟨0,fun _ _ => rfl⟩

theorem readList_ok {k : Value → Action} (hw : w.ctx = ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hx : Related w c x)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx x []) b → Sim ctx u (k v) j) :
    Sim ctx w (readList c k) j := by
  unfold readList
  split
  · cases hx with | nil _ hg => exact next _ _ _ (.refl _) (.ctor .nil) (hw ▸ hg)
  · cases hx with | cell _ hg hh ht =>
      exact next _ _ _ (.refl _) (.ctor (.cons hh (.cons ht .nil))) (hw ▸ hg)
  exact sim_forceList literal hx next

def Bit (ctx : Context) (t : Spec.Term) (b : Bool) :=
  Gives (call ctx t []) (.ctor (DecideList.boolName b) [])

theorem le {i k : Nat} (ha : Computes ctx a i) (hb : Computes ctx b k) :
    Gives (call ctx (.const ``Nat.ble 0) [a,b]) (.ctor (DecideList.boolName (i ≤ k)) []) := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨r,hr⟩ := hb
  apply Gives.step
  refine ⟨max l r, fun m hm => ?_⟩
  simp only [call] at hl hr
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hl m (by omega), hr m (by omega),
    Spec.bool, DecideList.boolName, bind, Option.bind]

theorem pack_ok (hw : w.ctx = ctx) {n : Number} (hc : Closed t) (hn : Computes ctx t n.val)
    (h : checkOfNat ctx) (hi : n.val < 55296) (hl : numBytes (n.val+1) ≤ ctx.maxBytes) :
    Sim ctx w (pack n) (call ctx (.const ``Char.ofNat 0) [t]) := by
  subst ctx
  simp only [checkOfNat, Id.run, pure] at h
  split at h <;> try contradiction
  rename_i x y _
  split at h <;> try contradiction
  rename_i u pf hu
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i f hf
  split at h <;> try contradiction
  rename_i v pr hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,hy⟩,hn'⟩,cu⟩,cb⟩,cf⟩,cv⟩,cp⟩,cq⟩ := h
  let σ := fun _ : Nat => t
  have hs : ∀ i, Closed (σ i) := fun _ => hc
  have hc' : holds w.ctx σ (valid y) := by
    intro z hz
    simp [valid] at hz
    subst z
    have hl' : Computes w.ctx (fill σ inc) (n.val+1) := Gives.step (inc_ok hn hl)
    have hle := le hl' (const_num hs hy)
    rw [show decide (n.val + 1 ≤ 55296) = true by exact decide_eq_true hi] at hle
    exact ⟨_,hle,fun _ => rfl⟩
  have gv := run_ok hs hc' hn' (v := .nat n.val) hn
  have gf := run_ok hs hc' hv ⟨0,fun _ _ => rfl⟩
  have gb := run_ok hs hc' hf ⟨0,fun _ _ => rfl⟩
  have gu := run_ok hs hc' hb ⟨0,fun _ _ => rfl⟩
  have gc := run_ok hs hc' hu ⟨0,fun _ _ => rfl⟩
  refine .done (.ctor (.cons ?_ (.cons (related_dead (fill_closed hs cq)) .nil))) gc.unapp
  exact TreeProof.record (fill_closed hs cu) gu (.cons
    (TreeProof.record (fill_closed hs cb) gb (.cons
      (TreeProof.record (fill_closed hs cf) gf
        (.cons (.known (fill_closed hs cv) gv) (.cons (related_dead (fill_closed hs cp)) .nil))) .nil)) .nil)

theorem ofNat_ok (hw : w.ctx = ctx) (h : checkOfNat ctx) (ha : ArgsRel w cs ts)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const ``Char.ofNat 0) ts)) :
    Sim ctx w (ofNat ctx (checkedNatLiteral ctx) fallback cs) (call ctx (.const ``Char.ofNat 0) ts) := by
  rcases ha with _ | ⟨a, _ | _⟩ <;> try exact slow _ (.refl _)
  simp only [ofNat]
  apply Sim.operand a
  intro u n g hn
  split
  · rename_i h'
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
    exact pack_ok (g.1.symm.trans hw) a.closed hn h h'.1 h'.2
  exact slow _ g

def Projects (ctx : Context) (x y : Spec.Term) : Prop :=
  ∀ v, Gives (call ctx y []) v → Gives (call ctx x []) v

theorem field_ok {c type : Name} {k : Closure → Action} (hf : fieldOK ctx s type)
    (xs : ArgsRel w cs ts) (hx : Gives (call ctx x []) (.ctor c ts))
    (next : ∀ a y, Related w a y → Projects ctx (.proj type 0 x) y → Sim ctx w (k a) j) :
    Sim ctx w (field s c cs k) j := by
  cases xs with
  | nil => exact .stuck
  | cons h ht =>
    simp only [field]
    split <;> try exact .stuck
    rename_i e; cases eq_of_beq e
    unfold fieldOK at hf
    split at hf <;> try contradiction
    rename_i info he
    apply next _ _ h
    intro n hn
    obtain ⟨i,hi⟩ := hx
    obtain ⟨l,hl⟩ := hn
    apply Gives.step
    refine ⟨max i l, fun m hm => ?_⟩
    simp only [call] at hi hl
    simp [Spec.step, hi m (by omega), Spec.project, he, hf, guard, hl m (by omega), bind, Option.bind]

theorem first_ok {type : Name} {k : Closure → Action}
    (hw : w.ctx = ctx) (hf : fieldOK ctx s type) (hx : Related w c x)
    (next : ∀ u a y, Ext w u → Related u a y → Projects ctx (.proj type 0 x) y → Sim ctx u (k a) j) :
    Sim ctx w (first s c k) j := by
  unfold first
  split
  · cases hx
    rename_i hl h _ he
    exact field_ok hf (ArgsRel.ofPointwise hl h) (hw ▸ he) (fun a y => next w a y (.refl _))
  · refine .force hx ?_
    intro u v b g hv hb
    cases hv <;> try exact .stuck
    rename_i h
    exact field_ok hf h hb (fun a y => next u a y g)

def value (x : Spec.Term) : Spec.Term :=
  .proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt32 0 (.proj ``Char 0 x)))

theorem Projects.proj (h : Projects ctx x y) (s : Name) : Projects ctx (.proj s 0 x) (.proj s 0 y) := by
  intro n hn
  apply Gives.project
  · exact hn
  intro v hv
  exact h _ hv

theorem literal_ok (hf : checkLiteral ctx) (ha : Related w c a) (h : literal? ctx c = some n) :
    Computes ctx (value a) n := by
  simp only [checkLiteral] at hf
  split at hf <;> try contradiction
  rename_i _ y _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  have go (m : Nat) (e : m < 55296 ∧ ctx.maxBytes ≥ 8) :
      Computes ctx (value (.app (.const ``Char.ofNat 0) (.lit (.natVal m)))) m := by
    let t := Spec.Term.lit (.natVal m)
    have hs : ∀ i, Closed ((fun _ : Nat => t) i) := fun _ _ _ => rfl
    have hn : Computes ctx t m := Gives.step ⟨0,fun _ _ => rfl⟩
    have hc : holds ctx (fun _ => t) (valid y) := by
      intro z hz
      simp [valid] at hz
      subst z
      have hl := Number.numBytes_mono (show m + 1 ≤ 55296 from e.1)
      have lim := Nat.le_trans hl (show numBytes 55296 ≤ ctx.maxBytes from e.2)
      have hinc : Computes ctx (fill (fun _ => t) inc) (m+1) := Gives.step (inc_ok hn lim)
      have hu := le hinc (const_num hs hf.1)
      rw [show decide (m+1 ≤ 55296) = true from decide_eq_true e.1] at hu
      exact ⟨_,hu,fun _ => rfl⟩
    exact run_ok hs hc hf.2 hn

  unfold literal? at h
  split at h <;> try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i e
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    cases h
    cases ha
    try cases ‹Related _ (.mk ..) _›
    exact go _ e

theorem read_ok {k : Number → Action} (hw : w.ctx = ctx) (hf : fieldsOK ctx) (ha : Related w c a)
    (next : ∀ u (n : Number), Ext w u → Computes ctx (value a) n.val → Sim ctx u (k n) j) :
    Sim ctx w (Character.read ctx c k) j := by
  simp only [fieldsOK,Bool.and_eq_true] at hf
  unfold Character.read
  split
  · exact next w _ (.refl _) (literal_ok hf.2 ha (by assumption))
  replace hf := hf.1
  apply first_ok hw hf.1.1.1 ha
  intro u c x g hx px
  apply first_ok (g.1.symm.trans hw) hf.1.1.2 hx
  intro r d y h hy py
  apply first_ok (h.1.symm.trans (g.1.symm.trans hw)) hf.1.2 hy
  intro z f t i ht pt
  apply first_ok (i.1.symm.trans (h.1.symm.trans (g.1.symm.trans hw))) hf.2 ht
  intro o v q k' hq pq
  have ext := ((g.trans h).trans i).trans k'
  have proj : ∀ n, Computes ctx q n → Computes ctx (value a) n := fun n hn =>
    (((px.proj ``UInt32).proj ``BitVec).proj ``Fin) _
      (((py.proj ``BitVec).proj ``Fin) _ ((pt.proj ``Fin) _ (pq _ hn)))
  split
  · cases hq
    rename_i h
    exact next _ _ ext (proj _ ((ext.1.symm.trans hw) ▸ h))
  · exact .forceNat hq fun u n gu hn => next _ n (ext.trans gu) (proj _ hn)

theorem toNat_ok (hw : w.ctx = ctx) (hf : fieldsOK ctx) (h : checkToNat ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``Char.toNat 0) ts)) :
    Sim ctx w (Character.toNat ctx fallback cs) (call ctx (.const ``Char.toNat 0) ts) := by
  rcases ha with _ | ⟨a, _ | _⟩ <;> try exact slow
  simp only [Character.toNat]
  apply read_ok hw hf a
  intro u n g hn
  rw [checkToNat, decide_eq_true_eq] at h
  have r := run_ok (σ := fun _ => _) (fun _ => a.closed) (by simp [holds]) h (v := .nat n.val) hn
  exact .done .nat r.unapp

theorem eqTest_ok {i k : Nat} (hs : ∀ i, Closed (σ i)) (he : eqTest ctx p)
    (hx : Computes ctx (value (σ 0)) i) (hy : Computes ctx (value (σ 1)) k) :
    Bit ctx (fill σ p) (i == k) := by
  simp only [eqTest] at he
  split at he <;> try contradiction
  rename_i l r h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨il,hl⟩ := run_ok hs (by simp [holds]) he.1 (v := .nat i) hx
  obtain ⟨ir,hr⟩ := run_ok hs (by simp [holds]) he.2 (v := .nat k) hy
  apply run_ok hs (by simp [holds]) h
  apply Gives.step
  refine ⟨max il ir, fun m hm => ?_⟩
  simp only [call] at hl hr
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hl m (by omega), hr m (by omega),
    Spec.bool, DecideList.boolName, bind, Option.bind]

theorem compare_ok {k : Bool → Action} (hw : w.ctx = ctx) (hf : fieldsOK ctx)
    (hx : Related w c x) (hy : Related w f y)
    (next : ∀ z i l, Ext w z → Computes ctx (value x) i → Computes ctx (value y) l →
      Sim ctx z (k (i == l)) j) :
    Sim ctx w (Character.compare ctx c f k) j := by
  apply read_ok hw hf hx
  intro u a g ha
  apply read_ok (g.1.symm.trans hw) hf (hy.ext g)
  intro z b h hb
  exact next _ _ _ (g.trans h) ha hb

theorem decision_ok {b : Bool} (hw : w.ctx = ctx)
    (hx : Closed x) (hp : Closed t) (hb : Bit ctx x b)
    (h : Gives j (.ctor ``Decidable.intro [x,t])) :
    Sim ctx w (Character.decision b) j := by
  subst ctx
  exact .done (.ctor (.cons (TreeProof.record hx hb .nil) (.cons (related_dead hp) .nil))) h

theorem eq_ok (hw : w.ctx = ctx) (hf : fieldsOK ctx) (hc : checkEq ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``instDecidableEqChar 0) ts)) :
    Sim ctx w (Character.decEq ctx fallback cs) (call ctx (.const ``instDecidableEqChar 0) ts) := by
  unfold checkEq at hc
  split at hc <;> try contradiction
  rename_i b pf he
  simp only [Bool.and_eq_true] at hc
  rcases ha with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try exact slow
  apply compare_ok hw hf x y
  intro u i l g hi hl
  have hs := slots_closed x.closed y.closed x.closed x.closed x.closed x.closed x.closed
  exact decision_ok (g.1.symm.trans hw) (fill_closed hs hc.1.2) (fill_closed hs hc.2)
    (eqTest_ok hs hc.1.1 hi hl) (run_ok hs (by simp [holds]) he ⟨0,fun _ _ => rfl⟩).unapp.unapp

theorem standard_ok (hc : Related w c t) (ha : Character.accepts c) :
    ∃ a b d, Closed a ∧ Closed b ∧ Closed d ∧
      ∀ x y z, fill (slots x y z .stuck a b d) inst = t := by
  unfold Character.accepts at ha
  split at ha <;> try contradiction
  all_goals
    cases hc
    try (rename_i hv k1 k2; clear k1 k2; cases hv)
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    unfold standard at ha
    split at ha <;> try contradiction
    rename_i a _ b _ d
    exact ⟨_,_,_,read_closed a _ hs,read_closed b _ hs,read_closed d _ hs,by intro _ _ _; rfl⟩

theorem beq_call {g h : Closure} {ty : Spec.Term} {k : Bool → Action}
    (hw : w.ctx = ctx) (hf : fieldsOK ctx) (hc : checkBEq ctx)
    (ht : Closed ty) (hs : Related w g t) (ha : Character.accepts g)
    (hx : Related w c x) (hy : Related w h y)
    (next : ∀ u b, Ext w u →
      Gives (call ctx (.const ``BEq.beq 1) [ty,t,x,y]) (.ctor (DecideList.boolName b) []) →
      Sim ctx u (k b) j) : Sim ctx w (Character.compare ctx c h k) j := by
  obtain ⟨a,b,d,ca,cb,cd,he⟩ := standard_ok hs ha
  apply compare_ok hw hf hx hy
  intro u i l g hi hl
  have hσ := slots_closed hx.closed hy.closed ht (z := .stuck) (fun _ _ => rfl) ca cb cd
  have r := eqTest_ok hσ hc hi hl
  apply next _ _ g
  have h := Gives.unapp (Gives.unapp (Gives.unapp (Gives.unapp r)))
  simp only [he] at h
  exact h

theorem beq_ok (hw : w.ctx = ctx) (hf : fieldsOK ctx) (h : checkBEq ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``BEq.beq 1) ts)) :
    Sim ctx w (Character.beq ctx fallback cs) (call ctx (.const ``BEq.beq 1) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨f, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact slow
  simp only [Character.beq]
  split <;> try exact slow
  exact beq_call hw hf h a.closed f (by assumption) x y fun _ _ _ hb => .done (.ctor .nil) hb

end Lean.Kernel.Nbe.Soundness.CharacterProof
