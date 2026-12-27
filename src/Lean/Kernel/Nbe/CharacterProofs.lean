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
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.CursorProofs
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.Character

/-! Soundness of character operations. -/

namespace Lean.Kernel.Nbe.Soundness.CharacterProof
open Machine Derive Machine.Character NumericProof

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a b d x y t : Spec.Term} {c f : Closure} {n : Nat} {s : Name} {arity : Nat} {j : Job}
  {σ : Nat → Spec.Term} {p q : Pattern} {fallback : Args → Action}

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

namespace Prefix
open Character.Prefix Derive.Equal EqualProof

theorem loop_ok {cont : Bool → Action} {l r : Closure} (hw : w.ctx = ctx) (hf : fieldsOK ctx) (hc : checkBEq ctx)
    (literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (inv : Prefix.step ctx p (p.replace update)) (fp : EqualProof.Fresh p)
    (ht : Closed a) (hi : Related w f b) (ha : Character.accepts f)
    (hl : Related w l t) (hr : Related w r d)
    (first : Prefix.step ctx q (p.replace update)) (fq : EqualProof.Fresh q) (n : Nat)
    (next : ∀ u bit, Ext w u → Bit ctx (fill (slots a b t d .stuck) q) bit →
      Sim ctx u (cont bit) j) : Sim ctx w (Prefix.loop ctx cont n l r) j := by
  induction n generalizing w l r t d q with
  | zero => exact .stuck
  | succ n ih =>
    rw [Prefix.loop]
    simp only [Prefix.step, Bool.and_eq_true, decide_eq_true_eq] at first
    obtain ⟨⟨⟨hn, hcn⟩, hne⟩, heq⟩ := first
    refine sim_forceList literal hl ?_
    intro u v z g hv hleft
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have hs := slots_closed ht hi.closed hl.closed hr.closed
        (xs := .stuck) (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      refine next _ true g (run_ok hs ?_ hn ⟨0,fun _ _ => rfl⟩)
      intro z hz
      cases List.mem_singleton.mp hz
      exact ⟨_,hleft,fun _ => rfl⟩
    rename_i h; cases h
    cases fields with | @cons _ x _ _ hx fields =>
    cases fields with | @cons _ z _ _ hz fields =>
    cases fields
    refine sim_forceList literal (hr.ext g) ?_
    intro u' v' d' g' hv' hright
    cases hv' <;> try exact .stuck
    rename_i fields'
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields'
      have hs := slots_closed ht hi.closed hl.closed hr.closed
        (x := .stuck) hx.closed (fun _ _ => rfl) hz.closed
      unfold Bit at next
      rw [← fq a b t d x .stuck z .stuck] at next
      refine next _ false (g.trans g') (run_ok hs ?_ hcn ⟨0,fun _ _ => rfl⟩)
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨_,hleft,fun _ => rfl⟩
      · exact ⟨_,hright,fun _ => rfl⟩
    rename_i h; cases h
    cases fields' with | @cons _ y _ _ hy fields' =>
    cases fields' with | @cons _ k _ _ hk fields' =>
    cases fields'
    have hs := slots_closed ht hi.closed hl.closed hr.closed hx.closed hy.closed hz.closed k hk.closed
    have gg := g.trans g'
    unfold Bit at next
    rw [← fq a b t d x y z k] at next
    apply beq_call (gg.1.symm.trans hw) hf hc ht (hi.ext gg) ha (hx.ext g') hy
    intro w' bit e hbit
    have hcase : holds ctx (slots a b t d x y z k) (both bit) := by
      intro m hm
      simp [both] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨_,hleft,fun _ => rfl⟩
      · exact ⟨_,hright,fun _ => rfl⟩
      · exact ⟨_,hbit,fun _ => by cases bit <;> rfl⟩
    cases bit
    · exact next _ false (gg.trans e) (run_ok hs hcase hne ⟨0,fun _ _ => rfl⟩)
    · refine ih ((gg.trans e).1.symm.trans hw) (hi.ext (gg.trans e))
        (hz.ext (g'.trans e)) (hk.ext e) inv fp ?_
      intro u bit h hb
      apply next _ _ ((gg.trans e).trans h)
      apply run_ok hs hcase heq
      rw [job, EqualProof.tail]
      exact hb

theorem runPrefix {l r : Closure} {cont : Bool → Action} (hw : w.ctx = ctx) (hf : fieldsOK ctx)
    (h : checkBEq ctx) (hc : Prefix.check ctx) (ht : Closed a) (hi : Related w f b)
    (ha : Character.accepts f) (hl : Related w l t) (hr : Related w r d)
    (next : ∀ u bit, Ext w u →
      Gives (call ctx (.const ``List.isPrefixOf 1) [a,b,t,d]) (.ctor (DecideList.boolName bit) []) →
      Sim ctx u (cont bit) j) : Sim ctx w (Prefix.loop ctx cont 10000000 l r) j := by
  unfold Prefix.check at hc
  split at hc <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  refine loop_ok (q := Prefix.input) hw hf h hc.2 hc.1.2 (EqualProof.fresh _) ht hi ha
    hl hr hc.1.1 (by intro _ _ _ _ _ _ _ _; rfl) _ ?_
  exact fun _ bit g hv => next _ bit g hv.unapp.unapp.unapp.unapp

theorem start (hw : w.ctx = ctx) (hf : fieldsOK ctx) (h : checkBEq ctx) (hc : Prefix.check ctx)
    (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``List.isPrefixOf 1) ts)) :
    Sim ctx w (Prefix.apply ctx fallback cs) (call ctx (.const ``List.isPrefixOf 1) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨f, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact slow
  simp only [Prefix.apply]
  split <;> try exact slow
  exact runPrefix hw hf h hc a.closed f (by assumption) x y fun _ _ _ hv => .done (.ctor .nil) hv

end Prefix

namespace Predicate
open Character.Predicate

variable {g : Nat → Bool} {i : Nat}

theorem arg_ok {a : Nat → Nat} (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (value (σ 0)) i)
    (h : arg ctx p = some a) : Computes ctx (fill σ p) (a i) := by
  unfold arg at h
  split at h
  · cases h; exact const_num hs (by assumption)
  · split at h <;> try contradiction
    rename_i e he eq
    subst e
    cases h
    exact run_ok hs (by simp [holds]) he hx
  contradiction

theorem cmp_ok (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (value (σ 0)) i)
    (h : Predicate.cmp ctx s p q = some g) :
    Gives (job ctx σ (.op s [p,q])) (.ctor (DecideList.boolName (g i)) []) := by
  rw [Character.Predicate.cmp, obind] at h
  obtain ⟨l,hl,h⟩ := h
  rw [obind] at h
  obtain ⟨r,hr,h⟩ := h
  have ha := arg_ok hs hx hl
  have hb := arg_ok hs hx hr
  split at h
  · rename_i e
    obtain rfl := beq_iff_eq.mp e
    cases h
    exact le ha hb
  split at h <;> try contradiction
  rename_i e
  obtain rfl := beq_iff_eq.mp e
  cases h
  obtain ⟨il,hl⟩ := ha
  obtain ⟨ir,hr⟩ := hb
  simp only [job, List.map_cons, List.map_nil]
  apply Gives.step
  refine ⟨max il ir, fun m hm => ?_⟩
  simp only [call] at hl hr
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hl m (by omega), hr m (by omega),
    Spec.bool, DecideList.boolName, bind, Option.bind]

theorem derive_ok (hs : ∀ i, Closed (σ i)) (hx : Computes ctx (value (σ 0)) i)
    {k : Nat} {cs : Case} (hc : holds ctx σ cs) (h : derive ctx p k cs = some g) :
    Bit ctx (fill σ p) (g i) := by
  induction k generalizing cs g with
  | zero => contradiction
  | succ k ih =>
    rw [derive] at h
    split at h <;> try contradiction
    · cases h; exact run_ok hs hc (by assumption) ⟨0,fun _ _ => rfl⟩
    · cases h; exact run_ok hs hc (by assumption) ⟨0,fun _ _ => rfl⟩
    · exact run_ok hs hc (by assumption) (cmp_ok hs hx h)
    rename_i s a b _
    simp only [obind] at h
    obtain ⟨f,hf,yes,hy,no,hn,he⟩ := h
    cases he
    have ht := cmp_ok hs hx hf
    have hh : holds ctx σ (Character.Predicate.branch cs s a b (f i)) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_,ht,fun _ => rfl⟩
      exact hc u hu
    dsimp only
    cases eq : f i
    · rw [eq] at hh
      exact ih hh hn
    · rw [eq] at hh
      exact ih hh hy

theorem sim (hw : w.ctx = ctx) (hf : fieldsOK ctx)
    (h : derive ctx (.app (.const s arity) (.hole 0)) 5 [] = some g) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s arity) ts)) :
    Sim ctx w (Character.Predicate.apply ctx g fallback cs) (call ctx (.const s arity) ts) := by
  rcases ha with _ | ⟨x, _ | _⟩ <;> try exact slow
  simp only [Character.Predicate.apply]
  apply read_ok hw hf x
  intro u n e hn
  have r := derive_ok (σ := fun _ => _) (fun _ => x.closed) hn (by simp [holds]) h
  exact .done (.ctor .nil) r.unapp

end Predicate

namespace BooleanProof
open Character.Boolean

theorem guard_ok {u : Closure} (h : Related w c t) (ha : guard? c = some u) :
    ∃ x, Related w u x ∧ t = .app (.app (.const ``instDecidableEqBool 0) x) (.const ``Bool.true 0) := by
  unfold guard? at ha
  split at ha <;> try contradiction
  all_goals
    cases ha
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk hc (by assumption)
    exact ⟨_,hl.close _,rfl⟩

theorem forward_ok (hc : run ctx.env ctx.maxBytes [] Boolean.test = some (.call 0 []))
    (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``Decidable.decide 0) ts)) :
    Sim ctx w (forward fallback cs) (call ctx (.const ``Decidable.decide 0) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> try exact slow
  simp only [forward]
  split <;> try exact slow
  obtain ⟨_,hx,rfl⟩ := guard_ok v (by assumption)
  have hs := slots_closed hx.closed a.closed a.closed a.closed a.closed
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
  apply (Sim.applyClosure (ctx := ctx) hx .nil).map
  intro b g
  exact (run_ok hs (by simp [holds]) hc (v := b) g).unapp.unapp

theorem force_ok {k : Bool → Action} (h : Related w c a)
    (next : ∀ u b, Ext w u → Bit ctx a b → Sim ctx u (k b) j) : Sim ctx w (Boolean.force c k) j := by
  refine .force h ?_
  intro u v z g hv hz
  cases hv <;> try exact .stuck
  rename_i h
  split <;> try exact .stuck
  · rename_i e; cases e; cases h; exact next u true g hz
  · rename_i e; cases e; cases h; exact next u false g hz

theorem given_ok {b : Bool} (h : Bit ctx (σ 0) b) : holds ctx σ (given b) := by
  intro u hu
  simp [given] at hu
  cases hu
  exact ⟨_,h,fun _ => rfl⟩

theorem testGuard_ok {k : Bool → Action} (hw : w.ctx = ctx) (h : Related w c a)
    (next : ∀ u b, Ext w u → Bit ctx a b → Sim ctx u (k b) j) :
    Sim ctx w (testGuard ctx (Thunk.mk fun _ => checkPrefix ctx) c k) j := by
  unfold testGuard
  split <;> try exact force_ok h next
  rename_i _ ty inst l r ls
  split <;> try exact force_ok h next
  rename_i he
  change (checkPrefix ctx && standard inst) = true at he
  simp only [checkPrefix,Bool.and_eq_true] at he
  obtain ⟨⟨⟨hf,hb⟩,hp⟩,hi⟩ := he
  cases h
  rename_i hc hs
  have hl := Locals.mk hc hs
  have ha := Related.expr (e := inst) hc hs
  refine Prefix.runPrefix hw hf hb hp (read_closed ty _ hc) ha hi (hl.close l) (hl.close r) ?_
  intro u b e hv
  apply next _ _ e
  simp only [Spec.read, Bit]
  exact Gives.step (Gives.step (Gives.step (Gives.step hv)))

theorem choose_ok (hw : w.ctx = ctx) (hc : checkSelect ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``ite 1) ts)) :
    Sim ctx w (choose ctx (Thunk.mk fun _ => checkPrefix ctx) fallback cs) (call ctx (.const ``ite 1) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨p, _ | ⟨v, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩⟩ <;> try exact slow
  simp only [choose]
  split <;> try exact slow
  obtain ⟨_,hx,rfl⟩ := guard_ok v (by assumption)
  have hs := slots_closed hx.closed a.closed p.closed x.closed y.closed
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
  simp only [checkSelect,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply testGuard_ok hw hx
  intro u b e hb
  cases b
  · apply (Sim.applyClosure (ctx := ctx) (y.ext e) .nil).map
    intro v h
    exact (run_ok hs (given_ok hb) hc.2 (v := v) h).unapp.unapp.unapp.unapp.unapp
  · apply (Sim.applyClosure (ctx := ctx) (x.ext e) .nil).map
    intro v h
    exact (run_ok hs (given_ok hb) hc.1 (v := v) h).unapp.unapp.unapp.unapp.unapp

theorem short_ok {b : Bool} (hc : Boolean.check ctx s b) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s 0) ts)) :
    Sim ctx w (short b fallback cs) (call ctx (.const s 0) ts) := by
  rcases ha with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try exact slow
  have hs := slots_closed x.closed y.closed x.closed x.closed x.closed
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
  simp only [Boolean.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  simp only [short]
  apply force_ok x
  intro u v e hv
  split
  · rename_i h
    obtain rfl := beq_iff_eq.mp h
    have g := run_ok hs (given_ok hv) hc.1 (v := .ctor (DecideList.boolName _) []) ⟨0,fun _ _ => rfl⟩
    exact .done (.ctor .nil) g.unapp.unapp
  · rename_i h
    have ht : v = !b := by cases b <;> cases v <;> simp_all only [Bool.not_true, Bool.not_false] <;> first | contradiction | rfl
    subst v
    apply (Sim.applyClosure (ctx := ctx) (y.ext e) .nil).map
    intro v h
    exact (run_ok hs (given_ok hv) hc.2 (v := v) h).unapp.unapp

theorem guardedExpr_ok {e : Expr} {ls : Array Closure} {k : Number → Action}
    {slow : Unit → Action} (hw : w.ctx = ctx) (hc : checkSelect ctx)
    (hl : Locals w ls σ) (fall : Sim ctx w (slow ()) j)
    (next : ∀ u (n : Number), Ext w u → Computes ctx (Spec.read e 0 σ) n.val → Sim ctx u (k n) j) :
    Sim ctx w (guardedExpr ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => checkPrefix ctx) e ls slow k) j := by
  unfold guardedExpr
  split <;> try exact fall
  rename_i _ ty p e x y
  have hs := slots_closed (hl.close e).closed (hl.close ty).closed (hl.close p).closed
    (hl.close x).closed (hl.close y).closed (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [checkSelect,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply testGuard_ok hw (hl.close e)
  intro u b g hb
  apply Sim.operand ((hl.close _).ext g)
  intro z n h hn
  apply next _ _ (g.trans h)
  cases b
  · exact run_ok hs (given_ok hb) hc.2 (v := .nat n.val) hn
  · exact run_ok hs (given_ok hb) hc.1 (v := .nat n.val) hn

theorem guardedNumber_ok {k : Number → Action} (hw : w.ctx = ctx) (hc : checkSelect ctx)
    (h : Related w c a)
    (next : ∀ u (n : Number), Ext w u → Computes ctx a n.val → Sim ctx u (k n) j) :
    Sim ctx w (guardedNumber ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => checkPrefix ctx) c k) j := by
  have fall := Sim.operand h next
  unfold guardedNumber
  split <;> try exact fall
  all_goals
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hh := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    exact guardedExpr_ok hw hc (Locals.mk hh (by assumption)) fall next

end BooleanProof

theorem maximum_ok (hw : w.ctx = ctx) (hc : Boolean.checkSelect ctx) (h : Maximum.check ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``Max.max 1) ts)) :
    Sim ctx w (Maximum.apply ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => Boolean.checkPrefix ctx) fallback cs) (call ctx (.const ``Max.max 1) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨f, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact slow
  rename_i _ ta _ _ _ tx _ ty
  simp only [Maximum.apply]
  split <;> try exact slow
  obtain rfl := baseInstance_eq f (by assumption)
  simp only [Maximum.check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs := slots_closed a.closed x.closed y.closed x.closed x.closed
    (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
  apply Sim.operand x
  intro u m g hx
  apply BooleanProof.guardedNumber_ok (g.1.symm.trans hw) hc (y.ext g)
  intro z n e hy
  have hh : holds ctx (slots ta tx ty tx tx) (Maximum.test (m.val ≤ n.val)) := by
    intro w hw
    simp [Maximum.test] at hw
    cases hw
    exact ⟨_,le hx hy,fun _ => rfl⟩
  split
  · rename_i hle
    rw [decide_eq_true hle] at hh
    exact .done .nat (run_ok hs hh h.1 (v := .nat n.val) hy).unapp.unapp.unapp.unapp
  · rename_i hle
    rw [decide_eq_false hle] at hh
    exact .done .nat (run_ok hs hh h.2 (v := .nat m.val) hx).unapp.unapp.unapp.unapp

theorem byteLiteral_ok (h : ByteData.byte ctx ByteLiteral.input 3) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``UInt8.toNat 0) ts)) :
    Sim ctx w (ByteLiteral.apply fallback cs) (call ctx (.const ``UInt8.toNat 0) ts) := by
  rcases ha with _ | ⟨v, _ | _⟩ <;> try exact slow
  all_goals unfold ByteLiteral.apply; split <;> try exact slow
  all_goals
    rename_i _ a b n _ e
    cases e
  all_goals
    cases v
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have ca := read_closed a _ hc
    have cb := read_closed b _ hc
    have ht : Closed (.lit (.natVal n)) := fun _ _ => rfl
    have hs := slots_closed ca cb ht ht ht ht ht
    have g := byte_ok hs (n := n) (.step ⟨0,fun _ _ => rfl⟩) h
    exact .done .nat g.unapp

namespace ByteLiteralProof
open Character.ByteLiteral

theorem num_ok (h : Related w c a) (ha : num? c = some n) :
    ∃ x y, Closed x ∧ Closed y ∧ a = .app (.app (.app (.const ``OfNat.ofNat 1) x) y)
      (.app (.const ``UInt8.instOfNat 0) (.lit (.natVal n))) := by
  unfold num? at ha
  split at ha <;> try contradiction
  all_goals
    rename_i _ x y _ _
    cases ha
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    exact ⟨_,_,read_closed x _ hc,read_closed y _ hc,rfl⟩

theorem less_ok (hw : w.ctx = ctx) (h : checkLt ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``UInt8.decLt 0) ts)) :
    Sim ctx w (less fallback cs) (call ctx (.const ``UInt8.decLt 0) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try exact slow
  simp only [less]
  split <;> try exact slow
  rename_i i k hi hk
  obtain ⟨x,y,hx,hy,rfl⟩ := num_ok a hi
  obtain ⟨v,u,hv,hu,rfl⟩ := num_ok b hk
  have ci : Closed (.lit (.natVal i)) := fun _ _ => rfl
  have ck : Closed (.lit (.natVal k)) := fun _ _ => rfl
  have hs := slots_closed hx hy ci hv hu ck ck
  simp only [checkLt, Id.run, pure] at h
  split at h <;> try contradiction
  rename_i e pf hg
  split at h <;> try contradiction
  rename_i l r hb
  split at h <;> try contradiction
  rename_i x hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ce,cp⟩,h1⟩,h2⟩,lim⟩ := h
  have left := NumericProof.byte_ok hs (n := i) (.step ⟨0,fun _ _ => rfl⟩) h1
  have right := NumericProof.byte_ok hs (n := k) (.step ⟨0,fun _ _ => rfl⟩) h2
  have size := Number.numBytes_mono (show i % 256 + 1 ≤ 256 from Nat.mod_lt _ (by decide))
  have g : Computes ctx (fill _ l) (i % 256 + 1) :=
    run_ok hs (by simp [holds]) hl (inc_ok left (Nat.le_trans size lim))
  have he := run_ok hs (by simp [holds]) hb (le g right)
  have hc := run_ok hs (by simp [holds]) hg ⟨0,fun _ _ => rfl⟩
  exact decision_ok hw (fill_closed hs ce) (fill_closed hs cp) he hc.unapp.unapp

end ByteLiteralProof

theorem direct_ok (hw : w.ctx = ctx) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const ``Decidable.decide 0) ts)) :
    Sim ctx w (Character.direct ctx (Thunk.mk fun _ => checkDecision ctx) fallback cs)
      (call ctx (.const ``Decidable.decide 0) ts) := by
  rcases ha with _ | ⟨a, _ | ⟨v, _ | _⟩⟩ <;> try exact slow
  all_goals unfold Character.direct; split <;> try exact slow
  all_goals
    rename_i x y ls e
    cases e
  all_goals
    split <;> try exact slow
    rename_i hc
    change checkDecision ctx = true at hc
    simp only [checkDecision,Bool.and_eq_true] at hc
    cases v
    try cases ‹Related _ (.mk ..) _›
    have hh := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk hh (by assumption)
    have hx := hl.close x
    have hy := hl.close y
    have hs := slots_closed hx.closed hy.closed a.closed a.closed a.closed
      (x := .stuck) (t := .stuck) (by intro _ _; rfl) (by intro _ _; rfl)
    apply compare_ok hw hc.1 hx hy
    intro u i l g hi hj
    exact .done (.ctor .nil) (eqTest_ok hs hc.2 hi hj).unapp.unapp

namespace MaximumProof
open Character.Maximum

variable {plan : Plan} {fn z xs : Spec.Term} {arg : Closure}

def rhs (ty : Expr) (e : Expr) (u : Level) : Expr :=
  .app (.app (.app (.app (.const ``Max.max [u]) ty) (.const ``Nat.instMax [])) (.bvar 1)) e

def Matches (w : World) (plan : Plan) (fn : Spec.Term) :=
  ∃ σ ty u, Locals w plan.locals σ ∧ fn = .lam (.lam (Spec.read (rhs ty plan.body u) 2 σ))

theorem plan_ok (h : Related w f fn) (hp : plan? f = some plan) : Matches w plan fn := by
  unfold plan? at hp
  split at hp <;> try contradiction
  all_goals
    rename_i _ _ _ _ u ty _ _ _ _
    cases hp
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    exact ⟨_,ty,u,⟨hc,by assumption⟩,rfl⟩

theorem Matches.ext {u : World} (h : Matches w plan fn) (g : Ext w u) : Matches u plan fn := by
  obtain ⟨σ,ty,l,hl,rfl⟩ := h
  exact ⟨σ,ty,l,hl.ext g,rfl⟩

theorem max_val (h : Maximum.check ctx) {i j : Nat}
    (ht : Closed t) (ha : Closed a) (hb : Closed b) (hi : Computes ctx a i) (hj : Computes ctx b j) :
    Computes ctx (.app (.app (.app (.app (.const ``Max.max 1) t) (.const ``Nat.instMax 0)) a) b)
      (if i ≤ j then j else i) := by
  simp only [Maximum.check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs := slots_closed ht ha hb ha ha (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
  have hc : holds ctx (slots t a b a a) (Maximum.test (i ≤ j)) := by
    intro w hw
    simp [Maximum.test] at hw
    cases hw
    exact ⟨_,le hi hj,fun _ => rfl⟩
  split
  · rename_i hle
    rw [decide_eq_true hle] at hc
    exact run_ok hs hc h.1 (v := .nat j) hj
  · rename_i hle
    rw [decide_eq_false hle] at hc
    exact run_ok hs hc h.2 (v := .nat i) hi

theorem step {m : Number} {k : Number → Action}
    (hw : w.ctx = ctx) (hc : Maximum.check ctx) (hb : Boolean.checkSelect ctx) (hp : Matches w plan fn)
    (hz : Closed z) (hm : Computes ctx z m.val) (hx : Related w c x)
    (next : ∀ u (n : Number), Ext w u → Computes ctx (.app (.app fn z) x) n.val → Sim ctx u (k n) j) :
    Sim ctx w (Boolean.guardedNumber ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => Boolean.checkPrefix ctx)
      (.mk plan.body ((plan.locals.push (.known m)).push c))
        (fun v => k (if m.val ≤ v.val then v else m))) j := by
  obtain ⟨σ,ty,u,hl,rfl⟩ := hp
  have hz' : Related w (.known m) z := .known hz (hw.symm ▸ hm)
  have hl' := hl.push hz'
  have hl'' := hl'.push hx
  apply BooleanProof.guardedNumber_ok hw hb (.expr hl''.closed hl''.bound)
  intro w' n e hv
  apply next _ _ e
  apply Gives.step
  apply Gives.step
  apply Gives.step
  change Gives (call ctx (.lam (Spec.subst (Spec.read (rhs ty plan.body u) 2 σ) z 1)) [x]) _
  rw [read_push _ _ hl.closed]
  apply Gives.step
  change Gives (call ctx (Spec.subst (Spec.read _ 1 _) x 0) []) _
  rw [read_push _ _ hl'.closed, apply_ite Number.val]
  exact max_val hc (read_closed ty _ hl''.closed) hz (read_closed plan.body _ hl''.closed) hm hv
theorem fold_ok {m : Number} (hw : w.ctx = ctx) (hc : Maximum.check ctx) (hb : Boolean.checkSelect ctx)
    (hp : Matches w plan fn) (spec : LoopSpec ctx .foldl p)
    (ha : Closed a) (ht : Closed b) (hf : Closed fn) (hz : Closed z) (hm : Computes ctx z m.val)
    (hx : Related w arg xs)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.call 3 []))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.jump (tailPattern .foldl p)))
    (fresh : ∀ x t, fill (slots a b fn z xs x t) q = fill (slots a b fn z xs) q)
    (n : Nat) :
    Sim ctx w (fold ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => Boolean.checkPrefix ctx) plan n m arg)
      (call ctx (fill (slots a b fn z xs) q) []) := by
  induction n generalizing w m arg xs z q with
  | zero => exact .stuck
  | succ n ih =>
    rw [fold]
    refine sim_forceList spec.literal hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have hh := slots_closed ha ht hf hz hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      refine .done .nat (run_ok hh ?_ hn hm)
      intro u hu
      cases List.mem_singleton.mp hu
      exact ⟨_,he,fun _ => rfl⟩
    rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht' fields =>
    cases fields
    have cs := slots_closed ha ht hf hz hx.closed hh.closed ht'.closed
    have hl : holds ctx (slots a b fn z xs x t) [Loop.consInput] := by
      intro u hu
      cases List.mem_singleton.mp hu
      exact ⟨_,he,fun _ => rfl⟩
    rw [← fresh x t]
    apply Sim.map _ (fun _ => run_ok cs hl hs)
    rw [job, tailPattern_eq spec]
    rename_i tail
    refine step (m := m) (k := fun r => fold ctx (checkedNatLiteral ctx) (Thunk.mk fun _ => Boolean.checkPrefix ctx) plan n r tail) (g.1.symm.trans hw) hc hb (hp.ext g) hz hm hh ?_
    intro w' n' e hg
    have ge := g.trans e
    have cl : Closed (.app (.app fn z) x) := by
      intro c i
      simp only [Spec.subst, hf c i, hz c i, hh.closed c i]
    exact ih (m := n') (z := .app (.app fn z) x) (q := p) (ge.1.symm.trans hw) (hp.ext ge) cl hg (ht'.ext e) spec.nil spec.cons
      (fun x t => spec.fresh _ _ _ _ _ x t .stuck)

theorem start_ok {op : Loop} (hw : w.ctx = ctx)
    (hd : Loop.detect? ctx.env ctx.maxBytes s arity = some op) (ha : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s arity) ts)) :
    Sim ctx w (Maximum.start ctx (checks ctx) op fallback cs) (call ctx (.const s arity) ts) := by
  unfold Maximum.start
  split <;> try exact slow
  rename_i a b f z xs
  cases ha with | cons a ha =>
  cases ha with | cons b ha =>
  cases ha with | cons f ha =>
  cases ha with | cons z ha =>
  cases ha with | cons xs ha =>
  cases ha
  split <;> try exact slow
  rename_i plan hp
  split <;> try exact slow
  rename_i he
  change (Maximum.check ctx && Boolean.checkSelect ctx) = true at he
  simp only [Bool.and_eq_true] at he
  obtain ⟨hf,p,spec,hn,hs,_⟩ := detect_ok hd
  have hn' : s = ``List.foldl ∧ arity = 2 := by
    unfold Loop.find? at hf
    split at hf <;> first | contradiction | exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := hn'
  apply Sim.operand z
  intro u m g hm
  apply (fold_ok (q := Loop.start .foldl) (g.1.symm.trans hw) he.1 he.2 ((plan_ok f hp).ext g)
    spec a.closed b.closed f.closed z.closed hm (xs.ext g) hn hs (fun _ _ => rfl) 10000000).map
  exact fun _ h => h.unapp.unapp.unapp.unapp.unapp

end MaximumProof

theorem sim {op : Shortcut} (hw : w.ctx = ctx) (ha : ArgsRel w cs ts)
    (h : Character.compile? ctx s arity = some op)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s arity) ts)) :
    Sim ctx w (op fallback cs) (call ctx (.const s arity) ts) := by
  unfold Character.compile? at h
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := e
    cases h
    exact ofNat_ok hw hc ha slow
  have fall := slow w (.refl w)
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl,rfl⟩,hf⟩,hc⟩ := e
    cases h
    exact toNat_ok hw hf hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl,rfl⟩,hf⟩,hc⟩ := e
    cases h
    exact eq_ok hw hf hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl,rfl⟩,hf⟩,hc⟩ := e
    cases h
    exact beq_ok hw hf hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨⟨rfl,rfl⟩,hf⟩,hb⟩,hc⟩ := e
    cases h
    exact Prefix.start hw hf hb hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := e
    cases h
    exact BooleanProof.choose_ok hw hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,_⟩,hc⟩ := e
    cases h
    exact BooleanProof.short_ok hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl,rfl⟩,hc⟩,hb⟩ := e
    cases h
    exact maximum_ok hw hb hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := e
    cases h
    exact byteLiteral_ok hc ha fall
  split at h
  · rename_i e
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := e
    cases h
    exact ByteLiteralProof.less_ok hw hc ha fall
  split at h <;> try contradiction
  rename_i e
  rw [Option.map_eq_some_iff] at h
  obtain ⟨f,h,rfl⟩ := h
  exact Predicate.sim hw (Bool.and_eq_true_iff.mp e).2 h ha fall

end Lean.Kernel.Nbe.Soundness.CharacterProof
