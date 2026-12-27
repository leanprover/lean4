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
import all Lean.Kernel.Nbe.CharacterProofs
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Span
import all Lean.Kernel.Nbe.SpanProofs
import all Lean.Kernel.Nbe.PrefixFold
import all Lean.Kernel.Nbe.PrefixFoldProofs
import all Lean.Kernel.Nbe.Stream
import all Lean.Kernel.Nbe.StreamProofs
import all Lean.Kernel.Nbe.Materialize

/-! Soundness of operations on lists of evaluated records. -/

namespace Lean.Kernel.Nbe.Soundness.MaterializeProof
open Machine Derive NumericProof CharacterProof StreamProof Machine.Materialize

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a b f l x y t z key c r : Spec.Term} {n i : Nat} {s : Name} {j : Job}
  {arg fn h hd : Closure} {p q : Pattern} {acc : Args} {fallback : Args → Action} {slow : Unit → Action}

theorem first_ok (hf : Related w fn f) (h : Materialize.first fn)
    (hc : Materialize.check ctx) (hx : Closed x) :
    Projects ctx (.app f x) (.proj ``Prod 0 x) := by
  simp only [Materialize.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  intro v hv
  unfold Materialize.first at h
  split at h <;> try contradiction
  all_goals
    rename_i _ _ _ a b _ _
    cases hf
    try cases ‹Related _ (.mk ..) _›
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have cl := (Locals.mk (w := w) hs (by assumption)).push (related_dead (w := w) hx)
    have ca := read_closed a _ cl.closed
    have cb := read_closed b _ cl.closed
    have hσ := slots_closed ca cb hx hx hx (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)
    apply Gives.step
    apply Gives.step
    change Gives (call ctx (Spec.subst (Spec.read _ 1 _) x 0) []) _
    rw [read_push _ _ hs]
    exact run_ok hσ (by simp [holds]) hc.2 hv

theorem project_ok (hw : w.ctx = ctx) (hf : Related w fn f) (h : Materialize.first fn)
    (hc : Materialize.check ctx) (hx : Related w arg x) (hp : Materialize.project arg = some hd) :
    Related w hd (.app f x) := by
  have pr := first_ok hf h hc hx.closed
  have cl : Closed (.app f x) := by
    intro z i
    simp only [Spec.subst, hf.closed z i, hx.closed z i]
  simp only [Materialize.check,Bool.and_eq_true] at hc
  have he := hc.1
  unfold Character.fieldOK at he
  split at he <;> try contradiction
  rename_i info he'
  unfold Materialize.project at hp
  split at hp <;> try contradiction
  cases hp
  subst ctx
  cases hx with | record _ hv len each =>
  have fields := ArgsRel.ofPointwise len each
  cases fields with | @cons _ y _ _ hy fields =>
  cases hy with | record _ hb len' each' =>
  refine .record cl (pr _ ?_) len' each'
  obtain ⟨i,hi⟩ := hv
  obtain ⟨l,hl⟩ := hb
  apply Gives.step
  refine ⟨max i l, fun m hm => ?_⟩
  simp only [call] at hi hl
  simp [Spec.step, hi m (by omega), Spec.project, he', he, guard, hl m (by omega), bind, Option.bind]

theorem view_ok {initial : Bool} {k : Value → Action} (hw : w.ctx = ctx) (hx : Related w arg x)
    (fall : Sim ctx w (slow ()) j)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx x []) b → Sim ctx u (k v) j) :
    Sim ctx w (view arg initial slow k) j := by
  unfold view
  split
  · cases hx with | nil _ hg => exact next _ _ _ (.refl _) (.ctor .nil) (hw ▸ hg)
  · cases hx with | cell _ hg hh ht =>
      exact next _ _ _ (.refl _) (.ctor (.cons hh (.cons ht .nil))) (hw ▸ hg)
  split
  · exact .force hx next
  exact fall

theorem map_ok (hw : w.ctx = ctx) (hf : Related w fn f) (h : Materialize.first fn)
    (hc : Materialize.check ctx) (spec : LoopSpec ctx .map p)
    (ha : Closed a) (hb : Closed b) (hx : Related w arg l)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.ctor ``List.nil []))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.ctor ``List.cons
      [.app (.hole 2) (.hole 5),tailPattern .map p]))
    (fresh : ∀ x t, fill (slots a b f f l x t) q = fill (slots a b f f l) q)
    (fall : ∀ u, Ext w u → Sim ctx u (slow ()) j)
    (restore : Restore ctx w j acc (fill (slots a b f f l) q)) (fuel : Nat) (initial : Bool) :
    Sim ctx w (Materialize.map slow fuel initial arg acc) j := by
  induction fuel generalizing w q arg l acc initial with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [Materialize.map]
    split
    · apply Sim.delay .stuck
      intro i hv
      have g := Ext.add hv .stuck
      exact ih (g.1.symm.trans hw) (hf.ext g) (hx.ext g) hn hs fresh (fun _ e => fall _ (g.trans e))
        (restore.ext g) _
    refine view_ok hw hx (fall _ (.refl _)) ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      apply restore _ .nil g
      intro t ct ht
      refine .nil ct ?_
      rw [g.1.symm.trans hw] at ht ⊢
      have cs := slots_closed ha hb hf.closed hf.closed hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      refine ht _ (run_ok cs ?_ hn ⟨0,fun _ _ => rfl⟩)
      intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,he,fun _ => rfl⟩
    rename_i eq; cases eq
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    split <;> try exact fall _ g
    rename_i y hy
    have hu := g.1.symm.trans hw
    have hp := project_ok hu (hf.ext g) h hc hh hy
    refine ih hu (hf.ext g) ht spec.nil spec.cons (fun _ _ => spec.fresh ..)
      (fun _ e => fall _ (g.trans e)) ?_ _
    intro u' c e hc'
    apply restore _ (.cell y c) (g.trans e)
    intro z cz hz
    have cs := slots_closed ha hb hf.closed hf.closed hx.closed hh.closed ht.closed
    have ct := fill_closed (slots_closed ha hb hf.closed hf.closed ht.closed (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)) spec.closed
    refine .cell cz (hz _ ?_) (hp.ext e) (hc' _ ct (fun _ h => h))
    rw [← fresh x t,(g.trans e).1.symm.trans hw]
    refine run_ok cs ?_ hs ?_
    · intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,he,fun _ => rfl⟩
    simp only [job,List.map_cons,List.map_nil,tailPattern_eq spec]
    exact ⟨0,fun _ _ => rfl⟩

theorem take_ok (hw : w.ctx = ctx) (spec : LoopSpec ctx .take p)
    (ha : Closed a) (hf : Closed f) (hg : Computes ctx f n) (hfit : numBytes n ≤ ctx.maxBytes)
    (hx : Related w arg l)
    (hn : run ctx.env ctx.maxBytes Loop.take.nilCase q = some (.ctor ``List.nil []))
    (hs : run ctx.env ctx.maxBytes Loop.take.consCase q = some (.ctor ``List.cons
      [.hole 5,tailPattern .take p]))
    (hz : run ctx.env ctx.maxBytes Loop.zeroCase q = some (.ctor ``List.nil []))
    (fresh : ∀ x t y, fill (slots a a f a l x t y) q = fill (slots a a f a l) q)
    (fall : ∀ u, Ext w u → Sim ctx u (slow ()) j)
    (restore : Restore ctx w j acc (fill (slots a a f a l) q)) (initial : Bool) :
    Sim ctx w (Materialize.take slow n initial arg acc) j := by
  induction n generalizing w q arg l f acc initial with
  | zero =>
    rw [Materialize.take]
    apply restore _ .nil (.refl _)
    intro t ct ht
    refine .nil ct ?_
    rw [hw] at ht ⊢
    have cs := slots_closed ha ha hf ha hx.closed (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine ht _ (run_ok cs ?_ hz ⟨0,fun _ _ => rfl⟩)
    intro d hd
    simp [Loop.zeroCase] at hd
    rcases hd with rfl | rfl
    · exact ⟨_,hg,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n ih =>
    rw [Materialize.take]
    refine view_ok hw hx (fall _ (.refl _)) ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    let pred := Spec.Term.lit (.natVal n)
    have cp : Closed pred := fun _ _ => rfl
    have pos (x t : Spec.Term) : holds ctx (slots a a f a l x t pred) Loop.succCase := by
      apply succCase_holds (ctx := ctx) (σ := slots a a f a l x t pred) (n := .lit (n+1)) hg
      · exact Nat.succ_pos _
      · rw [Number.fits_eq]; exact decide_eq_true hfit
      · rw [Number.val_pred]; rfl
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      apply restore _ .nil g
      intro t ct ht
      refine .nil ct ?_
      rw [g.1.symm.trans hw] at ht ⊢
      have cs := slots_closed ha ha hf ha hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl) pred cp
      apply ht
      rw [← fresh .stuck .stuck pred]
      refine run_ok cs ?_ hn ⟨0,fun _ _ => rfl⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_,he,fun _ => rfl⟩
      · exact pos _ _ d hd
    rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    refine ih (g.1.symm.trans hw) cp (.step ⟨0,fun _ _ => rfl⟩)
      (Nat.le_trans (Number.numBytes_mono (Nat.le_succ n)) hfit)
      ht spec.nil spec.cons (spec.zero rfl) (fun _ _ _ => spec.fresh ..)
      (fun _ e => fall _ (g.trans e)) ?_ _
    intro u' c e hc
    apply restore _ (.cell _ c) (g.trans e)
    intro z cz hz
    have cs := slots_closed ha ha hf ha hx.closed hh.closed ht.closed pred cp
    have ct := fill_closed (slots_closed ha ha cp ha ht.closed (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)) spec.closed
    refine .cell cz (hz _ ?_) (hh.ext e) (hc _ ct (fun _ h => h))
    rw [← fresh x t pred,(g.trans e).1.symm.trans hw]
    refine run_ok cs ?_ hs ?_
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_,he,fun _ => rfl⟩
      · exact pos _ _ d hd
    simp only [job,List.map_cons,List.map_nil,tailPattern_eq spec]
    exact ⟨0,fun _ _ => rfl⟩


theorem start_ok {op : Loop} (hw : w.ctx = ctx)
    (hd : Loop.detect? ctx.env ctx.maxBytes s i = some op) (ha : ArgsRel w cs ts)
    (fall : ∀ u, Ext w u → Sim ctx u (fallback cs) (call ctx (.const s i) ts)) :
    Sim ctx w (Materialize.start ctx op fallback cs) (call ctx (.const s i) ts) := by
  unfold Materialize.start
  split <;> try exact fall _ (.refl _)
  case h_2 =>
    cases ha; rename_i a ha; cases ha; rename_i f ha; cases ha; rename_i x ha; cases ha
    obtain ⟨he,p,spec,hn,hs,hz,_⟩ := detect_ok hd
    have hh : s = ``List.take ∧ i = 1 := by
      unfold Loop.find? at he
      split at he <;> first | contradiction | exact ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := hh
    apply Sim.forceNat f
    intro u k g hk
    split <;> try exact fall _ g
    rename_i h
    simp only [Bool.and_eq_true,Number.fits_eq,decide_eq_true_eq] at h
    refine take_ok (g.1.symm.trans hw) spec a.closed f.closed hk h.2 (x.ext g)
      hn hs (hz rfl) (fun _ _ _ => rfl) (fun _ e => fall _ (g.trans e)) ?_ _
    intro u' c e h
    have cs := slots_closed a.closed a.closed f.closed a.closed x.closed (x := .stuck) (t := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl)
    have hc' := h _ (fill_closed (p := Loop.take.start) cs (by rfl)) (fun _ h => h)
    exact .eval hc' .nil (fun _ h => h.unapp.unapp.unapp)
  split <;> try exact fall _ (.refl _)
  rename_i h
  obtain ⟨hf,hc⟩ := Bool.and_eq_true_iff.mp h
  cases ha; rename_i a ha; cases ha; rename_i b ha; cases ha; rename_i f ha; cases ha; rename_i x ha; cases ha
  obtain ⟨he,p,spec,hn,hs,_⟩ := detect_ok hd
  have hh : s = ``List.map ∧ i = 2 := by
    unfold Loop.find? at he
    split at he <;> first | contradiction | exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := hh
  refine map_ok hw f hf hc spec a.closed b.closed x hn hs (fun _ _ => rfl) fall ?_ _ _
  intro u c e h
  have cs := slots_closed a.closed b.closed f.closed f.closed x.closed (x := .stuck) (t := .stuck)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hc' := h _ (fill_closed (p := Loop.map.start) cs (by rfl)) (fun _ h => h)
  exact .eval hc' .nil (fun _ h => h.unapp.unapp.unapp.unapp)

end Lean.Kernel.Nbe.Soundness.MaterializeProof

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

namespace FilterProof
open Machine.Filter CharacterProof

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a b f l x t : Spec.Term} {s : Name} {u : Nat} {xs fn h : Closure} {p q : Pattern}
  {fallback : Args → Action} {test e : Expr} {ls : Array Closure} {σ : Nat → Spec.Term}

def Rejects (w : World) (f : Spec.Term) (test : Expr) (ls : Array Closure) : Prop :=
  ∀ {u h x}, Ext w u → Related u h x →
    ∃ t, Related u (close test (ls.push h)) t ∧
      (Bit w.ctx t false → Gives (call w.ctx f [x]) (.ctor ``Option.none []))

theorem guard_ok (hc : Filter.check w.ctx) (hl : Locals w ls σ) (he : Filter.guard? e = some test) :
    Rejects w (.lam (Spec.read e 1 σ)) test ls := by
  intro u h x g hx
  have l := (hl.ext g).push hx
  unfold Filter.guard? at he
  split at he <;> try contradiction
  rename_i _ ty p a y _ r
  cases he
  refine ⟨_,l.close test,fun hv => ?_⟩
  apply Gives.step
  change Gives (call w.ctx (Spec.subst (Spec.read _ 1 _) x 0) []) _
  rw [read_push _ _ hl.closed]
  have hs := slots_closed (l.close test).closed (l.close ty).closed (l.close p).closed
    (l.close y).closed (l.close (.app (.const ``Option.none [.zero]) r)).closed
    (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
  have hr := slots_closed (l.close test).closed (l.close ty).closed (l.close p).closed
    (l.close y).closed (l.close r).closed (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
  simp only [Filter.check,Character.Boolean.checkSelect,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact run_ok hs (BooleanProof.given_ok hv) hc.1.2
    (run_ok hr (by simp [holds]) hc.2 ⟨0,fun _ _ => rfl⟩)

theorem plan_ok (hc : Filter.check w.ctx) (hf : Related w fn f) (he : Filter.plan? fn = some (test,ls)) :
    Rejects w f test ls := by
  unfold Filter.plan? at he
  split at he <;> try contradiction
  all_goals
    rename_i _ _ _ b _ ls'
    obtain ⟨_,ha,eh⟩ := Option.map_eq_some_iff.mp he
    cases eh
    cases hf
    try cases ‹Related _ (.mk ..) _›
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    have hl := Locals.mk (w := w) hs (by assumption)
    split at ha <;> exact fun {_ _ _} g hx => guard_ok hc hl ha g hx

theorem Rejects.ext {u : World} (h : Rejects w f test ls) (g : Ext w u) : Rejects u f test ls := by
  intro v c x e hx
  rw [← g.1]
  exact h (g.trans e) hx

theorem skip_ok (hw : w.ctx = ctx) (spec : LoopSpec ctx .filterMap p)
    (ha : Closed a) (hb : Closed b) (hf : Related w fn f) (hx : Related w xs l)
    (hr : Rejects w f test ls)
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.ctor ``List.nil []))
    (hs : run ctx.env ctx.maxBytes Loop.filterMap.consCase q =
      some (Loop.cons (tailPattern .filterMap p) .filterMap))
    (hk : run ctx.env ctx.maxBytes Loop.skipCase q = some (.jump (tailPattern .filterMap p)))
    (fresh : ∀ x t y, fill (slots a b f f l x t y) q = fill (slots a b f f l) q)
    (n : Nat) :
    Sim ctx w (Filter.skip ctx (Thunk.mk fun _ => Character.Boolean.checkPrefix ctx) fn test ls n xs)
      (call ctx (fill (slots a b f f l) q) []) := by
  induction n generalizing w xs l q with
  | zero => exact .stuck
  | succ n ih =>
    rw [Filter.skip]
    split
    · apply Sim.delay .stuck
      intro i hv
      have g := Ext.add hv .stuck
      exact ih (g.1.symm.trans hw) (hf.ext g) (hx.ext g) (fun {_ _ _} e h => hr (g.trans e) h) hn hs hk fresh
    refine readList_ok hw spec.literal hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have cs := slots_closed ha hb hf.closed hf.closed hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      refine .done (.ctor .nil) (run_ok cs ?_ hn ⟨0,fun _ _ => rfl⟩)
      intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,he,fun _ => rfl⟩
    rename_i h; cases h
    cases fields with | @cons _ x _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    obtain ⟨z,hz,hb'⟩ := hr g hh
    refine BooleanProof.testGuard_ok (g.1.symm.trans hw) hz ?_
    intro u' bit e hbit
    have gg := g.trans e
    have hu := gg.1.symm.trans hw
    split
    · exact sim_loop hu spec ha hb (hf.ext gg) (hf.ext gg) (hx.ext gg) hn hs (by simp [Loop.slice])
        (by simp [Loop.predicate]) (fun _ => hk) fresh
    rename_i h
    have cs := slots_closed ha hb hf.closed hf.closed hx.closed hh.closed ht.closed
    have hl : holds ctx (slots a b f f l x t) Loop.skipCase := by
      intro a ha
      simp [Loop.skipCase] at ha
      rcases ha with rfl | rfl
      · exact ⟨_,he,fun _ => rfl⟩
      · rw [hw] at hb'
        cases bit <;> try contradiction
        exact ⟨_,hb' hbit,fun _ => rfl⟩
    rw [← fresh x t .stuck]
    apply Sim.map _ (fun _ => run_ok cs hl hk)
    rw [job,tailPattern_eq spec]
    exact ih hu (hf.ext gg) (ht.ext e) (hr.ext gg)
      spec.nil spec.cons (spec.skip rfl) (fun _ _ _ => spec.fresh ..)

theorem start_ok {op : Loop} (hw : w.ctx = ctx)
    (hd : Loop.detect? ctx.env ctx.maxBytes s u = some op) (ha : ArgsRel w cs ts)
    (fall : Sim ctx w (fallback cs) (call ctx (.const s u) ts)) :
    Sim ctx w (Filter.compile ctx op fallback cs) (call ctx (.const s u) ts) := by
  unfold Filter.compile Filter.start
  split <;> try exact fall
  split <;> try exact fall
  rename_i a ls hp
  split <;> try exact fall
  rename_i hc
  change Filter.check ctx = true at hc
  cases ha; rename_i a ha; cases ha; rename_i b ha; cases ha; rename_i f ha; cases ha; rename_i x ha; cases ha
  obtain ⟨he,p,spec,hn,hs,_,_,hk⟩ := detect_ok hd
  have hh : s = ``List.filterMap ∧ u = 2 := by
    unfold Loop.find? at he
    split at he <;> first | contradiction | exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := hh
  apply (skip_ok hw spec a.closed b.closed f x (plan_ok (hw ▸ hc) f hp)
    hn hs (hk rfl) (fun _ _ _ => rfl) 10000000).map
  exact fun _ h => h.unapp.unapp.unapp.unapp

end FilterProof


namespace ListsProof
open Machine.Lists

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a x y z : Spec.Term} {s : Name} {u : Nat} {xs acc inst : Closure} {f q : Pattern} {fallback : Args → Action}

theorem fresh (f : Pattern) {x' t : Spec.Term} :
    fill (slots a a a z x x' t) (.app (f.replace Lists.rename) (.hole 3)) =
      fill (slots a a a z x) (.app (f.replace Lists.rename) (.hole 3)) := by
  simp only [fill,fill_replace]
  congr 1
  congr 1
  funext i
  simp only [Lists.rename,fill]
  split <;> rfl

theorem next_ok (f : Pattern) {x' t : Spec.Term} :
    fill (slots a a a z x x' t) (Lists.next (f.replace Lists.rename)) =
    fill (slots a a a (fill (slots a a a z x x' t) Lists.cons) t) (.app (f.replace Lists.rename) (.hole 3)) := by
  simp only [Lists.next,fill,fill_replace]
  congr 1
  congr 1
  funext i
  simp only [Lists.rename,fill]
  split <;> rfl

theorem reverse_ok (hw : w.ctx = ctx) (ha : Closed a) (hx : Related w xs x) (hz : Related w acc z)
    (lit : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields)
    (hc : run ctx.env ctx.maxBytes [] Lists.cons = some (.ctor ``List.cons [.hole 5,.hole 3]))
    (inv : reverseStep ctx (.app (f.replace Lists.rename) (.hole 3)) (f.replace Lists.rename))
    (first : reverseStep ctx q (f.replace Lists.rename))
    (fq : ∀ x' t, fill (slots a a a z x x' t) q = fill (slots a a a z x) q) (fuel : Nat) :
    Sim ctx w (Lists.reverse fuel xs acc) (call ctx (fill (slots a a a z x) q) []) := by
  induction fuel generalizing w x xs acc z q with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [Lists.reverse]
    split
    · apply Sim.delay .stuck
      intro i hv
      have g := Ext.add hv .stuck
      exact ih (g.1.symm.trans hw) (hx.ext g) (hz.ext g) first fq
    simp only [reverseStep,Bool.and_eq_true,decide_eq_true_eq] at first
    refine CharacterProof.readList_ok hw lit hx ?_
    intro u v d g hv he
    cases hv <;> try exact .stuck
    rename_i fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      have cs := slots_closed ha ha ha hz.closed hx.closed (x := .stuck) (t := .stuck)
        (fun _ _ => rfl) (fun _ _ => rfl)
      apply (Sim.applyClosure (ctx := ctx) (hz.ext g) .nil).map
      intro v h
      refine run_ok cs ?_ first.1 h
      intro a ha
      cases List.mem_singleton.mp ha
      exact ⟨_,he,fun _ => rfl⟩
    rename_i eq; cases eq
    cases fields with | @cons _ x' _ _ hh fields =>
    cases fields with | @cons _ t _ _ ht fields =>
    cases fields
    have cs := slots_closed ha ha ha hz.closed hx.closed hh.closed ht.closed
    have c := fill_closed (p := Lists.cons) cs (by rfl)
    have hu := g.1.symm.trans hw
    rw [← fq x' t]
    apply Sim.map _ (fun _ => run_ok cs ?_ first.2)
    · rw [job,next_ok]
      exact ih hu ht (.cell c (by rw [hu]; exact run_ok cs (by simp [holds]) hc ⟨0,fun _ _ => rfl⟩)
        hh (hz.ext g)) inv (fun _ _ => fresh _)
    intro a ha
    cases List.mem_singleton.mp ha
    exact ⟨_,he,fun _ => rfl⟩

theorem runReverse_ok (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (hc : checkReverse ctx s u)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s u) ts)) :
    Sim ctx w (runReverse fallback cs) (call ctx (.const s u) ts) := by
  unfold runReverse
  split <;> try exact slow
  cases ha; rename_i a ha; cases ha; rename_i x ha; cases ha; rename_i z ha; cases ha
  simp only [checkReverse,Id.run,pure] at hc
  split at hc <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  split at hc <;> try contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  apply (reverse_ok hw a.closed x z hc.2 hc.1.2 hc.1.1.2 hc.1.1.1 (fun _ _ => rfl) 10000000).map
  exact fun _ h => h.unapp.unapp.unapp

theorem instance_ok (h : Related w inst x) (hi : Lists.standard inst) :
    ∃ a b, Closed a ∧ Closed b ∧ x =
      .app (.app (.const ``instHAppendOfAppend 1) a) (.app (.const ``List.instAppend 1) b) := by
  unfold Lists.standard at hi
  split at hi <;> try contradiction
  all_goals
    rename_i _ _ a _ b _
    cases h
    try cases ‹Related _ (.mk ..) _›
    have hs := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    exact ⟨_,_,read_closed a _ hs,read_closed b _ hs,rfl⟩

theorem runAppend_ok (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (hc : checkAppend ctx s u)
    (slow : Sim ctx w (fallback cs) (call ctx (.const s u) ts)) :
    Sim ctx w (runAppend ctx fallback cs) (call ctx (.const s u) ts) := by
  simp only [checkAppend,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨rfl,rfl⟩,hp⟩,hd⟩ := hc
  rcases ha with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨self, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩⟩⟩ <;> try exact slow
  rw [runAppend]
  split <;> try exact slow
  obtain ⟨ty,el,ct,ce,rfl⟩ := instance_ok self (by assumption)
  have cs := slots_closed a.closed b.closed c.closed ct ce x.closed y.closed
  obtain ⟨_,p,spec,hn,hs,hz,ho,hk⟩ := detect_ok hd
  apply (sim_loop hw spec ce ce y y x hn hs hz ho hk (fun _ _ _ => rfl)).map
  intro v hv
  exact (run_ok cs (by simp [holds]) hp (v := v) hv.unapp.unapp.unapp).unapp.unapp.unapp.unapp.unapp.unapp

theorem shortcut_ok {op : Character.Shortcut} (hw : w.ctx = ctx) (ha : ArgsRel w cs ts)
    (h : Lists.shortcut? ctx s u = some op)
    (slow : ∀ u', Ext w u' → Sim ctx u' (fallback cs) (call ctx (.const s u) ts)) :
    Sim ctx w (op fallback cs) (call ctx (.const s u) ts) := by
  unfold Lists.shortcut? at h
  split at h
  · cases h; exact runAppend_ok hw ha (by assumption) (slow _ (.refl _))
  split at h
  · cases h; exact runReverse_ok hw ha (by assumption) (slow _ (.refl _))
  exact StreamProof.shortcut_ok hw ha h slow

end ListsProof

end Lean.Kernel.Nbe.Soundness
