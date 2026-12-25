/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs

/-!
Simulation of binary course-of-values recursion. Keep the reconstructed
constructor and both recursive hypotheses related to their residual terms.
-/

namespace Lean.Kernel.Nbe.Soundness.TreeProof
open Machine Derive

variable {ctx : Context} {w : World} {p q ih : Pattern} {s : TreeRec}
  {a b m f t : Spec.Term} {fn arg : Closure} {cs : Args} {ts : List Spec.Term}

theorem fresh (p : Pattern) : TreeFresh (p.replace (TreeRec.use 4)) := by
  intro a b m f t n k v l r
  rw [fill_replace, fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem child (p : Pattern) (a b m f t n k v l r : Spec.Term) (left : Bool) :
    fill (treeSlots a b m f t n k v l r) (p.replace (TreeRec.use (if left then 8 else 9))) =
    fill (treeSlots a b m f (if left then l else r)) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _+10 => cases left <;> rfl

theorem record {name : Name} (hc : Closed t) (he : Gives (call w.ctx t []) (.ctor name ts))
    (args : ArgsRel w cs ts) : Related w (.record name cs) t :=
  .record hc he args.length args.each

theorem value (hw : w.ctx = ctx) (spec : TreeSpec ctx s p ih)
    (ha : Closed a) (hb : Closed b) (hm : Closed m) (hf : Related w fn f) (ht : Related w arg t)
    (first : TreeRec.step ctx.env ctx.maxBytes s q ih) (fresh : TreeFresh q) :
    Sim ctx w (treeValue s fn arg) (call ctx (fill (treeSlots a b m f t) q) []) := by
  subst ctx
  rw [TreeRec.step, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at first
  let j := call w.ctx (fill (treeSlots a b m f t) q) []
  have done : ∀ u c d x y, Ext w u → Related u c x → Related u d y →
      Gives j (.ctor ``PProd.mk [.app (.app f x) y,y]) →
      Sim w.ctx u (bindArg (.mk listIHHead #[fn,c,d]) fun v => .done (.ctor ``PProd.mk [v,d])) j := by
    intro u c d x y g hx hy he
    have empty : Locals u #[] (fun _ => .stuck) :=
      ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
    have ls := ((empty.push (hf.ext g)).push hx).push hy
    exact .bindArg (.expr (e := listIHHead) ls.closed ls.bound) fun _ _ e h =>
      .done (.ctor (.cons h (.cons (hy.ext e) .nil))) he
  unfold treeValue treeStep
  refine .force ht ?_
  intro u v d g hv he
  cases hv <;> try exact .stuck
  rename_i name cs ts fields
  split <;> try exact .stuck
  · rename_i h; cases h; cases fields
    split <;> try exact .stuck
    rename_i h
    cases beq_iff_eq.mp h
    have hs := tree_closed ha hb hm hf.closed ht.closed
    let x := fill (treeSlots a b m f t) (TreeRec.literal s.tip)
    have hx : Gives (call w.ctx x []) (.ctor s.tip []) :=
      run_ok hs (by simp [holds]) spec.tip ⟨0,fun _ _ => rfl⟩
    refine done u _ _ x (.const ``PUnit.unit 1) g
      (record (fill_closed hs (by rfl : (TreeRec.literal s.tip).bounded 0)) (g.1 ▸ hx) .nil)
      (.term u (.const ``PUnit.unit [.zero])) ?_
    apply run_ok hs _ first.1 ⟨0,fun _ _ => rfl⟩
    intro d hd
    rw [TreeRec.empty,List.mem_singleton] at hd
    subst d
    exact ⟨_,he,fun _ => rfl⟩
  · rename_i h; cases h
    split <;> try exact .stuck
    rename_i h
    cases beq_iff_eq.mp h
    cases fields with | @cons _ n _ _ hn fields =>
    cases fields with | @cons _ k _ _ hk fields =>
    cases fields with | @cons _ v _ _ hv fields =>
    cases fields with | @cons _ l _ _ hl fields =>
    cases fields with | @cons _ r _ _ hr fields =>
    cases fields
    let σ := treeSlots a b m f t n k v l r
    have hs : ∀ i, Closed (σ i) := by
      intro i
      unfold σ treeSlots
      split <;> first | assumption | exact hf.closed | exact ht.closed | exact hn.closed |
        exact hk.closed | exact hv.closed | exact hl.closed | exact hr.closed | intro _ _; rfl
    let x := fill σ s.inner
    let y := fill σ ih
    let left := fill (treeSlots a b m f l) p
    let right := fill (treeSlots a b m f r) p
    have hx : Gives (call w.ctx x []) (.ctor s.node [n,k,v,l,r]) :=
      run_ok hs (by simp [holds]) spec.node ⟨0,fun _ _ => rfl⟩
    have hy : Gives (call w.ctx y []) (.ctor ``PProd.mk [left,right]) := by
      apply run_ok hs (by simp [holds]) spec.pair
      have hl' := child p a b m f t n k v l r true
      have hr' := child p a b m f t n k v l r false
      simp only [↓reduceIte, Bool.false_eq_true] at hl' hr'
      simp only [job, σ, List.map_cons, List.map_nil, hl', hr']
      exact ⟨0,fun _ _ => rfl⟩
    refine .delay left fun i hi => .delay right fun j hj => ?_
    have e := Ext.add hi left
    have z := Ext.add hj right
    have g' := g.trans (e.trans z)
    have hleft := Related.treeIH (e.1 ▸ (g.1 ▸ spec)) ha hb hm (hf.ext (g.trans e)) (hl.ext e)
      (k := i) (by simp [add,left])
    have hright := Related.treeIH (g'.1 ▸ spec) ha hb hm (hf.ext g') (hr.ext (e.trans z))
      (k := j) (by simp [add,right])
    refine done _ _ _ x y g'
      (record (fill_closed hs (by rfl : s.inner.bounded 0)) (g'.1 ▸ hx)
        ((ArgsRel.cons hn (.cons hk (.cons hv (.cons hl (.cons hr .nil))))).ext (e.trans z)))
      (record (fill_closed hs spec.table) (g'.1 ▸ hy) (.cons (hleft.ext z) (.cons hright .nil))) ?_
    change Gives (call _ (fill _ _) []) _
    rw [← fresh a b m f t n k v l r]
    apply run_ok hs _ first.2 ⟨0,fun _ _ => rfl⟩
    intro d hd
    rw [TreeRec.branch,List.mem_singleton] at hd
    subst d
    exact ⟨_,he,fun _ => rfl⟩

theorem start {name : Name} {arity : Nat} (hw : w.ctx = ctx)
    (hd : TreeRec.detect? ctx.env ctx.maxBytes name arity = some s)
    (args : ArgsRel w cs ts) :
    Sim ctx w (treeRec s cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  unfold TreeRec.detect? at hd
  split at hd <;> try contradiction
  rw [guarded, beq_iff_eq] at hd
  obtain ⟨rfl,hd⟩ := hd
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [guarded] at hd
  obtain ⟨hc,hd⟩ := hd
  cases hd
  simp only [TreeRec.check] at hc
  split at hc <;> try contradiction
  rename_i ih _
  split at hc <;> try contradiction
  rename_i l _ _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hp,hi⟩,hpair⟩,ht⟩,hn⟩,first⟩,body⟩ := hc
  have spec : TreeSpec ctx _ (l.replace (TreeRec.use 4)) ih :=
    ⟨hp,fresh l,hi,hpair,ht,hn,body⟩
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨m, _ | ⟨t, _ | ⟨f, _ | _⟩⟩⟩⟩⟩ <;> try exact .stuck
  apply (value hw spec a.closed b.closed m.closed f t first (fun _ _ _ _ _ _ _ _ _ _ => rfl)).map
  intro _ h
  simp only [TreeRec.start, fill] at h
  exact h.unapp.unapp.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness.TreeProof
