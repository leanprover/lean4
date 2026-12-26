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

/-!
Verification of the two-list merge loop. A suspended step keeps the exact
recursive application, including a reconstructed cons on the unconsumed side.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof

namespace MergeProof
open Derive.Merge

variable {ctx : Context} {w : World} {pairs : Bool} {p q : Pattern} {n : Nat}
  {l r x y xt yt : Closure} {xs ys a b t u v : Spec.Term}

theorem detect {name : Name} {arity : Nat}
    (hd : Merge.detect? ctx.env ctx.maxBytes name arity = some pairs) :
    arity = 0 ∧ ∃ f, MergeSpec ctx pairs f ∧ Merge.step ctx.env ctx.maxBytes pairs (entry name) f := by
  rw [Merge.detect?, guarded, beq_iff_eq] at hd
  refine ⟨hd.1,?_⟩
  have hd := hd.2
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [guarded] at hd
  have hd := hd.2
  rw [Merge.check, obind] at hd
  obtain ⟨_,_,hd⟩ := hd
  split at hd <;> try contradiction
  rw [obind] at hd
  obtain ⟨_,_,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [guarded, pure, Option.some.injEq, decide_eq_true_eq] at hd
  obtain ⟨hc,he,hs,hl,rfl⟩ := hd
  refine ⟨_,⟨hl,hc,?_,?_,hs⟩,he⟩
  · intro l r n a b t u k
    rw [fill_replace,fill_replace]
    congr 1
    funext i
    unfold Merge.rename
    split <;> rfl
  · intro l r n a b t u k v w
    rw [fill_replace,fill_replace,fill_replace]
    congr 1
    funext i
    unfold Merge.rename
    split <;> rfl

def rebuild (ty a t : Spec.Term) : Spec.Term :=
  .app (.app (.app (.const ``List.cons 1) ty) a) t

theorem cons_ok {ty : Spec.Term} (hty : Closed ty) (ha : Related w x a) (ht : Related w xt t) :
    Related w (againCons x xt) (rebuild ty a t) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := ((empty.push (related_dead hty)).push ha).push ht
  exact Related.expr (e := mkApp3 (mkConst ``List.cons [.zero]) (.bvar 2) (.bvar 1) (.bvar 0))
    ls.closed ls.bound

def projectKey (pairs : Bool) (x : Spec.Term) := if pairs then Spec.Term.proj ``Prod 0 x else x

theorem key_ok (pairs : Bool) (h : Related w x a) :
    Related w (mergeKey pairs x) (projectKey pairs a) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := empty.push h
  cases pairs
  · exact h
  · exact Related.expr (e := .proj ``Prod 0 (.bvar 0)) ls.closed ls.bound

theorem key_value {σ : Nat → Spec.Term} {i : Nat} (hc : ∀ i, Closed (σ i))
    (h : run ctx.env ctx.maxBytes [] q = some (key pairs i))
    (hg : Computes ctx (projectKey pairs (σ i)) n) :
    Computes ctx (fill σ q) n := by
  apply run_ok hc (by simp [holds]) h
  cases pairs <;> exact hg

theorem cmp_ok {σ : Nat → Spec.Term} {ka kb : Pattern} {i j : Number} (hc : ∀ i, Closed (σ i))
    (hb : holds ctx σ both)
    (hx : run ctx.env ctx.maxBytes [] ka = some (key pairs 3))
    (hy : run ctx.env ctx.maxBytes [] kb = some (key pairs 4))
    (ha : Computes ctx (projectKey pairs (σ 3)) i.val)
    (hd : Computes ctx (projectKey pairs (σ 4)) j.val) :
    holds ctx σ (Merge.cmp ka kb (i.ble j)) := by
  intro d h
  rw [Merge.cmp,List.mem_cons] at h
  rcases h with rfl | h
  · refine ⟨.ctor (if i.ble j then ``Bool.true else ``Bool.false) [],?_,fun _ => rfl⟩
    obtain ⟨l,hl⟩ := key_value hc hx ha
    obtain ⟨r,hr⟩ := key_value hc hy hd
    apply Gives.step
    refine ⟨max l r,fun k hk => ?_⟩
    simp only [call] at hl hr
    simp only [List.map_cons, List.map_nil, Spec.step, Spec.constant, Spec.primitive?,
      Spec.binary, hl k (by omega), hr k (by omega), bind, Option.bind, Spec.bool, Number.ble_eq]
  · exact hb d h

theorem suspend (spec : MergeSpec w.ctx pairs p)
    (hl : Related w l xs) (hr : Related w r ys) (hx : Related w x a) :
    Sim ctx w (.delay (.merge 0 pairs n l r) fun t => .done (.ctor ``List.cons [x,t]))
      (fun _ => some (.ctor ``List.cons [a,mergeTerm p n xs ys])) := by
  let t := mergeTerm p n xs ys
  refine .delay t fun i hi => ?_
  have g := Ext.add hi t
  exact .pure (.ctor (.cons (hx.ext g) (.cons (.merge spec (hl.ext g) (hr.ext g)
    (by simp [add,t])) .nil)))

def predTerm (n : Nat) := Spec.Term.lit (.natVal n)

theorem succ {σ : Nat → Spec.Term} (hg : Computes ctx (σ 2) (n+1)) (h : numBytes (n+1) ≤ ctx.maxBytes)
    (he : σ 7 = predTerm n) : holds ctx σ Loop.succCase := by
  refine succCase_holds (n := .lit (n+1)) hg (Nat.succ_pos _) ?_ ?_
  · rw [Number.fits_eq,decide_eq_true_eq]; exact h
  · rw [Number.val_pred]; exact he

theorem merge_both {ka kb : Pattern}
    (hw : w.ctx = ctx) (spec : MergeSpec ctx pairs p)
    (hx : Related w x a) (hy : Related w y b) (ht : Related w xt t) (hu : Related w yt u)
    (hc : ∀ i, Closed (mergeSlots xs ys v a b t u (predTerm n) i))
    (hb : holds ctx (mergeSlots xs ys v a b t u (predTerm n)) both)
    (hk : run ctx.env ctx.maxBytes [] ka = some (key pairs 3))
    (hg : run ctx.env ctx.maxBytes [] kb = some (key pairs 4))
    (hl : checkLeft p (run ctx.env ctx.maxBytes (Merge.cmp ka kb true) q))
    (hr : checkRight p (run ctx.env ctx.maxBytes (Merge.cmp ka kb false) q)) :
    Sim ctx w (forceNat ctx (mergeKey pairs x) fun i =>
      forceNat ctx (mergeKey pairs y) fun j =>
        if i.ble j then
          .delay (.merge 0 pairs n xt (againCons y yt)) fun t => .done (.ctor ``List.cons [x,t])
        else
          .delay (.merge 0 pairs n (againCons x xt) yt) fun t => .done (.ctor ``List.cons [y,t]))
      (call ctx (fill (mergeSlots xs ys v a b t u (predTerm n)) q) []) := by
  refine .forceNat (key_ok pairs hx) ?_
  intro w' i g hi
  refine .forceNat (key_ok pairs (hy.ext g)) ?_
  intro w'' j e hj
  have cmp := cmp_ok (i := i) (j := j) hc hb hk hg hi hj
  have k := g.trans e
  have sp : MergeSpec w''.ctx pairs p := k.1.symm.trans hw ▸ spec
  split
  · rename_i h
    rw [h] at cmp
    unfold checkLeft at hl
    split at hl <;> try contradiction
    rename_i f ty he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [hl.1] at he
    let ty' := fill (mergeSlots xs ys v a b t u (predTerm n)) ty
    have hy' := cons_ok (fill_closed hc hl.2) (hy.ext k) (hu.ext k)
    apply Sim.map _ (fun _ => run_ok hc cmp he)
    simp only [job,List.map_cons,List.map_nil,fill]
    rw [spec.advance _ _ _ _ _ _ _ _ t (rebuild ty' b u)]
    exact suspend sp (ht.ext k) hy' (hx.ext k)
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [h] at cmp
    unfold checkRight at hr
    split at hr <;> try contradiction
    rename_i f ty he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [hr.1] at he
    let ty' := fill (mergeSlots xs ys v a b t u (predTerm n)) ty
    have hx' := cons_ok (fill_closed hc hr.2) (hx.ext k) (ht.ext k)
    apply Sim.map _ (fun _ => run_ok hc cmp he)
    simp only [job,List.map_cons,List.map_nil,fill]
    rw [spec.advance _ _ _ _ _ _ _ _ (rebuild ty' a t) u]
    exact suspend sp hx' (hu.ext k) (hy.ext k)

theorem loop (hw : w.ctx = ctx) (spec : MergeSpec ctx pairs p)
    (hl : Related w l xs) (hr : Related w r ys) (hv : Closed v) (hg : Computes ctx v n)
    (hs : Merge.step ctx.env ctx.maxBytes pairs q p)
    (fresh : ∀ x y l r k, fill (mergeSlots xs ys v x y l r k) q = fill (mergeSlots xs ys v) q) :
    Sim ctx w (mergeStep ctx pairs n l r) (call ctx (fill (mergeSlots xs ys v) q) []) := by
  simp only [Merge.step, Id.run, pure] at hs
  split at hs <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hz,hn⟩,hm⟩,ka⟩,kb⟩,hleft⟩,hright⟩ := hs
  have hd : Closed .stuck := fun _ _ => rfl
  cases n with
  | zero =>
    have hc : ∀ i, Closed ((mergeSlots xs ys v) i) :=
      slots_closed hl.closed hr.closed hv hd hd hd hd
    have hcase : holds ctx (mergeSlots xs ys v) Merge.zero := by
      intro d h
      simp [Merge.zero, Loop.zeroCase] at h
      rcases h with rfl | rfl
      · exact ⟨_,hg,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    unfold checkZero at hz
    split at hz <;> try contradiction
    rename_i ty he
    apply Sim.map _ (fun _ => run_ok hc hcase he)
    exact .call (.term _ (.const ``List.append [.zero]))
      (.cons (related_dead (fill_closed hc hz)) (.cons hl (.cons hr .nil)))
  | succ n =>
    rw [mergeStep]
    split <;> try exact .stuck
    rename_i hsize
    have hsize := Nat.le_of_not_gt hsize
    have hp : Closed (predTerm n) := fun _ _ => rfl
    refine sim_forceList spec.literal hl ?_
    intro w' _ _ g hvl hxs
    cases hvl <;> try exact .stuck
    rename_i _ _ _ fields
    split <;> try exact .stuck
    · rename_i h; cases h; cases fields
      let σ := mergeSlots xs ys v .stuck .stuck .stuck .stuck (predTerm n)
      have hc : ∀ i, Closed (σ i) := slots_closed hl.closed hr.closed hv hd hd hd hd _ hp
      have hcase : holds ctx σ noLeft := by
        intro d h
        rw [noLeft, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact succ (σ := σ) hg hsize rfl d h
        · exact ⟨_,hxs,fun _ => rfl⟩
      rw [← fresh .stuck .stuck .stuck .stuck (predTerm n)]
      apply Sim.map _ (fun _ => run_ok hc hcase hn)
      exact .applyClosure (hr.ext g) .nil
    · rename_i h; cases h
      cases fields with | @cons _ a _ _ hx fields =>
      cases fields with | @cons _ t _ _ ht fields =>
      cases fields
      refine sim_forceList spec.literal (hr.ext g) ?_
      intro w'' _ _ e hvr hys
      cases hvr <;> try exact .stuck
      rename_i _ _ _ fields
      split <;> try exact .stuck
      · rename_i h; cases h; cases fields
        let σ := mergeSlots xs ys v a .stuck t .stuck (predTerm n)
        have hc : ∀ i, Closed (σ i) := slots_closed hl.closed hr.closed hv hx.closed hd ht.closed hd _ hp
        have hcase : holds ctx σ noRight := by
          intro d h
          simp only [noRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact succ (σ := σ) hg hsize rfl d h
          · exact ⟨_,hxs,fun _ => rfl⟩
          · exact ⟨_,hys,fun _ => rfl⟩
        rw [← fresh a .stuck t .stuck (predTerm n)]
        apply Sim.map _ (fun _ => run_ok hc hcase hm)
        exact .pure (.ctor (.cons (hx.ext e) (.cons (ht.ext e) .nil)))
      · rename_i h; cases h
        cases fields with | @cons _ b _ _ hy fields =>
        cases fields with | @cons _ u _ _ hu fields =>
        cases fields
        let σ := mergeSlots xs ys v a b t u (predTerm n)
        have hc : ∀ i, Closed (σ i) :=
          slots_closed hl.closed hr.closed hv hx.closed hy.closed ht.closed hu.closed _ hp
        have hcase : holds ctx σ both := by
          intro d h
          simp only [both, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact succ (σ := σ) hg hsize rfl d h
          · exact ⟨_,hxs,fun _ => rfl⟩
          · exact ⟨_,hys,fun _ => rfl⟩
        rw [← fresh a b t u (predTerm n)]
        exact merge_both ((g.trans e).1.symm.trans hw) spec (hx.ext e) hy (ht.ext e) hu
          hc hcase ka kb hleft hright

end MergeProof

theorem sim_merge {ctx : Context} {w : World} {ts : List Spec.Term}
    {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action} {pairs : Bool}
    (hw : w.ctx = ctx) (hd : Merge.detect? ctx.env ctx.maxBytes name arity = some pairs)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Machine.merge ctx pairs fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  obtain ⟨rfl,p,spec,hs⟩ := MergeProof.detect hd
  rcases args with _ | ⟨n, _ | ⟨l, _ | ⟨r, _ | _⟩⟩⟩ <;> try exact slow
  refine .forceNat n ?_
  intro u m e hg
  apply (MergeProof.loop (e.1.symm.trans hw) spec (l.ext e) (r.ext e) n.closed hg hs
    (fun _ _ _ _ _ => rfl)).map
  intro _ h
  simp only [Merge.entry, fill] at h
  exact h.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
