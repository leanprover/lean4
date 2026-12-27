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
Simulation of a binary search. The key is forced once, then each comparison
selects a checked child application. The input need not be a search tree.
-/

namespace Lean.Kernel.Nbe.Soundness.SearchProof

open Machine Derive NumericProof

variable {ctx : Context} {w : World} {s : Derive.Search} {body q : Pattern}
  {t x y : Spec.Term} {c : Closure} {name : Name} {arity : Nat} {n a b : Number}

def inputs (k t : Spec.Term) (i : Nat) : Spec.Term := if i == 0 then k else t

def UsesInputs (q : Pattern) := ∀ σ, fill σ q = fill (inputs (σ 0) (σ 1)) q

structure Valid (ctx : Context) (s : Derive.Search) (body : Pattern) : Prop where
  literal : run ctx.env ctx.maxBytes [] s.literal = some (.ctor s.node Derive.Search.fields)
  step : s.step ctx.env ctx.maxBytes body body
  inputs : UsesInputs body

theorem detect (h : Derive.Search.detect? ctx.env ctx.maxBytes name arity = some s) :
    arity = 0 ∧ ∃ p, Valid ctx s p ∧ s.step ctx.env ctx.maxBytes p (Derive.Search.start name) := by
  unfold Derive.Search.detect? at h
  rw [guarded] at h
  refine ⟨beq_iff_eq.mp h.1, ?_⟩
  replace h := h.2
  repeat' first | split at h <;> try contradiction | rw [guarded] at h
  obtain ⟨hc,he⟩ := h
  cases he
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hc
  unfold Derive.Search.check at hp
  rw [obind] at hp
  obtain ⟨head,_,hp⟩ := hp
  cases head <;> try contradiction
  simp only [guarded,decide_eq_true_eq] at hp
  obtain ⟨_,hs,hb,hl,he⟩ := hp
  cases he
  refine ⟨_,⟨hl,hb,?_⟩,hs⟩
  intro σ
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  split <;> rfl

theorem inspect {k : Value → Action} {j : Job} (hs : Valid ctx s body) (h : Related w c t)
    (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b → Sim ctx u (k v) j) :
    Sim ctx w (Machine.Search.inspect s c k) j := by
  simp only [Machine.Search.inspect]
  split <;> try exact .force h next
  all_goals
    rename_i node key v l r ls
    split <;> try exact .force h next
    rename_i he
    cases beq_iff_eq.mp he
    cases h
  case' shared body key nested => clear key nested; cases body
  all_goals
    rename_i hc hb
    have hl := Locals.mk hc hb
    have hi := slots_closed (a := .stuck) (b := .stuck) (xs := .stuck) (x := .stuck)
      (fun _ _ => rfl) (fun _ _ => rfl) (hl.close key).closed (hl.close v).closed
      (fun _ _ => rfl) (fun _ _ => rfl) (hl.close l).closed _ (hl.close r).closed
    apply next _ _ _ (.refl _) (.ctor (.cons (hl.close key) (.cons (hl.close v)
      (.cons (hl.close l) (.cons (hl.close r) .nil)))))
    exact run_ok hi (by simp [holds]) hs.literal ⟨0,fun _ _ => rfl⟩

def tag (b : Bool) : Spec.Value := .ctor (if b then ``Bool.true else ``Bool.false) []

theorem compare (ha : Computes ctx x a.val) (hb : Computes ctx y b.val) :
    Gives (call ctx (.const ``Nat.beq 0) [x,y]) (tag (a.equal b)) ∧
    Gives (call ctx (.const ``Nat.ble 0) [x,y]) (tag (a.ble b)) := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨r,hr⟩ := hb
  constructor <;> apply Gives.step <;> refine ⟨max l r,fun k hk => ?_⟩
  all_goals
    simp only [call] at hl hr
    simp only [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hl k (by omega), hr k (by omega),
      bind, Option.bind, Spec.bool, Number.ble_eq, Number.equal_eq, tag]

theorem find (hs : Valid ctx s body) (hx : Closed x) (hk : Computes ctx x n.val)
    (ht : Related w c t) (hstep : s.step ctx.env ctx.maxBytes body q) (inputsOnly : UsesInputs q)
    (fuel : Nat) :
    Sim ctx w (Machine.Search.find ctx s (checkedNatLiteral ctx) n fuel c)
      (call ctx (fill (inputs x t) q) []) := by
  induction fuel generalizing w c t q with
  | zero => exact .stuck
  | succ fuel ih =>
    simp only [Derive.Search.step, Bool.and_eq_true, decide_eq_true_eq] at hstep
    obtain ⟨⟨⟨empty,hit⟩,left⟩,right⟩ := hstep
    rw [Machine.Search.find]
    refine inspect hs ht ?_
    intro u v b g hv he
    cases hv <;> try exact .stuck
    rename_i node cs ts fields
    split <;> try exact .stuck
    · rename_i h
      cases h
      cases fields
      split <;> try exact .stuck
      rename_i h
      cases beq_iff_eq.mp h
      have hc : ∀ i, Closed (inputs x t i) := by
        intro i; unfold inputs; split <;> first | exact hx | exact ht.closed
      have hnil : holds ctx (inputs x t) s.leaf := by
        intro d hd
        rw [Derive.Search.leaf, List.mem_singleton] at hd
        subst d
        exact ⟨_,he,fun _ => rfl⟩
      exact .done (.ctor .nil) (run_ok hc hnil empty ⟨0,fun _ _ => rfl⟩)
    · rename_i h
      cases h
      split <;> try exact .stuck
      rename_i h
      cases beq_iff_eq.mp h
      cases fields with | @cons _ y _ _ key fields =>
      cases fields with | @cons _ val _ _ value fields =>
      cases fields with | @cons _ l _ _ hl fields =>
      cases fields with | @cons _ r _ _ hr fields =>
      cases fields
      let σ := slots x t y val .stuck .stuck l r
      have hc : ∀ i, Closed (σ i) := slots_closed hx ht.closed key.closed value.closed
        (fun _ _ => rfl) (fun _ _ => rfl) hl.closed _ hr.closed
      have eq : fill σ q = fill (inputs x t) q := inputsOnly σ
      rw [← eq]
      refine .operand key ?_
      intro z m gz hm
      obtain ⟨beq,ble⟩ := compare (a := n) (b := m) hk hm
      split
      · rename_i h
        rw [h] at beq
        have holdsHit : holds ctx σ s.hit := by
          intro d hd
          simp [Derive.Search.hit] at hd
          rcases hd with rfl | rfl
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_,beq,fun _ => rfl⟩
        exact .done (.ctor (.cons (value.ext gz) .nil))
          (run_ok hc holdsHit hit ⟨0,fun _ _ => rfl⟩)
      · rename_i h
        rw [Bool.eq_false_iff.mpr h] at beq
        have miss : holds ctx σ (s.miss (n.ble m)) := by
          intro d hd
          simp [Derive.Search.miss] at hd
          rcases hd with rfl | rfl | rfl
          · exact ⟨_,he,fun _ => rfl⟩
          · exact ⟨_,beq,fun _ => rfl⟩
          · exact ⟨_,ble,fun _ => rfl⟩
        cases hb : n.ble m <;> rw [hb] at miss
        · apply Sim.map _ (fun _ => run_ok hc miss right)
          rw [job,fill_replace]
          have e : (fun i => fill σ (Derive.Search.descend false i)) = inputs x r := by
            funext i; simp only [Derive.Search.descend, inputs]; split <;> rfl
          rw [e]
          exact ih (hr.ext gz) hs.step hs.inputs
        · apply Sim.map _ (fun _ => run_ok hc miss left)
          rw [job,fill_replace]
          have e : (fun i => fill σ (Derive.Search.descend true i)) = inputs x l := by
            funext i; simp only [Derive.Search.descend, inputs]; split <;> rfl
          rw [e]
          exact ih (hl.ext gz) hs.step hs.inputs

theorem sim_search {cs : Args} {ts : List Spec.Term} {slow : Args → Action}
    (h : Derive.Search.detect? ctx.env ctx.maxBytes name arity = some s)
    (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Machine.Search.apply ctx s slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  obtain ⟨rfl,p,hs,step⟩ := detect h
  rcases args with _ | ⟨key, _ | ⟨tree, _ | _⟩⟩ <;> try exact fallback
  refine .forceNat key ?_
  intro u n g hk
  apply (find hs key.closed hk (tree.ext g) step (fun _ => rfl) 128).map
  intro v hv
  simp only [Derive.Search.start, fill] at hv
  exact hv.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness.SearchProof

namespace Lean.Kernel.Nbe.Soundness.UpdateProof
open Machine Derive

variable {ctx : Context} {w : World} {cs : Args} {ts : List Spec.Term} {name : Name} {arity : Nat}

theorem key {c : Closure} {t : Spec.Term} {k : Number → Action} {j : Job}
    (hw : w.ctx = ctx) (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Gives (call ctx t []) (.nat a.val) → Sim ctx u (k a) j) :
    Sim ctx w (Update.key ctx c k) j := by
  unfold Update.key
  split
  · cases h
    subst ctx
    exact next _ _ (.refl _) (by assumption)
  · exact .forceNat h next

def slots (a f i v j : Spec.Term) : Nat → Spec.Term
  | 0 => a
  | 1 => f
  | 2 => i
  | 3 => v
  | _ => j

theorem sim {slow : Args → Action} (hw : w.ctx = ctx)
    (hd : Update.detect ctx name arity) (args : ArgsRel w cs ts)
    (fallback : Sim ctx w (slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Update.apply ctx slow cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  simp only [Update.detect, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨rfl,_⟩,hit⟩,miss⟩ := hd
  rcases args with _ | ⟨a, _ | ⟨f, _ | ⟨i, _ | ⟨v, _ | ⟨j, _ | _⟩⟩⟩⟩⟩ <;> try exact fallback
  rename_i _ ta _ tf _ ti _ tv _ tj
  let σ := slots ta tf ti tv tj
  have hc : ∀ i, Closed (σ i) := by
    intro x
    unfold σ slots
    split <;> first | exact a.closed | exact f.closed | exact i.closed | exact v.closed | exact j.closed
  refine key hw j ?_
  intro u n g hn
  refine .forceNat (i.ext g) ?_
  intro z m gz hm
  have cmp := (SearchProof.compare (a := n) (b := m) hn hm).1
  have ht : holds ctx σ (Update.test (n.equal m)) := by
    intro b hb
    simp [Update.test] at hb
    cases hb
    exact ⟨_,cmp,fun _ => rfl⟩
  have ext := g.trans gz
  have hctx : z.ctx = ctx := ext.1.symm.trans hw
  split
  · rename_i h
    rw [h] at ht
    refine .done (.ctor (.cons (v.ext ext) .nil)) ?_
    have he := run_ok hc ht hit (v := .ctor ``Option.some [tv]) ⟨0,fun _ _ => rfl⟩
    exact he.unapp.unapp.unapp.unapp.unapp.constant
  · rename_i h
    rw [Bool.eq_false_iff.mpr h] at ht
    have hj : Related z (.known n) tj := .known j.closed (by rw [hctx]; exact hn)
    apply (Sim.applyClosure (ctx := ctx) (f.ext ext) (.cons hj .nil)).map
    intro b hb
    have he := run_ok hc ht miss (v := b) hb
    exact he.unapp.unapp.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness.UpdateProof
