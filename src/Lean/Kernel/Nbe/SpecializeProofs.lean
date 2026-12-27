/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.CharacterProofs
import all Lean.Kernel.Nbe.Character
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.Plan
import all Lean.Kernel.Nbe.PlanProofs
import all Lean.Kernel.Nbe.OrderProofs
import all Lean.Kernel.Nbe.ByteLexProofs

/-!
Check that a comparison passed to the specialized recursor implements
the expected order. For UTF-8 lists, the proof reduces the projections
to the same byte lists used in the proof of List.compareLex.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

variable {ctx : Context} {w : World} {ts : List Spec.Term}

namespace ByteLexProof
open Machine.ByteLex

def bytes (t : Spec.Term) : Spec.Term :=
  .app (.app (.const ``Array.toList 1) (.const ``UInt8 0))
    (.app (.const ``ByteArray.data 0) (.app (.const ``String.toByteArray 0) t))

def orderedBytes (t u : Spec.Term) : Spec.Term :=
  fill (slots (bytes t) (bytes u) .stuck .stuck .stuck) listOrder

theorem isChars_ok {i : Nat} {e : Expr} (h : isChars i e) (hi : i < 2) :
    Spec.read e 2 (fun _ => .stuck) = bytes (.var i) := by
  unfold isChars at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  simp [Spec.read,hi,bytes]

theorem text_ok {e : Expr} (h : isTextOrder e) :
    Spec.term e = .lam (.lam (orderedBytes (.var 1) (.var 0))) := by
  unfold isTextOrder at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ha⟩,hb⟩ := h
  simp [Spec.term,Spec.read,isChars_ok ha (by decide),isChars_ok hb (by decide),
    orderedBytes,fill,listOrder,slots]

theorem text_impl {f : Closure} {s x y : Spec.Term} {v : Spec.Value}
    (h : textOrder ctx f) (hf : Related w f s) (hx : Closed x)
    (g : Gives (call ctx (orderedBytes x y) []) v) :
    Gives (call ctx s [x,y]) v := by
  obtain ⟨name,rfl,he⟩ : ∃ n, s = .const n 0 ∧ textImpl ctx n := by
    unfold textOrder at h
    split at h <;> try contradiction
    all_goals
      cases hf
      try cases ‹Related _ (.mk ..) _›
      exact ⟨_,rfl,h⟩
  unfold textImpl at he
  split at he <;> try contradiction
  rename_i d henv
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at he
  obtain ⟨⟨⟨e,hs⟩,hl⟩,hp⟩ := he
  apply Gives.step
  simp only [Spec.step,Spec.constant,hp,henv,bind,Option.bind,guard,hs,ConstantInfo.levelParams,ConstantInfo.toConstantVal,hl,List.length_nil,
    beq_self_eq_true,↓reduceIte,pure,text_ok e]
  change Gives (call ctx (.lam (.lam (orderedBytes (.var 1) (.var 0)))) [x,y]) v
  apply Gives.step
  change Gives (call ctx (.lam (Spec.subst (orderedBytes (.var 1) (.var 0)) x 1)) [y]) v
  apply Gives.step
  simpa [Spec.step,orderedBytes,fill,listOrder,slots,Spec.subst,bytes,hx y 0] using g

theorem bytes_closed {x} (h : Closed x) : Closed (bytes x) := by
  intro t i
  simp only [bytes, Spec.subst, h t i]

theorem bytes_view {x : Spec.Term} {t : String}
    (hp : run ctx.env ctx.maxBytes [] (chars (.hole 2)) =
      some (.jump (.proj ``Array 0 (.proj ``ByteArray 0 (.proj ``String 0 (.hole 2))))))
    {info : ConstructorVal} (he : ctx.env.find? ``Array.mk = some (.ctorInfo info))
    (hi : info.induct == ``Array) (hx : Closed x) (g : Gives (call ctx x []) (.str t)) :
    Matches ctx (bytes x) (read t.toUTF8 0) := by
  have res : ∀ {v}, Gives (call ctx (.byteList t.toUTF8 0) []) v →
      Gives (call ctx (bytes x) []) v := by
    intro v h
    have slotsOk := slots_closed hx hx hx hx hx hx hx
    apply run_ok (ctx := ctx) slotsOk (by simp [holds]) hp
    change Gives (call ctx (.proj ``Array 0 (.proj ``ByteArray 0 (.proj ``String 0 x))) []) v
    obtain ⟨i,gi⟩ := g
    obtain ⟨j,hj⟩ := h
    simp only [call] at gi hj
    refine ⟨max i j + 3, fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_right_comm]
    change Spec.eval ctx.env ctx.maxBytes (max i j + k + 1 + 1 + 1) _ _ = _
    simp [Spec.eval,Spec.step,Spec.project,gi (max i j+k) (by omega),he,hi,guard]
    simpa [Spec.eval,Spec.step] using hj (max i j + k + 1 + 1) (by omega)
  have h := read_ok (ctx := ctx) t.toUTF8 0
  generalize read t.toUTF8 0 = val at *
  cases h with
  | nil h => exact .nil (res h)
  | cons h => exact .cons (res h)

theorem text_bytes {x y : Spec.Term} {u v : String}
    (h : checkText ctx) (hx : Closed x) (hy : Closed y)
    (gx : Gives (call ctx x []) (.str u)) (gy : Gives (call ctx y []) (.str v)) :
    Sim ctx w (advance u.toUTF8 0 v.toUTF8 0 tails) (call ctx (orderedBytes x y) []) := by
  simp only [checkText,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,ho⟩,hp⟩,he⟩,hc⟩ := h
  split at he <;> try contradiction
  rename_i info e
  have left := bytes_view hp e he hx gx
  have right := bytes_view hp e he hy gy
  simp only [ByteLex.check,Bool.and_eq_true] at hc
  obtain ⟨⟨hord,hb⟩,hc⟩ := hc
  split at hc <;> try contradiction
  rename_i t _
  rw [Bool.and_eq_true] at hc
  have inv : Checked ctx (t.replace Equal.rename) := ⟨hord,hb,hc.2,EqualProof.fresh _⟩
  have hu : Closed (.const ``UInt8 0) := fun _ _ => rfl
  have hl := bytes_closed hx
  have hr := bytes_closed hy
  rw [advance_eq]
  apply (compareHeads_ok inv hu hu hl hr left right hc.1 (fun _ _ _ _ _ _ _ _ => rfl)
    (next := tails) (fun _ _ _ _ => scan_ok inv hu hu _ _ _ _ _)).map
  intro v g
  have hσ := slots_closed hl hr (f := .stuck) (z := .stuck) (xs := .stuck)
    (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact run_ok hσ (by simp [holds]) ho g.unapp.unapp.unapp.unapp

theorem sim_compareText {cs : Args} (args : ArgsRel w cs ts) :
    Sim ctx w (compareText ctx (Thunk.mk fun _ => checkText ctx) cs)
      (call ctx (.const ``Ord.compare 1) ts) := by
  rcases args with _ | ⟨a, _ | ⟨inst, _ | ⟨x, _ | ⟨y, _ | _⟩⟩⟩⟩ <;> try exact .stuck
  rename_i ty t self i l a₁ r b₁
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have ls := (((empty.push a).push inst).push x).push y
  have slow : ∀ u, Ext w u →
      Sim ctx u (.force (.mk ordHead #[ty,self,l,r]) .done) (call ctx (.const ``Ord.compare 1) [t,i,a₁,b₁]) := by
    intro u e
    refine .force ((Related.expr (e := ordHead) ls.closed ls.bound).ext e) ?_
    intro z b v h hv g
    exact .done hv g.unapp.unapp.unapp.unapp
  simp only [compareText]
  split <;> try exact slow _ (.refl _)
  rename_i hm
  split <;> try exact slow _ (.refl _)
  rename_i hc
  rw [Bool.and_eq_true] at hc
  have h : checkText ctx := hc.2
  obtain ⟨_,_,hd,hf,rfl⟩ := method_eq inst hm
  refine .force x fun _ _ _ e hv gx => ?_
  split <;> try exact slow _ e
  cases hv
  refine .force (y.ext e) fun _ _ _ g hw gy => ?_
  split <;> try exact slow _ (e.trans g)
  cases hw
  apply (text_bytes h x.closed y.closed gx gy).map
  intro v hv
  simp only [checkText,Bool.and_eq_true,decide_eq_true_eq] at h
  have σ := slots_closed a.closed x.closed y.closed hd hf.closed
    (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
  have he := run_ok (ctx := ctx) (v := v) σ (by simp [holds]) h.1.1.1.1
  exact (he (text_impl hc.1 hf x.closed hv)).unapp.unapp.unapp.unapp

end ByteLexProof

theorem orderPlan_ok : PlanProof.ValidCompare ctx (orderPlan ctx) := by
  intro op w cs ts e args
  simp only [orderPlan,Thunk.get] at e
  split at e <;> cases e
  · have h := sim_order (name := ``Ord.compare) (arity := 1)
      (fallback := ByteLex.compareText ctx (Thunk.mk fun _ => ByteLex.checkText ctx))
      (by assumption) args fun h => (ByteLexProof.sim_compareText h).map fun _ g => g.constant
    simp only [show (``Ord.compare == ``compareOn) = false by simp] at h
    exact .step h
  · exact ByteLexProof.sim_compareText args

namespace OrderIndex
theorem prepared_ok {args : Args} {op : Args → Action} (e : Order.prepare? ctx args = some op) :
    PlanProof.ValidCompare ctx (Thunk.mk fun _ => some op) := by
  intro key w cs ts hk h
  simp only [Thunk.get,Option.some.injEq] at hk
  subst key
  unfold Order.prepare? at e
  have hex : ∃ name f ls s slow, Order.lookupKey? ctx name = some (.mk f ls) ∧ Compiled ctx f s ∧
      (orderPlan ctx).get = some slow ∧ (Order.checkKey ctx ∧ Order.check ctx ``Ord.compare 1) ∧ Order.compareKeys ctx name s slow = op := by
    obtain ⟨_,_,e⟩ := obind.mp e
    dsimp only at e
    split at e <;> try contradiction
    all_goals
      rw [Option.bind_eq_bind,Option.bind_some] at e
      split at e <;> try contradiction
      rename_i he
      simp only [obind,Option.pure_def,Option.some.injEq] at e
      obtain ⟨s,hs,slow,hslow,_,hk,eq⟩ := e
      simp [guard] at hk
      exact ⟨_,_,_,s,slow,he,hs,hslow,hk,eq⟩
  obtain ⟨name,f,ls,s,slow,hf,hs,he,hkey,rfl⟩ := hex
  obtain ⟨hkey,hc⟩ := hkey
  have slow := orderPlan_ok he h
  unfold Order.compareKeys
  split <;> try exact slow
  split <;> try exact slow
  rename_i hp
  cases h with | cons a h =>
  cases h with | cons self h =>
  cases h with | cons x h =>
  cases h with | cons y h =>
  cases h
  unfold Order.compare
  split <;> try exact .stuck
  rename_i hb
  rw [Number.fits_eq,Number.val_succ,decide_eq_true_eq] at hb
  exact .done (.ctor .nil) (pair_ok hc hkey hf hs
    a.closed self x y hp hb)

end OrderIndex

theorem specialized_ok (h : ArgsRel w cs ts) {name : Name} {arity : Nat} {op : Args → Action}
    (e : specialized? w.ctx name arity = some op) :
    Sim w.ctx w (op cs) (call w.ctx (.const name arity) ts) := by
  unfold specialized? at e
  simp only [bind,Option.bind,pure] at e
  split at e <;> try contradiction
  rename_i he
  cases e
  dsimp only
  split
  · rename_i hkey
    split
    · exact PlanProof.plan_ok (OrderIndex.prepared_ok hkey) h (by assumption)
    · exact PlanProof.plan_ok orderPlan_ok h he
  · exact PlanProof.plan_ok orderPlan_ok h he

end Lean.Kernel.Nbe.Soundness
