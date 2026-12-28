/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.GraphInvariant
import all Lean.Kernel.Nbe.GraphProofs
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation

/-!
A captured closure and its graph cell represent the same specification
term. A successful compiled reduction therefore supplies the machine
with a value for its current call, independently of the resource check.
-/

namespace Lean.Kernel.Nbe.Graph
open Machine Soundness

variable {w : World} {ctx : Context} {σ : Nat → Spec.Term} {t : Spec.Term}
  {ts : List Spec.Term} {c : Closure} {cs : Machine.Args} {e : Expr}

section
variable [Labels]

theorem captureLocals_ok {xs : Array Closure} {m : UInt64} {f : Closure → Cell}
    (h : ∀ i c, local? xs i = some c → Rep ctx (f c) (σ i)) :
    Bound ctx m (captureLocals f xs m) σ := by
  intro i a hi ha
  unfold captureLocals at ha
  split at ha
  · contradiction
  rw [List.getElem?_map] at ha
  obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_range] at he
  split at he
  · split at he
    · cases he; exact h i _ (by assumption)
    · rename_i hnone
      simp only [List.length_range] at hlt
      simp [local?, show i < xs.size by omega] at hnone
  · rename_i hn
    simp only [Bool.or_eq_true,beq_iff_eq] at hn
    exact False.elim (hn hi)

theorem capture_ok (hw : w.ctx = ctx) (n : Nat) (h : Related w c t) : Rep ctx (capture n c) t := by
  induction n using Nat.strongRecOn generalizing c t with
  | ind n ih =>
    cases n with
    | zero => rw [capture]; exact .dead h.closed
    | succ n =>
      have body {xs : Array Closure} {e : Expr} {t : Spec.Term} (h : Related w (.mk e xs) t) :
          Rep ctx (delay (compile e)
            (captureLocals (capture (n / max 1 xs.size)) xs (compile e).free)) t := by
        cases h with
        | expr hc hb =>
          exact delay_ok hc (captureLocals_ok fun i c h =>
            ih _ (Nat.lt_succ_of_le (Nat.div_le_self ..)) (hb i c h))
      have hc := h.closed
      cases h <;> rw [capture] <;> try exact .dead hc
      case expr a b => exact body (.expr a b)
      case shared h k a => exact body a
      case known h g => subst ctx; exact .known h g
      case nat =>
        exact .known hc ⟨1, fun k hk => by cases k <;> first | contradiction | rfl⟩
      all_goals intros; contradiction

theorem capture_many (hw : w.ctx = ctx) (h : ArgsRel w cs ts) :
    Many ctx (cs.map (capture 256)) ts := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (capture_ok hw _ h) ih

theorem decision_ok {j : Job} {go : Eval ctx} {v : V} (hg : Correct go) (hv : Returns ctx j v) :
    Ens (decision go v) (Returns ctx j) := by
  unfold decision
  split
  case h_2 => exact .bad
  obtain ⟨_,hw,hr⟩ := hv (by simp)
  cases hw; rename_i h; cases h; rename_i hx h; cases h; rename_i hp h; cases h
  apply (hg.force hx).bind
  intro v hv
  split
  case h_3 => exact .bad
  all_goals
    obtain ⟨_,hw,hh⟩ := hv (by simp)
    cases hw; rename_i h; cases h
    exact .pure fun _ => ⟨_, .ctor (.cons (.fact hx.closed hh) (.cons (.dead hp.closed) .nil)), hr⟩

theorem result_ok {v : V} {b : Spec.Value} {x : Value} (hw : w.ctx = ctx) (hv : Val ctx v b)
    (h : result? v = some x) : ValRel w x b := by
  subst ctx
  unfold result? at h
  split at h <;> cases h <;> cases hv
  · exact .nat
  · rename_i h; cases h; exact .ctor .nil
  all_goals
    rename_i fields
    cases fields; rename_i hb h; cases h; rename_i hp h; cases h
    cases hb; rename_i hc hg
    exact .ctor (.cons (.record hc hg rfl (by simp)) (.cons (.erased hp.closed) .nil))

theorem runOp_ok {arg : Args} (s : Name) (u : Nat) (ha : Many ctx arg ts) :
    Ens (runOp ctx s u arg) (Returns ctx (call ctx (.const s u) ts)) := by
  unfold runOp
  apply (getDef_ok ctx s u).bind
  rintro _ ⟨p,rfl⟩
  have hg : Correct (eval ctx Arrays.depth) := correct ctx Arrays.depth
  apply (generate_ok (s := s) (k := u) (pairs := p) (stream := true) hg ha).bind
  intro v hv
  split
  · exact decision_ok hg hv
  · exact .pure hv

theorem resume_ok {memo : Memo ctx} {j : Job} {s : V × S ctx} {slow : Unit → Action} {steps : Nat}
    (hw : w.ctx = ctx) (hr : Returns ctx j s.1) (hs : Sim ctx w (slow ()) j) :
    Sim ctx w ((reply steps s memo).resume slow) j := by
  simp only [reply, Reply.resume]
  split
  · rename_i v h
    obtain ⟨b, hv, hg⟩ := hr (by intro eq; rw [eq] at h; contradiction)
    exact .done (result_ok hw hv h) hg
  · exact hs

end

theorem ground_eq (σ : Nat → Spec.Term) {n : Nat} (h : ground e n) :
    Spec.read e n σ = Spec.read e n (fun _ => .stuck) := by
  induction e generalizing n <;> simp only [ground, Bool.and_eq_true, decide_eq_true_eq] at h
  all_goals simp_all [Spec.read]

theorem source_ok (h : Related w c t) (he : source? c = some e) : Spec.term e = t := by
  have mk {x : Expr} {xs : Array Closure} {t} (hx : Related w (.mk x xs) t)
      (he : source? (.mk x xs) = some e) : Spec.term e = t := by
    cases hx with
    | expr hc hb =>
      simp only [source?, Bool.and_eq_true] at he
      split at he <;> try contradiction
      cases he
      rename_i h
      exact (ground_eq _ h.2).symm
  cases h <;> try contradiction
  case expr hc hb => exact mk (.expr hc hb) he
  case shared key nested body => exact mk body he

theorem loop_ok {op : Reduction} (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (h : loop? ctx cs = some op)
    {slow : Unit → Action} (hs : Sim ctx w (slow ()) (call ctx (.const ``Decidable.decide 0) ts)) :
    Sim ctx w (.reduce op slow) (call ctx (.const ``Decidable.decide 0) ts) := by
  letI : Labels := ⟨#[],by simp⟩
  unfold loop? at h
  split at h <;> try contradiction
  rename_i prop inst
  cases ha; rename_i hp ha; cases ha; rename_i hd ha; cases ha
  simp only [obind, pure, Option.some.injEq] at h
  obtain ⟨_,_,d,hde,_,_,p,hpe,rfl⟩ := h
  rw [← source_ok hp hpe, ← source_ok hd hde] at hs ⊢
  apply Sim.reduce
  · exact fun _ _ _ hm => hm
  intro fuel check memo _
  simp only [invoke]
  apply resume_ok hw _ hs
  intro hv
  let e := mkApp2 (mkConst ``Decidable.decide) p d
  obtain ⟨b, hb, hg⟩ := runLoops_ok Arrays.depth ctx e (min fuel 32000000) check Ens.bad hv
  exact ⟨b,hb,hg.unapp.unapp⟩

theorem operation_ok {op : (Machine.Args → Action) → Machine.Args → Action}
    {s : Name} {u : Nat} {slow : Machine.Args → Action}
    (hw : w.ctx = ctx) (ha : ArgsRel w cs ts) (h : operation? ctx s u = some op)
    (hs : Sim ctx w (slow cs) (call ctx (.const s u) ts)) :
    Sim ctx w (op slow cs) (call ctx (.const s u) ts) := by
  letI : Labels := ⟨#[],by simp⟩
  unfold operation? at h
  split at h
  · rename_i he
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    obtain ⟨rfl,rfl⟩ := he
    cases h
    dsimp only
    split
    · exact loop_ok hw ha (by assumption) hs
    · exact hs
  split at h <;> try contradiction
  cases h
  dsimp only
  have go (fuel : Nat) (check : Watch) (memo : Memo ctx) (hm : MemoValid ctx memo.values) :
      let r := invoke ctx (.call s u cs) memo fuel check
      MemoValid ctx r.memo.values ∧ Sim ctx w (r.resume (fun _ => slow cs)) (call ctx (.const s u) ts) := by
    have hv : Valid (resumeState ctx (min fuel 32000000) check memo) := by
      unfold resumeState
      split
      · exact Valid.initial ctx (min fuel 32000000) check
      · exact hm
    simp only [invoke]
    split
    · exact ⟨hm,hs⟩
    · have h := runOp_ok s u (capture_many hw ha) _ hv
      exact ⟨h.1, resume_ok hw h.2 hs⟩
  exact .reduce (fun n w m h => (go n w m h).1) (fun n w m h => (go n w m h).2)

end Lean.Kernel.Nbe.Graph
