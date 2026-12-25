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

import all Lean.Kernel.Nbe.Numeric
import Init.Data.List.Find
import Init.Data.Option.Lemmas

/-!
Verification of word literal projections and strict natural arguments.
The latter retain the term actually passed to the continuation.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof

variable {ctx : Context} {w : World} {ts : List Spec.Term} {cs : Args}
  {a x t : Spec.Term} {c : Closure} {n : Nat} {name : Name} {arity : Nat} {fallback : Args → Action}

namespace WordProof

theorem pow_two {b : Spec.Term} {k : Nat} (ha : Computes ctx a 2) (hb : Computes ctx b k)
    (hk : k ≤ 64) (hl : 512 ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Nat.pow 0) [a,b]) (.nat (2^k)) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply Gives.step
  refine ⟨max i j, fun l h => ?_⟩
  have hn := Number.numBytes_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have he : numBytes (2^64) = 16 := by decide
  simp only [call] at hi hj
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi l (by omega), hj l (by omega),
    bind, Option.bind, Spec.numeral, show Spec.numBytes = numBytes from rfl,
    show numBytes 2 = 8 by rfl, show numBytes (2^k) ≤ ctx.maxBytes by omega,
    show ¬k > 0xffffffff by omega, show ¬8*k > ctx.maxBytes by omega]

theorem check_ok {p : Word.Plan} {σ : Nat → Spec.Term} (hc : ∀ i, Closed (σ i))
    (h : Word.valid ctx p) (hn : Computes ctx (σ 3) n) :
    Computes ctx (fill σ (Word.input p.toBits p.inst)) (n % 2^p.width) := by
  simp only [Word.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw,hl⟩,h⟩ := h
  simp only [Word.check, Id.run, pure] at h
  split at h <;> try contradiction
  rename_i x m he
  split at h <;> try contradiction
  rename_i a b hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx,ha⟩,hb⟩ := h
  have hx := run_ok hc (by simp [holds]) hx hn
  have hm := run_ok hc (by simp [holds]) hp
    (pow_two (const_num hc ha) (const_num hc hb) hw hl)
  apply run_ok hc (by simp [holds]) he
  apply op_ok .mod (x := .lit n) hx hm
  change numBytes (n % 2^p.width) ≤ ctx.maxBytes
  ·
    have := Number.numBytes_mono (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    have he : numBytes (2^64) = 16 := by decide
    have := Number.numBytes_mono (Nat.le_of_lt (Nat.mod_lt n (Nat.two_pow_pos p.width)))
    omega

theorem numeral_ok {toBits : Name} (ha : Closed a) (hc : Related w c t)
    (h : Word.numeral? (Word.plans ctx) toBits c = some n) :
    Computes ctx (.app (.app (.const ``BitVec.toNat 0) a) (.app (.const toBits 0) t)) n := by
  unfold Word.numeral? at h
  split at h <;> try contradiction
  all_goals
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨p,ok⟩,hp,rfl⟩ := h
    have hm := List.mem_of_find?_eq_some hp
    have he := List.find?_some hp
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨rfl,rfl⟩,hv⟩ := he
    obtain ⟨p',_,he⟩ := List.mem_map.mp hm
    cases he
    cases hc
    try cases ‹Related _ (.mk ..) _›
    have cl := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    simp only [Spec.read]
    apply check_ok (slots_closed ha (read_closed _ _ cl) (read_closed _ _ cl)
      (z := .lit (.natVal _)) (fun _ _ => rfl) ha ha ha) hv (.step ⟨0,fun _ _ => rfl⟩)

theorem unbox_ok (ha : Closed a) (hx : Related w c x)
    (h : Word.unbox? (Word.plans ctx) c = some n) :
    Computes ctx (.app (.app (.const ``BitVec.toNat 0) a) x) n := by
  unfold Word.unbox? at h
  split at h <;> try contradiction
  · cases hx with | expr cl hb => exact numeral_ok ha ((Locals.mk cl hb).close _) h
  · cases hx with | shared _ _ body =>
    cases body with | expr cl hb => exact numeral_ok ha ((Locals.mk cl hb).close _) h

end WordProof

namespace ScalarProof

variable {α β v : Number} {op : Name} {s : Spec.Term}

theorem calculate_ok (ha : Computes ctx t α.val) (hb : Computes ctx s β.val)
    (h : Scalar.calculate ctx op α β = some v) :
    Computes ctx (.app (.app (.const op 0) t) s) v.val := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply Gives.step
  apply Gives.step
  apply Gives.step
  refine ⟨max i j, fun k hk => ?_⟩
  simp only [call] at hi hj
  unfold Scalar.calculate at h
  split at h
  all_goals try split at h
  all_goals
    simp [guard, Number.fits_eq, failure] at h
    try contradiction
  all_goals
    split at h <;> try contradiction
    rename_i hs
    cases h
    simp only [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi k (by omega), hj k (by omega),
      bind, Option.bind, Spec.numeral, show Spec.numBytes = numBytes from rfl, Number.val_add,
      Number.val_sub, Number.val_div, Number.val_mul, Number.mod_eq, Number.val_shiftRight, Number.val_shiftLeft,
      show ∀ n, (Number.lit n).val = n from fun _ => rfl] at hs ⊢
    try exact ite_eq_left hs
  · rename_i h
    simp [Number.shiftTooBig_eq] at h
    simp [hs,show ¬β.val > 0xffffffff by omega, h.1.2]
  rename_i h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp [hs, show ¬β.val > 0xffffffff by omega, show ¬numBytes α.val * β.val > ctx.maxBytes by omega]

theorem eval_ok {ρ : Array Closure} {σ : Nat → Spec.Term} {e : Expr}
    (hw : w.ctx = ctx) (hc : checkedNatLiteral ctx) (hl : Locals w ρ σ)
    (h : Scalar.eval ctx (Word.plans ctx) n e ρ = v) (hv : Scalar.missing v = false) :
    Computes ctx (Spec.read e 0 σ) v.val := by
  induction n generalizing ρ σ e v with
  | zero => cases h; contradiction
  | succ n ih =>
    simp only [Scalar.eval] at h
    split at h <;> try (cases h; contradiction)
    · split at h <;> try (cases h; contradiction)
      cases h
      exact .step ⟨0,fun _ _ => rfl⟩
    · rename_i i
      simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      split at h <;> try (cases h; contradiction)
      all_goals
        have hx := hl.bound i _ (by assumption)
        generalize σ i = u at hx ⊢
        cases hx
        try cases ‹Related _ (.mk ..) _›
        first
        | exact ih ⟨by assumption, by assumption⟩ h hv
        | cases h; exact .step ⟨0,fun _ _ => rfl⟩
        | cases h; subst ctx; assumption
    · split at h <;> try (cases h; contradiction)
      cases h
      exact natLiteral_ok hc (read_closed _ _ hl.closed) (read_closed _ _ hl.closed)
    · split at h <;> try (cases h; contradiction)
      rename_i ha
      split at h <;> try (cases h; contradiction)
      rename_i hs
      cases h
      simp only [Number.fits_eq, decide_eq_true_eq, Number.val_succ] at hs
      simp only [Spec.read, Number.val_succ]
      exact .step (inc_ok (ih hl rfl (Bool.not_eq_true _ |>.mp ha)) hs)
    · cases hm : Word.numeral? _ _ _ <;> rw [hm] at h <;> cases h <;> try contradiction
      exact WordProof.numeral_ok (read_closed _ _ hl.closed) (hl.close _) hm
    · split at h <;> try (cases h; contradiction)
      rename_i ha
      split at h <;> try (cases h; contradiction)
      rename_i hb
      cases hv' : Scalar.calculate _ _ _ _ <;> rw [hv'] at h <;> cases h <;> try contradiction
      exact calculate_ok (ih hl rfl (Bool.not_eq_true _ |>.mp ha))
        (ih hl rfl (Bool.not_eq_true _ |>.mp hb)) hv'

theorem demand {k : Number → Action} {j : Job} (hw : w.ctx = ctx)
    (hc : checkedNatLiteral ctx) (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Computes ctx t a.val → Sim ctx u (k a) j) :
    Sim ctx w (Scalar.demand ctx (Word.plans ctx) c k) j := by
  cases h <;> simp only [Scalar.demand] <;> try exact .forceNat (by constructor <;> assumption) next
  all_goals
    split
    · exact .forceNat (by constructor <;> assumption) next
    rename_i hx
    simp only [Bool.not_eq_true] at hx
    first | contradiction | refine next _ _ (.refl _) ?_
  case nat => exact .step ⟨0,fun _ _ => rfl⟩
  case known hg => subst ctx; exact hg
  case expr cl b => exact eval_ok hw hc ⟨cl,b⟩ rfl hx
  case shared body =>
    cases body with | expr cl b => exact eval_ok hw hc ⟨cl,b⟩ rfl hx

theorem sim_compare (hw : w.ctx = ctx)
    (check : name == ``Nat.beq && arity == 0 && checkedNatLiteral ctx)
    (args : ArgsRel w cs ts) :
    Sim ctx w (Scalar.test ctx (Word.plans ctx) cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨⟨rfl,rfl⟩,hc⟩ := check
  rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact .stuck
  simp only [Scalar.test, Scalar.compare]
  refine demand hw hc hx ?_
  rintro u a g ⟨i,hi⟩
  refine demand (g.1.symm.trans hw) hc (hy.ext g) ?_
  rintro z b _ ⟨k,hk⟩
  refine (sim_bool (a.equal b)).same ⟨max i k,fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.constant, Spec.primitive?, Spec.binary, hi n (by omega), hk n (by omega), Number.equal_eq]

end ScalarProof

theorem sim_word (hd : name == ``BitVec.toNat && arity == 0)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Word.apply ctx (Word.plans ctx) fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨rfl,rfl⟩ := hd
  rcases args with _ | ⟨a, _ | ⟨x, _ | _⟩⟩ <;> try exact slow
  simp only [Word.apply]
  split <;> try exact slow
  rename_i m he
  unfold numeral
  split <;> try exact .stuck
  exact .done .nat (WordProof.unbox_ok a.closed x he).unapp.unapp.constant

theorem sim_strict (hw : w.ctx = ctx) (hd : Strict.detect ctx name arity)
    (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Strict.apply ctx (Word.plans ctx) fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  simp only [Strict.detect, Id.run, pure] at hd
  split at hd <;> try contradiction
  rename_i h
  have ha : arity = 0 := by simpa using h
  subst arity
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [Bool.and_eq_true] at hd
  obtain ⟨hd,hc⟩ := hd
  simp only [Strict.check, Id.run, pure] at hd
  split at hd <;> try contradiction
  rename_i z hz
  split at hd <;> try contradiction
  rename_i s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨zb,sb⟩,ze⟩,se⟩ := hd
  rcases args with _ | ⟨a, _ | ⟨x, _ | ⟨k, _ | _⟩⟩⟩ <;> try exact slow
  rename_i _ ta _ tx _ tk
  refine ScalarProof.demand hw hc x ?_
  intro u m e hg
  split <;> try exact .stuck
  rename_i hsize
  have hu := e.1.symm.trans hw
  clear hw
  subst ctx
  let d := Spec.Term.lit (.natVal m.pred.val)
  have hc := slots_closed a.closed a.closed x.closed k.closed a.closed a.closed a.closed d
    (fun _ _ => rfl)
  by_cases h : 1 ≤ m.val
  · have step := succCase_holds (σ := slots ta ta tx tk ta ta ta d) hg h hsize rfl
    have result : Computes u.ctx (fill (slots ta ta tx tk ta ta ta d) s) m.val := by
      have inc := run_ok (v := .nat (m.pred.val + 1)) hc (by simp [holds]) se
      have he : m.pred.val+1 = m.val := by rw [Number.val_pred]; omega
      rw [← he]
      apply inc
      apply add_one_ok
      · exact .step ⟨0,fun _ _ => rfl⟩
      · rw [he]; exact (decide_eq_true_eq.mp ((Number.fits_eq ..) ▸ hsize))
    apply (Sim.applyClosure (ctx := u.ctx) (k.ext e) (.cons (.known (fill_closed hc sb) result) .nil)).map
    intro val h
    have r := run_ok hc step hs h
    simp only [Strict.entry,fill] at r
    exact r.unapp.unapp.unapp.constant
  · have he : m.val = 0 := by omega
    rw [he] at hg
    have step : holds u.ctx (slots ta ta tx tk ta ta ta d) Loop.zeroCase := by
      intro c h
      simp [Loop.zeroCase] at h
      rcases h with rfl | rfl
      · exact ⟨_,hg,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
    have result := const_num hc ze
    rw [← he] at result
    apply (Sim.applyClosure (ctx := u.ctx) (k.ext e) (.cons (.known (fill_closed hc zb) result) .nil)).map
    intro val h
    have r := run_ok hc step hz h
    simp only [Strict.entry,fill] at r
    exact r.unapp.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
