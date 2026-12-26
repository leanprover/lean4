/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.ScalarProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.NumericProofs
import all Lean.Kernel.Nbe.ByteFold

/-!
Each packed step simulates one ordinary `List.foldl` step. The accumulator
denotes an unevaluated application of all preceding steps in the specification.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof
namespace ByteFoldProof
open Machine.ByteFold

variable {ctx : Context} {σ : Nat → Spec.Term} {p q : Pattern} {w : World}
  {a b f z xs t s : Spec.Term} {acc n d : Nat} {v : Spec.Value}

def digit (n : Nat) : Spec.Term := .app (.const ``UInt8.ofNat 0) (.lit (.natVal n))

def Step (ctx : Context) (f : Spec.Term) (d : Nat) :=
  ∀ {z acc n}, Closed z → Computes ctx z acc → numBytes (acc*d+n%256) ≤ ctx.maxBytes →
    Computes ctx (.app (.app f z) (digit n)) (acc*d+n%256)

theorem radix_ok (ht : Closed t) (hd : radix? ctx p = some d) :
    Step ctx (fill (fun _ => t) p) d := by
  intro z acc n hz hacc hsize
  rw [radix?, obind] at hd
  obtain ⟨_,he,hd⟩ := hd
  split at hd <;> try contradiction
  rw [obind] at hd
  obtain ⟨_,hm,hd⟩ := hd
  split at hd <;> try contradiction
  rw [guarded, obind] at hd
  obtain ⟨hs,_,hy,hd⟩ := hd
  split at hd <;> try contradiction
  rw [guarded] at hd
  obtain ⟨hb,hd⟩ := hd
  cases hd
  have hc := slots_closed ht ht ht (z := .lit (.natVal n)) (fun _ _ => rfl) hz ht ht
  have hn : Computes ctx (.lit (.natVal n)) n := .step ⟨0,fun _ _ => rfl⟩
  have hmul := op_ok .mul (x := .lit acc) (state hc hacc (of_decide_eq_true hs))
    (const_num hc hy) (by
      rw [Numeric.Op.apply, Number.val_mul]
      exact Nat.le_trans (Number.numBytes_mono (Nat.le_add_right _ _)) hsize)
  rw [Numeric.Op.apply, Number.val_mul] at hmul
  have hh := run_ok hc (by simp [holds]) he
    (add_ok (run_ok hc (by simp [holds]) hm hmul) (byte_ok (slot := 3) hc hn hb) hsize)
  simp only [fill, fill_replace] at hh
  exact hh

structure Invariant (ctx : Context) (a b f : Spec.Term) (d : Nat) (p : Pattern) : Prop where
  spec : LoopSpec ctx .foldl p
  ty : Closed a
  el : Closed b
  fn : Closed f
  step : Step ctx f d

theorem nil (inv : Invariant ctx a b f d p) (hz : Closed z) (hacc : Computes ctx z acc)
    (hx : Closed xs) (hl : Gives (call ctx xs []) (.ctor ``List.nil []))
    (hn : run ctx.env ctx.maxBytes [Loop.nilInput] q = some (.call 3 [])) :
    Sim ctx w (.done (.nat (.lit acc))) (call ctx (fill (slots a b f z xs) q) []) := by
  have hc := slots_closed inv.ty inv.el inv.fn hz hx (x := .stuck) (t := .stuck)
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine .done .nat (run_ok hc ?_ hn hacc)
  intro x h
  rw [List.mem_singleton] at h
  subst x
  exact ⟨_,hl,fun _ => rfl⟩

theorem cons {k : Nat → Action}
    (inv : Invariant ctx a b f d p) (hz : Closed z) (hacc : Computes ctx z acc)
    (hx : Closed xs) (ht : Closed t)
    (hl : Gives (call ctx xs []) (.ctor ``List.cons [digit n, t]))
    (hs : run ctx.env ctx.maxBytes [Loop.consInput] q = some (.jump (tailPattern .foldl p)))
    (fresh : ∀ x t, fill (slots a b f z xs x t) q = fill (slots a b f z xs) q)
    (next : ∀ y, Closed y → Computes ctx y (acc*d+n%256) →
      Sim ctx w (k (acc*d+n%256)) (call ctx (fill (slots a b f y t) p) [])) :
    Sim ctx w (advance ctx d acc n k) (call ctx (fill (slots a b f z xs) q) []) := by
  simp only [advance]
  split <;> try exact .stuck
  rename_i hsize
  have hc := slots_closed inv.ty inv.el inv.fn hz hx (x := digit n) (fun _ _ => rfl) ht
  have holdsCons : holds ctx (slots a b f z xs (digit n) t) [Loop.consInput] := by
    intro x h
    rw [List.mem_singleton] at h
    subst x
    exact ⟨_,hl,fun _ => rfl⟩
  rw [← fresh (digit n) t]
  apply Sim.map _ (fun _ => run_ok hc holdsCons hs)
  rw [job, tailPattern_eq inv.spec]
  apply next _ _ (inv.step hz hacc hsize)
  intro x i
  simp only [Spec.subst, hz x i, inv.fn x i, digit]

theorem execute_ok {buf : ByteArray} {i : Nat} (fuel : Nat)
    (inv : Invariant ctx a b f d p) (hz : Closed z) (hacc : Computes ctx z acc) :
    Sim ctx w (execute ctx d buf fuel i acc)
      (call ctx (fill (slots a b f z (.byteList buf i)) p) []) := by
  induction fuel generalizing i w z acc with
  | zero => exact .stuck
  | succ fuel ih =>
    rw [execute]
    split
    · rename_i h
      refine cons inv hz hacc (fun _ _ => rfl) (t := .byteList buf (i+1)) (fun _ _ => rfl)
        ?_ inv.spec.cons (fun _ _ => inv.spec.fresh ..) ?_
      · apply Gives.step
        exact ⟨0,fun _ _ => by simp [Spec.step, h, digit]⟩
      intro y hy hc
      split
      · exact .delay .stuck fun _ _ => ih hy hc
      · exact ih hy hc
    · rename_i h
      refine nil inv hz hacc (fun _ _ => rfl) ?_ inv.spec.nil
      apply Gives.step
      exact ⟨0,fun _ _ => by simp [Spec.step, h]⟩

theorem related_source {x : Closure} (hx : Related w x t) (e : Expr) :
    Related w (.mk e #[x]) (fill (fun _ => t) (source e)) := by
  have empty : Locals w #[] (fun _ => .stuck) :=
    ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩
  have l := empty.push hx
  rw [source, fill_subst (fun _ => hx.closed), fill_quote, fill,
    read_push e _ empty.closed]
  exact .expr l.closed l.bound

end ByteFoldProof

open ByteFoldProof in
theorem sim_byteFold {ctx : Context} {w : World} {ts : List Spec.Term}
    {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action} {plan : ByteFold.Plan}
    (hd : ByteFold.compile? ctx name arity = some plan)
    (args : ArgsRel w cs ts)
    (slow : ∀ u, Ext w u → Sim ctx u (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (plan.run ctx fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rw [ByteFold.compile?, guarded, beq_iff_eq] at hd
  obtain ⟨rfl,hd⟩ := hd
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rename_i input _ _
  rw [guarded, obind] at hd
  obtain ⟨_,_,he,hd⟩ := hd
  split at hd <;> try contradiction
  rename_i a b f z xs
  rw [guarded, guarded, obind] at hd
  obtain ⟨hxs,hc,_,hz,hd⟩ := hd
  have hxs := of_decide_eq_true hxs
  subst xs
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ha,hb⟩,hf⟩,hzc⟩ := hc
  split at hd <;> try contradiction
  rw [obind] at hd
  obtain ⟨d,hd,hm⟩ := hd
  rw [guarded, beq_iff_eq] at hm
  obtain ⟨hl,hm⟩ := hm
  cases hm
  obtain ⟨_,p,spec,hn,hs,_⟩ := detect_ok hl
  rcases args with _ | ⟨hx, _ | _⟩ <;> try exact slow _ (.refl _)
  rename_i x t
  have hc : ∀ i, Closed ((fun _ : Nat => t) i) := fun _ => hx.closed
  have inv : Invariant ctx (fill (fun _ => t) a) (fill (fun _ => t) b)
      (fill (fun _ => t) f) d p :=
    ⟨spec,fill_closed hc ha,fill_closed hc hb,fill_closed hc hf,radix_ok hx.closed hd⟩
  have hacc := const_num hc hz
  have hx' := related_source hx input
  refine .force hx' ?_
  intro u v val g hv hval
  cases hv <;> try exact slow _ g
  rename_i ctor cs ts fields
  split <;> try exact slow _ g
  all_goals
    rename_i h; cases h
    refine Sim.map (j := call ctx (fill (slots (fill (fun _ => t) a) (fill (fun _ => t) b)
      (fill (fun _ => t) f) (fill (fun _ => t) z) (fill (fun _ => t) (ByteFold.source input)))
      (Loop.start .foldl)) []) ?_ (by
      intro _ h
      simp only [Loop.start, fill] at h
      exact (run_ok hc (by simp [holds]) he h.unapp.unapp.unapp.unapp.unapp).unapp.constant)
  · cases fields
    exact nil inv (fill_closed hc hzc) hacc hx'.closed hval hn
  · cases fields with | @cons _ _ _ _ hh fields =>
    cases fields with | @cons _ _ _ _ ht fields =>
    cases fields; cases ht
    cases hh with | shared _ _ body =>
    cases body
    refine cons inv (fill_closed hc hzc) hacc hx'.closed (fun _ _ => rfl) hval hs
      (fun _ _ => rfl) ?_
    intro y hy ha
    exact execute_ok _ inv hy ha

end Lean.Kernel.Nbe.Soundness
