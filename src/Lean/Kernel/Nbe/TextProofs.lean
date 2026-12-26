/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.LoopProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.MachineProofs

import all Lean.Kernel.Nbe.Simulation
import all Lean.Kernel.Nbe.ScalarProofs

import all Lean.Kernel.Nbe.MissProofs

/-!
Derive the negative branch of string equality for nonempty literals with
distinct leading bytes, including the comparison of the two UInt8 values.
-/

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive NumericProof

namespace TextProof
open Machine.Text

variable {ctx : Context} {σ : Nat → Spec.Term} {c : Case} {p : Pattern}
  {t : Spec.Term} {x y : String} {a b : UInt8}

def inputs (x y : String) (a b : UInt8) : Nat → Spec.Term
  | 0 => .lit (.strVal x)
  | 1 => .lit (.strVal y)
  | 2 => .lit (.byteArrayVal x.toUTF8)
  | 3 => .lit (.byteArrayVal y.toUTF8)
  | 4 => .proj ``ByteArray 0 (.lit (.byteArrayVal x.toUTF8))
  | 5 => .proj ``ByteArray 0 (.lit (.byteArrayVal y.toUTF8))
  | 6 => .byteList x.toUTF8 0
  | 7 => .byteList y.toUTF8 0
  | 8 => .lit (.natVal a.toNat)
  | 9 => .lit (.natVal b.toNat)
  | 10 => .byteList x.toUTF8 1
  | 11 => .byteList y.toUTF8 1
  | _ => .stuck

theorem closed (x y : String) (a b : UInt8) (i : Nat) : Closed (inputs x y a b i) := by
  unfold inputs
  split <;> intro _ _ <;> rfl

theorem cons (ctx : Context) (h : x.toUTF8[0]? = some a) :
    Gives (call ctx (.byteList x.toUTF8 0) []) (.ctor ``List.cons
      [MissProof.byteTerm a, .byteList x.toUTF8 1]) := by
  rw [getElem?_def] at h
  split at h <;> try contradiction
  rename_i hlt
  cases h
  have hz : 0 < x.utf8ByteSize := hlt
  exact .step ⟨0,fun _ _ => by simp [Spec.step,hz,MissProof.byteTerm]⟩

theorem decode_ok (hx : x.toUTF8[0]? = some a) (hy : y.toUTF8[0]? = some b) :
    holds ctx (inputs x y a b) (decode 0 ++ decode 1) := by
  intro d hd
  simp [Text.decode] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.str x, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.bytes x.toUTF8, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.ctor ``Array.mk [.byteList x.toUTF8 0], ⟨2,fun n h => by
      obtain _ | _ | n := n <;> first | omega | simp [job,inputs,call,Spec.eval,Spec.step,Spec.project]⟩,fun _ => rfl⟩
  · exact ⟨_,cons ctx hx,fun _ => rfl⟩
  · exact ⟨.str y, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.bytes y.toUTF8, .step ⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · exact ⟨.ctor ``Array.mk [.byteList y.toUTF8 0], ⟨2,fun n h => by
      obtain _ | _ | n := n <;> first | omega | simp [job,inputs,call,Spec.eval,Spec.step,Spec.project]⟩,fun _ => rfl⟩
  · exact ⟨_,cons ctx hy,fun _ => rfl⟩

def FalseDecision (ctx : Context) (t : Spec.Term) :=
  ∃ pf, Closed pf ∧ Gives (call ctx t []) (.ctor ``Decidable.intro [.const ``Bool.false 0,pf])

theorem returnsFalse_ok (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (h : returnsFalse (run ctx.env ctx.maxBytes c p)) :
    FalseDecision ctx (fill σ p) := by
  unfold returnsFalse at h
  split at h <;> try contradiction
  rename_i pf he
  exact ⟨_,fill_closed hs (p := pf) h, run_ok hs hc he ⟨0,fun _ _ => rfl⟩⟩

theorem project {info : ConstructorVal} (h : FalseDecision ctx t)
    (hi : ctx.env.find? ``Decidable.intro = some (.ctorInfo info)) (ht : info.induct = ``Decidable)
    (hf : run ctx.env ctx.maxBytes [] (.const ``Bool.false 0) = some (.ctor ``Bool.false [])) :
    Gives (call ctx (.proj ``Decidable 0 t) []) (.ctor ``Bool.false []) := by
  obtain ⟨pf,_,i,he⟩ := h
  have hs : ∀ i : Nat, Closed ((fun _ => Spec.Term.stuck) i) := fun _ _ _ => rfl
  have g : Gives (call ctx (.const ``Bool.false 0) []) (.ctor ``Bool.false []) :=
    run_ok hs (by simp [holds]) hf ⟨0,fun _ _ => rfl⟩
  obtain ⟨j,hg⟩ := g
  apply Gives.step
  refine ⟨max i j,fun n hn => ?_⟩
  simp only [call] at he hg
  simp [Spec.step, he n (by omega), Spec.project, hi, ht, guard, hg n (by omega)]

theorem distinguish {l r : Pattern} (hne : a ≠ b) (hl : ByteData.byte ctx l 8) (hr : ByteData.byte ctx r 9)
    (x y : String) :
    Gives (job ctx (inputs x y a b) (.op ``Nat.beq [l,r])) (.ctor ``Bool.false []) := by
  have hs := closed x y a b
  have h₁ := byte_ok hs (n := a.toNat) (.step ⟨0,fun _ _ => rfl⟩) hl
  have h₂ := byte_ok hs (n := b.toNat) (.step ⟨0,fun _ _ => rfl⟩) hr
  rw [Nat.mod_eq_of_lt (show a.toNat < 256 from a.toFin.isLt)] at h₁
  rw [Nat.mod_eq_of_lt (show b.toNat < 256 from b.toFin.isLt)] at h₂
  have h : a.toNat ≠ b.toNat := fun e => hne (UInt8.toNat_inj.mp e)
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨k,hk⟩ := h₂
  simp only [job, List.map_cons,List.map_nil]
  apply Gives.step
  refine ⟨max i k,fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hi n (by omega), hk n (by omega),
    Spec.bool, h, bind, Option.bind]

theorem check_ok {name : Name} {arity : Nat} (hc : Text.check ctx name arity)
    (hx : x.toUTF8[0]? = some a) (hy : y.toUTF8[0]? = some b) (hne : a ≠ b) :
    arity = 0 ∧ FalseDecision ctx (fill (inputs x y a b) (entry name)) := by
  simp only [Text.check, Id.run, pure] at hc
  split at hc <;> try contradiction
  rename_i h
  simp at h
  refine ⟨h.1,?_⟩
  split at hc <;> try contradiction
  rename_i info hi
  split at hc <;> try contradiction
  rename_i ht
  simp at ht
  split at hc <;> try contradiction
  rename_i l r _
  split at hc <;> try contradiction
  rename_i hcmp
  simp at hcmp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hf,hb⟩,hs⟩ := hc
  have hdec := decode_ok (ctx := ctx) hx hy
  have hbytes := returnsFalse_ok (closed x y a b) (by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_,distinguish hne hcmp.1 hcmp.2 x y,fun _ => rfl⟩
    · exact hdec d hd) hb
  refine returnsFalse_ok (closed x y a b) ?_ hs
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨_,project hbytes hi ht hf,fun _ => rfl⟩
  · exact hdec d hd

end TextProof

theorem sim_text {ctx : Context} {w : World} {ts : List Spec.Term}
    {name : Name} {arity : Nat} {cs : Args} {fallback : Args → Action}
    (hd : Text.check ctx name arity) (args : ArgsRel w cs ts)
    (slow : Sim ctx w (fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts)) :
    Sim ctx w (Text.apply fallback cs) (fun n =>
      Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name arity ts) := by
  rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact slow
  rw [Text.apply]
  split <;> try exact slow
  rename_i a b ha hb
  split <;> try exact slow
  rename_i h
  obtain ⟨s,rfl,hs⟩ := MissProof.unstring_ok hx ha
  obtain ⟨t,rfl,ht⟩ := MissProof.unstring_ok hy hb
  obtain ⟨rfl,pf,hpf,hc⟩ := TextProof.check_ok hd hs ht (bne_iff_ne.mp h)
  simp only [Text.entry,fill,TextProof.inputs] at hc
  exact .done (.ctor (.cons (.term w (.const ``Bool.false [])) (.cons (related_dead hpf) .nil)))
    hc.unapp.unapp.constant

end Lean.Kernel.Nbe.Soundness
