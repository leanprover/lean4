/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Number

/-! Symbolic rules used by character conversion and string equality. -/

namespace Lean.Kernel.VM
namespace ByteEq
open Derive

def bytes : Pattern := .app (.app (.app (.app (.const ``instDecidableEqList 1)
  (.const ``UInt8 0)) (.const ``instDecidableEqUInt8 0)) (.hole 6)) (.hole 7)

def entry (name : Name) : Pattern := .app (.app (.const name 0) (.hole 0)) (.hole 1)

def byteInst : Pattern :=
  .app (.app (.const ``instBEqOfDecidableEq 1) (.const ``UInt8 0)) (.const ``instDecidableEqUInt8 0)

def rest (b : Bool) : Assumption :=
  ⟨.apply ``List.beq 1 [.const ``UInt8 0, byteInst,.hole 10,.hole 11], DecideList.boolName b, []⟩

def equal (l r : Pattern) : Assumption := ⟨.op ``Nat.beq [l,r], ``Bool.true, []⟩

def castOK : Pattern → Pattern → Pattern → Bool
  | _, .hole 6, .hole 7 => true
  | .app (.app (.app (.const ``Eq _) _) _) _, _, _ => true
  | _, _, _ => false

end ByteEq

namespace CharPattern
open Derive

def input : Pattern := .app (.const ``Char.ofNat 0) (.hole 0)
def inc : Pattern := .app (.const ``Nat.succ 0) (.hole 0)

end CharPattern

namespace Soundness
open Derive
variable {ctx : Model} {σ : Nat → Spec.Term} {t a b : Spec.Term} {p : Pattern}

namespace NumericProof
def Computes (ctx : Model) (t : Spec.Term) (n : Nat) := Gives (call ctx t []) (.nat n)

theorem const_num {d : Nat} {p : Pattern}
    (hs : ∀ i, Closed (σ i)) (he : run ctx.env ctx.maxBytes [] p = some (.num d)) :
    Computes ctx (fill σ p) d :=
  run_ok hs (by simp [holds]) he ⟨0,fun _ _ => rfl⟩

theorem inc_ok {i : Nat} (h : Computes ctx t i) (hs : numBytes (i+1) ≤ ctx.maxBytes) :
    Gives (call ctx (.const ``Nat.succ 0) [t]) (.nat (i+1)) := by
  obtain ⟨k,hk⟩ := h
  apply Gives.step
  refine ⟨k, fun n hn => ?_⟩
  have he := hk n hn
  change Spec.eval _ _ _ _ _ = _ at he
  simp [Spec.step, Spec.constant, Spec.primitive?, he, bind, Option.bind, Spec.numeral,
    show Spec.numBytes = numBytes from rfl, hs]

end NumericProof

namespace CharacterProof
open NumericProof

theorem le {i k : Nat} (ha : Computes ctx a i) (hb : Computes ctx b k) :
    Gives (call ctx (.const ``Nat.ble 0) [a,b]) (.ctor (DecideList.boolName (i ≤ k)) []) := by
  obtain ⟨l,hl⟩ := ha
  obtain ⟨r,hr⟩ := hb
  apply Gives.step
  refine ⟨max l r, fun m hm => ?_⟩
  simp only [call] at hl hr
  simp [Spec.step, Spec.constant, Spec.primitive?, Spec.binary, hl m (by omega), hr m (by omega),
    Spec.bool, DecideList.boolName, bind, Option.bind]

end CharacterProof

namespace DecideListProof
open Derive.DecideList

def Returns (ctx : Model) (t : Spec.Term) (b : Bool) :=
  ∃ pf, Closed pf ∧ Gives (call ctx t [])
    (.ctor ``Decidable.intro [.const (boolName b) 0,pf])

theorem result_ok {σ : Nat → Spec.Term} {c : Case} {b : Bool}
    (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (he : DecideList.result b (run ctx.env ctx.maxBytes c p)) :
    Returns ctx (fill σ p) b := by
  unfold DecideList.result at he
  split at he <;> try contradiction
  rename_i v pf hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨rfl,hp⟩ := he
  exact ⟨_,fill_closed hs hp,run_ok hs hc hr ⟨0,fun _ _ => rfl⟩⟩

end DecideListProof

namespace ByteEqProof
open ByteEq Derive.DecideList

def ty := Spec.Term.const ``UInt8 0
def inst := fill (fun _ => .stuck) byteInst

theorem project {info : ConstructorVal} {b : Bool} {t : Spec.Term}
    (h : DecideListProof.Returns ctx t b)
    (hi : ctx.env.find? ``Decidable.intro = some (.ctorInfo info)) (ht : info.induct = ``Decidable)
    (hf : run ctx.env ctx.maxBytes [] (.const (boolName b) 0) = some (.ctor (boolName b) [])) :
    Gives (call ctx (.proj ``Decidable 0 t) []) (.ctor (boolName b) []) := by
  obtain ⟨pf,_,i,he⟩ := h
  have hs : ∀ i : Nat, Closed ((fun _ => Spec.Term.stuck) i) := fun _ _ _ => rfl
  have g : Gives (call ctx (.const (boolName b) 0) []) (.ctor (boolName b) []) :=
    run_ok hs (by simp [holds]) hf ⟨0,fun _ _ => rfl⟩
  obtain ⟨j,hg⟩ := g
  apply Gives.step
  refine ⟨max i j,fun n hn => ?_⟩
  simp only [call] at he hg
  simp [Spec.step, he n (by omega), Spec.project, hi, ht, guard, hg n (by omega)]

end ByteEqProof
end Soundness
end Lean.Kernel.VM
