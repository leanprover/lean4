/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.StringRules

/-! The character primitive implements Char.ofNat on valid and invalid code points. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed fill fill_closed run_ok)

namespace Character
open CharPattern Soundness.CharacterProof Soundness.NumericProof

def ty : ScalarType := .record ``Char.mk 0
  (.cons (.wrap ⟨``UInt32,``UInt32.ofBitVec⟩ Word.ty) (.cons .erased .nil))

variable {c : Context} {n : Nat} {t : Spec.Term}

open Derive

def field (ctx : Model) (cs : Case) (out : Head) : Bool := Id.run do
  let g := Derive.run ctx.env ctx.maxBytes cs
  let some (.ctor ``Char.mk [u,pf]) := g input | return false
  let some (.ctor ``UInt32.ofBitVec [b]) := g u | return false
  let some (.ctor ``BitVec.ofFin [f]) := g b | return false
  let some (.ctor ``Fin.mk [v,h]) := g f | return false
  return decide (g v = some out) && u.bounded 0 && b.bounded 0 &&
    f.bounded 0 && v.bounded 0 && h.bounded 0 && pf.bounded 0

theorem field_ok {cs : Case} {out : Head}
    (hc : Closed t) (holds : Soundness.holds c.model (fun _ => t) cs)
    (ok : field c.model cs out) (bound : Scalar.bounded n)
    (value : Soundness.Gives (Soundness.job c.model (fun _ => t) out) (.nat n)) (s : Store) :
    (ty.rep c).holds (.ctor ``Char.mk 0 #[.nat n,.erased],s) (.app (.const ``Char.ofNat 0) t) := by
  simp only [field, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i u pf hu
  split at ok <;> try contradiction
  rename_i b _ hb
  split at ok <;> try contradiction
  rename_i f hf
  split at ok <;> try contradiction
  rename_i v pr hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hn',cu⟩,cb⟩,cf⟩,cv⟩,cp⟩,cq⟩ := ok
  let σ := fun _ : Nat => t
  have hs : ∀ i, Closed (σ i) := fun _ => hc
  have gv := run_ok hs holds hn' value
  have gf := run_ok hs holds hv ⟨0,fun _ _ => rfl⟩
  have gb := run_ok hs holds hf ⟨0,fun _ _ => rfl⟩
  have gu := run_ok hs holds hb ⟨0,fun _ _ => rfl⟩
  have gc := run_ok hs holds hu ⟨0,fun _ _ => rfl⟩
  refine .inl ⟨#[.nat n,.erased],rfl,_,.of_gives gc, .cons (fill_closed hs cu)
    (fun _ => ?_) (.cons (fill_closed hs cq) (fun _ => .inl rfl) .nil)⟩
  exact .inl ⟨_,_,.of_gives gu,.one (by intro h; cases h) (fill_closed hs cb),
    .inl ⟨_,_,.of_gives gb,.one (by intro h; cases h) (fill_closed hs cf),
      .inl ⟨_,_,.of_gives gf,.mkFin (fill_closed hs cv) (fill_closed hs cp),
        .inl ⟨n,rfl,bound,.of_gives gv⟩⟩⟩⟩

def branch (a b : Pattern) (v : Bool) : Assumption :=
  ⟨.op ``Nat.ble [a,b],DecideList.boolName v,[]⟩

theorem branch_ok {a b : Pattern} {i j : Nat} {cs : Case} {v : Bool}
    (tail : Soundness.holds c.model (fun _ => t) cs)
    (x : Computes c.model (fill (fun _ => t) a) i)
    (y : Computes c.model (fill (fun _ => t) b) j) (eq : decide (i ≤ j) = v) :
    Soundness.holds c.model (fun _ => t) (branch a b v :: cs) := by
  subst v
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨_,le x y,fun _ => rfl⟩
  · exact tail _ hz

-- Follow the three comparisons in Nat.IsValidChar. Both invalid ranges
-- must produce a zero field, even when the input fits in UInt32.
def check (ctx : Model) : Bool := Id.run do
  let eval := Derive.run ctx.env ctx.maxBytes
  let some (.test ``Nat.ble [_,a]) := eval [] input | return false
  let l := [branch inc a false]
  let some (.test ``Nat.ble [b,_]) := eval l input | return false
  let some (.op ``Nat.succ [k]) := eval [] b | return false
  let m := branch b (.hole 0) true :: l
  let some (.test ``Nat.ble [_,d]) := eval m input | return false
  return decide (eval [] a = some (.num 55296)) && decide (eval [] k = some (.num 57343)) &&
    decide (eval [] d = some (.num 1114112)) &&
    field ctx [branch inc a true] (.call 0 []) &&
    field ctx (branch b (.hole 0) false :: l) (.num 0) &&
    field ctx (branch inc d true :: m) (.call 0 []) &&
    field ctx (branch inc d false :: m) (.num 0)

theorem nextLimit (limit : EnoughBytes c) (bound : Scalar.bounded n) :
    Spec.numBytes (n+1) ≤ c.limit := by
  have hn := (bounded_iff n).mp bound
  have h : (n+1).log2 < Scalar.maxBits+1 := by
    apply (Nat.log2_lt (Nat.succ_ne_zero n)).mpr
    rw [Nat.pow_succ]
    omega
  have lo : 2 ≤ Scalar.maxBits := by decide
  unfold EnoughBytes at limit
  unfold Spec.numBytes
  split <;> omega

theorem repr (ok : check c.model) (limit : EnoughBytes c) (bound : Scalar.bounded n)
    (hc : Closed t) (ret : Returns c t [] (.nat n)) (s : Store) :
    (ty.rep c).holds (.ctor ``Char.mk 0 #[.nat (Char.ofNat n).toNat,.erased],s)
      (.app (.const ``Char.ofNat 0) t) := by
  simp only [check, Id.run, pure] at ok
  split at ok <;> try contradiction
  rename_i a ha
  split at ok <;> try contradiction
  rename_i b _ hb
  split at ok <;> try contradiction
  rename_i k hk
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨na,nk⟩,nd⟩,low⟩,gap⟩,high⟩,past⟩ := ok
  let σ := fun _ : Nat => t
  have hs : ∀ i, Closed (σ i) := fun _ => hc
  have empty : Soundness.holds c.model σ [] := by simp [Soundness.holds]
  have x : Computes c.model (fill σ inc) (n+1) :=
    Soundness.Gives.step (inc_ok ret.gives (nextLimit limit bound))
  have y : Computes c.model (fill σ b) 57344 :=
    run_ok hs empty hk (inc_ok (const_num (ctx := c.model) hs nk) (limit.bound (a := 57344) (by decide)))
  have z : Computes c.model (fill σ (.hole 0)) n := ret.gives
  have valid : n.IsValidChar → (Char.ofNat n).toNat = n := by
    intro h
    rw [Char.ofNat,dite_eq_left h]
    rfl
  have invalid : ¬n.IsValidChar → (Char.ofNat n).toNat = 0 := by
    intro h
    rw [Char.ofNat,dite_eq_right h]
    rfl
  by_cases h : n < 55296
  · rw [valid (.inl h)]
    exact field_ok hc (branch_ok empty x (const_num (ctx := c.model) hs na) (decide_eq_true h)) low bound ret.gives s
  have l := branch_ok empty x (const_num (ctx := c.model) hs na) (decide_eq_false h)
  by_cases j : 57344 ≤ n
  · have m := branch_ok l y z (decide_eq_true j)
    by_cases q : n < 1114112
    · rw [valid (.inr ⟨j,q⟩)]
      exact field_ok hc (branch_ok m x (const_num (ctx := c.model) hs nd) (decide_eq_true q)) high bound ret.gives s
    · rw [invalid (by unfold Nat.IsValidChar; omega)]
      exact field_ok hc (branch_ok m x (const_num (ctx := c.model) hs nd) (decide_eq_false q)) past
        (by decide) ⟨0,fun _ _ => rfl⟩ s
  · rw [invalid (by unfold Nat.IsValidChar; omega)]
    exact field_ok hc (branch_ok l y z (decide_eq_false j)) gap (by decide) ⟨0,fun _ _ => rfl⟩ s

theorem code {p : Program} {Γ : List Slot} {i : Nat} {a : Expr} {x : Code}
    (link : GeneralLink p i ``Char.ofNat 1) (ok : check c.model)
    (arg : NatCode c p Γ x a .nat) :
    NatCode c p Γ (.call i #[x]) (.app (.const ``Char.ofNat []) a) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (arg.ready limit slots) valid .empty ?_
  intro v store valid strict hv
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (ty.rep c).holds (f.run #[v],store) _
  rcases hv with ⟨n,eq,bound,ret⟩ | ⟨why,eq⟩
  · change v = .nat n at eq
    subst v
    have run : f.run #[.nat n] = Value.ctor ``Char.mk 0 #[.nat (Char.ofNat n).toNat,.erased] :=
      ArrayEdit.linked hf rfl
    rw [run]
    exact repr ok limit bound (ρ.read_closed a) ret store
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨``Char.ofNat,ArrayEdit.linked hf rfl⟩

end Character

end Lean.Kernel.VM.Refinement
