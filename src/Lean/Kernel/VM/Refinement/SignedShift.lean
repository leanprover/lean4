/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Signed
import all Lean.Kernel.VM.Refinement.Order
import all Lean.Kernel.VM.Refinement.OrderProofs
import all Lean.Kernel.VM.Refinement.Integer
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.DefinitionCheck

/-!
Derive conversion from signed integers modulo 2^n. For a negative input
-(x+1), the nonnegative remainder is 2^n - ((x % 2^n) + 1).
-/
namespace Lean.Kernel.VM.Refinement.Word.SignedShift
open Lean Derive Wrapper
open Integer.Order (cap view view_ok)
open Soundness (Closed Gives fill run_ok holds slots slots_closed)

def input : Pattern := .app (.app (.const ``BitVec.ofInt 0) (.hole 0)) (.hole 1)
def modulus : Pattern := .app (.const ``Int.natAbs 0) (.app (.const ``Int.ofNat 0) Signed.size)
def rem := Ranges.op ``HMod.hMod ``instHMod ``Nat.instMod (.hole 2) modulus
def inc : Pattern := .app (.const ``Nat.succ 0) rem

def facts (neg : Bool) : Case := [⟨.call 1 [],Integer.ctor neg,[.hole 2]⟩]
def zero : Case := ⟨.op ``Nat.sub [inc,modulus],``Nat.zero,[]⟩ :: facts true

structure Valid (c : Context) (p : Pattern) : Prop where
  extract : Wrapper.extract c [bv,fin] input = some p
  width : checkPow c (.hole 0) modulus
  pos : view c (facts false) p = some (.op ``Nat.mod [.hole 2,modulus])
  neg : view c zero p = some (.op ``Nat.sub [modulus,inc])
  mod : view c [] rem = some (.op ``Nat.mod [.hole 2,modulus])

def check (c : Context) : Option {p // Valid c p} := do
  match ex : Wrapper.extract c [bv,fin] input with
  | none => none
  | some p =>
    if ok : checkPow c (.hole 0) modulus ∧
        view c (facts false) p = some (.op ``Nat.mod [.hole 2,modulus]) ∧
        view c zero p = some (.op ``Nat.sub [modulus,inc]) ∧
        view c [] rem = some (.op ``Nat.mod [.hole 2,modulus]) then
      return ⟨p,ex,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
    else none

variable {c : Context} {σ : Nat → Spec.Term} {n i x : Nat} {s : Store} {p : Pattern}
    {width arg a : Spec.Term} {k : Int}

theorem negative :
    (BitVec.ofInt n (.negSucc x)).toNat = 2^n - (x % 2^n+1) := by
  change (Int.subNatNat (2^n) (x % 2^n+1)).toNat = _
  unfold Int.subNatNat
  rw [Nat.sub_eq_zero_of_le (Nat.mod_lt x (Nat.two_pow_pos n))]
  rfl

theorem Valid.wrap (ok : Valid c p) (limit : EnoughBytes c)
    (cl : ∀ i, Closed (σ i)) (small : n ≤ Scalar.maxBits)
    (len : Returns c (σ 0) [] (.nat n))
    (obj : Returns c (σ 1) [] (.ctor (intCtor k) [σ 2]))
    (field : Returns c (σ 2) [] (.nat (intField k))) :
    (ty.rep c).holds (.nat (BitVec.ofInt n k).toNat,s) (fill σ input) := by
  have pow := Word.power limit small ok.width cl len
  have sizeBound : 2^n ≤ cap := Nat.pow_le_pow_right (by decide) small
  have modBound := Nat.mod_lt (intField k) (Nat.two_pow_pos n)
  have bound : intField k % 2^n < cap := Nat.lt_of_lt_of_le modBound sizeBound
  have mod : Returns c (bin ``Nat.mod (σ 2) (fill σ modulus)) [] (.nat (intField k % 2^n)) :=
    .binary (op := fun a b => Spec.numeral c.limit (a%b)) rfl field pow
      (Integer.Order.numeral limit (Nat.le_of_lt bound))
  have obs : holds c.model σ (facts (Integer.sign k)) := by
    intro item member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨_,obj.gives,fun _ => by cases k <;> rfl⟩
  apply Wrapper.pack (P := NatRep c) (v := .nat _) (s := s) ok.extract cl
  cases k with
  | ofNat x =>
    exact .inl ⟨x%2^n,rfl,(bounded_iff _).2 bound,view_ok cl obs ok.pos mod.unapp.unapp.gives⟩
  | negSucc x =>
    change x % 2^n + 1 ≤ 2^n at modBound
    have r : Returns c (fill σ rem) [] (.nat (x % 2^n)) :=
      view_ok cl (by simp [holds]) ok.mod mod.unapp.unapp.gives
    have plus := Integer.Order.succ limit r bound
    have diff : Returns c (bin ``Nat.sub (fill σ inc) (fill σ modulus)) [] (.nat (x % 2^n + 1 - 2^n)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl plus pow
        (Integer.Order.numeral limit (Nat.le_trans (Nat.sub_le ..) bound))
    rw [Nat.sub_eq_zero_of_le modBound] at diff
    have valid : holds c.model σ zero := by
      intro item member
      rcases List.mem_cons.mp member with rfl|member
      · exact ⟨_,diff.unapp.unapp.gives,fun _ => rfl⟩
      · exact obs _ member
    have fit : 2^n - (x % 2^n + 1) < cap := by omega
    have out : Returns c (bin ``Nat.sub (fill σ modulus) (fill σ inc)) [] (.nat (2^n - (x % 2^n+1))) :=
      .binary (op := fun a b => Spec.numeral c.limit (a-b)) rfl pow plus
        (Integer.Order.numeral limit (Nat.le_of_lt fit))
    rw [negative]
    exact .inl ⟨_,rfl,(bounded_iff _).2 fit,view_ok cl valid ok.neg out.unapp.unapp.gives⟩

theorem Valid.convert (ok : Valid c p) (limit : EnoughBytes c)
    (cw : Closed width) (ca : Closed arg) (len : Returns c width [] (.nat n))
    (src : (IntRep c).holds (.int k,s) arg) :
    (ty.rep c).holds (Scalar.fromInt n k,s) (bin ``BitVec.ofInt width arg) := by
  rcases src with ⟨_,eq,_,field,cf,obj,val⟩|⟨_,eq⟩
  · cases eq
    unfold Scalar.fromInt
    split
    · exact ok.wrap limit (slots_closed cw ca cf ca ca ca ca) ‹_› len obj val
    · exact ty.stuck _ _ _ _
  · contradiction

def shift : Pattern :=
  .app (.app (.app (.app (.app (.app (.const ``HShiftRight.hShiftRight 3)
    (.const ``Int 0)) (.const ``Nat 0)) (.const ``Int 0)) (.const ``Int.instHShiftRightNat 0))
    (.hole 1)) (.hole 3)

def natural := Ranges.op ``HShiftRight.hShiftRight ``instHShiftRightOfShiftRight
    ``Nat.instShiftRight (.hole 2) (.hole 3)

def right (t u : Spec.Term) : Spec.Term :=
  .app (.app (.app (.app (.app (.app (.const ``HShiftRight.hShiftRight 3)
    (.const ``Int 0)) (.const ``Nat 0)) (.const ``Int 0)) (.const ``Int.instHShiftRightNat 0)) t) u

structure Shift (c : Context) : Prop where
  pos : view c (facts false) shift = some (.ctor ``Int.ofNat [natural])
  neg : view c (facts true) shift = some (.ctor ``Int.negSucc [natural])
  nat : view c [] natural = some (.op ``Nat.shiftRight [.hole 2,.hole 3])

def checkShift (c : Context) : Option (PLift (Shift c)) := do
  if ok : view c (facts false) shift = some (.ctor ``Int.ofNat [natural]) ∧
      view c (facts true) shift = some (.ctor ``Int.negSucc [natural]) ∧
      view c [] natural = some (.op ``Nat.shiftRight [.hole 2,.hole 3]) then
    return ⟨⟨ok.1,ok.2.1,ok.2.2⟩⟩
  else none

theorem Shift.int (ok : Shift c) (limit : EnoughBytes c)
    (ca : Closed arg) (ci : Closed a) (count : Returns c a [] (.nat i))
    (src : (IntRep c).holds (.int k,s) arg) :
    (IntRep c).holds (.int (k >>> i),s) (right arg a) := by
  rcases src with ⟨_,eq,small,field,cf,obj,val⟩|⟨_,eq⟩
  · cases eq
    let σ := slots a arg field a a a a
    have cl : ∀ i, Closed (σ i) := slots_closed ci ca cf ci ci ci ci
    have fit : Scalar.bounded (intField k >>> i) := (bounded_iff _).2
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Integer.Order.field_bound small))
    have step : Returns c (bin ``Nat.shiftRight field a) [] (.nat (intField k >>> i)) :=
      .binary (op := fun a b => Spec.numeral c.limit (a >>> b)) rfl val count (numeral_ok limit fit)
    have ret : Returns c (fill σ natural) [] (.nat (intField k >>> i)) :=
      view_ok cl (by simp [holds]) ok.nat step.unapp.unapp.gives
    have obs : holds c.model σ (facts (Integer.sign k)) := by
      intro item member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_,obj.gives,fun _ => by cases k <;> rfl⟩
    have bound : Scalar.bounded (k >>> i).natAbs := by
      apply bounded_of_le small
      cases k with
      | ofNat x => exact Nat.shiftRight_le ..
      | negSucc x => exact Nat.succ_le_succ (Nat.shiftRight_le ..)
    refine .inl ⟨_,rfl,bound,_,Soundness.fill_closed cl (by decide : natural.bounded 0),?_⟩
    cases k with
    | ofNat => exact ⟨view_ok cl obs ok.pos ⟨0,fun _ _ => rfl⟩,ret⟩
    | negSucc => exact ⟨view_ok cl obs ok.neg ⟨0,fun _ _ => rfl⟩,ret⟩
  · contradiction

def signBody : Spec.Term := .lam (.lam (.lam
  (bin ``BitVec.ofInt (.var 1) (bin ``BitVec.toInt (.var 2) (.var 0)))))
def shiftBody : Spec.Term := .lam (.lam (.lam
  (bin ``BitVec.ofInt (.var 2) (right (bin ``BitVec.toInt (.var 2) (.var 1)) (.var 0)))))

structure Rules (c : Context) (p : Pattern) : Prop where
  signed : Signed.Valid c
  mod : Valid c p
  shift : Shift c
  signDef : Definition c.env ``BitVec.signExtend 0 signBody
  shiftDef : Definition c.env ``BitVec.sshiftRight 0 shiftBody

def rules (c : Context) (read := Signed.check c) (write := check c) :
    Option {p // Rules c p} := do
  let signed ← read
  let mod ← write
  let shift ← checkShift c
  let signDef ← Definition.checkBody c.env ``BitVec.signExtend 0 signBody
  let shiftDef ← Definition.checkBody c.env ``BitVec.sshiftRight 0 shiftBody
  return ⟨mod.val,signed.down,mod.property,shift.down,signDef.down,shiftDef.down⟩

theorem Rules.eval (rules : Rules c p) (limit : EnoughBytes c)
    (small : n ≤ Scalar.maxBits) (cw : Closed width) (ca : Closed arg) (ci : Closed a)
    (len : Returns c width [] (.nat n)) (count : Returns c a [] (.nat i))
    (src : (ty.rep c).holds (.nat x,s) arg) :
    (ty.rep c).holds (Scalar.fromInt i (Scalar.signed n x),s)
      (.app (bin ``BitVec.signExtend width a) arg) ∧
    (ty.rep c).holds (Scalar.fromInt n (Scalar.signed n x >>> i),s)
      (.app (bin ``BitVec.sshiftRight width arg) a) := by
  obtain ⟨_,eq,res⟩ := rules.signed.convert limit small cw ca len src (by intro _ h; contradiction)
  cases eq
  have ct : Closed (bin ``BitVec.toInt width arg) := by
    intro x k
    simp only [bin,Spec.subst,cw x k,ca x k]
  constructor
  · have red := ((Reduces.pair (x := width) (y := a)
      (rules.signDef.reduces (c := c) rfl)).app arg).trans Reduces.raw
    apply (ty.rep c).expand red
    simp only [bin,Spec.subst,BEq.rfl,ite_true,show (0 == (1 : Nat)) = false from rfl,
      show (0 == (2 : Nat)) = false from rfl,show (1 == (2 : Nat)) = false from rfl,
      Bool.false_eq_true,ite_false,cw a 1,cw arg 0,ci arg 0]
    exact rules.mod.convert limit ci ct count res
  · have red := ((Reduces.pair (x := width) (y := arg)
      (rules.shiftDef.reduces (c := c) rfl)).app a).trans Reduces.raw
    apply (ty.rep c).expand red
    simp only [bin,right,Spec.subst,BEq.rfl,ite_true,show (0 == (1 : Nat)) = false from rfl,
      show (0 == (2 : Nat)) = false from rfl,show (1 == (2 : Nat)) = false from rfl,
      Bool.false_eq_true,ite_false,cw arg 1,cw a 0,ca a 0]
    have closed : Closed (right (bin ``BitVec.toInt width arg) a) := by
      intro x k
      simp only [right,Spec.subst,ct x k,ci x k]
    exact rules.mod.convert limit cw closed len (rules.shift.int limit ct ci count res)

end Lean.Kernel.VM.Refinement.Word.SignedShift
