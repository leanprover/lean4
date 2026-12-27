/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Symbolic
import all Lean.Kernel.Nbe.Derive

/-!
Derive string equality on nonempty literals. The first byte is compared
by `instDecidableEqList`, the remaining bytes by `List.beq`. Check the
transports in the positive branch against the two equal byte lists.
-/

namespace Lean.Kernel.Nbe.Machine.ByteEq
open Derive

def decode (i : Nat) : Case :=
  [⟨.call i [], ``String.ofByteArray, [.hole (i+2), .proj ``String 1 (.hole (i+12))]⟩,
   ⟨.call (i+2) [], ``ByteArray.mk, [.hole (i+4)]⟩,
   ⟨.call (i+4) [], ``Array.mk, [.hole (i+6)]⟩,
   ⟨.call (i+6) [], ``List.cons, [.app (.const ``UInt8.ofNat 0) (.hole (i+8)),.hole (i+10)]⟩]

def bytes : Pattern := .app (.app (.app (.app (.const ``instDecidableEqList 1)
  (.const ``UInt8 0)) (.const ``instDecidableEqUInt8 0)) (.hole 6)) (.hole 7)

def entry (name : Name) : Pattern := .app (.app (.const name 0) (.hole 0)) (.hole 1)

def byteInst : Pattern :=
  .app (.app (.const ``instBEqOfDecidableEq 1) (.const ``UInt8 0)) (.const ``instDecidableEqUInt8 0)

def elem : Pattern :=
  .app (.app (.app (.app (.const ``BEq.beq 1) (.const ``UInt8 0)) byteInst)
    (.app (.const ``UInt8.ofNat 0) (.hole 8))) (.app (.const ``UInt8.ofNat 0) (.hole 9))

def byteCheck (ctx : Context) : Bool :=
  match run ctx.env ctx.maxBytes [] elem with
  | some (.op ``Nat.beq [l,r]) => ByteData.byte ctx l 8 && ByteData.byte ctx r 9
  | _ => false

def rest (b : Bool) : Assumption :=
  ⟨.apply ``List.beq 1 [.const ``UInt8 0, byteInst,.hole 10,.hole 11], DecideList.boolName b, []⟩

def conditions := decode 0 ++ decode 1

def bits (b : Bool) : Case :=
  ⟨.jump (.proj ``Decidable 0 bytes), DecideList.boolName b, []⟩ :: conditions

def equal (l r : Pattern) : Assumption := ⟨.op ``Nat.beq [l,r], ``Bool.true, []⟩

def castOK : Pattern → Pattern → Pattern → Bool
  | _, .hole 6, .hole 7 => true
  | .app (.app (.app (.const ``Eq _) _) _) _, _, _ => true
  | _, _, _ => false

def finish (ctx : Context) : Nat → Pattern → Bool
  | 0, p => DecideList.result true (run ctx.env ctx.maxBytes (bits true) p)
  | n+1, p =>
    match run ctx.env ctx.maxBytes (bits true) p with
    | some (.apply ``Eq.rec 2 (ty::x::_::v::y::_::as)) =>
      castOK ty x y && finish ctx n (as.foldl .app v)
    | _ => false

def check (ctx : Context) (name : Name) : Bool := Id.run do
  let some (.ctorInfo info) := ctx.env.find? ``Decidable.intro | return false
  let eval := run ctx.env ctx.maxBytes
  let some (.test ``Nat.beq [l,r]) := eval conditions bytes | return false
  let step := fun b => DecideList.result b (eval (rest b :: equal l r :: conditions) bytes)
  let diff : Assumption := ⟨.op ``Nat.beq [l,r], ``Bool.false, []⟩
  return (info.induct == ``Decidable && Spec.hasEqRec ctx.env && Spec.propConst ctx.env ``Eq 3) &&
    (ByteData.check ctx && byteCheck ctx && Equal.check ctx.env ctx.maxBytes ``List.beq 1) &&
    (ByteData.byte ctx l 8 && ByteData.byte ctx r 9) &&
    (step true && step false && DecideList.result false (eval (diff :: conditions) bytes)) &&
    (decide (eval [] (.const ``Bool.true 0) = some (.ctor ``Bool.true [])) &&
     decide (eval [] (.const ``Bool.false 0) = some (.ctor ``Bool.false []))) &&
    DecideList.result false (eval (bits false) (entry name)) && finish ctx 3 (entry name)

def scan (x y : ByteArray) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i =>
    match x[i]?, y[i]? with
    | some a, some b => a == b && scan x y n (i+1)
    | none, none => true
    | _, _ => false

def compare? (x y : String) : Option Bool := do
  let a ← x.toUTF8[0]?
  let b ← y.toUTF8[0]?
  guard (5 * x.toUTF8.size < Spec.maxDataChecks)
  let res := a == b && scan x.toUTF8 y.toUTF8 x.toUTF8.size 1
  guard (!res || decide (x.toUTF8 = y.toUTF8))
  return res

end Lean.Kernel.Nbe.Machine.ByteEq
