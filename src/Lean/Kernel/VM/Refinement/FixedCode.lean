/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.UnsignedOps
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Modular
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordCode
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-! Connect the word operation derived from the source with the primitive in the program. -/

namespace Lean.Kernel.VM.Refinement.Unsigned
open Lean Derive

inductive Binary where
  | word (op : ∀ w, Operation w)
  | plain (op : Plain)

def Binary.run (w : Width) : Binary → Nat → Nat → Value
  | .word op => (op w).run
  | .plain op => op.run

def Binary.check (op : Binary) : Context → Width → Pattern → Bool :=
  match op with
  | .word op => fun c w => (op w).check c
  | .plain op => fun c w => op.check c w.layers

theorem applyBinary {op : Binary} {c : Context} {w : Width} {ρ : Locals} {a b e : Expr}
    {pat : Pattern} {v u : Value} {s₁ s₂ : Store}
    (shape : InstanceOf e a b pat) (ok : op.check c w pat) (limit : EnoughBytes c)
    (hv : (w.ty.rep c).holds (v,s₁) (ρ.read a))
    (hu : (w.ty.rep c).holds (u,s₂) (ρ.read b)) :
    (w.ty.rep c).holds (binaryResult (fun x y => match x,y with
      | .nat x,.nat y => op.run w x y
      | _,_ => .stuck `expectedNat) v u,s₂) (ρ.read e) := by
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨r,rfl⟩ := dead
    exact w.ty.stuck _ _ _ _
  by_cases dead' : ∃ r, u = .stuck r
  · obtain ⟨r,rfl⟩ := dead'
    cases v <;> exact w.ty.stuck _ _ _ _
  obtain ⟨σ, cl, hx, hy, he⟩ := shape ρ
  rw [← hx] at hv
  rw [← hy] at hu
  rw [he]
  have va := fun (r : Name) (hr : v = .stuck r) => dead ⟨r, hr⟩
  have vb := fun (r : Name) (hr : u = .stuck r) => dead' ⟨r, hr⟩
  cases op with
  | word _ => exact Operation.sound ok limit cl hv hu va vb
  | plain op =>
    rw [Width.rep] at hv hu ⊢
    exact Plain.sound ok limit cl hv hu va vb

theorem codeBinary {op : Binary} {c : Context} {p : Program} {Γ : List Slot} {i : Nat} {w : Width}
    {x y : Code} {e a b : Expr} {pat : Pattern}
    (shape : InstanceOf e a b pat) (ok : op.check c w pat)
    (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.binary (op.run w)))
    (lhs : NatCode c p Γ x a w.ty) (rhs : NatCode c p Γ y b w.ty) :
    NatCode c p Γ (.call i #[x,y]) e w.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := w.ty) h (lhs.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := w.ty) h (rhs.ready limit bindings)) ?_
  exact fun _ _ _ _ hv hu => applyBinary (ρ := ρ) shape ok limit hv hu

theorem codeUnary {op : ∀ w, Operation w} {c : Context} {p : Program} {Γ : List Slot} {i : Nat}
    {w : Width} {x : Code} {f a : Expr}
    (ok : (op w).check c (.app (operator 0 f) (.hole 0)))
    (bound : i < p.decls.size)
    (impl : Implements p.decls[i]!.op (Scalar.unary fun x => (op w).run x x))
    (arg : NatCode c p Γ x a w.ty) : NatCode c p Γ (.call i #[x]) (.app f a) w.ty := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.unaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := w.ty) h (arg.ready limit bindings)) ?_
  intro v t hv
  by_cases dead : ∃ r, v = .stuck r
  · obtain ⟨_,rfl⟩ := dead
    exact w.ty.stuck _ _ _ _
  have live := fun (r : Name) (hr : v = .stuck r) => dead ⟨r, hr⟩
  have red := Operation.sound ok limit (holeValues_closed ρ a a) hv hv live live
  simp only [Soundness.fill,operator_fill] at red
  cases v <;> exact red

def w8 : Width := ⟨[⟨``UInt8,``UInt8.ofBitVec⟩],8⟩
def i8 : Width := ⟨[⟨``Int8,``Int8.ofUInt8⟩, ⟨``UInt8,``UInt8.ofBitVec⟩],8⟩
def w16 : Width := ⟨[⟨``UInt16,``UInt16.ofBitVec⟩],16⟩
def i16 : Width := ⟨[⟨``Int16,``Int16.ofUInt16⟩, ⟨``UInt16,``UInt16.ofBitVec⟩],16⟩
def w32 : Width := ⟨[⟨``UInt32,``UInt32.ofBitVec⟩],32⟩
def i32 : Width := ⟨[⟨``Int32,``Int32.ofUInt32⟩, ⟨``UInt32,``UInt32.ofBitVec⟩],32⟩
def w64 : Width := ⟨[⟨``UInt64,``UInt64.ofBitVec⟩],64⟩
def i64 : Width := ⟨[⟨``Int64,``Int64.ofUInt64⟩, ⟨``UInt64,``UInt64.ofBitVec⟩],64⟩

def binary? (n : Name) :
    Option {arg : Width × Binary // builtin? n = some (Scalar.binary (arg.2.run arg.1))} :=
  match n with
  | ``UInt8.add => some ⟨(w8,.word Operation.add),rfl⟩
  | ``Int8.add => some ⟨(i8,.word Operation.add),rfl⟩
  | ``UInt16.add => some ⟨(w16,.word Operation.add),rfl⟩
  | ``Int16.add => some ⟨(i16,.word Operation.add),rfl⟩
  | ``UInt32.add => some ⟨(w32,.word Operation.add),rfl⟩
  | ``Int32.add => some ⟨(i32,.word Operation.add),rfl⟩
  | ``UInt64.add => some ⟨(w64,.word Operation.add),rfl⟩
  | ``Int64.add => some ⟨(i64,.word Operation.add),rfl⟩
  | ``UInt8.sub => some ⟨(w8,.word Operation.sub),rfl⟩
  | ``Int8.sub => some ⟨(i8,.word Operation.sub),rfl⟩
  | ``UInt16.sub => some ⟨(w16,.word Operation.sub),rfl⟩
  | ``Int16.sub => some ⟨(i16,.word Operation.sub),rfl⟩
  | ``UInt32.sub => some ⟨(w32,.word Operation.sub),rfl⟩
  | ``Int32.sub => some ⟨(i32,.word Operation.sub),rfl⟩
  | ``UInt64.sub => some ⟨(w64,.word Operation.sub),rfl⟩
  | ``Int64.sub => some ⟨(i64,.word Operation.sub),rfl⟩
  | ``UInt8.mul => some ⟨(w8,.word Operation.mul),rfl⟩
  | ``Int8.mul => some ⟨(i8,.word Operation.mul),rfl⟩
  | ``UInt16.mul => some ⟨(w16,.word Operation.mul),rfl⟩
  | ``Int16.mul => some ⟨(i16,.word Operation.mul),rfl⟩
  | ``UInt32.mul => some ⟨(w32,.word Operation.mul),rfl⟩
  | ``Int32.mul => some ⟨(i32,.word Operation.mul),rfl⟩
  | ``UInt64.mul => some ⟨(w64,.word Operation.mul),rfl⟩
  | ``Int64.mul => some ⟨(i64,.word Operation.mul),rfl⟩
  | ``UInt8.shiftLeft => some ⟨(w8,.word Operation.shiftLeft),rfl⟩
  | ``UInt16.shiftLeft => some ⟨(w16,.word Operation.shiftLeft),rfl⟩
  | ``UInt32.shiftLeft => some ⟨(w32,.word Operation.shiftLeft),rfl⟩
  | ``UInt64.shiftLeft => some ⟨(w64,.word Operation.shiftLeft),rfl⟩
  | ``UInt8.shiftRight => some ⟨(w8,.word Operation.shiftRight),rfl⟩
  | ``UInt16.shiftRight => some ⟨(w16,.word Operation.shiftRight),rfl⟩
  | ``UInt32.shiftRight => some ⟨(w32,.word Operation.shiftRight),rfl⟩
  | ``UInt64.shiftRight => some ⟨(w64,.word Operation.shiftRight),rfl⟩
  | ``UInt8.land => some ⟨(w8,.plain .land),rfl⟩
  | ``Int8.land => some ⟨(i8,.plain .land),rfl⟩
  | ``UInt16.land => some ⟨(w16,.plain .land),rfl⟩
  | ``Int16.land => some ⟨(i16,.plain .land),rfl⟩
  | ``UInt32.land => some ⟨(w32,.plain .land),rfl⟩
  | ``Int32.land => some ⟨(i32,.plain .land),rfl⟩
  | ``UInt64.land => some ⟨(w64,.plain .land),rfl⟩
  | ``Int64.land => some ⟨(i64,.plain .land),rfl⟩
  | ``UInt8.lor => some ⟨(w8,.plain .lor),rfl⟩
  | ``Int8.lor => some ⟨(i8,.plain .lor),rfl⟩
  | ``UInt16.lor => some ⟨(w16,.plain .lor),rfl⟩
  | ``Int16.lor => some ⟨(i16,.plain .lor),rfl⟩
  | ``UInt32.lor => some ⟨(w32,.plain .lor),rfl⟩
  | ``Int32.lor => some ⟨(i32,.plain .lor),rfl⟩
  | ``UInt64.lor => some ⟨(w64,.plain .lor),rfl⟩
  | ``Int64.lor => some ⟨(i64,.plain .lor),rfl⟩
  | ``UInt8.xor => some ⟨(w8,.plain .xor),rfl⟩
  | ``Int8.xor => some ⟨(i8,.plain .xor),rfl⟩
  | ``UInt16.xor => some ⟨(w16,.plain .xor),rfl⟩
  | ``Int16.xor => some ⟨(i16,.plain .xor),rfl⟩
  | ``UInt32.xor => some ⟨(w32,.plain .xor),rfl⟩
  | ``Int32.xor => some ⟨(i32,.plain .xor),rfl⟩
  | ``UInt64.xor => some ⟨(w64,.plain .xor),rfl⟩
  | ``Int64.xor => some ⟨(i64,.plain .xor),rfl⟩
  | ``UInt8.mod => some ⟨(w8,.plain .mod),rfl⟩
  | ``UInt16.mod => some ⟨(w16,.plain .mod),rfl⟩
  | ``UInt32.mod => some ⟨(w32,.plain .mod),rfl⟩
  | ``UInt64.mod => some ⟨(w64,.plain .mod),rfl⟩
  | ``UInt8.div => some ⟨(w8,.plain .div),rfl⟩
  | ``UInt16.div => some ⟨(w16,.plain .div),rfl⟩
  | ``UInt32.div => some ⟨(w32,.plain .div),rfl⟩
  | ``UInt64.div => some ⟨(w64,.plain .div),rfl⟩
  | _ => none

def unary? (n : Name) :
    Option {arg : Width × (∀ w, Operation w) //
      builtin? n = some (Scalar.unary fun x => (arg.2 arg.1).run x x)} :=
  match n with
  | ``UInt8.neg => some ⟨(w8,Operation.neg),rfl⟩
  | ``Int8.neg => some ⟨(i8,Operation.neg),rfl⟩
  | ``UInt16.neg => some ⟨(w16,Operation.neg),rfl⟩
  | ``Int16.neg => some ⟨(i16,Operation.neg),rfl⟩
  | ``UInt32.neg => some ⟨(w32,Operation.neg),rfl⟩
  | ``Int32.neg => some ⟨(i32,Operation.neg),rfl⟩
  | ``UInt64.neg => some ⟨(w64,Operation.neg),rfl⟩
  | ``Int64.neg => some ⟨(i64,Operation.neg),rfl⟩
  | ``UInt8.complement => some ⟨(w8,Operation.complement),rfl⟩
  | ``Int8.complement => some ⟨(i8,Operation.complement),rfl⟩
  | ``UInt16.complement => some ⟨(w16,Operation.complement),rfl⟩
  | ``Int16.complement => some ⟨(i16,Operation.complement),rfl⟩
  | ``UInt32.complement => some ⟨(w32,Operation.complement),rfl⟩
  | ``Int32.complement => some ⟨(i32,Operation.complement),rfl⟩
  | ``UInt64.complement => some ⟨(w64,Operation.complement),rfl⟩
  | ``Int64.complement => some ⟨(i64,Operation.complement),rfl⟩
  | _ => none

end Lean.Kernel.VM.Refinement.Unsigned
