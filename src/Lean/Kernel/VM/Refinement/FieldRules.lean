/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar

/-! The representation of constructor fields in the VM. -/

namespace Lean.Kernel.VM.Refinement
open Lean

structure FieldRules (p : Program) : Prop where
  stuck : ∀ n e, p.fields? n (.stuck e) = none
  fin : ∀ i, p.fields? ``Fin (.nat i) = some (``Fin.mk, #[.nat i, .erased])
  scalar : ∀ ind i ctor, ind ≠ ``Nat → scalarFields? ind (.nat i) = some (ctor, #[.nat i]) →
    p.fields? ind (.nat i) = some (ctor, #[.nat i])
  zero : p.fields? ``Nat (.nat 0) = some (``Nat.zero, #[])
  succ : ∀ i, p.fields? ``Nat (.nat (i+1)) = some (``Nat.succ, #[.nat i])
  array : ∀ xs, p.fields? ``Array (.array xs) = some (``Array.mk, #[listOfArray xs])
  chunk : ∀ vs i tail n fs, (Value.chunk vs i tail).consView = .ctor n 1 fs →
    p.fields? ``List (.chunk vs i tail) = some (n,fs)
  bytes : ∀ b, p.fields? ``ByteArray (.bytes b) = some (``ByteArray.mk, #[.array (unpack b)])
  string : ∀ x, p.fields? ``String (.str x) = some (``String.ofByteArray, #[.bytes x.toUTF8,.erased])
  integer : ∀ i, p.fields? ``Int (.int i) = some (intCtor i, #[.nat (intField i)])

theorem FieldRules.ofFields {p : Program}
    (eq : p.fields? = Lean.Kernel.VM.fields) : FieldRules p := by
  constructor <;> rw [eq]
  · intro n reason; simp [fields, scalarFields?, arrayFields?]
  · exact fun _ => rfl
  · intro ind i ctor ne h; cases i <;> simp [fields, ne, h]
  · rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro _ _ _ _ _ h; simp [fields,h]
  · exact fun _ => rfl
  · exact fun _ => rfl
  · intro i; cases i <;> rfl

end Lean.Kernel.VM.Refinement
