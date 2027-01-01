/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic

/-! Basic infrastructure around scalar values in LCNF. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-- All of the scalar types currently supported by the compiler. -/
inductive ScalarTy where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float
  | float32
deriving DecidableEq, Repr, Inhabited

/-- The width of each type in bits. -/
def ScalarTy.width : ScalarTy → Nat
  | .uint8 => 8
  | .uint16 => 16
  | .uint32 => 32
  | .uint64 => 64
  | .usize => System.Platform.numBits
  | .float => 64
  | .float32 => 32

/-- How many bytes each type consumes. -/
def ScalarTy.bytes (t : ScalarTy) : Nat := t.width / 8

theorem ScalarTy.bytes_pos (t : ScalarTy) : 0 < t.bytes := by
  cases t <;> simp [ScalarTy.bytes, ScalarTy.width]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- Conversion from LCNF impure types to `ScalarTy`. -/
def ScalarTy.ofExpr? (e : Expr) : Option ScalarTy :=
  match e with
  | ImpureType.uint8 => some .uint8
  | ImpureType.uint16 => some .uint16
  | ImpureType.uint32 => some .uint32
  | ImpureType.uint64 => some .uint64
  | ImpureType.usize => some .usize
  | ImpureType.float => some .float
  | ImpureType.float32 => some .float32
  | _ => none

/-- Representation of scalar values as stored in the scalar area of a constructor object. -/
abbrev ScalarVal := (t : ScalarTy) × BitVec t.width

def ScalarVal.ofNat (t : ScalarTy) (n : Nat) : ScalarVal := ⟨t, BitVec.ofNat t.width n⟩

/--
The scalar area in a constructor object. At the C level this is simply a collection of bytes for
`sset` to write into. We model it a little stronger than that whereby it is a collection of offsets
with data written to these offsets. The semantics then forbid doing things like reading the
individual bytes of a `UInt32`. We do this in order to avoid talking about byte orderings etc. at
this point in the compiler. If it turns out to be useful later on we can relax these restrictions.
-/
@[ext]
structure ScalarArea where
  /-- The size of the area in bytes. -/
  size : Nat
  /-- The entries as a map from offsets to values. Reading a `none` is UB. -/
  entries : Nat → Option ScalarVal
deriving Inhabited

/-- The empty scalar area. -/
def ScalarArea.empty (size : Nat) : ScalarArea := ⟨size, fun _ => none⟩

/--
Overwrite an offset in the scalar area. Note that this also overwrites conflicting previous offsets.
This behavior is necessary as `reuse` gets access to a previous scalar area and might apply a
different scalar layout to it.
-/
def ScalarArea.write (m : ScalarArea) (off : Nat) (v : ScalarVal) : ScalarArea where
  size := m.size
  entries o :=
    if o = off then
      some v
    else
      match m.entries o with
      | some w => if o + w.1.bytes ≤ off ∨ off + v.1.bytes ≤ o then some w else none
      | none => none

/--
Read data of type `t` at `offset` in `m`. If the type is a mismatch or the offset does not align
precisely with a previous `ScalarArea.write` this is UB.
-/
def ScalarArea.read? (m : ScalarArea) (offset : Nat) (t : ScalarTy) : Option (BitVec t.width) :=
  match m.entries offset with
  | some ⟨t', v⟩ => if h : t' = t then some (h ▸ v) else none
  | none => none

abbrev USizeVal := BitVec System.Platform.numBits

/-- Restrictions on the `ScalarArea` of a constructor object. -/
def ScalarArea.WF (m : ScalarArea) : Prop :=
  -- All entries remain in bounds of the size of the area.
  (∀ o sv, m.entries o = some sv → o + sv.1.bytes ≤ m.size)
    -- None of the entries overlap.
    ∧ ∀ o₁ o₂ sv₁ sv₂,
      m.entries o₁ = some sv₁ → m.entries o₂ = some sv₂ → o₁ ≠ o₂
        → o₁ + sv₁.1.bytes ≤ o₂ ∨ o₂ + sv₂.1.bytes ≤ o₁

theorem ScalarArea.WF.empty (size : Nat) : (ScalarArea.empty size).WF :=
  ⟨fun _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩

end Lean.Compiler.LCNF.Sem
