/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Types
import all Lean.Kernel.LAsm.Impl.Types
import all Lean.Kernel.LAsm.Types

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm

public section

/-- Power-of-two byte alignment (`1` through `4096`), sealed for future cap increases. -/
structure Align : Type where
  private mk ::
  private impl : Impl.Align

private def Align.decEq (a b : Align) : Decidable (a = b) :=
  if h : a.impl = b.impl then isTrue (by cases a; cases b; cases h; rfl)
  else isFalse fun heq => h (congrArg Align.impl heq)

private def Align.repr (a : Align) (_ : Nat) : Std.Format :=
  s!"Align.a{2 ^ a.impl.val.val}"

@[no_expose] instance : DecidableEq Align := Align.decEq
@[no_expose] instance : Repr Align := ⟨Align.repr⟩

namespace Align

def a1 : Align := ⟨⟨⟨0, by decide⟩⟩⟩
def a2 : Align := ⟨⟨⟨1, by decide⟩⟩⟩
def a4 : Align := ⟨⟨⟨2, by decide⟩⟩⟩
def a8 : Align := ⟨⟨⟨3, by decide⟩⟩⟩
def a16 : Align := ⟨⟨⟨4, by decide⟩⟩⟩
def a32 : Align := ⟨⟨⟨5, by decide⟩⟩⟩
def a64 : Align := ⟨⟨⟨6, by decide⟩⟩⟩
def a128 : Align := ⟨⟨⟨7, by decide⟩⟩⟩
def a256 : Align := ⟨⟨⟨8, by decide⟩⟩⟩
def a512 : Align := ⟨⟨⟨9, by decide⟩⟩⟩
def a1024 : Align := ⟨⟨⟨10, by decide⟩⟩⟩
def a2048 : Align := ⟨⟨⟨11, by decide⟩⟩⟩
def a4096 : Align := ⟨⟨⟨12, by decide⟩⟩⟩

def ofMemWidth (w : MemWidth) : Align :=
  match w.impl with
  | .W8 => .a1
  | .W16 => .a2
  | .W32 => .a4
  | .W64 => .a8

private def log2 (a : Align) : Nat := a.impl.val.val
def bytes (a : Align) : Nat := 2 ^ a.impl.val.val

@[simp] theorem bytes_a1 : a1.bytes = 1 := by rfl
@[simp] theorem bytes_a2 : a2.bytes = 2 := by rfl
@[simp] theorem bytes_a4 : a4.bytes = 4 := by rfl
@[simp] theorem bytes_a8 : a8.bytes = 8 := by rfl
@[simp] theorem bytes_a16 : a16.bytes = 16 := by rfl
@[simp] theorem bytes_a32 : a32.bytes = 32 := by rfl
@[simp] theorem bytes_a64 : a64.bytes = 64 := by rfl
@[simp] theorem bytes_a128 : a128.bytes = 128 := by rfl
@[simp] theorem bytes_a256 : a256.bytes = 256 := by rfl
@[simp] theorem bytes_a512 : a512.bytes = 512 := by rfl
@[simp] theorem bytes_a1024 : a1024.bytes = 1024 := by rfl
@[simp] theorem bytes_a2048 : a2048.bytes = 2048 := by rfl
@[simp] theorem bytes_a4096 : a4096.bytes = 4096 := by rfl

private theorem two_pow_isPowerOfTwo : ∀ k : Nat, (2 ^ k).IsPowerOfTwo
  | 0 => Nat.isPowerOfTwo_one
  | k + 1 => Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo (two_pow_isPowerOfTwo k)

private theorem bytes_eq_two_pow_log2 (a : Align) : a.bytes = 2 ^ a.log2 := by rfl

theorem bytes_pos (a : Align) : 0 < a.bytes := by
  rw [a.bytes_eq_two_pow_log2]; exact Nat.two_pow_pos a.log2

theorem bytes_isPowerOfTwo (a : Align) : a.bytes.IsPowerOfTwo := by
  rw [a.bytes_eq_two_pow_log2]; exact two_pow_isPowerOfTwo a.log2

theorem bytes_dvd_of_le {a b : Align} (h : a.bytes ≤ b.bytes) : a.bytes ∣ b.bytes := by
  rw [a.bytes_eq_two_pow_log2, b.bytes_eq_two_pow_log2] at h ⊢
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp h)

private theorem log2_le_12 (a : Align) : a.log2 ≤ 12 := Nat.le_of_lt_succ a.impl.val.isLt

private theorem bytes_le_4096 (a : Align) : a.bytes ≤ 4096 :=
  Nat.pow_le_pow_right (by decide) a.log2_le_12

private theorem bytes_dvd_4096 (a : Align) : a.bytes ∣ 4096 := Nat.pow_dvd_pow 2 a.log2_le_12

theorem bytes_lt_two_pow (a : Align) (w : AddrWidth) : a.bytes < 2 ^ w.bits := by
  cases w <;> exact Nat.lt_of_le_of_lt a.bytes_le_4096 (by decide)

@[simp] theorem ofMemWidth_W8 : Align.ofMemWidth .W8 = .a1 := by rfl
@[simp] theorem ofMemWidth_W16 : Align.ofMemWidth .W16 = .a2 := by rfl
@[simp] theorem ofMemWidth_W32 : Align.ofMemWidth .W32 = .a4 := by rfl
@[simp] theorem ofMemWidth_W64 : Align.ofMemWidth .W64 = .a8 := by rfl

@[simp] theorem bytes_ofMemWidth (w : MemWidth) : (Align.ofMemWidth w).bytes = w.bytes := by
  rcases w with ⟨w⟩; cases w <;> rfl

end Align

end

@[expose] public section

instance : Coe MemWidth Align where coe := Align.ofMemWidth

end

end Lean.Kernel.LAsm
