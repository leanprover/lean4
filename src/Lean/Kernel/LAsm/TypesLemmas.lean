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

@[simp] theorem AluWidth.bytes_W32 : AluWidth.W32.bytes = 4 := rfl
@[simp] theorem AluWidth.bytes_W64 : AluWidth.W64.bytes = 8 := rfl
@[simp] theorem AluWidth.bits_W32 : AluWidth.W32.bits = 32 := rfl
@[simp] theorem AluWidth.bits_W64 : AluWidth.W64.bits = 64 := rfl

@[simp] theorem AddrWidth.bytes_W32 : AddrWidth.W32.bytes = 4 := rfl
@[simp] theorem AddrWidth.bytes_W64 : AddrWidth.W64.bytes = 8 := rfl
@[simp] theorem AddrWidth.bits_W32 : AddrWidth.W32.bits = 32 := rfl
@[simp] theorem AddrWidth.bits_W64 : AddrWidth.W64.bits = 64 := rfl

theorem AluWidth.bytes_pos (w : AluWidth) : 0 < w.bytes := by cases w <;> decide
theorem AluWidth.bits_pos (w : AluWidth) : 0 < w.bits := by cases w <;> decide
theorem AluWidth.thirtytwo_le_bits (w : AluWidth) : 32 ≤ w.bits := by cases w <;> decide

theorem AddrWidth.bytes_pos (w : AddrWidth) : 0 < w.bytes := by cases w <;> decide
theorem AddrWidth.bits_pos (w : AddrWidth) : 0 < w.bits := by cases w <;> decide
theorem AddrWidth.thirtytwo_le_bits (w : AddrWidth) : 32 ≤ w.bits := by cases w <;> decide

theorem DataWidth.bytes_pos (w : DataWidth) : 0 < w.bytes := by rcases w with ⟨w⟩; exact w.bytes_pos
theorem DataWidth.bits_pos (w : DataWidth) : 0 < w.bits := by rcases w with ⟨w⟩; exact w.bits_pos

@[simp] theorem fns.get_zero {fn : List Ty → List Ty → Type} {as rs : List Ty}
    {sig : List FnTy} (f : fn as rs) (fs : fns fn sig) :
    fns.get (sig := (as, rs) :: sig) (f, fs) (0 : Fin ((as, rs) :: sig).length) = f := rfl

@[simp] theorem fns.get_succ {fn : List Ty → List Ty → Type} {as₀ rs₀ : List Ty}
    {sig : List FnTy} (f : fn as₀ rs₀) (fs : fns fn sig) (i : Fin sig.length) :
    fns.get (sig := (as₀, rs₀) :: sig) (f, fs) i.succ = fns.get fs i := rfl

namespace MemWidth

theorem bits_eq_eight_mul_bytes (w : MemWidth) : w.bits = 8 * w.bytes := by rfl

@[simp] theorem ofData_W32 : MemWidth.ofData .W32 = .W32 := by rfl
@[simp] theorem ofData_W64 : MemWidth.ofData .W64 = .W64 := by rfl

@[simp] theorem bytes_W8 : MemWidth.W8.bytes = 1 := by rfl
@[simp] theorem bytes_W16 : MemWidth.W16.bytes = 2 := by rfl
@[simp] theorem bytes_W32 : MemWidth.W32.bytes = 4 := by rfl
@[simp] theorem bytes_W64 : MemWidth.W64.bytes = 8 := by rfl

@[simp] theorem bits_W8 : MemWidth.W8.bits = 8 := by rfl
@[simp] theorem bits_W16 : MemWidth.W16.bits = 16 := by rfl
@[simp] theorem bits_W32 : MemWidth.W32.bits = 32 := by rfl
@[simp] theorem bits_W64 : MemWidth.W64.bits = 64 := by rfl

@[simp] theorem bytes_ofData (w : DataWidth) : (MemWidth.ofData w).bytes = w.bytes := by
  rcases w with ⟨w⟩; cases w <;> rfl

@[simp] theorem bits_ofData (w : DataWidth) : (MemWidth.ofData w).bits = w.bits := by
  rcases w with ⟨w⟩; cases w <;> rfl

theorem bytes_pos (w : MemWidth) : 0 < w.bytes := by
  rcases w with ⟨w⟩; cases w <;> decide

theorem bits_pos (w : MemWidth) : 0 < w.bits := by
  rcases w with ⟨w⟩; cases w <;> decide

theorem bytes_le_two_pow (w : MemWidth) (aw : AddrWidth) : w.bytes ≤ 2 ^ aw.bits := by
  rcases w with ⟨w⟩; cases w <;> cases aw <;> decide

end MemWidth

@[simp]
theorem Arg.eval_var {L : List Ty → Type} {F : List Ty → List Ty → Type} {t : Ty}
    (v : t.Interp) :
    (Arg.var (var := .interp L F) v).eval = v := rfl

@[simp]
theorem Arg.eval_imm {L : List Ty → Type} {F : List Ty → List Ty → Type} {t : Ty}
    (c : t.Interp) :
    (Arg.imm (var := .interp L F) c).eval = c := rfl

@[simp high]
theorem evalArgs_varArgs {L : List Ty → Type} {F : List Ty → List Ty → Type} :
    {l : List Ty} → (vs : vars Ty.Interp l) →
    evalArgs (varArgs (var := .interp L F) vs) = vs
  | [], () => rfl
  | _ :: _, (_, vs) => congrArg (Prod.mk _) (evalArgs_varArgs vs)

end

end Lean.Kernel.LAsm
