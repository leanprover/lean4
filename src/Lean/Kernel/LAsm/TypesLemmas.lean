module

public import LAsm.Types
import all LAsm.Impl.Types
import all LAsm.Types

namespace LAsm

public section

theorem AluWidth.bytes_pos (w : AluWidth) : 0 < w.bytes := by cases w <;> decide
theorem AluWidth.bits_pos (w : AluWidth) : 0 < w.bits := by cases w <;> decide
theorem AddrWidth.bytes_pos (w : AddrWidth) : 0 < w.bytes := by cases w <;> decide
theorem AddrWidth.bits_pos (w : AddrWidth) : 0 < w.bits := by cases w <;> decide
theorem DataWidth.bytes_pos (w : DataWidth) : 0 < w.bytes := by rcases w with ⟨w⟩; exact w.bytes_pos
theorem DataWidth.bits_pos (w : DataWidth) : 0 < w.bits := by rcases w with ⟨w⟩; exact w.bits_pos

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

end LAsm
