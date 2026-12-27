module
import Lean
import all Lean.Elab.Extra

/-! Test coercion search for binary operators whose operands have the same type constructor. -/

structure Indexed (n : Nat) where
  val : Nat

instance : Add (Indexed n) where
  add a b := ⟨a.val + b.val⟩

def x : Indexed 0 := ⟨1⟩
def y : Indexed 1 := ⟨2⟩

instance : HMul (Indexed 0) (Indexed 1) (Indexed 2) where
  hMul a b := ⟨a.val * b.val⟩

example : (x * y).val = 2 := rfl

section
local instance : Coe (Indexed 0) (Indexed 1) := ⟨fun a => ⟨a.val + 1⟩⟩
example : (x + y).val = 4 := rfl
example : (y + x).val = 4 := rfl
end

section
local instance : Coe (Indexed 0) (Option Nat) := ⟨fun a => some a.val⟩
local instance : Coe (Option Nat) (Indexed 1) := ⟨fun a => ⟨a.getD 0 + 2⟩⟩
example : (x + y).val = 5 := rfl
end

section
local instance : CoeHead (Indexed 1) (Indexed 0) := ⟨fun a => ⟨a.val + 3⟩⟩
example : (x + y).val = 6 := rfl
end

section
class ToOne (α : Type) where
  toOne : α → Indexed 1
local instance [ToOne α] : CoeOut α (Indexed 1) := ⟨ToOne.toOne⟩
local instance : ToOne (Indexed 0) := ⟨fun a => ⟨a.val + 4⟩⟩
example : (x + y).val = 7 := rfl
end

section
local instance : CoeTail (Indexed 0) (Indexed 1) := ⟨fun a => ⟨a.val + 5⟩⟩
example : (x + y).val = 8 := rfl
end

section
local instance : CoeTC (Indexed 0) (Indexed 1) := ⟨fun a => ⟨a.val + 6⟩⟩
example : (x + y).val = 9 := rfl
end

section
local instance (a : Indexed 0) : CoeDep (Indexed 0) a (Indexed 1) := ⟨⟨a.val + 7⟩⟩
example : (x + y).val = 10 := rfl
end

example [Coe (Indexed 0) (Indexed 1)] : Indexed 1 := x + y

open Lean Elab.Term.Op in
run_meta do
  let a := mkApp (mkConst ``Indexed) (mkRawNatLit 0)
  let b := mkApp (mkConst ``Indexed) (mkRawNatLit 1)
  if ← CoeSearch.possible a b then
    throwError "expected no coercion between distinct indices"

section
structure Intermediate (n : Nat) where
  val : Nat
abbrev Alias := Intermediate 2
local instance : Coe (Indexed 0) (Intermediate 2) := ⟨fun a => ⟨a.val + 2⟩⟩
local instance : CoeTail Alias (Indexed 1) := ⟨fun a => ⟨a.val + 6⟩⟩
example : (x + y).val = 11 := rfl
example : (y + x).val = 11 := rfl
end

section
local instance : Coe (Indexed 1) (Indexed 0) := ⟨fun a => ⟨a.val + 9⟩⟩
example : (x + y).val = 12 := rfl
example : (y + x).val = 12 := rfl
end

section
variable {n : Nat} [Coe (Indexed n) (Indexed 1)]
example (z : Indexed n) : Indexed 1 := z + y
end
