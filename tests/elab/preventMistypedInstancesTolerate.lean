import Lean

/-!
Tests that `backward.isDefEq.preventMistypedInstances` exempts the classes marked
`@[tolerate_mistyped_instances]`. `MyUnit` is a plain definition, so `D MyUnit` and `D Unit` agree
only at `.default` transparency.
-/

open Lean Meta

set_option backward.isDefEq.preventMistypedInstances true
set_option linter.deprecated.tolerateMistypedInstances false

def MyUnit := Unit

class D (α : Type) where
  val : Nat

instance iD : D MyUnit := ⟨1⟩

@[tolerate_mistyped_instances]
class L (α : Type) where
  val : Nat

instance iL : L MyUnit := ⟨1⟩

/-- Unifies a fresh metavariable of type `cls Unit` with the constant `inst`. -/
def assign (cls inst : Name) : MetaM Bool := do
  let m ← mkFreshExprMVar (mkApp (mkConst cls) (mkConst ``Unit))
  isDefEq m (mkConst inst)

/-- info: false -/
#guard_msgs in
#eval assign ``D ``iD

/-- info: true -/
#guard_msgs in
#eval assign ``L ``iL

/-! Without the option, `isDefEq` compares the types at `.default` transparency. -/

/-- info: true -/
#guard_msgs in
set_option backward.isDefEq.preventMistypedInstances false in
#eval assign ``D ``iD
