/-!
Regression tests for #15037: instance binder names in pretty printed lambdas.
-/

set_option linter.unusedVariables false

class A where
  val : Bool

class B [A] where
  val : Bool

/-! An unused instance binder prints without a name. -/
def unused := fun [inst : A] => true

/--
info: def unused : [inst : A] → Bool :=
fun [A] => true
-/
#guard_msgs in
set_option pp.explicit true in
#print unused

/-! An instance binder used only in a later binder's type prints with its name. -/
def usedInBinder := fun [inst : A] (b : B) => true

/--
info: def usedInBinder : [inst : A] → @B inst → Bool :=
fun [inst : A] (b : @B inst) => true
-/
#guard_msgs in
set_option pp.explicit true in
set_option pp.funBinderTypes true in
#print usedInBinder

/-! An instance binder used only in the body prints with its name. -/
def usedInBody := fun [inst : A] => A.val

/--
info: def usedInBody : [inst : A] → Bool :=
fun [inst : A] => @A.val inst
-/
#guard_msgs in
set_option pp.explicit true in
#print usedInBody
