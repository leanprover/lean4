/-!
# Tests of `linter.coeFunBinders`
-/

set_option linter.coeFunBinders true

namespace Test6124
/-!
Lint for differences in binder kinds
https://github.com/leanprover/lean4/issues/6124
-/

structure Foo where app : ∀α:Type u, α → α
def foo := Foo.mk fun _ => id

/--
warning: `CoeFun` instance `instCoeFunFooForallForall` has a value whose type
  (α : Type u_1) → α → α
differs in binder kinds or optional/auto parameters from the type
  {α : Type u_1} → α → α
that appears in the type of the instance.

Differences in binder kinds can lead to differences in elaboration. Ensure the types agree to avoid confusion.

Note: This linter can be disabled with `set_option linter.coeFunBinders false`
-/
#guard_msgs in
local instance : CoeFun Foo fun _ => ∀{α}, α → α where
  coe := Foo.app

/-! No warning since the values agree. Note that the named argument is not being checked, even
though the expanded value won't accept an `(x := ...)` argument. -/
#guard_msgs in
set_option linter.coeFunBinders false in
local instance : CoeFun Foo fun _ => ∀{α}, (x : α) → α where
  coe := Foo.app

/-! Exact match, ok-/
local instance : CoeFun Foo fun _ => ∀α, α → α where
  coe := Foo.app

/-! Mismatch in optional parameter -/
/--
warning: `CoeFun` instance `instCoeFunFooForallForall_3` has a value whose type
  (α : Type) → α → α
differs in binder kinds or optional/auto parameters from the type
  (α : Type := Nat) → α → α
that appears in the type of the instance.

Differences in binder kinds can lead to differences in elaboration. Ensure the types agree to avoid confusion.

Note: This linter can be disabled with `set_option linter.coeFunBinders false`
-/
#guard_msgs in
local instance : CoeFun Foo fun _ => ∀(α := Nat), α → α where
  coe := Foo.app

end Test6124

namespace Test6124_alexkeizer

structure FunLike (α : Type) (β : α → Type) where
  f : {a : α} → β a → Nat

section
/--
warning: `CoeFun` instance `instCoeFunFunLikeForallForallNat` has a value whose type
  (x : α) → β x → Nat
differs in binder kinds or optional/auto parameters from the type
  {a : α} → β a → Nat
that appears in the type of the instance.

Differences in binder kinds can lead to differences in elaboration. Ensure the types agree to avoid confusion.

Note: This linter can be disabled with `set_option linter.coeFunBinders false`
-/
#guard_msgs in
local instance : CoeFun (FunLike α β) (fun _ => {a : α} → β a → Nat) where
  coe funLike _ b := funLike.f b

/-!
Demonstration of why this is a confusing instance: an unexpected application type mismatch.
-/
/--
error: Application type mismatch: The argument
  b
has type
  β a
but is expected to have type
  α
in the application
  (fun x b => funLike.f b) b
-/
#guard_msgs in
def FunLike.apply (funLike : FunLike α β) {a} (b : β a) : Nat :=
  funLike b
end

section
/-!
No linter warning since the value is equivalent to `coe := fun {funLike} => funLike.f`
-/
#guard_msgs in
local instance : CoeFun (FunLike α β) (fun _ => {a : α} → β a → Nat) where
  coe funLike := funLike.f
/-! Succeeds as expected -/
def FunLike.apply2 (funLike : FunLike α β) {a} (b : β a) : Nat :=
  funLike b
end

end Test6124_alexkeizer
