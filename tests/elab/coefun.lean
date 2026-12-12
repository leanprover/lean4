/-!
# Tests of CoeFun instances in app elaboration
-/


namespace Test6124
/-!
The app elaborator should make use of the type reported by the `CoeFun` instance
rather than the inferred type of the expanded value.

https://github.com/leanprover/lean4/issues/6124
-/

structure Foo where app : ∀α:Type u, (x : α) → α

def foo := Foo.mk fun _ => id

instance : CoeFun Foo fun _ => ∀{α}, α → α where
  coe := Foo.app

/-- info: foo.app Type Nat : Type -/
#guard_msgs in #check foo Nat
/-- info: CoeFun.coe foo Nat : Type -/
#guard_msgs in #check CoeFun.coe foo Nat

end Test6124

namespace Test6124_alexkeizer

structure FunLike (α : Type) (β : α → Type) where
  f : {a : α} → β a → Nat

instance : CoeFun (FunLike α β) (fun _ => {a : α} → β a → Nat) where
  coe funLike _ b := funLike.f b

/-!
Used to fail with
Application type mismatch: The argument
  b
has type
  β a
but is expected to have type
  α
in the application
  (fun x b => funLike.f b) b
-/
def FunLike.apply (funLike : FunLike α β) {a} (b : β a) : Nat :=
  funLike b

/-!
This one always worked. It's equivalent to `coe := fun {funLike} => funLike.f`
-/
instance : CoeFun (FunLike α β) (fun _ => {a : α} → β a → Nat) where
  coe funLike := funLike.f
def FunLike.apply2 (funLike : FunLike α β) {a} (b : β a) : Nat :=
  funLike b

end Test6124_alexkeizer
