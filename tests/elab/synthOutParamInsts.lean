/-!
Instance search solves subgoals whose output arguments contain unsolved instances. In every
section, the transformer `T` needs an order `B P` that extends the order `A P` of its base monad,
and `P` is an output parameter.
-/

class A (α : Type) where a : Nat
class B (α : Type) extends A α
instance : A Prop := ⟨0⟩
instance : B Prop := {}
instance [A α] : A (Nat → α) := ⟨A.a α⟩
instance [B α] : B (Nat → α) := {}

def T (m : Type → Type) := m

/-! The order is an instance argument. -/
namespace InstArg

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
instance : C Id Prop := ⟨⟩
instance [A P] [C m P] : C (StateT Nat m) (Nat → P) := ⟨⟩
instance [B P] [C m P] : C (T m) P := ⟨⟩

/-- info: inferInstance : C (T (StateT Nat Id)) (Nat → Prop) -/
#guard_msgs in
#check (inferInstance : @C (T (StateT Nat Id)) _ _)
example : C (T (StateT Nat (T (StateT Nat Id)))) (Nat → Nat → Prop) := inferInstance

abbrev C' (m : Type → Type) (P : outParam Type) [A P] := C m P
class D (m : Type → Type) : Prop
instance [B P] [C' m P] : D m := ⟨⟩
example : D (StateT Nat Id) := inferInstance

class DAll (f : Nat → Type → Type) : Prop
instance [B P] [∀ n, C (f n) P] : DAll f := ⟨⟩
example : DAll (fun _ => StateT Nat Id) := inferInstance

end InstArg

/-! The order is an explicit argument. -/
namespace ExplicitArg

class C (m : Type → Type) (P : outParam Type) (i : outParam (A P)) : Prop
instance : C Id Prop inferInstance := ⟨⟩
instance [i : A P] [C m P i] : C (StateT Nat m) (Nat → P) inferInstance := ⟨⟩
instance [i : B P] [C m P i.toA] : C (T m) P i.toA := ⟨⟩

example : C (T (StateT Nat Id)) (Nat → Prop) inferInstance := inferInstance

end ExplicitArg

/-! The order occurs inside an argument. -/
namespace Nested

structure Hom (P : Type) [A P] where
class C (m : Type → Type) (P : outParam Type) (H : outParam Type) : Prop
instance : C Id Prop (Hom Prop) := ⟨⟩
instance [A P] [C m P (Hom P)] : C (StateT Nat m) (Nat → P) (Hom (Nat → P)) := ⟨⟩
instance [B P] [C m P (Hom P)] : C (T m) P (Hom P) := ⟨⟩

example : C (T (StateT Nat Id)) (Nat → Prop) (Hom (Nat → Prop)) := inferInstance

end Nested

/-! The type of a second instance argument mentions the order. -/
namespace DependentArg

class W (α : Type) [A α] : Prop
instance : W Prop := ⟨⟩
instance [A α] [W α] : W (Nat → α) := ⟨⟩

class C (m : Type → Type) (P : outParam Type) [A P] [W P] : Prop
instance : C Id Prop := ⟨⟩
instance [A P] [W P] [C m P] : C (StateT Nat m) (Nat → P) := ⟨⟩
instance [B P] [W P] [C m P] : C (T m) P := ⟨⟩

example : C (T (StateT Nat Id)) (Nat → Prop) := inferInstance

end DependentArg

/-! The unsolved instance is itself the solution of a subgoal. -/
namespace Given

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
class F (m : Type → Type) (P : outParam Type) : Prop
instance [A P] [F m P] : C m P := ⟨⟩
class G (m : Type → Type) : Prop
instance [B P] [C m P] : G m := ⟨⟩

example [B L] [A L] [F m L] : G m := inferInstance
example [A L] [B L] [F m L] : G m := inferInstance

end Given

/-! The two orders differ. -/
namespace Distinct

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
def M (_ : Type) := Nat
@[instance_reducible] def other : A Nat := ⟨1⟩
instance : B Nat := { a := 2 }
instance : @C M Nat other := @C.mk _ _ other
instance [B P] [C m P] : C (T m) P := ⟨⟩

/--
error: failed to synthesize instance of type class
  C (T M) Nat

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : C (T M) Nat := inferInstance

end Distinct

/-! A diamond of orders, with instance binders and with implicit binders. -/
namespace Diamond

class Left (α : Type) extends A α
class Right (α : Type) extends A α
class Leaf (α : Type) extends Left α, Right α

class Bottom (_ : Type) (β : outParam Type) [A β]
class Middle (α : Type) (β : outParam Type) [A β]
class Top (α : Type) (β : outParam Type) [A β]

section
local instance [Left β] [Top α β] : Middle α β where
local instance [Right β] [Middle α β] : Bottom α β where
example [Leaf β] [Top α β] : Bottom α β := inferInstance
end

section
local instance {_ : Left β} [Top α β] : Middle α β where
local instance {_ : Right β} [Middle α β] : Bottom α β where
example [Leaf β] [Top α β] : Bottom α β := inferInstance
end

end Diamond
