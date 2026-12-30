/-!
Instance search solves subgoals whose output arguments do not match an instance yet. In most
sections, the transformer `T` needs an order `B P` that extends the order `A P` of its base monad,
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

class Carrier (P : Type) where ty : Type
instance : Carrier Prop := ⟨Nat⟩
class D (m : Type → Type) (P : outParam Type) (R : outParam Type) : Prop
instance : D Id Prop Nat := ⟨⟩
instance [Carrier P] [D m P (Carrier.ty P)] : D (T m) P (Carrier.ty P) := ⟨⟩

example : D (T Id) Prop Nat := inferInstance

end Nested

/-! The output argument contains no instance. -/
namespace NoInst

inductive Z
inductive S (α : Type)
class O (α : Type) (n : outParam Nat) : Prop
instance : O Z 5 := ⟨⟩
instance [O α n] : O (S α) (n % 3) := ⟨⟩
class D (α : Type) : Prop
instance [O α 2] : D α := ⟨⟩

example : D (S Z) := inferInstance

end NoInst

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

/-! If the search succeeds without fresh output arguments, they have no effect on the result. -/
namespace Fallback

inductive Z
inductive S (α : Type)
class O (α : Type) (n : outParam Nat) where path : List String
class H (α : Type) where path : List String

-- `O Z 2` is a subgoal of itself.
instance (priority := low) : O Z 2 := ⟨["direct"]⟩
instance [H α] : O α 2 := ⟨"O" :: H.path α⟩
instance [O α 2] : H α := ⟨"H" :: O.path α⟩
-- The search for `O Z ?n` diverges.
class D (α : Type)
instance [D (S α)] : D α := ⟨⟩
instance [D α] : O α 3 := ⟨[]⟩
class K (α : Type) where path : List String
instance [O α 2] : K α := ⟨O.path α⟩
/-- info: ["direct"] -/
#guard_msgs in
#eval K.path Z

-- The fallback applies before the search for `O (S Z) ?n`, which diverges.
class G (α : Type) where path : List String
instance (priority := low) : G α := ⟨["fallback"]⟩
instance [O α 0] : G α := ⟨O.path α⟩
/-- info: ["fallback"] -/
#guard_msgs in
#eval G.path (S Z)

end Fallback

/-! The instance of higher priority determines the result, also with fresh output arguments. -/
namespace Priority

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
instance : C Id Prop := ⟨⟩
instance [A P] [C m P] : C (StateT Nat m) (Nat → P) := ⟨⟩
class C' (m : Type → Type) (P : outParam Type) [A P] : Prop
instance : C' Id Prop := ⟨⟩
instance [A P] [C' m P] : C' (StateT Nat m) (Nat → P) := ⟨⟩

-- The instances have different subgoals.
class G (m : Type → Type) where s : String
instance (priority := low) [B P] [C' m P] : G m := ⟨"low"⟩
instance (priority := high) [B P] [C m P] : G m := ⟨"high"⟩
/-- info: "high" -/
#guard_msgs in
#eval G.s (StateT Nat Id)

-- The instances have the same subgoal.
class G' (m : Type → Type) where s : String
instance (priority := low) [B P] [C m P] : G' m := ⟨"low"⟩
instance (priority := high) [B P] [C m P] : G' m := ⟨"high"⟩
/-- info: "high" -/
#guard_msgs in
#eval G'.s (StateT Nat Id)

end Priority

/-! A subgoal with an answer can have more answers with fresh output arguments. -/
namespace MoreAnswers

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
instance : C Id Prop := ⟨⟩
instance [A P] [C m P] : C (StateT Nat m) (Nat → P) := ⟨⟩
class L (k : semiOutParam Type) (m : Type → Type) (P : outParam Type) [A P] : Prop
class Good (k : Type) : Prop
instance : Good Nat := ⟨⟩
class H (m : Type → Type) : Prop
instance [B P] [L k m P] [Good k] : H m := ⟨⟩
instance [A P] [C m P] : L Nat (StateT Nat m) (Nat → P) := ⟨⟩
instance [A P] [C m P] : L Bool m P := ⟨⟩
example : H (StateT Nat Id) := inferInstance

end MoreAnswers

/-! The search uses each answer of a subgoal once, whatever the number of subgoals. -/
namespace Once

class C (m : Type → Type) (P : outParam Type) [A P] : Prop
instance : C Id Prop := ⟨⟩
instance (priority := low) : C (StateT Nat Id) Prop := ⟨⟩
instance [A P] [C m P] : C (StateT Nat m) (Nat → P) := ⟨⟩

class Any (m : Type → Type) : Prop
instance {i : A P} [@C m P i] : Any m := ⟨⟩
class G (m : Type → Type) (P : outParam Type) : Prop
instance [Any m] [B P] [C m P] : G m P := ⟨⟩
example : G (StateT Nat Id) Prop := inferInstance

class Never : Prop
class K (m : Type → Type) : Prop
instance [B P₁] [C m P₁] [B P₂] [C m P₂] [B P₃] [C m P₃] [B P₄] [C m P₄] [B P₅] [C m P₅]
    [B P₆] [C m P₆] [B P₇] [C m P₇] [B P₈] [C m P₈] [B P₉] [C m P₉] [B Q₁] [C m Q₁]
    [B Q₂] [C m Q₂] [B Q₃] [C m Q₃] [B Q₄] [C m Q₄] [B Q₅] [C m Q₅] [B Q₆] [C m Q₆] [Never] :
    K m := ⟨⟩
instance (priority := low) : K m := ⟨⟩
example : K Id := inferInstance

end Once

/-! The search ends if an instance adds binders that its premise does not use. -/
namespace UnusedBinders

class R (p : Prop) : Type
abbrev DR (r : α → α → Prop) := ∀ a b, R (r a b)
instance [DR r] : DR (fun a b => r b a) := fun _ _ => ⟨⟩

class O (p : Prop) (n : outParam Nat) : Type
abbrev DO (r : α → α → Prop) (n : outParam Nat) := ∀ a b, O (r a b) n
instance [DO r n] : DO (fun a b => r b a) n := fun _ _ => ⟨⟩

open Std.OppositeOrderInstances in
/--
error: failed to synthesize instance of type class
  DecidableLE α

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example [LE α] : DecidableLE α := inferInstance

variable (r : Nat → Nat → Prop)

/--
error: failed to synthesize instance of type class
  DR r

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : DR r := inferInstance

/--
error: failed to synthesize instance of type class
  DO r 0

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : DO r 0 := inferInstance

end UnusedBinders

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
