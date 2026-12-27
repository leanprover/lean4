module

/-!
Regression test for #17372. Instance search for `D.d` can return `@mkD α ?c`
with the projection's implicit `C α` argument still unassigned.
-/

class C (α : Type) where
  c : α

class D (α : Type) [C α] [Inhabited Nat] where
  d : α

instance mkD (α : Type) [C α] : D α := ⟨C.c⟩

def project (α : Type) [C α] : α := D.d (α := α)

theorem resultType (α : Type) [C α] : D.d (α := α) = C.c (α := α) := rfl

def binderType (α : Type) [C α] (x : α) (_ : D.d (α := α) = x) : α := x

def ordinary {α : Type} {c : C α} : α := c.c

set_option pp.mvars false in
/--
error: don't know how to synthesize implicit argument `c`
  @ordinary α (?_ α)
context:
α : Type
inst✝ : C α
⊢ C α
-/
#guard_msgs in
def missing (α : Type) [C α] : α := ordinary (α := α)
