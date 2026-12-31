/-!
Tests the type of the function packing a `mutual` block defined by well-founded recursion: case
splits on the packed argument are only used where the result types of the functions differ.
-/

namespace Same

mutual
def f₁ : Nat → Nat
  | 0 => 0
  | n + 1 => f₂ n
termination_by n => n
def f₂ : Nat → Nat
  | 0 => 0
  | n + 1 => f₃ n
termination_by n => n
def f₃ : Nat → Nat
  | 0 => 0
  | n + 1 => f₄ n
termination_by n => n
def f₄ : Nat → Nat
  | 0 => 0
  | n + 1 => f₁ n
termination_by n => n
end

/-- info: Same.f₁._mutual : (Nat ⊕' Nat) ⊕' Nat ⊕' Nat → Nat -/
#guard_msgs in
#check f₁._mutual

end Same

namespace Mixed

mutual
def f₁ : Nat → Nat
  | 0 => 0
  | n + 1 => f₂ n
termination_by n => n
def f₂ : Nat → Nat
  | 0 => 0
  | n + 1 => if f₃ n then 1 else 0
termination_by n => n
def f₃ : Nat → Bool
  | 0 => true
  | n + 1 => f₄ n
termination_by n => n
def f₄ : Nat → Bool
  | 0 => false
  | n + 1 => f₁ n == 0
termination_by n => n
end

/--
info: Mixed.f₁._mutual (x✝ : (Nat ⊕' Nat) ⊕' Nat ⊕' Nat) : PSum.casesOn x✝ (fun _x => Nat) fun _x => Bool
-/
#guard_msgs in
#check f₁._mutual

end Mixed

namespace Dependent

mutual
def f₁ : (n : Nat) → Fin (n + 1)
  | 0 => 0
  | n + 1 => (f₂ n).castSucc
termination_by n => n
def f₂ : (n : Nat) → Fin (n + 1)
  | 0 => 0
  | n + 1 => if f₃ n = 0 then (f₁ n).castSucc else 0
termination_by n => n
def f₃ : Nat → Nat
  | 0 => 0
  | n + 1 => f₃ n + (f₁ n).val
termination_by n => n
end

/--
info: Dependent.f₁._mutual (x✝ : Nat ⊕' Nat ⊕' Nat) :
  PSum.casesOn x✝ (fun _x => Fin (_x + 1)) fun _x => PSum.casesOn _x (fun _x => Fin (_x + 1)) fun _x => Nat
-/
#guard_msgs in
#check f₁._mutual

end Dependent

/-!
The declared result types are equal, but the inferred types of the bodies are not syntactically
equal to them. The packed body must use the declared types.
-/
namespace Abbrev

abbrev T := Nat

mutual
def f (n : Nat) : T := if n = 0 then (0 : T) else g (n - 1)
termination_by n
def g (n : Nat) : T := (if n = 0 then 0 else f (n - 1) : Nat)
termination_by n
end

/-- info: Abbrev.f._mutual : Nat ⊕' Nat → T -/
#guard_msgs in
#check f._mutual

abbrev CollectResult := Nat × Nat

mutual
def f₁ (n : Nat) : CollectResult :=
  if n = 0 then (0, 0) else f₂ (n - 1)
termination_by n
def f₂ (n : Nat) : CollectResult :=
  (n, if n = 0 then 0 else (f₁ (n - 1)).1)
termination_by n
end

/-- info: Abbrev.f₁._mutual : Nat ⊕' Nat → CollectResult -/
#guard_msgs in
#check f₁._mutual

-- Binary functions, and a function with a different result type.
mutual
def h₁ (n : Nat) : Fin (n + 1) :=
  if n = 0 then 0 else ⟨(h₂ (n - 1) 0).1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
termination_by n
def h₂ (n m : Nat) : CollectResult :=
  if n = 0 then (0, m) else h₃ (n - 1) m
termination_by n
def h₃ (n m : Nat) : CollectResult :=
  (n, if n = 0 then m else (h₂ (n - 1) m).1 + (h₁ (n - 1)).val)
termination_by n
end

/--
info: Abbrev.h₁._mutual (x✝ : Nat ⊕' (_ : Nat) ×' Nat ⊕' (_ : Nat) ×' Nat) :
  PSum.casesOn x✝ (fun _x => Fin (_x + 1)) fun _x => CollectResult
-/
#guard_msgs in
#check h₁._mutual

end Abbrev
