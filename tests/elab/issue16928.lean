/-!
Regression test for #16928: `getFunInfo` and the `linter.unusedSectionVars` linter walked
expressions as trees, taking time exponential in the sharing depth of a type that is small as a
DAG. With depth 40, the old code would not finish.
-/

/-- `tower% n f x` is a perfect binary tree of applications of `f`, of depth `n`, over `x`, with
`O(n)` distinct subterms. -/
syntax "tower% " num term:max term:max : term
macro_rules
  | `(tower% $n $f $x) => do
    let mut body ← `(a)
    for _ in [:n.getNat] do
      body ← `(letI a := $f a a; $body)
    `(letI a := $x; $body)

-- `getFunInfo` on `g`, whose parameter type mentions an earlier parameter of `g`
theorem t1 (f : Nat → Nat → Nat) (g : (x : Nat) → tower% 40 f x = x → Nat)
    (x : Nat) (h₁ h₂ : tower% 40 f x = x) : g x h₁ = g x h₂ := rfl

-- `getFunInfo` on `g`, whose parameter type mentions only context variables
theorem t2 (f : Nat → Nat → Nat) (x : Nat) (g : tower% 40 f x = x → Nat)
    (h₁ h₂ : tower% 40 f x = x) : g h₁ = g h₂ := rfl

class C (i : Nat) (α : Type) where

section
set_option linter.unusedSectionVars true
variable {α : Type} [C 0 α] [C 1 α] [C 2 α] (f : α → α → α) (x : α)

/--
warning: automatically included section variable(s) unused in theorem `t3`:
  [C 0 α]
  [C 1 α]
  [C 2 α]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [C 0 α] [C 1 α] [C 2 α] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
-/
#guard_msgs in
theorem t3 (_h : tower% 40 f x = x) : True := trivial
end
