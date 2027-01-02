import Lean

/-!
Regression test for #17306: `_patWithRef` annotations from pattern elaboration must not leak
into metavariables outside the pattern (e.g. the type of a pattern-matching `fun` binder), and
from there into the declarations' types and matchers, where they retain the input string.
-/

open Lean

def hasPatternAnnotations (n : Name) : CoreM Bool := do
  let ci ← getConstInfo n
  let check (e : Expr) := (e.find? fun e => isPatternWithRef e || (inaccessible? e).isSome).isSome
  return check ci.type || (ci.value?.map check).getD false

set_option linter.unusedVariables false

theorem t1 : (fun ((a, b) : List Nat × List Nat) => a) = Prod.fst := rfl
theorem t2 : (fun (@Prod.mk (List Nat) (List Nat) a b) => a) = Prod.fst := rfl
theorem t3 : (fun ((a, (b : List Nat))) => b) = Prod.snd (α := Nat) := rfl
theorem t4 : (fun x => match x with | ((a, b) : List Nat × List Nat) => a) = Prod.fst := rfl

-- No type ascription needed: the constructor parameters of the pattern are annotated, too
def d1 := fun x => match x with | some a => a | none => 0
def d2 := fun x => match x with | (a, b) => a + b + 0
def d3 := fun x => match x with | [a] => a + 0 | _ => 0

/-- info: [] -/
#guard_msgs in
#eval do
  let names := [``t1, ``t1.match_1, ``t2, ``t3, ``t3.match_1, ``t4,
    ``d1, ``d1.match_1, ``d2, ``d2.match_1, ``d3, ``d3.match_1]
  names.filterM hasPatternAnnotations
