module

import NotationRule.Def
import Lean

/-!
Tests that imported notations and syntax work and are loaded from data in the environment instead
of by evaluating declarations.
-/

open Lean Elab

example : 1 +' 2 +' 3 = 6 := rfl

/-- info: 1 +' 2 +' 3 : Nat -/
#guard_msgs in
#check 1 +' 2 +' 3

-- The binder of the expansion does not capture `x`.
example : (let x := 10; twice x) = 11 := rfl

/-- error: Unknown identifier `scoped!` -/
#guard_msgs in
example := scoped!

open N in
example : scoped! = 4 := rfl

/-- error: Unknown identifier `local!` -/
#guard_msgs in
example := local!

example : usesLocal = 5 := rfl

example : items[item(1), item(2)] = [1, 2] := rfl

/-- info: items[item(1), item(2)] -/
#guard_msgs in
#eval show CoreM Format from do PrettyPrinter.ppTerm (← `(items[item(1), item(2)]))

/-- info: [(«term_+'_», true)] -/
#guard_msgs in
run_cmd
  let env ← getEnv
  let entries := macroAttribute.getEntries env `«term_+'_»
  logInfo m!"{entries.map fun e => (e.declName, (notationRuleExt.find? env e.declName).isSome)}"

/-- info: (true, true) -/
#guard_msgs in
#eval show CoreM _ from do
  let env ← getEnv
  return ((Parser.parserDescrExt.find? env ``itemList).isSome, (Parser.parserDescrExt.find? env ``listItem).isSome)

/-! Private `syntax` abbreviations have a recorded value as well. -/

syntax privAbbrev := "priv!"

/-- info: true -/
#guard_msgs in
#eval show CoreM _ from do
  let env := (← getEnv).setExporting false
  return Parser.parserDescrExt.contains env (mkPrivateName env `privAbbrev)
