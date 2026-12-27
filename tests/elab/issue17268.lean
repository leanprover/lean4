import Lean

/-!
Nested occurrences of an inductive that differ only in `mdata` share one auxiliary type, and the
`mdata` is not copied into constructor or recursor types. Occurrences that differ in `letE.nondep`
are still distinct (#17268).
-/

open Lean Elab Command

inductive MdNest : Type
  | a : List (no_index MdNest) → MdNest
  | b : List MdNest → MdNest

/-- info: 1 -/
#guard_msgs in
#eval return (← getConstInfoInduct ``MdNest).numNested

/-- info: false -/
#guard_msgs in
#eval return ((← getConstInfo ``MdNest.a).type.find? (·.isMData)).isSome

/-- info: false -/
#guard_msgs in
#eval return ((← getConstInfo ``MdNest.rec).type.find? (·.isMData)).isSome

inductive MdNest2 : Type
  | a : List MdNest2 → MdNest2
  | b : List (no_index MdNest2) → MdNest2

/-- info: 1 -/
#guard_msgs in
#eval return (← getConstInfoInduct ``MdNest2).numNested

/-- info: false -/
#guard_msgs in
#eval return ((← getConstInfo ``MdNest2.b).type.find? (·.isMData)).isSome

-- Occurrences whose `mdata` differs only in content; there is no surface syntax for this.
run_cmd liftCoreM do
  let T := mkConst `MdContent
  let occ (v : Nat) := mkApp (mkConst ``List [0]) (mkMData (KVMap.empty.insert `tag (.ofNat v)) T)
  addDecl <| .inductDecl [] 0 [{
    name := `MdContent, type := mkSort 1, ctors := [
      { name := `MdContent.a, type := mkForall `x .default (occ 1) T },
      { name := `MdContent.b, type := mkForall `x .default (occ 2) T }]
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false,
    hasLargeElim := true }] false

/-- info: 1 -/
#guard_msgs in
#eval return (← getConstInfoInduct ``MdContent).numNested

/-- info: false -/
#guard_msgs in
#eval return ((← getConstInfo ``MdContent.b).type.find? (·.isMData)).isSome

set_option linter.unusedVariables false

inductive LetNest : Type
  | a : List (let x := 0; LetNest) → LetNest
  | b : List (have x := 0; LetNest) → LetNest

/-- info: 2 -/
#guard_msgs in
#eval return (← getConstInfoInduct ``LetNest).numNested
