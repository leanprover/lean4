module

import Lean

/-!
Tests that `getFunInfo` takes the universe levels of a constant into account: a parameter whose
type is in `Sort u` is a proposition only at the instances where `u` is zero.
-/

open Lean Meta

def isPropParams (declName : Name) (us : List Level) : MetaM (Array Bool) :=
  return (← getFunInfo (mkConst declName us)).paramInfo.map (·.isProp)

/-- info: #[false, false, false] -/
#guard_msgs in
#eval isPropParams ``Eq [mkLevelParam `u]

/-- info: #[false, true, true] -/
#guard_msgs in
#eval isPropParams ``Eq [.zero]

/-- info: #[false, false, false] -/
#guard_msgs in
#eval isPropParams ``Eq [(.succ .zero)]

/-- info: #[false, false, true, true] -/
#guard_msgs in
#eval isPropParams ``absurd [(.succ .zero)]

-- The type of `f : β → δ` is in `Sort (imax v w)`.
/-- info: #[false, false, false, false, false, false] -/
#guard_msgs in
#eval isPropParams ``Function.comp [(.succ .zero), (.succ .zero), (.succ .zero)]

/-- info: #[false, false, false, true, false, false] -/
#guard_msgs in
#eval isPropParams ``Function.comp [(.succ .zero), (.succ .zero), .zero]

/-- info: #[false, false, false, true, true, true] -/
#guard_msgs in
#eval isPropParams ``Function.comp [.zero, .zero, .zero]

-- A universe level metavariable is taken into account once it is assigned.
/-- info: (#[false, false, false], #[false, true, true]) -/
#guard_msgs in
#eval show MetaM _ from do
  let u ← mkFreshLevelMVar
  let r₁ ← isPropParams ``Eq [u]
  guard (← isLevelDefEq u .zero)
  let r₂ ← isPropParams ``Eq [← instantiateLevelMVars u]
  return (r₁, r₂)

-- The number of universe levels is still checked.
/-- error: incorrect number of universe levels Eq -/
#guard_msgs in
#eval isPropParams ``Eq [.zero, .zero]

-- An assigned universe level metavariable is instantiated.
/-- info: #[false, true, true] -/
#guard_msgs in
#eval show MetaM _ from do
  let u ← mkFreshLevelMVar
  guard (← isLevelDefEq u .zero)
  isPropParams ``Eq [u]
