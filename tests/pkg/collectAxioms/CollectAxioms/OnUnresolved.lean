module

import CollectAxioms.Left
import CollectAxioms.Chain.Top
meta import Lean

/-! `collectAxioms` on imported declarations whose bodies are not loaded, per `onUnresolved`. -/

open Lean

/--
error: cannot collect the axioms of 'leftThm': it depends on imported declarations whose bodies are not loaded, [leftThm]. Pass `onUnresolved := .lake` to collect their axioms via `lake collect-axioms`, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm

/-- info: #[] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm (onUnresolved := .ignore)

/-- info: #[`_private.CollectAxioms.Left.0.ax] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm (onUnresolved := .lake)

/-! Local declarations depending on imported ones are affected the same way. -/

public theorem localThm : True := chainThm

/--
error: cannot collect the axioms of 'localThm': it depends on imported declarations whose bodies are not loaded, [chainThm]. Pass `onUnresolved := .lake` to collect their axioms via `lake collect-axioms`, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``localThm

/-- info: #[`chainAx] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``localThm (onUnresolved := .lake)
