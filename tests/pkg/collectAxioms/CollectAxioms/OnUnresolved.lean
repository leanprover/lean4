module

import CollectAxioms.Left
import CollectAxioms.Chain.Top
import CollectAxioms.PrivateInPublic
meta import Lean

/-! `collectAxioms` on imported declarations whose bodies are not loaded, per `onUnresolved`. -/

open Lean

/--
error: cannot collect the axioms of 'leftThm': it depends on imported declarations whose bodies are not loaded, [leftThm]. Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm

/-- info: #[] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm (onUnresolved := .ignore)

/-- info: #[`_private.CollectAxioms.Left.0.ax] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``leftThm (onUnresolved := .interactive)

/-! Local declarations depending on imported ones are affected the same way. -/

public theorem localThm : True := chainThm

/--
error: cannot collect the axioms of 'localThm': it depends on imported declarations whose bodies are not loaded, [chainThm]. Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``localThm

/-- info: #[`chainAx] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``localThm (onUnresolved := .interactive)

/-!
An imported private theorem that is exported under `privateInPublic` is unresolved, not an axiom.
-/

/--
error: cannot collect the axioms of 'pipDef': it depends on imported declarations whose bodies are not loaded, [_private.CollectAxioms.PrivateInPublic.0.pipThm]. Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``pipDef

/-- info: #[] -/
#guard_msgs in
#eval show CoreM _ from collectAxioms ``pipDef (onUnresolved := .interactive)

/-! `collectAxiomsMany` follows the same `onUnresolved` policy, sharing one `lake collect-axioms` run. -/

/--
error: cannot collect the axioms of 'leftThm': it depends on imported declarations whose bodies are not loaded, [leftThm]. Pass `onUnresolved := .interactive` to collect their axioms via `lake collect-axioms` for display, or `onUnresolved := .ignore` to leave them out.
-/
#guard_msgs in
#eval show CoreM _ from collectAxiomsMany #[``True.intro, ``leftThm, ``localThm]

/-- info: #[#[], #[], #[]] -/
#guard_msgs in
#eval show CoreM _ from collectAxiomsMany #[``True.intro, ``leftThm, ``localThm] (onUnresolved := .ignore)

/-- info: #[#[], #[`_private.CollectAxioms.Left.0.ax], #[`chainAx]] -/
#guard_msgs in
#eval show CoreM _ from
  collectAxiomsMany #[``True.intro, ``leftThm, ``localThm] (onUnresolved := .interactive)

/-- info: #[#[], #[`_private.CollectAxioms.Left.0.ax], #[]] -/
#guard_msgs in
#eval show CoreM _ from collectAxiomsMany #[``True.intro, ``leftThm, ``localThm]
  (onUnresolved := .interactive) (except := NameSet.empty.insert `chainAx)
