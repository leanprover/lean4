module
meta import Lean.Compiler.LCNF.Check
meta import Lean.Compiler.LCNF.PhaseExt

/-! Check result arity, ownership, tag types and literal tag bounds on malformed impure LCNF. -/

open Lean Compiler.LCNF

set_option compiler.check true

#eval show CoreM Unit from withoutModifyingEnv <| CompilerM.run (phase := .impure) do
  let obj ← mkAuxParam (pu := .impure) ImpureType.tobject
  let tag ← mkLetDecl (pu := .impure) `tag ImpureType.uint8 (.lit (.uint8 1))
  let decl : Decl .impure := { (default : Decl .impure) with name := `producer, params := #[obj] }
  let check (c : Code .impure) := ({ decl with value := .code c } : Decl .impure).check
  let invalid (c : Code .impure) := do
    try check c
    catch _ => return
    throwError "accepted invalid multiple results"
  let ret := Code.let tag (.returnValues #[obj.toArg, .fvar tag.fvarId])
  invalid ret
  modifyEnv fun env => resultLayoutExt.addEntry env (`producer, ⟨#[``Except.error, ``Except.ok], 1⟩)
  decl.saveImpure
  check ret
  for i in [2, 254] do
    let badTag ← mkLetDecl (pu := .impure) `tag ImpureType.uint8 (.lit (.uint8 i))
    invalid (.let badTag (.returnValues #[obj.toArg, .fvar badTag.fvarId]))
  invalid (.returnValues #[obj.toArg])
  invalid (.returnValues #[obj.toArg, obj.toArg])
  let tag ← mkAuxParam (pu := .impure) ImpureType.uint8
  let payload ← mkAuxParam (pu := .impure) ImpureType.tobject
  let k := Code.return (pu := .impure) payload.fvarId
  check (.letValues #[payload, tag] decl.name #[obj.toArg] k)
  invalid (.letValues #[payload] decl.name #[obj.toArg] k)
  invalid (.letValues #[{ payload with borrow := true }, tag] decl.name #[obj.toArg] k)
  invalid (.letValues #[payload, tag] decl.name #[] k)

run_meta do
  if (← getLocalImpureDecl? `producer).isSome || (← getResultLayout? `producer).isSome then
    throwError "synthetic producer escaped into the module"
