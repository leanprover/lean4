module
public import Lean.Environment
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Module-index queries that only test for presence should avoid allocating an option. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public def here := 2

public def importedName (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).isSome

run_meta do
  let env ← getEnv
  for exportMode in [true, false] do
    let env := env.setExporting exportMode
    for n in [``Nat.add, ``Lean.Environment.getModuleIdxFor?] do
      unless importedName env n do throwError "missing imported declaration {n}"
    for n in [``here, `missingModule._boxed, `absent] do
      if importedName env n then throwError "unexpected imported declaration {n}"
  let c ← emitCForDecls (← getMainModule) #[``importedName]
  if c.contains " = l_Lean_Environment_getModuleIdxFor_x3f(" ||
     c.contains " = l_Lean_Kernel_Environment_getModuleIdxFor_x3f(" ||
     c.contains " = lean_mk_ctor_1_1_0(" then
    throwError "materialized module index option for a presence test"
