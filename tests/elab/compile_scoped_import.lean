module
public import Lean.ScopedEnvExtension
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Specialize the import loop, preserving insertion order, scope filtering and failures. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def importDigits (entries : Array (Array (ScopedEnvExtension.Entry Nat))) : ImportM Nat :=
  ScopedEnvExtension.addImportedGlobals (pure 1)
    (fun n d => do
      if n == 12 && d == 5 then throw (IO.userError "invalid digit")
      return d) (fun n d => 10*n + d) entries

run_meta do
  let ctx : ImportM.Context := { env := ← getEnv, opts := {} }
  unless (← importDigits #[#[], #[.global 2, .scoped `ns 5], #[.global 3, .global 4]] ctx) == 1234 do
    throwError "wrong imported state"
  let failed ← try
    discard <| importDigits #[#[.global 2], #[.global 5]] ctx
    pure false
  catch _ => pure true
  unless failed do throwError "expected import error"
  let (decls, _) ← collectUsedDecls #[``importDigits]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  if c.contains "l_Lean_ScopedEnvExtension_addImportedGlobals(" ||
      c.contains "l_Lean_ScopedEnvExtension_addImportedGlobals___redArg(" then
    throwError "generic global import loop"
