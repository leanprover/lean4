module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Expose a fixed-length string comparison to the C compiler. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def hasMarker (s : String) : Bool := "_".isPrefixOf s

run_meta do
  let (decls, _) ← collectUsedDecls #[``hasMarker]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_string_memcmp_inline(" do
    throwError "expected an inline prefix comparison"
