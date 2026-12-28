module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Lean.Data.Name

/-! Inline the first two tests of a name comparison, retaining the hash collision fallback. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def compareKeys (a b : Name) : Ordering := a.quickCmp b

run_meta do
  let (decls, _) ← collectUsedDecls #[``compareKeys]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "Name_quickCmpAux(" && !c.contains "Name_quickCmpImpl(" do
    throwError "name comparison still calls a wrapper"
  for n in [Name.anonymous, `a, `a.b, .num `a 17, .num `a (2^64)] do
    for m in [Name.anonymous, `a, `a.b, .num `a 17, .num `a (2^64+1)] do
      let expected := if n.hash == m.hash then n.quickCmpAux m else compare n.hash m.hash
      unless compareKeys n m == expected do
        throwError "unexpected result when comparing {n} and {m}"
