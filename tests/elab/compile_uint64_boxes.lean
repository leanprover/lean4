module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
meta import Lean.Compiler.LCNF.Types

/-! Boxed UInt64 values can be immediate and require conditional reference counting. -/

open Lean Compiler LCNF
open ImpureType

set_option compiler.postponeCompile false

public def duplicate64 (x : UInt64) : Array UInt64 := #[x, x]

run_meta do
  let (decls, _) ← collectUsedDecls #[``duplicate64]
  let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
  unless c.contains "lean_box_uint64_tagged(" && ImpureType.uint64.boxed.isPossibleRef &&
      !ImpureType.uint64.boxed.isDefiniteRef do
    throwError "expected conditional reference counting for UInt64 boxes"
