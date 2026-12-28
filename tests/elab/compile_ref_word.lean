module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Only use an immediate reference read if the unboxed type fits in a scalar on every target. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def getFlag (r : IO.Ref Bool) : BaseIO Bool := r.get
public def getByte (r : IO.Ref UInt8) : BaseIO UInt8 := r.get
public def getShort (r : IO.Ref UInt16) : BaseIO UInt16 := r.get
public def getWord (r : IO.Ref UInt32) : BaseIO UInt32 := r.get
public def getLong (r : IO.Ref UInt64) : BaseIO UInt64 := r.get
public def getNested (r : IO.Ref (Bool × Bool)) : BaseIO Bool := do return (← r.get).1

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for n in [``getFlag, ``getByte, ``getShort] do
    unless (← emit n).contains "lean_st_ref_get_scalar(" do
      throwError "expected a scalar read in {n}"
  for n in [``getWord, ``getLong, ``getNested] do
    if (← emit n).contains "lean_st_ref_get_scalar(" then
      throwError "unexpected scalar read in {n}"
