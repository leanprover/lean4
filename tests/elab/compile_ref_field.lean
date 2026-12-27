module
meta import Lean.Compiler.LCNF.EmitC

/-! Check the C lowering of a reference read whose only use is an object projection. -/

set_option compiler.postponeCompile false

public structure Data where
  s : String
  n : Nat
  b : UInt8

public def text (r : IO.Ref Data) : BaseIO String := do return (← r.get).s
public def number (r : IO.Ref Data) : BaseIO Nat := do return (← r.get).n
public def byte (r : IO.Ref Data) : BaseIO UInt8 := do return (← r.get).b
public def retain (r : IO.Ref Data) : BaseIO (Data × Nat) := do
  let d ← r.get
  return (d, d.n)
public def both (r : IO.Ref Data) : BaseIO (String × Nat) := do
  let d ← r.get
  return (d.s, d.n)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do emitCForDecls (← getMainModule) #[n]
  for n in [``text, ``number] do
    let c ← emit n
    unless c.contains " = lean_st_ref_get_field(" && !c.contains " = lean_st_ref_get(" do
      throwError "expected a field read in {n}"
  for n in [``retain, ``both, ``byte] do
    if (← emit n).contains " = lean_st_ref_get_field(" then
      throwError "unexpected field read in {n}"
