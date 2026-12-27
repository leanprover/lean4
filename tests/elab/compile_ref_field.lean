module
meta import Lean.Compiler.LCNF.EmitC

/-! Check the C lowering of reference reads followed by object or scalar projections. -/

set_option compiler.postponeCompile false

public structure Data where
  s : String
  n : Nat
  b : UInt8

public structure Outer where
  d : Data
  flag : Bool

public def nested (r : IO.Ref Outer) : BaseIO String := do return (← r.get).d.s
public def nestedByte (r : IO.Ref Outer) : BaseIO UInt8 := do return (← r.get).d.b
public def overwrite (r : IO.Ref Outer) (x : Outer) : BaseIO Nat := do
  let d ← r.get
  r.set x
  return d.d.n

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
  for n in [``text, ``number, ``byte, ``nested, ``nestedByte] do
    let c ← emit n
    unless c.contains "lean_st_ref_get_borrowed(" && c.contains "lean_st_ref_get(" do
      throwError "expected a local borrow and a shared snapshot in {n}"
  for n in [``retain, ``both, ``overwrite] do
    if (← emit n).contains "lean_st_ref_get_borrowed(" then
      throwError "unexpected field read in {n}"
