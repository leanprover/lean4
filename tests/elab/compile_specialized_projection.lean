module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check reference counting of polymorphic fields at concrete and abstract use sites. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def firstString (p : @& (String × Nat)) := p.1
public def someArray (o : @& Option (Array Nat)) : Array Nat := o.getD #[]
public def firstWord (p : @& (UInt64 × Nat)) := p.1
public def firstGeneric {α : Type} (p : @& (α × Nat)) := p.1
public def firstNat (p : @& (Nat × Nat)) := p.1
public def firstBool (p : @& (Bool × Nat)) := p.1

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for n in [``firstString, ``someArray] do
    let c ← emit n
    unless c.contains "lean_inc_ref(" && !c.contains "lean_inc(" do
      throwError "expected a definite reference for {n}"
  for n in [``firstGeneric, ``firstNat] do
    let c ← emit n
    unless c.contains "lean_inc(" do throwError "missing tag check for {n}"
  for n in [``firstBool, ``firstWord] do
    let c ← emit n
    unless c.contains "lean_unbox" do throwError "missing unbox for {n}"
