module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! A scalar placeholder in a known array slot requires no decrement when it is replaced. -/

set_option compiler.postponeCompile false

public def modifyEntry (xs : Array (Option String)) (i : Nat) :=
  xs.modify i fun
    | none => some "new"
    | some s => if s.isEmpty then none else some (s ++ s)

public def changeIndex (xs : Array (Option String)) (i j : Nat)
    (hi : i < xs.size) (hj : j < xs.size) (v : String) :=
  (xs.set i none hi).set j (some v) (by simpa)

public def overwrite (xs : Array (Option String)) (i : Nat)
    (hi : i < xs.size) (v w : String) :=
  (xs.set i (some v) hi).set i (some w) (by simpa)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``modifyEntry
  unless c.contains " = lean_array_fset_exclusive_no_dec(" &&
      !c.contains " = lean_array_fset_exclusive(" && !c.contains " = lean_array_fset(" do
    throwError "retained a decrement of a scalar placeholder"
  for n in [``changeIndex, ``overwrite] do
    unless (← emit n).contains " = lean_array_fset_exclusive(" do
      throwError "lost a possible decrement for {n}"
