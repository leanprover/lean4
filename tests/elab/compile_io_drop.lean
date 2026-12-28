module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check that local result workers preserve drops of temporary borrowed arguments. -/

set_option compiler.postponeCompile false

@[noinline] public def checkedSize (xs : @& Array Nat) : IO Nat := do
  if xs.isEmpty then throw <| IO.userError "empty"
  return xs.size + 1

@[noinline] public def callSize (n : Nat) : IO Bool := do
  let r ← checkedSize #[n, n]
  return r > 1

@[noinline] public def first? (xs : @& Array Nat) : Option Nat :=
  if xs.isEmpty then none else some xs[0]!

public def positive (n : Nat) : Bool :=
  match first? #[n] with
  | none => false
  | some x => x > 0

public def escape (n : Nat) : IO Nat := checkedSize #[n]

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for (decl, worker) in [(``callSize, " = l_checkedSize___step("),
                         (``positive, " = l_first_x3f___nullable(")] do
    let code ← emit decl
    let [_, tail] := code.splitOn worker | throwError "missing worker for {decl}"
    unless (tail.splitOn "\n")[1]?.any (·.startsWith "lean_dec_ref(") do
      throwError "missing release for {decl}"
  if (← emit ``escape).contains " = l_checkedSize___step(" then
    throwError "escaping result"
