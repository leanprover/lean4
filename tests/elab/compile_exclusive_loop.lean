module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check array ownership on direct tail calls, including conflicting back edges. -/

set_option compiler.postponeCompile false

public def grow (xs : Array Nat) : Nat → Array Nat
  | 0 => xs
  | n + 1 => grow (xs.push n) n

public def change (xs : Array Nat) (i : Nat) : Array Nat :=
  if h : i < xs.size then
    change (xs.set i (xs[i] + 1) h) (i + 1)
  else xs
termination_by xs.size - i
decreasing_by simp; omega

public def mixed (xs ys : Array Nat) : Nat → Array Nat
  | 0 => xs
  | n + 1 =>
    if n % 2 == 0 then mixed (xs.push n) ys n else mixed ys xs n

public def keepOld (xs : Array Nat) (ys : List (Array Nat)) : Nat → List (Array Nat)
  | 0 => xs :: ys
  | n + 1 => keepOld (xs.push n) (xs :: ys) n

public def shareNew (xs : Array Nat) (ys : List (Array Nat)) : Nat → List (Array Nat)
  | 0 => ys
  | n + 1 =>
    let zs := xs.push n
    shareNew zs (zs :: ys) n

@[noinline] public def modifyNext (xs : Array (Array Nat)) (i : Nat) : Nat → Array (Array Nat)
  | 0 => xs
  | n+1 =>
    if i < xs.size then
      modifyNext (xs.modify i (·.push i)) (i+1) n
    else xs

@[noinline] public def modifyRetained (xs : Array (Array Nat)) (i : Nat) (acc : List (Array (Array Nat))) :
    Nat → List (Array (Array Nat))
  | 0 => xs :: acc
  | n+1 =>
    if i < xs.size then
      modifyRetained (xs.modify i (·.push i)) (i+1) (xs :: acc) n
    else acc

@[noinline] public def modifyFresh (xs : Array (Array Nat)) (i : Nat) :=
  (xs.push #[]).modify i (·.push i)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for (n, op) in [(``grow, "lean_array_push"), (``change, "lean_array_fset")] do
    let c ← emit n
    let checked := if n == ``grow then "lean_array_push_inline" else op
    unless c.contains (op ++ "_exclusive(") && c.contains (checked ++ "(v_") do
      throwError "expected checked entry and exclusive back edge in {n}"
  for n in [``mixed, ``keepOld, ``shareNew] do
    if (← emit n).contains "lean_array_push_exclusive(" then
      throwError "potentially shared array in {n}"

  if (← emit ``modifyFresh).contains " = lean_ensure_exclusive_array(" then
    throwError "checked a fresh array"
  unless (← emit ``modifyNext).contains "_first ? lean_ensure_exclusive_array(" do
    throwError "missing back edge optimization"
  if (← emit ``modifyRetained).contains "_first ? lean_ensure_exclusive_array(" then
    throwError "shared snapshot"
