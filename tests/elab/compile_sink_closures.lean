module
meta import Lean.Compiler.LCNF.PhaseExt

/-! Check the placement of closures used inside a join point and the cost of their captures. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

@[noinline, nospecialize] public def feed (f : Nat → Nat) (x : Nat) := f x

@[noinline] public def choose (a b c : Bool) (x y : Nat) : Nat :=
  if !a && !b then 0
  else if c then x
  else feed (fun z => x + y + z) 42

@[noinline] public def localRef (a b c : Bool) (x y : Nat) : Nat :=
  if !a && !b then 0
  else if c then x
  else runST fun σ => do
    let r : ST.Ref σ Nat ← ST.mkRef x
    r.modify (· + y)
    r.get

@[noinline] public def shared (a b c : Bool) (x y : Nat) : Nat :=
  let f := fun z => x + y + z
  if !a && !b then feed f 15
  else if c then feed f 17
  else feed f 11

meta partial def closureSites (code : Code .impure) (inside : Bool) : List Bool :=
  match code with
  | .let d k =>
    let sites := closureSites k inside
    if d.value matches .pap .. then inside :: sites else sites
  | .jp d k => closureSites d.value inside ++ closureSites k inside
  | .cases c => c.alts.toList.flatMap fun alt => closureSites alt.getCode true
  | .inc (k := k) .. | .dec (k := k) .. => closureSites k inside
  | _ => []

meta def checkPlacement (n : Name) (inside : Bool) : CoreM Unit := do
  let some decl ← getLocalImpureDecl? n | throwError "missing {n}"
  let .code code := decl.value | throwError "expected code for {n}"
  unless closureSites code false == [inside] do throwError "unexpected closure placement in {n}"
  if inside then
    code.forM fun c => do
      if c matches .inc .. then throwError "unnecessary increment in {n}"

run_meta checkPlacement ``choose true
run_meta checkPlacement ``localRef true
run_meta checkPlacement ``shared false
