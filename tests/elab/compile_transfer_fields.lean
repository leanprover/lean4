module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check ownership transfer for several projections, including partial and unknown layouts. -/

set_option compiler.postponeCompile false

public inductive Entry where
  | hit (key value : Array Nat) (extra : String)
  | miss

@[noinline] public def wrap (x : Entry) := x
@[noinline] public def pair (a b : Array Nat) := (a, b)

public def select (x : Entry) :=
  match wrap x with
  | .hit a b _ => (a, b, b)
  | .miss => (#[], #[], #[])

public def unpack (a b : Array Nat) :=
  let (l, r) := pair a b
  pair r l

public def retain (x : Entry) :=
  let y := wrap x
  match y with
  | .hit a b _ => (a, b, y)
  | .miss => (#[], #[], y)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``select
  unless c.contains "lean_free_ctor(" && c.contains "lean_dec(lean_ctor_get(" do
    throwError "expected transfer and release of the unused field"
  let c ← emit ``unpack
  unless c.contains "lean_free_ctor(" && c.contains "lean_ctor_num_objs(" do
    throwError "expected transfer with a dynamic layout check"
  if (← emit ``retain).contains "lean_free_ctor(" then
    throwError "cannot transfer fields while the parent remains live"
