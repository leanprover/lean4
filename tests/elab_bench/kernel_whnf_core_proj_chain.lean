module
public import Lean
public meta import Lean

/-!
Benchmark kernel `whnf_core` on chains of projection steps (regression from #16790), for growing
`n`. The kernel time must grow linearly in `n`.

`step e := ⟨e.1, e.1 :: e.2⟩` with `Expr.proj` fields, as compiled structural recursion and
unfolded projection functions give the kernel. `run n e0` is `step (step (... e0))`. The `k`-th
element of the memory is `(step^k e0).1`, whose `whnf_core` chain walks the `k` structures below
it. The elements cost O(n) in total if each intermediate `(step^j e0).1` is cached, and O(n²) if
only the first term of a chain is.
-/

open Lean Meta

structure Env where
  platform : Nat
  memory : List Nat

run_meta do
  let e := mkBVar 0
  let p := Expr.proj ``Env 0 e
  let m := Expr.proj ``Env 1 e
  let body := mkApp2 (mkConst ``Env.mk) p (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) p m)
  let type ← mkArrow (mkConst ``Env) (mkConst ``Env)
  addDecl (.defnDecl (mkDefinitionValEx `step [] type (.lam `e (mkConst ``Env) body .default)
    .abbrev .safe []))

noncomputable def run : Nat → Env → Env
  | 0, e => e
  | n+1, e => run n (step e)

/-- Checks `(run n ⟨7, []⟩).memory.sum = 7 * n` in the kernel with the proof term of
`decide +kernel`, and prints the time the kernel takes. -/
meta def runBench (n : Nat) : MetaM Unit := do
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  let env0 := mkApp2 (mkConst ``Env.mk) (mkNatLit 7) nil
  let mem ← mkAppM ``Env.memory #[mkApp2 (mkConst ``run) (mkNatLit n) env0]
  let type ← mkEq (← mkAppM ``List.sum #[mem]) (mkNatLit (7 * n))
  let inst ← synthInstance (mkApp (mkConst ``Decidable) type)
  let value := mkApp3 (mkConst ``of_decide_eq_true) type inst
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let decl := .thmDecl { name := `t, levelParams := [], type, value }
  let env ← getEnv
  let maxRecDepth := (maxRecDepth.get (← getOptions)).toUSize
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => env.addDeclCore 0 maxRecDepth decl none
  let t1 ← IO.monoNanosNow
  if let .error ex := r then
    throwError "kernel rejected the proof for n = {n}: {ex.toMessageData (← getOptions)}"
  IO.println s!"measurement: kernel_{n} {(t1 - t0).toFloat / 1e9} s"

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let ns := if bench then (List.range 8).map fun i => 800 * (i + 1) else [50, 100]
  for n in ns do
    runBench n
