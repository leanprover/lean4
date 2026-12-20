module
public import Lean
public meta import Lean

/-!
Benchmark kernel `whnf_core` on chains of projection steps (regression from #16790), for growing
`n`. The kernel time must grow linearly in `n`.

`step e := ⟨e.1, e.1 :: e.2⟩`, where `e.1` and `e.2` are `Expr.proj` terms, as compiled structural
recursion and unfolded projection functions give the kernel. `run n e` applies `step` to `e`
`n` times. Below, `e0` is `⟨7, []⟩` and `s k` is `e0` with `step` applied `k` times.

The kernel evaluates `(run n e0).memory.sum`. The weak head normal form of the list is one cons
cell whose head and tail are not reduced. `List.sum` reduces the head of the cell, and then its
tail, which gives the next cell:

  (run n e0).memory  ⟶  (s (n-1)).1 :: (s (n-1)).2
        (s (n-1)).2  ⟶  (s (n-2)).1 :: (s (n-2)).2
        (s (n-2)).2  ⟶  (s (n-3)).1 :: (s (n-3)).2
                     ...
            (s 1).2  ⟶  (s 0).1 :: (s 0).2
            (s 0).2  ⟶  []

The heads of these cells are the terms `whnf_core` is called on, in this order:

  (s (n-1)).1,  (s (n-2)).1,  (s (n-3)).1,  ...,  (s 0).1

The first call, on `(s (n-1)).1`, takes `n` projection steps:

  (s (n-1)).1  ⟶  (s (n-2)).1  ⟶  ...  ⟶  (s 0).1  ⟶  7

In each step the `Proj` case of `type_checker::whnf_core_cached` is at a term `e = (s (k+1)).1`.
It reduces `s (k+1)` to the constructor application `⟨(s k).1, (s k).1 :: (s k).2⟩`, takes the
first field `m = (s k).1`, and calls itself on `m`:

  r = whnf_core_cached(*m, cheap_rec, cheap_proj, true);

The last argument says whether this call looks `m` up in the `whnf_core` cache, and stores
`m ↦ 7` in it when it returns.

#16790 passed `false` at this call. Then the `n` steps of the first call store one entry,
`(s (n-1)).1 ↦ 7`, for the term the first call started from. The terms `m` of the steps,
`(s (n-2)).1, ..., (s 0).1`, get no entry. They are the terms of the later calls. So the later
call on `(s k).1` finds no entry and takes `k + 1` projection steps, and all calls together take
O(n²) steps.

#17036 passes `true`. Then each `m` gets an entry, each later call is a cache hit, and all calls
together take O(n) steps.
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
