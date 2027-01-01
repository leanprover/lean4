module
import Lean

/-!
Test edge cases of plain-pointer expression replacement and `replace_cache_core`:
1. Callbacks returning `some e` (pointer-identical `r == e`) stop recursion, preserve sharing,
   and do not leak references.
2. Identity substitution in `instantiate` (`skip` returning `e` itself) preserves pointer equality.
3. Cache growth past the `m_size >= 4096` threshold (`8 * m_size` to `4 * m_size` transition)
   and many distinct binder offsets for the exact same pointer key across `m_initial` to `m_slots`.
4. Multi-threaded expression DAGs (`rc == -1` unique and `rc <= -2` shared via `Task.spawn`).
5. Rebuilt `App` metadata from `mk_app_core` matches Lean's `Expr.app`.
-/

open Lean

-- 1. `Expr.replace` returning `some e` (pointer-identical): stops descending, preserves sharing, no RC leak.
run_meta do
  let x := mkFVar ⟨`x⟩
  let y := mkFVar ⟨`y⟩
  let z := mkConst `z
  -- Freshly built subterms so they are not closed constants.
  let subUnshared := mkApp x (mkBVar (0 + 0))
  let subShared := mkApp y (mkBVar (0 + 1))

  -- Unshared child: returning `some subUnshared` must not descend into `x` and must not rebuild parent.
  let parent1 := mkApp (mkConst `f) subUnshared
  let r1 := parent1.replace fun e =>
    if unsafe ptrEq e subUnshared then some e
    else if e == x then some z
    else none
  unless unsafe ptrEq r1 parent1 do
    throwError "parent rebuilt when callback returned pointer-identical child"
  unless r1.appArg!.appFn! == x do
    throwError "descended into child after callback returned `some e`"

  -- Shared child: callback must be called only once, must not descend, must not rebuild parent.
  let calls ← IO.mkRef (0 : Nat)
  let parent2 := mkApp subShared subShared
  let r2 := parent2.replace fun e =>
    if unsafe ptrEq e subShared then
      unsafeBaseIO do
        calls.modify (· + 1)
        return some e
    else if e == y then some z
    else none
  unless unsafe ptrEq r2 parent2 do
    throwError "shared parent rebuilt when callback returned pointer-identical child"
  unless (← calls.get) == 1 do
    throwError "expected 1 callback invocation for shared `r == e`, got {← calls.get}"

  -- Root itself returning `some e`: must not descend and must return pointer-identical root.
  let r3 := parent1.replace fun e =>
    if unsafe ptrEq e parent1 then some e
    else if e == x then some z
    else none
  unless unsafe ptrEq r3 parent1 do
    throwError "root rebuilt when callback returned `some root`"

-- Check no reference leak when `Expr.replace` returns `some e` on an exclusive subterm.
@[noinline] private def checkIdentityReturnNoLeak (n : Nat) : IO Unit := do
  -- Build an exclusive `Expr` at runtime; once the returned reference is dropped, `leaf` must be exclusive again.
  -- Avoid reconstructing `mkBVar (n + 5)` later in the same function, which LCNF CSE would share with `leaf`.
  let leaf := dbgTraceIfShared "leaf not exclusive before replace" (mkBVar (n + 5))
  unless unsafe ptrEq (leaf.replace fun e => some e) leaf do
    throw <| IO.userError "unexpected root rebuild"
  let leaf := dbgTraceIfShared "leaked identity root" leaf
  unless leaf.isBVar && leaf.bvarIdx! == n + 5 do
    throw <| IO.userError "unexpected root value"

  let leaf2 := mkBVar (n + 6)
  let app := dbgTraceIfShared "app not exclusive before replace" (mkApp (mkConst `f) leaf2)
  unless unsafe ptrEq (app.replace fun e => if e.isBVar then some e else none) app do
    throw <| IO.userError "unexpected app rebuild"
  let app := dbgTraceIfShared "leaked identity app" app
  unless app.isApp && app.appArg!.isBVar && app.appArg!.bvarIdx! == n + 6 do
    throw <| IO.userError "unexpected app value"

#guard_msgs in
#eval checkIdentityReturnNoLeak 1

-- 2. Identity substitution in `instantiate` (`skip` returns `v.raw() == e`).
run_meta do
  let b0 := mkBVar 0
  let e := mkApp (mkConst `f) b0
  let r := e.instantiate1 b0
  unless unsafe ptrEq r e do
    throwError "instantiate1 with pointer-identical bvar rebuilt parent"
  let rRoot := b0.instantiate1 b0
  unless unsafe ptrEq rRoot b0 do
    throwError "instantiate1 at root with pointer-identical bvar did not preserve pointer"

-- 3a. Cache growth across the `m_size >= 4096` threshold (`8*m_size` -> `4*m_size`).
run_meta do
  let x := mkFVar ⟨`big⟩
  let n := 4100
  let items := (Array.range n).map fun i => mkApp (mkConst (.num `c i) [.param `u]) x
  let e := mkAppN (mkConst `head) (items ++ items)
  let rAbs := e.abstract #[x]
  let argsAbs := rAbs.getAppArgs
  unless argsAbs.size == 2 * n do throwError "wrong size after big abstract"
  for i in [:n] do
    unless argsAbs[i]! == mkApp (mkConst (.num `c i) [.param `u]) (mkBVar 0) do
      throwError "wrong big abstract at {i}"
    unless unsafe ptrEq argsAbs[i]! argsAbs[n + i]! do
      throwError "lost sharing in big abstract at {i}"
  let rLvl := e.instantiateLevelParams [`u] [1]
  let argsLvl := rLvl.getAppArgs
  for i in [:n] do
    unless argsLvl[i]! == mkApp (mkConst (.num `c i) [1]) x do
      throwError "wrong big instantiateLevelParams at {i}"
    unless unsafe ptrEq argsLvl[i]! argsLvl[n + i]! do
      throwError "lost sharing in big instantiateLevelParams at {i}"

-- 3b. Same pointer key at 20 different binder depths (forces `m_initial` -> `m_slots` via offsets alone).
-- Marked `noinline` with a runtime parameter so `ExtractClosed` does not split `rLvl` across separate closed constants.
@[noinline] private meta unsafe def checkMultiDepth (depthCount : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let x := mkFVar ⟨`depth⟩
  let s := mkApp (mkConst `g [.param `u]) x
  let rec build : Nat → Expr
    | 0 => mkApp s s
    | k + 1 => mkApp (mkApp s s) (mkLambda `v .default nat (build k))
  let t := build depthCount

  -- `abstract` (`use_offset = true`): distinct result per depth, shared within each depth.
  let rAbs := t.abstract #[x]
  let mut cur := rAbs
  for d in [:depthCount] do
    let pair := cur.appFn!
    let expected := mkApp (mkConst `g [.param `u]) (mkBVar d)
    unless pair.appFn! == expected && (unsafe ptrEq pair.appFn! pair.appArg!) do
      throwError "abstract failed or lost sharing at depth {d}"
    cur := cur.appArg!.bindingBody!
  unless cur.appFn! == mkApp (mkConst `g [.param `u]) (mkBVar depthCount) &&
         (unsafe ptrEq cur.appFn! cur.appArg!) do
    throwError "abstract failed at deepest level"

  -- `instantiateLevelParams` (`use_offset = false`): ONE shared result across all 20 depths.
  let rLvl := t.instantiateLevelParams [`u] [1]
  let first := rLvl.appFn!.appFn!
  unless first == mkApp (mkConst `g [1]) x do
    throwError "wrong level instantiation at depth 0"
  let mut curLvl := rLvl
  for d in [:depthCount] do
    let pair := curLvl.appFn!
    unless (unsafe ptrEq pair.appFn! first) && (unsafe ptrEq pair.appArg! first) do
      throwError "lost cross-depth sharing in instantiateLevelParams at depth {d}"
    curLvl := curLvl.appArg!.bindingBody!
  unless (unsafe ptrEq curLvl.appFn! first) && (unsafe ptrEq curLvl.appArg! first) do
    throwError "lost cross-depth sharing in instantiateLevelParams at deepest level"

  -- `Expr.replace` (`use_offset = false`): callback runs once for `s`, shared across all 20 depths.
  let replaceCalls ← IO.mkRef (0 : Nat)
  let replacement := mkConst `rep
  let rRep := t.replace fun e =>
    if unsafe ptrEq e s then
      unsafeBaseIO do
        replaceCalls.modify (· + 1)
        return some replacement
    else none
  unless (← replaceCalls.get) == 1 do
    throwError "expected 1 callback call across depths, got {← replaceCalls.get}"
  let mut curRep := rRep
  for d in [:depthCount] do
    let pair := curRep.appFn!
    unless (unsafe ptrEq pair.appFn! replacement) && (unsafe ptrEq pair.appArg! replacement) do
      throwError "lost cross-depth sharing in replace at depth {d}"
    curRep := curRep.appArg!.bindingBody!

#guard_msgs in
#eval checkMultiDepth 20

-- 4. Multi-threaded DAG (`Task.spawn` marks unique nodes `rc = -1` and shared nodes `rc <= -2`).
run_meta do
  let x := mkFVar ⟨`mt⟩
  let mtExpr := (Task.spawn fun _ =>
    let shared := mkApp (mkConst `h [.param `u]) x
    let unique1 := mkApp (mkConst `u1) shared
    let unique2 := mkApp (mkConst `u2) shared
    mkApp unique1 unique2).get
  let rAbs := mtExpr.abstract #[x]
  unless unsafe ptrEq rAbs.appFn!.appArg! rAbs.appArg!.appArg! do
    throwError "lost sharing on MT DAG in abstract"
  let rLvl := mtExpr.instantiateLevelParams [`u] [1]
  unless unsafe ptrEq rLvl.appFn!.appArg! rLvl.appArg!.appArg! do
    throwError "lost sharing on MT DAG in instantiateLevelParams"
  let rRep := mtExpr.replace fun e => if e == x then some (mkConst `w) else none
  unless unsafe ptrEq rRep.appFn!.appArg! rRep.appArg!.appArg! do
    throwError "lost sharing on MT DAG in replace"

-- 5. Verify `mk_app_core` produces identical `Expr.Data` to Lean's `Expr.app`.
run_meta do
  let x := mkFVar ⟨`d⟩
  let m := mkMVar ⟨`m⟩
  let e := mkApp2 (mkConst `f [.param `u, .mvar ⟨`lm⟩]) (mkApp x (mkBVar 3)) m
  let r := e.abstract #[x]
  let fresh := Expr.app (Expr.app (mkConst `f [.param `u, .mvar ⟨`lm⟩]) (Expr.app (mkBVar 0) (mkBVar 3))) m
  unless r.data == fresh.data do
    throwError "rebuilt App data mismatch: got {repr r.data}, expected {repr fresh.data}"
