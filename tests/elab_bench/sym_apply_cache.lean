module

import Lean
public meta import Lean.Elab.Tactic.Grind.Basic
public meta import Lean.Elab.Tactic.Meta

/-!
Measure the declaration-name cache of `sym => apply` using verification-condition rules.
The program repeatedly reads a state, overwrites it, and restores the saved value. Its CPS execution
rules resemble `Exec.get`, `Exec.set`, and `Exec.seq_cps` in software verification developments.

Each workload uses `repeat (first ...)`, with both successful and failed rule applications. Compare
bare theorem names with uncached compound terms, and small contexts with many unrelated local state
variables. Run the declaration-name workload with its cache retained and with the cache cleared
before every iteration. The latter includes clearing/insertion overhead; it measures the cost of
forcing cache misses, rather than a separate implementation with caching removed. All modes use
the same wrapper.

`TEST_BENCH=1` selects larger programs and prints tactic-body time and allocation heartbeats.
Context construction, `sym` setup, proof instantiation, and kernel checking are outside that timer.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SymApplyCacheBench

inductive Cmd where
  | skip
  | set (value : Nat)
  | get (k : Nat → Cmd)
  | seq (c₁ c₂ : Cmd)

def Cmd.run : Cmd → Nat → Nat
  | .skip, s => s
  | .set value, _ => value
  | .get k, s => (k s).run s
  | .seq c₁ c₂, s => c₂.run (c₁.run s)

def Exec (c : Cmd) (s : Nat) (post : Nat → Prop) : Prop := post (c.run s)

theorem Exec.skip : post s → Exec .skip s post := id
theorem Exec.set : post value → Exec (.set value) s post := id
theorem Exec.get : Exec (k s) s post → Exec (.get k) s post := id
theorem Exec.seq : Exec c₁ s (fun s' => Exec c₂ s' post) → Exec (.seq c₁ c₂) s post := id

open Lean Meta Elab Tactic Grind
open Lean.Parser.Tactic.Grind

syntax (name := cacheStep) "cache_step " num " => " grindSeq : grind

@[grind_tactic cacheStep] public meta def evalCacheStep : GrindTactic := fun stx => do
  let `(grind| cache_step $keep:num => $body:grindSeq) := stx | throwUnsupportedSyntax
  if keep.getNat == 0 then
    modify fun s => { s with cache.backwardRuleName := {} }
  evalGrindTactic body

syntax (name := cacheMeasure) "cache_measure " str " => " grindSeq : grind

@[grind_tactic cacheMeasure] public meta def evalCacheMeasure : GrindTactic := fun stx => do
  let `(grind| cache_measure $label:str => $body:grindSeq) := stx | throwUnsupportedSyntax
  let hb₀ ← IO.getNumHeartbeats
  let t₀ ← IO.monoNanosNow
  evalGrindTactic body
  let ns := (← IO.monoNanosNow) - t₀
  let hb := (← IO.getNumHeartbeats) - hb₀
  let cache := (← get).cache
  let names := cache.backwardRuleName.foldl (fun n _ _ => n + 1) 0
  if (← IO.getEnv "TEST_BENCH") == some "1" then
    IO.println s!"measurement: {label.getString}_time {ns} ns"
    IO.println s!"measurement: {label.getString}_heartbeats {hb}"
    IO.println s!"{label.getString}: cached declaration-name rules: {names}"

-- Generate an unrolled program, so neither recursive unfolding nor arithmetic simplification
-- obscures the cost of repeatedly choosing and applying a small set of verification rules.
meta def mkProgram (n : Nat) : Expr := Id.run do
  let mut program := mkConst ``Cmd.skip
  for _ in [:n] do
    let restore := mkApp2 (mkConst ``Cmd.seq) (mkApp (mkConst ``Cmd.set) (mkBVar 0)) program
    let write := mkApp (mkConst ``Cmd.set) (mkNatAdd (mkBVar 0) (mkNatLit 1))
    let body := mkApp2 (mkConst ``Cmd.seq) write restore
    program := mkApp (mkConst ``Cmd.get) (mkLambda `saved .default (mkConst ``Nat) body)
  return program

meta def runCase (n numLocals : Nat) (termRules keepCache : Bool) : MetaM Unit := do
  let nat := mkConst ``Nat
  let locals := (Array.range (numLocals + 1)).map fun i => (Name.mkSimple s!"s{i}", nat)
  withLocalDeclsDND locals fun locals => do
    let initial := locals[0]!
    let post := mkLambda `s .default nat (mkApp3 (mkConst ``Eq [1]) nat (mkBVar 0) initial)
    let goal ← mkFreshExprMVar (mkApp3 (mkConst ``Exec) (mkProgram n) initial post)
    let mode := if termRules then "terms_uncached" else if keepCache then "names_retained" else "names_cleared"
    let label := Syntax.mkStrLit s!"{mode}_locals{numLocals}_steps{n}"
    let keep := Syntax.mkNumLit (if keepCache then "1" else "0")
    -- `@` preserves the theorem's arguments while parentheses select the uncached term path.
    let body ← if termRules then
      `(grind| repeat (cache_step $keep:num => first
        (apply (@Exec.get)) (apply (@Exec.set)) (apply (@Exec.seq))
        (apply (@Exec.skip)) (apply (Eq.refl (α := Nat)))))
    else
      `(grind| repeat (cache_step $keep:num => first
        (apply Exec.get) (apply Exec.set) (apply Exec.seq)
        (apply Exec.skip) (apply Eq.refl)))
    let tactic ← `(tactic| sym => cache_measure $label:str => $body:grind)
    let (remaining, _) ← Lean.Elab.runTactic goal.mvarId! tactic.raw {} {}
    unless remaining.isEmpty do
      throwError "benchmark left unsolved goals: {remaining}"
    let proof ← instantiateMVars goal
    if proof.hasMVar then
      throwError "benchmark produced a proof containing metavariables"
    checkWithKernel (ShareCommon.shareCommon proof)

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let n := if bench then 300 else 3
  let largeContext := if bench then 2000 else 20
  for numLocals in [0, largeContext] do
    runCase n numLocals false true
    runCase n numLocals false false
    runCase n numLocals true true

end SymApplyCacheBench
