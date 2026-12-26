module

import Lean

/-!
Benchmark elaborating many small structures, both data records with generated `SizeOf`
instances and simp lemmas, and propositions with explicit `Decidable` instances.
Also check the cost of extending the imported simp set for just one tactic at a time.
-/

open Lean Elab

private def structures (n : Nat) : String := Id.run do
  let mut s := ""
  for i in [:n] do
    s := s ++ s!"structure S{i} where\n  a : Nat\n  b : Nat\n  c : Bool\n"
  return s

private def instances (n : Nat) : String := Id.run do
  let mut s := "structure W where\n  a : Nat\n  b : Nat\n  c : Nat\n"
  for i in [:n] do
    let p := s!"w.a = w.b + {i % 251}"
    let q := s!"w.b = w.c + {i % 13}"
    s := s ++ s!"structure P{i} (w : W) : Prop where
  h1 : {p}
  h2 : {q}
  h3 : w.c = w.a
instance (w : W) : Decidable (P{i} w) :=
  decidable_of_iff ({p} ∧ {q} ∧ w.c = w.a)
    ⟨fun ⟨x, y, z⟩ => ⟨x, y, z⟩, fun ⟨x, y, z⟩ => ⟨x, y, z⟩⟩
"
  return s

private def runBench (env : Environment) (name input : String) : IO Unit := do
  let opts := Elab.async.set (internal.cmdlineSnapshots.set {} true) false
  let start ← IO.monoMsNow
  let (_, msgs) ← Elab.process input env opts
  let elapsed := (← IO.monoMsNow) - start
  if msgs.hasErrors then
    for msg in msgs.toArray do
      IO.println (← msg.toString)
    throw <| IO.userError "unexpected errors"
  IO.println s!"measurement: {name} {elapsed.toFloat / 1000.0} s"

#eval show IO Unit from do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  runBench env "structures" (structures (if bench then 1000 else 10))
  runBench env "instances" (instances (if bench then 500 else 5))

#eval show CoreM Unit from do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let input := "example (x y : Nat) (h : x ≠ y) : (if x = y then 0 else 1) = 1 := by simp [h]\n"
  runBench (← getEnv) "local_simp" (String.join (List.replicate (if bench then 500 else 5) input))
