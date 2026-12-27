module
meta import Lean.Meta.Basic

/-! Check that a tight loop of explicit budget checks makes progress without allocating results. -/

open Lean

run_meta do
  let before ← IO.getNumHeartbeats
  for _ in [:4096] do
    Core.checkSystem "checkSystem_heartbeat"
  let after ← IO.getNumHeartbeats
  unless after ≥ before + 4096 do
    throwError "explicit checks consumed only {after - before} heartbeats"
