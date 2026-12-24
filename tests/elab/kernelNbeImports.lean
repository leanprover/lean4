module
meta import Lean.Meta.Basic
meta import Lean.Kernel.Nbe

/-!
Use the optimized evaluator without importing its correctness proofs.
-/

open Lean

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `Lean.Kernel.Nbe.MachineProofs).isSome then
    throwError "the optimized evaluator imported the abstract machine's proofs"
  if (env.getModuleIdx? `Lean.Kernel.Nbe.CompilerProofs).isSome then
    throwError "the optimized evaluator imported the compiler's proofs"
  if env.contains `Lean.Kernel.Nbe.evalBool_eq_machine then
    throwError "the evaluator imported its correctness proofs"
  unless Kernel.Nbe.evalBool env.toKernelEnv (mkConst ``Bool.true) == .true do
    throwError "failed to evaluate true"
