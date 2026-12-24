module
meta import Lean.Meta.Basic
meta import Lean.Kernel.Nbe.Machine

/-!
Use the abstract machine independently of its proofs and the optimized kernel evaluator.
-/

open Lean

def twice (n : Nat) := let x := n + 1; x + x

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `Lean.Kernel.Nbe.MachineProofs).isSome then
    throwError "the abstract machine imported its correctness proofs"
  if env.contains `Lean.Kernel.Nbe.evalBool then
    throwError "the machine module imported the optimized evaluator"
  let lhs := mkApp (mkConst ``twice) (mkRawNatLit 20)
  let check := fun n fuel expected => do
    let e := mkApp2 (mkConst ``Nat.beq) lhs (mkRawNatLit n)
    let r := Kernel.Nbe.Machine.evalBool env.toKernelEnv e fuel
    unless r == expected do throwError "expected {expected}, got {r}"
  check 42 1000 .true
  check 41 1000 .false
  check 42 0 .undef
