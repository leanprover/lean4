module
import Lean
public meta import Lean.Kernel.VM

/-!
Measure kernel checking of 512 read-modify-write steps on a replicated array.
Each step refers to the previous array twice, once in the read and once in the write.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def stepArray (n : Nat) : Nat → Array Nat → Array Nat
  | 0, arr => arr
  | k + 1, arr =>
    let idx := (k * 37 + 13) % n
    let v := arr.getD idx 0
    stepArray n k (arr.set! idx (v + 1))

def runArray (n k : Nat) : Nat :=
  let arr := stepArray n k (Array.replicate n 0)
  arr.getD 13 0

open Lean Elab Command Kernel.VM in
run_cmd do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 512 else 32
  let name := mkIdent `checkArray
  elabCommand (← `(theorem $name : runArray $(quote n) $(quote n) = 1 := by decide +kernel))
  let .thmInfo thm ← getConstInfo (← resolveGlobalConstNoOverload name)
    | throwError "expected theorem"
  let .const auxName _ := thm.value | throwError "expected an auxiliary theorem"
  let .thmInfo aux ← getConstInfo auxName | throwError "missing auxiliary theorem"
  let env := (← getEnv).toKernelEnv
  let decl := Declaration.thmDecl { aux with name := `replay }
  let start ← IO.monoNanosNow
  let _ ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: arraySteps {elapsed.toFloat / 1e9} s"
  -- Check VM directly so fallback cannot hide a loss of sharing.
  if (← IO.getEnv "LEAN_KERNEL_VM") == some "off" then return
  let .app (.app (.const ``vmReduce _) (.app (.app _ decision) _)) _ := aux.value.appArg!
    | throwError "expected a VM hint"
  let .true := Kernel.VM.Core.evaluate env decision
    | throwError "VM failed on arraySteps"
