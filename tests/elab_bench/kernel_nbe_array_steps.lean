module
import Lean
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.Spec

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

open Lean Elab Command Kernel.Nbe in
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
  -- Check the graph evaluator directly so fallback cannot hide a loss of sharing.
  if (← IO.getEnv "LEAN_KERNEL_NBE") == some "off" then return
  let .app (.app (.const ``nbeReduce _) (.app (.app _ decision) _)) _ := aux.value.appArg!
    | throwError "expected an NbE hint"
  let some depth := Graph.decisionDepth env decision | throwError "expected array decision"
  let some .true ← Graph.evalWith env decision 32000000 134217728 (fun _ => pure true) depth
    | throwError "graph evaluator failed on arraySteps"
