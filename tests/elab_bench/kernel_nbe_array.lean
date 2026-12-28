module
import Lean
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.Spec

/-!
Measure kernel checking of array lookups, updates, and slice extraction.
The update benchmark reads both the original and the modified array.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def checkLookups (n : Nat) : Bool :=
  let a := (List.range n).toArray
  (List.range n).all fun i => a[i]! == i

def update (a : Array Nat) : Nat → Array Nat
  | 0 => a
  | n+1 =>
    let b := update a n
    b.set! n (b[n]! + 3)

def checkUpdates (n : Nat) : Bool :=
  let a := (List.range n).toArray
  let b := update a n
  (List.range n).all fun i => b[i]! == i + 3 && a[i]! == i

def checkExtract (n : Nat) : Bool :=
  let a := (List.range (n + 10)).toArray
  let b := a.extract 7 (n + 7)
  b.size == n && (List.range n).all fun i => b[i]! == i + 7

open Lean Elab Command Kernel.Nbe in
run_cmd do
  for (id, f, size) in [(`arrayLookups, ``checkLookups, 512), (`arrayUpdates, ``checkUpdates, 160),
      (`arrayExtract, ``checkExtract, 256)] do
    let name := mkIdent id
    let fn := mkIdent f
    let n := if (← IO.getEnv "TEST_BENCH") == some "1" then size else 16
    elabCommand (← `(theorem $name : $fn $(quote n) = true := by decide +kernel))
    let .thmInfo thm ← getConstInfo (← resolveGlobalConstNoOverload name)
      | throwError "expected theorem"
    let .const auxName _ := thm.value | throwError "expected an auxiliary theorem"
    let .thmInfo aux ← getConstInfo auxName | throwError "missing auxiliary theorem"
    let env := (← getEnv).toKernelEnv
    let decl := Declaration.thmDecl { aux with name := `replay }
    let start ← IO.monoNanosNow
    let _ ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"measurement: {name.getId} {elapsed.toFloat / 1e9} s"
    -- A successful kernel check alone could hide fallback to ordinary reduction.
    if (← IO.getEnv "LEAN_KERNEL_NBE") == some "off" then continue
    let .app (.app (.const ``nbeReduce _) (.app (.app _ decision) _)) _ := aux.value.appArg!
      | throwError "expected an NbE hint"
    let some depth := Graph.decisionDepth env decision | throwError "expected array decision"
    let some .true ← Graph.evalWith env decision 32000000 134217728 (fun _ => pure true) depth
      | throwError "graph evaluator failed on {name}"
