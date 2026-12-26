module

import Lean

/-!
Check a closed `decide +kernel` proof that validates nested trees and resolves parent
references in a growing tree map. Use 460 entries for benchmarks and 24 for tests.
Only the final declaration is timed.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Tree where
  | leaf (n : Nat)
  | branch (children : List Tree)
  deriving Lean.ToExpr

mutual
  def valid : Tree → Bool
    | .leaf n => n != 0
    | .branch ts => validAll ts

  def validAll : List Tree → Bool
    | [] => true
    | t :: ts => valid t && validAll ts
end

structure Entry where
  key : String
  parent : String
  body : Tree
  deriving Lean.ToExpr

-- Materialize constructor terms before asking the kernel to check the proof.
def input : List Entry := by_elab
  let count := if (← IO.getEnv "TEST_BENCH") == some "1" then 460 else 24
  let key (i : Nat) := s!"node_{i}"
  return Lean.toExpr <| (List.range count).map fun i =>
    let children := (List.range 6).map fun j =>
      Tree.branch [.leaf (6 * i + j + 1), .leaf (j + 1)]
    Entry.mk (key (i + 1)) (key (i / 2)) (.branch children)

-- Compare the shared prefixes byte by byte in the kernel.
def cmp (a b : String) : Ordering :=
  compare a.toByteArray.data.toList b.toByteArray.data.toList

def resolved (xs : List Entry) : Bool :=
  let initial := (∅ : Std.TreeMap String Bool cmp).insert "node_0" true
  (xs.foldlM (fun (seen : Std.TreeMap String Bool cmp) (x : Entry) =>
    if seen[x.parent]? == some true then some (seen.insert x.key true) else none) initial).isSome

open Lean Elab Command in
run_cmd do
  let name := mkIdent `validateAndResolve
  let start ← IO.monoNanosNow
  elabCommand (← `(theorem $name :
      (input.all (fun x => valid x.body) && resolved input) = true := by decide +kernel))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: validate_and_resolve {elapsed.toFloat / 1e9} s"
  -- Recheck the small instance with diagnostics so fallback cannot hide a regression.
  if (← IO.getEnv "TEST_BENCH") == some "1" then return
  let .thmInfo thm ← getConstInfo (← resolveGlobalConstNoOverload name)
    | throwError "expected theorem"
  let .const auxName _ := thm.value | throwError "expected an auxiliary theorem"
  let .thmInfo aux ← getConstInfo auxName
    | throwError "missing auxiliary declaration"
  let env := ((← getEnv).toKernelEnv.enableDiag true).resetDiag
  let decl := Declaration.thmDecl { aux with name := `replay }
  let checked ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let enabled := (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on"
  if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide == enabled then
    throwError "unexpected reduction path for {name}"
