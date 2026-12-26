module
public meta import Lean
import Lean

/-!
Measure kernel checking of five `decide +kernel` proofs adapted from Doppio's
ClosedCheck and ClosedTail. Generate a smaller program with branches and a separate
block of data words. Time only the kernel check of each auxiliary theorem.

Adapted from https://github.com/leanprover/doppio/tree/83734e6c1ea9fd9afcfa489e7d4fb64cebf7ac47
(Apache-2.0). The directives are synthetic.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DoppioClosed

inductive Directive where
  | instr (op : Nat)
  | branch (target : String)
  | label (name : String)
  | word (width value : Nat)
  deriving Lean.ToExpr

def labels (p : List Directive) : List String := p.filterMap fun
  | .label s => some s
  | _ => none

def usedLabels (p : List Directive) : List String := p.flatMap fun
  | .branch s => [s]
  | _ => []

def minSize : Directive → Nat
  | .instr _ | .branch _ => 1
  | .label _ => 0
  | .word width _ => width

-- Doppio sorts labels by a numeric key and checks the strings when resolving references.
def encB (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun n b => n * 256 + b.toNat) 1

abbrev K := Nat × String

def mergeF : Nat → List K → List K → List K
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if x.1 ≤ y.1 then x :: mergeF n xs (y :: ys) else y :: mergeF n (x :: xs) ys

def sortF : Nat → List K → List K
  | 0, l => l
  | n + 1, l => if l.length ≤ 1 then l else
    mergeF l.length (sortF n (l.take (l.length / 2))) (sortF n (l.drop (l.length / 2)))

def keyed (names : List String) : List K := sortF 24 (names.map fun s => (encB s, s))

def strictB : List K → Bool
  | a :: b :: t => decide (a.1 < b.1) && strictB (b :: t)
  | _ => true

def dropLt (a : Nat) : List K → List K
  | [] => []
  | (b, t) :: ls => if b < a then dropLt a ls else (b, t) :: ls

def subB : List K → List K → Bool
  | [], _ => true
  | (a, s) :: us, ls => match dropLt a ls with
    | (_, t) :: _ => (s == t) && subB us (dropLt a ls)
    | [] => false

open Lean in
-- AsmRead stores each segment as a list literal and joins the segments in a balanced tree.
def mkProgram (ds : Array Directive) : Elab.Term.TermElabM Expr := do
  let ty := mkConst ``Directive
  let mut segments := #[]
  for i in [0:ds.size:256] do
    let name ← mkAuxDeclName `seg
    let value := toExpr (ds.extract i (i + 256)).toList
    addDecl <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [0]) ty, value
      hints := .abbrev, safety := .safe }
    segments := segments.push (mkConst name)
  let rec join (xs : Array Expr) : Expr :=
    if xs.size ≤ 1 then xs[0]! else
    let mid := xs.size / 2
    mkApp3 (mkConst ``List.append [0]) ty (join (xs.extract 0 mid)) (join (xs.extract mid xs.size))
  termination_by xs.size
  decreasing_by all_goals simp <;> omega
  return join segments

noncomputable def code : List Directive := by_elab
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 512 else 32
  let label (i : Nat) := s!"function_{i / 16}__bb_{i % 16}"
  let mut ds := #[]
  for i in [:n] do
    ds := ds.push (.label (label i))
    for j in [:7] do ds := ds.push (.instr (7 * i + j))
    ds := ds.push (.branch (label ((i + 1) % n)))
    ds := ds.push (.branch (label ((37 * i) % n)))
    if i % 6 == 0 then ds := ds.push (.branch (label 0))
  return ← mkProgram ds

def wordCount : Nat := by_elab
  return Lean.toExpr (if (← IO.getEnv "TEST_BENCH") == some "1" then 32768 else 512)

def pinLabels := ["pn_data__len", "pn_data__bytes"]

noncomputable def pinned : List Directive := by_elab
  let mut ds := #[Directive.label "pn_data__len", .word 8 (8 * (wordCount - 1)),
    .label "pn_data__bytes"]
  for i in [1:wordCount] do ds := ds.push (.word 8 i)
  return ← mkProgram ds

-- Replay the auxiliary theorem so all five measurements cover just the kernel check.
open Lean Elab Tactic in
local elab "bench_decide" : tactic => do
  let some name ← Term.getDeclName? | throwError "expected a theorem"
  let goal ← getMainGoal
  evalTactic (← `(tactic| decide +kernel))
  let .const auxName _ ← instantiateMVars (mkMVar goal) | throwError "expected an auxiliary theorem"
  let .thmInfo aux ← getConstInfo auxName | throwError "missing auxiliary theorem"
  let decl := Declaration.thmDecl { aux with name := `replay }
  let env := (← getEnv).toKernelEnv
  let start ← IO.monoNanosNow
  let result ← IO.lazyPure fun _ => env.addDeclCore 0 0 decl none
  let elapsed := (← IO.monoNanosNow) - start
  unless result.isOk do throwError "kernel rejected {name}"
  IO.println s!"measurement: {name.getString!} {elapsed.toFloat / 1e9} s"
  if (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on" then
    let diag := (env.enableDiag true).resetDiag
    let checked ← ofExceptKernelException (diag.addDeclCore 0 0 decl none)
    if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide then
      throwError "unexpected fallback on {name}"

theorem closed_names : strictB (keyed (labels code ++ pinLabels)) = true := by bench_decide

theorem closed_size : (code.map minSize).sum + 8 * wordCount ≤ 2 ^ 40 := by bench_decide

theorem closed_uses :
    subB (keyed (usedLabels code)) (keyed (labels code ++ pinLabels)) = true := by bench_decide

-- Doppio distributes both checks over the append tree before calling decide.
theorem labels_append (a b : List Directive) : labels (a ++ b) = labels a ++ labels b := by
  simp only [labels, List.filterMap_append]

theorem pinned_labels : labels pinned = pinLabels := by
  delta pinned
  simp only [List.append_eq, labels_append]
  bench_decide

theorem pinned_size : (pinned.map minSize).sum = 8 * wordCount := by
  delta pinned
  simp only [List.append_eq, List.map_append, List.sum_append]
  bench_decide

end DoppioClosed
