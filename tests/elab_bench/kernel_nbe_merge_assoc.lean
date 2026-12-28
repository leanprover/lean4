module
import Lean

/-!
Measure kernel checking of a merge of two literal association lists.
Each list has 200 string keys in benchmark mode. Half the keys are shared.
-/

open Lean Elab Command

set_option Elab.async false
set_option maxRecDepth 1000000

def find? (k : String) : List (String × Nat) → Option Nat
  | [] => none
  | (k', v) :: m => if k = k' then some v else find? k m

def mergeAssoc : List (String × Nat) → List (String × Nat) → Except String (List (String × Nat))
  | [], b => .ok b
  | (k, v) :: a, b =>
    match find? k b with
    | some v' => if v = v' then mergeAssoc a b else .error k
    | none => (mergeAssoc a b).map ((k, v) :: ·)

-- Construct the lists before checking the proof. The kernel sees literal keys and values.
run_cmd do
  let n := if (← IO.getEnv "TEST_BENCH") == some "1" then 200 else 20
  let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Nat)
  for (name, lo) in [(`m1, 0), (`m2, n / 2)] do
    let mut e := mkApp (mkConst ``List.nil [.zero]) pairTy
    for i in [:n] do
      let j := lo + n - 1 - i
      let p := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String) (mkConst ``Nat)
        (mkStrLit s!"key_{j}") (mkNatLit j)
      e := mkApp3 (mkConst ``List.cons [.zero]) pairTy p e
    liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [.zero]) pairTy,
      value := e, hints := .abbrev, safety := .safe }

theorem merged : (mergeAssoc m1 m2).isOk = true := by decide +kernel

run_cmd do
  let .thmInfo thm ← getConstInfo ``merged | throwError "expected theorem"
  let .const auxName _ := thm.value | throwError "expected an auxiliary theorem"
  let .thmInfo aux ← getConstInfo auxName | throwError "missing auxiliary theorem"
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let env := ((← getEnv).toKernelEnv.enableDiag (!bench)).resetDiag
  let decl := Declaration.thmDecl { aux with name := `replay }
  let start ← IO.monoNanosNow
  let checked ← ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: mergeAssoc {elapsed.toFloat / 1e9} s"
  if !bench && (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on" then
    if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide then
      throwError "unexpected fallback to ordinary reduction"
