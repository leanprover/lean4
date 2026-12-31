module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Run

/-! Lexicographic comparison uses the supplied ordering, including when it is reversed. -/

namespace Lean.Kernel.VM.Core.LexTests
open Lean Elab Command Meta

def le (o : Ordering) : Bool := match o with
  | .lt | .eq => true
  | .gt => false

def compareBytes (x y : String) : Bool :=
  le (compare x.toByteArray.data.toList y.toByteArray.data.toList)

def compareUtf8 (x y : String) : Bool :=
  le (compare x.toUTF8.data.toList y.toByteArray.data.toList)

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected, lowered) in [
      (← `(le (compare ([1,2,3] : List UInt8) [1,2,4])), LBool.true, true),
      (← `(le (compare ([1,2,3] : List UInt8) [1,2,3])), .true, true),
      (← `(le (compare ([1,2,3] : List UInt8) [1,2,2])), .false, true),
      (← `(le (compare ([1,2,3] : List UInt8) [1,2])), .false, true),
      (← `(le (compare ([1] : List UInt8) [1,2])), .true, true),
      (← `(le (compare ([] : List Nat) [])), .true, true),
      (← `(le (compare ([2,3] : List Nat) [2,1])), .false, true),
      (← `(compareBytes "a\x00z" "a\x00a"), .false, true),
      (← `(compareBytes "αβ" "α😄"), .true, true),
      (← `(compareUtf8 "ab" "aa"), .false, true),
      (← `(le (compare (ByteArray.mk #[1, 2]).data.toList "b".toByteArray.data.toList)), .true, true),
      (← `(compareBytes "" ""), .true, true),
      (← `(compareBytes "" "a"), .true, true),
      (← `(compareBytes "a" ""), .false, true),
      (← `(compareBytes "aβ" "aβ"), .true, true),
      (← `(compareBytes "a" "aa"), .true, true),
      (← `(compareBytes "node_19" "node_13"), .false, true),
      (← `(le (List.compareLex (fun x y => compare y x) "a".toByteArray.data.toList
        "b".toByteArray.data.toList)), .false, false),
      (← `(compareBytes "aα" "aβ"), .true, true),
      (← `(le (List.compareLex (fun x y => compare y x) ([1] : List UInt8) [2])), .false, false),
      (← `(le (List.compareLex (fun _ _ => .eq) ([3] : List Nat) [1])), .true, false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some p := compile env e 512 | throwError "could not compile {e}"
    let emitted := p.val.decls.any fun d => d.name == ``List.compareLex && (d.op matches .prim ..)
    unless emitted == lowered do logError m!"unexpected comparison code for {e}"
    if e.isAppOf ``compareBytes && p.val.decls.any (·.name == ``Array.toList) then
      logError m!"byte comparison materialized a list for {e}"
    if e.isAppOf ``compareBytes || e.isAppOf ``compareUtf8 then
      let direct := p.val.decls.any fun d => match d.op with
        | .prim (.binary f) .. => d.name == ``List.compareLex &&
            (f (.str "a") (.str "b") matches .ctor ``Ordering.lt ..)
        | _ => false
      unless direct do logError m!"byte comparison did not use the string operands for {e}"
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e} for {e}"

end Lean.Kernel.VM.Core.LexTests
