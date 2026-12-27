module
import Lean

/-! Single-variable abstraction must handle both pointer and name matches under binders. -/

open Lean

run_meta do
  for i in [:64] do
    let x := mkFVar ⟨.num `x i⟩
    let same := mkFVar ⟨.num `x (i+1-1)⟩
    let y := mkFVar ⟨.num `y i⟩
    let ys := mkApp y y
    let body := mkApp3 (mkConst `f) ys x same
    let t := mkForall `a .default body body
    let r := t.abstract #[x]
    for (part, depth) in [(r.bindingDomain!, 0), (r.bindingBody!, 1)] do
      let args := part.getAppArgs
      unless (unsafe ptrEq args[0]! ys) && args[1]! == mkBVar depth && args[2]! == mkBVar depth do
        throwError "incorrect abstraction at depth {depth}"
