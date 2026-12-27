module
meta import Lean.Syntax
meta import Lean.Data.Name

/-! Interpreted loops calling native code with two object inputs and different return types. -/

open Lean

#eval show IO Unit from do
  for i in [:256] do
    let n := Name.mkNum `root i
    let stx := Syntax.node .none n #[]
    unless stx.isOfKind n && !stx.isOfKind `absent && n.quickCmp n == .eq &&
        n.quickCmp `absent != .eq do
      throw <| IO.userError "incorrect byte result"
    let args := #[stx]
    let node := Syntax.node .none n args
    unless (node.setArgs args).getKind == n && node[0].isOfKind n do
      throw <| IO.userError "incorrect object result"
