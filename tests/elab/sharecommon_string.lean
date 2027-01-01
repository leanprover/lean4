module

meta import Lean

/-! Test that `shareCommon` ignores string capacity and compares bytes past embedded NULs. -/

open Lean Meta Sym

run_meta do
  let s := "α\x00".push 'a'
  let t := ((s.push 'b').dropEnd 1).copy
  let u := "α\x00".push 'b'
  let (a, b, c) := ShareCommon.shareCommon (mkStrLit s, mkStrLit t, mkStrLit u)
  unless isSameExpr a b do throwError "equal string literals were not shared"
  if isSameExpr a c then throwError "different string literals were shared"
