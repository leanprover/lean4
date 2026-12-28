module
meta import Lean.Parser.Basic
meta import Lean.Meta.Basic

/-! Composing parser metadata with empty collectors keeps the other collector. -/

open Lean Parser

run_meta do
  let a := nodeInfo `a (symbolInfo "a")
  let b := nodeInfo `b (symbolInfo "b")
  for combine in [andthenInfo, orelseInfo, sepByInfo, sepBy1Info] do
    for info in [combine epsilonInfo a, combine a epsilonInfo] do
      unless unsafe ptrEq info.collectTokens a.collectTokens do
        throwError "unexpected token collector"
      unless unsafe ptrEq info.collectKinds a.collectKinds do
        throwError "unexpected kind collector"
    let c := combine a b
    unless c.collectTokens ["x"] == ["a", "b", "x"] do
      throwError "wrong token order"
    let kinds := c.collectKinds (SyntaxNodeKindSet.insert {} `x)
    unless kinds.contains `a && kinds.contains `b && kinds.contains `x do
      throwError "missing kind"
