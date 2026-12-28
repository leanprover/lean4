module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Sink child increments through size comparisons, stopping at an unknown call. -/

set_option compiler.postponeCompile false

public inductive Tree where
  | node (weight : Nat) (left right : Tree)
  | leaf
  deriving BEq

@[noinline] public def balance (l r : Tree) : Tree :=
  match l, r with
  | .node n a b, .node m c d =>
    if 3 * n < m then
      match c with
      | .node k x y => .node k (.node n l x) (.node m y d)
      | .leaf => .node n l d
    else if 3 * m < n then
      match b with
      | .node k x y => .node k (.node n a x) (.node m y r)
      | .leaf => .node m a r
    else .node (1 + n + m) l r
  | .leaf, _ => r
  | _, .leaf => l

@[noinline] public def triple (n : Nat) := 3 * n

@[noinline] public def guarded (l r : Tree) : Tree :=
  match l, r with
  | .node n a b, .node m c d =>
    if triple n < m then
      match c with
      | .node k x y => .node k (.node n l x) (.node m y d)
      | .leaf => .node n l d
    else if triple m < n then
      match b with
      | .node k x y => .node k (.node n a x) (.node m y r)
      | .leaf => .node m a r
    else .node (1 + n + m) l r
  | .leaf, _ => r
  | _, .leaf => l

open Lean Compiler LCNF

run_meta do
  for (n, guardFn) in [(``balance, "lean_nat_mul("), (``guarded, "l_triple(")] do
    let (decls, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    let some body := (c.splitOn "_start:").getLast? | throwError "missing function body"
    let some before := (body.splitOn guardFn).head? | throwError "missing test"
    unless body.contains guardFn do throwError "expected size test"
    for field in ["left", "right"] do
      let inc := "lean_inc(v_" ++ field ++ "_"
      unless (before.contains inc == (n == ``guarded)) && body.contains inc do
        throwError "unexpected increment placement for {field} in {n}"
