module

public import Lean.Expr
public meta import Lean.Expr
meta import Lean.Compiler.LCNF.EmitC

/-! Check that variable ID comparisons inline name equality and handle hash collisions. -/

open Lean

set_option compiler.postponeCompile false

@[inline] public def eqM (x y : MVarId) : Bool := x == y
@[inline] public def eqF (x y : FVarId) : Bool := x == y
@[inline] public def eqL (x y : LevelMVarId) : Bool := x == y

#eval do
  let xs := #[Name.anonymous, `x, `x.y, `x.z, `α, `α.β, .num `p 0, .num `p 1, .num `p (2^64),
    .num `p (2^64 + 1), .str (.num `p (2^64)) "k", .str (.num `p (2^64 + 1)) "k"]
  for a in xs do
    for b in xs do
      let expected := a == b
      unless eqM ⟨a⟩ ⟨b⟩ == expected && eqF ⟨a⟩ ⟨b⟩ == expected &&
          eqL ⟨a⟩ ⟨b⟩ == expected do
        throw <| IO.userError "identifier equality mismatch"

run_meta do
  let some nameEq := getExternNameFor (← getEnv) `c ``Name.beq
    | throwError "expected an extern for Name.beq"
  for decl in #[``eqM, ``eqF, ``eqL] do
    let c ← Compiler.LCNF.emitCForDecls (← getMainModule) #[decl]
    unless c.contains s!" = {nameEq}(" do
      throwError "expected inlined name equality in {decl}"
