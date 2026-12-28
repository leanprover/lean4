module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Lean.Environment

/-! Eliminate completed tasks when a caller only needs the constant kind, signature or body. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public def constKind? (env : Environment) (n : Name) :=
  env.findAsync? n |>.map (·.kind)

public def declType? (env : Environment) (n : Name) :=
  env.findAsync? n |>.map (·.toConstantVal.type)

public def defInfo? (env : Environment) (n : Name) : Option ConstantInfo := do
  let c ← env.findAsync? n
  match c.kind with
  | .defn => some c.toConstantInfo
  | _ => none

public theorem localEq : Nat.succ 0 = 1 := rfl

run_meta do
  let env ← getEnv
  for n in [``Nat.add, ``Nat.succ, ``defInfo?, ``localEq, `missingAsyncConstant] do
    let c := env.find? n
    unless constKind? env n == c.map ConstantKind.ofConstantInfo &&
           declType? env n == c.map (·.type) do throwError "incorrect result for {n}"
    let expected := c.bind fun i => match i with
      | .defnInfo _ => some i.name
      | _ => none
    unless (defInfo? env n).map (·.name) == expected do throwError "incorrect body for {n}"

  for n in [``constKind?, ``declType?, ``defInfo?] do
    let (decls, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    if c.contains "lean_task_pure(" || c.contains "l_Lean_Environment_findAsync_x3f(" ||
        c.contains "l_Lean_AsyncConstantInfo_ofConstantInfo(" then
      throwError "unexpected asynchronous wrapper in {n}"
