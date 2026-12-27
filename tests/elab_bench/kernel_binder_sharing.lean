module
import Lean

/-! Check many different functions containing the same expensive subterm under shifted binders. -/

open Lean

private def bench (n repeats : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let bool := mkConst ``Bool
  let big := fun x => Nat.iterate (mkApp (mkConst ``Nat.succ)) n x
  let plain := big (mkBVar 0)
  let shifted := big (mkBVar 1)
  let mut value := mkRawNatLit 0
  for i in [:n] do
    let term := if i % 3 == 2 then shifted else plain
    let mut body := mkApp2 (mkConst ``Nat.add) term (mkRawNatLit i)
    let mut type := nat
    if i % 3 == 2 then
      body := mkLambda `b .default bool body
      type := mkForall `b .default bool type
    body := mkLambda `x .default nat body
    type := mkForall `x .default nat type
    if i % 3 == 1 then
      body := mkLambda `b .default bool body
      type := mkForall `b .default bool type
    value := mkLet `f type body value
  let env := (← getEnv).toKernelEnv
  let start ← IO.monoNanosNow
  for i in [:repeats] do
    let decl := Declaration.defnDecl {
      name := .num `testBinder i, levelParams := [], type := nat, value, hints := .opaque, safety := .safe }
    discard <| ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let stop ← IO.monoNanosNow
  IO.println s!"measurement: sharing_{n} {(stop - start).toFloat / repeats.toFloat / 1e9} s"

run_meta do
  let large := (← IO.getEnv "TEST_BENCH") == some "1"
  for n in (if large then [64, 128, 256] else [8, 16]) do
    bench n (if large then 10 else 1)
