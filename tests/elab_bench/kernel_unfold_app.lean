module
import Lean

/-!
Benchmark for unfolding an application of a definition in the kernel.

`big.{u} (α : Sort u) (x : F (F (.. α))) (n : Nat) : Nat := n` has a large binder domain that
contains the universe level parameter `u`. Beta reduction discards this domain when `big` is
applied, so the kernel does not have to instantiate its universe level.

Each declaration unfolds `big` once, as a typical declaration does with the definitions it uses.
-/

open Lean

axiom F.{u} : Sort u → Sort u

private def bench (n repeats : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let u := mkLevelParam `u
  let domain := Nat.iterate (mkApp (mkConst ``F [u])) n (mkBVar 0)
  let env := (← getEnv).toKernelEnv
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.defnDecl {
    name := `big, levelParams := [`u], hints := .regular 1, safety := .safe
    type := mkForall `α .default (mkSort u) (mkForall `x .default domain (mkForall `n .default nat nat))
    value := mkLambda `α .default (mkSort u) (mkLambda `x .default domain (mkLambda `n .default nat (mkBVar 0))) }) none
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.axiomDecl {
    name := `inh, levelParams := [`u], type := mkForall `α .default (mkSort u) domain, isUnsafe := false }) none
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.defnDecl {
    name := `five, levelParams := [], type := nat, hints := .regular 2, safety := .safe
    value := mkApp3 (mkConst `big [1]) nat (mkApp (mkConst `inh [1]) nat) (mkRawNatLit 5) }) none
  let start ← IO.monoNanosNow
  for i in [:repeats] do
    -- `5 = five := Eq.refl 5` unfolds `five` and then `big`.
    let decl := Declaration.thmDecl {
      name := .num `testUnfold i, levelParams := []
      type := mkApp3 (mkConst ``Eq [1]) nat (mkRawNatLit 5) (mkConst `five)
      value := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 5) }
    discard <| ofExceptKernelException (env.addDeclCore 0 0 decl none)
  let stop ← IO.monoNanosNow
  IO.println s!"measurement: unfold_{n} {(stop - start).toFloat / 1e9} s"

run_meta do
  let large := (← IO.getEnv "TEST_BENCH") == some "1"
  for n in (if large then [2000, 8000] else [10, 20]) do
    bench n (if large then 2000 else 1)
