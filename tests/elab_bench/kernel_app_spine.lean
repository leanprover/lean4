module
import Lean

/-!
Measure kernel checking of `f Nat ... Nat 0 ... 0 i` where
`f : (α₁ ... αₙ : Type) → α₁ → ... → αₙ → Nat → Nat`.
The second case shares all but the last argument across `n` applications.
-/

open Lean

private def bench (n repeats : Nat) : MetaM Unit := do
  let nat := mkConst ``Nat
  let mut type := mkForall `i .default nat nat
  for _ in [:n] do
    type := mkForall `x .default (mkBVar (n - 1)) type
  for _ in [:n] do
    type := mkForall `α .default (mkSort 1) type
  let ax := Declaration.axiomDecl { name := `f, levelParams := [], type, isUnsafe := false }
  let env ← ofExceptKernelException ((← getEnv).toKernelEnv.addDeclCore 0 0 ax none)
  let measure (label : String) (value : Expr) := do
    let start ← IO.monoNanosNow
    for i in [:repeats] do
      let decl := Declaration.defnDecl {
        name := .num `testApp i, levelParams := [], type := nat, value, hints := .opaque, safety := .safe }
      discard <| ofExceptKernelException (env.addDeclCore 0 0 decl none)
    let stop ← IO.monoNanosNow
    IO.println s!"measurement: {label}_{n} {(stop - start).toFloat / repeats.toFloat / 1e9} s"
  let args := Array.replicate n nat ++ Array.replicate n (mkRawNatLit 0)
  measure "flat" (mkApp (mkAppN (mkConst `f) args) (mkRawNatLit 0))
  let shared := mkAppN (mkConst `f) args
  let mut sum := mkRawNatLit 0
  for i in [:n] do
    sum := mkApp2 (mkConst ``Nat.add) sum (mkApp shared (mkRawNatLit i))
  measure "shared" sum

run_meta do
  let large := (← IO.getEnv "TEST_BENCH") == some "1"
  for n in (if large then [256, 512, 1024] else [16, 32]) do
    bench n (if large then 100 else 1)
