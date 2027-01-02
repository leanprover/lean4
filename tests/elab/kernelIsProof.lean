module
import Lean

/-!
Test which terms the kernel considers to be proofs. The kernel decides this by looking at the head of
a term without instantiating it. Since a proof is definitionally equal to anything for
`Kernel.isDefEq`, which expects two terms of the same type, comparing a term to an unrelated numeral
reveals the answer.
-/

open Lean Meta

@[expose] public section
@[reducible] def PropAlias : Type := Prop
axiom aliased : PropAlias
axiom aliasedProof : aliased
axiom poly.{u} (α : Sort u) : α
set_option linter.checkUnivs false in
axiom two.{u, v} (α : Sort (max u v)) : α
axiom arrow.{u, v} (α : Sort u) (β : Sort v) : α → β
axiom outP (α : outParam Prop) : α
structure Fields where
  n : Nat
  p : n = n
structure Poly.{u} (α : Sort u) : Type u where
  x : PLift α
end

private def kernelIsProof (e : Expr) : MetaM Bool := do
  ofExceptKernelException <| Kernel.isDefEq (← getEnv) (← getLCtx) e (mkRawNatLit 37)

private def check (what : String) (e : Expr) (expected : Bool) : MetaM Unit := do
  -- The elaborator has an independent implementation.
  unless (← Meta.isProof e) == expected do throwError "{what}: wrong expectation"
  unless (← kernelIsProof e) == expected do throwError "{what}: expected {expected}"

run_meta do
  let nat := mkConst ``Nat
  let tr := mkConst ``True
  let triv := mkConst ``True.intro
  let five := mkRawNatLit 5
  let one := Level.succ .zero
  check "constant" triv true
  check "literal" five false
  check "type" tr false
  -- The value of a `let` is irrelevant.
  check "let, proof value" (.letE `h tr triv five false) false
  check "let, proof body" (.letE `n nat five triv false) true
  check "let variable" (.letE `h tr triv (.bvar 0) false) true
  check "beta" (mkApp (.lam `h tr five .default) triv) false
  check "beta, variable" (mkApp (.lam `h tr (.bvar 0) .default) triv) true
  check "lambda" (.lam `n nat triv .default) true
  check "nested binders" (.lam `p (.sort 0) (.lam `h (.bvar 0) (.lam `n nat (.bvar 1) .default) .default) .default) true
  check "nested binders, data" (.lam `α (.sort 1) (.lam `a (.bvar 0) (.lam `h tr (.bvar 1) .default) .default) .default) false
  -- Universe polymorphic constants are proofs at some levels.
  check "poly.{0}" (mkApp (mkConst ``poly [0]) tr) true
  check "poly.{1}" (mkApp (mkConst ``poly [one]) nat) false
  check "poly.{imax 1 0}" (mkApp (mkConst ``poly [.imax one .zero]) tr) true
  check "two.{0, 0}" (mkApp (mkConst ``two [0, 0]) tr) true
  check "two.{0, 1}" (mkApp (mkConst ``two [0, one]) nat) false
  check "two.{1, 0}" (mkApp (mkConst ``two [one, 0]) nat) false
  check "arrow.{1, 0}" (mkApp2 (mkConst ``arrow [one, 0]) nat tr) true
  check "arrow.{0, 1}" (mkApp2 (mkConst ``arrow [0, one]) tr nat) false
  check "outParam" (mkApp (mkConst ``outP) tr) true
  -- The sort of the type is hidden behind a definition.
  check "aliased" (mkConst ``aliasedProof) true
  withLocalDeclD `s (mkConst ``Fields) fun s => do
    check "data projection" (.proj ``Fields 0 s) false
    check "proof projection" (.proj ``Fields 1 s) true
  for (u, α, expected) in [(Level.zero, tr, true), (one, nat, false)] do
    withLocalDeclD `s (mkApp (mkConst ``Poly [u]) α) fun s => do
      check "polymorphic projection" (.proj ``PLift 0 (.proj ``Poly 0 s)) expected
    -- The levels of the structure cannot be inferred without instantiating the binder.
    check "polymorphic projection of a bound variable"
      (.lam `s (mkApp (mkConst ``PLift [u]) α) (.proj ``PLift 0 (.bvar 0)) .default) expected
  withLocalDeclD `p (.sort 0) fun p => withLocalDeclD `h p fun h => check "free variable" h true
  let annotated := mkMData {} (mkForall `n .default nat (mkMData {} (.sort 0)))
  withLocalDeclD `P annotated fun P => withLocalDeclD `h (mkApp P five) fun h =>
    check "free variable, predicate with metadata in its type" h true
  withLocalDeclD `P (← mkArrow nat (.sort 0)) fun P => withLocalDeclD `h (mkApp P five) fun h =>
    check "free variable, predicate" h true

run_meta do
  -- `(let h := True.intro; 5) = 6` must be rejected.
  let nat := mkConst ``Nat
  let lhs := Expr.letE `h (mkConst ``True) (mkConst ``True.intro) (mkRawNatLit 5) false
  let type := mkApp3 (mkConst ``Eq [1]) nat lhs (mkRawNatLit 6)
  let value := mkApp2 (mkConst ``Eq.refl [1]) nat lhs
  let .error _ := (← getEnv).addDeclCore 0 1000
      (.thmDecl { name := `bad, levelParams := [], type, value }) none
    | throwError "accepted a proof of `5 = 6`"

run_meta do
  -- Terms the kernel does not support are errors, whatever their head.
  let fails (what : String) (e : Expr) (expected : String) : MetaM Unit := do
    match Kernel.isDefEq (← getEnv) {} e (mkRawNatLit 37) with
    | .ok r => throwError "{what}: expected an error, got {r}"
    | .error ex =>
      let msg ← (ex.toMessageData (← getOptions)).toString
      unless (msg.splitOn expected).length > 1 do throwError "{what}: unexpected error {msg}"
  let tr := mkConst ``True
  let m := Expr.mvar ⟨`m⟩
  fails "metavariable" m "does not support meta variables"
  fails "metavariable head" (mkApp m tr) "does not support meta variables"
  fails "metavariable type" (.lam `h m (.bvar 0) .default) "does not support meta variables"
  fails "unknown constant" (mkApp (mkConst `doesNotExist) tr) "unknown constant"
  fails "unknown free variable" (mkApp (.fvar ⟨`x⟩) tr) "unknown free variable"
  fails "too few levels" (mkApp (mkConst ``poly) tr) "incorrect number of universe levels"
  fails "too many levels" (mkConst ``True.intro [0]) "incorrect number of universe levels"
  fails "projection out of range" (.proj ``Fields 2 (mkConst ``Nat)) "invalid projection"
  fails "projection of a non-structure" (.proj ``Nat 0 (mkConst ``Nat)) "invalid projection"
