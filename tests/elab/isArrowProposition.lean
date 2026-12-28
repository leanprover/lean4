module
import Lean
import all Lean.Meta.InferType

/-! Check binder lookup and bounded allocation when classifying a dependent result as a proposition. -/

open Lean Meta

run_meta do
  let nat := mkConst ``Nat
  let prop := mkSort .zero
  let ty := mkSort .one
  let bind := fun a b => mkForall `a .default a b
  let test := fun t n r => do
    unless (← isArrowProposition {} t n) == r do
      throwError "unexpected classification at arity {n}"
  test (bind prop (bind ty (mkBVar 1))) 2 .true
  test (bind prop (bind ty (mkBVar 0))) 2 .false
  test (bind prop (bind ty (mkBVar 2))) 2 .undef
  test (bind prop (mkBVar 0)) 2 .undef
  test (bind (mkApp (mkConst ``outParam [1]) ty) (mkBVar 0)) 1 .false
  let motive := bind nat prop
  let app := mkApp (mkBVar 2) (mkBVar 0)
  let t := bind motive (mkLet `t ty nat (mkMData {} (bind nat app)))
  test t 2 .true
  test (bind (bind nat ty) (mkApp (mkBVar 0) nat)) 1 .false
  test (bind (bind nat ty) (mkBVar 0)) 1 .undef
  let u := mkSort (.param `u)
  let poly := bind u (mkBVar 0)
  for (v, r) in [(Level.zero, LBool.true), (.one, .false), (.param `v, .undef)] do
    guard ((← isArrowProposition ⟨[`u], [v]⟩ poly 1) == r)
  let depth := 512
  let deep := bind prop <| Nat.iterate (bind nat) depth (mkBVar depth)
  let start ← IO.getNumHeartbeats
  test deep (depth+1) .true
  if (← IO.getNumHeartbeats) - start > 128 then
    throwError "allocated intermediate results while returning through the binders"
