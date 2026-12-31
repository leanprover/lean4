module
import Lean

/-! Empty universe substitutions must leave both instantiation caches untouched. -/

open Lean Meta

run_meta do
  let .defnInfo d ← getConstInfo ``Nat.add | throwError "expected a definition"
  let key := `testEmptySubstitution
  let d := { d with name := key }
  let c := ConstantInfo.defnInfo d
  for _ in [:2] do
    let t ← Core.instantiateTypeLevelParams d.toConstantVal []
    let v ← Core.instantiateValueLevelParams c []
    unless (unsafe ptrEq t d.type) && (unsafe ptrEq v d.value) do
      throwError "rebuilt a monomorphic definition"
  let cache := (← getThe Core.State).cache
  if cache.instLevelType.contains key || cache.instLevelValue.contains key then
    throwError "cached an empty substitution"
  let .defnInfo poly ← getConstInfo ``id | throwError "expected id"
  let t ← Core.instantiateTypeLevelParams poly.toConstantVal [.zero]
  let v ← Core.instantiateValueLevelParams (.defnInfo poly) [.zero]
  unless t == poly.toConstantVal.instantiateTypeLevelParams [.zero] &&
      v == poly.value.instantiateLevelParams poly.levelParams [.zero] do
    throwError "incorrect universe substitution"
  unless (unsafe ptrEq poly.type (← Core.instantiateTypeLevelParams poly.toConstantVal [])) &&
      (unsafe ptrEq poly.value (← Core.instantiateValueLevelParams (.defnInfo poly) [])) do
    throwError "a nonempty substitution leaked into an empty one"
  let cache := (← getThe Core.State).cache
  unless cache.instLevelType.contains poly.name && cache.instLevelValue.contains poly.name do
    throwError "nonempty substitution not cached"
