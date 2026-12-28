module
import Lean

/-! Reuse alternating universe substitutions without crossing types, values or declarations. -/

open Lean Meta

private theorem sameUniverse {α : Sort u} (x : α) : x = x := rfl

run_meta do
  let .defnInfo d ← getConstInfo ``id | throwError "expected id"
  let c := ConstantInfo.defnInfo d
  let type := Core.instantiateTypeLevelParams d.toConstantVal
  let val := Core.instantiateValueLevelParams c
  let t₀ ← type [.zero]
  let v₀ ← val [.zero]
  for u in [.one, .zero, .one] do
    let t ← type [u]
    let v ← val [u]
    unless t == d.toConstantVal.instantiateTypeLevelParams [u] &&
        v == d.value.instantiateLevelParams d.levelParams [u] do
      throwError "incorrect substitution"
    if u.isZero then
      unless (unsafe ptrEq t t₀) && (unsafe ptrEq v v₀) do
        throwError "rebuilt alternating substitutions"
  for i in [:20] do
    let us := [Level.ofNat i]
    unless (← type us) == d.toConstantVal.instantiateTypeLevelParams us &&
        (← val us) == d.value.instantiateLevelParams d.levelParams us do
      throwError "incorrect substitution after eviction"
  let other := { d with type := mkSort 1, value := mkConst ``Nat }
  discard <| type [.zero]
  discard <| val [.zero]
  discard <| type [.one]
  discard <| val [.one]
  unless (← Core.instantiateTypeLevelParams other.toConstantVal [.zero]) == other.type &&
      (← Core.instantiateValueLevelParams (.defnInfo other) [.zero]) == other.value do
    throwError "reused a different declaration"

  discard <| type [.one]
  discard <| val [.one]
  let renamed := { d with levelParams := [`unused] }
  unless (← Core.instantiateTypeLevelParams renamed.toConstantVal [.one]) == d.type &&
      (← Core.instantiateValueLevelParams (.defnInfo renamed) [.one]) == d.value do
    throwError "reused different level binders"

  let thm ← getConstInfo ``sameUniverse
  discard <| Core.instantiateValueLevelParams thm [.one] (allowOpaque := true)
  let leaked ← try
    discard <| Core.instantiateValueLevelParams thm [.one]
    pure true
  catch _ => pure false
  if leaked then throwError "unfolded an opaque declaration through the cache"
