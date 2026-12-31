module
import Lean
import all Lean.Environment
import all Lean.Meta.GetUnfoldableConst

/-!
Check unfolding on imported and local declarations. Exercise custom transparency
and the separate behavior for unknown names, axioms and theorems.
-/

open Lean Meta

example (env : Environment) (n : Name) (skip : Bool) :
    env.find? n skip = (env.findAsync? n skip).map AsyncConstantInfo.toConstantInfo := by
  unfold Environment.find? Environment.findAsync? Environment.withAsyncConst
  split <;> rfl

example (env : Environment) (n : Name) (skip : Bool) :
    env.findConstVal? n skip = (env.findAsync? n skip).map AsyncConstantInfo.toConstantVal := by
  unfold Environment.findConstVal? Environment.findAsync? Environment.withAsyncConst
  split <;> rfl

-- The equality is between MetaM computations, including errors and diagnostic updates.
example (name : Name) (onMissing onAxiom : MetaM (Option ConstantInfo)) :
    getUnfoldableConstCore? name onMissing onAxiom = (do
      let some ci := (← getEnv).findAsync? name | onMissing
      match ci.kind with
      | .defn => if (← canUnfold ci.toConstantInfo) then return ci.toConstantInfo else return none
      | .axiom => onAxiom
      | _ => return none) := by
  unfold getUnfoldableConstCore?
  congr 1
  funext env
  unfold Environment.findAsync? Environment.withAsyncConst
  split
  · rfl
  · cases env.findAsyncCore? name <;> rfl

def localDef (x : Nat) := x
theorem localThm : True := True.intro
axiom localAx : Nat

run_meta do
  let checkBoth (name : Name) (value : Bool) : MetaM Unit := do
    let a ← getUnfoldableConst? name
    let b ← getUnfoldableConstNoEx? name
    guard (a.isSome == value && b.isSome == value)
    if let some v := a then guard (v.name == name)
    if let some v := b then guard (v.name == name)
  for name in [``Nat.add, ``localDef] do
    withTransparency .all <| checkBoth name true
    withTransparency .none <| checkBoth name false
    withCanUnfoldPred (fun _ info => pure (info.name == ``localDef)) <|
      checkBoth name (name == ``localDef)
  for name in [``Nat, ``Nat.zero, ``Nat.rec, ``True.intro, ``Nat.add_comm,
      ``Classical.choice, ``localThm, ``localAx] do
    withTransparency .all <| checkBoth name false
  guard (← getUnfoldableConstNoEx? `unknownDefForUnfolding).isNone
  let failed ← try
    discard <| getUnfoldableConst? `unknownDefForUnfolding
    pure false
  catch _ => pure true
  guard failed

run_meta do
  withOptions (diagnostics.set · true) do
    for name in [``Classical.choice, ``localAx] do
      resetUnfoldAxiom
      guard (← getUnfoldableConst? name).isNone
      guard ((← get).diag.unfoldAxiomCounter.find? name).isNone
      guard (← getUnfoldableConstNoEx? name).isNone
      guard ((← get).diag.unfoldAxiomCounter.find? name == some 1)
