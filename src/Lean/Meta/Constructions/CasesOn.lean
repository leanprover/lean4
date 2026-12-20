/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.AddDecl
public import Lean.Meta.Basic
public import Lean.Meta.InferType

public section

namespace Lean

open Meta

/--
Builds `I.casesOn` for `declName` from its recursor `I.rec`.

`I.casesOn` takes the parameters, the motive, the indices, the major premise and then one minor
premise per constructor of `I`, which receives the constructor's fields but no induction hypotheses.
It is defined as an application of `I.rec`, where
* the minor premises of `I.rec` for `I`'s constructors discard the induction hypotheses and apply
  the corresponding minor premise of `I.casesOn` to the remaining fields, and
* the motives and minor premises for the other types of a mutual or nested inductive are constant
  functions to a unit type and its element.

For example, for `List` this is
```
@[reducible] def List.casesOn.{u_1, u} : {α : Type u} → {motive : List α → Sort u_1} →
    (t : List α) → motive [] → ((head : α) → (tail : List α) → motive (head :: tail)) → motive t :=
  fun {α} {motive} t nil cons => List.rec nil (fun head tail tail_ih => cons head tail) t
```
-/
def mkCasesOnFromRec (declName : Name) : MetaM DefinitionVal := do
  let recInfo ← getConstInfoRec (mkRecName declName)
  forallTelescope recInfo.type fun xs body => do
    let params := xs[*...recInfo.numParams]
    let motives := xs[recInfo.numParams...recInfo.getFirstMinorIdx].toArray
    let minors := xs[recInfo.getFirstMinorIdx...recInfo.getFirstIndexIdx]
    let indicesMajor := xs[recInfo.getFirstIndexIdx...*]
    -- `I.rec` returns `motive indices major` for the motive of `I`
    let ourMotive := body.getAppFn
    let lvl ← forallTelescope (← inferType ourMotive) fun _ s => pure s.sortLevel!
    let unit := .const ``PUnit [lvl]
    let star := .const ``PUnit.unit [lvl]
    let mut recApp := .const recInfo.name (recInfo.levelParams.map Level.param)
    recApp := mkAppN recApp params
    for m in motives do
      if m == ourMotive then
        recApp := recApp.app m
      else
        let newMotive ← forallTelescope (← inferType m) fun ys _ => mkLambdaFVars ys unit
        recApp := recApp.app newMotive
    -- transform motives to `PUnit` in induction hypotheses
    -- and keep track of which variables are fields (and not induction hypotheses)
    let rec @[specialize] enterMinor
        (type : Expr) (minorVars : Array Expr) (fields : Array Expr)
        (k : Array Expr → Array Expr → Expr → MetaM DefinitionVal)
        : MetaM DefinitionVal := do
      match type with
      | .forallE nm t b bi => do
        let t := t.instantiateRev minorVars
        let head := t.getForallBody.getAppFn
        if ! motives.contains head then
          withLocalDecl nm bi t fun var => enterMinor b (minorVars.push var) (fields.push var) k
        else if ourMotive == head then
          withLocalDecl nm bi t fun var => enterMinor b (minorVars.push var) fields k
        else
          let t' ← forallTelescope t fun vars _ => mkForallFVars vars unit
          withLocalDecl nm bi t' fun var => enterMinor b (minorVars.push var) fields k
      | _ => k minorVars fields (type.instantiateRev minorVars)
    -- go through the minors and replace them appropriately
    let rec visitMinors (i : Nat) (altVars : Array Expr) (recApp : Expr) := do
      if h : i < minors.size then
        let decl ← minors[i].fvarId!.getDecl
        enterMinor decl.type #[] #[] fun minorVars fields minorBody => do
          if minorBody.getAppFn == ourMotive then
            let newAltType ← mkForallFVars fields minorBody
            withLocalDecl decl.userName decl.binderInfo newAltType fun var => do
              let arg ← mkLambdaFVars minorVars (mkAppN var fields)
              visitMinors (i + 1) (altVars.push var) (recApp.app arg)
          else
            let arg ← mkLambdaFVars minorVars star
            visitMinors (i + 1) altVars (recApp.app arg)
      else
        let value := mkAppN recApp indicesMajor
        let casesOnParams := params ++ #[ourMotive] ++ indicesMajor ++ altVars
        let type ← mkForallFVars casesOnParams body
        let value ← mkLambdaFVars casesOnParams value
        return {
          name := mkCasesOnName declName
          levelParams := recInfo.levelParams
          type
          value
          hints := .abbrev
          safety := if recInfo.isUnsafe then .unsafe else .safe
        }
    visitMinors 0 #[] recApp

/--
Whether `casesOn` for `declName` is built by `mkCasesOnViaProjs?` rather than from the recursor.

A single constructor and no indices make the type structure-like, and large elimination then forces
every field to be a proof, which is what makes the projections available: projecting data out of a
proposition is what `Exists` may not do.
-/
def isCasesOnViaProjs (declName : Name) : MetaM Bool := do
  let .inductInfo indVal ← getConstInfo declName | return false
  -- For a recursive inductive the minor premise of `I.rec` also takes induction hypotheses
  unless indVal.numCtors == 1 && indVal.numIndices == 0 && !indVal.isRec do return false
  unless (← isPropFormerType indVal.type) do return false
  isLargeEliminating declName

/--
Builds a `casesOn`-shaped eliminator for `declName` out of structure projections, or returns `none`
if `isCasesOnViaProjs` does not hold.

`I.casesOn … t minor` as built from `I.rec` reduces only once `t` reduces to a constructor
application, which for a proposition it may never do: proofs are opaque. Applying the minor premise
to the projections of `t` instead sidesteps that. The minor premise expects the fields of
`I.mk x₁ … xₙ` rather than those of `t`, but both are proofs of the same proposition, so proof
irrelevance identifies them.

The result has the same shape as `mkCasesOnFromRec` produces: parameters, motive, major premise,
minor premise. It also matches `recOn`, since the type is not recursive.
-/
def mkCasesOnViaProjs? (declName : Name) : MetaM (Option DefinitionVal) := do
  unless (← isCasesOnViaProjs declName) do return none
  let indVal ← getConstInfoInduct declName
  let recInfo ← getConstInfoRec (mkRecName declName)
  let ctorVal ← getConstInfoCtor indVal.ctors.head!
  withLCtx {} {} do
    -- `recInfo.type` is `∀ params (motive : I params → Sort u) (minor : …) (t : I params), motive t`
    forallBoundedTelescope recInfo.type (some (indVal.numParams + 2)) fun xs majorType => do
      let params := xs.extract 0 indVal.numParams
      let motive := xs[indVal.numParams]!
      let minor := xs[indVal.numParams + 1]!
      let .forallE majorName selfType _ majorBI := majorType | return none
      withLocalDecl majorName majorBI selfType fun major => do
        -- The kernel infers the type of a projection by walking the constructor's telescope up to
        -- the projected field, so checking this is quadratic in the number of fields. Applying the
        -- projection functions instead would be linear, but they do not exist yet at this point.
        let fields := (Array.range ctorVal.numFields).map (Expr.proj declName · major)
        let ys := params ++ #[motive, major, minor]
        let type ← mkForallFVars ys (mkApp motive major)
        let value ← mkLambdaFVars ys (mkAppN minor fields)
        return some (← mkDefinitionValInferringUnsafe (mkCasesOnName declName) recInfo.levelParams
          type value .abbrev)

def mkCasesOn (declName : Name) : MetaM Unit := do
  withTraceNode `Meta.mkCasesOn (fun _ => return m!"{declName}") do
  let name := mkCasesOnName declName
  let decl ← match ← mkCasesOnViaProjs? declName with
    | some decl => pure decl
    | none => mkCasesOnFromRec declName
  addDecl (.defnDecl decl)
  setReducibleAttribute name
  modifyEnv fun env => markAuxRecursor env name
  enableRealizationsForConst name

builtin_initialize
  registerTraceClass `Meta.mkCasesOn

end Lean
