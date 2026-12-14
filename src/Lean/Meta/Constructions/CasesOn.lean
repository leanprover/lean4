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
import Init.Data.Range.Polymorphic.Iterators

public section

namespace Lean

open Meta

/-- Turns `∀ xs, B` into `∀ xs, unit`. -/
private def mkPiUnit (t unit : Expr) : Expr :=
  match t with
  | .forallE n d b _ => .forallE n d (mkPiUnit b unit) .default
  | _ => unit

/-- Turns `∀ xs, B` into `fun xs => unit`. -/
private def mkFunUnit (t unit : Expr) : Expr :=
  match t with
  | .forallE n d b _ => .lam n d (mkFunUnit b unit) .default
  | _ => unit

/--
Given the fields `ys` of a minor premise of a recursor, calls `k zs nonRec`, where `zs` is `ys` with
each induction hypothesis for a motive other than `mainMotive` replaced by a fresh variable of type
`∀ xs, unit`, and `nonRec` are the fields that are not induction hypotheses.
-/
private partial def withCasesOnMinorFields (motives : Array Expr) (mainMotive unit : Expr)
    (ys : Array Expr) (k : Array Expr → Array Expr → MetaM α) : MetaM α :=
  go 0 #[] #[]
where
  go (i : Nat) (zs nonRec : Array Expr) : MetaM α := do
    if h : i < ys.size then
      let y := ys[i]
      let yDecl ← y.fvarId!.getDecl
      let head := yDecl.type.getForallBody.getAppFn
      if motives.contains head then
        if head == mainMotive then
          go (i + 1) (zs.push y) nonRec
        else
          withLocalDecl yDecl.userName yDecl.binderInfo (mkPiUnit yDecl.type unit) fun z =>
            go (i + 1) (zs.push z) nonRec
      else
        go (i + 1) (zs.push y) (nonRec.push y)
    else
      k zs nonRec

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
  let .inductInfo indVal ← getConstInfo declName
    | throwError "error in `casesOn` generation, `{declName}` is not an inductive datatype"
  let recInfo ← getConstInfoRec (mkRecName declName)
  let lvls := recInfo.levelParams.map mkLevelParam
  let elimLvl :=
    if recInfo.levelParams.length == indVal.levelParams.length then .zero else lvls.head!
  let unit := mkConst ``PUnit [elimLvl]
  let star := mkConst ``PUnit.unit [elimLvl]
  let some mainIdx := recInfo.all.findIdx? (· == declName)
    | throwError "error in `casesOn` generation, `{declName}` not found in `{recInfo.name}`"
  -- The minor premises of `I.rec` are grouped by the types in `all`, followed by those for the
  -- auxiliary types of a nested inductive
  let mut mainMinorsStart := 0
  for j in recInfo.all.take mainIdx do
    mainMinorsStart := mainMinorsStart + (← getConstInfoInduct j).numCtors
  forallTelescope recInfo.type fun xs body => do
    let numParamsMotives := recInfo.numParams + recInfo.numMotives
    let params := xs[*...recInfo.numParams]
    let motives := xs[recInfo.numParams...numParamsMotives].toArray
    let minors := xs[numParamsMotives...(numParamsMotives + recInfo.numMinors)].toArray
    let indicesMajor := xs[(numParamsMotives + recInfo.numMinors)...*]
    let mainMotive := motives[mainIdx]!
    let motiveArgs ← motives.mapIdxM fun j motive => do
      if j == mainIdx then return motive else return mkFunUnit (← motive.fvarId!.getType) unit
    let mainMinors := minors[mainMinorsStart...(mainMinorsStart + indVal.numCtors)].toArray
    let casesOnMinorDecls ← mainMinors.mapM fun minor => do
      let decl ← minor.fvarId!.getDecl
      let type ← forallTelescope decl.type fun ys b =>
        withCasesOnMinorFields motives mainMotive unit ys fun _ nonRec => mkForallFVars nonRec b
      return (decl.userName, decl.binderInfo, fun _ => pure type)
    withLocalDecls casesOnMinorDecls fun casesOnMinors => do
      let mut recMinorArgs := #[]
      for h : i in *...minors.size do
        let casesOnMinor? :=
          if mainMinorsStart ≤ i then casesOnMinors[i - mainMinorsStart]? else none
        let arg ← forallTelescope (← minors[i].fvarId!.getType) fun ys _ =>
          withCasesOnMinorFields motives mainMotive unit ys fun zs nonRec =>
            mkLambdaFVars zs (casesOnMinor?.elim star (mkAppN · nonRec))
        recMinorArgs := recMinorArgs.push arg
      let casesOnParams := params ++ #[mainMotive] ++ indicesMajor ++ casesOnMinors
      let value := mkAppN (mkConst recInfo.name lvls)
        (params ++ motiveArgs ++ recMinorArgs ++ indicesMajor)
      let type ← mkForallFVars casesOnParams body
      let value ← mkLambdaFVars casesOnParams value
      mkDefinitionValInferringUnsafe (mkCasesOnName declName) recInfo.levelParams type value .abbrev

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
