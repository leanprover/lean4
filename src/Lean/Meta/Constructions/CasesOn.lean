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
Calls `k zs nonRec` on the fields `ys` of a minor premise, where `zs` is `ys` with each induction
hypothesis for a motive other than `motive` replaced by a variable of type `∀ xs, unit`, and
`nonRec` are the fields that are not induction hypotheses.
-/
private def withCasesOnMinorFields (motives : Array Expr) (motive unit : Expr)
    (k : Array Expr → Array Expr → MetaM α) (ys : List Expr) : MetaM α :=
  go #[] #[] ys
where
  go (zs nonRec : Array Expr) : List Expr → MetaM α
  | [] => k zs nonRec
  | y :: ys => do
    let decl ← y.fvarId!.getDecl
    let head ← forallTelescope decl.type fun _ b => pure b.getAppFn
    if !motives.contains head then
      go (zs.push y) (nonRec.push y) ys
    else if head == motive then
      go (zs.push y) nonRec ys
    else
      let type ← forallTelescope decl.type fun xs _ => mkForallFVars xs unit
      withLocalDecl decl.userName decl.binderInfo type fun z => go (zs.push z) nonRec ys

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
    let numParamsMotives := recInfo.numParams + recInfo.numMotives
    let params := xs[*...recInfo.numParams]
    let motives := xs[recInfo.numParams...numParamsMotives].toArray
    let minors := xs[numParamsMotives...(numParamsMotives + recInfo.numMinors)].toArray
    let indicesMajor := xs[(numParamsMotives + recInfo.numMinors)...*]
    -- `I.rec` returns `motive indices major` for the motive of `I`
    let motive := body.getAppFn
    let lvl ← forallTelescope (← inferType motive) fun _ s => pure s.sortLevel!
    let unit := mkConst ``PUnit [lvl]
    let star := mkConst ``PUnit.unit [lvl]
    let motiveArgs ← motives.mapM fun m => do
      if m == motive then return m
      forallTelescope (← inferType m) fun ys _ => mkLambdaFVars ys unit
    let mainMinors ← minors.filterM fun minor => do
      forallTelescope (← inferType minor) fun _ b => pure (b.getAppFn == motive)
    let altDecls ← mainMinors.mapM fun minor => do
      let decl ← minor.fvarId!.getDecl
      let type ← forallTelescope decl.type fun ys b =>
        withCasesOnMinorFields motives motive unit (ys := ys.toList) fun _ nonRec =>
          mkForallFVars nonRec b
      return (decl.userName, decl.binderInfo, fun _ => pure type)
    withLocalDecls altDecls fun alts => do
      let recMinorArgs ← minors.mapM fun minor => do
        let alt? := (mainMinors.zip alts).find? (·.1 == minor) |>.map (·.2)
        forallTelescope (← inferType minor) fun ys _ =>
          withCasesOnMinorFields motives motive unit (ys := ys.toList) fun zs nonRec =>
            mkLambdaFVars zs (alt?.elim star (mkAppN · nonRec))
      let value := mkAppN (mkConst recInfo.name (recInfo.levelParams.map mkLevelParam))
        (params ++ motiveArgs ++ recMinorArgs ++ indicesMajor)
      let casesOnParams := params ++ #[motive] ++ indicesMajor ++ alts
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
