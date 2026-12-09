/-
Copyright (c) 2026 Robin Arnez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Arnez
-/
module

prelude
public import Lean.Elab.Deriving.Meta.Util
public import Init.Data.String.Modify

public section

namespace Lean.Meta.CmpHelper

register_builtin_option backward.deriving.comparisons.old : Bool := {
  defValue := false
  descr :=
    "Use the old deriving handler for comparison type classes \
      (i.e. `BEq`, `Ord` and `DecidableEq`).\
      \n\n\
      While the new deriving handler generally supports more options, it does not yet handle some \
      cases that were supported before, in particular certain inductives with complex indices."
}

register_builtin_option deriving.comparisons.linear_construction_threshold : Nat := {
  defValue := 5
  descr :=
    "If the inductive data type has this many or more constructors, use a different \
      implementation for deriving comparison type classes (that is, `BEq`, `Ord` and `DecidableEq`)\
      \n    that avoids the quadratic code size produced by the default implementation."
}

register_builtin_option deriving.comparisons.noEquations : Bool := {
  defValue := false
  descr :=
    "The new deriving handlers for comparison type classes eagerly creates equations for the \
      operations. This is necessary for `DecidableEq` to work properly but may be turned off for \
      performance reasons if necessary for `BEq` and `Ord`. In the future, this option may become \
      unnecessary due to speedups in equation generation."
}

structure Kind where
  /-- The name of the comparison type class -/
  className : Name
  /-- The name of the constructor of `className` -/
  classCtorName : Name := .str className "mk"
  /-- The name of the field of `className` -/
  cmpFieldName : Name
  /-- The field name of `className` without `className` -/
  cmpFieldSuffix : Name := cmpFieldName.replacePrefix className .anonymous
  /-- The name of the reflexivity law type class -/
  reflClassName : Name
  /-- The name of the constructor of `reflClassName` -/
  reflCtorName : Name := .str className "mk"
  /-- The name of the field of `reflClassName` -/
  reflFieldName : Name
  /-- The name of the lawful equality type class like `LawfulBEq` or `LawfulEqOrd` -/
  lawfulEqClassName : Name
  /-- The name of the constructor of `lawfulEqClassName` -/
  lawfulEqCtorName : Name := .str className "mk"
  /-- The name of the field of `lawfulEqClassName` -/
  lawfulEqFieldName : Name
  /-- The suffix for helper declarations -/
  helperSuffix : String := "_" ++ className.getString!.toLower ++ "Helper"
  /-- The suffix for equation lemmas for helper declarations -/
  unfoldSuffix : String := helperSuffix ++ "_unfold"
  /--
  `resType : Type` is the return type of the comparison function, e.g. `Bool` for `BEq` and
  `Ordering` for `Ord`.
  -/
  resType : Expr
  /-- `eqVal : resType` is the result of comparing two equal things. -/
  eqVal : Expr
  /--
  `chain : resType → resType → resType` is the chaining operator satisfying
  `chain a b = eqVal ↔ a = eqVal ∧ b = eqVal`.
  -/
  chain : Expr
  /-- A theorem `chainIntro : ∀ a b : resType, a = eqVal → b = eqVal → chain a b = eqVal`. -/
  chainIntro : Expr
  /-- A theorem `chainLeft : ∀ a b : resType, chain a b = eqVal → a = eqVal`. -/
  chainLeft : Expr
  /-- A theorem `chainRight : ∀ a b : resType, chain a b = eqVal → b = eqVal`. -/
  chainRight : Expr
  /--
  `depChain : (a : resType) → (a = eqVal → resType) → resType` is the dependent chaining operator
  satisfying `depChain a b = eqVal ↔ ∃ h : a = eqVal, b h = eqVal`.
  -/
  depChain : Expr
  /--
  A theorem
  ```
  depChainIntro : (a : resType) → (b : a = eqVal → resType) → (h : a = eqVal) → b h = eqVal
    → depChain a b = eqVal
  ```
  -/
  depChainIntro : Expr
  /--
  A theorem
  ```
  depChainLeft : (a : resType) → (b : a = eqVal → resType) → depChain a b = eqVal → a = eqVal
  ```
  -/
  depChainLeft : Expr
  /--
  A theorem
  ```
  depChainRight : (a : resType) → (b : a = eqVal → resType) → (h : depChain a b = eqVal)
    → b (depChainLeft a b h) = eqVal
  ```
  -/
  depChainRight : Expr
  /-- Returns the value of type `resType` used for different constructor indices. -/
  compareIndices : Nat → Nat → Expr
  /--
  `falseBranch : Nat → Nat → resType` is a function that computes `compareIndices` under the
  assumption that both indices are different.
  -/
  falseBranch : Expr
  /--
  A theorem
  ```
  {p : Prop} → {cmp : resType} → {l r : Nat} → cmp = falseBranch l r → ¬ l = r → cmp = eqVal → p
  ```
  -/
  elimEqOfNe : Expr

def Kind.beq : Kind where
  className := ``BEq
  cmpFieldName := ``BEq.beq
  reflClassName := ``ReflBEq
  reflFieldName := ``ReflBEq.rfl
  lawfulEqClassName := ``LawfulBEq
  lawfulEqFieldName := ``LawfulBEq.eq_of_beq
  resType := .const ``Bool []
  eqVal := .const ``true []
  chain := .const ``and []
  chainIntro := .const ``Bool.and_eq_true_of_eq_true []
  chainLeft := .const ``Bool.left_eq_true_of_and_eq_true []
  chainRight := .const ``Bool.right_eq_true_of_and_eq_true []
  depChain := .const ``Bool.dand []
  depChainIntro := .const ``Bool.dand_eq_true_of_eq_true []
  depChainLeft := .const ``Bool.left_eq_true_of_dand_eq_true []
  depChainRight := .const ``Bool.right_eq_true_of_dand_eq_true []
  compareIndices a b := toExpr (a == b)
  falseBranch := .lam `a Nat.mkType (.lam `b Nat.mkType (.const ``false []) .default) .default
  elimEqOfNe := .const ``Bool.Internal.elim_eq_of_ne []

def Kind.ord : Kind where
  className := ``Ord
  cmpFieldName := ``compare
  reflClassName := ``Std.ReflOrd
  reflFieldName := ``Std.ReflOrd.compare_self
  lawfulEqClassName := ``Std.LawfulEqOrd
  lawfulEqFieldName := ``Std.LawfulEqOrd.eq_of_compare
  resType := .const ``Ordering []
  eqVal := .const ``Ordering.eq []
  chain := .const ``Ordering.then []
  chainIntro := .const ``Ordering.then_eq_eq_of_eq_eq []
  chainLeft := .const ``Ordering.left_eq_eq_of_then_eq_eq []
  chainRight := .const ``Ordering.right_eq_eq_of_then_eq_eq []
  depChain := .const ``Ordering.dthen []
  depChainIntro := .const ``Ordering.dthen_eq_eq_of_eq_eq []
  depChainLeft := .const ``Ordering.left_eq_eq_of_dthen_eq_eq []
  depChainRight := .const ``Ordering.right_eq_eq_of_dthen_eq_eq []
  compareIndices a b := toExpr (compare a b)
  falseBranch := mkApp2 (.const ``compare [0]) Nat.mkType (.const ``instOrdNat [])
  elimEqOfNe := .const ``Ordering.Internal.elim_eq_of_ne []

def Kind.mkHelperName : Kind → Name → Environment → Name
  | k, nm, env => Id.run do
    let res := .str nm k.helperSuffix
    if isPrivateName nm then
      return res
    let some info := isInductiveCore? env nm
      | unreachable!
    -- we want this to produce a deterministic output regardless of which module we are in
    -- because we might derive `BEq` in one module but prove the `refl` theorem only in another
    -- module through `import all`
    if let some pfx := info.ctors.findSome? privatePrefix? then
      return pfx.appendCore res
    else
      return res

def Kind.isHelperName? : Kind → Name → Environment → Option Name
  | k, .str nm suffix, env => do
    if suffix != k.helperSuffix then none
    if isInductiveCore env nm then
      return nm
    else
      let nm ← privateToUserName? nm
      guard <| isInductiveCore env nm
      return nm
  | _, _, _ => none

def Kind.mkEq (k : Kind) (e : Expr) : Expr := mkApp3 (.const ``Eq [1]) k.resType e k.eqVal

def Kind.mkCtorIdxLemmaName (_k : Kind) (helperName : Name) : Name := helperName.str "of_ctorIdx_ne"

def Kind.mkUnfoldName (k : Kind) (helperName ctorName : Name) : Name :=
  let res := ctorName.str k.unfoldSuffix
  if isPrivateName res then
    res
  else if let some pfx := privatePrefix? helperName then
    pfx.appendCore res
  else
    res

def Kind.mkReflName (k : Kind) (indName : Name) (env : Environment) : Name :=
  (k.mkHelperName indName env).str "refl"

def Kind.mkLawfulName (k : Kind) (indName : Name) (env : Environment) : Name :=
  (k.mkHelperName indName env).str "lawful"

def Kind.lemmaSuffixes : List String := ["of_ctorIdx_ne", "refl", "lawful"]

def Kind.classCtor : Kind → Level → Expr → Expr
  | k, u, α => .app (.const k.classCtorName [u]) α

def Kind.cmpField : Kind → Level → Expr → Expr
  | k, u, α => .app (.const k.cmpFieldName [u]) α

/-- Given all variables for a minor, returns `(fields, idxOfField, ihs)`. -/
def decodeMinorVars (vars : Array Expr) (idxOfMotive : FVarIdMap Nat)
    : MetaM (Array Expr × FVarIdMap Nat × Array (Option (Expr × Nat))) := do
  let mut fields := #[]
  let mut idxOfField := {}
  let mut ihs := #[]
  for var in vars do
    let ty ← inferType var
    if let .fvar f := ty.getForallBody.getAppFn then
      if let some idx := idxOfMotive.get? f then
        let thing := ty.getForallBody.appArg!.getAppFn.fvarId!
        ihs := ihs.set! (idxOfField.get! thing) (some (var, idx))
        continue
    idxOfField := idxOfField.insert var.fvarId! fields.size
    fields := fields.push var
    ihs := ihs.push none
  return (fields, idxOfField, ihs)

inductive CmpHelperStrategy where
  | doubleMatch
  | withCtorIdx

def makePreDefinitionWithStructuralHint
    (levelParams : List Name) (declName : Name) (type value : Expr) (majorIdx : Nat)
    (isUnsafe : Bool) (isMeta : Bool)
    : MetaM Elab.PreDefinition := do
  if isMeta then
    modifyEnv (markMeta · declName)
  let numArgs := value.getNumHeadLambdas
  let ref ← getRef
  return {
    ref
    levelParams
    type
    value
    declName
    kind := .def
    modifiers := {
      computeKind := if isMeta then .meta else .regular
      recKind := .default
      attrs := #[{ name := `specialize, stx := Unhygienic.run `(attr| specialize) }]
      isUnsafe
    }
    binders := .missing
    termination :=
      if isUnsafe then
        .none
      else {
        ref
        terminationBy?? := none
        terminationBy? :=
          some { ref, structural := true, vars := #[mkIdent `x], body := mkIdent `x }
        partialFixpoint? := none
        decreasingBy? := none
        extraParams := numArgs - majorIdx
        warnIfRedundant := false
      }
  }

def makeCmpHelperDoubleMatch
    (kind : Kind) (helperName : Name) (levelParams : List Name) (lparams : List Level)
    (params : Array Expr) (moreVars : Array Expr) (indName : Name) (ctorCases : Array Expr)
    (isUnsafe : Bool)
    : MetaM Elab.PreDefinition := do
  let info ← getConstInfoInduct indName
  let casesOnAppBase := mkAppN (.const (mkCasesOnName indName) (1 :: lparams)) params
  let casesOnType ← inferType casesOnAppBase
  let .forallE _ motiveType body _ := casesOnType
    | unreachable!
  forallTelescope motiveType fun lvars _ => do
    forallTelescope motiveType fun rvars _ => do
      let motive ← mkLambdaFVars lvars kind.resType
      let casesOnAppBase := casesOnAppBase.app motive
      let outerCasesOn := mkAppN casesOnAppBase lvars
      let innerCasesOnBase := mkAppN casesOnAppBase rvars
      let altsType := (body.instantiate1 motive).getForallBodyMaxDepth lvars.size
      let mut outerIter := altsType
      let mut i := 0
      let mut outerApp := outerCasesOn
      repeat
        let .forallE _ laltType more _ := outerIter
          | break
        outerApp :=
          outerApp.app <| ← forallTelescope laltType fun lfields _ => do
            let mut innerIter := altsType
            let mut j := 0
            let mut innerApp := innerCasesOnBase
            repeat
              let .forallE _ raltType more _ := innerIter
                | break
              innerApp :=
                innerApp.app <| ← forallTelescope raltType fun rfields _ => do
                  let val ←
                    if i = j then
                      instantiateMVars <| ctorCases[i]!.beta (lfields ++ rfields)
                    else
                      pure <| kind.compareIndices i j
                  mkLambdaFVars rfields val
              innerIter := more
              j := j + 1
            mkLambdaFVars lfields innerApp
        outerIter := more
        i := i + 1
      let type ←
        mkForallFVars (params ++ moreVars ++ lvars ++ rvars) kind.resType
          (binderInfoForMVars := .default)
      let value ←
        mkLambdaFVars (params ++ moreVars ++ lvars ++ rvars) outerApp
          (binderInfoForMVars := .default)
      makePreDefinitionWithStructuralHint levelParams helperName type value
        (params.size + moreVars.size + lvars.size - 1) isUnsafe (isMarkedMeta (← getEnv) info.name)

def makeCmpHelperCtorIdx
    (kind : Kind) (helperName : Name) (levelParams : List Name) (lparams : List Level)
    (params : Array Expr) (moreVars : Array Expr) (indName : Name) (ctorCases : Array Expr)
    (isUnsafe : Bool)
    : MetaM Elab.PreDefinition := do
  let info ← getConstInfoInduct indName
  let casesOnApp := mkAppN (.const (mkCasesOnName indName) (1 :: lparams)) params
  let casesOnType ← inferType casesOnApp
  let .forallE _ motiveType body _ := casesOnType
    | unreachable!
  forallTelescope motiveType fun lvars _ => do
    forallTelescope motiveType fun rvars _ => do
      let lctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) lvars
      let rctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) rvars
      let ctorIdxEq := mkApp3 (.const ``Eq [1]) Nat.mkType rctorIdx lctorIdx
      let ctorIdxEqImp := .forallE `hcidx ctorIdxEq kind.resType .default
      let motive ← mkLambdaFVars lvars ctorIdxEqImp
      let innerMotive ← mkLambdaFVars rvars kind.resType
      let mut casesOnApp := mkAppN (casesOnApp.app motive) lvars
      let mut altsType := (body.instantiate1 motive).getForallBodyMaxDepth lvars.size
      let mut i := 0
      let mut ctors := info.ctors
      repeat
        let ctor :: moreCtors := ctors
          | break
        let .forallE _ laltType more _ := altsType
          | break
        casesOnApp :=
          casesOnApp.app <| ← forallTelescope laltType fun lfields _ => do
            withLocalDeclD `hidx (mkApp3 (.const ``Eq [1]) Nat.mkType rctorIdx (.lit (.natVal i)))
              fun hidx => do
                let innerApp :=
                  mkAppN (.const (mkConstructorElimName indName ctor) (1 :: lparams)) params
                let innerApp := (mkAppN (innerApp.app innerMotive) rvars).app hidx
                let minor ←
                  forallTelescope laltType fun rfields _ => do
                    mkLambdaFVars rfields <|
                      ← instantiateMVars <| ctorCases[i]!.beta (lfields ++ rfields)
                let mut innerApp := innerApp.app minor
                if lfields.isEmpty then
                  innerApp := minor
                mkLambdaFVars (lfields.push hidx) innerApp
        ctors := moreCtors
        altsType := more
        i := i + 1
      let ctorIdxEq := mkApp3 (.const ``Eq [1]) Nat.mkType rctorIdx lctorIdx
      let ctorIdxDecEq := mkApp2 (.const ``Nat.decEq []) rctorIdx lctorIdx
      let falseBranch := .lam `hidx (mkNot ctorIdxEq) (kind.falseBranch.beta #[lctorIdx, rctorIdx]) .default
      let boolCases :=
        mkApp5 (.const ``dite [1]) kind.resType ctorIdxEq ctorIdxDecEq casesOnApp falseBranch
      let type ←
        mkForallFVars (params ++ moreVars ++ lvars ++ rvars) kind.resType
          (binderInfoForMVars := .default)
      let value ←
        mkLambdaFVars (params ++ moreVars ++ lvars ++ rvars) boolCases
          (binderInfoForMVars := .default)
      makePreDefinitionWithStructuralHint levelParams helperName type value
        (params.size + moreVars.size + lvars.size - 1) isUnsafe (isMarkedMeta (← getEnv) info.name)

def makeCmpHelperEquation
    (kind : Kind) (helperName : Name) (levelParams : List Name) (lparams : List Level)
    (params : Array Expr) (moreVars : Array Expr) (indName ctorName : Name) (eqn : Expr)
    : MetaM Unit := do
  let unfoldThm? ← getUnfoldEqnFor? helperName
  lambdaTelescope eqn fun allFields res => do
    let lfields := allFields[0...allFields.size / 2]
    let rfields := allFields[(allFields.size / 2)...*]
    let lctorApp := mkAppN (mkAppN (.const ctorName lparams) params) lfields
    let rctorApp := mkAppN (mkAppN (.const ctorName lparams) params) rfields
    let ltype ← inferType lctorApp
    let rtype ← inferType rctorApp
    assert! ltype.getAppFn.isConstOf indName
    assert! rtype.getAppFn.isConstOf indName
    let lindices := ltype.getAppArgs.drop params.size
    let rindices := rtype.getAppArgs.drop params.size
    let helperApp := mkAppN (mkAppN (.const helperName lparams) params) moreVars
    let helperApp := (mkAppN ((mkAppN helperApp lindices).app lctorApp) rindices).app rctorApp
    let eq := mkApp3 (.const ``Eq [1]) kind.resType helperApp res
    let mut proof := mkApp2 (.const ``rfl [1]) kind.resType helperApp
    if let some thm := unfoldThm? then
      proof := mkAppN (mkAppN (.const thm lparams) params) moreVars
      proof := (mkAppN ((mkAppN proof lindices).app lctorApp) rindices).app rctorApp
    let type ← mkForallFVars (params ++ moreVars ++ allFields) eq (binderInfoForMVars := .default)
    let value ←
      mkLambdaFVars (params ++ moreVars ++ allFields) proof (binderInfoForMVars := .default)
    addDecl <| .thmDecl { name := kind.mkUnfoldName helperName ctorName, levelParams, type, value }

-- Not (c.ctorIdx = c'.ctorIdx) → helper c c' = kind.falseBranch c.ctorIdx c'.ctorIdx
def makeCmpHelperCtorIdxLawDoubleMatch
    (kind : Kind) (helperName : Name) (levelParams : List Name) (lparams : List Level)
    (params : Array Expr) (moreVars : Array Expr) (indName : Name)
    : MetaM Unit := do
  let unfoldThm? ← getUnfoldEqnFor? helperName
  let casesOnAppBase := mkAppN (.const (mkCasesOnName indName) (0 :: lparams)) params
  let casesOnType ← inferType casesOnAppBase
  let .forallE _ motiveType body _ := casesOnType
    | unreachable!
  forallTelescope motiveType fun lvars _ => do
    forallTelescope motiveType fun rvars _ => do
      let lctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) lvars
      let rctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) rvars
      let ctorIdxEq := mkApp3 (.const ``Eq [1]) Nat.mkType rctorIdx lctorIdx
      let cmp := mkAppN (mkAppN (.const helperName lparams) params) moreVars
      let cmp := mkAppN (mkAppN cmp lvars) rvars
      let rhs := mkApp3 (.const ``Eq [1]) kind.resType cmp (kind.falseBranch.beta #[lctorIdx, rctorIdx])
      let goal ← mkArrow (mkNot ctorIdxEq) rhs
      let motive ← mkLambdaFVars lvars goal
      let mut outerIter := (body.instantiate1 motive).getForallBodyMaxDepth lvars.size
      let mut i := 0
      let mut outerApp := mkAppN (casesOnAppBase.app motive) lvars
      repeat
        let .forallE _ laltType more _ := outerIter
          | break
        outerApp :=
          outerApp.app <| ← forallTelescope laltType fun lfields newGoal => do
            let mut j := 0
            let innerMotive ← mkLambdaFVars rvars newGoal.headBeta
            let mut innerApp := mkAppN (casesOnAppBase.app innerMotive) rvars
            let mut innerIter := (body.instantiate1 innerMotive).getForallBodyMaxDepth rvars.size
            repeat
              let .forallE _ raltType more _ := innerIter
                | break
              innerApp :=
                innerApp.app <| ← forallTelescope raltType fun rfields goal => do
                  let .forallE _ t b _ := goal.headBeta
                    | unreachable!
                  let val ←
                    if i = j then
                      pure <| mkApp3 (mkConst ``absurd [0])
                        (mkApp3 (.const ``Eq [1]) Nat.mkType (mkRawNatLit i) (mkRawNatLit i)) b
                        (mkApp2 (.const ``Eq.refl [1]) Nat.mkType (mkRawNatLit i))
                    else
                      let lhs := b.appFn!.appArg!
                      assert! lhs.isAppOf helperName
                      let mut proof :=
                        mkApp2 (.const ``rfl [1]) kind.resType (kind.compareIndices i j)
                      if let some thm := unfoldThm? then
                        proof := lhs.replaceFn thm
                      pure <| .lam `x t proof .default
                  mkLambdaFVars rfields val
              innerIter := more
              j := j + 1
            mkLambdaFVars lfields innerApp
        outerIter := more
        i := i + 1
      let type ←
        mkForallFVars (params ++ moreVars ++ lvars ++ rvars) goal (binderInfoForMVars := .default)
      let value ←
        mkLambdaFVars (params ++ moreVars ++ lvars ++ rvars) outerApp
          (binderInfoForMVars := .default)
      addDecl <| .thmDecl { name := kind.mkCtorIdxLemmaName helperName, levelParams, type, value }

def makeCmpHelperCtorIdxLaw
    (kind : Kind) (helperName : Name) (levelParams : List Name) (lparams : List Level)
    (params : Array Expr) (moreVars : Array Expr) (indName : Name)
    : MetaM Unit := do
  let unfoldThm? ← getUnfoldEqnFor? helperName
  let casesOnAppBase := mkAppN (.const (mkCasesOnName indName) (0 :: lparams)) params
  let casesOnType ← inferType casesOnAppBase
  let .forallE _ motiveType _ _ := casesOnType
    | unreachable!
  forallTelescope motiveType fun lvars _ => do
    forallTelescope motiveType fun rvars _ => do
      let vars := params ++ moreVars ++ lvars ++ rvars
      let cmp := mkAppN (.const helperName lparams) vars
      let (mid, eqProof) ←
        match unfoldThm? with
        | none =>
          let info ← getConstInfo helperName
          let rhs := (← instantiateValueLevelParams info lparams).beta vars
          let proof := mkApp2 (.const ``rfl [1]) kind.resType cmp
          pure (rhs, proof)
        | some thm =>
          let proof := mkAppN (.const thm lparams) vars
          let some (_, _, rhs) := (← inferType proof).eq?
            | throwError "Unexpected unfolding theorem"
          pure (rhs, proof)
      unless mid.isAppOf ``dite do
        return ← makeCmpHelperCtorIdxLawDoubleMatch kind helperName levelParams lparams params
          moreVars indName
      let lctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) lvars
      let rctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indName) lparams) params) rvars
      let ctorIdxEq := mkApp3 (.const ``Eq [1]) Nat.mkType rctorIdx lctorIdx
      let ctorIdxDecEq := mkApp2 (.const ``Nat.decEq []) rctorIdx lctorIdx
      let rhs := kind.falseBranch lctorIdx rctorIdx
      let goalRhs := mkApp3 (.const ``Eq [1]) kind.resType cmp rhs
      let goal ← mkArrow (mkNot ctorIdxEq) goalRhs
      let proof :=
        mkApp6 (.const ``dite_eq_right [1]) ctorIdxEq ctorIdxDecEq (.bvar 0) kind.resType
          mid.appFn!.appArg! mid.appArg!
      let proof := mkApp6 (.const ``Eq.trans [1]) kind.resType cmp mid rhs eqProof proof
      let proof : Expr := .lam `h (mkNot ctorIdxEq) proof .default
      let type ←
        mkForallFVars (params ++ moreVars ++ lvars ++ rvars) goal (binderInfoForMVars := .default)
      let value ←
        mkLambdaFVars (params ++ moreVars ++ lvars ++ rvars) proof (binderInfoForMVars := .default)
      addDecl <| .thmDecl { name := kind.mkCtorIdxLemmaName helperName, levelParams, type, value }

def makeCmpHelpersFromEquations
    (kind : Kind) (levelParams : List Name) (lparams : List Level) (params : Array Expr)
    (moreVars : Array Expr) (cases : Array (Name × Array Expr)) (isUnsafe : Bool)
    : MetaM Unit := do
  let mut predefs : Array Elab.PreDefinition := #[]
  for (indName, ctorCases) in cases do
    let helperName := kind.mkHelperName indName (← getEnv)
    -- we have to use double match for 0 and 1 constructors because of the lack of eliminators
    if ctorCases.size
        < max 2 (deriving.comparisons.linear_construction_threshold.get (← getOptions)) then
      let predef ←
        makeCmpHelperDoubleMatch kind helperName levelParams lparams params moreVars indName
          ctorCases isUnsafe
      predefs := predefs.push predef
    else
      let predef ←
        makeCmpHelperCtorIdx kind helperName levelParams lparams params moreVars indName ctorCases
          isUnsafe
      predefs := predefs.push predef
  let env ← getEnv
  let doExpose :=
    cases.all fun (indName, _) =>
      ! isPrivateName indName
        && (isInductiveCore? env indName).any (·.ctors.all (! isPrivateName ·))
  withLCtx {} {} do
    withExporting (isExporting := doExpose) do
      Elab.Term.TermElabM.run' <| Elab.addPreDefinitions ({}, {}) predefs
  withoutExporting do
    if isUnsafe then return
    if deriving.comparisons.noEquations.get (← getOptions) then return
    for (indName, cases) in cases do
      let helperName := kind.mkHelperName indName (← getEnv)
      let info ← getConstInfoInduct indName
      let ctors := info.ctors
      for ctor in ctors, eqn in cases do
        makeCmpHelperEquation kind helperName levelParams lparams params moreVars indName ctor eqn
      if 2 ≤ cases.size then
        makeCmpHelperCtorIdxLaw kind helperName levelParams lparams params moreVars indName

partial def computeBackDeps (vars : Array Expr) (idxOfVar : FVarIdMap Nat)
    : MetaM (Array (Array Nat)) := do
  -- j ∈ backDeps[i] ↔ fields[i] depends on fields[j]
  let mut backDeps : Array (Array Nat) := Array.emptyWithCapacity vars.size
  for h : j in 0...vars.size do
    let field := vars[j]
    let type ← inferType field
    let state := collectFVars {} type
    let mut myBackDeps := #[]
    for var in state.fvarIds do
      let some i := idxOfVar.get? var
        | continue
      if myBackDeps.contains i then
        continue
      myBackDeps := myBackDeps.push i
      for i' in backDeps[i]! do
        if myBackDeps.contains i' then
          continue
        myBackDeps := myBackDeps.push i'
    backDeps := backDeps.push myBackDeps.qsort
  return backDeps

partial def computeSubstitutionVars
    (vars : Array Expr) (backDeps : Array (Array Nat)) (isIH : Nat → MetaM Bool)
    : MetaM (Array (Array Nat)) := do
  let mut fwdDeps : Array (Array Nat) := Array.replicate vars.size {}
  -- turn the edges around
  for h : i in 0...backDeps.size do
    for j in backDeps[i] do
      fwdDeps := fwdDeps.modify j fun xs => xs.push i
  -- if only proofs and recursive occurrences depend on it, no need to substitute
  for h : i in 0...vars.size do
    if ← fwdDeps[i]!.allM (fun j => isIH j <||> isProof vars[j]!) then
      fwdDeps := fwdDeps.set! i #[]
  return fwdDeps

structure FnAccumulatorEntry where
  idx : Nat
  typeLambda : Expr
  fnMVar : Expr
  hypMVar? : Option Expr
deriving Inhabited

def FnAccumulatorEntry.addHyp (kind : Kind) (e : FnAccumulatorEntry)
    : MetaM FnAccumulatorEntry := do
  if e.hypMVar?.isSome then
    return e
  let fnType ← inferType e.fnMVar
  let hypType ←
    forallTelescope fnType fun vars _ => do
      let a := vars[vars.size - 2]!
      let b := vars[vars.size - 1]!
      let cmpEq := kind.mkEq <| mkAppN e.fnMVar vars
      mkForallFVars vars <| .forallE `heq cmpEq (← mkEq a b) .default
  let hypMVar ← mkFreshExprSyntheticOpaqueMVar hypType (`h |>.appendIndexAfter (e.idx + 1))
  return { e with hypMVar? := hypMVar }

structure FnAccumulator where
  paramLCtx : LocalContext
  paramInsts : LocalInstances
  entries : Array FnAccumulatorEntry := #[]
  tree : DiscrTree Nat := .empty
deriving Inhabited

def FnAccumulator.insert (acc : FnAccumulator) (kind : Kind) (typeLambda : Expr) (dep : Bool)
    : MetaM (FnAccumulatorEntry × FnAccumulator) := do
  if typeLambda.hasAnyFVar (! acc.paramLCtx.contains ·) then
    throwError "Invalid accumulated entry{indentExpr typeLambda}\
      \nnot every dependency was eliminated"
  withLCtx acc.paramLCtx acc.paramInsts do
    let (_, _, e) ← lambdaMetaTelescope typeLambda
    let path ← DiscrTree.mkPath e
    let keyedEntries := acc.tree.getEntriesWithKeys path
    for h : j in *...keyedEntries.size do
      let entryIdx := keyedEntries[j]
      let entry := acc.entries[entryIdx]!
      if ← isDefEqI entry.typeLambda typeLambda then
        if dep && entry.hypMVar?.isNone then
          let entries ← acc.entries.modifyM entryIdx (·.addHyp kind)
          return (entries[entryIdx]!, { acc with entries })
        else
          return (entry, acc)
    let fnType ←
      lambdaTelescope typeLambda fun vars body => do
        withLocalDeclD `a body fun avar => do
          withLocalDeclD `b body fun bvar => do
            mkForallFVars (vars.push avar |>.push bvar) kind.resType
    let idx := acc.entries.size
    let fnMVar ← mkFreshExprSyntheticOpaqueMVar fnType (`f |>.appendIndexAfter (idx + 1))
    let mut newEntry : FnAccumulatorEntry := { idx, typeLambda, fnMVar, hypMVar? := none }
    if dep then
      newEntry ← newEntry.addHyp kind
    let entries := acc.entries.push newEntry
    let tree := acc.tree.insertKeyValue path idx
    return (newEntry, { acc with entries, tree })

def recursorAltToEquation
    (kind : Kind) (alt : Expr) (idxOfMotive : FVarIdMap Nat) (cmpFnsByMotiveIdx : Array Expr)
    : StateT FnAccumulator MetaM Expr := do
  forallTelescope alt fun lhsVars body => do
    let (lhsFields, idxOfLhsField, lhsIHs) ← decodeMinorVars lhsVars idxOfMotive
    -- j ∈ allFwdDeps[i] ↔ fields[j] depends on fields[i]
    -- allBackDeps[i] are all variables lhsFields[i] transitively depends on
    -- allFwdDeps[i] are all variables that need to be touched for substitution
    let isIH? (i : Nat) : MetaM (Option (Expr × Nat)) :=
      lhsIHs[i]!.filterM fun (ih, i) => do
        pure (i < cmpFnsByMotiveIdx.size) -- filter out nested occurrences
          <&&> notM (do return (← inferType ih).isForall) -- and reflexive occurrences
    let allBackDeps ← computeBackDeps lhsFields idxOfLhsField
    let allFwdDeps ←
      computeSubstitutionVars lhsFields allBackDeps (isIH := fun i => Option.isSome <$> isIH? i)
    let rec makeCmp (i : Nat) (rhsFields : Array Expr) : StateT FnAccumulator MetaM Expr := do
      if h : i < lhsFields.size then
        let lhsField := lhsFields[i]
        let rhsField := rhsFields[i]!
        let fwdDeps := allFwdDeps[i]!
        let fieldType ← inferType lhsField
        -- We only want to consider non-nested, non-reflexive recursive occurrences
        -- Nested occurrences are handled later and not in `_beqHelper` / `_ordHelper` directly
        if let some (ih, motiveIdx) ← isIH? i then
          unless fwdDeps.isEmpty do
            throwError "Unexpected forward dependencies at recursive occurrence {lhsField}"
          -- In the future we might support reflexive occurrences properly in here and the
          -- `fieldArgs` would be generated using a telescope. Until then, they are just empty
          let fieldArgs := #[]
          let .app leftMotiveApp _field ← inferType (mkAppN ih fieldArgs)
            | throwError "Unexpected induction hypothesis{indentExpr ih}\
                \nExpected {fieldArgs.size} arguments"
          let lhsField := mkAppN lhsField fieldArgs
          let rhsField := mkAppN rhsField fieldArgs
          let leftIndices := leftMotiveApp.getAppArgs
          let rightIndices :=
            leftIndices.map fun index =>
              -- equivalent to, but faster than `index.replaceFVars lhsFields rhsFields`
              -- since we have access to `idxOfLhsField`
              index.replace fun
                | .fvar f => do
                  let i ← idxOfLhsField.get? f
                  rhsFields[i]!
                | _ => none
          let cmpFn := cmpFnsByMotiveIdx[motiveIdx]!
          let cmp := (mkAppN ((mkAppN cmpFn leftIndices).app lhsField) rightIndices).app rhsField
          if i + 1 = lhsFields.size then
            return cmp
          let more ← makeCmp (i + 1) rhsFields
          return mkApp2 kind.chain cmp more
        else if ← Meta.isProp fieldType then
          -- proofs are irrelevant
          makeCmp (i + 1) rhsFields
        else
          let fwdDeps := allFwdDeps[i]!
          let backDeps := allBackDeps[i]!
          let backDepVars := backDeps.map (lhsFields[·]!)
          let isDep := !fwdDeps.isEmpty
          let entry ←
            StateT.mk fun acc => do acc.insert kind (← mkLambdaFVars backDepVars fieldType) isDep
          let cmp := mkApp2 (mkAppN entry.fnMVar backDepVars) lhsField rhsField
          if isDep then
            withLocalDeclD `heq (kind.mkEq cmp) fun heqVar => do
              -- hyp : lhsField = rhsField
              let hyp := mkApp3 (mkAppN entry.hypMVar?.get! backDepVars) lhsField rhsField heqVar
              -- Construct an Eq.ndrec term
              let fwdDepVars := fwdDeps.map (rhsFields[·]!)
              let motive ← mkForallFVars fwdDepVars kind.resType
              let motiveSort ← getLevel motive
              let motive ← mkLambdaFVars #[rhsField] motive
              forallTelescope (motive.beta #[lhsField]) fun newFwdDepVars _ => do
                let mut rhsFields := rhsFields
                for dep in fwdDeps, newVar in newFwdDepVars do
                  rhsFields := rhsFields.set! dep newVar
                rhsFields := rhsFields.set! i lhsField
                let more ← makeCmp (i + 1) rhsFields
                let refl ← mkLambdaFVars newFwdDepVars more
                let ndrecApp :=
                  mkApp6 (.const ``Eq.ndrec [motiveSort, ← getLevel fieldType]) fieldType lhsField
                    motive refl rhsField hyp
                let ndrecApp := mkAppN ndrecApp fwdDepVars
                return mkApp2 kind.dependentChain cmp <| ← mkLambdaFVars #[heqVar] ndrecApp
          else if i + 1 = lhsFields.size then
            return cmp
          else
            let more ← makeCmp (i + 1) rhsFields
            return mkApp2 kind.chain cmp more
      else
        return kind.eqVal
    forallBoundedTelescope alt lhsFields.size fun rhsFields _ => do
      mkLambdaFVars (lhsFields ++ rhsFields) (← makeCmp 0 rhsFields)

partial def makeCmpHelpers (indName : Name) (kind : Kind) : MetaM Unit := do
  let info ← getConstInfoInduct indName
  let recInfo ← getConstInfoRec (mkRecName indName)
  let levelParams := info.levelParams
  let lparams := levelParams.map Level.param
  forallBoundedTelescope recInfo.type recInfo.numParams fun params body => do
    let acc : FnAccumulator := { paramLCtx := ← getLCtx, paramInsts := ← getLocalInstances }
    forallTelescope body fun vars _ => do
      let motives := vars[0...recInfo.numMotives]
      let mut idxOfMotive := {}
      let mut cmpVars := #[]
      let allCount := recInfo.all.length
      for i in *...recInfo.numMotives do
        idxOfMotive := idxOfMotive.insert motives[i]!.fvarId! i
        if i < allCount then
          let motiveType ← inferType motives[i]!
          let cmpVarType ←
            forallTelescope motiveType fun vars _ => do
              mkForallFVars vars (← mkForallFVars vars kind.resType)
          let cmpVar ← mkFreshExprSyntheticOpaqueMVar cmpVarType <| (`cmp).appendIndexAfter (i + 1)
          cmpVars := cmpVars.push cmpVar
      let alts := vars[recInfo.numMotives...(recInfo.numMotives + recInfo.numMinors)]
      let mut acc := acc
      let mut eqns : Array (Name × Array Expr) := info.all.toArray.map (·, #[])
      for alt in alts do
        let ty ← inferType alt
        let motiveIdx := idxOfMotive.get! ty.getForallBody.getAppFn.fvarId!
        unless motiveIdx < allCount do
          continue
        let (eqn, newAcc) ← (recursorAltToEquation kind ty idxOfMotive cmpVars).run acc
        eqns := eqns.modify motiveIdx fun (nm, xs) => (nm, xs.push eqn)
        acc := newAcc
      let moreVars := acc.entries.map (·.fnMVar) ++ acc.entries.filterMap (·.hypMVar?)
      for i in *...eqns.size do
        let cmpMVar := cmpVars[i]!.mvarId!
        let indName := eqns[i]!.1
        cmpMVar.assign (mkAppN
          (mkAppN (.const (kind.mkHelperName indName (← getEnv)) lparams) params) moreVars)
      makeCmpHelpersFromEquations kind levelParams lparams params moreVars eqns info.isUnsafe

structure CtorInfo where
  /--
  A lambda of type `constructor fields of a → constructor fields of b → resType` where the
  body has a certain shape.
  -/
  unfoldResult : Expr
  /--
  A proof that `∀ c..., ∀ d..., cmpVars[motiveIdx] ⋯ (ctor c...) ⋯ (ctor d...) = unfoldResult ctorFieldsA... ctorFieldsB...`
  -/
  unfoldLemma : Expr
deriving Inhabited

instance : ToMessageData CtorInfo where
  toMessageData x :=
    .group <| .nestD <|
      m!"\{ unfoldResult := {x.unfoldResult},{Format.line}unfoldLemma := {x.unfoldLemma} }"

inductive VarClassification where
  | function (i : Nat)
  | cmpVar (i : Nat)
deriving Inhabited, Repr

instance : ToMessageData VarClassification where
  toMessageData x := repr x

structure Context where
  /-- The kind of comparison function we're deriving -/
  kind : Kind
  /-- All parameters for the helper functions -/
  allParams : Array Expr
  /-- The parameters of the recursor -/
  params : Array Expr
  /-- The auxiliary functions -/
  functions : Array Expr
  /-- The `∀ vars..., functions[i] vars... a b = eqVal → a = b` hypotheses if needed -/
  hyps : Array (Option Expr)
  /--
  For each motive, a let declaration of type:
  indices of `a` → `a` → indices of `b` → `b` → resType
  -/
  cmpVars : Array Expr
  /-- Names for the helper we want to export lemmas for (in motive order). -/
  associatedNames : Array (Option Name)
  /--
  For each motive, a proof of
  `∀ ⋯ a ⋯ b, b.ctorIdx ≠ a.ctorIdx → cmpVars[i] ⋯ a ⋯ b = kind.falseBranch a.ctorIdx b.ctorIdx`
  -/
  ctorIdxLemmas : Array Expr
  /-- For each minor in order, some information. -/
  ctorInfos : Array CtorInfo
  /--
  `varInfo[var]? = .function i ↔ functions[i]? = some var`
  `varInfo[var]? = .cmpVar i ↔ cmpVars[i]? = some var`
  -/
  varInfo : FVarIdMap VarClassification
  /-- Information for an arbitrary recursor. -/
  recInfo : RecursorVal

def Context.mkLemmas
    (ctx : Context) (motiveVars motives minors newHyps : Array Expr)
    (nameGen : Kind → Name → Environment → Name) := do
  let recLParams := 0 :: ctx.recInfo.levelParams.tail.map Level.param
  let recArgs := ctx.params ++ motives ++ minors
  for motiveVar in motiveVars, motive in motives, name? in ctx.associatedNames,
      cmpVar in ctx.cmpVars do
    let some name := name?
      | continue
    let some cmpValue ← cmpVar.fvarId!.getValue?
      | throwError "{cmpVar} does not have a value"
    forallTelescope (← inferType motiveVar) fun motiveArgs _ => do
      let resType := motive.beta motiveArgs |>.replaceFVar cmpVar cmpValue
      let type ← mkForallFVars (ctx.allParams ++ newHyps ++ motiveArgs) resType
      let recApp := mkAppN (.const (mkRecName name) recLParams) recArgs
      let value ← mkLambdaFVars (ctx.allParams ++ newHyps) <| ← mkLetFVars ctx.cmpVars recApp
      addDecl <| .thmDecl {
        name := nameGen ctx.kind name (← getEnv)
        levelParams := ctx.recInfo.levelParams.tail
        type
        value
      }

/-- Proves `e = kind.eqVal`. -/
@[inline]
private partial def proveRefl
    (ctx : Context) (kind : Kind) (reflHyps : Array Expr) (idxOfField : FVarIdMap Nat)
    (ihs : Array (Option (Expr × Nat))) (e : Expr)
    : MetaM Expr :=
  go e
where
  go (e : Expr) : MetaM Expr := do
    let fn := e.getAppFn
    if let .fvar f := fn then
      match ctx.varInfo.get! f with
      | .function i =>
        -- In the application `e`, the last argument occurs twice (left-hand and right-hand side)
        -- For the reflexivity hypothesis, we only need the left-hand side
        return e.appFn!.updateFn reflHyps[i]!
      | .cmpVar _i =>
        -- `e` here looks like `cmpFn ⋯ (fieldᵢ fieldArgs...) ⋯ (fieldᵢ fieldArgs...)`
        -- The hypothesis we need here is `ihᵢ fieldArgs...`
        e.appArg!.withApp fun fn args => do
          let varIdx := idxOfField.get! fn.fvarId!
          let ih := ihs[varIdx]!.get!.1
          return mkAppN ih args
    else if fn == kind.eqVal then
      return mkApp2 (.const ``rfl [1]) kind.resType fn
    else if fn == kind.chain then
      let #[lhs, rhs] := e.getAppArgs
        | unreachable!
      let leftProof ← go lhs
      let rightProof ← go rhs
      return mkApp4 kind.chainIntro lhs rhs leftProof rightProof
    else if fn == kind.dependentChain then
      let #[lhs, rhs] := e.getAppArgs
        | unreachable!
      let leftProof ← go lhs
      let rightProof ← go (rhs.betaRev #[leftProof])
      return mkApp4 kind.dependentChainIntro lhs rhs leftProof rightProof
    else if fn.isConstOf ``Eq.rec || fn.isConstOf ``Eq.ndrec then
      let args := e.getAppArgs
      -- the left and right hand sides should be syntactically equal (the same field)
      assert! args.size >= 6
      assert! args[1]! == args[4]!
      go (args[3]!.beta (args.drop 6))
    else
      throwError "Invalid goal for `CmpHelper.proveRefl`:{indentExpr e}"

partial def makeRefl (ctx : Context) : MetaM Unit := do
  let kind := ctx.kind
  let recInfo := ctx.recInfo
  let elimLvlParam :: _ := recInfo.levelParams
    | throwError "Invalid level parameters for recursor"
  let type := recInfo.type.instantiateLevelParams [elimLvlParam] [.zero]
  let reflHypInfos ←
    ctx.functions.mapIdxM fun i fn => do
      forallTelescope (← inferType fn) fun fnVars _ => do
        let fnVars := fnVars.pop
        let last := fnVars.back!
        let type ← mkForallFVars fnVars (kind.mkEq (.app (mkAppN fn fnVars) last))
        return ((`refl).appendIndexAfter (i + 1), type)
  withLocalDeclsDND reflHypInfos fun reflHyps => do
    let type ← instantiateForall type ctx.params
    forallTelescope type fun recVars _ => do
      let motiveVars := recVars.take recInfo.numMotives
      let mut motives : Array Expr := .emptyWithCapacity recInfo.numMotives
      let mut idxOfMotive : FVarIdMap Nat := {}
      for i in 0...recInfo.numMotives do
        let motiveVar := recVars[i]!
        let motive ←
          forallTelescope (← inferType motiveVar) fun vars _ => do
            if let some cmpVar := ctx.cmpVars[i]? then
              let cmpApp := mkAppN (mkAppN cmpVar vars) vars
              mkLambdaFVars vars (kind.mkEq cmpApp)
            else
              -- we just use `True` for the nested motives
              mkLambdaFVars vars (mkConst ``True)
        motives := motives.push motive
        idxOfMotive := idxOfMotive.insert motiveVar.fvarId! i
      let mut minors : Array Expr := .emptyWithCapacity recInfo.numMinors
      for i in 0...recInfo.numMinors do
        let minorVar := recVars[recInfo.numMotives + i]!
        let minor ←
          forallTelescope (← inferType minorVar) fun vars body => do
            let motiveIdx := idxOfMotive.get! body.getAppFn.fvarId!
            if motiveIdx ≥ ctx.cmpVars.size then
              -- nested motive
              return ← mkLambdaFVars vars (mkConst ``True.intro)
            let (fields, idxOfField, ihs) ← decodeMinorVars vars idxOfMotive
            let info := ctx.ctorInfos[i]!
            let cmpFn := ctx.cmpVars[motiveIdx]!
            let motiveArgs := body.getAppArgs
            let comparison := mkAppN (mkAppN cmpFn motiveArgs) motiveArgs
            let unfoldLemma := mkAppN (mkAppN info.unfoldLemma fields) fields
            let unfolded := info.unfoldResult.beta (fields ++ fields)
            let proof ← proveRefl ctx kind reflHyps idxOfField ihs unfolded
            let proof :=
              mkApp6 (.const ``Eq.trans [1]) kind.resType comparison unfolded kind.eqVal unfoldLemma
                proof
            mkLambdaFVars vars proof
        minors := minors.push (minor.replaceFVars motiveVars motives)
      ctx.mkLemmas motiveVars motives minors reflHyps Kind.mkReflName

/-- Given `hyp : cmp = kind.eqVal`, try to prove `goal`, which must be a `HEq` application. -/
@[inline]
private partial def proveLawfulHEq
    (ctx : Context) (kind : Kind) (lawfulHyps : Array Expr) (idxOfField : FVarIdMap Nat)
    (ihs : Array (Option (Expr × Nat))) (cmp hyp goal : Expr)
    : MetaM Expr :=
  go cmp hyp goal {} fun newGoal equations => do
    let mkApp4 (.const ``HEq [_]) _ l _ r := newGoal
      | throwError "Unexpected goal after proveLawfulHEq{indentExpr newGoal}"
    let .const nm us := l.getAppFn
      | unreachable!
    let lhsArgs := l.getAppArgs
    let rhsArgs := r.getAppArgs
    let some thm ← mkHCongrWithArityForConst? nm us lhsArgs.size
      | throwError "Failed to prove congruence lemma for{indentExpr l.getAppFn}"
    let mut proof := thm.proof
    for lhs in lhsArgs, rhs in rhsArgs, kind in thm.argKinds do
      let type ← inferType lhs
      let rtype ← inferType rhs
      let lvl ← getLevel type
      let ignore := lvl.isAlwaysZero || lhs == rhs
      proof := mkApp2 proof lhs rhs
      if ignore then
        match kind with
        | .eq => proof := proof.app <| mkApp2 (.const ``Eq.refl [lvl]) type lhs
        | .heq =>
          if lhs != rhs && type != rtype && lvl.isAlwaysZero then
            proof := proof.app <| mkApp4 (.const ``proof_irrel_heq []) type rtype lhs rhs
          else
            proof := proof.app <| mkApp2 (.const ``HEq.refl [lvl]) type lhs
        | _ => unreachable!
      else
        let some (hyp, isHEq) := equations.get? lhs.fvarId!
          | throwError "Missing hypothesis for argument {lhs} of{indentExpr l}"
        match kind, isHEq with
        | .eq, false
        | .heq, true =>
          proof := proof.app hyp
        | .eq, true => proof := proof.app <| mkApp4 (.const ``eq_of_heq [lvl]) type lhs rhs hyp
        | .heq, false => proof := proof.app <| mkApp4 (.const ``heq_of_eq [lvl]) type lhs rhs hyp
        | _, _ => unreachable!
    return proof
where
  go
      (cmp hyp : Expr) (goal : Expr) (equations : FVarIdMap (Expr × Bool))
      (k : (newGoal : Expr) → FVarIdMap (Expr × Bool) → MetaM Expr)
      : MetaM Expr :=
    withIncRecDepth do
      let fn := cmp.getAppFn
      if let .fvar f := fn then
        match ctx.varInfo.get! f with
        | .function i =>
          -- Given `cmp = f_i ⋯ a b`, we have `heq : a = b`
          let a := cmp.appFn!.appArg!
          let _b := cmp.appArg!
          let heq := (cmp.updateFn lawfulHyps[i]!).app hyp
          k goal (equations.insert a.fvarId! (heq, /- is HEq -/ false))
        | .cmpVar _i =>
          -- We have `cmp = cmpFn ⋯ (fieldᵢ ⋯) ⋯ (fieldᵢ' ⋯')`
          -- The proof we need here is `ihᵢ ⋯₁ ⋯ (fieldᵢ' ⋯')`
          -- So split out half of the arguments and collect the first field arguments
          let arity := cmp.getAppNumArgs
          let rightArgs := cmp.getAppArgsN (arity / 2)
          let lhs := cmp.getRevArg! (arity / 2) -- fieldᵢ ⋯
          lhs.withApp fun fn args => do
            let varIdx := idxOfField.get! fn.fvarId!
            let ih := ihs[varIdx]!.get!.1
            -- That gives us `heq : lhs ≍ rhs`. However, at this point, we should be able to convert
            -- that into an equality; we need to be careful here though, `heq` doesn't typecheck until
            -- we substitute in its value later; currently it just uses a `motive` variable
            let heq := (mkAppN (mkAppN ih args) rightArgs).app hyp
            k goal (equations.insert fn.fvarId! (heq, /- is HEq -/ true))
      else if fn == kind.eqVal then
        -- this hypothesis gives us no usable information
        k goal equations
      else if fn == kind.chain then
        let #[lhs, rhs] := cmp.getAppArgs
          | unreachable!
        let lhyp := mkApp3 kind.chainLeft lhs rhs hyp
        let rhyp := mkApp3 kind.chainRight lhs rhs hyp
        go lhs lhyp goal equations fun newGoal equations => go rhs rhyp newGoal equations k
      else if fn == kind.dependentChain then
        let #[lhs, rhs] := cmp.getAppArgs
          | unreachable!
        let lhyp := mkApp3 kind.dependentChainLeft lhs rhs hyp
        let rhyp := mkApp3 kind.dependentChainRight lhs rhs hyp
        let rhs' := rhs.betaRev #[lhyp]
        go lhs lhyp goal equations fun newGoal equations => do go rhs' rhyp newGoal equations k
      else if fn.isConstOf ``Eq.rec || fn.isConstOf ``Eq.ndrec then
        -- to prove things about `Eq.rec`, we have to use `Eq.rec` ourselves
        let args := cmp.getAppArgs
        let [_, u] := fn.constLevels!
          | unreachable!
        let #[α, lhs, motive, refl, rhs, eqHyp] := args.take 6
          | throwError "Invalid goal for `CmpHelper.proveLawfulHEq`:{indentExpr cmp}"
        let overArgs := args.drop 6
        assert! lhs.isFVar && rhs.isFVar && overArgs.all (·.isFVar)
        let eq := mkApp3 (.const ``Eq [u]) α lhs rhs
        let eqRefl := mkApp2 (.const ``Eq.refl [u]) α lhs
        let ourMotive ←
          withLocalDeclD `heq eq fun heq => do
            let eqRecApp := mkAppN (mkApp6 fn α lhs motive refl rhs heq) overArgs
            mkLambdaFVars #[rhs, heq] <|
              ← mkForallFVars overArgs (← mkArrow (kind.mkEq eqRecApp) goal)
        let ourRefl ←
          forallBoundedTelescope (ourMotive.beta #[lhs, eqRefl]) (some <| overArgs.size + 1)
            fun vars goal => do
              let hyp := vars.back!
              let cmp := refl.beta vars.pop
              mkLambdaFVars vars (← go cmp hyp goal equations k)
        return mkAppN (mkApp6 (.const ``Eq.rec [0, u]) α lhs ourMotive ourRefl rhs eqHyp) overArgs
          |>.app hyp
      else
        throwError "Invalid goal for `CmpHelper.proveLawfulHEq`:{indentExpr cmp}"

def mkMaybeCtorElim
    (motive : Expr) (majors : Array Expr) (targetCtor : Name)
    (ctorBranch : (fields : Array Expr) → (motiveArgs : Array Expr) → MetaM Expr)
    (fallbackBranch : Expr → MetaM Expr)
    : MetaM Expr := do
  let goal := motive.beta majors
  let goalLvl ← getLevel goal
  let ctorInfo ← getConstInfoCtor targetCtor
  let indInfo ← getConstInfoInduct ctorInfo.induct
  let type ← whnf (← inferType majors.back!)
  type.withApp fun fn args => do
    let .const nm us := fn
      | throwError "Invalid input to `mkMaybeCtorElim`; expected inductive type at{indentExpr fn}"
    unless nm = indInfo.name do
      throwError "Invalid input to `mkMaybeCtorElim`; expected `{.ofConstName targetCtor}` to be a \
        constructor of `{.ofConstName nm}`"
    assert! args.size = indInfo.numParams + indInfo.numIndices
    let params := args.take indInfo.numParams
    let ctorApp := mkAppN (.const ctorInfo.name us) params
    let branch ←
      forallTelescope (← inferType ctorApp) fun fields body => do
        let indices := body.getAppArgsN indInfo.numIndices
        mkLambdaFVars fields <| ← ctorBranch fields (indices.push (mkAppN ctorApp fields))
    if indInfo.numCtors = 1 then
      -- construct `casesOn` instead
      let casesOnApp := mkAppN (.const (mkCasesOnName indInfo.name) (goalLvl :: us)) params
      let casesOnApp := casesOnApp.app motive
      let casesOnApp := mkAppN casesOnApp majors
      return casesOnApp.app branch
    let elimApp :=
      mkAppN (.const (mkConstructorElimName indInfo.name ctorInfo.name) (goalLvl :: us)) params
    let elimApp := elimApp.app motive
    let elimApp := mkAppN elimApp majors
    let elimApp := mkApp2 elimApp (.bvar 0) branch
    let ctorIdx := mkAppN (mkAppN (.const (mkCtorIdxName indInfo.name) us) params) majors
    let eq := mkApp3 (.const ``Eq [1]) Nat.mkType ctorIdx (mkRawNatLit ctorInfo.cidx)
    let decEq := mkApp2 (.const ``Nat.decEq []) ctorIdx (mkRawNatLit ctorInfo.cidx)
    let thenBranch := .lam `hcidx eq elimApp .default
    let elseBranch ←
      withLocalDeclD `hcidx (mkNot eq) fun hcidx => do
        mkLambdaFVars #[hcidx] <| ← fallbackBranch hcidx
    let dite := mkApp5 (.const ``dite [goalLvl]) goal eq decEq thenBranch elseBranch
    return dite

-- specifially, this proves `cmp ... a ... b = eqVal → a ≍ b`
partial def makeLawfulEq (ctx : Context) : MetaM Unit := do
  let kind := ctx.kind
  let recInfo := ctx.recInfo
  let elimLvlParam :: _ := recInfo.levelParams
    | throwError "Invalid level parameters for recursor"
  let type := recInfo.type.instantiateLevelParams [elimLvlParam] [.zero]
  let mut lawfulHypInfos := #[]
  for h : i in 0...ctx.functions.size do
    if ctx.hyps[i]!.isSome then continue
    let fn := ctx.functions[i]
    let type ←
      forallTelescope (← inferType fn) fun vars _ => do
        let a := vars[vars.size - 2]!
        let b := vars[vars.size - 1]!
        let cmpEq := kind.mkEq <| mkAppN fn vars
        mkForallFVars vars <| .forallE `heq cmpEq (← mkEq a b) .default
    lawfulHypInfos := lawfulHypInfos.push ((`h).appendIndexAfter (i + 1), type)
  withLocalDeclsDND lawfulHypInfos fun newLawfulHyps => do
    -- Reassemble the lawfulness hypotheses; we have old ones that are required for the helper
    -- and new ones we have added above. However, we need them in the right order for later
    let mut allLawfulHyps := #[]
    let mut newHypIdx := 0
    for i in 0...ctx.functions.size do
      if let some hyp := ctx.hyps[i]! then
        allLawfulHyps := allLawfulHyps.push hyp
      else
        allLawfulHyps := allLawfulHyps.push newLawfulHyps[newHypIdx]!
        newHypIdx := newHypIdx + 1
    let type ← instantiateForall type ctx.params
    forallTelescope type fun recVars _ => do
      let motiveVars := recVars.take recInfo.numMotives
      let mut motives : Array Expr := .emptyWithCapacity recInfo.numMotives
      let mut idxOfMotive : FVarIdMap Nat := {}
      for i in 0...recInfo.numMotives do
        let motiveVar := recVars[i]!
        let motiveType ← inferType motiveVar
        let motive ←
          forallTelescope motiveType fun lvars _ => do
            forallTelescope motiveType fun rvars _ => do
              if let some cmpVar := ctx.cmpVars[i]? then
                let cmpApp := mkAppN (mkAppN cmpVar lvars) rvars
                let heq ← mkHEq lvars.back! rvars.back!
                mkLambdaFVars lvars
                  (← mkForallFVars rvars <| .forallE `heq (kind.mkEq cmpApp) heq .default)
              else
                mkLambdaFVars lvars (mkConst ``True)
        motives := motives.push motive
        idxOfMotive := idxOfMotive.insert motiveVar.fvarId! i
      let mut minors : Array Expr := .emptyWithCapacity recInfo.numMinors
      for i in 0...recInfo.numMinors do
        let minorVar := recVars[recInfo.numMotives + i]!
        let minorType ← inferType minorVar
        let minor ←
          forallTelescope minorType fun vars body => do
            let motiveIdx := idxOfMotive.get! body.getAppFn.fvarId!
            if motiveIdx ≥ ctx.cmpVars.size then
              return ← mkLambdaFVars vars (mkConst ``True.intro)
            let (fields, idxOfField, ihs) ← decodeMinorVars vars idxOfMotive
            let ctorInfo := ctx.ctorInfos[i]!
            let motiveValue := motives[motiveIdx]!
            let ctorApp := body.appArg!
            let motiveRevArgs := body.getAppRevArgs
            ctorApp.withApp fun fn args => do
              let .const nm us := fn
                | throwError "unexpected minor type{indentExpr body}"
              let cinfo ← getConstInfoCtor nm
              let ctorParams := args.take cinfo.numParams
              -- let elimApp := mkAppN (.const (mkConstructorElimName cinfo.induct nm) (0 :: us)) ctorParams
              forallBoundedTelescope (motiveValue.betaRev motiveRevArgs) motiveRevArgs.size
                fun rvars body => do
                  let .forallE _ _ rhs _ := body
                    | throwError "weird{indentExpr body}"
                  let motive ← mkLambdaFVars rvars body
                  let ctorBranch (rfields : Array Expr) (newMotiveArgs : Array Expr)
                      : MetaM Expr := do
                    let .forallE _ lhs rhs _ := motive.beta newMotiveArgs
                      | throwError "weird 2{indentExpr (motive.beta newMotiveArgs)}"
                    let some (_, cmpFnApp, _) := lhs.eq?
                      | throwError "weird 3{indentExpr (motive.beta newMotiveArgs)}"
                    let unfolded := ctorInfo.unfoldResult.beta (fields ++ rfields)
                    let unfoldLemma := mkAppN (mkAppN ctorInfo.unfoldLemma fields) rfields
                    let unfoldLemma :=
                      mkApp4 (.const ``Eq.symm [1]) kind.resType cmpFnApp unfolded unfoldLemma
                    withLocalDeclD `heq lhs fun hypVar => do
                      -- We have `lhs : cmpFnApp = eqVal` but want `unfolded = eqVal`
                      let hyp :=
                        mkApp6 (.const ``Eq.trans [1]) kind.resType unfolded cmpFnApp kind.eqVal
                          unfoldLemma hypVar
                      let proof ←
                        proveLawfulHEq ctx kind allLawfulHyps idxOfField ihs unfolded hyp rhs
                      mkLambdaFVars #[hypVar] proof
                  let fallbackBranch (hcidx : Expr) : MetaM Expr := do
                    let ctorIdxLemma := ctx.ctorIdxLemmas[motiveIdx]!
                    let ctorIdxLemma := mkAppN (mkAppRev ctorIdxLemma motiveRevArgs) rvars
                    let cmpApp := ctx.cmpVars[motiveIdx]!
                    let cmpApp := mkAppN (mkAppRev cmpApp motiveRevArgs) rvars
                    let ctorIdxFn := mkAppN (.const (mkCtorIdxName cinfo.induct) us) ctorParams
                    return kind.elimEqOfNe cmpApp (mkAppRev ctorIdxFn motiveRevArgs)
                      (mkAppN ctorIdxFn rvars) (ctorIdxLemma.app hcidx) hcidx rhs
                  mkLambdaFVars (vars ++ rvars) <|
                    ← mkMaybeCtorElim motive rvars nm ctorBranch fallbackBranch
        minors := minors.push (minor.replaceFVars motiveVars motives)
      ctx.mkLemmas motiveVars motives minors newLawfulHyps Kind.mkLawfulName

def withHelperContext (indName : Name) (kind : Kind) (k : Context → MetaM α) : MetaM α :=
  withoutExporting do
    let indInfo ← getConstInfoInduct indName
    let recInfo ← getConstInfoRec (mkRecName indName)
    let helper ← getConstVal <| kind.mkHelperName indName (← getEnv)
    let associatedNames := indInfo.all.toArray.map some
    let nargs := helper.type.getForallArity
    let allParamsCount := nargs - 2 * (indInfo.numIndices + 1)
    forallBoundedTelescope helper.type (some allParamsCount) fun allParams _ => do
      let params := allParams.take indInfo.numParams
      let mut functions := #[]
      let mut hyps := #[]
      let mut varInfo := {}
      for h : i in indInfo.numParams...allParams.size do
        let var := allParams[i]'h.2
        let varType ← inferType var
        if varType.getForallBody == kind.resType then
          varInfo := varInfo.insert var.fvarId! (.function functions.size)
          functions := functions.push var
          hyps := hyps.push none
        else
          let arity := varType.getForallArity
          let .forallE _ t _ _ := varType.getForallBodyMaxDepth (arity - 1)
            | throwError "Invalid hypothesis:{indentExpr varType}"
          let .fvar f := t.appFn!.appArg!.getAppFn
            | throwError "Invalid hypothesis:{indentExpr varType}"
          let some (.function i) := varInfo.get? f
            | throwError "Invalid hypothesis:{indentExpr varType}"
          hyps := hyps.set! i (some var)
      let lparams := helper.levelParams.map Level.param
      let rec addCmpVars
          (all : List Name) (cmpVars : Array Expr) (ctorIdxLemmas : Array Expr)
          (varInfo : FVarIdMap VarClassification)
          : MetaM α := do
        match all with
        | indName :: more =>
          let helperName := kind.mkHelperName indName (← getEnv)
          let cmpVarName := (`cmp).appendIndexAfter (cmpVars.size + 1)
          let thing := mkAppN (.const helperName lparams) allParams
          let cidxLemma := mkAppN (.const (kind.mkCtorIdxLemmaName helperName) lparams) allParams
          let index := cmpVars.size
          withLetDecl cmpVarName (← inferType thing) thing fun var => do
            addCmpVars more (cmpVars.push var) (ctorIdxLemmas.push cidxLemma)
              (varInfo.insert var.fvarId! (.cmpVar index))
        | [] =>
          let mut ctorInfos := #[]
          let mut idxOfHelperName : NameMap Nat := {}
          for indName in indInfo.all do
            idxOfHelperName :=
              idxOfHelperName.insert (kind.mkHelperName indName (← getEnv)) idxOfHelperName.size
          for indName in indInfo.all do
            let helperName := kind.mkHelperName indName (← getEnv)
            for ctor in (← getConstInfoInduct indName).ctors do
              let lemmaName := kind.mkUnfoldName helperName ctor
              let lemma := mkAppN (.const lemmaName lparams) allParams
              let res ←
                forallTelescope (← inferType lemma) fun bothCtorFields body => do
                  let some (_, _, rhs) := body.eq?
                    | throwError "Invalid lemma:{indentExpr lemma}"
                  mkLambdaFVars bothCtorFields rhs
              let res :=
                res.replace fun e => do
                  let .const helperNm _ := e.getAppFn
                    | none
                  let idx ← idxOfHelperName.find? helperNm
                  let args := e.getAppArgs
                  if args.size < allParams.size then none
                  return mkAppN cmpVars[idx]! (args.drop allParams.size)
              ctorInfos := ctorInfos.push { unfoldResult := res, unfoldLemma := lemma }
          let ctx := {
            kind,
            allParams,
            params,
            functions,
            hyps,
            cmpVars,
            associatedNames,
            ctorIdxLemmas,
            ctorInfos,
            varInfo,
            recInfo
          }
          k ctx
      addCmpVars indInfo.all #[] #[] varInfo

open Deriving

private def fillInHelperArgs
    (indInfo : InductiveVal) (helperApp : Expr) (makeCmp : (ty : Expr) → DerivingM (Expr × Expr))
    (makeLawful : (ty : Expr) → (cmpInst : Expr) → DerivingM Expr)
    : DerivingM (Array Expr) := do
  let helperType ← inferType helperApp
  let nargs := helperType.getForallArity
  let helperVarsCount := nargs - 2 * (indInfo.numIndices + 1)
  forallBoundedTelescope helperType helperVarsCount fun vars _ => do
    let mut values := #[]
    let mut instMap : FVarIdMap Expr := {}
    for var in vars do
      let varType ← inferType var
      let arity := varType.getForallArity
      let body := varType.getForallBody
      if body.isAppOf ``Eq then
        -- lawfulness hypothesis
        let val ←
          forallBoundedTelescope varType (some (arity - 3)) fun vars body => do
            let .forallE _ ty (.forallE _ _ (.forallE _ (mkApp2 _eq lhs _) _ _) _) _ := body
              | unreachable!
            let .fvar f := lhs.getAppFn
              | unreachable!
            let some inst := instMap.get? f
              | unreachable!
            let inst := inst.beta vars
            mkLambdaFVars vars <| ← makeLawful ty inst
        values := values.push val
      else
        -- comparison function
        let (val, inst) ←
          forallBoundedTelescope varType (some (arity - 2)) fun vars body => do
            let .forallE _ ty _ _ := body
              | unreachable!
            let (cmp, inst) ← makeCmp ty
            return (← mkLambdaFVars vars cmp, ← mkLambdaFVars vars inst)
        values := values.push val
        instMap := instMap.insert var.fvarId! inst
    return values

def deriveCmpClass (k : Kind) : Elab.DerivingHandler :=
  mkInductiveDerivingHandler (needSucc := true) do
    if ← eliminatesToProp then
      return false
    let indInfo := (← read).indInfo
    let helperName := k.mkHelperName indInfo.name (← getEnv)
    unless (← getEnv).contains helperName do
      makeCmpHelpers indInfo.name k
    let helperApp := mkAppN (.const helperName (← read).lparams) (← read).indParams
    let makeCmp (ty : Expr) : DerivingM (Expr × Expr) := do
      let lvl ← getDecLevel ty
      let inst ← synthInstanceDeriving <| .app (.const k.className [lvl]) ty
      return (.app (k.cmpField lvl ty) inst, inst)
    let makeLawful (ty inst : Expr) : DerivingM Expr := do
      let lvl ← getDecLevel ty
      let lawInst ← synthInstanceDeriving <| mkApp2 (.const k.lawfulEqClassName [lvl]) ty inst
      return .app (k.lawfulEqField lvl ty inst) lawInst
    let preHelpers := fillInHelperArgs indInfo helperApp makeCmp makeLawful
    let lvl ← decLevel (← read).indLevel
    let mkHelperApp (helperArgs : Array Expr) (induct : Name) (indices : Array Expr) (a b : Expr)
        : DerivingM Expr := do
      let helperApp :=
        mkAppN (.const (k.mkHelperName induct (← getEnv)) (← read).lparams) (← read).indParams
      let helperApp := mkAppN helperApp helperArgs
      let helperApp := (mkAppN ((mkAppN helperApp indices).app a) indices).app b
      return helperApp
    if ← isNested <||> isReflexive <||> pure (indInfo.ctors.any isPrivateName) then
      makeInstancesUsingMutualPartialBlock (preHelpers := preHelpers) <|
        ← (← read).indInfo.all.toArray.mapM fun induct => do
          let indApp := mkAppN (.const induct (← read).lparams) (← read).indParams
          let (type, helperType) ←
            forallTelescopeReducing (← inferType indApp) fun indices _ => do
              let indApp := mkAppN indApp indices
              let type ← mkForallFVars indices <| .app (.const k.className [lvl]) indApp
              let helperType ←
                mkForallFVars indices <|
                  .forallE `a indApp (.forallE `b indApp k.resType .default) .default
              return (type, helperType)
          return {
            induct
            type
            helpers := #[{
              suffix := k.cmpFieldSuffix
              type := helperType
              mkValue _ helperArgs := do
                forallTelescope helperType fun indicesAB _ => do
                  let a := indicesAB[indicesAB.size - 2]!
                  let b := indicesAB[indicesAB.size - 1]!
                  let indices := indicesAB.pop.pop
                  mkLambdaFVars indicesAB <| ← mkHelperApp helperArgs induct indices a b
            }]
            mkValue helpers := do
              let #[helper] := helpers
                | unreachable!
              forallTelescope type fun indices _ => do
                let indApp := mkAppN indApp indices
                mkLambdaFVars indices <| .app (k.classCtor lvl indApp) <| mkAppN helper indices
          }
      return true
    let helperArgs ← preHelpers
    let hyps ← produceInstanceHyps
    for name in (← read).names do
      let indApp := mkAppN (.const name (← read).lparams) (← read).indParams
      forallTelescopeReducing (← inferType indApp) fun indices _ => do
        let indApp := mkAppN indApp indices
        withLocalDeclD `a indApp fun a => do
          withLocalDeclD `b indApp fun b => do
            let helperApp ← mkHelperApp helperArgs name indices a b
            mkInstanceForDeriving hyps
              (← mkForallFVars indices <| .app (.const k.className [lvl]) indApp)
              (← mkLambdaFVars indices <|
                .app (k.classCtor lvl indApp) (← mkLambdaFVars #[a, b] helperApp))
    return true

def deriveReflCmpClass (k : Kind) : Elab.DerivingHandler :=
  deriveSimpleLawTypeClass k.lawfulEqClassName k.className fun inst instValue => do
    let name := (← read).names[0]!
    let mkApp2 (.const nm [u]) α cmpFn := instValue
      | return false
    unless nm == k.classCtorName do
      return false
    withLocalDeclD `a α fun var => do
      let mut cmp := cmpFn.betaRev #[var, var]
      unless cmp.isAppOf (k.mkHelperName name (← getEnv)) do
        let some cmp' ← unfoldDefinition? cmp
          | return false
        cmp := cmp'
      unless cmp.isAppOf (k.mkHelperName name (← getEnv)) do
        return false
      if ← isNested then
        throwError
          "Deriving `{.ofConstName k.reflClassName}` is not supported for nested inductives"
      if ← isReflexive then
        throwError
          "Deriving `{.ofConstName k.reflClassName}` is not supported for reflexive inductives"
      let nvars := (← read).indInfo.numIndices + 1
      let rvars := cmp.getAppArgsN nvars
      let head := cmp.getBoundedAppFn nvars
      let lvars := head.getAppArgsN nvars
      let head := head.getBoundedAppFn nvars
      unless lvars == rvars do
        throwError "Expected left-hand and right-hand side variables to be equal:{indentExpr cmp}"
      unless (← getEnv).contains (k.mkReflName name (← getEnv)) do
        withHelperContext name k makeRefl
      let proof := head.replaceFn (k.mkReflName name (← getEnv))
      let proofType ← inferType proof
      let arity := proofType.getForallArity
      let nhyps := arity - nvars
      let hyps ←
        forallBoundedTelescope proofType nhyps fun hypVars _ => do
          hypVars.mapM fun hypVar => do
            let ty ← inferType hypVar
            forallTelescope ty fun hypParams body => do
              let mkApp3 (.const ``Eq _) _ (mkApp4 (.const cmp us) ty inst a b) _ := body
                | throwError "Unexpected hypothesis{indentExpr body}"
              unless cmp == k.cmpFieldName do
                throwError "Unexpected hypothesis{indentExpr body}"
              unless a == b do
                throwError "Unexpected hypothesis{indentExpr body}"
              let reflInst ← synthInstanceDeriving (mkApp2 (.const k.reflClassName us) ty inst)
              mkLambdaFVars hypParams <| mkApp2 (k.reflField us[0]! ty inst) reflInst a
      let proof := mkAppN (mkAppN proof hyps) lvars
      let proof ← mkLambdaFVars #[var] proof
      let proof := (k.reflCtor u α inst).app proof
      let type := mkApp2 (.const k.reflClassName [u]) α inst
      mkInstanceForDeriving (← produceInstanceHyps) type proof
      return true

def deriveLawfulEqClass (k : Kind) : Elab.DerivingHandler :=
  derivePrerequisite k.reflClassName (deriveReflCmpClass k) <|
    deriveSimpleLawTypeClass k.lawfulEqClassName k.className fun inst instValue => do
      let name := (← read).names[0]!
      let mkApp2 (.const nm [u]) α cmpFn := instValue
        | return false
      unless nm == k.classCtorName do
        return false
      withLocalDeclD `a α fun lhs => do
        withLocalDeclD `b α fun rhs => do
          withLocalDeclD `hcmp (k.mkEq (mkApp3 (k.cmpField u α) inst lhs rhs)) fun hcmp => do
            let mut cmp := cmpFn.betaRev #[rhs, lhs]
            unless cmp.isAppOf (k.mkHelperName name (← getEnv)) do
              let some cmp' ← unfoldDefinition? cmp
                | return false
              cmp := cmp'
            unless cmp.isAppOf (k.mkHelperName name (← getEnv)) do
              return false
            if ← isNested then
              throwError "Deriving `{.ofConstName k.lawfulEqClassName}` is not supported for \
                nested inductives"
            if ← isReflexive then
              throwError "Deriving `{.ofConstName k.lawfulEqClassName}` is not supported for \
                reflexive inductives"
            let nvars := (← read).indInfo.numIndices + 1
            let lrvars := cmp.getAppArgsN (nvars * 2)
            let head := cmp.getBoundedAppFn (nvars * 2)
            unless (← getEnv).contains (k.mkLawfulName name (← getEnv)) do
              withHelperContext name k makeLawfulEq
            let proof := head.replaceFn (k.mkLawfulName name (← getEnv))
            let proofType ← inferType proof
            let arity := proofType.getForallArity
            let nhyps := arity - nvars * 2 - 1
            let hyps ←
              forallBoundedTelescope proofType nhyps fun hypVars _ => do
                hypVars.mapM fun hypVar => do
                  let ty ← inferType hypVar
                  let arity := ty.getForallArity
                  forallBoundedTelescope ty (some (arity - 3)) fun hypParams body => do
                    let .forallE _ _ (.forallE _ _ (.forallE _ (mkApp2 _eq lhs _) _ _) _) _ := body
                      | throwError "Unexpected hypothesis{indentExpr body}"
                    let mkApp4 (.const cmp us) ty inst (.bvar 1) (.bvar 0) := lhs.headBeta
                      | throwError "Unexpected hypothesis{indentExpr body}"
                    unless cmp == k.cmpFieldName do
                      throwError "Unexpected hypothesis{indentExpr body}"
                    let lawfulInst ←
                      synthInstanceDeriving (mkApp2 (.const k.lawfulEqClassName us) ty inst)
                    mkLambdaFVars hypParams <| (k.lawfulEqField us[0]! ty inst).app lawfulInst
            let reflInst ← synthInstanceDeriving (mkApp2 (.const k.reflClassName [u]) α inst)
            let proof := mkAppN (mkAppN proof hyps) lrvars |>.app hcmp
            let proof := mkApp4 (.const ``eq_of_heq [u.succ]) α lhs rhs proof
            let proof ← mkLambdaFVars #[lhs, rhs, hcmp] proof
            let proof := mkApp2 (k.lawfulEqCtor u α inst) reflInst proof
            let type := mkApp2 (.const k.lawfulEqClassName [u]) α inst
            mkInstanceForDeriving (← produceInstanceHyps) type proof
            return true

def deriveDecidableEq : Elab.DerivingHandler :=
  mkInductiveDerivingHandler (needSucc := false) do
    if ← eliminatesToProp then
      return false
    let k := Kind.beq
    let indInfo := (← read).indInfo
    unless (← getEnv).contains (k.mkHelperName indInfo.name (← getEnv)) do
      makeCmpHelpers indInfo.name k
    unless (← getEnv).contains (k.mkReflName indInfo.name (← getEnv)) do
      withHelperContext indInfo.name k makeRefl
    unless (← getEnv).contains (k.mkLawfulName indInfo.name (← getEnv)) do
      withHelperContext indInfo.name k makeLawfulEq
    -- Construct the helper arguments
    let helperApp :=
      mkAppN (.const (k.mkHelperName indInfo.name (← getEnv)) (← read).lparams) (← read).indParams
    let makeCmp (ty : Expr) : DerivingM (Expr × Expr) := do
      let lvl ← getLevel ty
      let inst ← synthInstanceDeriving <| .app (.const ``DecidableEq [lvl]) ty
      withLocalDeclD `a ty fun a => do
        withLocalDeclD `b ty fun b => do
          let eq := mkApp3 (.const ``Eq [lvl]) ty a b
          return (← mkLambdaFVars #[a, b] <| mkApp2 (.const ``decide []) eq (mkApp2 inst a b), inst)
    let makeLawful (ty inst : Expr) : DerivingM Expr := do
      let lvl ← getLevel ty
      withLocalDeclD `a ty fun a => do
        withLocalDeclD `b ty fun b => do
          let eq := mkApp3 (.const ``Eq [lvl]) ty a b
          mkLambdaFVars #[a, b] <| mkApp2 (.const ``of_decide_eq_true []) eq (mkApp2 inst a b)
    -- Common stuff required for all instances
    let preHelpers := do
      let values ← fillInHelperArgs indInfo helperApp makeCmp makeLawful
      let helperApp := mkAppN helperApp values
      -- Construct the reflexivity arguments
      let reflProof := helperApp.replaceFn (k.mkReflName indInfo.name (← getEnv))
      let reflProofType ← inferType reflProof
      let arity := reflProofType.getForallArity
      let nhyps := arity - (indInfo.numIndices + 1)
      let reflHyps ←
        forallBoundedTelescope reflProofType nhyps fun hypVars _ => do
          hypVars.mapM fun hypVar => do
            let ty ← inferType hypVar
            forallTelescope ty fun hypParams body => do
              let mkApp3 (.const ``Eq _) _ decide _ := body
                | throwError "Unexpected hypothesis{indentExpr body}"
              let mkApp2 (.const ``decide []) p@(mkApp3 (.const ``Eq [u]) ty a b) inst := decide
                | throwError "Unexpected hypothesis{indentExpr body}"
              unless a == b do
                throwError "Unexpected hypothesis{indentExpr body}"
              mkLambdaFVars hypParams <|
                mkApp3 (.const ``decide_eq_true []) p inst (mkApp2 (.const ``rfl [u]) ty a)
      -- Construct the lawfulness arguments
      let lawfulProof := helperApp.replaceFn (k.mkLawfulName indInfo.name (← getEnv))
      let lawfulProofType ← inferType lawfulProof
      let arity := lawfulProofType.getForallArity
      let nhyps := arity - 2 * (indInfo.numIndices + 1) - 1
      let lawfulHyps ←
        forallBoundedTelescope lawfulProofType nhyps fun hypVars _ => do
          hypVars.mapM fun hypVar => do
            let ty ← inferType hypVar
            let arity := ty.getForallArity
            forallBoundedTelescope ty (some (arity - 1)) fun hypParams body => do
              let .forallE _ (mkApp3 (.const ``Eq _) _ decide _) _ _ := body
                | throwError "Unexpected hypothesis{indentExpr body}"
              let mkApp2 (.const ``decide []) p@(mkApp3 (.const ``Eq [_]) _ _ _) inst := decide
                | throwError "Unexpected hypothesis{indentExpr body}"
              mkLambdaFVars hypParams <| mkApp2 (.const ``of_decide_eq_true []) p inst
      return (values, reflHyps, lawfulHyps)
    let lvl := (← read).indLevel
    let mkDecEq
        (indApp : Expr) (induct : Name) (indices : Array Expr)
        (helperArgs reflHyps lawfulHyps : Array Expr)
        : DerivingM Expr := do
      withLocalDeclD `a indApp fun a => do
        withLocalDeclD `b indApp fun b => do
          let eq := mkApp3 (.const ``Eq [lvl]) indApp a b
          let helperBase :=
            mkAppN (.const (k.mkHelperName induct (← getEnv)) (← read).lparams) (← read).indParams
          let helperBase := mkAppN helperBase helperArgs
          let helperBase := mkAppN ((mkAppN helperBase indices).app a) indices
          let helperApp := helperBase.app b
          -- helper ⋯ a ⋯ a = true
          let reflApp :=
            mkAppN (.const (k.mkReflName induct (← getEnv)) (← read).lparams) (← read).indParams
          let reflApp := mkAppN (mkAppN reflApp helperArgs) reflHyps
          let reflApp := (mkAppN reflApp indices).app a
          -- a = b → helper ⋯ a ⋯ b = true
          let reflApp :=
            mkApp5 (.const ``Eq.ndrec [0, lvl]) indApp a
              (.lam `b indApp (k.mkEq (helperBase.app (.bvar 0))) .default) reflApp b
          -- helper ⋯ a ⋯ b = true → a ≍ b
          let lawfulApp :=
            mkAppN (.const (k.mkLawfulName induct (← getEnv)) (← read).lparams) (← read).indParams
          let lawfulApp := mkAppN (mkAppN lawfulApp helperArgs) lawfulHyps
          let lawfulApp := (mkAppN ((mkAppN lawfulApp indices).app a) indices).app b
          -- helper ⋯ a ⋯ b = true → a = b
          let lawfulApp : Expr :=
            .lam `heq (k.mkEq helperApp)
              (mkApp4 (.const ``eq_of_heq [lvl]) indApp a b (lawfulApp.app (.bvar 0))) .default
          let reflects := mkApp4 (.const ``Bool.Reflects.of_imp []) helperApp eq lawfulApp reflApp
          let decidable := mkApp3 (.const ``Decidable.intro []) eq helperApp reflects
          mkLambdaFVars (indices.push a |>.push b) decidable
    if ← isNested <||> isReflexive <||> pure (indInfo.ctors.any isPrivateName) then
      makeInstancesUsingMutualPartialBlock (preHelpers := preHelpers) <|
        ← (← read).indInfo.all.toArray.mapM fun induct => do
          let indApp := mkAppN (.const induct (← read).lparams) (← read).indParams
          let type ←
            forallTelescopeReducing (← inferType indApp) fun indices _ => do
              let indApp := mkAppN indApp indices
              mkForallFVars indices <| .app (.const ``DecidableEq [lvl]) indApp
          return {
            induct
            type
            helpers := #[{
              suffix := `decEq
              type
              mkValue _ stuff := do
                let (helperArgs, reflHyps, lawfulHyps) := stuff
                forallTelescope type fun indices _ => do
                  let indApp := mkAppN indApp indices
                  mkDecEq indApp induct indices helperArgs reflHyps lawfulHyps
            }]
            -- no conversion required, both the helper and the instance
            -- just have `DecidableEq` as their type
            mkValue helpers := pure helpers[0]!
          }
      return true
    let (helperArgs, reflHyps, lawfulHyps) ← preHelpers
    let hyps ← produceInstanceHyps
    for name in (← read).names do
      let indApp := mkAppN (.const name (← read).lparams) (← read).indParams
      forallTelescopeReducing (← inferType indApp) fun indices _ => do
        let indApp := mkAppN indApp indices
        let type ← mkForallFVars indices <| .app (.const ``DecidableEq [lvl]) indApp
        let value ← mkDecEq indApp name indices helperArgs reflHyps lawfulHyps
        mkInstanceForDeriving hyps type value
    return true

private def conditional (handler : Elab.DerivingHandler) : Elab.DerivingHandler := fun names => do
  if backward.deriving.comparisons.old.get (← getOptions) then
    return false
  handler names

builtin_initialize
  registerReservedNamePredicate fun env nm => Id.run do
    let .str pre sfx := nm
      | return false
    let isHelper (n : Name) : Bool := kinds.any (·.isHelperName? n env |>.isSome)
    isHelper nm || (kinds.any (fun k => sfx == k.unfoldSuffix) && env.isConstructor pre)
      || (Kind.lemmaSuffixes.contains sfx && isHelper pre)
  for kind in kinds do
    Elab.registerDerivingHandler kind.className (conditional <| deriveCmpClass kind)
    Elab.registerDerivingHandler kind.reflClassName (conditional <| deriveReflCmpClass kind)
    Elab.registerDerivingHandler kind.lawfulEqClassName (conditional <| deriveLawfulEqClass kind)
  Elab.registerDerivingHandler ``DecidableEq (conditional deriveDecidableEq)

end Lean.Meta.CmpHelper
