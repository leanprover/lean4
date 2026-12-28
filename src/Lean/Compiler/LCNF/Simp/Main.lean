/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.LCNF.Simp.InlineCandidate
public import Lean.Compiler.LCNF.Simp.InlineProj
public import Lean.Compiler.LCNF.Simp.Used
public import Lean.Compiler.LCNF.Simp.DefaultAlt
public import Lean.Compiler.LCNF.Simp.SimpValue
public import Lean.Compiler.LCNF.Simp.ConstantFold

public section

namespace Lean.Compiler.LCNF
namespace Simp

/--
Return `true` if `c` has only one exit point.
This is a quick approximation. It does not check cases
such as: a `cases` with many but only one alternative is not reachable.
It is only used to avoid the creation of auxiliary join points, and does not need
to be precise.
-/
private partial def oneExitPointQuick (c : Code .pure) : Bool :=
  go c
where
  go (c : Code .pure) : Bool :=
    match c with
    | .let _ k | .fun _ k => go k
    -- Approximation, the cases may have many unreachable alternatives, and only reachable.
    | .cases c => c.alts.size == 1 && go c.alts[0]!.getCode
    -- Approximation, we assume that any code containing join points have more than one exit point
    | .jp .. | .jmp .. | .unreach .. => false
    | .return .. => true

/--
Create a new local function declaration when `info.args.size < info.params.size`.
We use this function to inline/specialize a partial application of a local function.
-/
def specializePartialApp (info : InlineCandidateInfo) : SimpM (FunDecl .pure) := do
  let mut subst := {}
  for param in info.params, arg in info.args do
    subst := subst.insert param.fvarId arg
  let mut paramsNew := #[]
  for param in info.params[info.args.size...*] do
    let type ← replaceExprFVars param.type subst (translator := true)
    let paramNew ← mkAuxParam type
    paramsNew := paramsNew.push paramNew
    subst := subst.insert param.fvarId (.fvar paramNew.fvarId)
  let code ← info.value.internalize subst
  updateFunDeclInfo code
  mkAuxFunDecl paramsNew code

/-- Inline only the edge passing a completed task, exposing `Task.get (Task.pure x)`. -/
private def foldsTaskGet (decl : FunDecl .pure) (args : Array (Arg .pure)) : SimpM Bool := do
  match decl.value with
  | .cases c => c.alts.anyM fun alt => check alt.getCode
  | k => check k
where
  check (k : Code .pure) : SimpM Bool := do
    let .let d _ := k | return false
    let .const ``Task.get _ #[_, .fvar x] := d.value | return false
    let some i := decl.params.findIdx? (·.fvarId == x) | return false
    let some (.fvar y) := args[i]? | return false
    let some (.const ``Task.pure _ _) ← findLetValue? (pu := .pure) y | return false
    return decl.value.sizeLe 16

/--
Try to inline a join point.
-/
partial def inlineJp? (fvarId : FVarId) (args : Array (Arg .pure)) : SimpM (Option (Code .pure)) := do
  /- Remark: we don't need to use `findFunDecl'?` here. -/
  let some decl ← findFunDecl? fvarId | return none
  unless (← shouldInlineLocal decl) || (← foldsTaskGet decl args) do return none
  markSimplified
  betaReduce decl.params decl.value args

/--
When the configuration flag `etaPoly = true`, we eta-expand
partial applications of functions that take local instances as arguments.
This kind of function is inlined or specialized, and we create new
simplification opportunities by eta-expanding them.
-/
def etaPolyApp? (letDecl : LetDecl .pure) : OptionT SimpM (FunDecl .pure) := do
  guard <| (← read).config.etaPoly
  let .const declName us args := letDecl.value | failure
  let some info := (← getEnv).find? declName | failure
  guard <| (← hasLocalInst info.type)
  guard <| !(← isInstanceReducible declName)
  let some ⟨.pure, decl⟩ ← getDecl? declName | failure
  guard <| decl.getArity > args.size
  let params ← mkNewParams letDecl.type
  let auxDecl ← mkAuxLetDecl (.const declName us (args ++ params.map (.fvar ·.fvarId)))
  let funDecl ← mkAuxFunDecl params (.let auxDecl (.return auxDecl.fvarId))
  addFVarSubst letDecl.fvarId funDecl.fvarId
  eraseLetDecl letDecl
  return funDecl

/--
Similar to `Code.isReturnOf`, but taking the current substitution into account.
-/
def isReturnOf (c : Code .pure) (fvarId : FVarId) : SimpM Bool := do
  match c with
  | .return fvarId' => match (← normFVar fvarId') with
    | .fvar fvarId'' => return fvarId'' == fvarId
    | .erased => return false
  | _ => return false

def elimVar? (value : LetValue .pure) : SimpM (Option FVarId) := do
  let .fvar fvarId #[] := value | return none
  return fvarId

mutual
/--
If the value of the given let-declaration is an application that can be inlined,
inline it and simplify the result.

`k` is the "continuation" for the let declaration, if the application is inlined,
it will also be simplified.

Note: `inlineApp?` did not use to be in this mutually recursive declaration.
It used to be invoked by `simp`, and would return `Option Code` that would be
then simplified by `simp`. However, this simpler architecture produced an
exponential blowup in when processing functions such as `Lean.Elab.Deriving.Ord.mkMatch.mkAlts`.
The key problem is that when inlining a declaration we often can reduce the number
of exit points by simplified the inlined code, and then connecting the result to the
continuation `k`. However, this optimization is only possible if we simplify the
inlined code **before** we attach it to the continuation.
-/
partial def inlineApp? (letDecl : LetDecl .pure) (k : Code .pure) : SimpM (Option (Code .pure)) := do
  let some info ← inlineCandidate? letDecl.value | return none
  let numArgs := info.args.size
  withInlining letDecl.value info.recursive do
  let fvarId := letDecl.fvarId
  if numArgs < info.arity then
    let funDecl ← specializePartialApp info
    addFVarSubst fvarId funDecl.fvarId
    markSimplified
    simp (.fun funDecl k)
  else
    let code ← betaReduce info.params info.value info.args[*...info.arity]
    if k.isReturnOf fvarId && numArgs == info.arity then
      /- Easy case, the continuation `k` is just returning the result of the application. -/
      markSimplified
      simp code
    else
      let code ← simp code
      let simpK (result : FVarId) : SimpM (Code .pure) := do
        /- `result` contains the result of the inlined code -/
        if numArgs > info.arity then
          let decl ← mkAuxLetDecl (.fvar result info.args[info.arity...*])
          addFVarSubst fvarId decl.fvarId
          simp (.let decl k)
        else
          addFVarSubst fvarId result
          simp k
      markSimplified
      if oneExitPointQuick code then
        -- TODO: if `k` is small, we should also inline it here
        code.bind fun fvarId' => do
          markUsedFVar fvarId'
          simpK fvarId'
      else
        let expectedType ← inferAppType info.fType (info.args[*...info.arity]).toArray
        if expectedType.headBeta.isForall then
          /-
          If `code` returns a function, we create an auxiliary local function declaration (and eta-expand it)
          instead of creating a join point that takes a closure as an argument.
          -/
          let auxFunDecl ← mkAuxFunDecl #[] code
          let auxFunDecl ← auxFunDecl.etaExpand
          let k ← simpK auxFunDecl.fvarId
          attachCodeDecls #[.fun auxFunDecl] k
        else
          let jpParam ← mkAuxParam expectedType
          let jpValue ← simpK jpParam.fvarId
          let jpDecl ← mkAuxJpDecl #[jpParam] jpValue
          let code ← code.bind fun fvarId => return .jmp jpDecl.fvarId #[.fvar fvarId]
          return Code.jp jpDecl code

/--
Simplify the given local function declaration.
-/
partial def simpFunDecl (decl : FunDecl .pure) : SimpM (FunDecl .pure) := do
  let type ← normExpr decl.type
  let params ← normParams decl.params
  let value ← simp decl.value
  decl.update type params value

/--
Try to simplify `cases` of `constructor`
-/
partial def simpCasesOnCtor? (cases : Cases .pure) : SimpM (Option (Code .pure)) := do
  match (← normFVar cases.discr) with
  | .erased =>
    let ret ← mkReturnErased
    return some ret
  | .fvar discr =>
    let some ctorInfo ← findCtor? discr | return none
    let some (.ctorInfo ctorVal) := (← getEnv).find? ctorInfo.getName | return none
    unless cases.typeName == ctorVal.induct do
      return none
    let (alt, cases) := cases.extractAlt! ctorInfo.getName
    eraseCode (.cases cases)
    markSimplified
    match alt with
    | .default k => simp k
    | .alt _ params k =>
      match ctorInfo with
      | .ctor ctorVal ctorArgs =>
        let fields := ctorArgs[ctorVal.numParams...*]
        for param in params, field in fields do
          addSubst param.fvarId field
        let k ← simp k
        eraseParams params
        return k
      | .natVal 0 => simp k
      | .natVal (n+1) =>
        let auxDecl ← mkAuxLetDecl (.lit (.nat n))
        addFVarSubst params[0]!.fvarId auxDecl.fvarId
        let k ← simp k
        eraseParams params
        return some <| .let auxDecl k

/--
Simplify `code`
-/
partial def simp (code : Code .pure) : SimpM (Code .pure) := withIncRecDepth do
  incVisited
  if (← get).visited % 128 == 0 then
    checkSystem "LCNF simp"
  match code with
  | .let decl k =>
    let baseDecl := decl
    let mut decl ← normLetDecl baseDecl
    if baseDecl != decl then
      markSimplified
    if let some value ← simpValue? decl.value then
      markSimplified
      decl ← decl.updateValue value
    -- This `decl.value != .erased` check is required because `.return` takes
    -- and `FVarId` rather than `Arg`, and the substitution will end up
    -- creating a new erased let decl in that case.
    if decl.type.isErased && decl.value != .erased then
      addSubst decl.fvarId (.erased : Arg .pure)
      eraseLetDecl decl
      simp k
    else if let some decls ← ConstantFold.foldConstants decl then
      markSimplified
      let k ← simp k
      attachCodeDecls decls k
    else if let some funDecl ← etaPolyApp? decl then
      simp (.fun funDecl k)
    else if let some fvarId ← elimVar? decl.value then
      /- Eliminate `let _x_i := _x_j;` -/
      addFVarSubst decl.fvarId fvarId
      eraseLetDecl decl
      simp k
    else if let some code ← inlineApp? decl k then
      eraseLetDecl decl
      return code
    else if let some (decls, fvarId) ← inlineProjInst? decl.value then
      addFVarSubst decl.fvarId fvarId
      eraseLetDecl decl
      let k ← simp k
      attachCodeDecls decls k
    else
      let k ← simp k
      if (← isUsed decl.fvarId) then
        markUsedLetDecl decl
        return code.updateLet! decl k
      else
        /- Dead variable elimination -/
        eraseLetDecl decl
        return k
  | .fun decl k | .jp decl k =>
    let mut decl := decl
    let toBeInlined ← isOnceOrMustInline decl.fvarId
    if toBeInlined then
      /-
      If the declaration will be inlined, it is wasteful to eagerly simplify it.
      So, we just normalize it (i.e., apply the substitution to it).
      -/
      decl ← normFunDecl decl
    else
      /-
      Note that functions in `decl` will be marked as used even if `decl` is not actually used.
      They will only be deleted in the next pass. TODO: investigate whether this is a problem.
      -/
      if code.isFun then
        if decl.isEtaExpandCandidate then
          /- We must apply substitution before trying to eta-expand, otherwise `inferType` may fail. -/
          decl ← normFunDecl decl
          /-
          We want to eta-expand **before** trying to simplify local function declaration because
          eta-expansion creates many optimization opportunities.
          -/
          decl ← decl.etaExpand
          markSimplified
      decl ← simpFunDecl decl
    let k ← simp k
    if (← isUsed decl.fvarId) then
      if toBeInlined then
        /-
        `decl` was supposed to be inlined, but there are still references to it.
        Thus, we must all variables in `decl` as used. Recall it was not eagerly simplified.
        -/
        markUsedFunDecl decl
      return code.updateFun! decl k
    else
      /- Dead function elimination -/
      eraseFunDecl decl
      return k
  | .return fvarId =>
    withNormFVarResult (← normFVar fvarId) fun fvarId => do
      markUsedFVar fvarId
      return code.updateReturn! fvarId
  | .unreach type =>
    return code.updateUnreach! (← normExpr type)
  | .jmp fvarId args =>
    withNormFVarResult (← normFVar fvarId) fun fvarId => do
      let args ← normArgs args
      if let some code ← inlineJp? fvarId args then
        simp code
      else
        markUsedFVar fvarId
        args.forM markUsedArg
        return code.updateJmp! fvarId args
  | .cases c =>
    if let some k ← simpCasesOnCtor? c then
      return k
    else
      withNormFVarResult (← normFVar c.discr) fun discr => do
        let resultType ← normExpr c.resultType
        let alts ← c.alts.mapMonoM fun alt => do
          match alt with
          | .alt ctorName ps k =>
            if !(k matches .unreach ..) && (← ps.anyM fun p => isInductiveWithNoCtors p.type) then
              let type ← k.inferType
              eraseCode k
              markSimplified
              return alt.updateCode (.unreach type)
            else
              withDiscrCtor discr ctorName ps do
                return alt.updateCode (← simp k)
          | .default k => return alt.updateCode (← simp k)
        let alts ← addDefaultAlt alts
        if let #[alt] := alts then
          match alt with
          | .default k => return k
          | .alt _ params k =>
            if !(← params.anyM (isUsed ·.fvarId)) then
              params.forM (eraseParam ·)
              markSimplified
              return k
        if alts.all (·.getCode matches .unreach ..) then
          alts.forM (liftM <| ·.getParams.forM eraseParam)
          markSimplified
          return .unreach resultType
        /-
        We considered handling a case where we drop a cases if it only has one non-unreachable
        branch and doesn't rely on the params of that branch here. However, this has the potential
        to hinder reuse in later passes as we loose information about the shape of a variable. We
        might be able to reintroduce this at a later point if we track this information different
        from cases.
        -/

        markUsedFVar discr
        return code.updateCases! resultType discr alts
end
