module

public import Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic

/-!
A pure model of `explicitRc`. The pass only reads the signatures of callees and the parameters of
join points from the state of `CompilerM`, so given these, each of its steps is a function of the
reader context and the live variables. `codeF` describes `Code.explicitRc`: it returns the output
code and the live variables before it, which do not depend on the live variables it starts with.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open ImpureType

variable (sigP : Name → Array (Param .impure))

def collectLastUses (xs : Array FVarId) (L : LiveVars) : LiveVars × Array FVarId :=
  xs.foldl (init := (L, #[])) fun (L, lastUses) x =>
    if !L.vars.contains x then
      ({ L with vars := L.vars.insert x }, lastUses.push x)
    else
      (L, lastUses)

def useVarsF (ctx : Context) (xs : Array FVarId) (L : LiveVars) : LiveVars :=
  let (L₁, lastUses) := collectLastUses xs L
  lastUses.foldl (init := L₁) fun L x =>
    addDescendants x ctx.derivedValMap L fun y => !L.vars.contains y

def argsUsed (args : Array (Arg .impure)) : Array FVarId :=
  args.foldl (init := #[]) fun acc arg =>
    match arg with
    | .fvar x => acc.push x
    | .erased => acc

def useVarF (ctx : Context) (x : FVarId) (L : LiveVars) : LiveVars :=
  useVarsF ctx #[x] L

def useArgsF (ctx : Context) (args : Array (Arg .impure)) (L : LiveVars) : LiveVars :=
  useVarsF ctx (argsUsed args) L

def useLetValueF (ctx : Context) (v : LetValue .impure) (L : LiveVars) : LiveVars :=
  match v with
  | .oproj (var := x) ..
  | .uproj (var := x) ..
  | .sproj (var := x) ..
  | .box (fvarId := x) ..
  | .unbox (fvarId := x) ..
  | .reset (var := x) .. =>
    useVarF ctx x L
  | .ctor (args := args) .. | .fap (args := args) .. | .pap (args := args) .. =>
    useArgsF ctx args L
  | .fvar x args | .reuse (var := x) (args := args) .. =>
    useVarsF ctx (#[x] ++ argsUsed args) L
  | _ => L

def addBorrowsF (ctx : Context) (liveVars : LiveVars) : LiveVars :=
  let shouldAdd := fun y => ! liveVars.vars.contains y
  let borrowedValues :=
    ctx.unconditionalBorrows.foldl (init := liveVars) fun liveVars x =>
      addDescendants x ctx.derivedValMap (liveVars.insertBorrow x) shouldAdd
  let liveVars :=
    liveVars.vars.fold (init := borrowedValues) fun acc x =>
      addDescendants x ctx.derivedValMap acc shouldAdd
  liveVars.borrows.fold (init := liveVars) fun acc x =>
    addDescendants x ctx.derivedValMap acc shouldAdd

def addIncF (ctx : Context) (x : FVarId) (k : Code .impure) (n : Nat := 1) : Code .impure :=
  if n == 0 then
    k
  else
    let info := ctx.varMap.get! x
    .inc x n (!info.isDefiniteRef) info.persistent k

def addDecF (ctx : Context) (x : FVarId) (k : Code .impure) : Code .impure :=
  let info := ctx.varMap.get! x
  match info.ctorInfo with
  | some ctorInfo =>
    if ctorInfo.isRef then .dec x 1 false info.persistent (some ctorInfo.size) k else k
  | none => .dec x 1 (!info.isDefiniteRef) info.persistent none k

def prologDecs (ctx : Context) (L altL : LiveVars) : List (FVarId × Nat) :=
  L.vars.toList.filterMap fun x =>
    let info := ctx.varMap.get! x
    if ! altL.vars.contains x && info.isPossibleRef && ! L.borrows.contains x then
      some (x, info.idx)
    else
      none

def prologIncs (ctx : Context) (L altL : LiveVars) : List (FVarId × Nat) :=
  L.vars.toList.filterMap fun x =>
    let info := ctx.varMap.get! x
    if altL.vars.contains x && L.borrows.contains x && ! altL.borrows.contains x then
      some (x, info.idx)
    else
      none

def addPrologF (ctx : Context) (L altL : LiveVars) (k : Code .impure) : Code .impure :=
  let decs := (prologDecs ctx L altL).toArray.qsort (fun (_, i₁) (_, i₂) => i₁ < i₂)
  let k := decs.foldl (init := k) fun k (v, _) => addDecF ctx v k
  let incs := (prologIncs ctx L altL).toArray.qsort (fun (_, i₁) (_, i₂) => i₁ < i₂)
  incs.foldl (init := k) fun k (v, _) => addIncF ctx v k

def incStep
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool)
    (k : Code .impure) (i : Nat)
    : Code .impure :=
  match args[i]! with
  | .fvar x =>
    let info := ctx.varMap.get! x
    if !info.isPossibleRef || ! isFirstOcc args i then
      k
    else
      let c := getNumConsumptions x args pred
      let n :=
        if L.vars.contains x || L.borrows.contains x || isBorrowParamAux x args pred then
          c
        else
          c - 1
      addIncF ctx x k n
  | .erased => k

def addIncBeforeF
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool)
    (k : Code .impure)
    : Code .impure :=
  (List.range args.size).foldl (incStep ctx L args pred) k

def decStep
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (ps : Array (Param .impure))
    (k : Code .impure) (i : Nat)
    : Code .impure :=
  match args[i]! with
  | .erased => k
  | .fvar x =>
    let info := ctx.varMap.get! x
    if info.isPossibleRef && isFirstOcc args i && isBorrowParam x args ps && ! L.vars.contains x
        && ! L.borrows.contains x then
      addDecF ctx x k
    else
      k

def addDecAfterFullAppF
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (ps : Array (Param .impure))
    (k : Code .impure)
    : Code .impure :=
  (List.range args.size).foldl (decStep ctx L args ps) k

def addDecIfNeededF (ctx : Context) (L : LiveVars) (x : FVarId) (k : Code .impure) : Code .impure :=
  let info := ctx.varMap.get! x
  if info.isPossibleRef && ! L.borrows.contains x && ! L.vars.contains x then addDecF ctx x k else k

def addDecForDeadParamsF
    (ctx : Context) (ps : Array (Param .impure)) (k : Code .impure) (L : LiveVars)
    : Code .impure × LiveVars :=
  ps.foldl (init := (k, L)) fun (k, L) p => (addDecIfNeededF ctx L p.fvarId k, L.erase p.fvarId)

def borrowedValue (L : LiveVars) (x : FVarId) (v : LetValue .impure) : LetValue .impure :=
  match v with
  | .fap f args =>
    if f == ``Array.getInternal && L.borrows.contains x then
      .fap ``Array.getInternalBorrowed args
    else if f == ``Array.get!Internal && L.borrows.contains x then
      .fap ``Array.get!InternalBorrowed args
    else if f == ``Array.uget && L.borrows.contains x then
      .fap ``Array.ugetBorrowed args
    else
      v
  | _ => v

def letCodeF (ctx : Context) (L : LiveVars) (decl : LetDecl .impure) (k : Code .impure)
    : Code .impure :=
  let k := addDecIfNeededF ctx L decl.fvarId k
  match decl.value with
  | .ctor (args := args) .. | .reuse (args := args) .. | .pap (args := args) .. =>
    addIncBeforeF ctx L args (fun _ => true) (.let decl k)
  | .oproj (var := y) .. =>
    let k := addDecIfNeededF ctx L y k
    let k := if !decl.type.isPossibleRef || L.borrows.contains decl.fvarId then k else addIncF ctx decl.fvarId k
    .let decl k
  | .uproj (var := y) .. | .sproj (var := y) .. | .unbox (fvarId := y) .. =>
    .let decl (addDecIfNeededF ctx L y k)
  | .fap f args =>
    let ps := sigP f
    let k := addDecAfterFullAppF ctx L args ps k
    let decl := { decl with value := borrowedValue L decl.fvarId decl.value }
    addIncBeforeF ctx L args (fun i => !ps[i]!.borrow) (.let decl k)
  | .fvar y args => addIncBeforeF ctx L (args.push (.fvar y)) (fun _ => true) (.let decl k)
  | _ => .let decl k

def letLiveF (ctx : Context) (L : LiveVars) (decl : LetDecl .impure) : LiveVars :=
  (useLetValueF ctx decl.value L).erase decl.fvarId

def letCtx (ctx : Context) (decl : LetDecl .impure) : Context :=
  let ctorInfo :=
    match decl.value with
    | .ctor ctorInfo .. => some ctorInfo
    | _ => none
  let varInfo := {
    isPossibleRef := decl.type.isPossibleRef
    isDefiniteRef := decl.type.isDefiniteRef
    persistent := decl.value.isPersistent
    idx := ctx.idx
    ctorInfo := ctorInfo
  }
  let ctx := { ctx with varMap := ctx.varMap.insert decl.fvarId varInfo, idx := ctx.idx + 1 }
  ctx.addDerivedLetDecl decl

def paramCtx (ctx : Context) (p : Param .impure) : Context :=
  let varMap :=
    ctx.varMap.insert p.fvarId {
      isPossibleRef := p.type.isPossibleRef
      isDefiniteRef := p.type.isDefiniteRef
      persistent := false
      idx := ctx.idx
      ctorInfo := none
    }
  let ctx := { ctx with idx := ctx.idx + 1, varMap }
  let ctx := ctx.addDerivedValue #[] p.fvarId
  if p.borrow && p.type.isPossibleRef then ctx.addUnconditionalBorrow p.fvarId else ctx

def paramsCtx (ctx : Context) (ps : Array (Param .impure)) : Context :=
  ps.foldl (init := ctx) paramCtx

def ctorAltCtx (ctx : Context) (discr : FVarId) (c : CtorInfo) : Context := {
  ctx with
  varMap :=
    match ctx.varMap.get? discr with
    | some info =>
      let isPossibleRef := c.isRef
      let isDefiniteRef := c.isRef
      ctx.varMap.insert discr {
        info with
        isPossibleRef
        isDefiniteRef
        idx := ctx.idx + 1
        ctorInfo := some c
      }
    | none => ctx.varMap
  idx := ctx.idx + 1
}

def altCtx (ctx : Context) (discr : FVarId) : Alt .impure → Context
  | .ctorAlt c _ _ => ctorAltCtx ctx discr c
  | _ => ctx

def jpParamsF (ps : Array (Param .impure)) (L : LiveVars) : Array (Param .impure) :=
  match ps with
  | ⟨[p]⟩ => if !p.borrow && L.borrows.contains p.fvarId then #[{ p with borrow := true }] else ps
  | _ => ps

def jpBodyCtx (ctx : Context) (decl : FunDecl .impure) (k : Code .impure) : Context :=
  (paramsCtx ctx decl.params).addJoinParent decl k

def codeF (jpP : FVarId → Array (Param .impure)) (ctx : Context) (code : Code .impure)
    : Code .impure × LiveVars :=
  match code with
  | .let decl k =>
    let ctx' := letCtx ctx decl
    let r := codeF jpP ctx' k
    (letCodeF sigP ctx' r.2 decl r.1, letLiveF ctx' r.2 decl)
  | .jp decl k =>
    let ctxb := jpBodyCtx ctx decl k
    let rb := codeF jpP ctxb decl.value
    let ps' := jpParamsF decl.params rb.2
    let rb' := addDecForDeadParamsF ctxb ps' rb.1 rb.2
    let jpP' := fun j => if j == decl.fvarId then ps' else jpP j
    let r := codeF jpP' { ctx with jpLiveVarMap := ctx.jpLiveVarMap.insert decl.fvarId rb'.2 } k
    (.jp ⟨decl.fvarId, decl.binderName, ps', decl.type, rb'.1⟩ r.1, r.2)
  | .cases cs =>
    let alts :=
      cs.alts.map fun alt =>
        match _h : alt with
        | .ctorAlt c k h => let r := codeF jpP (ctorAltCtx ctx cs.discr c) k; (Alt.ctorAlt c r.1 h, r.2)
        | .default k => let r := codeF jpP ctx k; (Alt.default r.1, r.2)
        | .alt _ _ _ h => nomatch h
    let caseL := alts.foldl (init := {}) fun acc ⟨_, altL⟩ => acc.union altL
    let L := useVarF ctx cs.discr caseL
    let alts :=
      alts.map fun (alt, altL) =>
        alt.updateCode (addPrologF (altCtx ctx cs.discr alt) L altL alt.getCode)
    (.cases ⟨cs.typeName, cs.resultType, cs.discr, alts⟩, L)
  | .jmp j args =>
    let L₀ := addBorrowsF ctx (ctx.jpLiveVarMap.get! j)
    let ps := jpP j
    (addIncBeforeF ctx L₀ args (fun i => !ps[i]!.borrow) (.jmp j args), useArgsF ctx args L₀)
  | .letValues results f args k h =>
    let ctx' := paramsCtx ctx results
    let r := codeF jpP ctx' k
    let r' := addDecForDeadParamsF ctx' results r.1 r.2
    let ps := sigP f
    let k' := addDecAfterFullAppF ctx' r'.2 args ps r'.1
    (addIncBeforeF ctx' r'.2 args (fun i => !ps[i]!.borrow) (.letValues results f args k' h),
      useArgsF ctx' args r'.2)
  | .returnValues args h =>
    let L₀ := addBorrowsF ctx {}
    (addIncBeforeF ctx L₀ args (fun _ => true) (.returnValues args h), useArgsF ctx args L₀)
  | .return x =>
    let L := useVarF ctx x (addBorrowsF ctx {})
    let info := ctx.varMap.get! x
    (if info.isPossibleRef && L.borrows.contains x then addIncF ctx x (.return x) else .return x, L)
  | .uset x i y k h =>
    let r := codeF jpP ctx k
    (.uset x i y r.1 h, useVarF ctx x r.2)
  | .sset x i off y ty k h =>
    let r := codeF jpP ctx k
    (.sset x i off y ty r.1 h, useVarF ctx x r.2)
  | .unreach .. => (code, addBorrowsF ctx {})
  | _ => (code, {})
termination_by sizeOf code

def declF (jpP : FVarId → Array (Param .impure)) (decl : Decl .impure) : Decl .impure := {
  decl with
  value :=
    decl.value.mapCode fun code =>
      let ctx := paramsCtx { resetTargets := collectResetTargets code } decl.params
      let r := codeF sigP jpP ctx code
      (addDecForDeadParamsF ctx decl.params r.1 r.2).1
}

end Lean.Compiler.LCNF.ExplicitRcModel
