/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public meta import Lean.Meta.Transform
public meta import Lean.Elab.Tactic.Basic

/-! Attribute `@[lasm_wf]` and direct-`Expr` `lasm_wf` tactic for PHOAS well-formedness goals. -/

namespace Lean.Kernel.LAsm

public meta section

open Lean Meta

/-- Lookup key `(conclusionHeadConst, primaryArgHeadConst?)` for O(1) dispatch. -/
abbrev WfKey := Name × Option Name

structure WfState where
  byKey : Std.HashMap WfKey (Array Name) := {}
  headsWithArgKey : Std.HashSet Name := {}
  allHeads : Std.HashSet Name := {}
  deriving Inhabited

/-- Index of the primary dispatch argument for `head` applied to `args`:
for binary relations (≥ 2 explicit binders on `head`), the second-to-last explicit argument;
for unary predicates (1 explicit binder on `head`), that explicit argument. -/
def primaryArgIdx? (head : Name) (numArgs : Nat) : MetaM (Option Nat) := do
  let some ci := (← getEnv).find? head | return none
  let mut ty := ci.type
  let mut idx := 0
  let mut expl : Array Nat := #[]
  while ty.isForall && idx < numArgs do
    let .forallE _ _ b bi := ty | break
    if bi == .default then expl := expl.push idx
    idx := idx + 1; ty := b
  if 2 ≤ expl.size then return some expl[expl.size - 2]!
  else if expl.size == 1 then return some expl[0]!
  else if 2 ≤ numArgs then return some (numArgs - 2)
  else if 1 ≤ numArgs then return some 0
  else return none

def computeWfKey (declName : Name) : MetaM WfKey := do
  let ci ← getConstInfo declName
  forallTelescope ci.type fun _ body => do
    let body := body.consumeMData
    let some head := body.getAppFn.consumeMData.constName?
      | throwError "@[lasm_wf]: conclusion of `{declName}` must apply a constant, got `{body}`"
    let args := body.getAppArgs
    let argHead? := (← primaryArgIdx? head args.size).bind fun i =>
      args[i]!.consumeMData.getAppFn.consumeMData.constName?
    return (head, argHead?)

private initialize lasmWfExt : SimpleScopedEnvExtension (WfKey × Name) WfState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun st (k, n) =>
      let arr := st.byKey.getD k #[]
      if arr.contains n then st
      else
        let heads := if k.2.isSome then st.headsWithArgKey.insert k.1 else st.headsWithArgKey
        { byKey := st.byKey.insert k (arr.push n)
          headsWithArgKey := heads
          allHeads := st.allHeads.insert k.1 }
    exportEntry? := fun env e =>
      if isPrivateName e.2 || !(env.setExporting true).contains e.2 then
        ⟨none, none, some e⟩
      else
        .uniform (some e)
  }

initialize registerBuiltinAttribute {
  name := `lasm_wf
  descr := "Register a PHOAS well-formedness / parametricity constructor or lemma for `lasm_wf`."
  add := fun declName stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let key ← (computeWfKey declName).run' {}
    lasmWfExt.add (key, declName) kind
}

/-- Universe-insensitive head key for indexing local hypotheses in `AssumpMap`. -/
inductive HeadKey where
  | const (n : Name)
  | fvar (id : FVarId)
  deriving BEq, Hashable

def headKey? (e : Expr) : Option HeadKey :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => some (.const n)
  | .fvar id => some (.fvar id)
  | _ => none

def isNonLetFVar (e : Expr) : MetaM Bool := do
  let .fvar id := e.consumeMData | return false
  return match (← getLCtx).find? id with
    | some ldecl => !ldecl.isLet
    | none => true

/-- Indexed local hypotheses for O(1) exact lookup and head-filtered `Meta.isDefEq` fallback. -/
structure AssumpMap where
  exact : Std.HashMap Expr Expr := {}
  byHead : Std.HashMap HeadKey (Array (Expr × Expr)) := {}
  other : Array (Expr × Expr) := #[]

/-- Recursively unpack `And` projections (and skip `True`) into `AssumpMap`, avoiding `casesOn`. -/
partial def addAssump (m : AssumpMap) (prf ty : Expr) : MetaM AssumpMap := do
  let ty := ty.consumeMData
  let splitAnd (e : Expr) : MetaM (Option AssumpMap) := do
    if e.isConstOf ``True then return some m
    if e.isAppOfArity ``And 2 then
      let m ← addAssump m (Expr.proj ``And 0 prf) e.appFn!.appArg!
      return some (← addAssump m (Expr.proj ``And 1 prf) e.appArg!)
    return none
  if let some m' ← splitAnd ty then return m'
  let fn0 := ty.getAppFn.consumeMData
  let tyW ← if ← isNonLetFVar fn0 then pure ty else Meta.whnf ty
  if tyW != ty then
    if let some m' ← splitAnd tyW then return m'
  let mut exact := m.exact.insert ty prf
  if tyW != ty then exact := exact.insert tyW prf
  if let some hk := headKey? tyW then
    return { m with exact, byHead := m.byHead.insert hk ((m.byHead.getD hk #[]).push (tyW, prf)) }
  else
    return { m with exact, other := m.other.push (tyW, prf) }

def isSkipWhnfHead (st : WfState) (hk? : Option HeadKey) : Bool :=
  match hk? with
  | some (.const n) =>
    st.allHeads.contains n || n == `Lean.Kernel.LAsm.Vars.Rel || n == `Lean.Kernel.LAsm.Args.Rel || n == `Lean.Kernel.LAsm.Fns.Rel
  | _ => false

def lookupAssump (st : WfState) (m : AssumpMap) (tgt : Expr) : MetaM (Option Expr) := do
  if m.exact.isEmpty && m.byHead.isEmpty && m.other.isEmpty then return none
  if let some prf := m.exact.get? tgt then return some prf
  let tryKey (hk : HeadKey) : MetaM (Option Expr) := do
    if let some arr := m.byHead.get? hk then
      for (ty, prf) in arr do
        if ← Meta.isDefEq ty tgt then return some prf
    return none
  let hk0? := headKey? tgt
  if let some hk := hk0? then
    if let some prf ← tryKey hk then return some prf
  if !(← isNonLetFVar tgt.getAppFn) && !isSkipWhnfHead st hk0? then
    let tgtW ← Meta.whnf tgt
    if let some prf := m.exact.get? tgtW then return some prf
    let hkW? := headKey? tgtW
    if hkW? != hk0? then
      if let some hk := hkW? then
        if let some prf ← tryKey hk then return some prf
  for (ty, prf) in m.other do
    if ← Meta.isDefEq ty tgt then return some prf
  return none

/-- Eta-expand a `Prod` / `Unit` / `PUnit` variable `e : ty` using projections (zero `casesOn`). -/
partial def etaExpandProdUnit (e ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  if ty.isForall || ty.isSort || (← isNonLetFVar ty.getAppFn) then return none
  let tyW ←
    if ty.isConstOf ``Unit || ty.isConstOf ``PUnit || ty.isAppOfArity ``Prod 2 then pure ty
    else Meta.whnf ty
  if tyW.isConstOf ``Unit then return some (mkConst ``Unit.unit)
  if tyW.isConstOf ``PUnit then return some (mkConst ``PUnit.unit tyW.constLevels!)
  if tyW.isAppOfArity ``Prod 2 then
    let lvls := tyW.getAppFn.constLevels!
    let α := tyW.appFn!.appArg!
    let β := tyW.appArg!
    let p1 := Expr.proj ``Prod 0 e
    let p2 := Expr.proj ``Prod 1 e
    let e1 := (← etaExpandProdUnit p1 α).getD p1
    let e2 := (← etaExpandProdUnit p2 β).getD p2
    return some (mkApp4 (mkConst ``Prod.mk lvls) α β e1 e2)
  return none

/-- Fast head beta + `Prod.casesOn`/`PUnit.casesOn`/`Prod.proj` reduction before `Meta.whnf`. -/
partial def fastHeadReduce (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  if fn.isConstOf ``Prod.casesOn && 5 ≤ args.size then
    let major := fastHeadReduce args[3]!
    if major.isAppOfArity ``Prod.mk 4 then
      let body := mkApp2 args[4]! (major.getArg! 2) (major.getArg! 3)
      fastHeadReduce (mkAppN body (args.extract 5 args.size))
    else e
  else if fn.isConstOf ``PUnit.casesOn && 3 ≤ args.size then
    let major := fastHeadReduce args[1]!
    if major.isConstOf ``PUnit.unit || major.isConstOf ``Unit.unit then
      fastHeadReduce (mkAppN args[2]! (args.extract 3 args.size))
    else e
  else if let .proj ``Prod idx s := fn then
    let s' := fastHeadReduce s
    if s'.isAppOfArity ``Prod.mk 4 then
      fastHeadReduce (mkAppN (if idx == 0 then s'.getArg! 2 else s'.getArg! 3) args)
    else e
  else e

/-- Pre-parsed `@[lasm_wf]` lemma for fast syntactic conclusion matching. -/
structure PreparedLemma where
  canFastMatch : Bool
  numParams : Nat
  paramTypes : Array Expr
  concl : Expr
  subgoalIdxs : Array Nat

partial def isConstPattern (e : Expr) : Bool :=
  match e.consumeMData with
  | .bvar _ | .const _ _ | .lit _ | .sort _ => true
  | e@(.app ..) => e.getAppFn.consumeMData.isConst && e.getAppArgs.all isConstPattern
  | _ => false

def prepareLemma (declName : Name) : MetaM PreparedLemma := do
  let ci ← getConstInfo declName
  let noFast (e : Expr) : PreparedLemma :=
    { canFastMatch := false, numParams := 0, paramTypes := #[], concl := e, subgoalIdxs := #[] }
  if !ci.levelParams.isEmpty then return noFast ci.type
  let mut ty := ci.type
  let mut pTys : Array Expr := #[]
  let mut pBis : Array BinderInfo := #[]
  while ty.isForall do
    let .forallE _ d b bi := ty | break
    pTys := pTys.push d; pBis := pBis.push bi; ty := b
  if !isConstPattern ty then return noFast ty
  let n := pTys.size
  let rec mark (e : Expr) (arr : Array Bool) : Array Bool :=
    match e with
    | .bvar i => if i < n then arr.set! (n - 1 - i) true else arr
    | .app f a => mark a (mark f arr)
    | .mdata _ b => mark b arr
    | _ => arr
  let inConcl := mark ty (Array.replicate n false)
  let mut sgIdxs : Array Nat := #[]
  for i in [:n] do
    if !inConcl[i]! then sgIdxs := sgIdxs.push i
  let canFast ← forallTelescope ci.type fun fvs _ => do
    for i in sgIdxs do
      if pBis[i]! == .instImplicit || !(← isProp (← inferType fvs[i]!)) then
        return false
    return true
  return {
    canFastMatch := canFast, numParams := n, paramTypes := pTys, concl := ty, subgoalIdxs := sgIdxs
  }

/-- Match a pure constant-pattern conclusion (using bvars `0..n-1`) against `tgt`. -/
partial def matchConclBVar (n : Nat) (pat tgt : Expr)
    (assign : Array (Option Expr)) : Option (Array (Option Expr)) :=
  let pat := pat.consumeMData
  let tgt := tgt.consumeMData
  match pat with
  | .bvar i =>
    if i < n then
      let idx := n - 1 - i
      match assign[idx]! with
      | none => some (assign.set! idx (some tgt))
      | some prev => if prev == tgt then some assign else none
    else none
  | .app pf pa =>
    match tgt with
    | .app tf ta => do
      let assign ← matchConclBVar n pf tf assign
      matchConclBVar n pa ta assign
    | _ => none
  | .const pn pl =>
    match tgt with
    | .const tn tl => if pn == tn && pl == tl then some assign else none
    | _ => none
  | _ => if pat == tgt then some assign else none

/-- Abstract a batch of introduced local binders around `body` using C++ `Expr.abstract`. -/
def wrapLams (binders : Array (Name × BinderInfo × Expr × Expr)) (body : Expr) : Expr :=
  let fvs := binders.map (·.2.2.2)
  let bodyAbs := body.abstract fvs
  let rec go : Nat → Expr → Expr
    | 0, acc => acc
    | i + 1, acc =>
      let (n, bi, d, _) := binders[i]!
      go i (.lam n (d.abstract (fvs.extract 0 i)) acc bi)
  go binders.size bodyAbs

/-- Reduce tuple-binder `match` redexes (without unfolding user helpers) for readable errors. -/
def cleanStuckExpr (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    let sub' := fastHeadReduce sub
    if let .reduced r ← Meta.reduceMatcher? sub' then
      return .visit (fastHeadReduce r)
    if sub' != sub then return .visit sub'
    return .continue)

/-- Record the deepest stuck subgoal (smallest remaining `fuel`) inside its live local context. -/
def recordStuck (deepestRef : IO.Ref (Option (Nat × MessageData)))
    (remFuel : Nat) (tgt : Expr) : MetaM Unit := do
  if (← deepestRef.get).all (fun (prevFuel, _) => remFuel < prevFuel) then
    let tgt ← cleanStuckExpr (← instantiateMVars tgt)
    let msg ← addMessageContext m!"{tgt}"
    deepestRef.set (some (remFuel, msg))

/-- Core direct-`Expr` head-driven proof synthesizer for `lasm_wf`. -/
partial def synthWf (st : WfState)
    (lemmaCache : IO.Ref (Std.HashMap Name PreparedLemma))
    (deepestRef : IO.Ref (Option (Nat × MessageData)))
    (assumps : AssumpMap) : Nat → Expr → MetaM Expr
  | 0, tgt => do
    recordStuck deepestRef 0 tgt
    throwError "lasm_wf: recursion limit exceeded"
  | fuel + 1, tgt => do
    let tgt := tgt.consumeMData
    if let some prf ← lookupAssump st assumps tgt then return prf
    if tgt.isForall then
      let rec peel (cur : Expr) (assumps : AssumpMap)
          (binders : Array (Name × BinderInfo × Expr × Expr)) : MetaM Expr := do
        let cur := cur.consumeMData
        if let .forallE n d b bi := cur then
          withLocalDecl n bi d fun fv => do
            let (assumps', val) ←
              if ← isProp d then pure (← addAssump assumps fv d, fv)
              else pure (assumps, (← etaExpandProdUnit fv d).getD fv)
            let body := if b.hasLooseBVars then b.instantiate1 val else b
            peel body assumps' (binders.push (n, bi, d, fv))
        else
          let body ← instantiateMVars (← synthWf st lemmaCache deepestRef assumps fuel cur)
          return wrapLams binders body
      peel tgt assumps #[]
    else
      let synthTrivAnd (e : Expr) : MetaM (Option Expr) := do
        if e.isConstOf ``True then return some (mkConst ``True.intro)
        if e.isAppOfArity ``And 2 then
          let a := e.appFn!.appArg!; let b := e.appArg!
          return some (mkApp4 (mkConst ``And.intro) a b
            (← synthWf st lemmaCache deepestRef assumps fuel a)
            (← synthWf st lemmaCache deepestRef assumps fuel b))
        return none
      if let some prf ← synthTrivAnd tgt then return prf
      if tgt.isAppOfArity ``Eq 3 then
        let args := tgt.getAppArgs
        if ← Meta.isDefEq args[1]! args[2]! then
          return mkApp2 (mkConst ``Eq.refl tgt.getAppFn.constLevels!) args[0]! args[1]!
      let getPrep (declName : Name) : MetaM PreparedLemma := do
        if let some pl := (← lemmaCache.get).get? declName then return pl
        let pl ← prepareLemma declName
        lemmaCache.modify (·.insert declName pl)
        return pl
      let tryCands (cands : Array Name) (curTgt : Expr) : MetaM (Option Expr) := do
        for declName in cands do
          if !(← getEnv).contains declName then continue
          let pl ← getPrep declName
          if pl.canFastMatch then
            if let some assign0 := matchConclBVar pl.numParams pl.concl curTgt
                (Array.replicate pl.numParams none) then
              let mut args := assign0.map (·.getD (mkSort 0))
              let saved ← saveState
              try
                for idx in pl.subgoalIdxs do
                  let subTgt := pl.paramTypes[idx]!.instantiateRev (args.extract 0 idx)
                  let subPrf ← synthWf st lemmaCache deepestRef assumps fuel subTgt
                  args := args.set! idx subPrf
                return some (mkAppN (mkConst declName) args)
              catch e =>
                if e.isInterrupt || e.isRuntime then throw e
                restoreState saved
                continue
          let saved ← saveState
          try
            let ci ← getConstInfo declName
            let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
            let (mvars, bis, concl) ← forallMetaTelescope (ci.instantiateTypeLevelParams us)
            if ← Meta.isDefEq concl curTgt then
              for h : i in [:mvars.size] do
                let mvInst ← instantiateMVars mvars[i]
                if mvInst.isMVar then
                  let subTgt ← instantiateMVars (← mvInst.mvarId!.getType)
                  let bi := match mvars.findIdx? (· == mvInst) with
                    | some j => bis[j]!
                    | none => bis[i]!
                  if bi == .instImplicit then
                    let some inst ← synthInstance? subTgt
                      | throwError "lasm_wf: failed to synthesize instance"
                    mvInst.mvarId!.assign inst
                  else if ← isProp subTgt then
                    let subPrf ← synthWf st lemmaCache deepestRef assumps fuel subTgt
                    mvInst.mvarId!.assign subPrf
                  else
                    throwError "lasm_wf: unsolved non-Prop metavariable"
              let finalArgs ← mvars.mapM instantiateMVars
              let us' ← us.mapM instantiateLevelMVars
              if finalArgs.any (fun a => a.hasExprMVar || a.hasLevelMVar) ||
                 us'.any (·.hasMVar) then
                throwError "lasm_wf: residual metavariable in synthesized term"
              return some (← instantiateMVars (mkAppN (mkConst declName us') finalArgs))
            restoreState saved
          catch e =>
            if e.isInterrupt || e.isRuntime then throw e
            restoreState saved
            continue
        return none
      let savedDeepest ← deepestRef.get
      let retOk (prf : Expr) : MetaM Expr := do
        deepestRef.set savedDeepest
        return prf
      if let some head := tgt.getAppFn.consumeMData.constName? then
        let args := tgt.getAppArgs
        let mut curTgt := tgt
        if st.headsWithArgKey.contains head then
          if let some idx ← primaryArgIdx? head args.size then
            let arg0 := fastHeadReduce args[idx]!
            let arg1? := if idx + 1 < args.size then some (fastHeadReduce args[idx + 1]!) else none
            if arg0 != args[idx]! || (arg1?.any (· != args[idx + 1]!)) then
              let mut newArgs := args.set! idx arg0
              if let some a1 := arg1? then newArgs := newArgs.set! (idx + 1) a1
              curTgt := mkAppN tgt.getAppFn newArgs
            let synHead? := arg0.consumeMData.getAppFn.consumeMData.constName?
            if let some sh := synHead? then
              let cands := st.byKey.getD (head, some sh) #[]
              if !cands.isEmpty then
                if let some prf ← tryCands cands curTgt then return ← retOk prf
            let argWhnf ← Meta.whnf arg0
            let whnfHead? := argWhnf.consumeMData.getAppFn.consumeMData.constName?
            if whnfHead? != synHead? then
              if let some wh := whnfHead? then
                let cands := st.byKey.getD (head, some wh) #[]
                if !cands.isEmpty then
                  let mut newArgs := args.set! idx argWhnf
                  if let some a1 := arg1? then
                    newArgs := newArgs.set! (idx + 1) (← Meta.whnf a1)
                  curTgt := mkAppN tgt.getAppFn newArgs
                  if let some prf ← tryCands cands curTgt then return ← retOk prf
        let tgtWhnf ← Meta.whnf curTgt
        if tgtWhnf != curTgt then
          if let some prf ← synthTrivAnd tgtWhnf then return ← retOk prf
        let genCands := st.byKey.getD (head, none) #[]
        if !genCands.isEmpty then
          if let some prf ← tryCands genCands curTgt then return ← retOk prf
        if tgtWhnf != curTgt then
          if tgtWhnf.isForall || tgtWhnf.isAppOfArity ``Eq 3 ||
             tgtWhnf.consumeMData.getAppFn.consumeMData.constName? != some head then
            return ← retOk (← synthWf st lemmaCache deepestRef assumps fuel tgtWhnf)
        recordStuck deepestRef (fuel + 1) curTgt
      else
        let tgtWhnf ← Meta.whnf tgt
        if tgtWhnf != tgt then
          return ← retOk (← synthWf st lemmaCache deepestRef assumps fuel tgtWhnf)
        recordStuck deepestRef (fuel + 1) tgt
      throwError "lasm_wf: unable to close goal"

/-- Run `lasm_wf` on a single `MVarId` using the environment's `@[lasm_wf]` table. -/
def runLasmWf (mvarId : MVarId) : MetaM Unit := do
  mvarId.checkNotAssigned `lasm_wf
  let st := lasmWfExt.getState (← getEnv)
  mvarId.withContext do
    let lctx ← getLCtx
    let mut etaMap : Std.HashMap FVarId Expr := {}
    for ldecl in lctx do
      if !ldecl.isImplementationDetail && !ldecl.isLet then
        let ty ← instantiateMVars ldecl.type
        if !(← isProp ty) then
          if let some etaVal ← etaExpandProdUnit ldecl.toExpr ty then
            etaMap := etaMap.insert ldecl.fvarId etaVal
    let substEta (e : Expr) : Expr :=
      if etaMap.isEmpty then e
      else e.replace fun sub => if let .fvar id := sub then etaMap.get? id else none
    let mut assumps : AssumpMap := {}
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        let ty ← instantiateMVars ldecl.type
        if ← isProp ty then
          assumps ← addAssump assumps ldecl.toExpr (substEta ty)
    let rootGoal ← instantiateMVars (← mvarId.getType)
    let tgt := substEta rootGoal
    let lemmaCache ← IO.mkRef ({} : Std.HashMap Name PreparedLemma)
    let deepestRef ← IO.mkRef (none : Option (Nat × MessageData))
    let initFuel := 65536
    try
      let prf ← synthWf st lemmaCache deepestRef assumps initFuel tgt
      mvarId.assign prf
    catch e =>
      if e.isInterrupt || e.isRuntime then throw e
      match ← deepestRef.get with
      | some (0, leafMsg) =>
        throwError m!"lasm_wf: recursion limit exceeded on goal:\n{rootGoal}" ++
          m!"\ndeepest stuck subgoal:\n{leafMsg}"
      | some (leafFuel, leafMsg) =>
        if leafFuel < initFuel then
          throwError m!"lasm_wf: unable to close goal:\n{rootGoal}" ++
            m!"\ndeepest stuck subgoal:\n{leafMsg}"
        else
          throwError "lasm_wf: unable to close goal:\n{rootGoal}"
      | none => throw e

end

public section

/-- Fast head-constant-driven tactic for PHOAS well-formedness (`Forall₂` / `Wf`) goals. -/
elab "lasm_wf" : tactic => Lean.Elab.Tactic.liftMetaFinishingTactic runLasmWf

end

end Lean.Kernel.LAsm
