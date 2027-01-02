module
import Lean

/-!
Tests for `findExprDependsOn` and `findLocalDeclDependsOn`:
1. Fast-failing heartbeat growth check across depths 12..18 (before depth 64) on shallow
   assigned-metavariable DAGs (`?m_{i+1} := Nat.add ?m_i ?m_i` and unshared wrappers), preventing
   exponential `O(2^N)` traversal when `approxDepth < 4`.
2. Deep shared expression DAGs without metavariables (`depNoMVar` `PtrSet` path) and shallow
   expressions (`approxDepth < 4`).
3. Bare metavariable alias chains, diamonds, cyclic metavariable assignments, head-mvar beta
   reduction, delayed metavariable assignments, shared partial applications, and
   `findLocalDeclDependsOn`.
-/

open Lean Meta

set_option maxHeartbeats 400000

def buildShallowAssignedDAG (root : Expr) (n : Nat) : MetaM Expr := do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let mut x := root
  for _ in [:n] do
    let y ← mkFreshExprMVar nat
    y.mvarId!.assign (mkApp2 add x x)
    x := y
  return x

def buildUnsharedWrapperAssignedDAG (root : Expr) (n : Nat) : MetaM Expr := do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let succ := mkConst ``Nat.succ
  let mut x := root
  for _ in [:n] do
    let y ← mkFreshExprMVar nat
    -- Distinct `Nat.succ (mkMVar ...)` nodes so pointer-set caching on `.app` cannot merge siblings.
    let lhs := mkApp succ (mkMVar x.mvarId!)
    let rhs := mkApp succ (mkMVar x.mvarId!)
    y.mvarId!.assign (mkApp2 add lhs rhs)
    x := y
  return x

def measureDependsOn (e : Expr) (pf : FVarId → Bool := fun _ => false)
    (pm : MVarId → Bool := fun _ => false) : MetaM (Bool × Nat) := do
  let start ← IO.getNumHeartbeats
  let found ← findExprDependsOn e pf pm
  let used := (← IO.getNumHeartbeats) - start
  return (found, used)

-- 1. Fast-failing growth check at depths 12..18 before running depth 64
run_meta do
  let nat := mkConst ``Nat
  let mut counts : Array Nat := #[]
  for n in [12, 14, 16, 18] do
    let m0 ← mkFreshExprMVar nat
    let top ← buildShallowAssignedDAG m0 n
    let (found, used) ← measureDependsOn top
    assert! !found
    counts := counts.push used
  -- Linear/near-linear traversal grows ~1.5x from 12 to 18; exponential O(2^N) traversal grows ~64x.
  assert! counts[3]! <= 4 * (counts[0]! + 16)

  let mut wrapperCounts : Array Nat := #[]
  for n in [12, 14, 16, 18] do
    let m0 ← mkFreshExprMVar nat
    let top ← buildUnsharedWrapperAssignedDAG m0 n
    let (found, used) ← measureDependsOn top
    assert! !found
    wrapperCounts := wrapperCounts.push used
  assert! wrapperCounts[3]! <= 4 * (wrapperCounts[0]! + 16)

  -- Safe to run depth 64 now that exponential growth has been ruled out
  withLocalDeclD `target nat fun target =>
  withLocalDeclD `other nat fun other => do
    -- Negative and positive `pm` queries at depth 64
    let m0Empty ← mkFreshExprMVarAt {} #[] nat
    let topNeg ← buildShallowAssignedDAG m0Empty 64
    assert! !(← findExprDependsOn topNeg (· == target.fvarId!) (fun _ => false))
    assert! (← findExprDependsOn topNeg (fun _ => false) (· == m0Empty.mvarId!))

    -- Positive `pf` query through unassigned `?m_0`'s local context at depth 64
    let m0InCtx ← mkFreshExprMVar nat
    let topCtx ← buildUnsharedWrapperAssignedDAG m0InCtx 64
    assert! (← dependsOn topCtx target.fvarId!)
    assert! (← dependsOn topCtx other.fvarId!)

    -- Positive `pf` query through assigned `?m_0 := target` at depth 64
    let m0Assigned ← mkFreshExprMVarAt {} #[] nat
    m0Assigned.mvarId!.assign target
    let topAssigned ← buildShallowAssignedDAG m0Assigned 64
    assert! (← dependsOn topAssigned target.fvarId!)
    assert! !(← dependsOn topAssigned other.fvarId!)

-- 2. Deep shared DAGs without expression metavariables (`depNoMVar` shallow and `PtrSet` paths)
run_meta do
  let nat := mkConst ``Nat
  let add := mkConst ``Nat.add
  let succ := mkConst ``Nat.succ
  withLocalDeclD `target nat fun target =>
  withLocalDeclD `other nat fun other => do
    -- Shallow (`approxDepth < 4`) positive and negative checks across Expr constructors
    let shallowNeg := mkApp2 add (mkApp succ other) (mkRawNatLit 1)
    let shallowPos := mkApp2 add (mkApp succ other) target
    assert! shallowNeg.approxDepth < 4
    assert! shallowPos.approxDepth < 4
    assert! !(← dependsOn shallowNeg target.fvarId!)
    assert! (← dependsOn shallowNeg other.fvarId!)
    assert! (← dependsOn shallowPos target.fvarId!)

    let binderPos := Lean.mkLet `z nat other (Lean.mkLambda `w .default nat (mkApp2 add (.bvar 0) target)) false
    let binderNeg := Lean.mkForall `w .default (mkApp succ other) (mkApp succ (.bvar 0))
    assert! (← dependsOn binderPos target.fvarId!)
    assert! !(← dependsOn binderNeg target.fvarId!)
    assert! (← dependsOn binderNeg other.fvarId!)

    -- Deep shared DAG of depth 64 without metavariables (`2^64` tree paths, 65 shared nodes)
    let mut dagOther := mkApp succ other
    let mut dagTarget := mkApp2 add other target
    for _ in [:64] do
      dagOther := mkApp2 add dagOther dagOther
      dagTarget := mkApp2 add dagTarget dagTarget
    assert! dagOther.approxDepth >= 4
    assert! !(← dependsOn dagOther target.fvarId!)
    assert! (← dependsOn dagOther other.fvarId!)
    assert! (← dependsOn dagTarget target.fvarId!)

-- 3. Alias chains, cyclic assignments, head-mvar beta reduction, delayed assignments, local decls
run_meta do
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero
  let succ := mkConst ``Nat.succ
  let add := mkConst ``Nat.add
  let fnTy ← mkArrow nat nat

  withLocalDeclD `target nat fun target =>
  withLocalDeclD `other nat fun other => do
    -- Bare mvar alias chain + diamond
    let base ← mkFreshExprMVarAt {} #[] nat
    let mut cur := base
    for _ in [:32] do
      let next ← mkFreshExprMVarAt {} #[] nat
      next.mvarId!.assign (mkMVar cur.mvarId!)
      cur := next
    let left ← mkFreshExprMVarAt {} #[] nat
    let right ← mkFreshExprMVarAt {} #[] nat
    left.mvarId!.assign cur
    right.mvarId!.assign cur
    let diamond := mkApp2 add left right
    assert! !(← dependsOn diamond target.fvarId!)
    assert! (← exprDependsOn' diamond base)

    -- Cyclic metavariable assignments must terminate without stack overflow
    let selfCyc ← mkFreshExprMVarAt {} #[] nat
    selfCyc.mvarId!.assign selfCyc
    assert! !(← dependsOn selfCyc target.fvarId!)

    let c1 ← mkFreshExprMVarAt {} #[] nat
    let c2 ← mkFreshExprMVarAt {} #[] nat
    c1.mvarId!.assign c2
    c2.mvarId!.assign c1
    assert! !(← dependsOn c1 target.fvarId!)

    let succCyc ← mkFreshExprMVarAt {} #[] nat
    succCyc.mvarId!.assign (mkApp succ succCyc)
    assert! !(← dependsOn succCyc target.fvarId!)

    let lamCycNeg ← mkFreshExprMVarAt {} #[] fnTy
    lamCycNeg.mvarId!.assign (Lean.mkLambda `n .default nat (mkApp lamCycNeg (mkApp lamCycNeg (.bvar 0))))
    assert! !(← dependsOn (mkApp lamCycNeg zero) target.fvarId!)

    let lamCycPos ← mkFreshExprMVarAt {} #[] fnTy
    lamCycPos.mvarId!.assign (Lean.mkLambda `n .default nat (mkApp lamCycPos target))
    assert! (← dependsOn (mkApp lamCycPos zero) target.fvarId!)

    -- Head-mvar beta reduction:
    -- (a) constant lambda drops unused argument `target`
    let constLam ← mkFreshExprMVarAt {} #[] fnTy
    constLam.mvarId!.assign (Lean.mkLambda `n .default nat zero)
    assert! !(← dependsOn (mkApp constLam target) target.fvarId!)

    -- (b) visiting unapplied `?idLam` first (records in `visitedMVars` as false) must NOT prevent
    -- subsequent applied `(?idLam target)` from beta-reducing to `target` and returning true
    let idLam ← mkFreshExprMVarAt {} #[] fnTy
    idLam.mvarId!.assign (Lean.mkLambda `n .default nat (.bvar 0))
    let pairTy ← mkArrow fnTy (← mkArrow nat nat)
    withLocalDeclD `combine pairTy fun combine => do
      let combined := mkApp2 combine idLam (mkApp idLam target)
      assert! (← dependsOn combined target.fvarId!)
      assert! !(← dependsOn (mkApp2 combine idLam (mkApp idLam other)) target.fvarId!)

      -- Delayed-assigned metavariable: unapplied visit first, then resolved applied visit
      let pending ← mkFreshExprMVar nat
      pending.mvarId!.assign other
      let delayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
      assignDelayedMVar delayed.mvarId! #[other] pending.mvarId!
      let delayedUseTarget := mkApp2 combine delayed (mkApp delayed target)
      let delayedUseOther := mkApp2 combine delayed (mkApp delayed other)
      assert! (← dependsOn delayedUseTarget target.fvarId!)
      assert! !(← dependsOn delayedUseOther target.fvarId!)

    -- Shared partial application prefix in `visitApp`
    let add3Ty ← mkArrow nat (← mkArrow nat (← mkArrow nat nat))
    withLocalDeclD `add3 add3Ty fun add3 => do
      let sharedPrefix := mkApp2 add3 (mkApp2 add other (mkApp succ other)) (mkApp succ other)
      let eNeg := mkApp2 add (mkApp sharedPrefix zero) (mkApp sharedPrefix other)
      let ePos := mkApp2 add (mkApp sharedPrefix zero) (mkApp sharedPrefix target)
      assert! !(← dependsOn eNeg target.fvarId!)
      assert! (← dependsOn ePos target.fvarId!)

    -- `findLocalDeclDependsOn` across non-mvar and mvar type/value combinations
    let mOther ← mkFreshExprMVarAt {} #[] nat
    mOther.mvarId!.assign other
    let mTarget ← mkFreshExprMVarAt {} #[] nat
    mTarget.mvarId!.assign target

    withLetDecl `ldNoMVar (mkApp succ other) (mkApp2 add other target) fun ld1 => do
      let decl1 ← ld1.fvarId!.getDecl
      assert! (← localDeclDependsOn decl1 target.fvarId! (generalizeNondepLet := true))
      let nondepDecl1 := match decl1 with
        | .ldecl idx id n t v _ k => LocalDecl.ldecl idx id n t v true k
        | d => d
      assert! !(← localDeclDependsOn nondepDecl1 target.fvarId! (generalizeNondepLet := true))
      assert! (← localDeclDependsOn nondepDecl1 target.fvarId! (generalizeNondepLet := false))

    withLetDecl `ldMVar (mkApp succ mOther) (mkApp2 add other mTarget) fun ld2 => do
      let decl2 ← ld2.fvarId!.getDecl
      assert! (← localDeclDependsOn decl2 target.fvarId! (generalizeNondepLet := false))
      assert! !(← findLocalDeclDependsOn decl2 (fun _ => false) (fun _ => true) (generalizeNondepLet := false))
