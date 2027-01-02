module
import Lean

/-!
Test that `instantiateMVars` and `instantiateLevelMVars` terminate when metavariable assignments
contain cycles (such as a goal applied to itself).
-/

/-- error: (kernel) declaration has metavariables -/
#guard_msgs (substring := true) in
example : True ∧ True := by
  constructor
  · trivial
  · apply ?right

/-- error: (kernel) declaration has metavariables -/
#guard_msgs (substring := true) in
example : (True → True) ∧ True := by
  constructor
  · intro h
    exact h
  · apply ?right

/-- error: (kernel) declaration has metavariables -/
#guard_msgs (substring := true) in
example : True ∧ (True → True) := by
  constructor
  · trivial
  · intro _
    apply ?right

/-- error: don't know how to synthesize placeholder -/
#guard_msgs (substring := true) in
example : True → True := by
  refine fun _ => ?a
  apply ?a

open Lean Meta in
run_meta do
  let nat := mkConst ``Nat
  let zero := mkConst ``Nat.zero

  -- Direct self-assignment (both shared and distinct mvar nodes)
  let x ← mkFreshExprMVar nat
  x.mvarId!.assign x
  assert! (← instantiateMVars x) == x
  assert! (← instantiateMVars (mkMVar x.mvarId!)) == x

  -- Mutual cycle
  let m1 ← mkFreshExprMVar nat
  let m2 ← mkFreshExprMVar nat
  m1.mvarId!.assign m2
  m2.mvarId!.assign m1
  let r1 ← instantiateMVars m1
  assert! r1.isMVar

  -- Repeated instantiation of a cyclic expression assignment must not grow the stored assignment
  let succX ← mkFreshExprMVar nat
  let succXVal := mkApp (mkConst ``Nat.succ) succX
  succX.mvarId!.assign succXVal
  for _ in [:10] do
    let r ← instantiateMVars (mkMVar succX.mvarId!)
    assert! r == succXVal
  assert! (← getExprMVarAssignment? succX.mvarId!) == some succXVal

  -- Cycle containing a resolvable sibling chain (queried via distinct mvar nodes):
  -- the cyclic expansion is not written back, while the independent sibling is normalized
  let cyc ← mkFreshExprMVar nat
  let sib1 ← mkFreshExprMVar nat
  let sib2 ← mkFreshExprMVar nat
  let cycVal := mkApp2 (mkConst ``Nat.add) sib1 cyc
  cyc.mvarId!.assign cycVal
  sib1.mvarId!.assign sib2
  sib2.mvarId!.assign zero
  let expectedCyc := mkApp2 (mkConst ``Nat.add) zero cyc
  for _ in [:10] do
    let rCyc ← instantiateMVars (mkMVar cyc.mvarId!)
    assert! rCyc == expectedCyc
  assert! (← getExprMVarAssignment? sib1.mvarId!) == some zero
  assert! (← getExprMVarAssignment? cyc.mvarId!) == some cycVal

  -- Dependent metavariable pointing into a branching cyclic lambda (`?f := fun n => ?f (?f n)`,
  -- `?x := Nat.add ?s (?f 0)`): repeated instantiation must not grow `?x`, while normalizing `?s`
  let fnTy ← mkArrow nat nat
  let depF ← mkFreshExprMVar fnTy
  let depFVal := Lean.mkLambda `n .default nat (mkApp depF (mkApp depF (.bvar 0)))
  depF.mvarId!.assign depFVal
  let depS1 ← mkFreshExprMVar nat
  let depS2 ← mkFreshExprMVar nat
  depS1.mvarId!.assign depS2
  depS2.mvarId!.assign zero
  let depX ← mkFreshExprMVar nat
  let depXVal := mkApp2 (mkConst ``Nat.add) depS1 (mkApp depF zero)
  depX.mvarId!.assign depXVal
  let expectedDepX := mkApp2 (mkConst ``Nat.add) zero (mkApp depF (mkApp depF zero))
  for _ in [:10] do
    assert! (← instantiateMVars depX) == expectedDepX
    assert! (← instantiateMVars (mkMVar depX.mvarId!)) == expectedDepX
    -- Also test when `depF` hits `m_cache` before `depX` is visited in the same pass
    -- (`visit_app_structural` visits arguments right-to-left)
    let pairRes ← instantiateMVars (mkApp2 (mkConst ``Nat.add) depX (mkApp depF zero))
    assert! pairRes == mkApp2 (mkConst ``Nat.add) expectedDepX (mkApp depF (mkApp depF zero))
  assert! (← getExprMVarAssignment? depS1.mvarId!) == some zero
  assert! (← getExprMVarAssignment? depX.mvarId!) == some depXVal

  -- Alternating queries on mutually recursive branching expression assignments
  let mutA ← mkFreshExprMVar nat
  let mutB ← mkFreshExprMVar nat
  let mutS1 ← mkFreshExprMVar nat
  let mutS2 ← mkFreshExprMVar nat
  mutS1.mvarId!.assign mutS2
  mutS2.mvarId!.assign zero
  let mutAVal := mkApp2 (mkConst ``Nat.add) mutS1 (mkApp2 (mkConst ``Nat.add) mutB mutA)
  let mutBVal := mkApp2 (mkConst ``Nat.add) mutA mutB
  mutA.mvarId!.assign mutAVal
  mutB.mvarId!.assign mutBVal
  for _ in [:10] do
    let _ ← instantiateMVars (mkMVar mutA.mvarId!)
    let _ ← instantiateMVars (mkMVar mutB.mvarId!)
  assert! (← getExprMVarAssignment? mutS1.mvarId!) == some zero
  assert! (← getExprMVarAssignment? mutA.mvarId!) == some mutAVal
  assert! (← getExprMVarAssignment? mutB.mvarId!) == some mutBVal

  -- Cycle in application head position
  let fn ← mkFreshExprMVar fnTy
  let fnVal := Lean.mkLambda `n .default nat (mkApp fn (mkApp (mkConst ``Nat.succ) (.bvar 0)))
  fn.mvarId!.assign fnVal
  for _ in [:10] do
    let rFn ← instantiateMVars (mkApp (mkMVar fn.mvarId!) zero)
    assert! rFn == mkApp fn (mkApp (mkConst ``Nat.succ) zero)
  assert! (← getExprMVarAssignment? fn.mvarId!) == some fnVal

  -- Deep acyclic chain (> 8) and deep cyclic chain (> 8)
  let mut chain := #[]
  for _ in [:20] do
    chain := chain.push (← mkFreshExprMVar nat)
  for i in [:19] do
    chain[i]!.mvarId!.assign chain[i + 1]!
  chain[19]!.mvarId!.assign zero
  assert! (← instantiateMVars chain[0]!) == zero

  let mut cycChain := #[]
  for _ in [:20] do
    cycChain := cycChain.push (← mkFreshExprMVar nat)
  for i in [:19] do
    cycChain[i]!.mvarId!.assign cycChain[i + 1]!
  cycChain[19]!.mvarId!.assign cycChain[0]!
  assert! (← instantiateMVars cycChain[0]!).isMVar

  -- Cycle through a delayed-assigned metavariable's pending metavariable
  withLocalDeclD `n nat fun nFVar => do
    let pending ← mkFreshExprMVar nat
    let delayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
    assignDelayedMVar delayed.mvarId! #[nFVar] pending.mvarId!
    pending.mvarId!.assign (mkApp delayed nFVar)
    let rDelayed ← instantiateMVars (mkApp delayed zero)
    assert! rDelayed.hasExprMVar

  -- Delayed-assigned metavariable whose pending assignment combines a resolvable delayed sibling
  -- and a cyclic direct dependency: the delayed sibling resolves in pass 2 while repeated calls
  -- do not grow the pending assignment
  withLocalDeclD `n nat fun nFVar => do
    let innerPending ← mkFreshExprMVar nat
    innerPending.mvarId!.assign nFVar
    let innerDelayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
    assignDelayedMVar innerDelayed.mvarId! #[nFVar] innerPending.mvarId!
    let outerPending ← mkFreshExprMVar nat
    outerPending.mvarId!.assign (mkApp2 (mkConst ``Nat.add) (mkApp innerDelayed zero) (mkApp depF zero))
    let outerDelayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
    assignDelayedMVar outerDelayed.mvarId! #[nFVar] outerPending.mvarId!
    let expectedPending := mkApp2 (mkConst ``Nat.add) zero (mkApp depF zero)
    for _ in [:10] do
      let r ← instantiateMVars (mkApp outerDelayed zero)
      assert! r == mkApp outerDelayed zero
    assert! (← getExprMVarAssignment? outerPending.mvarId!) == some expectedPending

  -- Direct cyclic assignment overriding a resolvable delayed assignment, nested inside an outer
  -- delayed metavariable's pending assignment so pass 2 runs and exercises both guards
  withLocalDeclD `n nat fun nFVar => do
    let pending ← mkFreshExprMVar nat
    pending.mvarId!.assign nFVar
    let delayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
    assignDelayedMVar delayed.mvarId! #[nFVar] pending.mvarId!
    delayed.mvarId!.assign delayed
    let outerPendingVal := mkApp delayed nFVar
    let outerPending ← mkFreshExprMVar nat
    outerPending.mvarId!.assign outerPendingVal
    let outerDelayed ← mkFreshExprMVarAt {} #[] fnTy .syntheticOpaque
    assignDelayedMVar outerDelayed.mvarId! #[nFVar] outerPending.mvarId!
    let outerApp := mkApp outerDelayed zero
    let rOverridden ← instantiateMVars outerApp
    assert! rOverridden == outerApp
    assert! (← getExprMVarAssignment? outerPending.mvarId!) == some outerPendingVal

  -- Level metavariable cycles (including repeated instantiation via distinct mvar nodes)
  let u ← mkFreshLevelMVar
  assignLevelMVar u.mvarId! u
  assert! (← instantiateLevelMVars u) == u
  assert! (← instantiateMVars (mkSort u)) == mkSort u

  let succU ← mkFreshLevelMVar
  let succUVal := Level.succ succU
  assignLevelMVar succU.mvarId! succUVal
  for _ in [:10] do
    let r ← instantiateLevelMVars (mkLevelMVar succU.mvarId!)
    assert! r == succUVal
  assert! (← getLevelMVarAssignment? succU.mvarId!) == some succUVal

  let v1 ← mkFreshLevelMVar
  let v2 ← mkFreshLevelMVar
  let w1 ← mkFreshLevelMVar
  let w2 ← mkFreshLevelMVar
  assignLevelMVar w1.mvarId! w2
  assignLevelMVar w2.mvarId! .zero
  let v1Val := Level.max w1 (Level.max v2 v1)
  let v2Val := Level.max v1 v2
  assignLevelMVar v1.mvarId! v1Val
  assignLevelMVar v2.mvarId! v2Val
  let sortDep ← mkFreshExprMVar (mkSort (.succ v1))
  let sortDepVal := mkSort v1
  sortDep.mvarId!.assign sortDepVal
  for _ in [:10] do
    let _ ← instantiateLevelMVars (mkLevelMVar v1.mvarId!)
    let _ ← instantiateLevelMVars (mkLevelMVar v2.mvarId!)
    let _ ← instantiateMVars (mkMVar sortDep.mvarId!)
  assert! (← getLevelMVarAssignment? w1.mvarId!) == some .zero
  assert! (← getLevelMVarAssignment? v1.mvarId!) == some v1Val
  assert! (← getLevelMVarAssignment? v2.mvarId!) == some v2Val
  assert! (← getExprMVarAssignment? sortDep.mvarId!) == some sortDepVal
