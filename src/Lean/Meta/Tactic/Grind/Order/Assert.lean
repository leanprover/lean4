/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Grind.Order.OrderM
import Init.Grind.Propagator
import Init.Grind.Order
import Lean.Meta.Tactic.Grind.PropagatorAttr
import Lean.Meta.Tactic.Grind.Order.Util
import Lean.Meta.Tactic.Grind.Order.Proof
namespace Lean.Meta.Grind.Order
/--
Returns a proof for `u + k ≤ v` (or `u ≤ v + k`) where `k` is the
shortest path between `u` and `v`.
-/
partial def mkProofForPath (u v : NodeId) : OrderM Expr := do
  if (← isPathViaZero u v) then
    let some z := (← getStruct).zero? | unreachable!
    return (← mkTrans (← go u z (← getProof u z)) (← go z v (← getProof z v)) v).proof
  else
    return (← go u v (← getProof u v)).proof
where
  /-- Given `p` for the path from `p.w` to `v`, returns the one for the path from `u` to `v` in the tables. -/
  go (u v : NodeId) (p : ProofInfo) : OrderM ProofInfo := do
    if u == p.w then
      return p
    else
      let p' ← getProof u p.w
      go u v (← mkTrans p' p v)

def getDist (u v : NodeId) : OrderM Weight := do
  let some k ← getDist? u v
    | throwError "internal `grind` error, order module failed to find path from{indentExpr (← getExpr u)}\nto{indentExpr (← getExpr v)}"
  return k

/--
Given a new edge edge `u --(kuv)--> v` justified by proof `huv` s.t.
it creates a negative cycle with the existing path `v --{kvu}-->* u`, i.e., `kuv + kvu < 0`,
this function closes the current goal by constructing a proof of `False`.
-/
def setUnsat (u v : NodeId) (kuv : Weight) (huv : Expr) (kvu : Weight) : OrderM Unit := do
  let hvu ← mkProofForPath v u
  let u ← getExpr u
  let v ← getExpr v
  let h ← mkUnsatProof u v kuv huv kvu hvu
  closeGoal h

/-- Sets the new shortest distance `k` between nodes `u` and `v`. -/
def setDist (u v : NodeId) (k : Weight) : OrderM Unit := do
  modifyStruct fun s => { s with
    targets := s.targets.modify u fun es => es.insert v k
    sources := s.sources.modify v fun es => es.insert u k
  }

def setProof (u v : NodeId) (p : ProofInfo) : OrderM Unit := do
  modifyStruct fun s => { s with
    proofs := s.proofs.modify u fun es => es.insert v p
  }

/-- Returns `true` if `k` is smaller than the distance between `u` and `v` stored in the tables. -/
def isShorter (u v : NodeId) (k : Weight) : OrderM Bool := do
  if let some k' ← getTableDist? u v then
    return k < k'
  else
    return true

/-- Adds `p` to the list of things to be propagated. -/
def pushToPropagate (p : ToPropagate) : OrderM Unit := do
  trace[grind.debug.order.propagate] "{← p.pp}"
  modifyStruct fun s => { s with propagate := p :: s.propagate }

public def propagateEqTrue (c : Cnstr NodeId) (e : Expr) (u v : NodeId) (k' : Weight) : OrderM Unit := do
  let k ← getDist u v
  let kuv ← mkProofForPath u v
  let u ← getExpr u
  let v ← getExpr v
  let mut h ← mkPropagateEqTrueProof u v k kuv k'
  if let some he := c.h? then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_true) e c.e he h
  if let some (e', he) := (← get').termMapInv.find? { expr := e } then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_true) e' e he h
    pushEqTrue e' h
  else
    pushEqTrue e h

public def propagateSelfEqTrue (c : Cnstr NodeId) (e : Expr) : OrderM Unit := do
  let u ← getExpr c.u
  assert! c.u == c.v
  let mut h ← mkPropagateSelfEqTrueProof u c.getWeight
  if let some he := c.h? then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_true) e c.e he h
  if let some (e', he) := (← get').termMapInv.find? { expr := e } then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_true) e' e he h
    pushEqTrue e' h
  else
    pushEqTrue e h

public def propagateEqFalse (c : Cnstr NodeId) (e : Expr) (u v : NodeId) (k' : Weight) : OrderM Unit := do
  let k ← getDist u v
  let kuv ← mkProofForPath u v
  let u ← getExpr u
  let v ← getExpr v
  let mut h ← mkPropagateEqFalseProof u v k kuv k'
  if let some he := c.h? then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_false) e c.e he h
  if let some (e', he) := (← get').termMapInv.find? { expr := e } then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_false) e' e he h
    pushEqFalse e' h
  else
    pushEqFalse e h

public def propagateSelfEqFalse (c : Cnstr NodeId) (e : Expr) : OrderM Unit := do
  let u ← getExpr c.u
  assert! c.u == c.v
  let mut h ← mkPropagateSelfEqFalseProof u c.getWeight
  if let some he := c.h? then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_false) e c.e he h
  if let some (e', he) := (← get').termMapInv.find? { expr := e } then
    h := mkApp4 (mkConst ``Grind.Order.eq_trans_false) e' e he h
    pushEqFalse e' h
  else
    pushEqFalse e h

/-- Propagates all pending constraints and equalities and resets to "to do" list. -/
def propagatePending : OrderM Unit := do
  let todo := (← getStruct).propagate
  modifyStruct fun s => { s with propagate := [] }
  for p in todo do
    match p with
    | .eqTrue c e u v k' => propagateEqTrue c e u v k'
    | .eqFalse c e u v k' => propagateEqFalse c e u v k'
    | .eq u v =>
      let ue ← getExpr u
      let ve ← getExpr v
      if (← alreadyInternalized ue <&&> alreadyInternalized ve) then
        unless (← isEqv ue ve) do
          let huv ← mkProofForPath u v
          let hvu ← mkProofForPath v u
          let h ← mkEqProofOfLeOfLe ue ve huv hvu
          pushEq ue ve h
      -- Checks whether `ue` and `ve` are auxiliary terms
      let some (ue', h₁) ← getOriginal? ue | continue
      let some (ve', h₂) ← getOriginal? ve | continue
      if (← alreadyInternalized ue' <&&> alreadyInternalized ve') then
      unless (← isEqv ue' ve') do
        let huv ← mkProofForPath u v
        let hvu ← mkProofForPath v u
        let h ← mkEqProofOfLeOfLe ue ve huv hvu
        /-
        We have
        - `h₁ : ↑ue' = ue`
        - `h₂ : ↑ve' = ve`
        - `h : ue = ve`
        **Note**: We currently only support `Nat` originals. Thus `↑a` is actually
        `NatCast.natCast a`. The lemma `nat_eq` is specialized to `Int`, so we
        only invoke it when the cast destination is `Int`. For other types (e.g.
        `Rat`), `pushEq ue ve h` above is sufficient and `grind` core can derive
        the `Nat` equality via `norm_cast`/cast injectivity if needed.
        -/
        if (← inferType ue) == Int.mkType then
          pushEq ue' ve' <| mkApp7 (mkConst ``Grind.Order.nat_eq) ue' ve' ue ve h₁ h₂ h
where
  /--
  If `e` is an auxiliary term used to represent some term `a`, returns
  `some (a, h)` s.t. `h : ↑a = e`
  -/
  getOriginal? (e : Expr) : GoalM (Option (Expr × Expr)) := do
    return (← get').termMapInv.find? { expr := e }

/--
Returns `true` if `e` is already `True` in the `grind` core.
Recall that `e` may be an auxiliary term created for a term `e'` (see `cnstrsMapInv`).
-/
def isAlreadyTrue (e : Expr) : OrderM Bool := do
  if let some (e', _) := (← get').termMapInv.find? { expr := e } then
    alreadyInternalized e' <&&> isEqTrue e'
  else
    alreadyInternalized e <&&> isEqTrue e

/--
Given `e` represented by constraint `c` (from `u` to `v`).
Checks whether `e = True` can be propagated using the path `u --(k)--> v`.
If it can, adds a new entry to propagation list.
-/
def checkEqTrue (u v : NodeId) (k : Weight) (c : Cnstr NodeId) (e : Expr) : OrderM Unit := do
  if (← isAlreadyTrue e) then return ()
  let k' := c.getWeight
  trace[grind.debug.order.check_eq_true] "{← getExpr u}, {← getExpr v}, {k}, {k'}, {← c.pp}"
  if k ≤ k' then
    pushToPropagate <| .eqTrue c e u v k'

/--
Returns `true` if `e` is already `False` in the `grind` core.
Recall that `e` may be an auxiliary term created for a term `e'` (see `cnstrsMapInv`).
-/
def isAlreadyFalse (e : Expr) : OrderM Bool := do
  if let some (e', _) := (← get').termMapInv.find? { expr := e } then
    alreadyInternalized e' <&&> isEqFalse e'
  else
    alreadyInternalized e <&&> isEqFalse e

/--
Given `e` represented by constraint `c` (from `v` to `u`).
Checks whether `e = False` can be propagated using the path `u --(k)--> v`.
If it can, adds a new entry to propagation list.
-/
def checkEqFalse (u v : NodeId) (k : Weight) (c : Cnstr NodeId) (e : Expr) : OrderM Unit := do
  if (← isAlreadyFalse e) then return ()
  let k' := c.getWeight
  trace[grind.debug.order.check_eq_false] "{← getExpr u}, {← getExpr v}, {k}, {k'} {← c.pp}"
  if (k + k').isNeg  then
    pushToPropagate <| .eqFalse c e u v k'

/--
Auxiliary function for implementing theory propagation.
Traverses the constraints `c` (representing an expression `e`) s.t.
`c.u = u` and `c.v = v`.
-/
@[inline] def forEachCnstrsOf (u v : NodeId) (f : Cnstr NodeId → Expr → OrderM Unit) : OrderM Unit := do
  if let some cs := (← getStruct).cnstrsOf.find? (u, v) then
    cs.forM fun (c, e) => f c e

/-- Adds `u = v` to the list of things to be propagated if core can represent this equality. -/
def checkEqCore (u v : NodeId) : OrderM Unit := do
  let ue ← getExpr u
  let ve ← getExpr v
  if (← alreadyInternalized ue <&&> alreadyInternalized ve) then
    if (← isEqv ue ve) then return ()
    pushToPropagate <| .eq u v
  else
    /-
    Check whether `ue` and `ve` are auxiliary terms.
    -/
    let some ue ← getOriginal? ue | return ()
    let some ve ← getOriginal? ve | return ()
    if (← alreadyInternalized ue <&&> alreadyInternalized ve) then
      if (← isEqv ue ve) then return ()
      pushToPropagate <| .eq u v
where
  getOriginal? (e : Expr) : GoalM (Option Expr) := do
    let some (a, _) := (← get').termMapInv.find? { expr := e } | return none
    return some a

/-- Equality propagation. -/
def checkEq (u v : NodeId) (k : Weight) : OrderM Unit := do
  if u == v then return ()
  if (← isPartialOrder) then
  if !k.isZero then return ()
  let some k' ← getDist? v u | return ()
  if !k'.isZero then return ()
  checkEqCore u v

/-- Finds constrains and equalities to be propagated. -/
def checkToPropagate (u v : NodeId) (k : Weight) : OrderM Unit := do
  forEachCnstrsOf u v fun c e => checkEqTrue u v k c e
  forEachCnstrsOf v u fun c e => checkEqFalse u v k c e
  checkEq u v k

/--
If `u = k` for some numeral `k`, i.e., the paths from `u` to `zero?` and from `zero?` to `u`
have weights `k` and `-k`, propagates `u = v` for every node `v` such that `v = k`.
-/
def checkFixed (u z : NodeId) : OrderM Unit := do
  unless (← isPartialOrder) do return ()
  let some k₁ ← getTableDist? u z | return ()
  let some k₂ ← getTableDist? z u | return ()
  unless (k₁ + k₂).isZero do return ()
  let vs := (← getStruct).fixed.find? k₁.k |>.getD []
  vs.forM (checkEqCore u ·)
  modifyStruct fun s => { s with fixed := s.fixed.insert k₁.k (u :: vs) }

/--
Given a new distance `k` between `u` and `v` in the tables where one of them is `zero?`,
finds the constraints and equalities to be propagated using the paths through `zero?`.
Recall that these paths are not stored in the tables.
-/
def checkToPropagateViaZero (u v : NodeId) (k : Weight) : OrderM Unit := do
  let s ← getStruct
  let some z := s.zero? | return ()
  if u == v then return ()
  if v == z then
    for w in s.cnstrPeers[u]! do
      if w != z then
        if let some k₂ ← getTableDist? z w then
          checkToPropagate u w (k + k₂)
    checkFixed u z
  else if u == z then
    for w in s.cnstrPeers[v]! do
      if w != z then
        if let some k₁ ← getTableDist? w z then
          checkToPropagate w v (k₁ + k)
    checkFixed v z

/--
If `isShorter u v k`, updates the shortest distance between `u` and `v`.
`w` is a node in the path from `u` to `v` such that `(← getProof? w v)` is `some`
-/
def updateIfShorter (u v : NodeId) (k : Weight) (w : NodeId) : OrderM Unit := do
  if (← isShorter u v k) then
    setDist u v k
    setProof u v (← getProof w v)
    checkToPropagate u v k
    checkToPropagateViaZero u v k

/--
Adds an edge `u --(k) --> v` justified by the proof term `p`, and then
if no negative cycle was created, updates the shortest distance of affected
node pairs.
-/
public def addEdge (u : NodeId) (v : NodeId) (k : Weight) (h : Expr) : OrderM Unit := do
  if (← isInconsistent) then return ()
  if u == v then
    if k.isNeg then
      closeGoal (← mkSelfUnsatProof (← getExpr u) k h)
    return ()
  trace[grind.debug.order.add_edge] "{← getExpr u}, {← getExpr v}, {k}"
  if let some k' ← getDist? v u then
    if (k + k').isNeg then
      setUnsat u v k h k'
      return ()
  if (← isShorter u v k) then
    setDist u v k
    setProof u v { w := u, k, proof := h }
    checkToPropagate u v k
    checkToPropagateViaZero u v k
    update
    propagatePending
where
  /-
  **Note**: If the new edge shortens the path from `i` to `j`, then it also shortens the path from `i`
  to `v` and the path from `u` to `j`. Thus, we only combine the sources of `u` and the targets of `v`
  whose distance improves, instead of all of them. For example, if the nodes `0, ..., n` are the
  numerals of an ordered ring, adding each numeral is linear instead of quadratic.

  **Note**: The tables only contain paths that do not have `zero?` as an intermediate node.
  Thus, we do not extend the new edge with the targets of `v` if `v` is `zero?`, nor with the
  sources of `u` if `u` is `zero?`.
  -/
  update : OrderM Unit := do
    let zero? := (← getStruct).zero?
    let mut ts := #[]
    unless zero? == some v do
      for (j, k₂) in (← getStruct).targets[v]! do
        if (← isShorter u j (k+k₂)) then ts := ts.push (j, k₂)
    let mut ss := #[]
    unless zero? == some u do
      for (i, k₁) in (← getStruct).sources[u]! do
        if (← isShorter i v (k₁+k)) then ss := ss.push (i, k₁)
    for (j, k₂) in ts do
      /- Check whether new path: `u -(k)-> v -(k₂)-> j` is shorter -/
      updateIfShorter u j (k+k₂) v
    for (i, k₁) in ss do
      /- Check whether new path: `i -(k₁)-> u -(k)-> v` is shorter -/
      updateIfShorter i v (k₁+k) u
      for (j, k₂) in ts do
        /- Check whether new path: `i -(k₁)-> u -(k)-> v -(k₂) -> j` is shorter -/
        updateIfShorter i j (k₁+k+k₂) v

/--
Asserts constraint `c` associated with `e` where `he : e = True`.
-/
def assertIneqTrue (c : Cnstr NodeId) (e : Expr) (he : Expr) : OrderM Unit := do
  trace[grind.order.assert] "{← c.pp}"
  let h ←  if let some h := c.h? then
    pure <| mkApp4 (mkConst ``Grind.Order.eq_mp) e c.e h (mkOfEqTrueCore e he)
  else
    pure <| mkOfEqTrueCore e he
  let k : Weight := { k := c.k, strict := c.kind matches .lt }
  addEdge c.u c.v k h

/--
Asserts constraint `c` associated with `e` where `he : e = False`.
-/
def assertIneqFalse (c : Cnstr NodeId) (e : Expr) (he : Expr) : OrderM Unit := do
  unless (← isLinearPreorder) do return ()
  trace[grind.order.assert] "¬ {← c.pp}"
  let h ←  if let some h := c.h? then
    pure <| mkApp4 (mkConst ``Grind.Order.eq_mp_not) e c.e h (mkOfEqFalseCore e he)
  else
    pure <| mkOfEqFalseCore e he
  if (← isRing) then
    let declName := if c.kind matches .lt then
      ``Grind.Order.le_of_not_lt_k
    else
      ``Grind.Order.lt_of_not_le_k
    let h' ← mkLinearOrdRingPrefix declName
    let mut k' := -c.k
    let mut h := mkApp6 h' (← getExpr c.u) (← getExpr c.v) (toExpr c.k) (toExpr k') eagerReflBoolTrue h
    let mut strict := c.kind matches .le
    if (← isInt) && strict then
      h := mkApp6 (mkConst ``Grind.Order.int_lt) (← getExpr c.v) (← getExpr c.u) (toExpr k') (toExpr (k'-1)) eagerReflBoolTrue h
      k'     := k' - 1
      strict := !strict
    addEdge c.v c.u { k := k', strict } h
  else if c.kind matches .lt then
    let h' ← mkLeLtLinearPrefix ``Grind.Order.le_of_not_lt
    let h := mkApp3 h' (← getExpr c.u) (← getExpr c.v) h
    addEdge c.v c.u { strict := false } h
  else if (← hasLt) then
    let h' ← mkLeLtLinearPrefix ``Grind.Order.lt_of_not_le
    let h := mkApp3 h' (← getExpr c.u) (← getExpr c.v) h
    addEdge c.v c.u { strict := true } h
  else
    let h' ← mkLeLinearPrefix ``Grind.Order.le_of_not_le
    let h := mkApp3 h' (← getExpr c.u) (← getExpr c.v) h
    addEdge c.v c.u { strict := false } h

def getStructIdOf? (e : Expr) : GoalM (Option Nat) := do
  return (← get').exprToStructId.find? { expr := e }

def propagateIneq (e : Expr) : GoalM Unit := do
  if let some { e := e', h := he, .. } := (← get').termMap.find? { expr := e } then
    go e' (some he)
  else
    go e none
where
  go (e' : Expr) (he? : Option Expr) : GoalM Unit := do
    let some structId ← getStructIdOf? e' | return ()
    OrderM.run structId do
    let some c ← getCnstr? e' | return ()
    if (← isEqTrue e) then
      let mut h ← mkEqTrueProof e
      if let some he := he? then
        h := mkApp4 (mkConst ``Grind.Order.eq_trans_true') e e' he h
      assertIneqTrue c e' h
    else if (← isEqFalse e) then
      let mut h ← mkEqFalseProof e
      if let some he := he? then
        h := mkApp4 (mkConst ``Grind.Order.eq_trans_false') e e' he h
      assertIneqFalse c e' h

builtin_grind_propagator propagateLE ↓LE.le := propagateIneq
builtin_grind_propagator propagateLT ↓LT.lt := propagateIneq

public def processNewEq (a b : Expr) : GoalM Unit := do
  unless isSameExpr a b do
    let h ← mkEqProof a b
    if let some { e := a', h := h₁, α } ← getAuxTerm? a then
      let some { e := b', h := h₂, .. } ← getAuxTerm? b | return ()
      /-
      We have
      - `h  : a = b`
      - `h₁ : ↑a = a'`
      - `h₂ : ↑b = b'`
      where `a'` and `b'` are `NatCast.natCast α inst _` for some type `α`.
      -/
      if α == Int.mkType then
        let h := mkApp7 (mkConst ``Grind.Order.of_nat_eq) a b a' b' h₁ h₂ h
        go a' b' h
      else
        let u ← getDecLevel α
        let inst ← synthInstance (mkApp (mkConst ``NatCast [u]) α)
        let h := mkApp9 (mkConst ``Grind.Order.of_natCast_eq [u]) α inst a b a' b' h₁ h₂ h
        go a' b' h
    else
      go a b h
where
  getAuxTerm? (e : Expr) : GoalM (Option TermMapEntry) := do
    return (← get').termMap.find? { expr := e }

  go (a b h : Expr) : GoalM Unit := do
    let some id₁ ← getStructIdOf? a | return ()
    let some id₂ ← getStructIdOf? b | return ()
    unless id₁ == id₂ do return ()
    OrderM.run id₁ do
      trace[grind.order.assert] "{a} = {b}"
      let u ← getNodeId a
      let v ← getNodeId b
      if (← isRing) then
        let h₁ := mkApp3 (← mkOrdRingPrefix ``Grind.Order.le_of_eq_1_k) a b h
        let h₂ := mkApp3 (← mkOrdRingPrefix ``Grind.Order.le_of_eq_2_k) a b h
        addEdge u v {} h₁
        addEdge v u {} h₂
      else
        let h₁ := mkApp3 (← mkLePreorderPrefix ``Grind.Order.le_of_eq_1) a b h
        let h₂ := mkApp3 (← mkLePreorderPrefix ``Grind.Order.le_of_eq_2) a b h
        addEdge u v {} h₁
        addEdge v u {} h₂

end Lean.Meta.Grind.Order
