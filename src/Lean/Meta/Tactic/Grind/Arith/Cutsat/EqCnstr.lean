/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types
import Init.Data.Int.OfNat
import Lean.Meta.Tactic.Grind.Simp
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Proof
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Var
import Lean.Meta.Tactic.Grind.Arith.Cutsat.DvdCnstr
import Lean.Meta.Tactic.Grind.Arith.Cutsat.LeCnstr
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Nat
import Lean.Meta.Tactic.Grind.Arith.Cutsat.CommRing
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Norm
import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util
import Lean.Meta.Sym.Arith.EvalNum
import Lean.Meta.Sym.Arith.Classify
import Lean.Meta.NatInstTesters
import Init.Omega
public section
namespace Lean.Meta.Grind.Arith.Cutsat

private def _root_.Int.Internal.Linear.Poly.substVar (p : Poly) : GoalM (Option (Var × EqCnstr × Poly)) := do
  let some (a, x, c) ← p.findVarToSubst | return none
  let b := c.p.coeff x
  let p' := p.mul (-b) |>.combine (c.p.mul a)
  trace[grind.debug.lia.subst] "{← p.pp}, {a}, {← getVar x}, {← c.pp}, {b}, {← p'.pp}"
  return some (x, c, p')

def EqCnstr.norm (c : EqCnstr) : EqCnstr :=
  if c.p.isSorted then
    c
  else
    { p := c.p.norm, h := .norm c }

def DiseqCnstr.norm (c : DiseqCnstr) : DiseqCnstr :=
  if c.p.isSorted then
    c
  else
    { p := c.p.norm, h := .norm c }

/--
Given an equation `c₁` containing the monomial `a*x`, and a disequality constraint `c₂`
containing the monomial `b*x`, eliminate `x` by applying substitution.
-/
def DiseqCnstr.applyEq (a : Int) (x : Var) (c₁ : EqCnstr) (b : Int) (c₂ : DiseqCnstr) : GoalM DiseqCnstr := do
  let p := c₁.p
  let q := c₂.p
  let p := p.mul b |>.combine (q.mul (-a))
  trace[grind.debug.lia.subst] "{← getVar x}, {← c₁.pp}, {← c₂.pp}"
  return { p, h := .subst x c₁ c₂ }

partial def DiseqCnstr.applySubsts (c : DiseqCnstr) : GoalM DiseqCnstr := withIncRecDepth do
  let some (x, c₁, p) ← c.p.substVar | return c
  trace[grind.debug.lia.subst] "{← getVar x}, {← c.pp}, {← c₁.pp}"
  applySubsts { p, h := .subst x c₁ c }

/--
Given a disequality `c`, tries to find an inequality to be refined using
`p ≤ 0 → p ≠ 0 → p + 1 ≤ 0`
-/
private def DiseqCnstr.findLe (c : DiseqCnstr) : GoalM Bool := do
  let .add _ x _ := c.p | c.throwUnexpected
  let s ← get'
  let go (atLower : Bool) : GoalM Bool := do
    let cs' := if atLower then s.lowers[x]! else s.uppers[x]!
    for c' in cs' do
      if c.p == c'.p || c.p.isNegEq c'.p then
        c'.erase
        { p := c'.p.addConst 1, h := .ofLeDiseq c' c : LeCnstr }.assert
        return true
    return false
  go true <||> go false

def DiseqCnstr.assert (c : DiseqCnstr) : GoalM Unit := do
  if (← inconsistent) then return ()
  trace[grind.lia.assert] "{← c.pp}"
  let c ← c.norm.applySubsts
  if c.p.isUnsatDiseq then
    trace[grind.lia.assert.unsat] "{← c.pp}"
    setInconsistent (.diseq c)
    return ()
  if c.isTrivial then
    trace[grind.lia.assert.trivial] "{← c.pp}"
    return ()
  let k := c.p.gcdCoeffs c.p.getConst
  let c := if k == 1 then
    c
  else
    { p := c.p.div k, h := .divCoeffs c }
  if (← c.findLe) then
    return ()
  let .add _ x _ := c.p | c.throwUnexpected
  let c ← c.markStored
  c.p.updateOccs
  trace[grind.lia.assert.store] "{← c.pp}"
  modify' fun s => { s with diseqs := s.diseqs.modify x (·.push c) }
  if (← c.satisfied) == .false then
    resetAssignmentFrom x

/--
Selects the variable in the given linear polynomial whose coefficient has the smallest absolute value.
-/
def _root_.Int.Internal.Linear.Poly.pickVarToElim? (p : Poly) : Option (Int × Var) :=
  match p with
  | .num _ => none
  | .add k x p => go k x p
where
  go (k : Int) (x : Var) (p : Poly) : Int × Var :=
    if k == 1 || k == -1 then
      (k, x)
    else match p with
      | .num _ => (k, x)
      | .add k' x' p =>
        if k'.natAbs < k.natAbs then
          go k' x' p
        else
          go k x p

partial def EqCnstr.applySubsts (c : EqCnstr) : GoalM EqCnstr := withIncRecDepth do
  let some (x, c₁, p) ← c.p.substVar | return c
  trace[grind.debug.lia.subst] "{← getVar x}, {← c.pp}, {← c₁.pp}"
  applySubsts { p, h := .subst x c₁ c : EqCnstr }

private def updateDvdCnstr (a : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  let some c' := (← get').dvds[y]! | return ()
  let b := c'.p.coeff x
  if b == 0 then return ()
  modify' fun s => { s with dvds := s.dvds.set y none }
  let c' ← c'.applyEq a x c b
  c'.assert

private def splitLeCnstrs (x : Var) (cs : PArray LeCnstr) : PArray LeCnstr × Array (Int × LeCnstr) :=
  split cs fun c => c.p.coeff x

/--
Given an equation `c₁` containing `a*x`, eliminate `x` from the inequalities in `todo`.
`todo` contains pairs of the form `(b, c₂)` where `b` is the coefficient of `x` in `c₂`.
-/
private def updateLeCnstrs (a : Int) (x : Var) (c₁ : EqCnstr) (todo : Array (Int × LeCnstr)) : GoalM Unit := do
  for (b, c₂) in todo do
    let c₂ ← c₂.applyEq a x c₁ b
    c₂.assert
    if (← inconsistent) then return ()

/--
Given an equation `c₁` containing `a*x`, eliminate `x` from lower bound inequalities of `y`.
-/
private def updateLowers (a : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  if (← inconsistent) then return ()
  let (lowers', todo) := splitLeCnstrs x (← get').lowers[y]!
  modify' fun s => { s with lowers := s.lowers.set y lowers' }
  updateLeCnstrs a x c todo

/--
Given an equation `c₁` containing `a*x`, eliminate `x` from upper bound inequalities of `y`.
-/
private def updateUppers (a : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  if (← inconsistent) then return ()
  let (uppers', todo) := splitLeCnstrs x (← get').uppers[y]!
  modify' fun s => { s with uppers := s.uppers.set y uppers' }
  updateLeCnstrs a x c todo

private def splitDiseqs (x : Var) (cs : PArray DiseqCnstr) : PArray DiseqCnstr × Array (Int × DiseqCnstr) :=
  split cs fun c => c.p.coeff x

private def updateDiseqs (a : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  if (← inconsistent) then return ()
  let (diseqs', todo) := splitDiseqs x (← get').diseqs[y]!
  modify' fun s => { s with diseqs := s.diseqs.set y diseqs' }
  for (b, c₂) in todo do
    let c₂ ← c₂.applyEq a x c b
    c₂.assert
    if (← inconsistent) then return ()

/-- Returns `some k` if the given variable has been eliminate with equality `y = k` -/
private def isVarEqConst? (y : Var) : GoalM (Option (Int × EqCnstr)) := do
  let some c := (← get').elimEqs[y]! | return none
  let .add k₁ _ (.num k₂) := c.p | return none
  if k₂ % k₁ != 0 then return none
  return some (- k₂/k₁, c)

/-- Returns `some k` if `e` is represented by a variable `y` that has been eliminate with equality `y = k` -/
private def isExprEqConst? (e : Expr) : GoalM (Option (Int × EqCnstr)) := do
  let some x := (← get').varMap.find? { expr := e } | return none
  isVarEqConst? x

structure PropagateMul.State where
  a? : Option Expr := none
  k  : Int := 1
  cs : Array (Expr × Int × EqCnstr) := #[]
  n  : Nat := 0 -- num unknowns

private partial def propagateNonlinearMul (x : Var) : GoalM Bool := do
  let e ← getVar x
  let (_, { a?, k, cs, n }) ← go e |>.run {}
  if k == 0 || n == 0 then
    let c := { p := .add 1 x (.num (-k)), h := .mul none cs : EqCnstr }
    c.assert
    return true
  else if n > 1 then
    return false
  else
    let some a := a? | unreachable!
    -- x = k*a
    let y ← mkVar a
    let c := { p := .add 1 x (.add (-k) y (.num 0)), h := .mul a? cs : EqCnstr }
    c.assert
    return true
where
  goVar (e : Expr) : StateT PropagateMul.State GoalM Unit := do
    if let some (k', c) ← isExprEqConst? e then
      modify fun { a?, k, cs, n } => { a?, k := k*k', cs := cs.push (e, k', c), n }
    else if (← get).n == 0 then
      modify fun { k, cs, .. } => { a? := some e, k, cs, n := 1 }
    else
      modify fun { k, cs, a?, n } => { a?, k, cs, n := n + 1 }

  go (e : Expr) : StateT PropagateMul.State GoalM Unit := do
    let_expr HMul.hMul _ _ _ i a b := e | goVar e
    if (← Structural.isInstHMulInt i) then
      go a; go b
    else
      goVar e

private def propagateNonlinearDiv (x : Var) : GoalM Bool := do
  let e ← getVar x
  let_expr HDiv.hDiv _ _ _ i a b := e | return false
  unless (← Structural.isInstHDivInt i) do return false
  let some (k, c) ← isExprEqConst? b | return false
  let c' ← if let some a ← getIntValue? a then
    pure { p := .add 1 x (.num (-(a/k))), h := .div k none c : EqCnstr }
  else
    let div' ← shareCommon (mkIntDiv a (mkIntLit k))
    internalize div' (← getGeneration e)
    let y ← mkVar div'
    pure { p := .add 1 x (.add (-1) y (.num 0)), h := .div k (some y) c : EqCnstr }
  c'.assert
  return true

private def propagateNonlinearMod (x : Var) : GoalM Bool := do
  let e ← getVar x
  let_expr HMod.hMod _ _ _ i a b := e | return false
  unless (← Structural.isInstHModInt i) do return false
  let some (k, c) ← isExprEqConst? b | return false
  let c' ← if let some a ← getIntValue? a then
    pure { p := .add 1 x (.num (-(a%k))), h := .mod k none c : EqCnstr }
  else
    let mod' ← shareCommon (mkIntMod a (mkIntLit k))
    internalize mod' (← getGeneration e)
    let y ← mkVar mod'
    pure { p := .add 1 x (.add (-1) y (.num 0)), h := .mod k (some y) c : EqCnstr }
  c'.assert
  return true

private def propagateNonlinearPow (x : Var) : GoalM Bool := do
  let e ← getVar x
  let_expr HPow.hPow _ _ _ i a b := e | return false
  unless (← Structural.isInstHPowInt i) do return false
  let (ka, ca?) ← if let some ka ← getIntValue? a then
    pure (ka, none)
  else if let some (ka, ca) ← isExprEqConst? a then
    pure (ka, some ca)
  else
    return false
  let (kb, cb?) ← if let some kb ← getNatValue? b then
    pure (kb, none)
  else
    let (b', _) ← mkNatVar b
    if let some (kb, cb) ← isExprEqConst? b' then
      pure (kb.toNat, some cb)
    else
      return false
  if (← Sym.Arith.checkExp kb |>.run).isNone then return false
  let c' ← pure { p := .add 1 x (.num (-(ka^kb))), h := .pow ka ca? kb cb? : EqCnstr }
  c'.assert
  return true

set_option compiler.exportBorrowAnnotation true in
@[export lean_cutsat_propagate_nonlinear]
def propagateNonlinearTermImpl (y : Var) (x : Var) : GoalM Bool := do
  unless (← isVarEqConst? y).isSome do return false
  match_expr (← getVar x) with
  | HMul.hMul _ _ _ _ _ _ => propagateNonlinearMul x
  | HDiv.hDiv _ _ _ _ _ _ => propagateNonlinearDiv x
  | HMod.hMod _ _ _ _ _ _ => propagateNonlinearMod x
  | HPow.hPow _ _ _ _ _ _ => propagateNonlinearPow x
  | _ => return false

def propagateNonlinearTerms (y : Var) : GoalM Unit := do
  let some occs := (← get').nonlinearOccs.find? y | return ()
  let occs ← occs.filterM fun x => return !(← propagateNonlinearTermImpl y x)
  modify' fun s => { s with nonlinearOccs := s.nonlinearOccs.insert y occs }

private def updateElimEqs (a : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  if (← inconsistent) then return ()
  assert! x != y
  let some c₂ := (← get').elimEqs[y]! | return ()
  let b := c₂.p.coeff x
  if b == 0 then return ()
  let c₂ ← { p := c₂.p.mul a |>.combine (c.p.mul (-b)), h := .subst x c₂ c : EqCnstr }.markStored
  trace[grind.debug.lia.elimEq] "updated: {← getVar y}, {← c₂.pp}"
  modify' fun s => { s with elimEqs := s.elimEqs.set y (some c₂) }
  propagateNonlinearTerms y

private def updateOccsAt (k : Int) (x : Var) (c : EqCnstr) (y : Var) : GoalM Unit := do
  updateDvdCnstr k x c y
  updateLowers k x c y
  updateUppers k x c y
  updateDiseqs k x c y

private def updateOccs (k : Int) (x : Var) (c : EqCnstr) : GoalM Unit := do
  let ys := (← get').occurs[x]!
  modify' fun s => { s with occurs := s.occurs.set x {} }
  updateOccsAt k x c x
  for y in ys do
    updateOccsAt k x c y
    updateElimEqs k x c y

/--
Similar to `updateOccs`, but does not assume first variable is `p`s "owner".
Recall that when eliminating equalities we do not necessarily eliminate the
maximal variable, but the one with unit coefficient.
Remark: we keep occurrences for equations in `elimEqs` because we want to maintain them
in solved form. Consider the following scenario:
1- Asserted `a + 2*b + 1 = 0`, and eliminated `a`
2- Asserted `b + 1 = 0`, and eliminated `b`.

At step 2, we want to substitute `b` at `a + 2*b + 1` to ensure `cutsat` knows
`a` is forced to be equal to a constant value. This is relevant for linearizing
nonlinear terms.

Remark: `x` is the variable that was eliminated using `p`.
-/
partial def _root_.Int.Internal.Linear.Poly.updateOccsForElimEq (p : Poly) (x : Var) : GoalM Unit := do
  let rec go (p : Poly) : GoalM Unit := do
    let .add _ y p := p | return ()
    unless x == y do addOcc y x
    go p
  go p

/-- Eliminates `x` using `c`, where `k` is the coefficient of `x` in `c.p` and `|k| = 1`. -/
private def EqCnstr.elimVar (c : EqCnstr) (k : Int) (x : Var) : GoalM Unit := do
  let c ← c.markStored
  trace[grind.debug.lia.subst] ">> {← getVar x}, {← c.pp}"
  trace[grind.lia.assert.store] "{← c.pp}"
  trace[grind.debug.lia.elimEq] "{← getVar x}, {← c.pp}"
  if (← c.satisfied) == .false then
    resetAssignmentFrom x
  modify' fun s => { s with
    elimEqs := s.elimEqs.set x (some c)
    elimStack := x :: s.elimStack
  }
  updateOccs k x c
  c.p.updateOccsForElimEq x
  if (← inconsistent) then return ()
  propagateNonlinearTerms x

private def _root_.Int.Internal.Linear.Poly.toLinearExpr : Poly → Int.Internal.Linear.Expr
  | .num k => .num k
  | .add k x p => .add (.mulL k (.var x)) (toLinearExpr p)

/-- Builds the term denoted by `e`, mirroring `Int.Internal.Linear.Expr.denote`. -/
private def denoteLinearExpr : Int.Internal.Linear.Expr → GoalM Expr
  | .num k => return toExpr k
  | .var x => getVar x
  | .add a b => return mkIntAdd (← denoteLinearExpr a) (← denoteLinearExpr b)
  | .mulL k a => return mkIntMul (toExpr k) (← denoteLinearExpr a)
  | e => throwError "`grind` internal error, unexpected linear expression {repr e}"

/--
Eliminates `x`, whose coefficient `k` in `c.p` is the smallest in absolute value and not a unit,
as in the Omega test. Let `m := |k| + 1` and `p̄` be `c.p` with its coefficients reduced modulo `m`
using balanced residues. Since `c.p = 0`, `m ∣ p̄`, and the coefficient of `x` in `p̄` is `∓1`.
The term `t := p̄ / m` is a new variable `σ` with `p̄ - m*σ = 0`, which eliminates `x` exactly.
`c` is then reasserted with `x` substituted; its coefficients shrink by a factor of about `2/3` per
round, so a unit coefficient appears after logarithmically many rounds. This keeps the coefficients
of all other constraints small, whereas eliminating `x` by the scaled solved form `k*x = ...`
multiplies them by `k`.
-/
private def EqCnstr.elimNonUnit (c : EqCnstr) (k : Int) (x : Var) : GoalM Unit := do
  let m : Int := k.natAbs + 1
  let dvd : DvdCnstr := { d := m, p := c.p.bmodCoeffs m.natAbs, h := .bmodCoeffs { d := m, p := c.p, h := .ofEqZero c } 1 }
  let e := dvd.p.toLinearExpr
  let a ← shareCommon (← denoteLinearExpr e)
  let t ← shareCommon (mkIntDiv a (toExpr m))
  -- `t` must be internalized in the core, but `expandDivMod` facts would be redundant with `c'`.
  modify' fun s => { s with divMod := s.divMod.insert (a, m) }
  internalize t (← getGeneration (← getVar x))
  let σ ← mkVar t
  /-
  `σ` may not be fresh: it may have been created in a backtracked case and renumbered by
  `reorderVars`. Thus, it is not necessarily the maximal variable.
  -/
  let c' : EqCnstr := { p := dvd.p.insert (-m) σ, h := .ofDvdDiv dvd e σ t }
  trace[grind.debug.lia.elimEq] "omega step for {← getVar x}: {← c'.pp}"
  c'.elimVar (c'.p.coeff x) x
  if (← inconsistent) then return ()
  c.assert

set_option compiler.exportBorrowAnnotation true in
@[export lean_grind_cutsat_assert_eq]
def EqCnstr.assertImpl (c : EqCnstr) : GoalM Unit := withIncRecDepth do
  if (← inconsistent) then return ()
  trace[grind.lia.assert] "{← c.pp}"
  let c ← c.norm.applySubsts
  if c.p.isUnsatEq then
    trace[grind.lia.assert.unsat] "{← c.pp}"
    setInconsistent (.eq c)
    return ()
  if c.isTrivial then
    trace[grind.lia.assert.trivial] "{← c.pp}"
    return ()
  let k := c.p.gcdCoeffs'
  if c.p.getConst % k > 0 then
    setInconsistent (.eq c)
    return ()
  let c := if k == 1 then
    c
  else
    { p := c.p.div k, h := .divCoeffs c }
  let some (k, x) := c.p.pickVarToElim? | c.throwUnexpected
  if k.natAbs == 1 then
    c.elimVar k x
  else
    c.elimNonUnit k x

private def exprAsPoly (a : Expr) : GoalM Poly := do
  if let some k ← getIntValue? a then
    return .num k
  else if (← hasVar a) then
    return .add 1 (← mkVar a) (.num 0)
  else
    throwError "internal `grind` error, expression is not relevant to cutsat{indentExpr a}"

/-- Asserts a constraint coming from the core. -/
private def EqCnstr.assertCore (c : EqCnstr) : GoalM Unit := do
  if let some (re, rp, p) ← c.p.normCommRing? then
    let c := { p, h := .commRingNorm c re rp : EqCnstr}
    c.assert
  else
    c.assert

private def processNewIntEq (a b : Expr) : GoalM Unit := do
  let p₁ ← exprAsPoly a
  let p₂ ← exprAsPoly b
  -- Remark: we don't need to use the comm ring normalizer here because `p` is always linear.
  let p := p₁.combine (p₂.mul (-1))
  let c := { p, h := .core a b p₁ p₂ : EqCnstr }
  c.assertCore

/--
Similar to `natToInt`, but checks first whether the term has already been internalized.
-/
private def natToIntExt (a : Expr) : GoalM (Expr × Expr) := do
  if let some p := (← get').natToIntMap.find? { expr := a } then
    return p
  natToInt a

private def processNewNatEq (a b : Expr) : GoalM Unit := do
  let gen := max (← getGeneration a) (← getGeneration b)
  let (a', h₁) ← natToIntExt a
  let (b', h₂) ← natToIntExt b
  let thm := mkApp6 (mkConst ``Nat.ToInt.of_eq) a b a' b' h₁ h₂
  let lhs ← toLinearExpr a' gen
  let rhs ← toLinearExpr b' gen
  let p := lhs.sub rhs |>.norm
  let c := { p, h := .coreToInt a b thm lhs rhs : EqCnstr }
  c.assertCore

def processNewEq (a b : Expr) : GoalM Unit := do
  unless (← getConfig).lia do return ()
  if (← isNatTerm a <&&> isNatTerm b) then
    processNewNatEq a b
  else if (← isIntTerm a <&&> isIntTerm b) then
    processNewIntEq a b

private def processNewIntDiseq (a b : Expr) : GoalM Unit := do
  -- Remark: we don't need to use comm ring to normalize these polynomials because they are
  -- always linear.
  let p₁ ← exprAsPoly a
  let c ← if let some 0 ← getIntValue? b then
    pure { p := p₁, h := .core0 a b : DiseqCnstr }
  else
    let p₂ ← exprAsPoly b
    let p := p₁.combine (p₂.mul (-1))
    pure {p, h := .core a b p₁ p₂ : DiseqCnstr }
  c.assert

/-- Asserts a constraint coming from the core. -/
private def DiseqCnstr.assertCore (c : DiseqCnstr) : GoalM Unit := do
  if let some (re, rp, p) ← c.p.normCommRing? then
    let c := { p, h := .commRingNorm c re rp : DiseqCnstr }
    c.assert
  else
    c.assert

private def processNewNatDiseq (a b : Expr) : GoalM Unit := do
  let gen := max (← getGeneration a) (← getGeneration b)
  let (a', h₁) ← natToIntExt a
  let (b', h₂) ← natToIntExt b
  let thm := mkApp6 (mkConst ``Nat.ToInt.of_diseq) a b a' b' h₁ h₂
  let lhs ← toLinearExpr a' gen
  let rhs ← toLinearExpr b' gen
  let p := lhs.sub rhs |>.norm
  let c := { p, h := .coreToInt a b thm lhs rhs : DiseqCnstr }
  c.assertCore
  return ()

def processNewDiseq (a b : Expr) : GoalM Unit := do
  unless (← getConfig).lia do return ()
  if (← isNatTerm a <&&> isNatTerm b) then
    processNewNatDiseq a b
  else if (← isIntTerm a <&&> isIntTerm b) then
    processNewIntDiseq a b

/-- Different kinds of terms internalized by this module. -/
private inductive SupportedTermKind where
  -- TODO: hardcoded embedding support: kinds for the embedding accessors
  -- (`Fin.val`, `BitVec.toNat`, `BitVec.toInt`, `UInt??.toBitVec`, ...) and `Fin.mk`.
  | add | mul | num | div | mod | sub | pow | natAbs | toNat | natCast | neg | finVal | finMk
  deriving BEq, Repr

private def getKindAndType? (e : Expr) : GrindM (Option (SupportedTermKind × Expr)) :=
  match_expr e with
  | HAdd.hAdd α β γ _ _ _ => return Sym.Arith.homoType? α β γ |>.map (.add, ·)
  | HSub.hSub α β γ _ _ _ => return Sym.Arith.homoType? α β γ |>.map (.sub, ·)
  | HMul.hMul α β γ _ _ _ => return Sym.Arith.homoType? α β γ |>.map (.mul, ·)
  | HDiv.hDiv α β γ _ _ _ => return Sym.Arith.homoType? α β γ |>.map (.div, ·)
  | HMod.hMod α β γ _ _ _ => return Sym.Arith.homoType? α β γ |>.map (.mod, ·)
  | HPow.hPow α _ γ _ _ _ => return Sym.Arith.homoType? α α γ |>.map (.pow, ·)
  | OfNat.ofNat α _ _     => return some (.num, α)
  | Neg.neg α _ a =>
    let_expr OfNat.ofNat _ _ _ := a | return some (.neg, α)
    return some (.num, α)
  | Int.natAbs _ => return some (.natAbs, Nat.mkType)
  | Int.toNat _ => return some (.toNat, Nat.mkType)
  | NatCast.natCast α _ _ => return some (.natCast, α)
  | Fin.val _ _ => return some (.finVal, Nat.mkType)
  | Fin.mk n _ _ => return some (.finMk, mkApp (mkConst ``Fin) n)
  | Fin.succ n _ => return some (.finMk, mkApp (mkConst ``Fin) (mkNatAdd n (mkNatLit 1)))
  | _ => return none

private def isForbiddenParent (parent? : Option Expr) (k : SupportedTermKind) : Bool := Id.run do
  let some parent := parent? | return false
  let .const declName _ := parent.getAppFn | return false
  -- TODO: document `NatCast.natCast` case.
  -- Remark: we added it to prevent natCast_sub from being expanded twice.
  if declName == ``NatCast.natCast then return true
  if k matches .div | .mod | .sub | .pow | .neg | .natAbs | .toNat | .natCast | .finVal | .finMk then return false
  if declName == ``HAdd.hAdd || declName == (bootstrapRelationName ``LE.le) || declName == (bootstrapRelationName ``Dvd.dvd) then return true
  match k with
  | .add => return false
  | .mul => return declName == ``HMul.hMul
  | .num =>
    -- Recall that we don't want to internalize numerals occurring at terms such as `x^3`.
    return declName == ``HMul.hMul || declName == ``HPow.hPow
  | _ => unreachable!

/--
Internalizes the integer expression `e` by introducing a fresh cutsat variable `x` for `e`
and asserting the equation `x = e` as an `EqCnstr`.

If `e` is in the normal form produced by the `grind` preprocessor, `toPoly? e` returns its
polynomial `p` and `x = p` is proved by `Eq.refl` (`defn`). If `p` is just `1*x + 0` (e.g., `e` is
opaque or a nonlinear term like `a*b`), the equation `x = x` is trivial and skipped.

Otherwise, `e` is in a dependent position the preprocessor could not rewrite (e.g., the size of a
`Fin` in a structure field), and we normalize it here: `p` is the normal form of `toLinearExpr e`,
and the certificate checks `p` against `e` (`defnExpr`). See issue #15699.

In both cases, if `p` contains nonlinear monomials that the comm-ring solver simplifies to `p'`,
the constraint becomes `x = p'`.
-/
private def internalizeIntCore (e : Expr) : GoalM Unit := do
  if let some p ← toPoly? e then
    trace[grind.debug.lia.internalize] "{aquote e}:= {← p.pp}"
    let x ← mkVar e
    if p == .add 1 x (.num 0) then
      -- It is pointless to assert `x = x`
      -- This can happen if `e` is a nonlinear term (e.g., `e` is `a*b`)
      return
    unless p matches .num _ do
      trace[grind.debug.lia.norm] "normalized: {e}"
    if let some (re, rp, p') ← p.normCommRing? then
      let c := { p := .add (-1) x p', h := .defnCommRing e p re rp p' : EqCnstr }
      c.assert
    else
      let c := { p := .add (-1) x p, h := .defn e p : EqCnstr }
      c.assert
  else
    let e' ← toLinearExpr e (← getGeneration e)
    let p := e'.norm
    trace[grind.debug.lia.internalize] "{aquote e}:= {← p.pp}"
    trace[grind.debug.lia.norm] "not normalized: {e}"
    let x ← mkVar e
    let h ← mkEqRefl e
    if let some (re, rp, p') ← p.normCommRing? then
      let c := { p := .add (-1) x p', h := .defnExprCommRing h x e' p re rp p' : EqCnstr }
      c.assert
    else
      let c := { p := .add (-1) x p, h := .defnExpr h x e' : EqCnstr }
      c.assert

private def internalizeInt (e : Expr) : GoalM Unit := do
  if (← hasVar e) then
    -- `mkVar` reactivates the variable of `e` if needed.
    discard <| mkVar e
  else
    internalizeIntCore e

/--
Pushes a linear fact about `a / b` and `a % b`. The `simp`-based preprocessor is skipped: these facts
are linear combinations that cutsat normalizes itself, and the preprocessor would only redistribute
the coefficients.
-/
private def pushDivModFact (proof : Expr) (gen : Nat) : GoalM Unit := do
  let prop ← preprocessLight (← inferType proof)
  pushNewFactCore prop proof gen

/--
Asserts the fact `h : lhs = rhs` or `h : lhs ≤ rhs` over `Int` directly into cutsat, without adding it
to the E-graph.
-/
private def assertLinearFact (h : Expr) (gen : Nat) : GoalM Unit := do
  match_expr (bootstrapRelationExpr (← inferType h)) with
  | Eq _ l r =>
    let lhs ← toLinearExpr l gen
    let rhs ← toLinearExpr r gen
    let c := { p := lhs.sub rhs |>.norm, h := .hyp h lhs rhs : EqCnstr }
    c.assertCore
  | LE.le _ _ l r =>
    let lhs ← toLinearExpr l gen
    let rhs ← toLinearExpr r gen
    let c := { p := lhs.sub rhs |>.norm, h := .hyp h lhs rhs : LeCnstr }
    c.assert
  | _ => throwError "internal `grind` error, unexpected linear fact{indentExpr (← inferType h)}"

private def expandDivMod (a : Expr) (b : Int) : GoalM Unit := do
  if (← get').divMod.contains (a, b) then return ()
  modify' fun s => { s with divMod := s.divMod.insert (a, b) }
  let b' ← shareCommon (mkIntLit b)
  if b == 0 || b == 1 || b == -1 then
    /-
    We cannot assume terms have been normalized.
    Recall that terms may not be normalized because of dependencies.
    -/
    let gen ← getGeneration a
    internalize b' gen
    let ediv ← shareCommon (mkIntDiv a b'); internalize ediv gen
    let emod ← shareCommon (mkIntMod a b'); internalize emod gen
    if b == 0 then
      pushEq emod a <| mkApp (mkConst ``Int.emod_zero) a
      pushEq ediv b' <| mkApp (mkConst ``Int.ediv_zero) a
    else if b == 1 then
      let zero ← shareCommon (mkIntLit 0); internalize zero gen
      pushEq emod zero <| mkApp (mkConst ``Int.emod_one) a
      pushEq ediv a <| mkApp (mkConst ``Int.ediv_one) a
    else
      assert! b == -1
      let zero ← shareCommon (mkIntLit 0); internalize zero gen
      let neg_a ← shareCommon (mkIntNeg a); internalize neg_a gen
      pushEq emod zero <| mkApp (mkConst ``Int.emod_minus_one) a
      pushEq ediv neg_a <| mkApp (mkConst ``Int.ediv_minus_one) a
  else
    let n : Int := 1 - b.natAbs
    let h₁ := mkApp2 (mkConst ``Int.Internal.Linear.ediv_emod) a b'
    let h₂ := mkApp3 (mkConst ``Int.Internal.Linear.emod_nonneg) a b' eagerReflBoolTrue
    let h₃ := mkApp4 (mkConst ``Int.Internal.Linear.emod_le) a b' (toExpr n) eagerReflBoolTrue
    let gen ← getGeneration a
    -- Cutsat is the only arithmetic solver in `lia`. Elsewhere, solvers such as the ring solver use
    -- these facts through the E-graph.
    if (← getIdentity) == `lia then
      assertLinearFact h₁ gen
      assertLinearFact h₂ gen
      assertLinearFact h₃ gen
    else
      pushDivModFact h₁ gen
      pushDivModFact h₂ gen
      pushDivModFact h₃ gen

private def propagateDiv (e : Expr) : GoalM Unit := do
  let_expr HDiv.hDiv _ _ _ inst a b ← e | return ()
  if (← Structural.isInstHDivInt inst) then
    if let some b ← getIntValue? b then
      expandDivMod a b
    else
      discard <| mkVar e


private def propagateMod (e : Expr) : GoalM Unit := do
  let_expr HMod.hMod _ _ _ inst a b ← e | return ()
  if (← Structural.isInstHModInt inst) then
    if let some b ← getIntValue? b then
      expandDivMod a b
    else
      discard <| mkVar e

private def propagateNatAbs (e : Expr) : GoalM Unit := do
  let_expr Int.natAbs a := e | return ()
  pushNewFact <| mkApp (mkConst ``Lean.Omega.Int.ofNat_natAbs) a

private def propagateToNat (e : Expr) : GoalM Unit := do
  let_expr Int.toNat a := e | return ()
  pushNewFact <| mkApp (mkConst ``Nat.ToInt.ofNat_toNat) a

private def internalizeIntTerm (e type : Expr) (parent? : Option Expr) (k : SupportedTermKind) : GoalM Unit := do
  if isForbiddenParent parent? k then return ()
  trace[grind.debug.lia.internalize] "{e} : {type}"
  match k with
  | .div => propagateDiv e
  | .mod => propagateMod e
  | _ => internalizeInt e

private def propagateNatSub (e : Expr) : GoalM Unit := do
  let_expr HSub.hSub _ _ _ inst a b := e | return ()
  unless (← Structural.isInstHSubNat inst) do return ()
  discard <| mkNatVar a
  discard <| mkNatVar b
  pushNewFact <| mkApp2 (mkConst ``Int.Internal.Linear.natCast_sub) a b

/--
Asserts `x = e''`, where `x` is the variable of `NatCast.natCast e`, `h : NatCast.natCast e = e'`,
and `e''` is the linear expression of `e'`.
-/
private def assertNatDefn (h : Expr) (e'' : Int.Internal.Linear.Expr) (x : Var) : GoalM Unit := do
  let p := e''.norm
  if let some (re, rp, p') ← p.normCommRing? then
    let c := { p := .add (-1) x p', h := .defnExprCommRing h x e'' p re rp p' : EqCnstr }
    c.assert
  else
    let c := { p := .add (-1) x p, h := .defnExpr h x e'' : EqCnstr }
    c.assert

private def internalizeNatTerm (e type : Expr) (parent? : Option Expr) (k : SupportedTermKind) : GoalM Unit := do
  if (← isNatTerm e) then return () -- already internalized
  match k with
  | .sub => propagateNatSub e
  | .natAbs => propagateNatAbs e
  | .toNat => propagateToNat e
  | _ => pure ()
  if isForbiddenParent parent? k then return ()
  if (← get').natToIntMap.contains { expr := e } then return ()
  let e'h ← natToInt e
  trace[grind.debug.lia.internalize] "{e} : {type}"
  trace[grind.debug.lia.toInt] "{e} ==> {e'h.1}"
  modify' fun s => { s with
    natToIntMap := s.natToIntMap.insert { expr := e } e'h
  }
  cutsatExt.markTerm e
  /-
  If `e'.h` is of the form `NatCast.natCast e`, then it is wasteful to
  assert an equality
  -/
  match_expr e'h.1 with
  | NatCast.natCast _ _ a => if e == a then return ()
  | _ => pure ()
  let e'' ← toLinearExpr e'h.1
  let natCast_e ← shareCommon (mkIntNatCast e)
  let gen ← getGeneration e
  internalize natCast_e gen
  let x ← mkVar natCast_e
  modify' fun s => { s with natDef := s.natDef.insert { expr := e } x }
  assertNatDefn e'h.2 e'' x

set_option compiler.exportBorrowAnnotation true in
/--
Reactivates the inactive variable `x` (see `State.active`).

The model search may create variables inside a case split, e.g., `EqCnstr.elimNonUnit` creates `σ` for
`p / m`, and nonlinear propagation creates variables for `a / k` and `a % k`. When the case is refuted,
its refutation proof may use these variables, so backtracking keeps them to keep their indices stable.
However, backtracking rolls back the constraints asserted when they were created: their definitions
(e.g., `x = p` for a linear term), `x ≥ 0` for nonnegative terms, the `div`/`mod` facts, and the
nonlinear occurrences. Since `x` still exists, `mkVar` and `internalizeInt` would not assert them again.
Thus, if `x` is used again, e.g., `elimNonUnit` creates the same `σ`, or the core propagates an equality
containing its term, `x` would be missing constraints, and its value in the model would be meaningless
(model-based theory combination uses these values).

Reactivation asserts these constraints again in the current state. It is triggered by `mkVar`.
-/
@[export lean_grind_cutsat_reactivate_var]
def reactivateVarImpl (x : Var) : GoalM Unit := do
  modify' fun s => { s with active := s.active.set x true }
  let e ← getVar x
  trace[grind.debug.lia.reactivate] "{quoteIfArithTerm e} ↦ #{x}"
  assertVarFacts e x
  let some (k, type) ← getKindAndType? e | return ()
  unless type.isConstOf ``Int do return ()
  match k with
  | .div => propagateDiv e
  | .mod => propagateMod e
  | _ => internalizeIntCore e
  let_expr NatCast.natCast _ _ a := e | return ()
  let some y := (← get').natDef.find? { expr := a } | return ()
  unless y == x do return ()
  let some (e', h) := (← get').natToIntMap.find? { expr := a } | return ()
  assertNatDefn h (← toLinearExpr e') x

def isEmbeddingApp? (e : Expr) : Option Expr :=
  match_expr e with
  | Fin.val _ a => some a
  | BitVec.toNat _ a =>
    match_expr a with
    | UInt8.toBitVec a => some a
    | UInt16.toBitVec a => some a
    | UInt32.toBitVec a => some a
    | UInt64.toBitVec a => some a
    | USize.toBitVec a => some a
    | _ => some a
  | BitVec.toInt _ a =>
    match_expr a with
    | Int8.toBitVec a => some a
    | Int16.toBitVec a => some a
    | Int32.toBitVec a => some a
    | Int64.toBitVec a => some a
    | ISize.toBitVec a => some a
    | _ => some a
  | _ => none

/--
Internalizes an integer (and `Nat`) expression. Here are the different cases that are handled.

- `a + b` when `parent?` is not `+`, `≤`, or `∣`
- `k * a` when `k` is a numeral and `parent?` is not `+`, `*`, `≤`, `∣`
- numerals when `parent?` is not `+`, `*`, `≤`, `∣`.
  Recall that we must internalize numerals to make sure we can propagate equalities
  back to the congruence closure module. Example: we have `f 5`, `f x`, `x - y = 3`, `y = 2`.
-/
def internalize (e : Expr) (parent? : Option Expr) : GoalM Unit := do
  unless (← getConfig).lia do return ()
  if let some arg := isEmbeddingApp? e then
    /-
    The argument of an embedding application is a solver term: model-based theory combination compares
    the assignments of such arguments occurring at the same position of the same
    function, using the values of their marker applications.
    -/
    cutsatExt.markTerm arg
  let some (k, type) ← getKindAndType? e | return ()
  if type.isConstOf ``Int then
    internalizeIntTerm e type parent? k
  else if type.isConstOf ``Nat then
    internalizeNatTerm e type parent? k
  else
    if isForbiddenParent parent? k then return ()
    if k matches .num then
      /-
      Numerals that can be evaluated are only marked as solver terms; model-based theory
      combination computes their values directly. We do not create accessor applications
      for them: the accessor would just be rewritten to a value, asserting a redundant
      equality that is broadcast to all solvers (e.g., noise in the ring solver basis).
      Remark: numerals are not necessarily normalized (e.g., `(-1 : Fin 4)`, `(300 : UInt8)`).

      Numerals that cannot be evaluated (e.g., `(1 : Fin (n + 2))`) are processed like any
      other term: E-matching theorems are often keyed on their accessor applications
      (e.g., `Fin.val_one`).
      -/
      if (← canBeEvaluated type) then
        cutsatExt.markTerm e
        return ()
    if (← hasVar e) then return ()
    let internalizeMarker (marker : Expr) : GoalM Unit := do
      -- The marker may be an enclosing application whose internalization is in progress: this
      -- hook runs for `e` when the marker visits it. The marker's own hook runs once its
      -- arguments are internalized. See `GoalState.internalizing`.
      unless (← alreadyInternalized marker) do
        Grind.internalize marker (← getGeneration e)
    match_expr type with
    | Fin n =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``Fin.val) n e)
    | BitVec n =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toNat) n e)
    | UInt8 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) (mkApp (mkConst ``UInt8.toBitVec) e))
    | UInt16 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 16) (mkApp (mkConst ``UInt16.toBitVec) e))
    | UInt32 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) (mkApp (mkConst ``UInt32.toBitVec) e))
    | UInt64 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) (mkApp (mkConst ``UInt64.toBitVec) e))
    | Int8 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 8) (mkApp (mkConst ``Int8.toBitVec) e))
    | Int16 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 16) (mkApp (mkConst ``Int16.toBitVec) e))
    | Int32 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 32) (mkApp (mkConst ``Int32.toBitVec) e))
    | Int64 =>
      internalizeMarker <| ← shareCommon (mkApp2 (mkConst ``BitVec.toInt) (mkNatLit 64) (mkApp (mkConst ``Int64.toBitVec) e))
    -- Skipping USize and ISize for now.
    | _ => return ()

end Lean.Meta.Grind.Arith.Cutsat
