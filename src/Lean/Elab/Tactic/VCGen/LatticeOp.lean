/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf, Vladimir Gladshtein
-/
module

prelude
public import Lean.Meta.Sym.Apply
public import Std.Internal.Order.Heyting
import Std.Internal.Order.FrameClosure
import Std.WP.Triple.Basic
import Lean.Meta.Sym.Simp.Rewrite
import Lean.Meta.AppBuilder
import Lean.Meta.AbstractMVars
public import Lean.Elab.Tactic.VCGen.ExcessArgsFrame

open Lean Meta Sym
open Lean.Order

namespace Lean.Elab.Tactic.VCGen

/-- How to decompose a lattice operator `head … s⃗` on the RHS of an entailment: the distribution and
unfolding `rewrites` that saturate it, and the terminal `⊑`-introduction `terminals` that close the
reduced form. `head` keys the split in the `latticeOps` table. -/
public structure LatticeOp where
  /-- Head constant of the operator this split decomposes. Keys the `latticeOps` table. -/
  head : Name
  /-- The number of leading arguments held constant during rule construction: the operator's carrier
  type and its typeclass instances. The operands and excess state arguments after them become the
  rule's schematic parameters. `2` for a connective over a `CompleteLattice` carrier; `0` for a
  monomorphic operator. -/
  numConst : Nat := 2
  /-- Distribution and unfolding equalities that saturate the operator applied to state arguments. -/
  rewrites : Array Name := #[]
  /-- The operator's terminal `⊑`-introduction rule, or `none` when it saturates to another operator's
  terminal. -/
  terminal? : Option Name := none
  /-- Whether the split applies to this RHS. Ops without a terminal decline shapes their rewrites
  cannot reduce. -/
  applies? : Expr → Bool := fun _ => true



/-! ## Lattice split rules

Backward rules that decompose a lattice operator on the RHS of an entailment `pre ⊑ op … s⃗`. The
operator is saturated with distribution and unfolding rewrites, a terminal `⊑`-introduction rule
fires on the reduced form, and a frame for the state arguments the terminal leaves over-applied
moves them onto the precondition.

The built-in splits are the `LatticeOp` values in `builtinLatticeOps`.
-/

/-- The lattice meet `⊓`: distributes via `meet_apply`, closes with `le_meet`. -/
public def LatticeOp.meet : LatticeOp :=
  { head := ``meet, rewrites := #[``meet_apply], terminal? := ``le_meet }
/-- Heyting implication `⇨`: distributes via `himp_apply`, closes with `le_himp_of_meet_le_left`. -/
public def LatticeOp.himp : LatticeOp :=
  { head := ``Lean.Order.himp, rewrites := #[``himp_apply],
    terminal? := ``Lean.Order.le_himp_of_meet_le_left }
/-- The pure assertion `⌜·⌝`: distributes via `ofProp_apply`, closes with the `⊤`-fixed
`CompleteLattice.top_le_ofProp`. It decomposes `pre ⊑ ⌜p⌝` only when `pre` is `⊤`: the subgoal `p`
of any other `pre` would drop `pre`, and the terminal fails to apply. -/
public def LatticeOp.ofProp : LatticeOp :=
  { head := ``Lean.Order.CompleteLattice.ofProp,
    rewrites := #[``Lean.Order.CompleteLattice.ofProp_apply],
    terminal? := ``Lean.Order.CompleteLattice.top_le_ofProp }
/-- The lattice top `⊤`: distributes via `top_apply`, closes with `le_top`. -/
public def LatticeOp.top : LatticeOp :=
  { head := ``Lean.Order.top, rewrites := #[``Lean.Order.top_apply], terminal? := ``le_top }
/-- The conjunction `∧` on the `Prop` lattice: closes with `le_and`. -/
public def LatticeOp.and : LatticeOp :=
  { head := ``And, numConst := 0, terminal? := ``Lean.Order.le_and }
/-- The existential `∃ h : a, b h` over a proposition `a`: closes with `le_exists_prop`. -/
public def LatticeOp.exists : LatticeOp :=
  { head := ``Exists, numConst := 1, terminal? := ``Lean.Order.le_exists_prop,
    applies? := fun rhs => match rhs.getAppFn with
      | .const _ [u] => u.isZero
      | _ => false }
/-- The entailment `x ⊑ y` as a proposition: closes with the `⊤`-fixed `top_le_prop`. -/
public def LatticeOp.rel : LatticeOp :=
  { head := ``PartialOrder.rel, terminal? := ``Lean.Order.top_le_prop }
/-- The Hoare triple as a proposition: closes with the `⊤`-fixed `top_le_prop`. -/
public def LatticeOp.triple : LatticeOp :=
  { head := ``Std.WP.Triple, numConst := 6, terminal? := ``Lean.Order.top_le_prop }
/-- The magic-wand residual `upperAdjoint f b`: framed for its excess state arguments, closes with
`le_upperAdjoint`. -/
public def LatticeOp.upperAdjoint : LatticeOp :=
  { head := ``Lean.Order.PreservesSup.upperAdjoint, numConst := 4,
    rewrites := #[``Lean.Order.FrameOp.upperAdjoint_pointwise_apply, ``Lean.Order.FrameOp.upperAdjoint_ignore],
    terminal? := ``Lean.Order.PreservesSup.le_upperAdjoint }
/-- Indexed infimum `iInf`/`⨅`: distributes via `iInf_apply`, closes with `le_iInf`. -/
public def LatticeOp.iInf : LatticeOp :=
  { head := ``Lean.Order.iInf, numConst := 3,
    rewrites := #[``Lean.Order.iInf_apply], terminal? := ``Lean.Order.le_iInf }
/-- Indexed supremum `iSup`/`⨆` over a proposition: distributes via `iSup_apply`, closes with
`le_iSup_prop`. -/
public def LatticeOp.iSup : LatticeOp :=
  { head := ``Lean.Order.iSup, numConst := 3,
    rewrites := #[``Lean.Order.iSup_apply], terminal? := ``Lean.Order.le_iSup_prop,
    applies? := fun rhs => match rhs.getAppFn with
      | .const _ [_, v] => v.isZero
      | _ => false }
/-- Whether the `fst`/`snd` rewrites decompose the projected operand: a `⊥`/`⊤`, a
companion application `FrameOp.prod`, or a wand `upperAdjoint (FrameOp.prod …)`, whose component
wands the `upperAdjoint` rewrites decompose further. -/
def projectsRewritableOperand (rhs : Expr) : Bool :=
  rhs.getAppArgs[2]?.any fun eposts =>
    match eposts.getAppFn with
    | .const ``Lean.Order.bot _ | .const ``Lean.Order.top _
    | .const ``Lean.Order.FrameOp.prod _ => true
    | .const ``Lean.Order.PreservesSup.upperAdjoint _ =>
      eposts.getAppArgs[4]?.any (·.isAppOf ``Lean.Order.FrameOp.prod)
    | _ => false

public def LatticeOp.fst : LatticeOp :=
  { head := ``Prod.fst, numConst := 3, applies? := projectsRewritableOperand,
    rewrites := #[``Prod.fst_bot, ``Prod.fst_top, ``Lean.Order.bot_apply, ``Lean.Order.top_apply,
      ``Lean.Order.FrameOp.prod_fst, ``Lean.Order.FrameOp.pointwise_apply, ``Lean.Order.FrameOp.ignore_apply,
      ``Lean.Order.FrameOp.upperAdjoint_prod_fst] }
public def LatticeOp.snd : LatticeOp :=
  { head := ``Prod.snd, numConst := 3, applies? := projectsRewritableOperand,
    rewrites := #[``Prod.snd_bot, ``Prod.snd_top, ``Lean.Order.bot_apply, ``Lean.Order.top_apply,
      ``Lean.Order.FrameOp.prod_snd, ``Lean.Order.FrameOp.pointwise_apply, ``Lean.Order.FrameOp.ignore_apply,
      ``Lean.Order.FrameOp.upperAdjoint_prod_snd] }

/-- The built-in connective splits, whose rewrites and terminals seed every saturation. -/
public def builtinLatticeOps : Array LatticeOp :=
  #[.meet, .himp, .ofProp, .top, .and, .exists, .rel, .triple, .upperAdjoint, .iInf, .iSup,
    .fst, .snd]

/-- Lattice splits of the built-in connectives, keyed by operator head. `splitLatticeOp?` looks a
head up here. -/
public def latticeOps : Std.HashMap Name LatticeOp :=
  builtinLatticeOps.foldl (fun t s => t.insert s.head s) {}

/-- Index the terminal lemmas of `ops` by operator head, recording the argument count of the
conclusion's RHS so a split can size the excess state arguments to frame. The count is `none` for a
terminal such as `top_le_prop : x → ⊤ ⊑ x`, whose RHS `x` matches the operator with all its
arguments. -/
def mkLatticeTerminals (ops : Array LatticeOp) :
    MetaM (Std.HashMap Name (Name × Option Nat)) := do
  let mut m : Std.HashMap Name (Name × Option Nat) := {}
  for op in ops do
    let some n := op.terminal? | continue
    let ty ← Meta.inferType (← mkConstWithFreshMVarLevels n)
    let (_, _, concl) ← forallMetaTelescope ty
    let some (_, _, _, rhs) := (← instantiateMVars concl).app4? ``PartialOrder.rel
      | throwError "lattice terminal {n} does not conclude a `⊑` relation"
    m := m.insert op.head (n, if rhs.isMVar then none else some rhs.getAppNumArgs)
  return m

/--
Saturate `e` by rewriting at the root with the equations from `rewrites`, handling over-application,
until none applies. Returns the reduced expression and, when a rewrite fired, a proof `e = reduced`.
`Sym.Simp` pattern matching drives the rewriting, so schematic (metavariable) operands are supported.
`fuel` bounds the rewrite chain, turning a non-terminating `@[frameproc]` rewrite set into an error.
-/
def saturateLatticeOp (rewrites : Array Name) (e : Expr) (fuel : Nat := 256) :
    SymM (Expr × Option Expr) := do
  let thms ← rewrites.foldlM (init := ({} : Simp.Theorems)) fun thms n =>
    return thms.insert (← Simp.mkTheoremFromDecl n)
  let step : Simp.Simproc := Simp.Theorems.rewrite thms
  let e₀ ← shareCommon e
  go step e₀ e₀ none fuel
where
  go (step : Simp.Simproc) (e₀ cur : Expr) (proof? : Option Expr) : Nat → SymM (Expr × Option Expr)
    | 0 => throwError "lattice saturation did not terminate; the rewrite set is likely \
        non-terminating on{indentExpr cur}"
    | fuel + 1 => do
      match ← (step cur).run' with
      | .rfl .. => return (cur, proof?)
      | .step next h _ _ =>
        let proof ← match proof? with
          | none => pure h
          | some p => Simp.mkEqTrans e₀ cur p next h
        go step e₀ next (some proof) fuel

/--
Build a frame for the excess state arguments `ss` of a goal `pre ⊑ opAs s₁ … sₙ` (see
`ExcessArgsFrameInfo`), then apply the terminal `introThm` to the goal `frame ⊑ opAs`, leaving its
operand subgoals as premises. Returns the proof of `pre ⊑ opAs s₁ … sₙ`.
-/
def mkExcessArgsFrameApply (introThm : Name) (opAs pre : Expr) (ss : List Expr) :
    MetaM Expr := do
  let ss := ss.toArray
  let info ← ExcessArgsFrameInfo.new pre ss
  let introRule ← mkConstWithFreshMVarLevels introThm
  let (xs, _, body) ← forallMetaTelescope (← Meta.inferType introRule)
  let target ← mkAppM ``PartialOrder.rel #[info.frame, opAs]
  unless ← isDefEq body target do
    throwError "lattice terminal {introThm} does not conclude {target}"
  info.instantiate opAs ss (mkAppN introRule xs)

/--
Build a reusable backward rule decomposing `pre ⊑ op … s⃗` for a lattice operator. The operator's
value arguments are made schematic; `rewrites` saturate the operator through its distribution and
unfolding equalities, the terminal keyed by the reduced head fires, and any state arguments left
over-applied by the terminal move onto the precondition through a frame for them. When the reduced head has no
registered terminal, the saturated `pre ⊑ reduced` is handed back as the sole subgoal. Throws when the
operator neither reduces nor has a terminal, since its rule would be the identity; the operator's
`applies?` filter keeps such shapes away from rule construction.

For `⊓`, produces `∀ a b s⃗ pre, pre ⊑ a s⃗ → pre ⊑ b s⃗ → pre ⊑ (a ⊓ b) s⃗`. For the opaque residual
`upperAdjoint f b`, produces `∀ f b s⃗ pre, f (fun u⃗ => ⌜u⃗ = s⃗⌝ ⊓ pre) ⊑ b → pre ⊑ upperAdjoint f b s⃗`.
-/
public def mkLatticeOpRule (rhs : Expr) (op : LatticeOp) : SymM BackwardRule := do
  -- Merge the operator's own rewrites and terminal with the built-in connective seeds: saturation can
  -- reduce to any built-in connective, so its rewrites and terminals are always in scope.
  let rewrites := builtinLatticeOps.foldl (· ++ ·.rewrites) op.rewrites
  let terminals ← mkLatticeTerminals (builtinLatticeOps.push op)
  rhs.withApp fun head args => do
    -- Hold the operator's `numConst` leading arguments (its carrier type and typeclass instances)
    -- concrete; make the operands and excess state arguments after them schematic, so the rule serves
    -- every operand and state chain of this shape.
    let vars ← (args.extract op.numConst).mapM fun a => do mkFreshExprMVar (← Meta.inferType a)
    let rhs' := mkAppN head (args.extract 0 op.numConst ++ vars)
    -- Saturate the operator and prove `pre ⊑ reduced`: fire the terminal keyed by the reduced head,
    -- or hand back the residual entailment as the subgoal when the head has none. An irreducible
    -- operator with no terminal would make that residual the original goal, so no rule is produced.
    let (reduced, eqProof?) ← saturateLatticeOp rewrites rhs'
    let pre ← mkFreshExprMVar (← Meta.inferType rhs')
    let redHead := reduced.getAppFn.constName?.getD .anonymous
    let termProof? ← terminals[redHead]?.mapM fun (termLemma, rhsArgCount) => do
      let args := reduced.getAppArgs
      let rhsArgCount := rhsArgCount.getD args.size
      mkExcessArgsFrameApply termLemma (mkAppN reduced.getAppFn (args.extract 0 rhsArgCount)) pre
        (args.extract rhsArgCount).toList
    let prf ←
      match (termProof?, eqProof?) with
      | (none, none) =>
        throwError "lattice operator `{op.head}` neither reduces nor has a registered terminal; its \
          split rule would be the identity"
      | (some termProof, none) => pure termProof
      | (_, some eqProof) =>
        -- Lift the saturation equality `rhs' = reduced` through `pre ⊑ ·`, turning the terminal proof of
        -- `pre ⊑ reduced` into a proof of `pre ⊑ rhs'`.
        let termProof ← termProof?.getDM (mkFreshExprMVar (← mkAppM ``PartialOrder.rel #[pre, reduced]))
        let relPre ← mkAppM ``PartialOrder.rel #[pre]
        let eqMp ← mkAppM ``Eq.mp #[← mkEqSymm (← mkCongrArg relPre eqProof)]
        pure (mkApp eqMp termProof)
    let res ← abstractMVars prf
    mkBackwardRuleFromExpr res.expr res.paramNames.toList

end Lean.Elab.Tactic.VCGen
