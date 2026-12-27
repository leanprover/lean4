/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from leanprover/con-leche. See README.md for the source revision.
-/
module

public import Semantics.Syntax

@[expose] public section

/-!
Read each ι equation from the recursor type and its rule.

    rec prefix indices (ctor params fields) = rhs prefix fields

The prefix consists of the parameters, motives and minor premises.
The minor premise gives the types of the fields and the index arguments.
Its induction hypotheses are local to the minor premise.
-/

namespace Lean.Semantics

namespace Expr

/-- Substitute a closed term for the variable at depth `d`. -/
def instantiate1 (e : Expr) (v : Expr) (d : Nat := 0) : Expr :=
  match e with
  | .bvar i => if i = d then v else if i > d then .bvar (i - 1) else .bvar i
  | .fvar idx ty => .fvar idx ty
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (instantiate1 f v d) (instantiate1 a v d)
  | .lam ty body => .lam (instantiate1 ty v d) (instantiate1 body v (d + 1))
  | .forallE ty body => .forallE (instantiate1 ty v d) (instantiate1 body v (d + 1))
  | .letE ty val body =>
    .letE (instantiate1 ty v d) (instantiate1 val v d) (instantiate1 body v (d + 1))
  | .lit l => .lit l
  | .proj s i e => .proj s i (instantiate1 e v d)

def liftLooseBVars (amount : Nat) : (cutoff : Nat) → Expr → Expr
  | c, .bvar i => if i ≥ c then .bvar (i + amount) else .bvar i
  | _, .fvar i ty => .fvar i ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | c, .app a b => .app (liftLooseBVars amount c a) (liftLooseBVars amount c b)
  | c, .lam ty body =>
    .lam (liftLooseBVars amount c ty) (liftLooseBVars amount (c + 1) body)
  | c, .forallE ty body =>
    .forallE (liftLooseBVars amount c ty) (liftLooseBVars amount (c + 1) body)
  | c, .letE ty v body =>
    .letE (liftLooseBVars amount c ty) (liftLooseBVars amount c v)
      (liftLooseBVars amount (c + 1) body)
  | _, .lit l => .lit l
  | c, .proj s i e => .proj s i (liftLooseBVars amount c e)

def getAppFn : Expr → Expr
  | .app f _ => getAppFn f
  | e => e

def getAppArgs : Expr → List Expr
  | .app f a => getAppArgs f ++ [a]
  | _ => []

def mkAppN (f : Expr) : List Expr → Expr
  | [] => f
  | a :: as => mkAppN (.app f a) as

def stripPis : Nat → Expr → Option (List Expr × Expr)
  | 0, e => some ([], e)
  | k + 1, .forallE ty b =>
    (stripPis k b).map fun (bs, e) => (ty :: bs, e)
  | _ + 1, _ => none

/-- Remove binders that do not occur in the expression. -/
def dropVars : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => dropVars n (e.instantiate1 (.sort .zero))

end Expr

def iotaFrame (cv : ConstantVal) (mI rP : Nat) : Option (List Expr × List Expr × Expr) := do
  let (pre, rest) ← cv.type.stripPis rP
  let (doms, body) ← rest.stripPis (mI - rP + 1)
  pure (pre, doms, body)

structure IotaParts where
  fieldDoms : List Expr
  idx : List Expr
  us : List Level
  params : List Expr

structure IotaEqn where
  binders : List Expr
  lhs : Expr
  rhs : Expr

def iotaEqMk (cv : ConstantVal) (rP : Nat) (pre : List Expr) (rl : RecRule) (pt : IotaParts) :
    IotaEqn :=
  let nF := rl.nfields
  let xs := (List.range rP).map fun i => Expr.bvar (rP + nF - 1 - i)
  let fs := (List.range nF).map fun j => Expr.bvar (nF - 1 - j)
  let major := Expr.mkAppN (.const rl.ctor pt.us) (pt.params.map (·.liftLooseBVars nF 0) ++ fs)
  ⟨pre ++ pt.fieldDoms,
    Expr.mkAppN (.const cv.name (cv.levelParams.map .param)) (xs ++ pt.idx ++ [major]),
    Expr.mkAppN rl.rhs (xs ++ fs)⟩

def Expr.piTele : Expr → Nat × Expr
  | .forallE _ b => ((Expr.piTele b).1 + 1, (Expr.piTele b).2)
  | e => (0, e)

/-- Positions of the minor premises whose conclusion applies the motive at position `mot`. -/
def minorsOf (pre : List Expr) (mot : Nat) : List Nat :=
  (List.range pre.length).filter fun q =>
    match ((pre.getD q default).piTele.2).getAppFn with
    | .bvar m => decide (mot < q) && m == (pre.getD q default).piTele.1 + (q - 1 - mot)
    | _ => false

/-- Move the fields and indices from the minor premise into the context of the equation. -/
def iotaPartsOf (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) : Option IotaParts := do
  let nF := rl.nfields
  let nIdx := mI - rP
  let (pre, doms, body) ← iotaFrame cv mI rP
  let .bvar k := body.getAppFn | none
  let q ← (minorsOf pre (rP + nIdx - k))[i]?
  let (fd, inner) ← (pre.getD q default).stripPis nF
  let .const _ us := (doms.getD nIdx default).getAppFn | none
  let args := (doms.getD nIdx default).getAppArgs
  pure ⟨fd.mapIdx (fun j d => d.liftLooseBVars (rP - q) j),
    (inner.piTele.2.getAppArgs.take nIdx).map
      (fun a => (a.dropVars inner.piTele.1).liftLooseBVars (rP - q) nF),
    us, (args.take (args.length - nIdx)).map (Expr.dropVars nIdx)⟩

def iotaEqOf (cv : ConstantVal) (mI rP i : Nat) (rl : RecRule) : Option IotaEqn := do
  let (pre, _, _) ← iotaFrame cv mI rP
  let pt ← iotaPartsOf cv mI rP i rl
  pure (iotaEqMk cv rP pre rl pt)

end Lean.Semantics
