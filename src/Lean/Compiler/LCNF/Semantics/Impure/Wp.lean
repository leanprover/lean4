/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
import Init.Omega
import Init.Data.Option.Lemmas
import Init.Data.List.TakeDrop
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Generic.Alts
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
public import Lean.Compiler.LCNF.Semantics.Impure.Base
public import Lean.Compiler.LCNF.Semantics.Generic.Holds

/-!
This module defines the Impure WP-based semantics for LCNF. At this level of semantics we are still
operating on expression trees and no notion of addresses or reference counts exists yet.
Furthermore, the type system is still defined "up to boxing". This means we can for example pass in
a `uint8` to a `tobject` parameter and remain well-typed as boxing can maneuver us out of the
situation. However, we can not do things like passing a `uint8` into an `object` parameter as no
amount of boxing will maneuver us out of this situation, `uint8` are always tagged.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

/-- Whether an `Impure.Val` can be stored using `lean_box`. -/
def Impure.Val.IsBoxKind : Val → Prop
  | .erased =>
    -- canonically represented as `lean_box(0)`
    True
  | .scalar ⟨.uint8, _⟩ | .scalar ⟨.uint16, _⟩ =>
    -- can be represented directly with `(v << 1) | 1` based tagging.
    True
  | .scalar ⟨.uint32, _⟩ =>
    -- on 32-bit platforms regular tagging may overflow and thus require an allocation.
    System.Platform.numBits = 64
  | .nat n =>
    -- Nats up to the small limit are stored as tagged values for faster arithmetic.
    n ≤ maxSmallNat
  | .int z =>
    -- same deal as for Nats
    (smallIntPayload? z).isSome
  | .ctor c =>
    -- constructors that don't carry any data are represented like a Nat of their tag
    c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0
  | _ => False

/-- Whether an `Impure.Val` must be stored using a proper allocation. -/
def Impure.Val.IsPtrKind : Val → Prop
  | .erased => False
  | .scalar ⟨.uint8, _⟩ | .scalar ⟨.uint16, _⟩ => False
  | .scalar ⟨.uint32, _⟩ => System.Platform.numBits ≠ 64
  | .scalar _ => True
  | .nat n => maxSmallNat < n
  | .int z => smallIntPayload? z = none
  | .ctor c => ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0)
  | .str _ | .barr _ | .arr _ | .clo .. => True
  | .token _ => False

private theorem Impure.Val.IsPtrKind_iff_not_IsBoxKind (val : Val) (h : ∀ t, val ≠ .token t)
    : val.IsPtrKind ↔ ¬val.IsBoxKind := by
  cases val with
  | scalar s =>
    cases s with
    | mk t v => cases t <;> simp [IsPtrKind, IsBoxKind]
  | token t => exact absurd rfl (h t)
  | _ => simp [IsPtrKind, IsBoxKind]

/-- Whether `pv` admits LCNF impure type `ty`. -/
def Impure.Val.HasTy (ty : Expr) (pv : Val) : Prop :=
  match ty with
  | ImpureType.object => pv.IsPtrKind
  | ImpureType.tagged => pv.IsBoxKind
  | ImpureType.tobject => True
  | ImpureType.erased | ImpureType.void => pv = .erased
  | ty =>
    match ScalarTy.ofExpr? ty with
    | some t => ∃ v, pv = .scalar ⟨t, v⟩
    | none => False

/-- Whether a list of parameters and a list of values have matching types. -/
def Impure.Val.HasTys : List (Param .impure) → List Val → Prop
  | [], [] => True
  | p :: ps, v :: vs => v.HasTy p.type ∧ Val.HasTys ps vs
  | _, _ => False

/--
`f` called with `args` after the trace `t` in the `sigs`, `Δ` environment:
- respects the ABI declared by `sigs` for `f`
- admits post-condition `K` on `t` extended by the events emitted by the call,
  assuming that `f` respects its return value ABI
-/
protected def Impure.Call
    (sigs : Sigs) (Δ : Env) (f : Name) (args : List Val) (t : Trace) (K : Impure.Post)
    : Prop :=
  (∀ ps, sigs.params f = some ps → Val.HasTys ps.toList args)
    ∧ ∃ P,
      Δ f args t P
        ∧ ∀ t' r,
          P t' r → (∀ rt, sigs.ret f = some rt → r.HasTy rt)
            → (∀ rl, sigs.resultLayout f = some rl → r.HasResultLayout rl)
            → K (t ++ t') r

protected def Impure.ValuesCall
    (sigs : Sigs) (Δ : Env) (rs : List (Param .impure)) (f : Name) (args : List Val) (t : Trace)
    (K : Trace → List Val → Prop)
    : Prop :=
  Impure.Call sigs Δ f args t fun t' r =>
    Option.Holds do
      let rvs ← r.unpackUnboxedRet
      return rvs.length = rs.length ∧ Val.HasTys rs rvs ∧ K t' rvs

/--
Every contract of a call without arguments is satisfiable by the empty segment and a value of the
result type of the callee in `sigs`: a constant read returns a value of its declared type.
-/
def Impure.Env.NullaryTotal (sigs : Sigs) (Δ : Env) : Prop :=
  ∀ f t P, Δ f [] t P → ∃ r, P [] r ∧ ∀ rt, sigs.ret f = some rt → r.HasTy rt

/--
Every contract of a call without arguments is deterministic and satisfiable by a single value of
the result type of the callee in `sigs` with no events.
-/
def Impure.Env.NullaryDet (sigs : Sigs) (Δ : Env) : Prop :=
  ∀ f t P,
    Δ f [] t P
      → ∃ r, P [] r ∧ (∀ rt, sigs.ret f = some rt → r.HasTy rt) ∧ Δ f [] t (fun _ r' => r' = r)

/-- `S` produces no events. -/
def Impure.Spec.Silent (S : Impure.Spec) : Prop :=
  ∀ args t P, S args t P → S args t (fun t' r => t' = [] ∧ P t' r)

/-- `S` does not depend on the history. -/
def Impure.Spec.HistoryAgnostic (S : Impure.Spec) : Prop :=
  ∀ args t₁ t₂ P, S args t₁ P → S args t₂ P

/-- `S` does neither produce nor depend on events. -/
def Impure.Spec.EffectFree (S : Impure.Spec) : Prop := S.Silent ∧ S.HistoryAgnostic

/-- The calls of `S` without arguments. -/
def Impure.Spec.nullary (S : Impure.Spec) : Impure.Spec := fun args t P => args = [] ∧ S [] t P

/-- Whether an `Impure.Val` has the shape describe in `info`. -/
def Impure.Val.HasShape (info : CtorInfo) : Val → Prop
  | .ctor c =>
    -- For allocated ctors the shape has to simply match exactly.
    c.objs.length = info.size ∧ c.usizes.length = info.usize ∧ c.scalars.size = info.ssize
      ∧ c.scalars.WF
  | .scalar _ =>
    -- For non-allocated ctors the `info` must say they do not store any data otherwise.
    info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0
  | _ => False

/--
Whether `dv` can be used as an argument to `cases`:
- has impure type `tn`
- has tag `tag` (either by constructor object tag or scalar)
- is not a scalar that may be boxed into an object
-/
def Impure.Val.DiscrOk (tn : Name) (tag : Nat) (dv : Val) : Prop :=
  dv.HasTy (mkConst tn) ∧ dv.tag? = some tag
    ∧ match dv with
      | .scalar sv => ¬(Val.scalar sv).IsPtrKind
      | _ => True

/--
Applying `fn` to `args` in the `sigs`, `Δ` environment admits post-condition `K`. The arguments of
a closure, the fixed ones and the new ones, must have the parameter types of its function when the
closure is called (`Impure.Call`). The calling convention of closures (`lean_apply_n` passes objects)
is not part of this level.
-/
protected def Impure.Apply
    (sigs : Sigs) (Δ : Env) (fn : Val) (args : List Val) (t : Trace) (K : Impure.Post)
    : Prop :=
  -- providing no new arguments is illegal
  if args.isEmpty then
    False
  else
    match fn with
    | .erased => K t .erased
    | .clo f arity fixed =>
      let rem := arity - fixed.length
      (∃ ps,
          sigs.params f = some ps
            -- arity match for the closure itself
            ∧ ps.size = arity)
        -- can't apply to already fully applied closures
        ∧ if rem = 0 then
            False
          -- underapplication yields a new closure
          else if args.length < rem then
            K t (.clo f arity (fixed ++ args))
          -- exact application yields a call
          else if args.length = rem then
            Impure.Call sigs Δ f (fixed ++ args) t K
          /-
          overapplication executes the call of the current closure and applies the remaining arguments
          to the closure returned by that call
          TODO: overapplication like this is a thing?
          -/
          else
            Impure.Call sigs Δ f (fixed ++ args.take rem) t fun t' r =>
              Impure.Apply sigs Δ r (args.drop rem) t' K
    | _ => False
termination_by args.length
decreasing_by simp only [List.length_drop]; omega

/--
WP-based semantics for `LetValue`. Given:
- the signatures `sigs` of the callable functions
- a contract environment `Δ` for each callable function
- an environment of local variables `ρ`
- the expected result `type` of the `LetValue`
- a let value `v`
- the trace `t` so far

this predicate says that evaluating `v` doesn't trigger UB and the trace after it and its result
admit a post-condition `K`.
-/
def Impure.LetValue.wp
    (sigs : Sigs) (Δ : Env) (ρ : ValEnv) (type : Expr) (v : LetValue .impure) (t : Trace)
    (K : Impure.Post)
    : Prop :=
  match v with
  | .lit l => K t (Val.ofLit l)
  | .erased => K t .erased
  | .fvar f as =>
    Option.Holds do
      let fn ← ρ f
      let vs ← ρ.evalArgs as
      return Impure.Apply sigs Δ fn vs t K
  | .ctor info as _ =>
    Option.Holds do
      let vs ← ρ.evalArgs as
      let r ← Val.mkCtor info vs
      return K t r
  | .oproj i x _ =>
    Option.Holds do
      let xv ← ρ x
      let r ← xv.getObj? i
      return K t r
  | .uproj i x _ =>
    Option.Holds do
      let xv ← ρ x
      let r ← xv.getUSize? i
      return K t r
  | .sproj n off x _ =>
    Option.Holds do
      let st ← ScalarTy.ofExpr? type
      let xv ← ρ x
      let r ← xv.getScalar? n off st
      return K t r
  | .fap f as _ =>
    Option.Holds do
      let vs ← ρ.evalArgs as
      return Impure.Call sigs Δ f vs t K
  | .pap f as _ =>
    Option.Holds do
      let a ← (sigs.params f).map (·.size)
      let vs ← ρ.evalArgs as
      return vs.length < a ∧ K t (.clo f a vs)
  | .reset n x _ =>
    Option.Holds do
      let .ctor c ← ρ x
        | none
      return (¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0) ∧ n = c.objs.length)
        ∧ K t (.token c)
  | .reuse x info updateHeader as _ =>
    Option.Holds do
      let .token c ← ρ x
        | none
      let vs ← ρ.evalArgs as
      let r ← Val.mkCtor info vs
      return ((Val.ctor c).HasShape info ∧ (updateHeader = false → c.tag = info.cidx)) ∧ K t r
  | .box _ x _ =>
    Option.Holds do
      -- box is a no-op at this level
      let r ← ρ x
      return K t r
  | .unbox x _ =>
    Option.Holds do
      -- unbox is a no-op at this level
      let r ← ρ x
      return K t r
  | .isShared x _ =>
    Option.Holds do
      -- At this level there is no reference counting so isShared simply requires both return values
      -- to be valid.
      let .ctor c ← ρ x
        | none
      return ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0) ∧ ∀ b, K t (.bool b)
  | .proj .. | .const .. => False

/-- Require `dv` to have the shape at the alternative with `tag`. -/
def Alts.ShapeClaim (dv : Val) (tag : Nat) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt info _ _ :: alts =>
    if info.cidx = tag then dv.HasShape info else Alts.ShapeClaim dv tag alts
  | _ :: alts => Alts.ShapeClaim dv tag alts

mutual

/--
WP-based semantics for `Code`. Given:
- the signatures `sigs` of the callable functions
- a contract environment `Δ` for each callable function
- a pre-condition environment for join points `J`
- an environment of local variables `ρ`
- the trace `t` so far
- a post-condition `Q`
- a piece of `Code` `c`

this predicate says that evaluating `c` doesn't trigger UB and the complete trace after it and its
result admit `Q`.
-/
inductive Impure.Code.Wp (sigs : Sigs) (Δ : Env)
  : JEnv → ValEnv → Trace → Impure.Post → Code .impure → Prop
  | let {J ρ t Q decl k} (K : Impure.Post)
    : LetValue.wp sigs Δ ρ decl.type decl.value t K → (∀ t' r, K t' r → r.HasTy decl.type)
      → (∀ t' r, K t' r → Code.Wp sigs Δ J (ρ.set decl.fvarId r) t' Q k)
      → Code.Wp sigs Δ J ρ t Q (.let decl k)
  | jp {J ρ t Q j n ps ty body k} (Jj : Trace → List Val → Prop)
    : (∀ t' vs, Jj t' vs → Code.WpJp sigs Δ J ρ Q j ps body t' vs)
      → Code.Wp sigs Δ (J.set j Jj) ρ t Q k
      → Code.Wp sigs Δ J ρ t Q (.jp ⟨j, n, ps, ty, body⟩ k)
  | jmp {J ρ t Q j as vs} : ρ.evalArgs as = some vs → J j t vs → Code.Wp sigs Δ J ρ t Q (.jmp j as)
  | cases {J ρ t Q tn rt d alts dv tag k}
    : ρ d = some dv → dv.DiscrOk tn tag → Alts.ShapeClaim dv tag alts → selectAlt tag alts = some k
      → Code.Wp sigs Δ J ρ t Q k
      → Code.Wp sigs Δ J ρ t Q (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
  | ret {J ρ t Q x v} : ρ x = some v → Q t v → Code.Wp sigs Δ J ρ t Q (.return x)
  | oset {J ρ t Q x i y k h xv yv xv'}
    : ρ x = some xv → ρ.evalArg y = some yv → xv.setObj? i yv = some xv'
      → Code.Wp sigs Δ J (ρ.set x xv') t Q k
      → Code.Wp sigs Δ J ρ t Q (.oset x i y k h)
  | uset {J ρ t Q x i y k h xv yv xv'}
    : ρ x = some xv → ρ y = some yv → xv.setUSize? i yv = some xv'
      → Code.Wp sigs Δ J (ρ.set x xv') t Q k
      → Code.Wp sigs Δ J ρ t Q (.uset x i y k h)
  | sset {J ρ t Q x n off y ty k h xv yv st xv'}
    : ρ x = some xv → ρ y = some yv → ScalarTy.ofExpr? ty = some st
      → xv.setScalar? n off st yv = some xv' → Code.Wp sigs Δ J (ρ.set x xv') t Q k
      → Code.Wp sigs Δ J ρ t Q (.sset x n off y ty k h)
  | setTag {J ρ t Q x cidx k h xv xv'}
    : ρ x = some xv → xv.setTag? cidx = some xv' → Code.Wp sigs Δ J (ρ.set x xv') t Q k
      → Code.Wp sigs Δ J ρ t Q (.setTag x cidx k h)
  -- reference counting is a no-op at this level
  | inc {J ρ t Q x n c p k h} : Code.Wp sigs Δ J ρ t Q k → Code.Wp sigs Δ J ρ t Q (.inc x n c p k h)
  -- reference counting is a no-op at this level
  | dec {J ρ t Q x n c p o k h}
    : Code.Wp sigs Δ J ρ t Q k → Code.Wp sigs Δ J ρ t Q (.dec x n c p o k h)
  -- reference counting is a no-op at this level
  | del {J ρ t Q x k h} : Code.Wp sigs Δ J ρ t Q k → Code.Wp sigs Δ J ρ t Q (.del x k h)
  /-
  Stack-allocated returns are not explicitly modeled at this level and just get automatically
  boxed/unboxed.
  -/
  | letValues {J Q k ρ rs as h vs f t} (K : Trace → List Val → Prop)
    : ρ.evalArgs as = some vs → Impure.ValuesCall sigs Δ rs.toList f vs t K
      → (∀ t' rvs, K t' rvs → Code.Wp sigs Δ J (ρ.bindAll rs.toList rvs) t' Q k)
      → Code.Wp sigs Δ J ρ t Q (.letValues rs f as k h)
  | returnValues {Q J ρ t args h vs v}
    : ρ.evalArgs args = some vs → Val.mkUnboxedRetCtor vs = some v → Q t v
      → Code.Wp sigs Δ J ρ t Q (.returnValues args h)

inductive Impure.Code.WpJp (sigs : Sigs) (Δ : Env)
  : JEnv → ValEnv → Impure.Post → FVarId → Array (Param .impure) → Code .impure → Trace → List Val
    → Prop
  | intro {J ρ Q j ps body t vs} (Jj : Trace → List Val → Prop)
    -- Assuming that recursive calls to the current JP terminate given the pre-conditions Jj
    : (∀ t' ws, Jj t' ws → Code.WpJp sigs Δ J ρ Q j ps body t' ws)
      -- Assuming ABI compatibility
      → vs.length = ps.size → Val.HasTys ps.toList vs
      -- if executing the join point terminates with post-condition `Q`
      → Code.Wp sigs Δ (J.set j Jj) (ρ.bindAll ps.toList vs) t Q body
      -- Then we have WpJp for this join point
      → Code.WpJp sigs Δ J ρ Q j ps body t vs

end

/--
WP-based semantics for `Decl`. Given:
- the signatures `sigs` of the callable functions
- a contract environment `Δ` for the calls of the body
- a declaration `decl`
- arguments `args`
- the trace `t` before the call
- a post-condition `Q`

this predicate says that calling `decl` on `args` after `t` does not trigger UB and its segment and
result admit `Q`.
-/
def Impure.Decl.wp
    (sigs : Sigs) (Δ : Env) (decl : Decl .impure) (args : List Val) (t : Trace) (Q : Impure.Post)
    : Prop :=
  -- Input ABI compatibility
  Val.HasTys decl.params.toList args ∧ match decl.value with
    | .code c =>
      -- Calling the code has the expected post condition and holds up return type ABI
      Code.Wp sigs Δ JEnv.empty (ValEnv.empty.bindAll decl.params.toList args) t
        (fun t' r =>
          ∃ seg,
            t' = t ++ seg ∧ r.HasTy decl.type
              ∧ (∀ rl, sigs.resultLayout decl.name = some rl → r.HasResultLayout rl) ∧ Q seg r)
        c
    | .extern .. =>
      -- Calling the extern has the expected post condition and holds up return type ABI
      Impure.Call sigs Δ decl.name args t (fun t' r =>
        ∃ seg,
          t' = t ++ seg ∧ r.HasTy decl.type
            ∧ (∀ rl, sigs.resultLayout decl.name = some rl → r.HasResultLayout rl) ∧ Q seg r)

/--
The signature `sig` agrees with `decl` on what the Impure level reads: the result type and the
parameter types.
-/
def Impure.Decl.SigAgrees (sig : Signature .impure) (decl : Decl .impure) : Prop :=
  sig.type = decl.type ∧ sig.params.toList.map (·.type) = decl.params.toList.map (·.type)

/--
This predicate states partial correctness of `decls` w.r.t to a contract environment `Δ`.
It claims that assuming for each decl that its contract holds recursively, it doesn't trigger UB and
if it terminates the contract is a post-condition of that decl. Furthermore, the signatures `sigs`
agree with the declarations up to the names and borrow annotations of the parameters.
-/
def Impure.ModuleOk (sigs : Sigs) (Δ : Env) (decls : Array (Decl .impure)) : Prop :=
  (∀ decl ∈ decls, ∀ args t Q, Δ decl.name args t Q → Decl.wp sigs Δ decl args t Q)
    ∧ ∀ decl ∈ decls, ∃ sig, sigs decl.name = some sig ∧ Impure.Decl.SigAgrees sig.signature decl

/--
The contracts in `Δ` only describe calls that match the ABI given by `sigs`.
TODO: think about return types here
-/
structure TypedContracts (sigs : Sigs) (Δ : Env) : Prop where
  args
    : ∀ f args t P,
      Δ f args t P → ∀ sig, sigs f = some sig → Val.HasTys sig.signature.params.toList args

end Lean.Compiler.LCNF.Sem
