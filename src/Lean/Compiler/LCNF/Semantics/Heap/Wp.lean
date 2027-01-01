/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
import Init.Omega
import Init.Data.List.TakeDrop
import Init.Data.List.Nat.TakeDrop
public import Lean.Compiler.LCNF.Semantics.Heap.Value
public import Lean.Compiler.LCNF.Semantics.Generic.Alts
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Generic.Holds
public import Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Basic

/-!
This module defines the Heap WP-based semantics for LCNF. At this level of semantics we are
reasoning about an object-level heap state with reference counts that gets manipulated directly
with each LCNF instruction.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

/--
Post conditions for Heap-level semantics. Equivalently they describe (an overapproximation of)
the set of `Trace`, `RetVal`, `Heap` triplets that may be produced by a computation.
-/
protected abbrev Heap.Post := Impure.Trace → RetVal → Heap.State → Prop

/--
Specifications for functions. Given `spec : Heap.Spec`, `spec args t σ Q` holds iff a call with
arguments `args` after the trace `t` and heap `σ` produces a segment of events and a return value
that satisfy `Q`.
-/
protected abbrev Heap.Spec := List Val → Impure.Trace → Heap.State → Heap.Post → Prop

/--
The global environment, associating functions with their specifications.
For functions that do not exist this should simply map to the specification that is UB on all
inputs.
-/
abbrev Heap.Env := Name → Heap.Spec

/--
For each join point contains a pre-condition on the trace before a jump, the join point arguments
and the heap that is required for the body to execute without triggering UB.
-/
abbrev Heap.JEnv := FVarId → Impure.Trace → List Val → Heap.State → Prop

/-- The current assignment for let-bound variables and parameters. -/
abbrev Heap.ValEnv := FVarId → Option Val

/-- The empty `Heap.ValEnv`. -/
def Heap.ValEnv.empty : ValEnv := fun _ => none

/-- Overwrite the value of `x` with `v` in `ρ`. -/
def Heap.ValEnv.set (ρ : ValEnv) (x : FVarId) (v : Val) : ValEnv := fun y =>
  if y = x then some v else ρ y

/--
Given a list of parameters and a corresponding list of values, assign the values to the parameters
in `ρ`.
-/
def Heap.ValEnv.bindAll (ρ : ValEnv) : List (Param .impure) → List Val → ValEnv
  | p :: ps, v :: vs => (ρ.set p.fvarId v).bindAll ps vs
  | _, _ => ρ

/-- Evaluate an `Arg` in `ρ`. -/
def Heap.ValEnv.evalArg (ρ : ValEnv) : Arg .impure → Option Val
  | .erased => some .erased
  | .fvar x => ρ x

/-- Evaluate all `Arg` in `as` using `ρ`. -/
def Heap.ValEnv.evalArgs (ρ : ValEnv) (as : Array (Arg .impure)) : Option (List Val) :=
  as.toList.mapM ρ.evalArg

/-- The empty `Heap.JEnv`. -/
def Heap.JEnv.empty : JEnv := fun _ _ _ _ => False

/-- Register a pre-condition `Jj` for the join point `j` in `J`. -/
def Heap.JEnv.set (J : JEnv) (j : FVarId) (Jj : Impure.Trace → List Val → Heap.State → Prop)
    : JEnv := fun i =>
  if i = j then Jj else J i

/-- Whether `v` admits LCNF impure type `ty` at the Heap level. -/
def Heap.Val.HasTy (ty : Expr) (v : Val) : Prop :=
  match ty with
  | ImpureType.object => ∃ a, v = .ptr a
  | ImpureType.tagged => ∃ n, v = .box n
  | ImpureType.tobject => v.isObj = true
  | ImpureType.erased | ImpureType.void => v = .erased
  | ty =>
    match ScalarTy.ofExpr? ty with
    | some t => ∃ b, v = .scalar ⟨t, b⟩
    | none => False

/-- Whether a list of parameters and a list of values have matching types. -/
def Heap.Val.HasTys : List (Param .impure) → List Val → Prop
  | [], [] => True
  | p :: ps, v :: vs => v.HasTy p.type ∧ Val.HasTys ps vs
  | _, _ => False

/-- Whether `r` is allowed as per the ABI describe by `sig`. -/
def Heap.RetVal.HasABI (sig : Sig) (r : RetVal) : Prop :=
  match sig.resultLayout with
  | some rl => ∃ objs tag, r.UnpackMulti = some (objs, tag) ∧ objs.length = rl.numObjs
  | none => ∃ v, r = .single v ∧ v.HasTy sig.signature.type

/--
`f` called with `args` after the trace `t` in state `σ` in the `sigs`, `Δ` environment:
- respects the ABI declared by `sigs` for `f`
- admits post-condition `K` on `t` extended by the events emitted by the call,
  assuming that `f` respects its return value ABI
-/
protected def Heap.Call
    (sigs : Sigs) (Δ : Env) (f : Name) (args : List Val) (t : Impure.Trace) (σ : Heap.State)
    (K : Heap.Post)
    : Prop :=
  (∀ ps, sigs.params f = some ps → Val.HasTys ps.toList args)
    ∧ ∃ P,
      Δ f args t σ P
        ∧ ∀ t' r σ', P t' r σ' → (∀ sig, sigs f = some sig → r.HasABI sig) → K (t ++ t') r σ'

/-- The semantics of `Code.letValues` at the Heap level. -/
protected def Heap.ValuesCall
    (sigs : Sigs) (Δ : Env) (rs : List (Param .impure)) (f : Name) (args : List Val)
    (t : Impure.Trace) (σ : Heap.State) (K : Impure.Trace → List Val → Heap.State → Prop)
    : Prop :=
  Option.Holds do
    let rl ← sigs.resultLayout f
    Heap.Call sigs Δ f args t σ fun t' rv σ' =>
      Option.Holds do
        let (objs, _) ← rv.UnpackMulti
        let .multi rvs := rv
          | none
        return objs.length = rl.numObjs ∧ rvs.length = rs.length ∧ Val.HasTys rs rvs ∧ K t' rvs σ'

/-- The specification of `apply_exact`. -/
def Heap.ApplyExact
    (sigs : Sigs) (Δ : Env) (a : Addr) (args : List Val) (t : Impure.Trace) (σ : Heap.State)
    (K : Heap.Post)
    : Prop :=
  Option.Holds do
    let ⟨rc, .clo f _ fixed⟩ ← σ.heap a
      | none
    let K' := fun t' rv σ => rv.IsSingle ∧ K t' rv σ
    if rc = 1 then
      let σ := σ.free a
      return Heap.Call sigs Δ f (fixed ++ args) t σ K'
    else
      return ∃ σ₁ σ₂,
        σ.incAll? fixed = some σ₁ ∧ DecRef σ₁ a σ₂ ∧ Heap.Call sigs Δ f (fixed ++ args) t σ₂ K'

/-- The specification of `fix_args`. -/
def Heap.FixArgs (a : Addr) (args : List Val) (t : Impure.Trace) (σ : Heap.State) (K : Heap.Post)
    : Prop :=
  Option.Holds do
    let ⟨rc, .clo f arity fixed⟩ ← σ.heap a
      | none
    σ.alloc (.clo f arity (fixed ++ args)) fun r σ =>
      Option.Holds do
        if rc ≠ 1 then
          let σ ← σ.incAll? fixed
          ∃ σ', DecRef σ a σ' ∧ K t (.single r) σ'
        else
          let σ := σ.free a
          K t (.single r) σ

/--
The model of `lean_apply_m`. It models applying `fn` to `args` with trace `t` and heap `σ`. If
no UB is triggered the result is then passed on to the post-condition `K`.

Note that we do not currently model the entire arity machinery from `apply.cpp` but instead a
slightly simplified version here that only talks about the generic path.
-/
protected def Heap.Apply
    (sigs : Sigs) (Δ : Env) (fn : Val) (args : List Val) (t : Impure.Trace) (σ : Heap.State)
    (K : Heap.Post)
    : Prop :=
  if args.isEmpty ∨ ! args.all (·.isObj) then
    False
  else
    match fn with
    | .box _ => ∃ σ', DecAll σ args σ' ∧ K t (.single fn) σ' -- the erased proof case
    | .scalar _ => False
    | .ptr a =>
      match σ.heap a with
      | some ⟨_, .clo f arity fixed⟩ =>
        sigs.ObjConv f -- `f` must have object ABI as that is the only thing we know how to call
          ∧ if fixed.length < arity then -- can't have "overapplied stored closures"
              if arity = fixed.length + args.length then
                Heap.ApplyExact sigs Δ a args t σ K
              else if arity < fixed.length + args.length then
                let m := arity - fixed.length
                let K' := fun t newF σ =>
                  Option.Holds do
                    let .single newF := newF
                      | none
                    Heap.Apply sigs Δ newF (args.drop m) t σ K
                if args.length > closureMaxArgs then
                  Heap.ApplyExact sigs Δ a (args.take m) t σ K'
                else
                  Heap.Apply sigs Δ fn (args.take m) t σ K'
              else
                Heap.FixArgs a args t σ K
            else
              False
      | _ => False
termination_by args.length
decreasing_by all_goals (simp only [List.length_drop, List.length_take]; omega)

/-- The Heap-level semantics of `LetValue.ctor`. -/
def Heap.State.allocCtor
    (σ : Heap.State) (info : CtorInfo) (objs : List Val) (K : Val → Heap.State → Prop)
    : Prop :=
  objs.length = info.size ∧ objs.all (·.isObj) ∧ objs.length ≤ maxCtorNumObjs
    ∧ info.cidx ≤ maxCtorTag ∧ σ.alloc (.ctor (.ofInfo info objs)) K

/-- The Heap-level semantics of `LetValue.lit`. -/
def Heap.State.lit (σ : Heap.State) (l : LitValue) (K : Val → Heap.State → Prop) : Prop :=
  match l with
  | .nat n => if n ≤ maxSmallNat then K (.box n) σ else σ.alloc (.bignum n) K
  | .str s => σ.alloc (.str s) K
  | .byteArray v => σ.alloc (.sarr v.data.toList) K
  | .uint8 v => K (.scalar ⟨.uint8, v.toBitVec⟩) σ
  | .uint16 v => K (.scalar ⟨.uint16, v.toBitVec⟩) σ
  | .uint32 v => K (.scalar ⟨.uint32, v.toBitVec⟩) σ
  | .uint64 v => K (.scalar ⟨.uint64, v.toBitVec⟩) σ
  | .usize v => K (.scalar (.ofNat .usize v.toNat)) σ
  | .float v => K (.scalar ⟨.float, v.toBitVec⟩) σ
  | .float32 v => K (.scalar ⟨.float32, v.toBitVec⟩) σ

/-- The Heap-level semantics of `LetValue.box`. -/
def Heap.State.boxScalar (σ : Heap.State) (sv : ScalarVal) (K : Val → Heap.State → Prop) : Prop :=
  match sv with
  | ⟨.uint8, v⟩ | ⟨.uint16, v⟩ => K (.box v.toNat) σ
  | ⟨.uint32, v⟩ =>
    if System.Platform.numBits = 64 then
      K (.box v.toNat) σ
    else
      σ.alloc (.ctor ⟨0, [], [], (ScalarArea.empty 4).write 0 sv⟩) K
  | ⟨.usize, v⟩ => σ.alloc (.ctor ⟨0, [], [some v], .empty 0⟩) K
  | ⟨t, _⟩ => σ.alloc (.ctor ⟨0, [], [], (ScalarArea.empty t.bytes).write 0 sv⟩) K

/-- The Heap-level semantics of `LetValue.unbox`. -/
def Heap.State.unboxScalar? (σ : Heap.State) (v : Val) (t : ScalarTy) : Option Val :=
  match t, v with
  | .uint8, .box n
  | .uint16, .box n =>
    some (.scalar (.ofNat t n))
  | .uint32, .box n =>
    if System.Platform.numBits = 64 then some (.scalar (.ofNat .uint32 n)) else none
  | .uint32, v =>
    if System.Platform.numBits = 64 then none else (σ.ctorOf? v).bind (·.getScalar? 0 0 .uint32)
  | .usize, v =>
    (σ.ctorOf? v).bind fun c =>
      if c.objs = [] then (c.getUSize? 0).map fun u => .scalar ⟨.usize, u⟩ else none
  | .uint8, _
  | .uint16, _ =>
    none
  | t, v => (σ.ctorOf? v).bind (·.getScalar? 0 0 t)

/-- The Heap-level semantics of `Code.inc`. -/
def Heap.State.inc? (σ : Heap.State) (v : Val) (n : Nat) (check persistent : Bool)
    : Option Heap.State :=
  match v with
  | .box _ => if check then some σ else none
  | .ptr a =>
    match σ.heap a with
    | some ⟨0, _⟩ => some σ
    | some ⟨rc + 1, d⟩ => if persistent then none else some (σ.set a ⟨rc + 1 + n, d⟩)
    | none => none
  | .scalar _ => none

/--
Check that `objs?` is a correct annotation for the amount of object children in `d` if present.
-/
def ObjsAnnot (objs? : Option Nat) (d : ObjData) : Prop :=
  match objs?, d with
  | none, _ => True
  | some n, .ctor c => c.objs.length = n
  | some _, _ => False

/-- The Heap-level semantics of `Code.dec`. -/
def Heap.State.dec
    (σ : Heap.State) (v : Val) (n : Nat) (check persistent : Bool) (objs? : Option Nat)
    (K : Heap.State → Prop)
    : Prop :=
  match v with
  | .box _ => check = true ∧ objs? = none ∧ K σ
  | .ptr a =>
    match σ.heap a with
    | some ⟨0, d⟩ => ObjsAnnot objs? d ∧ K σ
    | some ⟨_, d⟩ => persistent = false ∧ ObjsAnnot objs? d ∧ DecRefN a n σ K
    | none => False
  | .scalar _ => False

/--
The Heap-level WP-based semantics of `LetValue`. Given:
- the signatures `sigs` of the callable functions
- a contract environment `Δ` for each callable function
- an environment of local variables `ρ`
- the expected result `type` of the `LetValue`
- a let value `v`
- the trace `t` so far
- the current heap `σ`.

this predicate says that evaluating `v` doesn't trigger UB and the trace after it and its result
admit a post-condition `K`.
-/
def Heap.LetValue.wp
    (sigs : Sigs) (Δ : Env) (ρ : ValEnv) (type : Expr) (v : LetValue .impure) (t : Impure.Trace)
    (σ : Heap.State) (K : Impure.Trace → Val → Heap.State → Prop)
    : Prop :=
  match v with
  | .lit l => σ.lit l (K t)
  | .erased => K t .erased σ
  | .fvar f as =>
    Option.Holds do
      let fn ← ρ f
      let vs ← ρ.evalArgs as
      Heap.Apply sigs Δ fn vs t σ fun t' rv σ =>
        Option.Holds do
          let .single v := rv
            | none
          K t' v σ
  | .ctor info as _ =>
    Option.Holds do
      let vs ← ρ.evalArgs as
      if info.size = 0 ∧ info.usize = 0 ∧ info.ssize = 0 then
        vs = [] ∧ K t (.box info.cidx) σ
      else
        σ.allocCtor info vs (K t)
  | .oproj i x _ =>
    Option.Holds do
      let xv ← ρ x
      let c ← σ.ctorOf? xv
      let r ← c.objs[i]?
      K t r σ
  | .uproj i x _ =>
    Option.Holds do
      let xv ← ρ x
      let c ← σ.ctorOf? xv
      let u ← c.getUSize? i
      K t (.scalar ⟨.usize, u⟩) σ
  | .sproj n off x _ =>
    Option.Holds do
      let st ← ScalarTy.ofExpr? type
      let xv ← ρ x
      let c ← σ.ctorOf? xv
      let r ← c.getScalar? n off st
      K t r σ
  | .fap f as _ =>
    Option.Holds do
      let vs ← ρ.evalArgs as
      -- TODO
      match vs, σ.globals f with
      | [], some v => K t v σ
      | _, _ =>
        Heap.Call sigs Δ f vs t σ fun t' rv σ =>
          match sigs.resultLayout f with
          | none =>
            Option.Holds do
              let .single v := rv
                | none
              K t' v σ
          | some rl =>
            Option.Holds do
              let (objs, tag) ← rv.UnpackMulti
              objs.length = rl.numObjs
                ∧ σ.alloc (.ctor { tag, objs, usizes := [], scalars := .empty 0 }) (K t')
  | .pap f as _ =>
    Option.Holds do
      let a ← (sigs.params f).map (·.size)
      let vs ← ρ.evalArgs as
      vs.length < a ∧ vs.all (·.isObj) ∧ σ.alloc (.clo f a vs) (K t)
  | .reset n x _ =>
    Option.Holds do
      let .ptr a ← ρ x
        | none
      let ⟨rc, .ctor c⟩ ← σ.heap a
        | none
      n = c.objs.length
        ∧ if rc = 1 then
            ReleaseFields a (List.range n) σ (K t (.ptr a))
          else
            ∃ σ', DecRef σ a σ' ∧ K t .erased σ'
  | .reuse x info updateHeader as _ =>
    Option.Holds do
      let vs ← ρ.evalArgs as
      match ← ρ x with
      | .box _ => σ.allocCtor info vs (K t)
      | .ptr a =>
        let ⟨rc, .ctor c⟩ ← σ.heap a
          | none
        -- TODO: shared ctor pre-condition
        vs.length = info.size ∧ vs.all (·.isObj) ∧ info.cidx ≤ maxCtorTag
          ∧ c.objs.length = info.size ∧ c.usizes.length = info.usize ∧ c.scalars.size = info.ssize
          ∧ (updateHeader = false → c.tag = info.cidx)
          ∧ K t (.ptr a) (σ.set a ⟨rc, .ctor { c with tag := info.cidx, objs := vs }⟩)
      | _ => False
  | .box ty x _ =>
    Option.Holds do
      let .scalar sv ← ρ x
        | none
      let st ← ScalarTy.ofExpr? ty
      sv.1 = st ∧ σ.boxScalar sv (K t)
  | .unbox x _ =>
    Option.Holds do
      let xv ← ρ x
      let st ← ScalarTy.ofExpr? type
      let r ← σ.unboxScalar? xv st
      K t r σ
  | .isShared x _ =>
    Option.Holds do
      let .ptr a ← ρ x
        | none
      let o ← σ.heap a
      K t (.bool (o.rc != 1)) σ
  | .proj .. | .const .. => False

open Classical in
/-- The Heap-level semantics of return. -/
noncomputable def Heap.Return
    (v : Val) (rl? : Option ResultLayout) (σ : Heap.State) (K : RetVal → Heap.State → Prop)
    : Prop :=
  Option.Holds do
    match rl? with
    | none => K (.single v) σ
    | some rl =>
      let .ptr a := v
        | none
      let ctor ← σ.ctorOf? v
      if ctor.objs.length = rl.numObjs ∧ ctor.objs ≠ [] ∧ ctor.tag ≤ maxCtorTag ∧ ctor.usizes = []
          ∧ ctor.scalars.size = 0 then
        let σ ← σ.incAll? ctor.objs
        ∃ σ',
          DecRef σ a σ' ∧ K (.multi (ctor.objs ++ [.scalar ⟨.uint8, BitVec.ofNat _ ctor.tag⟩])) σ'
      else
        False

mutual

/-- TODO -/
inductive Heap.Code.Wp (sigs : Sigs) (Δ : Env) (rl? : Option ResultLayout)
  : JEnv → ValEnv → Impure.Trace → Heap.Post → Code .impure → Heap.State → Prop
  | let {J ρ t Q decl k σ} (K : Impure.Trace → Val → Heap.State → Prop)
    : LetValue.wp sigs Δ ρ decl.type decl.value t σ K → (∀ t' r σ', K t' r σ' → r.HasTy decl.type)
      → (∀ t' r σ', K t' r σ' → Code.Wp sigs Δ rl? J (ρ.set decl.fvarId r) t' Q k σ')
      → Code.Wp sigs Δ rl? J ρ t Q (.let decl k) σ
  | jp {J ρ t Q j n ps ty body k σ} (Jj : Impure.Trace → List Val → Heap.State → Prop)
    : (∀ t' vs σ', Jj t' vs σ' → Code.WpJp sigs Δ rl? J ρ Q j ps body t' vs σ')
      → Code.Wp sigs Δ rl? (J.set j Jj) ρ t Q k σ
      → Code.Wp sigs Δ rl? J ρ t Q (.jp ⟨j, n, ps, ty, body⟩ k) σ
  | jmp {J ρ t Q j as vs σ}
    : ρ.evalArgs as = some vs → J j t vs σ → Code.Wp sigs Δ rl? J ρ t Q (.jmp j as) σ
  | cases {J ρ t Q tn rt d alts dv tag k σ}
    : ρ d = some dv → σ.tag? dv = some tag → selectAlt tag alts = some k
      → Code.Wp sigs Δ rl? J ρ t Q k σ
      → Code.Wp sigs Δ rl? J ρ t Q (.cases ⟨tn, rt, d, ⟨alts⟩⟩) σ
  | ret {J ρ t Q x v σ}
    : ρ x = some v → Heap.Return v rl? σ (Q t) → Code.Wp sigs Δ rl? J ρ t Q (.return x) σ
  | oset {J ρ t Q x i y k h σ xv yv σ'}
    : ρ x = some xv → ρ.evalArg y = some yv → σ.modifyCtor? xv (·.setObj? i yv) = some σ'
      → Code.Wp sigs Δ rl? J ρ t Q k σ'
      → Code.Wp sigs Δ rl? J ρ t Q (.oset x i y k h) σ
  | uset {J ρ t Q x i y k h σ xv yv σ'}
    : ρ x = some xv → ρ y = some yv → σ.modifyCtor? xv (·.setUSize? i yv) = some σ'
      → Code.Wp sigs Δ rl? J ρ t Q k σ'
      → Code.Wp sigs Δ rl? J ρ t Q (.uset x i y k h) σ
  | sset {J ρ t Q x n off y ty k h σ xv yv st σ'}
    : ρ x = some xv → ρ y = some yv → ScalarTy.ofExpr? ty = some st
      → σ.modifyCtor? xv (·.setScalar? n off st yv) = some σ' → Code.Wp sigs Δ rl? J ρ t Q k σ'
      → Code.Wp sigs Δ rl? J ρ t Q (.sset x n off y ty k h) σ
  | setTag {J ρ t Q x cidx k h σ xv σ'}
    : ρ x = some xv → σ.modifyCtor? xv (·.setTag? cidx) = some σ' → Code.Wp sigs Δ rl? J ρ t Q k σ'
      → Code.Wp sigs Δ rl? J ρ t Q (.setTag x cidx k h) σ
  | inc {J ρ t Q x n c p k h σ xv σ'}
    : ρ x = some xv → σ.inc? xv n c p = some σ' → Code.Wp sigs Δ rl? J ρ t Q k σ'
      → Code.Wp sigs Δ rl? J ρ t Q (.inc x n c p k h) σ
  | dec {J ρ t Q x n c p o k h σ xv} (K : Heap.State → Prop)
    : ρ x = some xv → σ.dec xv n c p o K → (∀ σ', K σ' → Code.Wp sigs Δ rl? J ρ t Q k σ')
      → Code.Wp sigs Δ rl? J ρ t Q (.dec x n c p o k h) σ
  | delBox {J ρ t Q x k h σ m}
    : ρ x = some (.box m) → Code.Wp sigs Δ rl? J ρ t Q k σ
      → Code.Wp sigs Δ rl? J ρ t Q (.del x k h) σ
  | delPtr {J ρ t Q x k h σ a c}
    : ρ x = some (.ptr a) → σ.heap a = some ⟨1, .ctor c⟩ → Code.Wp sigs Δ rl? J ρ t Q k (σ.free a)
      → Code.Wp sigs Δ rl? J ρ t Q (.del x k h) σ
  | letValues {J ρ t Q rs f as k h vs σ} (K : Impure.Trace → List Val → Heap.State → Prop)
    : ρ.evalArgs as = some vs → Heap.ValuesCall sigs Δ rs.toList f vs t σ K
      → (∀ t' rvs σ', K t' rvs σ' → Code.Wp sigs Δ rl? J (ρ.bindAll rs.toList rvs) t' Q k σ')
      → Code.Wp sigs Δ rl? J ρ t Q (.letValues rs f as k h) σ
  | returnValues {J ρ t Q args h vs rl rv σ}
    : rl? = some rl → ρ.evalArgs args = some vs → vs.length = rl.numObjs + 1
      → RetVal.PackMulti vs = some rv → Q t rv σ
      → Code.Wp sigs Δ rl? J ρ t Q (.returnValues args h) σ

inductive Heap.Code.WpJp (sigs : Sigs) (Δ : Env) (rl? : Option ResultLayout)
  : JEnv → ValEnv → Heap.Post → FVarId → Array (Param .impure) → Code .impure → Impure.Trace
    → List Val → Heap.State
    → Prop
  | intro {J ρ Q j ps body t vs σ} (Jj : Impure.Trace → List Val → Heap.State → Prop)
    : (∀ t' ws σ', Jj t' ws σ' → Code.WpJp sigs Δ rl? J ρ Q j ps body t' ws σ')
      → vs.length = ps.size → Val.HasTys ps.toList vs
      → Code.Wp sigs Δ rl? (J.set j Jj) (ρ.bindAll ps.toList vs) t Q body σ
      → Code.WpJp sigs Δ rl? J ρ Q j ps body t vs σ

end

/--
WP-based semantics for `Decl`. Given:
- the signatures `sigs` of the callable functions
- a contract environment `Δ` for the calls of the body
- a declaration `decl`
- arguments `args`
- the trace `t` before the call
- the current heap `σ`
- a post-condition `Q`

this predicate says that calling `decl` on `args` after `t` does not trigger UB and its segment and
result admit `Q`.
-/
def Heap.Decl.wp
    (sigs : Sigs) (Δ : Env) (decl : Decl .impure) (args : List Val) (t : Impure.Trace)
    (σ : Heap.State) (Q : Heap.Post)
    : Prop :=
  Val.HasTys decl.params.toList args ∧ match decl.value with
    | .code c =>
      Code.Wp sigs Δ (sigs.resultLayout decl.name) JEnv.empty
        (ValEnv.empty.bindAll decl.params.toList args) t
        (fun t' r σ' =>
          ∃ seg, t' = t ++ seg ∧ (∀ sig, sigs decl.name = some sig → r.HasABI sig) ∧ Q seg r σ')
        c σ
    | .extern .. =>
      Heap.Call sigs Δ decl.name args t σ (fun t' r σ' =>
        ∃ seg, t' = t ++ seg ∧ (∀ sig, sigs decl.name = some sig → r.HasABI sig) ∧ Q seg r σ')

/--
The signature `sig` agrees with `decl` on what the Heap level reads:
- result type
- parameter types and borrow annotations
-/
def Heap.Decl.SigAgrees (sig : Signature .impure) (decl : Decl .impure) : Prop :=
  sig.type = decl.type ∧ sig.params.toList.map (·.type) = decl.params.toList.map (·.type)
    ∧ sig.params.toList.map (·.borrow) = decl.params.toList.map (·.borrow)

/--
This predicate states partial correctness of `decls` w.r.t to a contract environment `Δ`.
It claims that assuming for each decl that its contract holds recursively, it doesn't trigger UB and
if it terminates the contract is a post-condition of that decl. Furthermore, the signatures `sigs`
agree with the declarations.
-/
def Heap.ModuleOk (sigs : Sigs) (Δ : Env) (decls : Array (Decl .impure)) : Prop :=
  (∀ decl ∈ decls, ∀ args t σ Q, Δ decl.name args t σ Q → Decl.wp sigs Δ decl args t σ Q)
    ∧ ∀ decl ∈ decls, ∃ sig, sigs decl.name = some sig ∧ Heap.Decl.SigAgrees sig.signature decl

end Lean.Compiler.LCNF.Sem
