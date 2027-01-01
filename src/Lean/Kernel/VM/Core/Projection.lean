/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.InputSlot
import all Lean.Kernel.VM.Core.Emit
import all Std.Data.TreeMap.Lemmas
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Refinement.Closed
import all Std.Data.TreeMap.Basic
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.TransportRule
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec

/-! Resolve a projection when its receiver reduces to a constructor. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls}

def definitionAt? (env : Decls) (n : Name) (k : Nat)
    (found : Option ConstantInfo) (lookup : env.find? n = found) :
    Option {d : DefinitionVal // SafeDefinition (context env) n k d} :=
  match prim : Spec.primitive? env 134217728 n k with
  | none =>
    match found with
    | some (.defnInfo d) =>
      match safe : d.safety with
      | .safe =>
        if eq : d.levelParams.length = k then some ⟨d, prim, lookup, eq, safe⟩ else none
      | _ => none
    | _ => none
  | _ => none

def definition? (env : Decls) (n : Name) (k : Nat) :
    Option {d : DefinitionVal // SafeDefinition (context env) n k d} :=
  definitionAt? env n k (env.find? n) rfl

structure Reduced (env : Decls) (source : Locals → Spec.Term) where
  expr : Expr
  valid : ∀ ρ : Locals, Reduces (context env) (source ρ) (ρ.read expr)

-- Projection commutes with substitution when the result constructor is visible.
def exposed (env : Decls) (ind : Name) : Nat → Expr → Bool
  | 0, _ => false
  | k+1, .letE _ _ _ b _ => exposed env ind k b
  | _+1, e => Id.run do
    let .const n _ := e.getAppFn | return false
    let some (.ctorInfo info) := env.find? n | return false
    return info.induct == ind

-- A recursor at the head blocks field selection for every substitution.
-- Check the uninstantiated body before copying its arguments.
def blockedProjection (env : Decls) : Nat → Expr → Bool
  | 0, _ => false
  | k+1, e =>
    match e.getLambdaBody.getAppFn with
    | .proj _ _ a | .letE _ _ _ a _ => blockedProjection env k a
    | .const n _ =>
      match env.find? n with
      | some (.defnInfo d) => blockedProjection env k d.value
      | some (.recInfo _) => n != ``Eq.rec
      | _ => false
    | _ => false

-- A nested projection can expose another receiver. Bound the total number of
-- reductions while following a path through an instance dictionary.
def fieldOf (env : Decls) : (ind : Name) → (i : Nat) →
    Nat → (e : Expr) → StateT Nat Option (Reduced env fun ρ => .proj ind i (ρ.read e))
  | _, _, 0, _ => failure
  | ind, i, fuel+1, e => do
    let left+1 ← get | failure
    set left
    match he : e with
    | .letE _ _ a b _ =>
      if exposed env ind fuel b then
        let r ← fieldOf env ind i fuel b
        let some y := Inline.instantiate r.expr a | failure
        return ⟨y.expr,fun ρ => by
          subst e
          have h : ρ.read y.expr = (ρ.bind a).read r.expr := y.valid ρ
          rw [h]
          exact (Reduces.project (Reduces.letE (ρ := ρ)) ind i).trans (r.valid (ρ.bind a))⟩
      let some x := Inline.instantiate b a | failure
      let r ← fieldOf env ind i fuel x.expr
      return ⟨r.expr, fun ρ => by
        subst e
        have h : ρ.read x.expr = (ρ.bind a).read b := x.valid ρ
        refine Reduces.trans (Reduces.project (Reduces.letE (ρ := ρ)) ind i) ?_
        rw [← h]
        exact r.valid ρ⟩
    | _ => pure ()
    match site e [] with
    | ⟨.proj s j a,args,source⟩ => do
      let x ← fieldOf env s j fuel a
      let some y := beta x.expr args | failure
      let r ← fieldOf env ind i fuel y.expr
      return ⟨r.expr,fun ρ => by
        have src : ρ.read e = apps (.proj s j (ρ.read a)) (args.map ρ.read) := source ρ
        rw [src]
        have step := ((x.valid ρ).applyMany (args.map ρ.read)).trans (y.valid ρ)
        exact (step.project ind i).trans (r.valid ρ)⟩
    -- A constructor eliminator casts its minor between equal literal tags.
    -- Reducing this cast exposes the function stored in the wrapper.
    | ⟨.const ``Eq.rec [_,_],[α,.lit (.natVal a),motive,minor,.lit (.natVal b),pf],source⟩ => do
      if ok : Spec.hasEqRec env ∧ a = b then
        let r ← fieldOf env ind i fuel minor
        return ⟨r.expr,fun ρ => by
          have src : ρ.read e = apps (.const ``Eq.rec 2)
              [ρ.read α,.lit (.natVal a),ρ.read motive,ρ.read minor,.lit (.natVal b),ρ.read pf] := source ρ
          have step : Reduces (context env) (ρ.read e) (ρ.read minor) := by
            rw [src]
            exact Transport.reduce (v := .nat a) (w := .nat b) ok.1 ⟨1,rfl⟩ ⟨1,rfl⟩
              (by simp [Spec.compareHead,ok.2])
          exact (step.project ind i).trans (r.valid ρ)⟩
      else failure
    | ⟨.const n us,args,source⟩ => do
      match lookup : env.find? n with
      | some (.ctorInfo info) =>
        let fields := args.drop info.numParams
        match field : fields[i]? with
        | none => failure
        | some x =>
          if ok : info.induct = ind ∧ info.levelParams.length = us.length ∧
              info.numParams ≤ args.length ∧ fields.length = info.numFields ∧
              Spec.primitive? env 134217728 n us.length = none then
            return ⟨x, fun ρ => by
              refine Reduces.proj (n := n) (fields := fields.map ρ.read) (info := info)
                ?_ lookup ok.1 (by rw [List.getElem?_map,field]; rfl)
              have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
              have len : ((args.take info.numParams).map ρ.read).length = info.numParams := by
                rw [List.length_map,List.length_take,Nat.min_eq_left ok.2.2.1]
              have ret := Returns.ctor (c := context env) (fields := fields.map ρ.read)
                (info := info) (n := n) ok.2.2.2.2 lookup ok.2.1 len (by rw [List.length_map,ok.2.2.2.1])
              rw [src]; unfold fields at ret ⊢
              rw [← List.map_append,List.take_append_drop] at ret
              exact ret⟩
          else failure
      | _ =>
        let some ⟨d,h⟩ := definition? env n us.length | failure
        if empty : args = [] then
          -- A constant has the same interpretation in every frame.
          -- Only close the selected field at the end of the alias chain.
          match alias : d.value with
          | .const m vs =>
            let r ← fieldOf env ind i fuel (.const m vs)
            return ⟨r.expr,fun ρ => by
              have src : ρ.read e = .const n us.length := by simpa [empty,apps,Locals.read,Spec.read] using source ρ
              have step := h.unfold
              rw [alias] at step
              change Reduces _ (.proj ind i (ρ.read e)) _
              rw [src]
              exact (step.project ind i).trans (r.valid ρ)⟩
          | _ => pure ()
          let r ← fieldOf env ind i fuel d.value
          let some z := Inline.close r.expr | failure
          return ⟨z.expr,fun ρ => by
            have src : ρ.read e = .const n us.length := by simpa [empty,apps,Locals.read,Spec.read] using source ρ
            have eq : ρ.read z.expr = Locals.empty.read r.expr := z.valid ρ
            change Reduces _ (.proj ind i (ρ.read e)) _
            rw [src,eq]
            exact (h.unfold.project ind i).trans (r.valid .empty)⟩
        -- For a visible constructor, select the field before substituting the
        -- parameters through the entire instance dictionary.
        match sat : DirectMinor.peel args.length d.value with
        | some body =>
          if exposed env ind fuel body then
            let r ← fieldOf env ind i fuel body
            let xs := args.reverse
            let some z := Inline.translate (fun ρ => Batch.bindings ρ .empty xs) 0
                (Batch.substitute false xs xs.toArray rfl) r.expr 0 | failure
            return ⟨z.expr,fun ρ => by
              have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
              have eq : ρ.read z.expr = (Batch.bindings ρ .empty xs).read r.expr := z.valid ρ
              have step := (h.unfold.applyMany _).trans (Reduces.betaMany (DirectMinor.peelBeta sat ρ .empty))
              change Reduces _ (.proj ind i (ρ.read e)) _
              rw [src,eq]
              exact (step.project ind i).trans (r.valid _)⟩
        | none => pure ()
        guard (!blockedProjection env 8 d.value)
        let some z := instantiate d.value args | failure
        let r ← fieldOf env ind i fuel z.expr
        return ⟨r.expr, fun ρ => by
          have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
          have step := (h.unfold.applyMany (args.map ρ.read)).trans (z.valid ρ)
          change Reduces _ (.proj ind i (ρ.read e)) _
          rw [src]
          exact (step.project ind i).trans (r.valid ρ)⟩
    | _ => failure

abbrev Fields (env : Decls) := Std.TreeMap UInt64 (FieldEntry env)

-- Keep a dictionary's parameters abstract through a path of saturated
-- projections. The selected field alone needs substitution.
structure Receiver (env : Decls) (e : Expr) where
  args : List Expr
  body : Expr
  valid : ∀ ρ : Locals, Reduces (context env) (ρ.read e) ((Batch.bindings ρ .empty args).read body)

def openReceiver (env : Decls) : Nat → (e : Expr) → Option (Receiver env e)
  | 0, _ => none
  | k+1, e => do
    let ⟨.const n us,args,source⟩ := site e [] | none
    let ⟨d,h⟩ ← definition? env n us.length
    match sat : DirectMinor.peel args.length d.value with
    | some body =>
      have step (ρ : Locals) : Reduces (context env) (ρ.read e)
          ((Batch.bindings ρ .empty args.reverse).read body) := by
        have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
        rw [src]
        exact (h.unfold.applyMany _).trans (Reduces.betaMany (DirectMinor.peelBeta sat ρ .empty))
      match hp : body with
      | .proj ind i (.bvar 0) =>
        match hit : args.getLast? with
        | some a =>
          let r ← openReceiver env k a
          return ⟨r.args,.proj ind i r.body,fun ρ => by
            have head : Reduces (context env) (ρ.read e) (.proj ind i (ρ.read a)) := by
              simpa [hp,Locals.read,Spec.read,Batch.bindingAt,← List.head?_eq_getElem?,hit] using step ρ
            exact head.trans ((r.valid ρ).project ind i)⟩
        | _ => none
      | _ =>
        guard (!args.isEmpty && body.isApp && body.getAppFn.isConst)
        return ⟨args.reverse,body,step⟩
    | _ => none

def throughFields (env : Decls) (ind : Name) (i : Nat) (a : Expr) :
    Option (Reduced env fun ρ => .proj ind i (ρ.read a)) := do
  guard (a.isApp && a.appArg!.isApp)
  let r ← openReceiver env 8 a
  guard r.body.isProj
  let field ← (fieldOf env ind i 64 r.body).run' 64
  let z ← Inline.translate (fun ρ => Batch.bindings ρ .empty r.args) 0
    (Batch.substitute false r.args r.args.toArray rfl) field.expr 0
  return ⟨z.expr,fun ρ => by
    have eq : ρ.read z.expr = (Batch.bindings ρ .empty r.args).read field.expr := z.valid ρ
    rw [eq]
    exact ((r.valid ρ).project ind i).trans (field.valid _)⟩

structure Method (env : Decls) (imports : SavedMethods) (source : Locals → Spec.Term) where
  expr : Expr
  valid : MethodsOk env imports → ∀ ρ : Locals, Reduces (context env) (source ρ) (ρ.read expr)

-- Only the method is shared. Each occurrence supplies its own arguments.
def cachedField (env : Decls) (imports : SavedMethods) (fields : Fields env)
    (ind : Name) (i : Nat) (a : Expr) :
    Option (Fields env × Method env imports fun ρ => .proj ind i (ρ.read a)) := do
  let reuse (v : SavedMethod) (valid : MethodsOk env imports → ∀ ρ : Locals,
      Reduces (context env) (.proj v.ind v.index (ρ.read v.receiver)) (ρ.read v.field)) :
      Option (Method env imports fun ρ => .proj ind i (ρ.read a)) :=
    if ok : ind = v.ind ∧ i = v.index ∧ Closed.same a v.receiver then
      some ⟨v.field,fun cert ρ => by
        have h : ρ.read a = ρ.read v.receiver := Closed.same_agree ok.2.2 0 ρ.subst
        rw [ok.1,ok.2.1,h]
        exact valid cert ρ⟩
    else none
  let key := mixHash a.hash (mixHash ind.hash i.toUInt64)
  if let some v := fields[key]? then
    if let some m := reuse v.toSavedMethod (fun _ => v.valid) then return (fields,m)
  match hit : imports[key]? with
  | some v => if let some m := reuse v (fun h => h hit) then return (fields,m)
  | none => pure ()
  let r ← throughFields env ind i a <|> (fieldOf env ind i 64 a).run' 64
  return (fields.insert key ⟨⟨ind,i,a,r.expr⟩,r.valid⟩,⟨r.expr,fun _ => r.valid⟩)

def projectField (env : Decls) (fields : Fields env)
    (ind : Name) (i : Nat) (a : Expr) :
    Option (Fields env × Reduced env fun ρ => .proj ind i (ρ.read a)) := do
  let (fs,m) ← cachedField env {} fields ind i a
  return (fs,⟨m.expr,m.valid (by intro i v h; simp at h)⟩)

structure Occurrences where
  repeated : Bool := false
  used : Nat := 0
  visits : Std.HashMap (Expr × Nat) Bool := {}

-- Count all candidate binders together. Visit shared subexpressions twice
-- at each depth, since a second occurrence matters but a third cannot.
def collectUses (candidates : Nat) (depth : Nat) (e : @& Expr)
    (s : Occurrences) : Occurrences := Id.run do
  if s.repeated then return s
  unless e.hasLooseBVars do return s
  let mut s := s
  -- Memoize branching nodes. A linear spine alone cannot duplicate work.
  let branch := match e with
    | .app f x | .letE _ _ f x _ => f.data.approxDepth > 6 && x.data.approxDepth > 6
    | _ => false
  if branch then
    let key := (e,depth)
    match s.visits[key]? with
    | some true => return s
    | found => s := {s with visits := s.visits.insert key found.isSome}
  match e with
  | .bvar i =>
    if i < depth then
      let j := depth - 1 - i
      if candidates.testBit j then
        if s.used.testBit j then return {s with repeated := true}
        return {s with used := s.used ||| (1 <<< j)}
    return s
  | .app f x =>
    let isDecide := match f with
      | .app (.const n _) _ => n == ``Decidable.decide
      | _ => false
    collectUses candidates depth x (if isDecide then s else collectUses candidates depth f s)
  | .letE _ _ x b _ => collectUses candidates (depth+1) b (collectUses candidates depth x s)
  | .lam _ _ b _ => collectUses candidates (depth+1) b s
  | .proj _ _ x | .mdata _ x => collectUses candidates depth x s
  | _ => return s

def countUses (candidates depth : Nat) (e : @& Expr)
    (s : Occurrences) : Option Occurrences :=
  let s := collectUses candidates depth e s
  if s.repeated then none else some s

@[inline] def repeats (f : @& Expr) (args : @& List Expr) (candidate : Expr → Expr → Bool) : Bool :=
  collect f args 0 0
where
  @[specialize] collect : (@& Expr) → (@& List Expr) → Nat → Nat → Bool
    | .lam _ dom body _, arg :: rest, d, mask =>
      collect body rest (d+1) (if candidate dom arg then mask ||| (1 <<< d) else mask)
    | body, _, d, mask => mask != 0 && (countUses mask d body {}).isNone

structure ProjectionArgs (f : Expr) (args : List Expr) where
  ind : Name
  index : Nat
  obj : Expr
  rest : List Expr
  valid : ∀ {c : Refinement.Context} (ρ σ : Locals), Reduces c
    (apps (σ.read f) (args.map ρ.read)) (apps (.proj ind index (ρ.read obj)) (rest.map ρ.read))

-- Peel parameters and the receiver together. A method can have
-- additional arguments after the receiver.
def projectionArgs (f : @& Expr) (args : @& List Expr) :
    Option (ProjectionArgs f args) :=
  match f,args with
  | .lam _ _ (.proj ind i (.bvar 0)) _,a::xs =>
    some ⟨ind,i,a,xs,fun ρ _ => (Reduces.beta (ρ.read_closed a)).applyMany (xs.map ρ.read)⟩
  | .lam _ _ body _,a::xs => do
    let p ← projectionArgs body xs
    return ⟨p.ind,p.index,p.obj,p.rest,fun ρ σ => by
      refine ((Reduces.beta (ρ.read_closed a)).applyMany (xs.map ρ.read)).trans ?_
      exact p.valid ρ (σ.push (ρ.read a) (ρ.read_closed a))⟩
  | _,_ => none

-- A constant receiver allows a large field to be compiled in the
-- declaration's empty frame, without substituting through its contents.
def constantProjection (env : Decls) {n : Name} {k : Nat} {d : DefinitionVal}
    (h : SafeDefinition (context env) n k d) {args : List Expr} (p : ProjectionArgs d.value args) :
    Option {x : Expr // ∀ ρ : Locals,
      Reduces (context env) (apps (.const n k) (args.map ρ.read)) (Locals.empty.read x)} := do
  let ⟨s,i,.const m us,[],rule⟩ := p | none
  let ⟨b,red⟩ ← definition? env m us.length
  guard (b.value.approxDepth ≥ 16)
  let r ← (fieldOf env s i 64 b.value).run' 64
  guard (r.expr.approxDepth ≥ 16 && !r.expr.hasLooseBVars && (r.expr.isLet || r.expr.isApp))
  return ⟨r.expr,fun ρ => ((h.unfold.applyMany _).trans (rule ρ .empty)).trans
    ((red.unfold.project s i).trans (r.valid .empty))⟩

def cachedMethod (env : Decls) (imports : SavedMethods) (fields : Fields env)
    {n : Name} {k : Nat} {d : DefinitionVal} (h : SafeDefinition (context env) n k d)
    {args : List Expr} (p : ProjectionArgs d.value args) :
    Option (Fields env × Method env imports fun ρ => apps (.const n k) (args.map ρ.read)) := do
  let ⟨s,i,a,xs,rule⟩ := p
  have step (ρ : Locals) : Reduces (context env) (apps (.const n k) (args.map ρ.read))
      (apps (.proj s i (ρ.read a)) (xs.map ρ.read)) :=
    (h.unfold.applyMany _).trans (rule ρ .empty)
  if hx : xs = [] then
    have step (ρ : Locals) : Reduces (context env) (apps (.const n k) (args.map ρ.read))
        (.proj s i (ρ.read a)) := by subst xs; exact step ρ
    unless a.isBVar do
      if let some (fs,field) := cachedField env imports fields s i a then
        return (fs,⟨field.expr,fun valid ρ => (step ρ).trans (field.valid valid ρ)⟩)
    return (fields,⟨.proj s i a,fun _ => step⟩)
  let (fields,field) ← cachedField env imports fields s i a
  -- A method can read several fields of the same result. Substitution
  -- would evaluate its operand once per field, even for recursive calls.
  let z ←
    if repeats field.expr xs (fun dom arg =>
        !dom.isForall && !dom.isSort && arg.isApp) then
      pure (⟨xs.foldl Expr.app field.expr,fun ρ => by rw [readApps]; exact .refl⟩ :
        Expansion fun ρ => apps (ρ.read field.expr) (xs.map ρ.read))
    else beta field.expr xs
  return (fields,⟨z.expr,fun valid ρ => (step ρ).trans
    (((field.valid valid ρ).applyMany (xs.map ρ.read)).trans (z.valid ρ))⟩)

def unfoldHead (env : Decls) (e : Expr)
    (allow : DefinitionVal → Bool := fun _ => true) :
    Option (Reduced env fun ρ => ρ.read e) := do
  let ⟨.const n us,args,source⟩ := site e [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  guard (allow d)
  let app ← instantiate d.value args
  return ⟨app.expr,fun ρ => by
    have eq : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
    rw [eq]
    exact (h.unfold.applyMany _).trans (app.valid ρ)⟩

def projectMethod (env : Decls) (fields : Fields env)
    {n : Name} {k : Nat} {d : DefinitionVal} (h : SafeDefinition (context env) n k d) (args : List Expr) :
    Option (Fields env × Reduced env fun ρ => apps (.const n k) (args.map ρ.read)) := do
  let (fs,m) ← cachedMethod env {} fields h (← projectionArgs d.value args)
  return (fs,⟨m.expr,m.valid (by intro i v h; simp at h)⟩)

end Lean.Kernel.VM.Core
