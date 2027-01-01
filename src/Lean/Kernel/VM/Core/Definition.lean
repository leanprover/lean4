/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Std.Data.HashSet.Basic
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.InputSlot
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Accumulator
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.KnownCase
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Cases
import all Lean.Kernel.VM.Core.Select
import all Lean.Kernel.VM.Core.Search
import all Lean.Kernel.VM.Core.Loop
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Prefix
import all Lean.Kernel.VM.Core.Fuse
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.ProofField
import all Lean.Kernel.VM.Core.Carrier
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Maker
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Spec

/-! Compile a saturated application of a safe definition. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

-- A nonzero loose variable range witnesses its highest index. Try a
-- short path without building the visited set for a full traversal.
def binderUsed (e : Expr) (i : Nat) : Bool :=
  if i ≥ 2^32 then false else
  match go 128 e i.toUInt32 with
  | 0 => e.hasLooseBVar i
  | 1 => true
  | _ => false
where
  -- Return 1 on a hit, 0 at the limit, or the remaining budget.
  go (k : UInt32) (e : @& Expr) (i : UInt32) : UInt32 :=
    if k ≤ 1 then k else
    if k == 2 then 0 else
    if e.data.looseBVarRange ≤ i then k-1 else
    if e.data.looseBVarRange == i + 1 then 1 else
    match e with
    | .app f x => go (go (k-1) x i) f i
    | .lam _ a b _ | .forallE _ a b _ => go (go (k-1) b (i+1)) a i
    | .mdata _ b | .proj _ _ b => go (k-1) b i
    | .letE _ a x b _ => go (go (go (k-1) x i) a i) b (i+1)
    | _ => k-1

structure Frame (env : Decls) (Γ Δ : List Slot) (fn : Expr)
    (args : List Expr) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  codes : List Code
  slots : List Slot
  body : Expr
  grows : Extends ds decls
  size : codes.length = args.length
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Bindings (contextAt env p) p Γ Δ fn codes args slots body

-- Constructor parameters do not determine the representation of the fields.
-- Defer choosing that representation until the constructor is applied.
structure Argument (env : Decls) (Γ : List Slot) (e : Expr)
    (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  slot : Slot
  grows : Extends ds decls
  sound : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Parameter (contextAt env p) p Γ code e slot

def maker (next : Lower env) {e : Expr} (ds : DeclBuffer env) :
    Option (Argument env Γ e ds) := do
  match (dependent := true) e with
  | .bvar i =>
    match lookup : Γ[i]? with
    | some (.maker n tag k) =>
      return ⟨ds,.var (Γ.length-1-i),.maker n tag k,.refl,fun _ _ _ => .var rfl lookup⟩
    | _ => none
  | e =>
    let ⟨.const n us,args,shape⟩ := site e [] | none
    match prim : Spec.primitive? env 134217728 n us.length, lookup : env.find? n with
    | none, some (.ctorInfo info) =>
      if ok : info.levelParams.length = us.length ∧ args.length = info.numParams ∧ info.numFields ≠ 0 then
        let parts ← items next Γ info.numParams none args ds
        if size : parts.codes.length = info.numParams then
          let arity := info.numParams+info.numFields
          let r := parts.decls.intern (.ctor n arity info.cidx info.numParams)
            ⟨n,arity,0,0,.ctor info.cidx info.numParams,false⟩ rfl
          return ⟨r.table,.call r.id parts.codes.toArray,
            .maker n info.cidx info.numFields,parts.grows.trans r.grows,by
              intro p view keep
              obtain ⟨lt,atIndex⟩ := r.atIndex keep
              have link : RecordLayout (contextAt env p) p r.id n us.length info.cidx
                  info.numParams (info.numParams+info.numFields) :=
                ⟨lt,by rw [atIndex],by rw [atIndex],by rw [atIndex],prim,info,lookup,ok.1,rfl,rfl⟩
              exact Parameter.maker (k := us.length) (es := args) (params := parts.types)
                (fun ρ => shape ρ) link ok.2.2
                (by rw [List.toList_toArray]; exact parts.valid p view (r.grows.trans keep))
                ok.2.1 (by rw [List.size_toArray,size])⟩
        else none
      else none
    | _,_ => none

def Argument.ofOutput {e} (x : Output env Γ e ds) : Argument env Γ e ds :=
  ⟨x.decls,x.code,x.result.slot,x.grows,x.sound⟩

def unusedBinders : Expr → Nat
  | .lam _ _ body _ => 2 * unusedBinders body + (if binderUsed body 0 then 0 else 1)
  | .mdata _ b => unusedBinders b
  | _ => 0

-- Track demand at the call site. The callback type and proofs are unchanged
-- when the argument is forwarded or the annotation is forgotten.
def Argument.annotate {e} (x : Argument env Γ e ds) : Argument env Γ e ds := Id.run do
  match eq : x.slot with
  | .method args out _ =>
    let e := e.consumeMData
    let callback := if e.isLambda || e.isBVar then e
      else ((History.unfoldStep env e).map Subtype.val).getD e
    let mask := if callback.isLambda then unusedBinders callback else unusedMethodArgs Γ callback
    if mask == 0 then return x
    return ⟨x.decls,x.code,.method args out mask,x.grows,fun p fields keep => by
      have h := x.sound p fields keep
      rw [eq] at h
      exact ⟨rfl,h.sound⟩⟩
  | _ => return x

def instanceUses : Expr → Nat → Bool
  | .forallE _ dom body bi, i => (bi.isInstImplicit && binderUsed dom i) || instanceUses body (i+1)
  | _, _ => false

-- Recover the representation of a parameter from a constructor carrying
-- only that parameter, e.g. Except.ok or Option.some.
def payload (env : Decls) (arg : Expr) (target : Nat) :
    ScalarType → Option ScalarType
  | .choice l r =>
    match payload env arg target l, payload env arg target r with
    | some a, some b => (Widen.common a b).map (·.1)
    | a, b => a <|> b
  | .emptyList elem | .list elem | .chunk elem => do
    let .app (.const ``List _) (.bvar i) := arg | none
    guard (i == target)
    return elem
  | .record ctor _ (.cons ty .nil) => do
    let some (.ctorInfo info) := env.find? ctor | none
    guard (arg.isAppOfArity info.induct info.numParams)
    let .forallE _ (.bvar j) _ _ := info.type.getForallBodyMaxDepth info.numParams | none
    guard (j < info.numParams)
    let some (.bvar i) := arg.getAppArgs[info.numParams-1-j]? | none
    guard (i == target)
    return ty
  | _ => none

-- A preceding argument gives the element layout even when the
-- declaration of the element type has no single uniform layout.
def inputLayout (env : Decls) (decl : Expr) (Δ : List Slot) (dom : Expr) : Option ScalarType := do
  let .forallE _ (.bvar target) _ _ := dom | none
  let mut t := decl
  let n := Δ.length
  for k in [:n] do
    let .forallE _ arg body _ := t | none
    t := body
    if n-k ≤ target then
      if let some (.value ty) := Δ[n-k-1]? then
        if let some elem := payload env arg.consumeMData (target-(n-k)) ty then
          if elem != .bottom then return elem
  none

-- An earlier argument need not contain every constructor passed to the
-- callback. Keep its ordinary parameter layout if it accepts the input.
def callback (next : Lower env) (Γ : List Slot) (e : Expr) (elem : ScalarType)
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  if e.isLambda then return ← lambda next e (.cons elem .nil) ds
  let some x := next Γ e ds | named next e (.cons elem .nil) ds
  if let .more (.cons ty _) _ := x.result then
    if (Widen.into elem ty).isNone then
      if let some y := named (Γ := Γ) next e (.cons elem .nil) ds then return y
  return x

def specializeType (env : Decls) (dom : Expr) (named : Bool) : Bool := Id.run do
  let .const n _ := dom.getAppFn | return false
  let some (.defnInfo d) := env.find? n | return false
  let t := d.type.getForallBody
  unless t.isSort && !t.isProp do return false
  let body := d.value.getLambdaBody
  return (body matches .proj ..) || (named && body.isForall)

def recordType (env : Decls) (dom : Expr) : Bool := Id.run do
  let .const n _ := dom.getAppFn | return false
  let some (.inductInfo t) := env.find? n | return false
  return t.ctors.length == 1 && !t.type.getForallBody.isProp

@[inline] def recordInfo? (env : Decls) (type : Expr) :
    Option ConstructorVal := do
  let .const ind _ := type.getAppFn | none
  let some (.inductInfo val) := env.find? ind | none
  guard (!val.isRec)
  let [ctor] := val.ctors | none
  let some (.ctorInfo info) := env.find? ctor | none
  return info

-- Parameters that simply project a local field can also be substituted cheaply.
-- This exposes method projections without forcing unrelated fields.
def recordOperand (env : Decls) (e : @& Expr) (constants := false) : Bool :=
  check e 0
where
  check : (@& Expr) → Nat → Bool
    | .app f x, n => (if constants then x.isConst else simple x) && check f (n+1)
    | .const n _, count => Id.run do
      let some (.defnInfo d) := env.find? n | return false
      unless count == d.value.getNumHeadLambdas do return false
      let some info := recordInfo? env (d.type.getForallBodyMaxDepth count) | return false
      let fields := info.type.getForallBodyMaxDepth info.numParams
      if methods info.numFields fields then return true
      -- A closed record literal may contain a table of methods as a field.
      return constants && count == 0 && d.value.isAppOf info.name && nested info.numFields fields
    | _, _ => false
  simple : (@& Expr) → Bool
    | .bvar _ => true
    | .proj _ _ x => x.isConst || simple x
    | .app (.const n _) x => Id.run do
      let some (.defnInfo d) := env.find? n | return false
      return (d.value matches .lam _ _ (.proj _ _ (.bvar 0)) _) && (x.isConst || simple x)
    | _ => false
  methods : Nat → Expr → Bool
    | m+1, .forallE _ dom body _ => dom.isForall || dom.isSort || methods m body
    | _, _ => false
  nested : Nat → Expr → Bool
    | m+1, .forallE _ dom body _ =>
      (dom.isConst && (recordInfo? env dom).any fun t =>
        methods t.numFields (t.type.getForallBodyMaxDepth t.numParams)) || nested m body
    | _, _ => false

-- Keep the constructor and any callback signatures precise. A data field
-- that carries one constructor of a sum can share code with its siblings.
def Output.widenPayload {e : Expr} (x : Output env Γ e ds) (dom : Expr) :
    Output env Γ e ds := Id.run do
  unless dom.isConst && e.isApp do return x
  match eq : x.data? with
  | some (.record n tag fs) =>
    unless e.isAppOf n && nested fs do return x
    let (layouts,ty) := cachedSignature env [] dom x.decls.layouts
    let base := {x with decls := {x.decls with layouts}}
    let some (.data target) := ty | return base
    let some gs := row n target | return base
    let dst := ScalarType.record n tag (payload fs gs)
    if dst == .record n tag fs then return base
    let some w := Widen.into (.record n tag fs) dst | return base
    return .scalar {x.decls with layouts} x.code dst x.grows fun p view keep =>
      w.down.code (x.data eq p view keep)
  | _ => return x
where
  nested : FieldTypes → Bool
    | .cons (.record ..) _ => true
    | .cons _ fs | .method _ _ fs => nested fs
    | _ => false
  payload : FieldTypes → FieldTypes → FieldTypes
    | .cons x xs, .cons y ys =>
      let field := if (x matches .record ..) && (y matches .choice ..) then y else x
      .cons field (payload xs ys)
    | .method args out xs, .method _ _ ys => .method args out (payload xs ys)
    | xs, _ => xs
  row (n : Name) : ScalarType → Option FieldTypes
    | .record m _ fs => if n == m then some fs else none
    | .choice a b => row n a <|> row n b
    | _ => none

-- Infer a callback domain from its argument, or start with the deeper
-- of two closed operands to allow reuse of a broader specialization.
-- The emitted arguments keep their source order.
def paired (next : Lower env) (Γ Δ : List Slot) (n : Name) (dom : @& Expr)
    (bi : BinderInfo) (f : @& Expr) (ds : DeclBuffer env) :
    (b : @& Expr) → (es : @& List Expr) → Option (Frame env Γ Δ (.lam n dom b bi) (f::es) ds)
  | .lam _ t b _, [x] => do
    let callback ← if f.isLambda then do
      let .forallE _ (.bvar i) _ _ := dom | none
      guard (t.isApp && binderUsed b 0 && t.getAppArgs.any (· == .bvar (i+1)))
      pure (some i)
    else do
      guard (f.isApp && x.isApp && !f.hasLooseBVars && !x.hasLooseBVars &&
        f.data.approxDepth < x.data.approxDepth && dom.isApp && dom.liftLooseBVars 0 1 == t &&
        binderUsed b 1 && binderUsed b 0)
      let .const name _ := dom.getAppFn | none
      let some (.inductInfo val) := env.find? name | none
      guard (!val.type.getForallBody.isProp)
      pure none
    let v := (next Γ x ds).getD .erased
    let hint := match callback,v.result with
      | some i, .data ty => payload env t (i+1) ty
      | _,_ => none
    let args := FieldTypes.cons (hint.getD .bottom) .nil
    let method := if hint.any (· != .bottom) && compatible f args then
      immediate (Γ := Γ) next f args v.decls
    else next Γ f v.decls
    let op := method.getD .erased
    return ⟨op.decls,[op.code,v.code],v.result.slot :: op.result.slot :: Δ,b,
      v.grows.trans op.grows,rfl,fun p view h =>
        .cons (op.sound p view h) (fun _ _ => rfl)
          (.cons (v.sound p view (op.grows.trans h)) (fun _ _ => rfl) .nil)⟩
  | _,_ => none

-- Keep refinements under record fields. Widening an empty field to a
-- list can force compilation of a callback that was previously unreachable.
-- Only branching layouts need to be marked as visited.
mutual
def keepLayout : ScalarType → StateM (Std.HashSet ScalarType) Bool
  | t@(.record _ _ fs) | t@(.tree _ _ fs) | t@(.family _ fs) => do
    if ← modifyGet (·.containsThenInsert t) then return false
    keepFieldLayout fs
  | t@(.choice a b) => do
    if ← modifyGet (·.containsThenInsert t) then return false
    if ← keepLayout a then return true
    keepLayout b
  | .array a | .wrap _ a | .list a | .chunk a | .option a | .quot a => keepLayout a
  | .emptyList _ | .natCase _ | .bottom | .methods .. | .quotFn .. => pure true
  | _ => pure false

def keepFieldLayout : FieldTypes → StateM (Std.HashSet ScalarType) Bool
  | .nil => pure false
  | .cons t ts => do
    if ← keepLayout t then return true
    keepFieldLayout ts
  | .saturated .. | .method .. => pure true
end

-- A packed parameter accepts a plain list of the same element layout.
-- Extra alternatives from another call can make unreachable arms observable
-- to the compiler, even when both lists have the same source type.
def Output.shareArgument {e : Expr} (x : Output env Γ e ds) (dom : @& Expr)
    (prior : List Slot) (result : @& Expr := .sort .zero) : Output env Γ e ds := Id.run do
  let .value prev :: _ := prior | return x
  match prev with
  | .chunk elem =>
    if h : x.result = .data (.list elem) then
      return .scalar x.decls x.code (.chunk elem) x.grows fun p view keep =>
        (Widen.packed Widen.refl).code (x.raw h p view keep)
    return x
  | .choice .. => unless dom.isConst do return x
  | .record .. => unless dom.isConst || dom.isApp do return x
  | _ => return x
  match eq : x.data? with
  | none => return x
  | some src =>
    unless src matches .choice .. | .record .. do return x
    if src == prev then return x
    unless result.getForallBody matches .const ``Nat [] | .const ``Int [] | .const ``Bool [] do
      if ← (keepLayout src).run' {} then return x
    if let some ok := Widen.into src prev then
      return .scalar x.decls x.code prev x.grows fun p view keep =>
        ok.down.code (x.data eq p view keep)
    unless dom.isConst do return x
    if let .record n .. := src then
      if let .record m .. := prev then
        if n == m then return x
    let (layouts,ty) := cachedSignature env [] dom x.decls.layouts
    let base := {x with decls := {x.decls with layouts}}
    let some (.data (target@(.choice ..))) := ty | return base
    let some ok := Widen.into src target | return base
    return .scalar {x.decls with layouts} x.code target x.grows fun p view keep =>
      ok.down.code (x.data eq p view keep)

-- Structural recursion already widens its major premise to the whole
-- family. Do this at the function boundary so calls on a leaf and on
-- the result of the same function can share its compiled body.
def Output.recursiveArgument {e : Expr} (x : Output env Γ e ds) (slots : List Slot)
    (dom body : @& Expr) : Output env Γ e ds := Id.run do
  match h : x.result with
  | .data (.record ctor tag .nil) =>
    let app := body.getLambdaBody
    let .const (.str ind "brecOn") _ := app.getAppFn | return x
    unless dom.isAppOf ind do return x
    let some (.bvar i) := app.getAppArgs[dom.getAppNumArgs + 1]? | return x
    unless i == body.getNumHeadLambdas do return x
    let some (.data (ty@(.family ..))) := signatureOf? env slots dom | return x
    let some cast := Widen.into (.record ctor tag .nil) ty | return x
    return .scalar x.decls x.code ty x.grows fun p view keep => cast.down.code (x.raw h p view keep)
  | _ => return x

def frame (next : Lower env) (decl : @& DefinitionVal) (Γ Δ prior : List Slot) (type : @& Expr) :
    (fn : @& Expr) → (args : @& List Expr) →
    (ds : DeclBuffer env) → Option (Frame env Γ Δ fn args ds)
  | fn, [], ds => some ⟨ds, [], Δ, fn, .refl, rfl, fun _ _ _ => .nil⟩
  | .lam name dom body bi, e::es, ds => do
    if let [_] := es then
      if let some pair := paired next Γ Δ name dom bi e ds body es then return pair
    let (inst,tail) := match type with
      | .forallE _ _ tail info => (info.isInstImplicit,tail)
      | _ => (bi.isInstImplicit,.sort .zero)
    -- Lambda arguments need no eager work. Scanning the entire matcher
    -- body separately for each alternative can be quadratic.
    -- A retained data slot witnesses an earlier use of this binder.
    -- Lambda arguments may have skipped that check.
    let used := (dom.isForall && e.isLambda) || body.looseBVarRange == 1 ||
      (!dom.isForall && prior.head?.any fun slot => !(slot matches .value .erased)) ||
      binderUsed body 0
    let sort := returnsSort dom
    let family := dom.isForall && sort
    if used then
      -- Transport needs the actual endpoints, so pass the family as a
      -- closure. Data arguments and the compiled body stay shared.
      if family && e.isLambda &&
          (body.find? fun a => a.isConstOf ``cast || a.isConstOf ``Eq.rec || a.isConstOf ``Eq.ndrec).isSome then
        if let some x := Types.family next Γ e ds then
          let f ← frame next decl Γ (x.result.slot :: Δ) prior.tail tail body es x.decls
          return ⟨f.decls,x.code :: f.codes,f.slots,f.body,x.grows.trans f.grows,congrArg Nat.succ f.size,
            fun p view h =>
              .cons (x.sound p view (f.grows.trans h)) (fun _ _ => rfl) (f.valid p view h)⟩
    let (layouts,hint) := if used then typeHint? env Γ dom e ds.layouts else (ds.layouts,none)
    let ds := {ds with layouts}
    if let some ty := hint then
      let f ← frame next decl Γ (.typeHint ty :: Δ) prior.tail tail body es ds
      return ⟨f.decls,.erased :: f.codes,f.slots,f.body,f.grows,congrArg Nat.succ f.size,
        fun p view h => .cons ⟨rfl,NatCode.erased.sound⟩ (fun _ _ => rfl) (f.valid p view h)⟩
    -- A projection or function alias can hide a method's calling convention.
    -- Specialize closed arguments to expose direct calls in the body.
    let subst := fun () =>
      if h : Inline.scan 0 524288 e ≠ 0 then Inline.specialize e body (Inline.scan_closed h)
      else none
    let closed := !e.hasLooseBVars && used
    -- A history argument has a different layout at each constructor.
    let dependent := e.isConst && nestedStep env dom
    let direct := if closed && (dependent || (dom.isApp && specializeType env dom e.isConst) ||
        ((e.isConst || inst) && recordOperand env e (constants := true))) then subst () else none
    let x : Argument env Γ e ds := if direct.isNone && !sort && used then
        let actual := match inputLayout env decl.type Δ dom with
          | some elem => callback next Γ e elem ds
          | none => next Γ e ds
        match actual with
        | some x =>
          if dom.isConstOf ``Nat && binderUsed tail 0 then .ofOutput (KnownCase.tag x)
          else
            let x := (x.widenPayload dom).recursiveArgument Δ dom body
            .ofOutput (x.shareArgument dom prior tail)
        | none => (maker next ds).getD (.ofOutput .erased)
      else .ofOutput .erased
    -- A closed instance compiled as a lambda would capture every argument
    -- of its caller. This would give identical method calls distinct cache keys.
    let (x,direct) := if closed && inst && e.isConst && (x.code matches .lam ..) then
        match subst () with
        | some s => (Argument.ofOutput .erased, some s)
        | none => (x,direct)
      else (x,direct)
    -- A record can still have usable fields even if another field failed to compile.
    let family := family && instanceUses tail 0
    let replacement := direct <|> (if x.slot == .value .erased &&
        ((inst && !isProofType env dom) || family || (dom.isForall && e.isConst) || (closed && recordType env dom)) then subst () else none)
    let ⟨b,specialized⟩ := replacement.getD ⟨body,fun _ _ => rfl⟩
    let x := x.annotate
    let f ← frame next decl Γ (x.slot :: Δ) prior.tail tail b es x.decls
    return ⟨f.decls, x.code :: f.codes, f.slots, f.body, x.grows.trans f.grows,
      congrArg Nat.succ f.size, fun p view h =>
        .cons (x.sound p view (f.grows.trans h)) specialized (f.valid p view h)⟩
  | _, _::_, _ => none

theorem emptyFrame {c p fn slots body} (h : Bindings c p Γ [] fn [] [] slots body) :
    slots = [] ∧ body = fn := by cases h; exact ⟨rfl,rfl⟩

theorem cached {c p e orig i body out}
    (entry : Nullary p i body)
    (head : ∀ ρ : Locals, ∃ σ : Locals, Reduces c (ρ.read e) (σ.read orig))
    (source : Parameter c p [] body orig (MethodResult.slot out)) :
    Parameter c p Γ (.call i #[]) e out.slot := by
  refine ⟨source.plain,?_⟩
  intro vs ρ limit slots d s valid
  obtain ⟨σ,red⟩ := head ρ
  apply Realizes.expand _ red
  refine Realizes.nullary valid entry (source.sound limit (Slots.noVars c σ)) ?_
  cases out with
  | data ty => exact ty.independent
  | more => exact fun _ _ _ h _ => h

def over (next : Lower env) {e : Expr} (n : Name) (us : List Level)
    (args : List Expr) (shape : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read))
    (arity : Nat) (ds : DeclBuffer env) : Option (Output env Γ e ds) :=
  apply next ((args.take arity).foldl .app (.const n us)) (args.drop arity) (by
    intro ρ
    rw [shape,readApps,show ρ.read (.const n us) = .const n us.length by rfl]
    simp only [apps,← List.foldl_append,← List.map_append,List.take_append_drop]) ds

structure Compiled (env : Decls) (n : Name) (k : Nat)
    (slots : List Slot) (source : Expr) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  id : Nat
  result : MethodResult
  grows : Extends ds decls
  valid : Entry.Valid ⟨n,k,slots,id,result,source,Entry.hint slots⟩ env decls

def share (slots : List Slot) (arity : Nat) (out : MethodResult) (body : Code)
    (source : Expr) : Bool :=
  if arity == 0 || (slots matches [.method ..]) then false
  else if slots.any (fun s =>
      s matches .value (.list _) | .value (.chunk _) | .value (.emptyList _) | .value (.methods ..)) then
    -- A list comparison can be linear. Avoid matching successive tails.
    !slots.any (· matches .method ..) && slots.countP (· matches .value _) ≤ 3 &&
    match body, out with
    | .cases .., _ => false
    | .call _ args, .data (.list _) | .call _ args, .data (.chunk _) =>
      slots.any (· matches .value .nat) && args.any (· matches .lam ..)
    | _, .data (.choice ..) | _, .data (.record ..) | _, .data (.option _) | _, .data .bool => true
    | _, _ => false
  else
    -- Small finite coordinates share one table even at higher arity.
    let table := arity > 2 && slots.all fun s =>
      s matches .value (.wrap ⟨``Fin,``Fin.mk⟩ .nat) | .value .bool
    let small := arity ≤ 2
    match body with
    | .app (.letE ..) _ => true
    | .cases .. => table || (small && (out matches .more ..)) ||
      (source.getAppNumArgs > arity + 8 && slots.all (· matches .value .nat))
    | .letE .. => small || ((out matches .data (.choice ..)) && slots.all fun s =>
        s matches .value (.choice ..) | .value (.record ..) | .value .bool)
    | .call _ args =>
      -- A direct forwarding call has no intermediate result to reuse.
      let row := out matches .more .. | .data (.list _) | .data (.chunk _)
      let scalar := out matches .data .nat | .data .int | .data .bool | .data (.wrap ..)
      args.size > arity + 8 || (table || row || arity == 1 || small && scalar) &&
        args.any (fun x => !(x matches .var .. | .lit .. | .erased | .call _ #[]))
    | _ => false

theorem remember {c p i x e out} (save : Bool)
    (lt : i < p.decls.size)
    (op : p.decls[i]!.op = .body (if save then .memo i x else x))
    (src : Parameter c p Γ x e (MethodResult.slot out)) :
    Parameter c p Γ (if save then .memo i x else x) e out.slot := by
  split
  · rename_i h
    rw [ite_eq_left h] at op
    exact src.memo ⟨lt,op⟩
  · exact src

-- Only data slots can change. Recursion histories and closure signatures
-- belong to the calling convention and must match exactly.
def SlotFits (src dst : Slot) : Prop :=
  src = dst ∨ ∃ a b, src = .value a ∧ dst = .value b ∧ Widen a b

def SlotsFit (xs ys : List Slot) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ SlotFits x y

theorem SlotsFit.refl (xs : List Slot) : SlotsFit xs xs :=
  ⟨rfl,fun _ y h => ⟨y,h,.inl rfl⟩⟩

-- Reject obvious mismatches before computing a join. Use a single budget
-- for all fields since two fields can have the same subtree. A result of
-- zero rejects the candidate. At one, leave the rest to the join.
mutual
def possibleSlot (fuel : Nat) (a b : @& ScalarType) : Nat :=
  if fuel ≤ 1 then fuel else
  match a, b with
  | .record n i xs, .record m j ys =>
    if i == j && n == m then possibleFields (fuel-1) xs ys else 0
  | .choice (.record _ i _) _, .record _ j _ => if i == j then fuel-1 else 0
  | .list _, .emptyList _ | .chunk _, .emptyList _ | .chunk _, .list _ => 0
  | .list a, .list b | .list a, .chunk b | .chunk a, .chunk b | .array a, .array b =>
    possibleSlot (fuel-1) a b
  | _, _ => fuel-1

def possibleFields (fuel : Nat) (xs ys : @& FieldTypes) : Nat :=
  if fuel ≤ 1 then fuel else
  match xs, ys with
  | .cons x xs, .cons y ys => possibleFields (possibleSlot (fuel-1) x y) xs ys
  | _, _ => fuel-1
end

def fitSlot (widen : Bool) : (x y : @& Slot) → Option (PLift (SlotFits x y))
  | .ignored, .ignored => some ⟨.inl rfl⟩
  | .value a, .value b => do
    if eq : a = b then return ⟨.inl (by rw [eq])⟩
    guard (widen && possibleSlot 128 a b != 0)
    let ⟨w⟩ ← Widen.into a b
    return ⟨.inr ⟨a,b,rfl,rfl,w⟩⟩
  | x, y => if eq : x = y then some ⟨.inl eq⟩ else none

def fitSlots (xs ys : @& List Slot) (widen := true) : Option (PLift (SlotsFit xs ys)) :=
  match xs, ys with
  | [], [] => some ⟨.refl _⟩
  | x::xs, y::ys => do
    let ⟨f⟩ ← fitSlot widen x y
    let ⟨g⟩ ← fitSlots xs ys widen
    return ⟨congrArg Nat.succ g.1,by
      intro i v h
      cases i with
      | zero => cases h; exact ⟨x,rfl,f⟩
      | succ i => exact g.2 i v h⟩
  | _, _ => none

theorem SlotsFit.apply {xs ys : List Slot} (h : SlotsFit xs ys) {c p vs ρ}
    (slots : Slots c p xs vs ρ) : Slots c p ys vs ρ := by
  refine ⟨slots.size.trans h.1,?_,?_,?_⟩
  · intro i y hy s
    obtain ⟨x,hx,f⟩ := h.2 i y hy
    rw [← h.1]
    rcases f with rfl | ⟨a,b,rfl,rfl,w⟩
    · exact slots.valid i _ hx s
    · exact w _ _ _ (slots.valid i _ hx s)
  · intro i id moves ty hy
    obtain ⟨x,hx,f⟩ := h.2 i _ hy
    rcases f with rfl | ⟨_,_,_,bad,_⟩
    · exact slots.recursive i id moves ty hx
    · contradiction
  · intro i id dst src acc cs hy
    obtain ⟨x,hx,f⟩ := h.2 i _ hy
    rcases f with rfl | ⟨_,_,_,bad,_⟩
    · exact slots.loop i id dst src acc cs hx
    · contradiction

-- Reusing a wider result can hide an empty list from its caller. A scalar
-- result has no such fields. An iterator already widens its initial state.
def packsState (body : @& Expr) : Bool :=
  match body with
  | .app head (.bvar 0) => head.isAppOfArity ``Nat.brecOn 3 && !binderUsed head 0
  | _ => false

def accepts (xs : @& List Slot) (layout : UInt64) (t : @& CompiledCall) :
    {b : Bool // b → SlotsFit xs (restoreCall t).slots} := Id.run do
  let widen := (t.result matches .data .bool | .data .nat | .data .int) || packsState t.source
  if widen || t.layout == layout then
    if let some ⟨h⟩ := fitSlots xs (restoreCall t).slots widen then
      return ⟨true,fun _ => h⟩
  return ⟨false,by simp⟩

def lowerBody (next : Lower env) (n : Name) {fn : Expr} {Δ : List Slot}
    {args : List Expr} (f : Frame env Γ Δ fn args ds) (recursive := false) (memo := false)
    (height : UInt32 := 0) :
    Option (Compiled env n (args.length + Δ.length) f.slots f.body f.decls) := do
  let k := args.length + Δ.length
  let layout := Entry.hint f.slots
  let matchesKey := fun t : CompiledCall =>
    decide (t.rank ≤ f.decls.limit ∧ t.name = n ∧ t.arity = k ∧
      (accepts f.slots layout t).val ∧ Closed.same f.body t.source)
  match hit : (f.decls.index.getD n.hash []).find? matchesKey with
  | none => pure ()
  | some stored =>
    let t := restoreCall stored
    return ⟨f.decls.requireRank stored.rank,stored.id,stored.result,.raiseRank _ _,by
      have found := List.find?_some hit
      dsimp only [matchesKey] at found
      have matched := of_decide_eq_true found
      rcases matched with ⟨rank,name,arity,ok,same⟩
      have equal : t.name = n ∧ t.arity = k ∧ SlotsFit f.slots t.slots ∧
          Closed.same f.body t.source :=
        ⟨name,arity,(accepts f.slots layout stored).property ok,same⟩
      have h := DeclBuffer.lookup (ds := f.decls.requireRank stored.rank) (i := n.hash)
        (t := stored) (List.mem_of_find?_eq_some hit) (Nat.le_max_right _ _)
      intro p view keep
      obtain ⟨lt,arity,code,op,source⟩ := h p view keep
      refine ⟨lt,arity.trans equal.2.1,code,op,source.plain,?_⟩
      intro vs ρ ready slots
      rw [show ρ.read f.body = ρ.read t.source from Closed.same_agree equal.2.2.2 _ _]
      exact source.sound ready (equal.2.2.1.apply slots)⟩
  let body ← next f.slots f.body (f.decls.localRank height)
  let save := recursive || memo || share f.slots k body.result body.code f.body
  let code := if save then Code.memo body.decls.size body.code else body.code
  let decl : Decl := ⟨n,k,0,0,.body code,false⟩
  let t : Entry := ⟨n,k,f.slots,body.decls.size,body.result,f.body,layout⟩
  have ok : t.Valid env (body.decls.push decl) := by
    intro p view keep
    obtain ⟨lt,atIndex⟩ := keep.last
    refine ⟨lt,?_,code,?_,?_⟩
    · change p.decls[body.decls.size]!.arity = k
      rw [atIndex]
    · change p.decls[body.decls.size]!.op = .body code
      rw [atIndex]
    · dsimp only [t,k]
      exact remember save lt (by rw [atIndex]) (body.sound p view ((Extends.push _).trans keep))
  let done := (body.decls.push decl).save t ok
  have g : Extends (f.decls.localRank height) done := body.grows.trans (.push decl)
  return ⟨done.resume f.decls,t.id,t.result,Extends.mergeRank g,by
    intro p view keep
    exact ok p view ((Extends.raiseRank done _).trans keep)⟩

-- A dormant loop branch can call a large helper even when the branch's
-- own result has no complete layout. Check the helper's result independently.
def inLoop (next : Lower env) (type : Expr) : Lower env := fun Γ e ds => do
  if e.isAppOf ``Nat.brecOn || e.isAppOf ``List.brecOn then
    let dom := type.getForallBodyMaxDepth Γ.length
    if !dom.hasLooseBVars then
      let (layouts,ret) := cachedSignature env Γ dom ds.layouts (complete := true)
      if let some (.data ty) := ret then
        if let some r := Deferred.suspend Γ e ty {ds with layouts} then
          return ⟨r.decls,r.code,r.result,r.grows,r.sound⟩
  next Γ e ds

-- A previous call can supply layout hints across deferred blocks.
-- The exact slot and body checks in lowerBody still govern code reuse.
def priorSlots (ds : DeclBuffer env) (n : Name) (arity : Nat) : List Slot :=
  match ds.index.getD n.hash [] with
  | t :: _ =>
    if t.name != n || t.arity != arity then [] else
    t.slots.reverse
  | [] => []

-- A lookup loop often captures a closed key comparison. Specialize its
-- leading parameters once, leaving the two live operands in ordinary slots.
def search (next : Lower env) {e : Expr} {n : Name} {k : Nat} {d : DefinitionVal}
    (info : SafeDefinition (context env) n k d) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n k) (args.map ρ.read)) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  guard (Derive.fits 256 [d.value])
  let m := args.length - 2
  let common := match d.value.getLambdaBody with
    | .app (.app (.app (.app _ α) _) (.bvar i)) (.app (.app _ (.bvar cmp)) (.bvar j)) =>
      α.isAppOfArity ``Prod 2 && i+j == 1 && cmp ≥ 2 && !(args.take m).any Expr.hasLooseBVars
    | _ => false
  if !common then
    let x ← instantiate d.value args
    let out ← Search.lower next Γ x.expr ds
    return out.expand fun ρ => by
      rw [shape]
      exact (info.unfold.applyMany _).trans (x.valid ρ)
  let short := args.drop m
  let x ← instantiate d.value (args.take m)
  if ok : Inline.scan 0 65536 x.expr ≠ 0 ∧ short.length = 2 then
    let f ← frame next d Γ [] (priorSlots ds n 2)
      (d.type.getForallBodyMaxDepth m) x.expr short ds
    let b ← lowerBody (Search.lower next) n f (height := d.hints.getHeightEx)
    return ⟨b.decls,.call b.id f.codes.toArray,b.result,f.grows.trans b.grows,by
      intro p view h
      obtain ⟨lt,arity,code,op,source⟩ := b.valid p view h
      refine Parameter.callClosed (fn := x.expr) (es := short) ?_ lt op ?_ ?_ ?_ source
      · intro ρ
        have defn : SafeDefinition (contextAt env p) n k d :=
          ⟨info.primitive,info.lookup,info.arity,info.safe⟩
        have same : ρ.read x.expr = Spec.term x.expr :=
          Inline.readAt (Inline.scan_closed ok.1) ρ.subst _ 0
        rw [shape,← same]
        have red := (defn.unfold.applyMany _).trans (x.valid ρ)
        have last := red.applyMany (short.map ρ.read)
        simp only [short,apps,← List.foldl_append,← List.map_append,List.take_append_drop] at last
        exact last
      · rw [List.size_toArray,f.size]
        exact arity.symm
      · rw [arity]
        change short.length ≠ 0
        rw [ok.2]
        decide
      · rw [List.toList_toArray]; exact f.valid p view (b.grows.trans h)⟩
  else none

-- Keep a multiply used continuation in the call frame. Substitution
-- would duplicate its body in each branch of every enclosing matcher.
def duplicates (f : Expr) (args : List Expr) : Bool :=
  repeats f args fun dom arg =>
    arg.isLambda && dom.isForall && !binderUsed dom.bindingBody! 0 && !(returnsSort dom)

-- A projection can be named after specializing its type parameters.
def projectionAlias (env : Decls) (e : Expr) : Bool := Id.run do
  let .const n _ := e.getAppFn | return false
  let some (.defnInfo d) := env.find? n | return false
  return d.value.getNumHeadLambdas == e.getAppNumArgs + 1 &&
    (d.value.getLambdaBody matches .proj _ _ (.bvar 0))

def Output.methodList {e : Expr} {ds : DeclBuffer env} (x : Output env Γ e ds) :
    Output env Γ e ds := Id.run do
  match kind : x.data? with
  | some (.record ``List.cons 1 (.method args out (.cons tail .nil))) =>
    let some w := Widen.into tail (.methods args out) | return x
    return .scalar x.decls x.code (.methods args out) x.grows fun p view h =>
      (Widen.consMethod w.down).code (x.data kind p view h)
  | _ => return x

-- Eta-expand a recursor used as a callback, leaving its major premise open.
def waiting (next : Lower env) (r : RecursorVal) (e : Expr) (args : List Expr)
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let type := args.foldl (fun t x => if t.isForall then t.bindingBody!.instantiate1 x else t) r.type
  let .forallE _ dom _ _ := type | none
  let arg ← signatureOf? env Γ dom (packLists := true)
  etaOne next (← Inline.lift e 1) arg ds

inductive TagGuard where
  | ordinary | split | conflict
  deriving BEq

-- In a two-way match on equal tags, keep the known constructor visible to
-- the inner eliminator. An incompatible arm gets stuck if it is ever reached.
def tagGuard (env : Decls) (Γ : @& List Slot) : (@& Expr) → (@& List Expr) → TagGuard
  | .forallE _ _ b _, x :: xs =>
    if xs.isEmpty then .ordinary else
    match check x b with
    | .ordinary => tagGuard env Γ b xs
    | hint => hint
  | _, _ => .ordinary
where
  check (x b : @& Expr) : TagGuard := Id.run do
    let .bvar i := x | return .ordinary
    let .forallE _ (.app (.app (.app (.const ``Eq _) _) a) y) _ _ := b | return .ordinary
    let some (.value (.record ctor tag _)) := Γ[i]? | return .ordinary
    let some (.ctorInfo info) := env.find? ctor | return .ordinary
    let idx := Name.str info.induct "ctorIdx"
    match a, y with
    | .app f (.bvar 0), .lit (.natVal n) =>
      return if f.isAppOf idx && tag != n then .conflict else .ordinary
    | .app f (.bvar 1), .app g (.bvar 0) =>
      return if f.isAppOf idx && g.isAppOf idx then .split else .ordinary
    | _, _ => return .ordinary

-- A polymorphic method can require a different layout at each use.
-- Expose the instance before compiling the method applications.
def specializeMethods (env : Decls) : Expr → List Expr → Bool
  | .forallE _ dom body bi, e :: es =>
    (bi.isInstImplicit && e.isApp && poly 2 dom) || specializeMethods env body es
  | _, _ => false
where
  -- Class records can inherit polymorphic fields via a parent instance.
  poly : Nat → Expr → Bool
    | 0, _ => false
    | k+1, ty => Id.run do
      let .const ind _ := ty.getAppFn | return false
      let some (.inductInfo val) := env.find? ind | return false
      let [ctor] := val.ctors | return false
      let some (.ctorInfo info) := env.find? ctor | return false
      let mut type := info.type.getForallBodyMaxDepth info.numParams
      for _ in [:info.numFields] do
        let .forallE _ dom body bi := type | return false
        if dom matches .forallE _ (.sort _) _ _ then return true
        if bi.isInstImplicit && poly k dom then return true
        type := body
      return false

-- A constructor field can occur under several projections. Only
-- substitute recursive calls that specializeRec can memoize.
def sharedRec (env : Decls) (Γ : List Slot) (x : @& Expr) : Bool := Id.run do
  let .app fn (.bvar i) := x | return false
  if fn.hasLooseBVars then return false
  let some (.value ty) := Γ[i]? | return false
  let .const n _ := fn.getAppFn | return false
  let some (.recInfo r) := env.find? n | return false
  return r.numMotives > 1 && r.getMajorInduct != ``List && r.getMajorIdx == fn.getAppNumArgs &&
    concreteRows ty

def shallowCtor (env : Decls) (e : Expr) (Γ : List Slot := []) : Bool := Id.run do
  let .const n _ := e.getAppFn | return false
  let some (.ctorInfo info) := env.find? n | return false
  let args := e.getAppArgs
  return args.size == info.numParams + info.numFields &&
    (args.extract info.numParams).all fun a => a.isBVar || sharedRec env Γ a

def cheapPrefix (env : Decls) (Γ : List Slot) : Expr → List Expr → Bool
  | .lam _ _ body _, x::xs =>
    (x.isBVar || !binderUsed body 0 || shallowCtor env x Γ || sharedRec env Γ x) &&
      cheapPrefix env Γ body xs
  | _, _ => true

def directBody (next : Lower env) : Lower env := fun _ e ds => do
  let ⟨.const n us,args,source⟩ := site e [] | none
  match lookup : env.find? n with
  | some (.recInfo _) =>
    let elim ← eliminator (e := e) us.length lookup args source
    casesOn next elim ds (fun _ => none) (shared := true)
  | some (.ctorInfo _) => constructor (k := us.length) next lookup args source ds
  | _ => none

-- Reuse the code and value of a closed expression, just like a nullary definition.
def nullary (next : Lower env) (n : Name) {e : Expr} (body : Expr) (ds : DeclBuffer env)
    (red : ∀ ρ : Locals, ∃ σ : Locals, Reduces (context env) (ρ.read e) (σ.read body)) :
    Option (Output env Γ e ds) := do
  let f : Frame env Γ [] body [] ds := ⟨ds,[],[],body,.refl,rfl,fun _ _ _ => .nil⟩
  let b ← lowerBody next (.num n body.hash.toNat) f
  return ⟨b.decls,.call b.id #[],b.result,b.grows,by
    intro p view h
    obtain ⟨lt,arity,code,op,source⟩ := b.valid p view h
    exact cached ⟨lt,arity,op⟩ red source⟩

def literalBody (next : Lower env) (n : Name) : Lower env := fun _ e ds =>
  nullary next n e ds fun ρ => ⟨ρ,.refl⟩

-- Keep a shared computation at its original demand site. Open bodies
-- take the current frame as their arguments without repacking it.
def sharedBody (next : Lower env) : Lower env := fun Γ e ds => do
  if !e.hasLooseBVars then return ← literalBody next .anonymous Γ e ds
  let f : Frame env Γ Γ e [] ds := ⟨ds,[],Γ,e,.refl,rfl,fun _ _ _ => .nil⟩
  let b ← lowerBody next (.num .anonymous e.hash.toNat) f (memo := true)
  return ⟨b.decls,.jump b.id #[],b.result,b.grows,fun p view h => by
    obtain ⟨lt,arity,code,op,source⟩ := b.valid p view h
    exact jump lt (by simpa using arity) op source⟩

-- A large field can be reached through both the record constructor and a
-- projection. Use the same key even when the projection is under a binder.
def shareField (next : Lower env) : Lower env := fun Γ e ds =>
  if e.approxDepth ≥ 16 && !e.hasLooseBVars && (e.isLet || e.isApp) then
    literalBody next .anonymous Γ e ds
  else next Γ e ds

-- Keep the binder of a unary recursor wrapper. This avoids substituting
-- the major and then scanning the entire prefix to prove it closed.
def unaryRec (Γ : List Slot) (ds : DeclBuffer env) :
    (fn : Expr) → (args : List Expr) → Option (Frame env Γ [] fn args ds)
  | .lam _ _ body _, [.bvar i] => do
    let .app head (.bvar 0) := body | none
    let .const n _ := head.getAppFn | none
    let some (.recInfo r) := env.find? n | none
    guard (r.numMotives > 1 && r.getMajorInduct != ``List && r.getMajorIdx == head.getAppNumArgs)
    match lookup : Γ[i]? with
    | some (.value ty) =>
      guard (concreteRows ty)
      let arg := Output.var (env := env) (ds := ds) i (.data ty) lookup
      return ⟨ds,[arg.code],[.value ty],body,.refl,rfl,fun p view h =>
        .cons (arg.sound p view h) (fun _ _ => rfl) .nil⟩
    | _ => none
  | _, _ => none

-- Specializations of the same mutual recursor share the motives and minors.
def checkPrefix (seen : Prefixes) (fn : Expr) : Option {_seen : Prefixes // Independent fn } := do
  if let some prev := seen[fn.hash]? then
    if equal : Closed.same fn prev.val then
      return ⟨seen,fun ρ => by
        unfold Locals.read
        rw [Closed.same_agree equal,Closed.same_agree equal]
        exact prev.property ρ⟩
  if ok : Inline.scan 0 524288 fn ≠ 0 then
    have h : Independent fn := fun ρ => Inline.readAt (Inline.scan_closed ok) _ ρ.subst 1
    return ⟨seen.insert fn.hash ⟨fn,h⟩,h⟩
  else none

-- Compile a mutual recursor once per concrete child layout. The prefix
-- contains all motives and minor premises and must be closed.
def specializeRec (next : Lower env) (n : Name) (Γ : List Slot) (e : Expr) (seen : Prefixes) :
    Option ((ds : DeclBuffer env) → Option (Output env Γ e ds)) :=
  match e with
  | .app fn (.bvar i) => do
    match lookup : Γ[i]? with
    | some (.value ty) =>
      guard (concreteRows ty)
      let ⟨prefixes,ok⟩ ← checkPrefix seen fn
      return fun ds => do
        let ds := {ds with layouts.prefixes := prefixes}
        let body : Expr := .app fn (.bvar 0)
        let abs : Expr := .lam .anonymous (.sort .zero) body .default
        let arg := Output.var (env := env) (ds := ds) i (.data ty) lookup
        let f : Frame env Γ [] abs [.bvar i] ds :=
          ⟨ds,[arg.code],[.value ty],body,.refl,rfl,fun p view h =>
            .cons (arg.sound p view h) (fun _ _ => rfl) .nil⟩
        let b ← lowerBody (directBody next) (.num n ty.layoutHash.toNat) f (recursive := true)
        return ⟨b.decls,.call b.id #[arg.code],b.result,b.grows,by
          intro p view h
          obtain ⟨lt,arity,code,op,source⟩ := b.valid p view h
          refine Parameter.callClosed (fn := abs) (es := [.bvar i]) ?_ lt op ?_ ?_
            (f.valid p view (b.grows.trans h)) source
          · intro ρ
            have eq : Spec.term abs = .lam (.app (ρ.read fn) (.var 0)) := by
              change Spec.Term.lam (.app (Spec.read fn (0+1) (fun _ => .stuck)) (.var 0)) = _
              rw [ok ρ]
            rw [eq]
            exact (eta (ρ.read_closed fn)).applyMany [ρ.read (.bvar i)]
          · exact arity.symm
          · rw [arity]; exact Nat.succ_ne_zero 0⟩
    | _ => none
  | _ => none

-- Follow the matcher while its alternatives are still variables. A signature
-- here only guides lambda compilation. Applications check the actual operands.
def continuations (env : Decls) (capacity depth : Nat) (Δ : List Slot)
    (expr : Expr) (used : List (Nat × FieldTypes)) : Option (List (Nat × FieldTypes)) := do
  let k+1 := capacity | none
  let ⟨fn,args,_⟩ := site expr []
  if let .bvar i := fn then
    guard (depth ≤ i && !args.isEmpty)
    let mut fs := FieldTypes.nil
    for a in args.reverse do
      let .bvar j := a | none
      let .value ty ← Δ[j]? | none
      fs := .cons ty fs
    guard ((used.lookup (i-depth)).all (· == fs))
    return (i-depth,fs) :: used
  let ⟨b,_⟩ ← Select.unfoldCases env expr
  let ⟨.const name us,args,source⟩ := site b [] | none
  let ⟨.recInfo _,lookup⟩ ← evidence (env.find? name) | none
  let r ← eliminator (e := b) us.length lookup args source
  let .bvar i := r.major | none
  let .value ty ← Δ[i]? | none
  let ⟨rows,_⟩ ← KnownCase.reachable r ty
  let ⟨arms,_⟩ ← prepare r false r.prefix rows
  let mut seen := used
  for arm in arms do
    let fields := arm.row.fields
    seen ← continuations env k (depth + Cases.count fields) (Cases.frame Δ fields true) arm.expr seen
  return seen

def prepareMatcher (next : Lower env) (Γ : List Slot) (used : List (Nat × FieldTypes))
    (Δ : List Slot) : (fn : Expr) → (args : List Expr) →
    (ds : DeclBuffer env) → Option (Frame env Γ Δ fn args ds)
  | fn, [], ds => some ⟨ds, [], Δ, fn, .refl, rfl, fun _ _ _ => .nil⟩
  | .lam _ _ body _, e::es, ds => do
    let arg ← match used.lookup es.length with
      | some fs => immediate (Γ := Γ) next e fs ds
      | none => if e.isBVar then some ((next Γ e ds).getD .erased) else some .erased
    let f ← prepareMatcher next Γ used (arg.result.slot :: Δ) body es arg.decls
    return ⟨f.decls, arg.code :: f.codes, f.slots, f.body, arg.grows.trans f.grows,
      congrArg Nat.succ f.size, fun p view h =>
        .cons (arg.sound p view (f.grows.trans h)) (fun _ _ => rfl) (f.valid p view h)⟩
  | _, _::_, _ => none

def matcherFrame (next : Lower env) (Γ : List Slot) (fn : Expr) (xs : List Expr)
    (ds : DeclBuffer env) : Option (Frame env Γ [] fn xs ds) := do
  let ctx := xs.reverse.map fun e => if e.isBVar then Γ[e.bvarIdx!]?.getD .ignored else .ignored
  let used ← continuations env 4 0 ctx fn.getLambdaBody []
  guard (!used.isEmpty)
  prepareMatcher next Γ used [] fn xs ds

-- Reducing a match on a visible constructor can eliminate the unused
-- copies of a continuation before we compile its body.
def selectConstructor (env : Decls) (fn : Expr) (args : List Expr) :
    Option {b : Expr // ∀ ρ : Locals,
      Reduces (context env) (apps (Spec.term fn) (args.map ρ.read)) (ρ.read b)} := do
  let body ← instantiate fn args
  let ⟨cases,red⟩ ← Select.unfoldCases env body.expr
  let elim ← recursorSite env cases
  let ⟨branch,select⟩ ← elim.iota
  return ⟨branch,fun ρ => (body.valid ρ).trans ((red ρ).trans (select ρ))⟩

def definedApplication (std : Option (PLift (Numerals env))) (next : Lower env)
    (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) (n : @& Name) (us : @& List Level)
    (args : List Expr) (shape : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read))
    (d : @& DefinitionVal) (info : SafeDefinition (context env) n us.length d) :
    Option (Output env Γ e ds) := do
  if let some x := Prefix.lower std info next Γ e ds then return x
  -- Most declarations have no natural number operands. Inspect the borrowed
  -- domain before passing the definition and its arguments to the arithmetic compiler.
  if d.value matches .lam _ (.const ``Nat []) _ _ then
    if zero : us.length = 0 then
      if let some x := Fuse.named (fusibleNatOp env) std (zero ▸ info) next Γ args ds then
        return x.expand fun ρ => by
          have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
          rw [src,zero,readApps]
          exact .refl
  let tags := tagGuard env Γ d.type args
  guard (tags != .conflict)
  if let some p := projectionArgs d.value args then
    if let some ⟨body,red⟩ := constantProjection env info p then
      return ← nullary next .anonymous body ds fun ρ => by
        have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
        rw [src]
        exact ⟨.empty,red ρ⟩
    if let some (fields,z) := cachedMethod env ds.imports.methods ds.projections info p then
      let out ← shareField next Γ z.expr {ds with projections := fields}
      let out : Output env Γ z.expr ds := ⟨out.decls,out.code,out.result,out.grows,out.sound⟩
      return out.expandWith fun cache ρ => by
        have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
        rw [src]; exact z.valid cache ρ
  -- Definitions that alias another function consume no arguments.
  match alias : d.value with
  | .const m vs =>
    let x ← next Γ (args.foldl Expr.app (.const m vs)) ds
    return x.expand fun ρ => by
      have source : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
      rw [source,readApps]
      have h := info.unfold.applyMany (args.map ρ.read)
      rw [alias] at h
      exact h
  | _ => pure ()
  let arity := d.value.getNumHeadLambdas
  let body := d.value.getLambdaBody
  if arity == args.length && body.isAppOfArity ``List.brecOn 4 then
    if let some x := search (e := e) next info args shape ds then return x
  -- Inline saturated projections, including projections on a history
  -- represented by its first field even if the result is applied.
  let projected := (body matches .proj _ _ (.bvar 0)) &&
    (arity == args.length ||
      args.any fun x => x.isBVar && (Γ[x.bvarIdx!]? matches some (.projected ..) | some (.below ..)))
  -- A recursion history is represented by calls to the loop. Keep it
  -- visible at the projections inside a helper that receives the history.
  let history := args.any fun x => (!x.isBVar && historyOperand env Γ x) ||
    x.isBVar && (Γ[x.bvarIdx!]? matches
      some (.below ..) | some (.treeBelow ..) | some (.child ..) | some (.children ..) | some (.siblings ..) |
      some (.history ..) | some (.projected ``PProd 0 _))
  -- A partial application to a delayed recursive hypothesis must unfold
  -- rather than evaluating the hypothesis eagerly to construct a closure.
  let delayedArg := arity > args.length && args.any fun x =>
    x.isBVar && (Γ[x.bvarIdx!]? matches some (.delayed ..) | some (.treeDelayed ..))
  -- Preserve the representation of the extra operands across a partial alias.
  let alias := arity < args.length && body.getAppFn.isConst &&
    (body.getAppArgs.all (·.isBVar) ||
      -- A partial application would hide a known empty tail behind
      -- the function's general list domain, compiling an unreachable loop.
      (args.drop arity).any (fun a => a.isAppOf ``List.nil ||
        (a.isBVar && (Γ[a.bvarIdx!]? matches some (.value (.emptyList _))))) ||
      (arity == 0 && projectionAlias env d.value))
  let step := match args with
    | [major,_] => nestedStep env d.type && shallowCtor env major
    | _ => false
  -- Sparse tables use numeric tests with a closed continuation per row.
  -- Inline the tests so the VM only enters the selected continuation.
  let flat := fun () => arity ≥ 16 && body.isAppOf ``dite &&
    args.all fun x => x.isBVar || (x.isLambda && !x.hasLooseBVars && x.approxDepth ≤ 16)
  -- Inlining a function that projects several fields of the same
  -- computed record would repeat the computation for each projection.
  -- Method dictionaries and recursion histories still need specialization.
  -- When a unary match passes only its argument and closed alternatives,
  -- its body can be compiled once for the argument layout.
  let standalone := fun () => arity == 1 && args.length == 1 &&
    d.value.bindingBody!.getAppArgs.all (fun e => e.isBVar || !e.hasLooseBVars)
  let inlineMatch := fun (plan : Option Staging) => (plan.isSome || flat ()) && !standalone () &&
    !repeats d.value args (fun dom arg => arg.isApp && !dom.hasLooseBVars && recordType env dom)
  let unary := if arity == 1 then unaryRec Γ ds d.value args else none
  let fixed :=
    if unary.isSome then unary
    else if arity == args.length && args.any (fun x => x.isLambda && x.data.approxDepth > 64)
        && args.all (fun e => e.isLambda || e.isBVar) then
      matcherFrame next Γ d.value args ds
    else none
  if fixed.isNone && (arity ≤ args.length || history || delayedArg) then
    let direct := projected || body.isBVar
    let specialize := direct || alias || step || history || delayedArg || tags == .split ||
      specializeMethods env d.type args || args.any (fun x => !x.isConst && recordOperand env x)
    let plan := if specialize then none else forwardHead env body
    let inlineBody := direct || ((specialize || inlineMatch plan) && !duplicates d.value args)
    if !inlineBody && history then
      if let some ⟨branch,step⟩ := selectConstructor env d.value args then
        let out ← next Γ branch ds
        return out.remember fun ρ => by
          have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
          rw [src]
          exact (info.unfold.applyMany _).trans (step ρ)
    if inlineBody then
      guard (!Select.noSubject env Γ d.value arity args)
      if let some x := Select.guarded (e := e) next Γ info args shape ds plan arity then return x
      if let some ⟨x,red⟩ := ds.layouts.reuse e then
        return (← next Γ x ds).expand red
      let x ← instantiate d.value args
      let out ← next Γ x.expr ds
      return out.remember fun ρ => by
        have source : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
        rw [source]
        exact (info.unfold.applyMany _).trans (x.valid ρ)
  if arity < args.length then
    -- Keep the extra operands visible to a match returning a function.
    -- The compiler can apply them in the selected branch.
    if body.getAppNumArgs ≥ 4 then
      if let some x := Select.guarded (e := e) next Γ info args shape ds none arity then return x
    return ← over next n us args shape arity ds
  let prior := priorSlots ds n args.length
  let f ← fixed <|> frame next d Γ [] prior d.type d.value args ds
  let lower := if unary.isSome then directBody next
    else if !(ds.inputs matches .idle) then inLoop next d.type
    else next
  let body ← lowerBody lower n f
    (memo := unary.isSome) (height := d.hints.getHeightEx)
  return ⟨body.decls,.call body.id f.codes.toArray,body.result,f.grows.trans body.grows,by
    intro p view h
    have defn : SafeDefinition (contextAt env p) n us.length d :=
      ⟨info.primitive,info.lookup,info.arity,info.safe⟩
    obtain ⟨lt,arity,code,op,link⟩ := body.valid p view h
    dsimp only at lt arity op link
    have bindings := f.valid p view (body.grows.trans h)
    have source : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape
    cases args with
    | nil =>
      have empty := f.size
      change f.codes.length = 0 at empty
      have z := List.eq_nil_of_length_eq_zero empty
      rw [z] at bindings ⊢
      obtain ⟨slots,original⟩ := emptyFrame bindings
      simp only [slots,original] at link
      exact cached ⟨lt,arity,op⟩
        (fun ρ => ⟨.empty,by rw [source]; exact defn.unfold⟩) link
    | cons a rest =>
      apply Parameter.forward source defn lt
      · exact op
      · rw [List.size_toArray,f.size]
        exact arity.symm
      · rw [arity]; simp
      · rw [List.toList_toArray]; exact bindings
      · exact link⟩

def constantApplication (std : Option (PLift (Numerals env))) (next : Lower env)
    (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) (n : @& Name) (us : @& List Level)
    (args : List Expr) (shape : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read)) :
    Option (Output env Γ e ds) := do
  let found := env.find? n
  match lookup : found with
  | some (.recInfo r) =>
    if args.length == r.getMajorIdx then return ← waiting next r e args ds
    if r.numMotives > 1 && args.length == r.getMajorIdx+1 && r.getMajorInduct != ``List then
      if let some emit := specializeRec next n Γ e ds.layouts.prefixes then return ← emit ds
    let elim ← eliminator (e := e) us.length lookup args shape
    return ← casesOn next elim ds fun major => do
      let arity := r.getMajorIdx + 1
      if arity < args.length then
        let head := (args.take arity).foldl .app (.const n us)
        let root ← Loop.root (e := head) us lookup (args.take arity)
          fun ρ => readApps ρ (.const n us) (args.take arity)
        let f ← Loop.emit next root major
        return ← applyAfter next f (args.drop arity) fun ρ => by
          have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := shape ρ
          unfold head
          rw [src,readApps,show ρ.read (.const n us) = .const n us.length by rfl]
          simp only [apps,← List.foldl_append,← List.map_append,List.take_append_drop]
      Loop.emit next (← Loop.root us lookup args shape) major
  | some (.ctorInfo info) =>
    -- Share small closed constructor expressions across callers. On large
    -- records the fields themselves have more opportunities for reuse.
    if e.approxDepth ≥ 6 && !e.hasLooseBVars && info.numFields != 0 &&
        args.length == info.numParams + info.numFields && n != ``List.cons then
      if let some (.inductInfo ind) := env.find? info.induct then
        if ind.isRec || (info.numFields ≤ 2 && e.approxDepth < 16) then
          return ← literalBody (directBody next) n Γ e ds
    let next := if info.numFields > 1 && e.approxDepth ≥ 16 then shareField next else next
    let value ← constructor (Γ := Γ) (k := us.length) next lookup args shape ds
    return if n == ``List.cons then value.methodList else value
  | some (.thmInfo _) => return ← proofField Γ e ds
  | _ => pure ()
  let ⟨d,info⟩ ← definitionAt? env n us.length found rfl
  definedApplication std next Γ e ds n us args shape d info

-- The function name and universe levels stay borrowed through dispatch.
def callSpine (std : Option (PLift (Numerals env))) (next : Lower env)
    (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) (fn : @& Expr) (args : List Expr) :
    (∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (args.map ρ.read)) → Option (Output env Γ e ds) :=
  match fn with
  | .app f x => fun step => callSpine std next Γ e ds f (x :: args) step
  | .const n us => fun step => constantApplication std next Γ e ds n us args step
  | fn => fun step => do
      let s : Site e [] := ⟨fn,args,step⟩
      -- A minor premise may return a function. Substitute its input slots
      -- even on partial application so that the recursive hypothesis stays
      -- delayed until the body uses it.
      if s.fn.isLambda && ((!s.args.isEmpty && s.args.all Expr.isBVar) ||
          (s.fn.getNumHeadLambdas ≤ s.args.length && (cheapPrefix env Γ s.fn s.args ||
            (s.fn.getNumHeadLambdas < s.args.length && forwards env s.fn && !duplicates s.fn s.args)))) then
        if let some ⟨x,red⟩ := ds.layouts.reuse e then
          return (← next Γ x ds).expand red
        if s.fn.data.approxDepth ≥ 32 then
          if let some x := Select.lambdaCase next Γ s ds then return x
        let x ← beta s.fn s.args
        let out ← next Γ x.expr ds
        return out.remember fun ρ => by
          have shape : ρ.read e = apps (ρ.read s.fn) (s.args.map ρ.read) := s.valid ρ
          rw [shape]
          exact x.valid ρ
      apply next s.fn s.args s.valid ds

def callDefinition (std : Option (PLift (Numerals env))) (next : Lower env) :
    Lower env := fun Γ e ds => do
  callSpine std next Γ e ds e [] fun _ => rfl

end Lean.Kernel.VM.Core
