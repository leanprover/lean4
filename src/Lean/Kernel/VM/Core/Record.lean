/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Util.InstantiateLevelParams
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.TreeSelect
import all Lean.Kernel.VM.Core.HistoryChainSource
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Refinement.Predecessor
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement.Arity
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Maker
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.ListArray
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Spec

/-! Saturated constructor calls pass just the fields. Partial applications retain
placeholders for the parameters until the final call. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {e : Expr} {ds : DeclBuffer env}

def remaining (env : Decls) (Γ : List Slot) : Expr → Option FieldTypes
  | .forallE _ dom body _ => do
    return field (← signatureOf? env Γ dom (packLists := true)) (← remaining env (.ignored :: Γ) body)
  | _ => some .nil

-- Only a parameter whose result sort can become Prop can change the
-- field mask under universe substitution.
def levelDependentFields : (@& Expr) → Bool
  | .forallE _ dom rest _ =>
    let changes := match dom.getForallBody with
      | .sort u => u.hasParam && !u.isNeverZero
      | _ => false
    changes || levelDependentFields rest
  | _ => false

def ctorMask (env : Decls) (info : ConstructorVal) (e : Expr) (arity : Nat) : Nat :=
  let ty := match e.getAppFn with
    | .const _ us =>
      if us.contains .zero && levelDependentFields info.type then
        info.type.instantiateLevelParams info.levelParams us
      else info.type
    | _ => info.type
  maskOf env arity ty true

-- Keep the captured fields when passing a partially applied constructor
-- as a function. Its remaining arguments follow the constructor telescope.
def captured (next : Lower env) {n : Name} {k : Nat} {info : ConstructorVal}
    (lookup : env.find? n = some (.ctorInfo info))
    (prim : Spec.primitive? env 134217728 n k = none) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n k) (args.map ρ.read))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let arity := info.numParams + info.numFields
  guard (info.numParams ≤ args.length && args.length < arity)
  let type := args.foldl (fun t a => if t.isForall then t.bindingBody!.instantiate1 a else t) info.type
  -- Expand one argument at a time until the saturated wrapper rule
  -- applies. Erase proof arguments such as the size proof in Vector.mk.
  if n == ``Array.mk || n == ``ByteArray.mk || n == ``String.ofByteArray || (Wrapper.layerOf n).isSome then
    let .forallE _ dom _ _ := type | none
    let arg ← if isProofType env dom then some (.data .erased) else signatureOf? env Γ dom (packLists := true)
    return ← etaOne next (← Inline.lift e 1) arg ds
  let inputs ← remaining env Γ type
  if ok : info.levelParams.length = k ∧ Cases.count inputs ≠ 0 ∧
      arity = args.length + Cases.count inputs then
    let mask := ctorMask env info e arity
    let parts ← items next Γ info.numParams (some mask) args ds
    let result := (parts.types.concat inputs).drop info.numParams
    let r := parts.decls.intern (.ctor n arity info.cidx info.numParams)
      ⟨n,arity,0,0,.ctor info.cidx info.numParams,false⟩ rfl
    if len : parts.codes.length = args.length then
      return ⟨r.table,.call r.id parts.codes.toArray,.more inputs (.data (.record n info.cidx result)),
        parts.grows.trans r.grows,by
          intro p view h
          obtain ⟨lt,idx⟩ := r.atIndex h
          have layout : RecordLayout (contextAt env p) p r.id n k info.cidx info.numParams
              (args.length + Cases.count inputs) := ⟨lt,by rw [idx],by rw [idx],
            by rw [idx]; exact ok.2.2,prim,info,lookup,ok.1,rfl,ok.2.2⟩
          apply Callback.parameter
          · apply ctorCallback (params := parts.types) shape layout ok.2.1
            · rw [List.toList_toArray]; exact parts.valid p view (r.grows.trans h)
            · rwa [List.size_toArray]
            · intro c; rw [FieldTypes.reps_drop,FieldTypes.reps_concat]
          · exact HasArity.pap (contextAt env p) lt (by rw [idx,List.size_toArray,len]; exact ok.2.2)
              ok.2.1 (by rw [idx]; rfl)⟩
    else none
  else none

-- In a nested recursion step, the type of the second argument is
-- computed by a mutual recursor over the first argument.
def nestedStep (env : Decls) (type : Expr) : Bool := Id.run do
  let .forallE _ _ (.forallE _ (.app fn (.bvar 0)) _ _) _ := type | return false
  let .const n _ := fn.getAppFn | return false
  let some (.defnInfo d) := env.find? n | return false
  let .const m _ := d.value.getLambdaBody.getAppFn | return false
  let some (.recInfo r) := env.find? m | return false
  return r.numMotives > 1

-- The generated history pair stores ⟨step t h, h⟩. Keep the recursive
-- result and erase the previous history. Any use of that field still
-- has to type check with the erased layout.
def historyPair (env : Decls) : List Expr → Bool
  | [.app _ t,_,.app (.app f u) h,z] => Id.run do
    unless t == u && h == z do return false
    let .const n _ := f.getAppFn | return false
    let some d := env.find? n | return false
    return nestedStep env (d.type.getForallBodyMaxDepth f.getAppNumArgs)
  | _ => false

def pairLayer : Wrapper.Layer := ⟨``PProd,``PProd.mk⟩

def packHistory (next : Lower env) {k : Nat} {info : ConstructorVal}
    (lookup : env.find? ``PProd.mk = some (.ctorInfo info))
    (prim : Spec.primitive? env 134217728 ``PProd.mk k = none) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const ``PProd.mk k) (args.map ρ.read))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  match ha : args with
  | [α,β,a,b] =>
    if ok : info.levelParams.length = k ∧ info.numParams = 2 ∧ info.numFields = 2 then
      let x ← next Γ a ds
      match h : x.data? with
      | some ty =>
        return .scalar x.decls x.code (.wrap pairLayer ty) x.grows fun p view keep =>
          NatCode.retype (by
            intro ρ v hv
            rw [shape,ha]
            exact .inl ⟨ρ.read a,[ρ.read b],Returns.ctor (params := [ρ.read α,ρ.read β])
              prim lookup ok.1 ok.2.1.symm ok.2.2.symm,
              ⟨by simp [Wrapper.Layer.indexed,pairLayer],by simp [Wrapper.Layer.single,pairLayer,scalarFields?]⟩,hv⟩)
            (x.data h p view keep)
      | none => none
    else none
  | _ => none

def constructor (next : Lower env) {n : @& Name} {k : Nat} {info : @& ConstructorVal}
    (lookup : env.find? n = some (.ctorInfo info)) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n k) (args.map ρ.read))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  match prim : Spec.primitive? env 134217728 n k with
  | none => do
    if ok : info.levelParams.length = k ∧ info.numParams + info.numFields = args.length then
      if zero : info.numFields = 0 then
        let r := ds.intern (.ctor n 0 info.cidx 0) ⟨n,0,0,0,.ctor info.cidx 0,false⟩ rfl
        return .scalar r.table (.call r.id #[]) (.record n info.cidx .nil) r.grows (by
          intro p _ h
          obtain ⟨bound,idx⟩ := r.atIndex h
          constructor
          intro vs ρ _ _ d s valid live
          have link : CtorLink (contextAt env p) p r.id n k info.cidx 0 [] [] (args.map ρ.read) :=
            ⟨bound,by rw [idx],by rw [idx],by rw [idx]; rfl,rfl,prim,info,lookup,ok.1,
              by simpa [zero] using ok.2,zero⟩
          rw [shape]
          obtain ⟨⟨fs, result, vs, value, rfl, rfl⟩, after⟩ := Realizes.nullaryCtor link valid live
          exact ⟨.inl ⟨#[],value,[],result,.nil⟩,after⟩)
      else
        let mut mask := ctorMask env info e args.length
        -- A field of a dependent pair can hold a pair of proofs. At universe
        -- zero its constructor is still visible to a nested recursor.
        let proofs := if mask >>> info.numParams == (1 <<< info.numFields) - 1 then 0 else
          match e.getAppFn with
          | .const _ us => if us.contains .zero then maskOf env args.length info.type true ^^^ mask else 0
          | _ => 0
        if eq : n = ``PProd.mk then
          if historyPair env args then
            if mask.testBit 2 then
              if let some value := packHistory (Γ := Γ) (k := k) next (eq ▸ lookup)
                  (eq ▸ prim) args (eq ▸ shape) ds then return value
            mask := mask &&& 0b0100
        let fields := args.drop info.numParams
        -- Defer formatting strings in branches that may never run.
        let compileField := fun (t : Expr) =>
          if t.isForall && t.bindingDomain!.isConstOf ``String then
            fun slots a ds =>
              if a.isApp then Deferred.suspend slots a .utf8 ds <|> next slots a ds
              else next slots a ds
          else next
        let parts ← itemsWithProofs compileField Γ
          (info.type.getForallBodyMaxDepth info.numParams) 0 (some (mask >>> info.numParams))
          (proofs >>> info.numParams) fields ds
        let r := parts.decls.intern (.ctor n info.numFields info.cidx 0)
          ⟨n,info.numFields,0,0,.ctor info.cidx 0,false⟩ rfl
        return .scalar r.table (.call r.id parts.codes.toArray)
          (.record n info.cidx parts.types) (parts.grows.trans r.grows) (by
            intro p view h
            obtain ⟨lt,idx⟩ := r.atIndex h
            have size : fields.length = info.numFields := by simp [fields]; omega
            have empty : parts.types.drop 0 = parts.types := by cases parts.types <;> rfl
            rw [← empty]
            refine NatCode.recordWith (es := fields) (k := k) (start := 0) (types := parts.types)
              (args.take info.numParams) ?shape ?site (by omega) ?valid
            case valid =>
              rw [List.toList_toArray]
              exact parts.valid p view (r.grows.trans h)
            · simpa [fields] using shape
            · exact ⟨lt,by rw [idx],by rw [idx],by rw [idx,size],prim,info,lookup,ok.1,
                by simp [Nat.min_eq_left (show info.numParams ≤ args.length by omega)], by simp [size]⟩)
    else captured next lookup prim args shape ds
  | _ => none

-- Lower one-field rows directly while walking the literal spine.
def literalRow (ordinary : @& (Name → Bool)) (next : Lower env) : Lower env := fun Γ e ds => do
  match (dependent := true) e with
  | .app (.const n []) a =>
    if e.approxDepth ≥ 6 || !ordinary n then return ← next Γ _ ds
    match lookup : env.find? n with
    | some (.ctorInfo info) =>
      if h : info.numParams = 0 ∧ info.numFields = 1 ∧ info.levelParams.length = 0 ∧
          (Spec.primitive? env 134217728 n 0).isNone then
        if ctorMask env info e 1 != 1 then return ← next Γ _ ds
        let x ← item next Γ a ds
        let r := x.decls.intern (.ctor n 1 info.cidx 0) ⟨n,1,0,0,.ctor info.cidx 0,false⟩ rfl
        return .scalar r.table (.call r.id #[x.code])
          (.record n info.cidx (field x.result .nil)) (x.grows.trans r.grows) (by
            intro p view keep
            obtain ⟨lt,atIndex⟩ := r.atIndex keep
            have drop : (field x.result .nil).drop 0 = field x.result .nil := by
              cases x.result <;> rfl
            rw [← drop]
            exact NatCode.recordWith (es := [a]) (k := 0) (start := 0) (types := field x.result .nil)
              [] (fun _ => rfl) ⟨lt,by rw [atIndex],by rw [atIndex],by rw [atIndex]; rfl,
                Option.isNone_iff_eq_none.mp h.2.2.2,info,lookup,h.2.2.1,h.1,by simp [h.2.1]⟩ (by simp)
              (component (x.sound p view (r.grows.trans keep)) .nil))
      else next Γ _ ds
    | _ => next Γ _ ds
  | _ => next Γ _ ds

theorem stuckFields {p : Program} (view : HasFields p) (ind : Name) :
    ∀ reason, p.fields? ind (.stuck reason) = none := by
  intro reason
  rw [view]
  simp [Lean.Kernel.VM.fields,scalarFields?,arrayFields?]

def projectRecord (ind : Name) (i : Nat) (x : Output env Γ e ds)
    (n : Name) (tag : Nat) (types : FieldTypes)
    (obj : ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      NatCode (contextAt env p) p Γ x.code e (.record n tag types)) :
    Option (Output env Γ (.proj ind i e) ds) := do
    match lookup : env.find? n with
    | some (.ctorInfo info) => do
      if ok : info.induct = ind then
        match atField : types.get? i with
        | some ty =>
          return .scalar x.decls (.proj ind i x.code) ty x.grows fun p view h => by
            exact .proj (stuckFields view _) (.record lookup ok atField) (obj p view h).demand
        | none =>
          match method : types.method? i with
          | some (args,out) =>
            return ⟨x.decls,.proj ind i x.code,.more args out,x.grows,fun p view h => by
              exact Callback.project rfl (stuckFields view _) lookup ok method (fun _ => .refl)
                (obj p view h)⟩
          | _ => none
      else none
    | _ => none

theorem unaryPath (bs : List Bool) (ok : bs.all id) (t : Spec.Term) :
    treeResult bs t = previousResult bs.length t := by
  induction bs generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.all_cons,id_eq,Bool.and_eq_true] at ok
    obtain ⟨rfl,ok⟩ := ok
    exact ih ok _

-- Read a type-level ι-rule without evaluating any recursive result.
def belowType (env : Decls) (e : Expr) : Option Expr := do
  if e.isAppOfArity ``PProd 2 then return e
  let r ← recursorSite env e
  let .const n _ := r.major.getAppFn | none
  let rule ← r.recursor.rules.find? (·.ctor == n)
  let fields := r.major.getAppArgs.extract r.recursor.numParams
  guard (rule.nfields == fields.size)
  let body := rule.rhs.beta (r.before.toArray ++ fields)
  return body.getAppFn.beta body.getAppArgs

-- The below type pairs a motive application with the child's history.
-- Stop at the motive even if the returned value itself has a pair type.
def belowShape (env : Decls) (dom : Expr) : Option BelowShape := do
  let .app (.app _ motive) x := dom | none
  let ⟨step,_⟩ ← History.unfoldStep env dom
  return shape motive x.approxDepth.toNat step
where
  shape (motive : Expr) : Nat → Expr → BelowShape
    | 0, _ => .unknown
    | k+1, e => Id.run do
      let some (.app (.app (.const ``PProd _) a) b) := belowType env e | return .unknown
      let fst := if a.isApp && a.appFn! == motive then .result else shape motive k a
      return .pair fst (shape motive k b)

theorem refineHistory {c : Refinement.Context} {p : Program} {vs ρ j out old pre}
    (slots : Slots c p Γ vs ρ) (idx : Γ[j]? = some (.treeBelow out old .unknown pre)) (ty : BelowShape) :
    Slots c p (Γ.set j (.treeBelow out ty .unknown pre)) vs ρ := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  refine ⟨by simpa using slots.size,?_,?_,?_⟩
  · intro i slot h s
    rw [List.length_set]
    rw [List.getElem?_set, ite_eq_left lt] at h
    split at h
    · subst i; cases h; exact slots.valid _ _ idx s
    exact slots.valid _ _ h _
  · intro i id moves t h
    rw [List.getElem?_set, ite_eq_left lt] at h
    split at h
    · cases h
    exact slots.recursive _ _ _ _ h
  · intro i id dst src acc t h
    rw [List.getElem?_set, ite_eq_left lt] at h
    split at h
    · cases h
    exact slots.loop _ _ _ _ _ _ h

-- Substitution reuses the original slot, including under deferred branches.
def lowerSubstituted (next : Lower env) (dom a : Expr) : Lower env := fun Γ e ds => do
  if let .bvar j := a then
    if let some ⟨.treeBelow out old .unknown pre,idx⟩ := evidence Γ[j]? then
      if let some ty@(.pair ..) := belowShape env dom then
        let x ← next (Γ.set j (.treeBelow out ty .unknown pre)) e ds
        return ⟨x.decls,x.code,x.result,x.grows,fun p view keep => by
          have b := x.sound p view keep
          exact ⟨b.plain, fun limit slots => b.sound limit (refineHistory slots idx ty)⟩⟩
  next Γ e ds

-- Follow the history without demanding the results of skipped steps.
def project (next : Lower env) (ind : Name) (i : Nat) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ind i e) ds) := do
  if e.isApp && exposed env ind 1 e then
    if let some (x,_) := fieldOf env ind i 1 e 1 then
      if let some y := next Γ x.expr ds then return y.expand x.valid
  if h : ind = ``PProd ∧ i = 0 then
    if let some ⟨(j,bs),red⟩ := belowView env Γ e then
      match l : Γ[j]? with
      | some (.below out offset) =>
        if ok : bs.all id then
          return ⟨ds,request (Γ.length-1-j) (HistoryQuery.read.index (offset + bs.length)),out,.refl,fun _ _ _ => by
            rw [h.1,h.2]
            exact requestBelow l fun ρ => by rw [← unaryPath bs ok]; exact red ρ⟩
      | some (.treeBelow out shape root pre) =>
        if (shape.follow root bs).firstIsResult then
          return ⟨ds,treeRequest (Γ.length-1-j) (pre ++ bs),out,.refl,fun _ _ _ => by
            rw [h.1,h.2]
            exact requestTree l red⟩
      | _ => pure ()
  -- A named projection inside a projection can hide the child selector.
  if ind == ``PProd && i == 0 && (e.isAppOf ``PProd.fst || e.isAppOf ``PProd.snd) then
    if let some ⟨obj,red⟩ := History.unfoldStep env e then
      if obj.isProj then
        let child ← next Γ (.proj ind i obj) ds
        return child.expand fun ρ => (red ρ).project ind i
  match eq : e with
  | .proj ``PProd side (.bvar j) =>
    match l : Γ[j]? with
    | some (.siblings left right) =>
      if ok : ind = ``PProd ∧ side = 0 ∧ i < 2 then
        return ⟨ds,request (Γ.length-1-j) i,(if i = 0 then left else right),.refl,fun _ _ _ => by
          rw [eq,ok.1,ok.2.1]
          exact requestSibling l ok.2.2⟩
    | some (.children out) =>
      if ok : ind = ``PProd ∧ i = 0 ∧ side < 2 then
        return ⟨ds,request (Γ.length-1-j) side,out,.refl,fun _ _ _ => by
          rw [eq,ok.1,ok.2.1]
          exact requestChild l ok.2.2⟩
    | _ => pure ()
  | .bvar j =>
    match l : Γ[j]? with
    | some (.child out) =>
      if ok : ind = ``PProd ∧ i = 0 then
        return ⟨ds,request (Γ.length-1-j) 0,out,.refl,fun _ _ _ => by
          rw [eq,ok.1,ok.2]
          exact requestOnly l⟩
    | some (.projected n idx out) => do
      if ok : ind = n ∧ i = idx then
        return ⟨ds,.var (Γ.length-1-j),out,.refl,fun p view keep => by
          refine ⟨by cases out <;> rfl,?_⟩
          intro env' ρ limit slots d s valid live
          have result := (Parameter.var (c := contextAt env p) (p := p) rfl l).sound limit slots d s valid live
          rw [eq,ok.1,ok.2]
          exact ⟨by cases out <;> exact result.1 _,result.2⟩⟩
    | _ => pure ()
  | _ => pure ()
  let x ← next Γ e ds
  match repr : x.data? with
  | some .bottom =>
    return .scalar x.decls x.code .bottom x.grows fun p view h =>
      .retype (a := e) (α := .bottom) (fun _ _ stuck => stuck) (x.data repr p view h)
  | some (.wrap layer ty) =>
    if ok : ind = layer.ind ∧ i = 0 ∧ Wrapper.Layer.valid (context env) layer then
      return .scalar x.decls x.code ty x.grows fun p view keep =>
        NatCode.retype (by
          intro ρ v arg
          rw [ok.1,ok.2.1]
          obtain ⟨v,s⟩ := v
          by_cases dead : ∃ why, v = .stuck why
          · obtain ⟨why,rfl⟩ := dead
            exact ty.stuck _ _ _ _
          · exact Wrapper.peel (c := contextAt env p) (L := layer) ok.2.2 arg
              (fun why h => dead ⟨why,h⟩)) (x.data repr p view keep)
    else none
  | some (.family [(``PProd.mk,[some 0,none])] (.cons ty .nil)) =>
    let ts := field (.data ty) (.cons (History.Chain.chain (.data ty)) .nil)
    projectRecord ind i x ``PProd.mk 0 ts fun p view h =>
      .retype (fun _ _ => History.Chain.expose (out := .data ty)) (x.data repr p view h)
  | some (.family [(``PProd.mk,[some 0,none])] (.method acc out .nil)) =>
    let ts := field (.more acc out) (.cons (History.Chain.chain (.more acc out)) .nil)
    projectRecord ind i x ``PProd.mk 0 ts fun p view h =>
      .retype (fun _ _ => History.Chain.expose (out := .more acc out)) (x.data repr p view h)
  | some .utf8 =>
    if h : ind = ``String ∧ i = 0 ∧ ArrayAccess.first (context env) ``String.ofByteArray ``String then
      return .scalar x.decls (.proj ``String 0 x.code) .bytes x.grows fun p view keep => by
        rw [h.1,h.2.1]
        exact .strField (.ofFields view) h.2.2 (x.data repr p view keep)
    else if ind == ``String && i == 1 then return .erased
    else none
  | some .bytes =>
    if h : ind = ``ByteArray ∧ i = 0 ∧ Bytes.checkDataField (context env) then
      return .scalar x.decls (.proj ``ByteArray 0 x.code) (.array Bytes.byte) x.grows fun p view keep => by
        rw [h.1,h.2.1]
        exact .bytesField (.ofFields view) h.2.2 (x.data repr p view keep)
    else none
  | some (.array ty) =>
    if h : ind = ``Array ∧ i = 0 then
      match lookup : env.find? ``Array.mk with
      | some (.ctorInfo info) =>
        if ok : info.induct = ``Array then
          return .scalar x.decls (.proj ``Array 0 x.code) (.list ty) x.grows fun p view keep => by
            rw [h.1,h.2]
            exact NatCode.projectArray (by rw [view]; exact fun _ => rfl)
              (stuckFields view _) lookup ok (x.data repr p view keep)
        else none
      | _ => none
    else none
  | some (.record n tag types) => projectRecord ind i x n tag types (x.data repr)
  | _ => none

end Lean.Kernel.VM.Core
