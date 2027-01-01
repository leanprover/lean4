/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.SourceTerm
import all Lean.Kernel.VM.Run
import all Std.Data.TreeMap.Lemmas
import Std.Data.HashMap.Basic
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Search
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Transport
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Spec

/-! A compiled expression remains valid when we append declarations for the rest of the program. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

abbrev context (env : Decls) : Refinement.Context := ⟨env,134217728,none⟩

abbrev contextAt (env : Decls) (p : Program) : Refinement.Context :=
  {context env with program := some p}

abbrev HasFields (p : Program) :=
  p.fields? = Lean.Kernel.VM.fields

-- A failed preparation can only produce a stuck value. This permits
-- delaying the construction of the minor premise until its first use.
def Prepared (env : Decls) (p : Program) (slots : List Slot)
    (code : Code) (e : Expr) (ty : ScalarType) (src : Option Expr) : Prop :=
  NatCode (contextAt env p) p slots code (src.getD e) (if src.isSome then ty else .bottom)

def Loaded (env : Decls) (p : Program) (i : Nat) : Prop :=
  p.state.frozen = true ∧ ∀ {d : Decl} {k e job}, p.decls[i]? = some d →
    d.op = .pending k e (some job) → ∀ {body}, p.state.blocks[i]? = some body →
      Prepared env p (job.slots i) body e job.result (job.prepare i e)

structure Entry where
  name : Name
  arity : Nat
  slots : List Slot
  id : Nat
  result : MethodResult
  source : Expr
  layout : UInt64

-- Reject incompatible calls before comparing large callback and record layouts.
def Entry.hint : List Slot → UInt64
  | .method (.cons a _) (.data r) _ :: _ => mixHash a.layoutHash r.layoutHash
  | .value a :: .value b :: _ => mixHash a.layoutHash b.layoutHash
  | _ => 0

@[inline] def restoreCall (t : CompiledCall) : Entry :=
  ⟨t.name,t.arity,t.slots,t.id,t.result,t.source,t.layout⟩

def Entry.correct (t : Entry) (env : Decls) (p : Program) : Prop :=
  t.id < p.decls.size ∧ p.decls[t.id]!.arity = t.arity ∧
    ∃ code, p.decls[t.id]!.op = .body code ∧
      Parameter (contextAt env p) p t.slots code t.source t.result.slot

-- A block of rank k may use a function whose suspended branches have rank below k.
def Below (env : Decls) (p : Program) (rank : Nat) : Prop :=
  p.state.frozen = true ∧ ∀ {i d k e job}, p.decls[i]? = some d →
    d.op = .pending k e (some job) → k < rank → Loaded env p i

theorem Below.mono {env p a b} (h : Below env p b) (le : a ≤ b) : Below env p a :=
  ⟨h.1,fun get op lt => h.2 get op (Nat.lt_of_lt_of_le lt le)⟩

def MethodsOk (env : Decls) (xs : SavedMethods) : Prop :=
  ∀ ⦃i : UInt64⦄ ⦃v : SavedMethod⦄, xs[i]? = some v →
    ∀ ρ : Locals, Reduces (context env) (.proj v.ind v.index (ρ.read v.receiver)) (ρ.read v.field)

def Static.decl : Static → Decl
  | .builtin n => (descriptor n).getD default
  | .typedBinary n =>
    match builtin? n with
    | some (.ternary 6 f) => ⟨n,2,3,0,.prim (.binary (f .erased)),false⟩
    | _ => default
  | .ctor n arity tag params => ⟨n,arity,0,0,.ctor tag params,false⟩
  | .unknown n => ⟨n,0,0,0,.unknown,false⟩

def StaticsOk (p : Program) (xs : CallIndex) : Prop :=
  ∀ ⦃i : UInt64⦄ ⦃a : Static⦄ ⦃j : Nat⦄, xs.fixed[i]? = some (a,j) → p.decls[j]? = some a.decl

def SavedKey.Correct (env : Decls) (k : SavedKey) : Prop :=
  ∀ p : Program, SearchRule.Projection (contextAt env p) (some k.name) k.ty k.read

def KeysOk (env : Decls) (xs : SavedKeys) : Prop :=
  ∀ ⦃i : UInt64⦄ ⦃k : SavedKey⦄, xs[i]? = some k → SavedKey.Correct env k

def IndexOk (env : Decls) (p : Program) (xs : CallIndex) : Prop :=
  MethodsOk env xs.methods ∧ StaticsOk p xs ∧ KeysOk env xs.keys ∧
  ∀ ⦃i : UInt64⦄ ⦃t : CompiledCall⦄, t ∈ xs.calls.getD i [] → Below env p t.rank → (restoreCall t).correct env p

structure Image where
  decls : Array Decl
  needs : Program → Prop
  imported : Program → Prop

def segment (env : Decls) (imports : CallIndex) (rank : Nat) (ds : Array Decl) : Image :=
  ⟨ds,(fun p => IndexOk env p imports ∧ Below env p rank),
    fun p => IndexOk env p imports⟩

def linked (p : Program) : Image := ⟨p.decls,(fun q => q = p),fun _ => True⟩

structure Extends (ds es : Image) : Prop where
  get : ∀ ⦃i : Nat⦄ ⦃d : Decl⦄, ds.decls[i]? = some d → es.decls[i]? = some d
  needs : ∀ p, es.needs p → ds.needs p
  imports : ∀ p, ds.imported p → es.imported p

variable {env : Decls} {Γ : List Slot}
  {a b e : Expr} {n : Name} {ty : ScalarType}

theorem Extends.refl {xs : Image} : Extends xs xs :=
  ⟨fun _ _ h => h, (fun _ h => h),fun _ h => h⟩

theorem Extends.trans {xs ys zs : Image} (h : Extends xs ys) (g : Extends ys zs) : Extends xs zs :=
  ⟨fun _ _ t => g.get (h.get t),(fun p t => h.needs p (g.needs p t)),fun p t => g.imports p (h.imports p t)⟩

def Entry.Valid (t : Entry) (env : Decls) (ds : Image) : Prop :=
  ∀ (p : Program), HasFields p → Extends ds (linked p) → t.correct env p

structure FieldEntry (env : Decls) extends SavedMethod where
  valid : ∀ ρ : Locals, Reduces (context env) (.proj ind index (ρ.read receiver)) (ρ.read field)

-- While compiling one loop, record the layouts passed to its recursive
-- slot. Nested loops and the second pass never start another search.
inductive LoopPass where
  | idle
  | collect (slot : Nat) (args : FieldTypes) (narrowed : Bool := false)
  | fixed

-- A reduced minor applies to every layout with the same constructor and
-- number of fields. Its proof mentions no emitted code or declaration IDs.
structure Minor (env : Decls) where
  target : Expr
  subject : Expr
  ind : InductiveVal
  ctor : Name
  arity : Nat
  expr : Expr
  source : ∀ (ρ σ : Locals) {v fs},
    Returns (context env) (ρ.read subject) [] v →
    Spec.unpack ind v = some (ctor,fs) →
    Cases.drop arity σ = ρ →
    (List.range arity).reverse.map σ.subst = fs →
    Reduces (context env) (ρ.read target) (σ.read expr)

-- The same open application can occur under many argument layouts.
-- Record just the reduction. Its result still compiles in the current frame.
structure StepEntry (env : Decls) where
  input : Expr
  result : Expr
  valid : ∀ ρ : Locals, Reduces (context env) (ρ.read input) (ρ.read result)

def StepEntry.key (e : Expr) := e.hash &&& 1023

structure KeyEntry (env : Decls) extends SavedKey where
  valid : SavedKey.Correct env toSavedKey

-- A closed recursor prefix can be moved under the binder for its major premise.
def Independent (fn : Expr) := ∀ ρ : Locals, Spec.read fn 1 (fun _ => .stuck) = ρ.read fn

abbrev Prefixes := Std.TreeMap UInt64 {fn : Expr // Independent fn}

structure Layouts (env : Decls) where
  signatures : LayoutCache := {}
  nestedList : Option Name := none
  keys : Std.TreeMap UInt64 (KeyEntry env) := {}
  compared : Std.TreeMap UInt64 {ty : ScalarType // Transport.CanCompare (context env) env ty} := {}
  minors : Std.TreeMap UInt64 (Minor env) := {}
  prefixes : Prefixes := {}
  reductions : Std.TreeMap UInt64 (StepEntry env) := {}
  forks : Std.TreeMap UInt64 Bool := {}
  -- Recompiling an outer loop can also recompile its nested loops.
  loopRetries : Nat := 64
  -- A second attempt can duplicate all the work in a nested loop.
  allowRetry : Bool := true

def cacheStep (e : Expr) := e.hasLooseBVars && e.approxDepth > 3 && e.approxDepth < 64

def Layouts.reuse (cache : Layouts env) (e : Expr) :
    Option {x : Expr // ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read x)} := do
  guard (cacheStep e)
  let some item := cache.reductions[StepEntry.key e]? | none
  guard (item.input.hash == e.hash)
  if eq : Closed.same e item.input then
    return ⟨item.result,fun ρ => by
      rw [show ρ.read e = ρ.read item.input from Closed.same_agree eq _ _]
      exact item.valid ρ⟩
  else none

def Layouts.remember (cache : Layouts env) (item : StepEntry env) : Layouts env := Id.run do
  let tail := match cache.reuse item.result with
    | none => item
    | some ⟨x,red⟩ => ⟨item.input,x,fun ρ => (item.valid ρ).trans (red ρ)⟩
  return {cache with reductions := cache.reductions.insert (StepEntry.key item.input) tail}

-- The old buffer can survive a failed compilation. Use persistent structures
-- for both declarations and the index of previously compiled definitions.
structure DeclBuffer (env : Decls) where
  -- A body may use loaded code up to limit. Record only the rank it needs.
  limit : Nat
  rank : Nat
  base : Array Decl
  rev : List Decl
  size : Nat
  imports : CallIndex
  index : CompiledCalls
  projections : Std.TreeMap UInt64 (FieldEntry env)
  fixed : Std.TreeMap UInt64 (Static × Nat)
  inputs : LoopPass
  layouts : Layouts env
  saved : ∀ {i : UInt64} {a : Static} {j : Nat}, fixed[i]? = some (a,j) →
    (base ++ rev.reverse.toArray)[j]? = some a.decl ∨ imports.fixed[i]? = some (a,j)
  valid : base.size + rev.length = size
  sound : ∀ {i : UInt64} {t : CompiledCall}, t ∈ index.getD i [] → (restoreCall t).Valid env (segment env imports t.rank (base ++ rev.reverse.toArray))

variable {ds : DeclBuffer env}

def loadReserve : Nat := 2^48

def DeclBuffer.empty : DeclBuffer env := ⟨2 * loadReserve,0,#[],[],0,{},{},{},{},.idle,{},by simp,rfl,by simp⟩

-- Constructors and primitives are independent of the local context.
-- A projection can have free variables. Its certificate covers every closing substitution.
def DeclBuffer.published (ds : DeclBuffer env) : CallIndex :=
  ⟨ds.index,ds.imports.methods ∪ (ds.projections.map fun _ v => v.toSavedMethod),ds.fixed,
   ds.imports.keys ∪ (ds.layouts.keys.map fun _ v => v.toSavedKey)⟩

theorem DeclBuffer.published_ok (ds : DeclBuffer env) (ok : MethodsOk env ds.imports.methods) :
    MethodsOk env ds.published.methods := by
  intro i v h
  simp only [published,Std.TreeMap.getElem?_union,Std.TreeMap.getElem?_map] at h
  cases eq : ds.projections[i]? with
  | none => rw [eq] at h; exact ok h
  | some entry =>
    rw [eq] at h
    cases h
    exact entry.valid

theorem DeclBuffer.keys_ok (ds : DeclBuffer env) (ok : KeysOk env ds.imports.keys) :
    KeysOk env ds.published.keys := by
  intro i v h
  simp only [published,Std.TreeMap.getElem?_union,Std.TreeMap.getElem?_map] at h
  cases eq : ds.layouts.keys[i]? with
  | none => rw [eq] at h; exact ok h
  | some entry =>
    rw [eq] at h
    cases h
    exact entry.valid

theorem extendsCons (ds : DeclBuffer env) (d : Decl) (k := ds.rank) :
    Extends (segment env ds.imports k (ds.base ++ ds.rev.reverse.toArray))
      (segment env ds.imports k (ds.base ++ (d :: ds.rev).reverse.toArray)) := by
  rw [show ds.base ++ (d :: ds.rev).reverse.toArray = (ds.base ++ ds.rev.reverse.toArray).push d by simp]
  constructor
  · intro j x h
    have lt := (Array.getElem?_eq_some_iff.mp h).choose
    change ((ds.base ++ ds.rev.reverse.toArray).push d)[j]? = some x
    rw [Array.getElem?_push]
    split <;> first | exact h | exact False.elim (Nat.ne_of_lt lt (by assumption))
  · exact fun _ h => h
  · exact fun _ h => h

def DeclBuffer.push (ds : DeclBuffer env) (d : Decl) : DeclBuffer env :=
  ⟨ds.limit,ds.rank,ds.base,d :: ds.rev,ds.size+1,ds.imports,ds.index,ds.projections,ds.fixed,ds.inputs,ds.layouts,
    fun h => (ds.saved h).imp_left (fun h => (extendsCons ds d).get h),congrArg Nat.succ ds.valid,by
      intro i t atKey p view keep
      exact ds.sound atKey p view ((extendsCons ds d t.rank).trans keep)⟩

def DeclBuffer.toArray (ds : DeclBuffer env) := ds.base ++ ds.rev.reverse.toArray

def DeclBuffer.get? (ds : DeclBuffer env) (i : Nat) : Option Decl :=
  if i < ds.base.size then ds.base[i]? else ds.rev[ds.size - (i + 1)]?

instance : CoeOut (DeclBuffer env) (Array Decl) := ⟨DeclBuffer.toArray⟩

instance : CoeOut (DeclBuffer env) Image :=
  ⟨fun ds => segment env ds.imports ds.rank ds.toArray⟩

def DeclBuffer.requireRank (ds : DeclBuffer env) (n : Nat) : DeclBuffer env :=
  {ds with rank := max ds.rank n}

-- Equal heights receive the same cap across callers. Reserve the low bits
-- for loads within each definition and keep the bottom interval for nesting.
def DeclBuffer.localRank (ds : DeclBuffer env) (height : UInt32) : DeclBuffer env :=
  let limit := if height == 0 then ds.limit - (ds.limit - loadReserve) / (ds.size + 2)
    else min ds.limit (loadReserve + (height.toNat <<< 16))
  {ds with limit, rank := 0}

theorem DeclBuffer.localRank_bounds (ds : DeclBuffer env) (height : UInt32) :
    min ds.limit loadReserve ≤ (ds.localRank height).limit ∧ (ds.localRank height).limit ≤ ds.limit := by
  simp only [localRank]
  split
  · rw [← Nat.sub_sub_eq_min]
    exact ⟨Nat.sub_le_sub_left (Nat.div_le_self _ _) _,Nat.sub_le _ _⟩
  · omega

def DeclBuffer.resume (ds parent : DeclBuffer env) : DeclBuffer env :=
  {ds with limit := parent.limit, rank := max ds.rank parent.rank}

theorem Extends.raiseRank (ds : DeclBuffer env) (n : Nat) : Extends ds (ds.requireRank n) :=
  ⟨fun _ _ h => h,fun _ h => ⟨h.1,h.2.mono (Nat.le_max_left _ _)⟩,fun _ h => h⟩

theorem Extends.mergeRank {x y : DeclBuffer env} {height : UInt32} (g : Extends (x.localRank height) y) :
    Extends x (y.requireRank x.rank) := by
  refine ⟨g.get,?_,g.imports⟩
  intro p h
  exact ⟨(g.needs p ((Extends.raiseRank y _).needs p h)).1, h.2.mono (Nat.le_max_right _ _)⟩

-- One definition can be called at several layouts. Keep each compiled body
-- and check the name, argument slots and specialized source before reuse.
def DeclBuffer.save (ds : DeclBuffer env) (t : Entry) (ok : t.Valid env ds) : DeclBuffer env :=
  let x : CompiledCall := ⟨t.name,t.arity,t.slots,t.id,t.result,t.source,t.layout,ds.rank⟩
  -- Eviction can cause exponential recompilation when many shared
  -- subexpressions have the same hash.
  let prev := ds.index.getD t.name.hash []
  { ds with
    index := ds.index.insert t.name.hash (x :: prev)
    sound := by
      intro i v h
      rw [Std.TreeMap.getD_insert] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | mem
        · exact ok
        · exact ds.sound mem
      · exact ds.sound h }

theorem DeclBuffer.lookup {i t} (hit : t ∈ ds.index.getD i []) (rank : t.rank ≤ ds.rank) :
    (restoreCall t).Valid env ds := by
  intro p fields keep
  refine ds.sound hit p fields ⟨keep.get,?_,fun _ _ => trivial⟩
  intro q h
  have ready := keep.needs q h
  exact ⟨ready.1,ready.2.mono rank⟩

theorem DeclBuffer.toArray_push (ds : DeclBuffer env) (d : Decl) :
    (ds.push d).toArray = ds.toArray.push d := by
  simp [toArray,push]

theorem DeclBuffer.size_eq (ds : DeclBuffer env) : ds.toArray.size = ds.size := by
  simp [toArray,ds.valid]

theorem Extends.push (d : Decl) : Extends ds (ds.push d) := extendsCons ds d

theorem Extends.last {d : Decl} {p : Program} (h : Extends (ds.push d) (linked p)) :
    ds.size < p.decls.size ∧ p.decls[ds.size]! = d := by
  have idx := h.get (i := ds.size) (d := d) (by
    change (ds.push d).toArray[ds.size]? = some d
    rw [DeclBuffer.toArray_push,← ds.size_eq]
    exact Array.getElem?_push_size)
  change p.decls[ds.size]? = some d at idx
  exact ⟨(Array.getElem?_eq_some_iff.mp idx).choose, by simp [getElem!_def,idx]⟩

structure Reference (ds : DeclBuffer env) (d : Decl) where
  table : DeclBuffer env
  id : Nat
  grows : Extends ds table
  atIndex : ∀ {p : Program}, Extends table (linked p) → id < p.decls.size ∧ p.decls[id]! = d

theorem DeclBuffer.staticAt {i : UInt64} {a : Static} {j : Nat} {p : Program}
    (seen : ds.fixed[i]? = some (a,j)) (keep : Extends ds (linked p)) :
    p.decls[j]? = some a.decl := by
  rcases ds.saved seen with found | imported
  · exact keep.get found
  · exact (keep.needs p rfl).1.2.1 imported

-- Build the declaration only on a miss. A hit needs just the static descriptor.
def DeclBuffer.internStatic (ds : DeclBuffer env) (a : Static) :
    Reference ds a.decl := Id.run do
  let i := match a with
    | .ctor n .. | .builtin n | .typedBinary n | .unknown n => n.hash
  match seen : ds.fixed[i]? with
  | some (b,j) =>
    if same : b = a then
      return ⟨ds,j,.refl,by
        intro es keep
        have h := ds.staticAt seen keep
        change es.decls[j]? = some b.decl at h
        rw [same] at h
        exact ⟨(Array.getElem?_eq_some_iff.mp h).choose, by simp [getElem!_def,h]⟩⟩
  | none => pure ()
  let d := a.decl
  let table := ds.push d
  let new : DeclBuffer env := { table with
    fixed := table.fixed.insert i (a,ds.size)
    saved := by
      intro k b j hit
      rw [Std.TreeMap.getElem?_insert] at hit
      split at hit
      · cases hit
        left
        change table.toArray[ds.size]? = some _
        rw [show table = ds.push d from rfl,DeclBuffer.toArray_push,← ds.size_eq]
        exact Array.getElem?_push_size
      · exact table.saved hit }
  return ⟨new,ds.size,.push d,fun {_} h => Extends.last (ds := ds) (d := d) h⟩

def DeclBuffer.intern (ds : DeclBuffer env) (a : Static) (d : Decl) (ok : a.decl = d) :
    Reference ds d := ok ▸ ds.internStatic a

def DeclBuffer.boolean (ds : DeclBuffer env) (b : Bool) : Reference ds (boolDecl b) :=
  ds.intern (.ctor (boolName b) 0 b.toNat 0) _ rfl

structure Output (env : Decls) (Γ : List Slot) (e : Expr) (start : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  result : MethodResult
  grows : Extends start decls
  sound : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Parameter (contextAt env p) p Γ code e result.slot

-- Keep exact emptiness in record fields and call frames. Ordinary data
-- consumers see the same element layout as for any other plain list.
@[inline] def Output.data? (x : Output env Γ e ds) : Option ScalarType :=
  match x.result with
  | .data (.emptyList ty) => some (.list ty)
  | .data ty => some ty
  | .more .. => none

theorem Output.raw (x : Output env Γ e ds) (isData : x.result = .data ty)
    (p : Program) (fields : HasFields p) (keep : Extends x.decls (linked p)) :
    NatCode (contextAt env p) p Γ x.code e ty := by
  have cert := x.sound p fields keep
  rw [isData] at cert
  exact ⟨cert.sound⟩

theorem Output.data (x : Output env Γ e ds) (isData : x.data? = some ty)
    (p : Program) (fields : HasFields p) (keep : Extends x.decls (linked p)) :
    NatCode (contextAt env p) p Γ x.code e ty := by
  unfold data? at isData
  split at isData
  · cases Option.some.inj isData
    exact Widen.empty.code (x.raw (by assumption) p fields keep)
  · cases Option.some.inj isData
    exact x.raw (by assumption) p fields keep
  · contradiction

def Output.scalar (decls : DeclBuffer env) (code : Code) (ty : ScalarType)
    (grows : Extends ds decls) (proof : ∀ p : Program, HasFields p → Extends decls (linked p) →
      NatCode (contextAt env p) p Γ code e ty) : Output env Γ e ds :=
  ⟨decls,code,.data ty,grows,fun p fields keep => ⟨rfl,(proof p fields keep).sound⟩⟩

def blockedCallAs {env : Decls} (Γ : List Slot) (e : Expr)
    (ds : DeclBuffer env) (ty : ScalarType) (n : Name) : Output env Γ e ds :=
  let r := ds.intern (.unknown n) ⟨n,0,0,0,.unknown,false⟩ rfl
  .scalar r.table (.call r.id #[]) ty r.grows fun p _ h => by
    obtain ⟨lt,index⟩ := r.atIndex h
    constructor
    intro vs ρ _ _ d s valid
    exact Unavailable.unknown (p := p) (i := r.id) ⟨lt,by rw [index]⟩
      (by rw [index]) _ _ _ _ _ _ valid

def blockedCall {env : Decls} (Γ : List Slot) (e : Expr)
    (ds : DeclBuffer env) (ty : ScalarType) : Output env Γ e ds :=
  blockedCallAs Γ e ds ty (e.getAppFn.constName?.getD .anonymous)

def Output.expandWith (x : Output env Γ a ds)
    (red : MethodsOk env ds.imports.methods → ∀ ρ : Locals, Reduces (context env) (ρ.read b) (ρ.read a)) :
    Output env Γ b ds :=
  ⟨x.decls, x.code, x.result, x.grows, fun p fields h => by
    have body := x.sound p fields h
    exact ⟨body.plain, fun {vs ρ} limit slots d s valid =>
      (body.sound limit slots d s valid).expand (red ((x.grows.trans h).needs p rfl).1.1 ρ)⟩⟩

def Output.expand (x : Output env Γ a ds)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read b) (ρ.read a)) :
    Output env Γ b ds :=
  x.expandWith fun _ => red

def Output.remember (x : Output env Γ a ds)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read b) (ρ.read a)) :
    Output env Γ b ds := Id.run do
  let out := x.expand red
  unless cacheStep b do return out
  let layouts := x.decls.layouts.remember ⟨b,a,red⟩
  return {out with decls := {out.decls with layouts}}

def Output.lit (n : Nat) (bounded : Scalar.bounded n)
    (src : ∀ ρ : Locals, Reduces (context env) (ρ.read e) (.lit (.natVal n))) :
    Output env Γ e ds :=
  .scalar ds (.lit (.natVal n)) .nat .refl fun _ _ _ => .lit bounded src

def Output.erased : Output env Γ e ds :=
  .scalar ds .erased .erased .refl fun _ _ _ => .erased

def Output.var (i : Nat) (out : MethodResult) (slot : Γ[i]? = some out.slot) :
    Output env Γ (.bvar i) ds :=
  ⟨ds,.var (Γ.length-1-i),out,.refl,fun _ _ _ => .var (by cases out <;> rfl) slot⟩

def Output.letE {n dom nd} (x : Output env Γ a ds)
    (y : Output env (x.result.slot :: Γ) b x.decls) :
    Output env Γ (.letE n dom a b nd) ds :=
  ⟨y.decls,.letE x.code y.code,y.result,x.grows.trans y.grows,fun p fields h => by
    have rhs := x.sound p fields (y.grows.trans h)
    have body := y.sound p fields h
    refine ⟨body.plain,?_⟩
    intro vs ρ limit slots d s valid
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      refine Realizes.letE (rhs.sound limit slots d _ valid) ?_
      intro v s' value
      exact body.sound limit (slots.pushParameter _ rhs.plain value.1) d s' value.2⟩

-- The proof relates the instruction to the declaration at its final index.
def Output.call (key : Name) (prim : Prim) (impl : builtin? key = some prim)
    (xs : Array Code) (out : ScalarType) (table : DeclBuffer env) (grows : Extends ds table)
    (rule : ∀ {i} (p : Program), HasFields p → Extends table (linked p) → BuiltinAt p i key prim →
      NatCode (contextAt env p) p Γ (.call i xs) e out) :
    Output env Γ e ds :=
  let r := table.intern (.builtin key) (nativeDecl key prim) (by simp [Static.decl,descriptor,impl])
  .scalar r.table (.call r.id xs) out (grows.trans r.grows) fun p fields h => by
    obtain ⟨lt,atIndex⟩ := r.atIndex h
    obtain ⟨_,_,eq⟩ := native_eq impl
    exact rule p fields (r.grows.trans h)
      ⟨lt,by rw [atIndex]; rfl,⟨_,by rw [atIndex]; exact eq⟩⟩

theorem implements {p : Program} {i op} (h : BuiltinAt p i n op) :
    Implements p.decls[i]!.op op := by
  obtain ⟨origin, entry⟩ := h.entry
  exact ⟨n,origin,entry⟩

def Output.typedBinary (key : Name) (f : Binary)
    (impl : builtin? key = some (.ternary 6 (fun _ => f)))
    (x y : Code) (out : ScalarType) (table : DeclBuffer env) (grows : Extends ds table)
    (rule : ∀ {i} (p : Program), HasFields p → Extends table (linked p) →
      PairLink p i f x y #[x,y] → NatCode (contextAt env p) p Γ (.call i #[x,y]) e out) :
    Output env Γ e ds :=
  let decl : Decl := ⟨key,2,3,0,.prim (.binary f),false⟩
  let r := table.intern (.typedBinary key) decl (by simp [Static.decl,impl,decl])
  .scalar r.table (.call r.id #[x,y]) out (grows.trans r.grows) fun p fields h => by
    obtain ⟨lt,atIndex⟩ := r.atIndex h
    exact rule p fields (r.grows.trans h) (.direct lt ⟨_,_,by rw [atIndex]⟩)

def Output.bool (b : Bool) {info : ConstructorVal} (h : BoolLayout env b info) :
    Output env Γ (.const (boolName b) []) ds :=
  let r := ds.boolean b
  .scalar r.table (.call r.id #[]) .bool r.grows fun p _ hp => by
    obtain ⟨lt,atIndex⟩ := r.atIndex hp
    exact .boolean rfl h ⟨lt,by rw [atIndex]; rfl⟩ (by rw [atIndex]; rfl) (by rw [atIndex]; rfl)

def Output.zero : Output env Γ (.const ``Nat.zero []) ds :=
  .call ``Nat.zero zeroOp rfl #[] .nat ds .refl fun _ _ _ ok =>
    .zero ⟨ok.bound,ok.arity⟩ (implements ok)

def Output.succ (x : Output env Γ a ds) (hx : x.data? = some .nat) :
    Output env Γ (.app (.const ``Nat.succ []) a) ds :=
  .call ``Nat.succ succOp rfl #[x.code] .nat x.decls x.grows fun p fields h ok =>
    .succ ok.bound (implements ok) (x.data hx p fields h)

def exceeds (limit : Nat) : Value → Bool
  | .nat n => n > limit
  | _ => false

def Output.guardNat {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {b : Expr}
    (limit : Nat) (y : Output env Γ b ds) (hy : y.data? = some .nat) :
    Output env Γ b ds := Id.run do
  if let .lit (.natVal m) := y.code then
    if m ≤ limit then
      return y
  let check := fun v => if exceeds limit v then .stuck `threshold else v
  let decl : Decl := ⟨`threshold, 1, 1, 0, .prim (.unary check), false⟩
  return .scalar (y.decls.push decl) (.call y.decls.size #[y.code]) .nat (y.grows.trans (.push decl))
    fun p fields hp => by
      obtain ⟨lt,atIndex⟩ := hp.last
      have src := y.data hy p fields ((Extends.push decl).trans hp)
      apply NatCode.ofSucc
      intro vs ρ lim slots d s valid
      refine Realizes.unaryPrim (f := check) valid lt ⟨_,_,by rw [atIndex]⟩
        (src.demand.sound lim slots d) ?_
      intro v s' h
      unfold unaryResult check
      split
      · exact h
      · split
        · exact ScalarType.nat.stuck _ _ _ _
        · exact h

@[inline] def Output.guardNat? {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {b : Expr}
    (limit? : Option Nat) (y : Output env Γ b ds) : Output env Γ b ds :=
  match limit? with
  | some limit =>
    if hy : y.data? = some .nat then y.guardNat limit hy else y
  | none => y

theorem foldNat {c p a b key ty f x y z}
    (nat : NatPrimitive key ty) (prim : scalar? key = some (.binary f))
    (lhs : NatCode c p Γ (.lit (.natVal x)) a .nat)
    (rhs : NatCode c p Γ (.lit (.natVal y)) b .nat)
    (result : f (.nat x) (.nat y) = .nat z) :
    NatCode c p Γ (.lit (.natVal z)) (.app (.app (.const key []) a) b) ty := by
  apply NatCode.ofSucc
  intro vs ρ limit slots d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  intro _
  obtain ⟨_,hx,small,ret⟩|⟨_,hx⟩ := lhs.literalAt limit slots s
  · cases hx
    obtain ⟨_,hy,bound,out⟩|⟨_,hy⟩ := rhs.literalAt limit slots s
    · cases hy
      have cert := nat.sound limit prim small bound ret out (debit s)
      rw [result] at cert
      exact ⟨cert, valid⟩
    · cases hy
  · cases hx

def Output.binary (name : Name) (f : Binary) (ty : ScalarType)
    (nat : NatPrimitive name ty) (prim : scalar? name = some (.binary f))
    (x : Output env Γ a ds) (y : Output env Γ b x.decls)
    (hx : x.data? = some .nat) (hy : y.data? = some .nat) :
    Output env Γ (.app (.app (.const name []) a) b) ds :=
  -- Each Fin numeral contains a remainder, including those in match alternatives.
  match left : x.code, right : y.code with
  | .lit (.natVal m), .lit (.natVal n) =>
    if name != ``Nat.mod || m ≥ 2^63 || n ≥ 2^63 then fallback
    else
      match result : f (.nat m) (.nat n) with
      | .nat v => .scalar y.decls (.lit (.natVal v)) ty (x.grows.trans y.grows) fun p fields h =>
        foldNat nat prim (left ▸ x.data hx p fields (y.grows.trans h)) (right ▸ y.data hy p fields h) result
      | _ => fallback
  | _, _ => fallback
where
  fallback : Output env Γ (.app (.app (.const name []) a) b) ds :=
    .call name (.binary f) (by simp [builtin?,prim]) #[x.code,y.code] ty y.decls
      (x.grows.trans y.grows) fun p fields h ok =>
      .binary nat prim ok.bound (implements ok) (x.data hx p fields (y.grows.trans h)) (y.data hy p fields h)

abbrev Lower (env : Decls) := (Γ : List Slot) → (e : Expr) → (ds : DeclBuffer env) →
  Option (Output env Γ e ds)

-- A retry can emit declarations and widen layouts. Only the permission
-- to retry is local to this invocation.
def Lower.withoutRetry (next : Lower env) : Lower env := fun Γ e ds => do
  let x ← next Γ e {ds with layouts.allowRetry := false}
  let decls := {x.decls with layouts.allowRetry := ds.layouts.allowRetry}
  return ⟨decls, x.code, x.result, by exact x.grows, by exact x.sound⟩

end Lean.Kernel.VM.Core
