/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.SourceTerm
import all Lean.Kernel.VM.Spec
import all Std.Data.HashMap.Lemmas
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.InputSlot
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Loader
import all Lean.Kernel.VM.Refinement.Freeze
import all Lean.Kernel.VM.Refinement.Deferred
import all Lean.Kernel.VM.Refinement.Unavailable

/-! Compile a branch on first use. Each deferred branch has smaller rank
than its caller. A compiled function can be reused by its siblings. -/

namespace Lean.Kernel.VM.Core.Deferred
open Lean Refinement

variable {env : Decls}

structure Delay (env : Decls) (Γ : List Slot) (e : Expr) (ty : ScalarType)
    (ds : DeclBuffer env) (prepare : Expr → Option Expr) where
  decls : DeclBuffer env
  grows : Extends ds decls
  sound : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Prepared env p Γ (.block ds.size 0) e ty (prepare e)

theorem extendsCopies (ds : DeclBuffer env) (n : Nat) (d : Decl) (k := ds.rank) :
    Extends (segment env ds.imports k (ds.base ++ ds.rev.reverse.toArray))
      (segment env ds.imports k (ds.base ++ (List.replicateTR.loop d n ds.rev).reverse.toArray)) := by
  rw [List.replicateTR_loop_eq,List.reverse_append, ← List.append_toArray, ← Array.append_assoc]
  constructor
  · intro j x h
    have lt : j < (ds.base ++ ds.rev.reverse.toArray).size := (Array.getElem?_eq_some_iff.mp h).choose
    change ((ds.base ++ ds.rev.reverse.toArray) ++ _)[j]? = some x
    rw [Array.getElem?_append_left lt]
    exact h
  · exact fun _ h => h
  · exact fun _ h => h

def copies (ds : DeclBuffer env) (n : Nat) (d : Decl) : DeclBuffer env :=
  ⟨ds.limit,ds.rank,ds.base,List.replicateTR.loop d n ds.rev,ds.size+n,ds.imports,ds.index,
    ds.projections,ds.fixed,ds.inputs,ds.layouts,
    fun h => (ds.saved h).imp_left (fun h => (extendsCopies ds n d).get h),
    by simp [List.replicateTR_loop_eq,← ds.valid]; omega,by
      intro i t atKey p view keep
      exact ds.sound atKey p view ((extendsCopies ds n d t.rank).trans keep)⟩

structure Group (env : Decls) (e : Expr) (job : BlockInput) (ds : DeclBuffer env)
    (n : Nat) where
  decls : DeclBuffer env
  grows : Extends ds decls
  sound : ∀ i, i < n → ∀ p : Program, HasFields p → Extends decls (linked p) →
    Prepared env p (job.slots (ds.size+i)) (.block (ds.size+i) 0) e job.result
      (job.prepare (ds.size+i) e)

def group (e : Expr) (job : BlockInput) (ds : DeclBuffer env) (n : Nat) :
    Option (Group env e job ds n) := do
  -- An unknown list element is valid only for nil. Infer the element
  -- layout from the arms before emitting any calls to their consumer.
  match job.result with
  | .chunk .bottom | .list .bottom => none
  | _ => pure ()
  if lo : 0 < ds.limit then
    let d : Decl := ⟨.anonymous,0,0,0,.pending (ds.limit-1) e (some job),false⟩
    return ⟨(copies ds n d).requireRank ds.limit,
        (extendsCopies ds n d).trans (.raiseRank (copies ds n d) _), fun i lt p _ keep => by
      have get : p.decls[ds.size+i]? = some d := by
        apply keep.get
        change (ds.base ++ (List.replicateTR.loop d n ds.rev).reverse.toArray)[ds.size+i]? = some d
        rw [List.replicateTR_loop_eq,List.reverse_append, ← List.append_toArray, ← Array.append_assoc,
          Array.getElem?_append_right (by simp [ds.valid])]
        simp [ds.valid,lt]
      have block : Loaded env p (ds.size+i) :=
        (keep.needs p rfl).2.2 (k := ds.limit-1) (e := e) (job := job) get rfl (by
          exact Nat.lt_of_lt_of_le (Nat.sub_lt lo (by decide)) (Nat.le_max_right _ _))
      unfold Prepared
      cases hit : p.state.blocks[ds.size+i]? with
      | none => exact .cold block.1 hit
      | some body =>
        have h := block.2 (job := job) (k := ds.limit-1) (e := e) get rfl hit
        exact .block block.1 hit h⟩
  else none

def delay (Γ : List Slot) (e : Expr) (ty : ScalarType) (ds : DeclBuffer env)
    (prepare : Expr → Option Expr) : Option (Delay env Γ e ty ds prepare) := do
  let g ← group e ⟨fun _ => Γ,ty,fun _ => prepare⟩ ds 1
  return ⟨g.decls,g.grows,g.sound 0 (by decide)⟩

-- Inspect recursive calls while collecting their layouts and counting
-- uses of the hypothesis. A helper can reuse the same slot for data.
def independent (ds : DeclBuffer env) (Γ : List Slot) (e : Expr) : Bool :=
  match ds.inputs with
  | .collect slot _ narrowed =>
    let i := Γ.length - (slot+1)
    !(slot < Γ.length && e.hasLooseBVar i &&
      (narrowed || (Γ[i]? matches some (.below (.more ..) _))))
  | _ => true

def suspend (Γ : List Slot) (e : Expr) (ty : ScalarType) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  guard (independent ds Γ e)
  let x ← delay Γ e ty ds some
  return .scalar x.decls (.block ds.size 0) ty x.grows x.sound

def start (env : Decls) (s : Array Decl) (imports : CallIndex := {}) (rank := 256) : DeclBuffer env :=
  ⟨rank,0,s,[],s.size,imports,imports.calls,{},imports.fixed,.idle,{},fun h => .inr h,by simp,by
    intro i t hit p _ keep
    exact (keep.needs p rfl).1.2.2.2 hit (keep.needs p rfl).2⟩

theorem start_toArray (env : Decls) (s : Array Decl) (xs : CallIndex) (rank : Nat) :
    (start env s xs rank).toArray = s := by simp [start,DeclBuffer.toArray]

theorem earlier {x y : Image} (g : Extends x y) : Linker.Earlier x.decls y.decls := by
  have bound (i : Nat) (lt : i < x.decls.size) :=
    Array.getElem?_eq_some_iff.mp (g.get (Array.getElem?_eq_getElem lt))
  constructor
  · apply Nat.le_of_not_gt
    intro h
    exact (Nat.lt_irrefl _) (bound y.decls.size h).choose
  · intro i lt
    obtain ⟨lt',eq⟩ := bound i lt
    rw [getElem!_pos x.decls i lt,getElem!_pos y.decls i lt',eq]

theorem entry {x y : Array Decl} (h : Linker.Earlier x y) {i : Nat} (lt : i < x.size) :
    x[i]? = y[i]? := by
  have lt' := Nat.lt_of_lt_of_le lt h.size
  rw [Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt',
    ←getElem!_pos x _ lt,←getElem!_pos y _ lt',h.get i lt]

theorem link {ds : DeclBuffer env} {p : Program} (pre : Linker.Earlier ds.toArray p.decls)
    (cache : IndexOk env p ds.imports)
    (ok : Below env p ds.rank) : Extends ds (linked p) := by
  constructor
  · intro i d h
    change ds.toArray[i]? = some d at h
    exact (entry pre (Array.getElem?_eq_some_iff.mp h).choose).symm.trans h
  · intro q h
    change q = p at h
    subst q
    exact ⟨cache,ok⟩
  · exact fun _ _ => trivial

theorem published {ds : DeclBuffer env} {p : Program}
    (fields : HasFields p) (pre : Linker.Earlier ds.toArray p.decls)
    (cache : IndexOk env p ds.imports) : IndexOk env p ds.published := by
  refine ⟨ds.published_ok cache.1,?_,ds.keys_ok cache.2.2.1,?_⟩
  · intro i a j hit
    rcases ds.saved hit with found | imported
    · change ds.toArray[j]? = some a.decl at found
      exact (entry pre (Array.getElem?_eq_some_iff.mp found).choose).symm.trans found
    · exact cache.2.1 imported
  intro i t mem below
  refine ds.sound mem p fields ⟨?_,?_,fun _ _ => trivial⟩
  · intro j d hit
    change ds.toArray[j]? = some d at hit
    exact (entry pre (Array.getElem?_eq_some_iff.mp hit).choose).symm.trans hit
  · intro q h
    change q = p at h
    subst q
    exact ⟨cache,below⟩

def task (ds : Array Decl) (id : Nat) : Option (Nat × Expr × BlockInput) := do
  let d ← ds[id]?
  let .pending k e (some job) := d.op | none
  return (k,e,job)

-- Keep the prefix in the VM state until the compiler releases its reference.
theorem prefix_eq {a b c : Array Decl} (h : Linker.Earlier a (b ++ c))
    (size : b.size = a.size) : a = b := by
  apply Array.ext size.symm
  intro i ha hb
  have eq := entry h ha
  rw [Array.getElem?_append_left hb,Array.getElem?_eq_getElem ha,Array.getElem?_eq_getElem hb] at eq
  exact Option.some.inj eq

structure Piece (env : Decls) (s : Table) (id : Nat) where
  extra : Array Decl
  body : Code
  bodies : CallIndex
  signatures : LayoutCache
  grows : Linker.Earlier s.decls (s.decls ++ extra)
  valid : ∀ (p : Program), HasFields p → Linker.Earlier (s.decls ++ extra) p.decls →
    IndexOk env p s.bodies → IndexOk env p bodies
  sound : ∀ (p : Program), HasFields p → Linker.Earlier (s.decls ++ extra) p.decls → IndexOk env p s.bodies →
    ∀ {k e job}, task s.decls id = some (k,e,job) → Below env p k →
      Prepared env p (job.slots id) body e job.result (job.prepare id e)

def compileTask (next : Lower env) (s : Table) (id k : Nat) (e : Expr) (job : BlockInput)
    (hit : task s.decls id = some (k,e,job)) : Option (Piece env s id) := do
  match ready : job.prepare id e with
  | none => none
  | some term => do
    let out ← next (job.slots id) term
      { start env s.decls s.bodies k with layouts := { signatures := s.signatures } }
    match h : out.data? with
    | none => none
    | some src => do
      let ⟨w⟩ ← Widen.into src job.result
      if same : out.decls.rank ≤ k ∧ out.decls.base.size = s.decls.size then
        have g : Linker.Earlier s.decls out.decls.toArray := by
          have h : Linker.Earlier (start env s.decls s.bodies k).toArray out.decls.toArray := earlier out.grows
          rwa [start_toArray] at h
        have eq : s.decls ++ out.decls.rev.reverse.toArray = out.decls.toArray :=
          congrArg (· ++ out.decls.rev.reverse.toArray) (prefix_eq g same.2)
        return ⟨out.decls.rev.reverse.toArray,out.code,out.decls.published,out.decls.layouts.signatures,
          by rwa [eq],by
          intro p fields pre cache
          rw [eq] at pre
          exact published fields pre (out.grows.imports p cache),by
          intro p fields pre cache k' e' job' hit' proof
          rw [eq] at pre
          rw [hit] at hit'
          cases hit'
          rw [ready]
          exact w.code (out.data h p fields (link pre (out.grows.imports p cache) (proof.mono same.1)))⟩
      else none

def unavailable (env : Decls) (s : Table) (id : Nat) : Piece env s id :=
  let d : Decl := ⟨.anonymous,0,0,0,.unknown,false⟩
  ⟨#[d], .call s.decls.size #[], s.bodies, s.signatures, (Linker.Earlier.refl _).push d, (fun _ _ _ h => h), by
    intro p _ pre _ k e job _ _
    rw [Array.append_singleton] at pre
    have lt : s.decls.size < (s.decls.push d).size := by simp
    have index : p.decls[s.decls.size]! = d := by
      rw [← pre.get _ lt,getElem!_pos (s.decls.push d) s.decls.size lt,Array.getElem_push_eq]
    unfold Prepared
    constructor
    intro vs ρ _ _ depth st valid
    exact Unavailable.unknown (p := p) (i := s.decls.size)
      ⟨Nat.lt_of_lt_of_le lt pre.size,by rw [index]⟩ (by rw [index]) _ _ _ _ _ _ valid⟩

def piece (next : Lower env) (s : Table) (id : Nat) : Piece env s id :=
  match hit : task s.decls id with
  | none => unavailable env s id
  | some (k,e,job) =>
    match compileTask next s id k e job hit with
    | none => unavailable env s id
    | some x => x

def load (next : Lower env) (id _k : Nat) (_e : Expr) (_n : Nat) (s : Table) : Table :=
  let x := piece next s id
  {s with
    decls := s.decls ++ x.extra, bodies := x.bodies, signatures := x.signatures,
    blocks := s.blocks.insert id x.body}

theorem loader {p : Program} {next : Lower env} (init : p.state.frozen = false) (code : p.load = load next) :
    Linker.Loader p := by
  refine ⟨init, ?_⟩
  intro i k e s miss
  rw [code]
  refine ⟨⟨(piece next s i).grows, ?_⟩,(piece next s i).body, ?_⟩
  · intro j b hit
    have ne : i ≠ j := by intro h; subst j; simp [miss] at hit
    simp [load,Std.HashMap.getElem?_insert,ne,hit]
  · simp [load]

def Ready (env : Decls) (p : Program) (s : Table) :=
  ∀ ⦃i : Nat⦄ ⦃d : Decl⦄ ⦃k : Nat⦄ ⦃e : Expr⦄ ⦃job : BlockInput⦄ ⦃body : Code⦄, p.decls[i]? = some d → d.op = .pending k e (some job) →
    s.blocks[i]? = some body → Below env p k →
      Prepared env p (job.slots i) body e job.result (job.prepare i e)

variable {next : Lower env} {s : Table}

-- Code and branch proofs depend only on the declaration prefix. Every later
-- program may extend that prefix before loading its own branches.
def Valid (env : Decls) (s : Table) :=
  ∀ q : Program, HasFields q → Linker.Earlier s.decls q.decls →
    IndexOk env q s.bodies ∧ Ready env q s

theorem history {p : Program} (code : p.load = load next)
    (base : Valid env {p.state with decls := p.decls})
    (trace : Linker.Loads p s) : Linker.Earlier p.decls s.decls ∧ Valid env s := by
  induction trace with
  | start => exact ⟨.refl _,base⟩
  | @step s i k e _ bound missing ih =>
    rw [code]
    let x := piece next s i
    refine ⟨ih.1.trans x.grows,?_⟩
    intro q fields pre
    have old := x.grows.trans pre
    obtain ⟨cache,prev⟩ := ih.2 q fields old
    refine ⟨x.valid q fields pre cache,?_⟩
    intro j d a b job body lookup op hit below
    simp only [load,Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      have eq' : i = j := by simpa using eq
      subst j
      cases Option.some.inj hit
      have h := (entry old bound).trans lookup
      exact x.sound q fields pre cache (by simp [task,h,op]) below
    · exact prev lookup op hit below

theorem allRanks {p : Program} (frozen : p.state.frozen = true) (ready : Ready env p p.state) :
    ∀ rank, Below env p rank := by
  intro rank
  induction rank with
  | zero => exact ⟨frozen,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ rank ih =>
    refine ⟨frozen,?_⟩
    intro i d k e job lookup op lt
    refine ⟨frozen,?_⟩
    intro d' k' e' job' lookup' op' body hit
    rw [lookup] at lookup'
    cases Option.some.inj lookup'
    rw [op] at op'
    cases op'
    exact ready lookup op hit (ih.mono (Nat.le_of_lt_succ lt))

def resume (env : Decls) (s : Table) : DeclBuffer env :=
  { start env s.decls s.bodies (DeclBuffer.empty (env := env)).limit with
    layouts := { signatures := s.signatures } }

theorem finalLink {p : Program} {ds : DeclBuffer env} {old : Table}
    (valid : Valid env old) (grows : Extends (resume env old) ds)
    (init : p.state.blocks = old.blocks) (index : p.state.bodies = ds.published)
    (code : p.load = load next) (view : HasFields p) (decls : p.decls = ds.toArray)
    (trace : Linker.Loads p s) : Extends ds (linked (freeze p s)) ∧ Valid env s := by
  have prior : Linker.Earlier old.decls ds.toArray := by
    have h : Linker.Earlier (start env old.decls old.bodies
        (DeclBuffer.empty (env := env)).limit).toArray ds.toArray := earlier grows
    rwa [start_toArray] at h
  obtain ⟨pre,proof⟩ := history (next := next) code (by
    intro q fields later
    rw [decls] at later
    obtain ⟨cache,ready⟩ := valid q fields (prior.trans later)
    constructor
    · change IndexOk env q p.state.bodies
      rw [index]
      exact published fields later (grows.imports q cache)
    · intro i d k e job body get op hit
      change p.state.blocks[i]? = some body at hit
      rw [init] at hit
      exact ready get op hit) trace
  rw [decls] at pre
  have ready := (proof (freeze p s) view (.refl _)).2
  have cache := (valid (freeze p s) view (prior.trans pre)).1
  exact ⟨link pre (grows.imports _ cache) (allRanks rfl ready ds.rank),proof⟩

end Lean.Kernel.VM.Core.Deferred
