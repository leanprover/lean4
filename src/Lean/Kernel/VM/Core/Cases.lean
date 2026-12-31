/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.InputSlot
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.KnownCase
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Spec

/-! Emit a branch table for the layouts reachable from a recursor's major premise. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot} {r : Eliminator env e}

structure Arm (r : Eliminator env e) (target : Expr := e) (subject : Expr := r.major) where
  row : Row
  expr : Expr
  source : Source r row expr target subject

abbrev Saved (env : Decls) := Std.TreeMap UInt64 (Minor env)

def save (r : Eliminator env e) (cache : Saved env) (x : Arm r) : Saved env :=
  cache.insert (mixHash e.hash x.row.name.hash)
    ⟨e,r.major,r.inductiveVal,x.row.name,Cases.count x.row.fields,x.expr,x.source⟩

def recover (r : Eliminator env e) (row : Row) (cache : Saved env) :
    Option {b : Expr // Source r row b} := do
  let some m := cache[mixHash e.hash row.name.hash]? | none
  if h : m.ctor = row.name ∧ m.arity = Cases.count row.fields ∧
      m.ind.name = r.inductiveVal.name ∧ m.ind.hasEta = r.inductiveVal.hasEta ∧
      Closed.same m.target e ∧ Closed.same m.subject r.major then
    return ⟨m.expr,by
      intro ρ σ v fs ret view shift fields
      obtain ⟨ctor,arity,name,eta,expr,subj⟩ := h
      have major : ρ.read m.subject = ρ.read r.major := Closed.same_agree subj _ _
      have target : ρ.read m.target = ρ.read e := Closed.same_agree expr _ _
      have unpack : Spec.unpack m.ind v = Spec.unpack r.inductiveVal v := by
        cases v <;> simp only [Spec.unpack,eta,name]
      rw [← target]
      exact m.source ρ σ (by rw [major]; exact ret) (by rw [unpack,ctor]; exact view)
        (by rwa [arity]) (by rwa [arity])⟩
  else none

abbrev Shifts (r : Eliminator env e) := List (Sigma (Shifted r))

def shiftAt (r : Eliminator env e) (n : Nat) (cache : Shifts r) :
    Option (Shifted r n × Shifts r) := do
  if let some ⟨k,x⟩ := cache.find? (fun row => row.fst == n) then
    if eq : k = n then return ⟨eq ▸ x,cache⟩
  let x ← r.shift n
  return (x,⟨n,x⟩::cache)

-- Inspect all reachable rules before emitting code. Falling back after
-- compiling the first arm duplicates work at each nested recursor.
def prepare (r : Eliminator env e) (descend : Bool)
    (front : {xs : Array Expr // xs = r.before.reverse.toArray}) (rows : List Row) (cache : Shifts r := [])
    (saved : Option (Saved env) := none) :
    Option {xs : List (Arm r) // xs.map (·.row) = rows} :=
  match rows with
  | [] => some ⟨[],rfl⟩
  | row :: rows => do
    let (⟨b,source⟩,cache) ←
      if let some simple := saved.bind (recover r row) <|> DirectMinor.branch r row front then
        pure (simple,cache)
      else do
        let (shift,cache) ← shiftAt r (Cases.count row.fields) cache
        pure (← r.branch row descend (some shift),cache)
    let ⟨xs,shape⟩ ← prepare r descend front rows cache saved
    return ⟨⟨row,b,source⟩::xs,congrArg (row :: ·) shape⟩

variable {a b : Expr}

structure Table (r : Eliminator env e) (Γ : List Slot) (rows : List Row)
    (ds : DeclBuffer env) (target subject : Expr) where
  decls : DeclBuffer env
  codes : Array Code
  result : MethodResult
  grows : Extends ds decls
  size : codes.size = r.names.size
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    ∀ z ∈ rows, Branch p r Γ z codes[z.tag]! result target subject

theorem widen {p : Program} {z : Row} {code : Code} {x y : MethodResult}
    (lift : Widen.Into x y) (branch : Branch p r Γ z code x b a) : Branch p r Γ z code y b a := by
  intro d vs ρ fields σ v us limit slots ret unpack shift values s valid live
  have res := branch d vs ρ limit slots ret unpack shift values s valid live
  exact ⟨lift _ _ _ _ res.1,res.2⟩

def multiple : ScalarType → Bool
  | .family rows _ => rows.length ≥ 2
  | .choice .. | .tree .. | .nat | .int | .bool | .list .. | .chunk .. => true
  | _ => false

def motiveResult? (motive major : Expr) (after : List Expr) : Option Expr := do
  let mut result := motive.beta #[major]
  for a in after do
    -- Each of the two forwarding matchers can wrap the motive in a lambda.
    let .forallE _ _ b _ := result.headBeta.headBeta | none
    result := b.instantiate1 a
  return result

def branchHint (env : Decls) (Γ : List Slot) (layouts : Layouts env)
    (r : Eliminator env e) (many : Bool) (infer : Expr → Option Expr) :
    Layouts env × Option ScalarType := Id.run do
  unless many && r.recursor.numMotives == 1 && r.recursor.numIndices == 0 do
    return (layouts,none)
  let some result := r.motive?.bind infer | return (layouts,none)
  let (layouts,res) := cachedSignature env Γ result layouts (complete := true)
  return (layouts, match res with | some (.data t) => some t | _ => none)

def lowerBranch (next : Lower env) (hint : Option ScalarType) (Γ : List Slot)
    (b : Expr) (ds : DeclBuffer env) : Output env Γ b ds :=
  match hint.bind (fun ty => Deferred.suspend Γ b ty ds) with
  | some out => out
  | none => lowerArm next Γ b ds

-- Catch-all continuations can have the same body in many rows. Reuse an
-- already compiled row when both its expression and its input layout agree.
structure Previous where
  fields : FieldTypes
  expr : Expr
  code : Code
  result : MethodResult

def Previous.Valid (x : Previous) (env : Decls) (Γ : List Slot)
    (ds : DeclBuffer env) := ∀ p : Program, HasFields p → Extends ds (linked p) →
      Parameter (contextAt env p) p (Cases.frame Γ x.fields true) x.code x.expr x.result.slot

abbrev Recent (env : Decls) (Γ : List Slot) (ds : DeclBuffer env) :=
  {xs : List Previous // ∀ x ∈ xs, x.Valid env Γ ds}

def Previous.check {ds : DeclBuffer env} (fields : FieldTypes) (expr : Expr) :
    Nat → Recent env Γ ds → Option (Output env (Cases.frame Γ fields true) expr ds)
  | 0,_ | _,⟨[],_⟩ => none
  | k+1,⟨x :: xs,ok⟩ => do
    if expr.hash == x.expr.hash then
      if same : fields = x.fields ∧ Closed.same expr x.expr then
        let src : Output env (Cases.frame Γ fields true) x.expr ds :=
          ⟨ds,x.code,x.result,.refl,by rw [same.1]; exact ok x (.head _)⟩
        return src.expand fun ρ => by
          have eq : ρ.read expr = ρ.read x.expr := Closed.same_agree same.2 _ _
          rw [eq]; exact .refl
    Previous.check fields expr k ⟨xs,fun y h => ok y (.tail _ h)⟩

def tableAux (next : Lower env) (hint : Option ScalarType) (r : Eliminator env e) (Γ : List Slot)
    (size : Nat) (len : size = r.names.size)
    (arms : List (Arm r b a)) (tags : arms.Pairwise (fun x y => x.row.tag ≠ y.row.tag))
    (ds : DeclBuffer env) (prev : Recent env Γ ds) :
    Option (Table r Γ (arms.map (·.row)) ds b a) :=
  match arms with
  | [] => none
  | ⟨z,body,source⟩::ys => do
    let x : Output env (Cases.frame Γ z.fields true) body ds :=
      match Previous.check z.fields body 8 prev with
      | some x => x
      | none =>
        let ty := if size ≥ 8 || body.data.approxDepth ≥ 9 then hint else none
        lowerBranch next ty (Cases.frame Γ z.fields true) body ds
    have head : ∀ p : Program, HasFields p → Extends x.decls (linked p) →
        Branch p r Γ z x.code x.result b a := by
      intro p fields keep d vs ρ args σ v us limit slots ret unpack shift values s valid
      exact ((x.sound p fields keep).sound limit slots d s valid).expand
        (source ρ σ ret unpack shift values)
    if ok : z.tag < size then
      have fresh := List.pairwise_cons.mp tags
      if empty : ys = [] then
        return ⟨x.decls, Array.replicate size x.code, x.result, x.grows, by simpa using len, by
          intro p view h w mem
          obtain rfl : w = z := by simpa [empty] using mem
          rw [getElem!_pos _ _ (by simpa using ok),Array.getElem_replicate]
          exact head p view h⟩
      let last : Recent env Γ x.decls :=
        ⟨⟨z.fields,body,x.code,x.result⟩ :: prev.val, by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | earlier
          · exact x.sound
          · exact fun p view keep => prev.property w earlier p view (x.grows.trans keep)⟩
      let tail ← tableAux next hint r Γ size len ys fresh.2 x.decls last
      let ⟨result,l,h⟩ ← Widen.combine x.result tail.result
      return ⟨tail.decls,tail.codes.set! z.tag x.code,result,x.grows.trans tail.grows,
        by rw [Array.size_set!,tail.size],by
          intro p view keep w mem
          rcases List.mem_cons.mp mem with rfl | rest
          · rw [Array.getElem!_set!_self _ _ _ (by rw [tail.size,←len]; exact ok)]
            exact widen l (head p view (tail.grows.trans keep))
          · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp rest
            have ne := fresh.1 a ha
            rw [Array.getElem!_set!_ne _ _ _ _ ne]
            exact widen h (tail.valid p view keep a.row rest)⟩
    else none

def table (next : Lower env) (hint : Option ScalarType) (r : Eliminator env e) (Γ : List Slot)
    (size : Nat) (len : size = r.names.size)
    (arms : List (Arm r b a)) (ds : DeclBuffer env) :
    Option (Table r Γ (arms.map (·.row)) ds b a) :=
  if ok : uniqueTags size (fun x => x.row.tag) arms then
    tableAux next hint r Γ size len arms (uniqueTags_ok ok) ds ⟨[],by simp⟩
  else none

theorem picked {p : Program} {ty : ScalarType} {z : Row} {code : Code}
    {q : Option {x // Source r z x b a}}
    (h : Prepared env p (Cases.frame Γ z.fields true) code b ty (q.map Subtype.val)) :
    Branch p r Γ z code (.data ty) b a := by
  intro d vs ρ args σ v us limit slots ret unpack shift values s valid live
  cases q with
  | some step =>
    have src : NatCode (contextAt env p) p (Cases.frame Γ z.fields true) code step.val ty := h
    exact (src.sound limit slots d s valid).expand (step.property ρ σ ret unpack shift values) live
  | none =>
    have fail : NatCode (contextAt env p) p (Cases.frame Γ z.fields true) code b .bottom := h
    obtain ⟨⟨why,blocked⟩,ok⟩ := fail.sound limit slots d s valid live
    refine ⟨?_,ok⟩
    generalize eval p d (vs ++ args) code s = res at blocked ⊢
    obtain ⟨val,store⟩ := res
    change val = .stuck why at blocked
    subst val
    exact ty.stuck _ _ _ _

-- A surviving induction hypothesis requires the loop compiler. Inspect
-- recursive rules before committing to a branch table.
def delayHint (env : Decls) (r : Eliminator env e)
    (hint : Option ScalarType) : Option ScalarType := do
  let ty ← hint
  guard (!r.inductiveVal.isRec)
  return ty

def occupied : Code → Bool
  | .block .. => true
  | _ => false

-- Only the proof enumerates the rows. The VM keeps the existing record
-- descriptors and materializes the selected row when it loads that block.
def taggedRows : ScalarType → List Row
  | .record name tag ts => [⟨name,tag,ts⟩]
  | .choice a b => taggedRows a ++ taggedRows b
  | _ => []

structure Tags (r : Eliminator env e) (base : Nat) where
  codes : Array Code
  sources : Array ScalarType
  size : codes.size = r.names.size

def Tags.has {base} (t : Tags r base) (z : Row) : Prop :=
  ∃ i, t.sources[i]? = some (.record z.name z.tag z.fields) ∧ t.codes[z.tag]! = .block (base+i) 0

def collect {base} (s : Tags r base) (src : ScalarType) :
    Option {t : Tags r base // Covers r src (taggedRows src) ∧
      (∀ z, s.has z → t.has z) ∧ ∀ z ∈ taggedRows src, t.has z} :=
  match src with
  | .choice a b => do
    let ⟨mid,left,keep,earlier⟩ ← collect s a
    let ⟨t,right,preserve,later⟩ ← collect mid b
    return ⟨t,by
      rw [taggedRows]
      intro p view v w u h
      exact Or.elim h
        (left.include (fun _ hz => List.mem_append_left _ hz) p view v w u)
        (right.include (fun _ hz => List.mem_append_right _ hz) p view v w u),
      fun z h => preserve z (keep z h),by
        intro z h
        rw [taggedRows,List.mem_append] at h
        exact h.elim (fun h => preserve z (earlier z h)) (later z)⟩
  | .record name tag fs =>
    if bound : tag < r.names.size then
      have lt : tag < s.codes.size := by rwa [s.size]
      if ok : r.names[tag] = name ∧ occupied s.codes[tag] = false then
        let code := Code.block (base+s.sources.size) 0
        some ⟨⟨s.codes.set! tag code,s.sources.push (.record name tag fs),
            by rw [Array.size_set!,s.size]⟩,
          by rw [taggedRows]; exact coversRecord (by rw [Array.getElem?_eq_getElem bound,ok.1]),by
            intro z h
            obtain ⟨i,get,eq⟩ := h
            have ne : tag ≠ z.tag := by
              intro same
              have bad := ok.2
              rw [← getElem!_pos s.codes tag lt,same,eq] at bad
              contradiction
            refine ⟨i,?_,?_⟩
            · have iLt := (Array.getElem?_eq_some_iff.mp get).choose
              rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt iLt)]
              exact get
            · rw [Array.getElem!_set!_ne _ _ _ _ ne]
              exact eq,by
            intro z h
            simp [taggedRows] at h
            subst z
            exact ⟨s.sources.size,Array.getElem?_push_size,Array.getElem!_set!_self _ _ _ lt⟩⟩
      else none
    else none
  | _ => none

def delayedTable (r : Eliminator env e) (Γ : List Slot) (ty : ScalarType)
    (pick : (z : Row) → Option {x // Source r z x b a})
    (src : ScalarType) (ds : DeclBuffer env) :
    Option {_t : Table r Γ (taggedRows src) ds b a // Covers r src (taggedRows src)} := do
  -- A small match can still forward large continuations. Instantiate only the selected arm.
  guard (r.names.size ≥ 8 || b.data.approxDepth ≥ 16)
  guard (Deferred.independent ds Γ b)
  let base := ds.size
  let ⟨⟨codes,rows,size⟩,cover,_,full⟩ ← collect (r := r) (base := base)
    ⟨Array.replicate r.names.size .erased,Array.emptyWithCapacity r.names.size,by simp⟩ src
  let job : BlockInput := {
    slots := fun i => match rows[i-base]? with
      | some (.record _ _ fs) => Cases.frame Γ fs true
      | _ => []
    result := ty
    prepare := fun i _ => do
      let .record name tag fields ← rows[i-base]? | none
      (pick ⟨name,tag,fields⟩).map Subtype.val
  }
  let g ← Deferred.group b job ds rows.size
  return ⟨⟨g.decls,codes,.data ty,g.grows,size,by
    intro p view keep z mem
    obtain ⟨i,hit,val⟩ := full z mem
    rw [val]
    apply picked (q := pick z)
    have h := g.sound i (Array.getElem?_eq_some_iff.mp hit).choose p view keep
    simpa [job,base,hit] using h⟩,cover⟩

def pickRow (r : Eliminator env e) (descend : Bool)
    (front : {xs : Array Expr // xs = r.before.reverse.toArray}) (z : Row) :
    Option {b // Source r z b} :=
  DirectMinor.branch r z front <|> r.branch z descend

def guardedTag (ind : Name) : Expr → Option Nat
  | .lam _ _ (.forallE _ (.app (.app (.app (.const ``Eq _) _) (.lit (.natVal n)))
      (.app f (.bvar 0))) _ _) _ =>
    if f.isAppOf (Name.str ind "ctorIdx") then some n else none
  | _ => none

def casesOn (next : Lower env) (r : Eliminator env e) (ds : DeclBuffer env)
    (loop : Output env Γ r.major ds → Option (Output env Γ e ds)) (shared := false) :
    Option (Output env Γ e ds) := do
  if let some ⟨x,red⟩ := ds.layouts.reuse e then
    return (← next Γ x ds).expand red
  if let some ⟨body,red⟩ := r.iota then
    let result ← next Γ body ds
    return result.remember red
  let raw ← next Γ r.major ds
  let major := KnownCase.tag (raw.forMajor r.recursor.getMajorInduct)
  match value : major.data? with
  | none => none
  | some ty =>
    let (layouts,hint) := branchHint env Γ major.decls.layouts r (multiple ty)
      (motiveResult? · r.major r.after)
    if let some result := delayHint env r hint then
      let pick := pickRow r (r.recursor.numMotives > 1 && concreteRows ty)
        r.prefix
      if let some ⟨arms,cover⟩ := delayedTable (b := e) (a := r.major) r Γ result pick ty
          {major.decls with layouts} then
        return ⟨arms.decls,.cases r.recursor.getMajorInduct major.code r.names arms.codes,
          arms.result,major.grows.trans arms.grows,fun p view h =>
            dispatch view (major.data value p view (arms.grows.trans h)) cover (arms.valid p view h)⟩
    let ⟨rows,layout⟩ ← KnownCase.reachable r ty
    let some ⟨sources,eq⟩ := prepare r (r.recursor.numMotives > 1 && concreteRows ty)
      r.prefix rows [] (if shared then some ds.layouts.minors else none) | loop raw
    let layouts := if shared then
      {layouts with minors := sources.foldl (save r) layouts.minors} else layouts
    let arms ← table next hint r Γ r.names.size rfl sources {major.decls with layouts}
    return ⟨arms.decls,.cases r.recursor.getMajorInduct major.code r.names arms.codes,
      arms.result,major.grows.trans arms.grows,fun p view h =>
        dispatch view (major.data value p view (arms.grows.trans h)) (eq.symm ▸ layout) (arms.valid p view h)⟩

-- Check the recursor depth once. Quotients and projected matchers
-- may also be forwarded, without a direct recursor plan.
inductive Staging where
  | immediate
  | single
  | nested
  | inlineOnly

-- An overapplied matcher may forward its continuations to a second
-- matcher. Check this extra layer only while staging a selected call.
def constantHead (env : Decls) (n : Name) (body : @& Expr)
    (applied : Option Bool := none) : Option Staging := do
  if n == ``Quot.mk || n == ``Quot.lift || n == ``Quot.rec then return .inlineOnly
  match env.find? n with
  | some (.recInfo _) => return .immediate
  | some (.defnInfo d) =>
    let .const m _ := d.value.getLambdaBody.getAppFn | none
    if m == ``Quot.mk || m == ``Quot.lift || m == ``Quot.rec then return .inlineOnly
    match env.find? m with
    | some (.recInfo _) => return .single
    | some (.defnInfo g) =>
      let some extra := applied | none
      let arity := d.value.getNumHeadLambdas
      let args := body.getAppNumArgs
      guard (arity < args || (extra && arity == args && args ≥ 8))
      let .const k _ := g.value.getLambdaBody.getAppFn | none
      guard (env.find? k matches some (.recInfo _))
      return .nested
    | _ => none
  | _ => none

def forwardHead (env : Decls) (body : @& Expr) : Option Staging := do
  let head := body.getAppFn
  if let .const n _ := head then return ← constantHead env n body
  let fn := match head with
    | .proj ``PProd 0 x => x.getAppFn
    | f => f
  -- A match with an equation abstracts over its subject and then
  -- applies that abstraction to the subject and a reflexivity proof.
  let fn := if fn.isLambda && fn.getNumHeadLambdas < body.getAppNumArgs &&
      body.getAppArgs.back!.isAppOf ``Eq.refl then fn.getLambdaBody.getAppFn else fn
  let .const n _ := fn | none
  let _ ← constantHead env n body
  return .inlineOnly

def forwards (env : Decls) (e : Expr) : Bool :=
  (forwardHead env e.getLambdaBody).isSome

end Lean.Kernel.VM.Core
