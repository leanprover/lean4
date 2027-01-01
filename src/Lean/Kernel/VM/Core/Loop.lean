/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Reads
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Recursive
import all Lean.Kernel.VM.Core.History
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Spec

/-!
Compile a direct recursor as one loop. Each used induction hypothesis
selects its own child field in the current constructor.
-/

namespace Lean.Kernel.VM.Core.Loop
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot}

def update {Γ e ds} (out : MethodResult) (x : Output env Γ e ds) :
    Option (Output env Γ e ds) := do
  let .data target := out | do
    let ⟨ty,_,w⟩ ← Widen.combine out x.result
    return x.joined ty w
  match eq : x.data? with
  | none => none
  | some ty =>
    let ⟨w⟩ ← Widen.into ty target
    return .scalar x.decls x.code target x.grows fun p view keep => w.code (x.data eq p view keep)

variable {r : Eliminator env e} {src : ScalarType} {out : MethodResult} {z : Row}
  {ds ds' : DeclBuffer env} {rows : List Row}

structure Arms (r : Eliminator env e) (Γ : List Slot) (src : ScalarType)
    (out : MethodResult) (rows : List Row) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  codes : Array Code
  memo : Bool
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    ∀ z ∈ rows, Accepts p r Γ src z decls.size codes[z.tag]! out

def Arms.add (t : Arms r Γ src out rows ds') (z : Row) (fresh : ∀ w ∈ rows, z.tag ≠ w.tag)
    (x : Code) (g : Extends ds ds')
    (valid : ∀ p : Program, HasFields p → Extends ds' (linked p) →
      Accepts p r Γ src z t.decls.size x out) (memo := false) :
    Option (Arms r Γ src out (z::rows) ds) :=
  if ok : z.tag < t.codes.size then
    some ⟨t.decls,t.codes.set! z.tag x,t.memo || memo,g.trans t.grows,by
      intro p view keep w mem
      rcases List.mem_cons.mp mem with rfl | rest
      · rw [Array.getElem!_set!_self _ _ _ ok]
        exact valid p view (t.grows.trans keep)
      · rw [Array.getElem!_set!_ne _ _ _ _ (fresh w rest)]
        exact t.valid p view keep w rest⟩
  else none

theorem fixed {p : Program} {b : Expr} {x : Code} {i : Nat}
    (source : Source r z b)
    (rhs : Parameter (contextAt env p) p (args Γ src z) x b out.slot) :
    Accepts p r Γ src z i x out := by
  apply base
  intro d vs ρ fields σ v us limit slots ret unpack shift values s valid
  exact (rhs.sound limit slots d s valid).expand (source ρ σ ret unpack shift values)

-- Every nested recursor contributes a declaration. Recompiling the
-- enclosing minor would also recompile all its nested loops.
def hasBody : Nat → List Decl → Bool
  | n+1, d::ds => (d.op matches .body ..) || hasBody n ds
  | _, _ => false

def compileStep (next : Lower env) (out : MethodResult) (indices : List Nat)
    (locals : List Slot) (body : Expr) (ds : DeclBuffer env) :
    Option (Σ delay : Nat → Bool, List Nat × Bool × Output env (inputs delay out indices locals) body ds) := do
  let all := fun _ => true
  let first ← update out (lowerArm next (inputs all out indices locals) body ds)
  let mut shared := []
  let mut memo := false
  for i in indices, j in [:indices.length] do
    let slot := locals.length + j
    if History.reads first.decls slot first.code .possible > 1 then
      -- A skipped branch must not force its recursive calls.
      if History.reads first.decls slot first.code .direct > 0 then shared := i :: shared
      else memo := true
  if shared.isEmpty || !ds.layouts.allowRetry || hasBody (first.decls.size - ds.size) first.decls.rev then
    return ⟨all,shared,memo,first⟩
  -- A failed arm may have discarded nested loops. Avoid nested eager
  -- passes, even if no declarations survived.
  let delay := fun i => !shared.contains i
  let retry := next.withoutRetry (inputs delay out indices locals) body ds
  let some x := retry.bind (update out) | return ⟨all,shared,memo,first⟩
  if x.result != out then return ⟨all,shared,memo,first⟩
  return ⟨delay,[],memo,x⟩

-- Emit a jump to the same loop for each rule with a surviving induction
-- hypothesis. All branches must have the same result representation.
def compileRows (next : Lower env) (r : Eliminator env e) (Γ : List Slot)
    (src : ScalarType) (out : MethodResult) (rows : List Row)
    (tags : rows.Pairwise (fun x y => x.tag ≠ y.tag)) (ds : DeclBuffer env) :
    Option (Arms r Γ src out rows ds) :=
  match rows with
  | [] => some ⟨ds,Array.replicate r.names.size .erased,false,.refl,by simp⟩
  | z :: zs => do
    have fresh := List.pairwise_cons.mp tags
    let locals := args Γ src z
    if let some recCall := step r z then
      let ⟨delay,share,memo,x⟩ ← compileStep next out recCall.indices locals recCall.body ds
      if ok : (∀ i ∈ recCall.indices, locals[i]? = some (.value src)) ∧ x.result = out then
        let t ← compileRows next r Γ src out zs fresh.2 x.decls
        let y := bindCalls Γ src z t.decls.size delay share x.code locals.length recCall.indices
        return ← t.add (memo := memo) z fresh.1 y x.grows fun p view keep =>
          advance (delay := delay) (share := share) recCall ok.1
            (by have h := x.sound p view keep; rw [ok.2] at h; exact h)
      else none
    else
      let ⟨b,source⟩ ← r.branch z
      let x ← update out (lowerArm next locals b ds)
      if eq : x.result = out then
        let t ← compileRows next r Γ src out zs fresh.2 x.decls
        return ← t.add z fresh.1 x.code x.grows fun p view keep =>
          fixed source (by rw [← eq]; exact x.sound p view keep)
      else none

-- Infer the result layout from a nonrecursive branch. Its constructor
-- need not have tag zero.
structure Seed (r : Eliminator env e) (rows : List Row) where
  row : Row
  rest : List Row
  expr : Expr
  source : Source r row expr
  covers : ∀ w ∈ rows, w ∈ row :: rest

def seed (r : Eliminator env e) : (xs : List Row) → Option (Seed r xs)
  | [] => none
  | z :: zs => do
    if let some ⟨b,h⟩ := r.branch z then return ⟨z,zs,b,h,fun _ m => m⟩
    let a ← seed r zs
    return ⟨a.row,z :: a.rest,a.expr,a.source,by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | m
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp (a.covers w m) with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

-- A stuck seed need never be demanded. A constructor seed may only
-- cover part of the result type, e.g. none or the empty list.
def initial (r : Eliminator env e) (Γ : List Slot) {locals b ds}
    (x : Output env locals b ds) : Output env locals b ds := Id.run do
  unless x.result matches .data .bottom | .data (.record ..) | .data (.emptyList _) | .data (.list _) do return x
  let some m := r.motive? | return x
  let hints := List.replicate m.getNumHeadLambdas Slot.ignored ++ Γ
  let (layouts,layout) := cachedSignature env hints m.getLambdaBody x.decls.layouts
    (complete := x.result != .data .bottom)
  let x := { x with decls := { x.decls with layouts } }
  let some target := layout | return x
  let some ⟨ty,_,w⟩ := Widen.combine target x.result | return x
  return x.joined ty w

def emitPrepared (next : Lower env) (root : Root env e)
    (major : Output env Γ root.major ds) : Option (Output env Γ e ds) := do
  match value : major.data? with
  | none => none
  | some src =>
    let ⟨legal⟩ ← admits root.recursor.recursor.getMajorInduct src
    let ⟨rows,layout⟩ ← layouts root.recursor src
    let ⟨a,zs,b,source,sub⟩ ← seed root.recursor rows
    if ok : uniqueTags root.recursor.names.size Row.tag (a :: zs) then
      have fresh := List.pairwise_cons.mp (uniqueTags_ok ok)
      let init := initial root.recursor Γ (lowerArm next (args Γ src a) b major.decls)
      let rest ← compileRows next root.recursor Γ src init.result zs fresh.2 init.decls
      let arms ← rest.add a fresh.1 init.code init.grows fun p view keep =>
        fixed source (init.sound p view keep)
      let body := code root.recursor Γ arms.codes
      let child := entry arms.memo arms.decls.size body
      let decl : Decl := ⟨root.recursor.recursor.name,Γ.length+1,0,0,.body child,false⟩
      return ⟨arms.decls.push decl,.letE major.code body,init.result,
        (major.grows.trans arms.grows).trans (.push _),by
          intro p view h
          obtain ⟨bound,index⟩ := h.last
          have keep := (Extends.push _).trans h
          have plain : init.result.slot.plain := by cases init.result <;> rfl
          exact sound (root := root) (memo := arms.memo) view (major.data value p view (arms.grows.trans keep))
            (layout.include sub) plain legal ⟨bound,by rw [index],by rw [index]⟩ (arms.valid p view keep)⟩
    else none

def emit {ds : DeclBuffer env} {a : Expr} (next : Lower env) (root : Root env e)
    (input : Output env Γ a ds) : Option (Output env Γ e ds) := do
  if same : Lean.Kernel.VM.Closed.same root.major a then
    let major : Output env Γ root.major ds := input.expand (fun ρ => by
      have eq : ρ.read root.major = ρ.read a := Lean.Kernel.VM.Closed.same_agree same 0 ρ.subst
      rw [eq]
      exact .refl)
    let dom := mkAppN (mkConst root.recursor.inductiveVal.name)
      (root.recursor.before.take root.recursor.inductiveVal.numParams).toArray
    emitPrepared next root (major.initial dom true)
  else none

end Lean.Kernel.VM.Core.Loop
