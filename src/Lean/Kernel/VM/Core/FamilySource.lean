/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Check the root equation and the pair returned by the generated recursor.
A row may have any number of direct recursive arguments, mixed with payloads. -/

namespace Lean.Kernel.VM.Core.Tree.Wide
open Lean Refinement Derive
open Soundness (Closed fill)

def children (row : List (Option Nat)) := row.zipIdx.filterMap fun (ty,i) =>
  if ty.isNone then some i else none

def keep (n i : Nat) : Pattern := if i < n then .hole i else .stuck

structure Plan where
  recursor : Name
  arity : Nat
  ind : Name
  levels : Nat
  parameters : List Expr
  indices : Nat

def Plan.params (q : Plan) := q.parameters.length

def Plan.ValidIndices (q : Plan) (xs : List Spec.Term) :=
  xs.length = q.indices ∧ ∀ x ∈ xs, Closed x

-- Parameter, motive, minor, major premise, index and field holes.
def Plan.first (q : Plan) := q.params + 3 + q.indices

def Plan.holes (q : Plan) :=
  (List.range q.indices).map fun i => Pattern.hole (q.params+3+i)

def Plan.here (q : Plan) (f : Pattern) := q.holes.foldl Pattern.app f

-- Split off the indices. The caller checks both the head and the spine.
def peel : Nat → Pattern → List Pattern → Option (Pattern × List Pattern)
  | 0, f, xs => some (f, xs)
  | n+1, .app f x, xs => peel n f (x::xs)
  | _, _, _ => none

def params (q : Plan) (n : Name) (k : Nat) :=
  ((List.range q.params).map Pattern.hole).foldl Pattern.app (.const n k)

def call (q : Plan) :=
  Pattern.app (.app (q.here (.app (params q q.recursor q.arity) (.hole q.params)))
    (.hole (q.params+2))) (.hole (q.params+1))

def extra (q : Plan) (k : Nat) :=
  (List.range k).map fun i => Pattern.hole (q.first+i)

def major (q : Plan) (n : Name) (k : Nat) :=
  (extra q k).foldl Pattern.app (params q n q.levels)

def spine : (p : Pattern) → (xs : List Pattern) →
    Option {r : Name × Nat × List Pattern // ∀ σ, apps (fill σ p) (xs.map (fill σ)) =
      apps (.const r.1 r.2.1) (r.2.2.map (fill σ))}
  | .app f x, xs => spine f (x::xs)
  | .const n k, xs => some ⟨(n,k,xs),fun _ => rfl⟩
  | _, _ => none

-- The generated minor can mention a copy of the full recursor for each
-- child. Contract its leading redexes without evaluating any child.
def contract (c : Refinement.Context) :
    Nat → (p : Pattern) → (xs : List Pattern) → Option {b : Pattern //
      ∀ σ, (∀ i, Closed (σ i)) → Reduces c (apps (fill σ p) (xs.map (fill σ))) (fill σ b)}
  | 0, _, _ => none
  | k+1, .app f x, xs => contract c k f (x::xs)
  | k+1, .lam b, x::xs => do
    guard (Pattern.fits 32768 [b,x])
    let ⟨e,red⟩ ← contract c k (Pattern.subst x 0 b) xs
    return ⟨e,fun σ closed => by
      have h := red σ closed
      rw [Soundness.fill_subst closed] at h
      intro args v ret
      apply (Returns.apps_iff _).mpr
      obtain ⟨fuel,run⟩ := (Returns.apps_iff _).mp (h ret)
      exact ⟨fuel+1,run⟩⟩
  | _+1, p, xs => do
    guard (Pattern.fits 32768 (p::xs))
    return ⟨xs.foldl Pattern.app p,fun σ _ => by
      induction xs generalizing p with
      | nil => exact .refl
      | cons x xs ih => exact ih (.app p x)⟩

def instantiate (c : Refinement.Context) (e : Expr) (xs : List Pattern) :
    Option {b : Pattern // ∀ σ, (∀ i, Closed (σ i)) →
      Reduces c (apps (Spec.term e) (xs.map (fill σ))) (fill σ b)} := do
  guard (fits 4096 [e])
  let ⟨b,red⟩ ← contract c 256 (raw [] 0 e) xs
  return ⟨b,fun σ closed => by
    have h := red σ closed
    rw [Soundness.fill_raw,show Soundness.binding σ [] = fun _ => .stuck by
      funext i; simp [Soundness.binding,fill]] at h
    exact h⟩

def expose (c : Refinement.Context) (t : Pattern) :
    Option {p : Pattern // ∀ σ, (∀ i, Closed (σ i)) → Reduces c (fill σ t) (fill σ p)} := do
  let ⟨(n,k,xs),eq⟩ ← spine t []
  match hd : c.env.find? n with
  | some (.defnInfo d) =>
    match safe : d.safety with
    | .safe =>
      if ok : (Spec.primitive? c.env c.limit n k).isNone ∧ d.levelParams.length = k then
        let ⟨p,red⟩ ← instantiate c d.value xs
        return ⟨p, fun σ closed => by
          have h : fill σ t = apps (.const n k) (xs.map (fill σ)) := eq σ
          rw [h]
          have step := Reduces.delta (Option.isNone_iff_eq_none.mp ok.1) hd ok.2 safe
          exact (step.applyMany _).trans (red σ closed)⟩
      else none
    | _ => none
  | _ => none

structure Inputs (q : Plan) where
  args : List Spec.Term
  motive : Spec.Term
  minor : Spec.Term
  count : args.length = q.params
  closed : ∀ a ∈ args, Closed a
  cm : Closed motive
  cf : Closed minor

variable {q : Plan} {go : Pattern}

def Inputs.invoke (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) :=
  Spec.Term.app (.app (apps (.app (apps (.const q.recursor q.arity) z.args)
    z.motive) idx) t) z.minor

def Inputs.assign (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term)
    (i : Nat) : Spec.Term :=
  if i < q.params then z.args[i]?.getD .stuck
  else if i = q.params then z.motive
  else if i = q.params+1 then z.minor
  else if i = q.params+2 then t
  else if i < q.first then idx[i-(q.params+3)]?.getD .stuck
  else ds[i - q.first]?.getD .stuck

@[simp] theorem Inputs.motive_eq (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term) :
    z.assign idx t ds q.params = z.motive := by simp [Inputs.assign]

@[simp] theorem Inputs.minor_eq (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term) :
    z.assign idx t ds (q.params+1) = z.minor := by simp [Inputs.assign] <;> omega

@[simp] theorem Inputs.major_eq (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term) :
    z.assign idx t ds (q.params+2) = t := by simp [Inputs.assign] <;> omega

theorem fillIndices (z : Inputs q) {idx : List Spec.Term} (ci : q.ValidIndices idx)
    (t : Spec.Term) (ds : List Spec.Term) :
    q.holes.map (fill (z.assign idx t ds)) = idx := by
  apply List.ext_getElem (by simp [Plan.holes,ci.1])
  intro i _ h
  have lt : i < q.indices := by rwa [← ci.1]
  simp [Plan.holes,fill,Inputs.assign,Plan.first,
    show ¬ q.params+3+i < q.params by omega,show q.params+3+i ≠ q.params by omega,
    show q.params+3+i ≠ q.params+1 by omega,show q.params+3+i ≠ q.params+2 by omega,lt,h]

theorem closed (z : Inputs q) {idx : List Spec.Term} {t : Spec.Term} {ds : List Spec.Term}
    (ci : q.ValidIndices idx) (ct : Closed t) (hd : ∀ d ∈ ds, Closed d) : ∀ i, Closed (z.assign idx t ds i) := by
  intro i
  unfold Inputs.assign
  split
  · cases h : z.args[i]? with
    | none => intro _ _; rfl
    | some a => exact z.closed a (List.mem_of_getElem? h)
  split
  · exact z.cm
  split
  · exact z.cf
  split
  · exact ct
  split
  · cases h : idx[i-(q.params+3)]? with
    | none => intro _ _; rfl
    | some a => exact ci.2 a (List.mem_of_getElem? h)
  cases h : ds[i-q.first]? with
  | none => intro _ _; rfl
  | some a => exact hd a (List.mem_of_getElem? h)

theorem Inputs.field (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) {ds : List Spec.Term}
    {i : Nat} (h : i < ds.length) : z.assign idx t ds (q.first+i) = ds[i] := by
  have lt : q.params+2 < q.first+i := by unfold Plan.first; omega
  simp [Inputs.assign,show ¬ q.first+i < q.params by omega,show q.first+i ≠ q.params by omega,
    show q.first+i ≠ q.params+1 by omega,show q.first+i ≠ q.params+2 by omega,
    show ¬ q.first+i < q.first by omega,h]

theorem assigned (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) {ds : List Spec.Term} {k : Nat}
    (size : ds.length = k) : (extra q k).map (fill (z.assign idx t ds)) = ds := by
  apply List.ext_getElem (by simp [extra,size])
  intro i _ hi
  simp [extra,fill,z.field idx t hi]

def previous (go : Pattern) (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) :=
  Spec.Term.app (apps (fill (z.assign [] .stuck []) go) idx) t

structure Root (c : Refinement.Context) (q : Plan) (go : Pattern) : Prop where
  fresh : go.replace (keep (q.params+2)) = go
  start : ∀ (z : Inputs q) idx t, q.ValidIndices idx → Closed t →
    Reduces c (z.invoke idx t) (.proj ``PProd 0 (previous go z idx t))

theorem fixed_fill (z : Inputs q) (fresh : go.replace (keep (q.params+2)) = go)
    (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term) :
    fill (z.assign idx t ds) go = fill (z.assign [] .stuck []) go := by
  conv => lhs; arg 2; rw [← fresh]
  conv => rhs; arg 2; rw [← fresh]
  rw [Soundness.fill_replace,Soundness.fill_replace]
  congr 1
  funext i
  unfold keep
  split
  · simp only [fill,Inputs.assign]
    split <;> try rfl
    split <;> try rfl
    split <;> first | rfl | omega
  · rfl

theorem fillParams (z : Inputs q) (idx : List Spec.Term) (t : Spec.Term) (ds : List Spec.Term)
    (name : Name) (k : Nat) :
    fill (z.assign idx t ds) (params q name k) =
      apps (.const name k) z.args := by
  rw [params,Cases.fillApps]
  congr 1
  apply List.ext_getElem (by simp [z.count])
  intro i _ h
  simp [fill,Inputs.assign,h,show i < q.params by rwa [← z.count]]

def root (c : Refinement.Context) (q : Plan) :
    Option {go : Pattern // Root c q go} := do
  let ⟨.proj ``PProd 0 t,red⟩ ← expose c (call q) | none
  let ⟨.app fn (.hole i),step⟩ ← expose c t | none
  let (go,_) ← peel q.indices fn []
  if ok : i = q.params+2 ∧ fn = q.here go ∧ go.replace (keep (q.params+2)) = go then
    return ⟨go,ok.2.2,by
      intro z j x cj cx
      let σ := z.assign j x []
      have hc : ∀ i, Closed (σ i) := closed z cj cx (by simp)
      have eq : fill σ (call q) = z.invoke j x := by
        simp only [call,Plan.here,fill,σ,Inputs.invoke,fillParams,Cases.fillApps,fillIndices z cj]
        simp
      have h := (red σ hc).trans ((step σ hc).receiver ``PProd 0)
      rw [eq,ok.1,fill,fill,show σ (q.params+2) = x by simp [σ],ok.2.1,Plan.here,
        Cases.fillApps,show q.holes.map (fill σ) = j from fillIndices z cj x []] at h
      rw [previous,← fixed_fill z ok.2.2 j x []]
      exact h⟩
  else none

def unroll (c : Refinement.Context) (q : Plan) (go : Pattern) (name : Name) (k : Nat) :
    Option {p : Pattern // ∀ σ, (∀ i, Closed (σ i)) →
      Returns c (σ (q.params+2)) [] (.ctor name ((extra q k).map (fill σ))) →
      Reduces c (.app (fill σ (q.here go)) (σ (q.params+2))) (fill σ p)} := do
  let ⟨(n,l,args),shape⟩ ← spine (q.here go) [.hole (q.params+2)]
  match hr : c.env.find? n with
  | some (.recInfo r) =>
    match hi : c.env.find? r.getMajorInduct, hf : r.rules.find? (·.ctor == name) with
    | some (.inductInfo ind), some rule =>
      match hs : ind.type.getForallBody with
      | .sort u =>
        if ok : (Spec.primitive? c.env c.limit n l).isNone ∧ r.levelParams.length = l ∧
            args[r.getMajorIdx]? = some (.hole (q.params+2)) ∧ Spec.canReduceRec r ind u ∧
            rule.nfields = k then
          let ⟨p,step⟩ ← instantiate c rule.rhs
            (args.take r.getFirstIndexIdx ++ extra q k ++ args.drop (r.getMajorIdx+1))
          return ⟨p,fun σ cl ret => by
            have he : Spec.Term.app (fill σ (q.here go)) (σ (q.params+2)) =
                apps (.const n l) (args.map (fill σ)) := shape σ
            rw [he]
            refine (Reduces.recursor (Option.isNone_iff_eq_none.mp ok.1) hr ok.2.1
              (by simp [List.getElem?_map,ok.2.2.1,fill]) hi hs ok.2.2.2.1 ret rfl hf
              (by simp [extra,ok.2.2.2.2])).trans ?_
            simpa only [List.map_append,List.map_take,List.map_drop] using step σ cl⟩
        else none
      | _ => none
    | _,_ => none
  | _ => none

-- The result pair can be large because each sibling contributes a type
-- parameter and a recursive call. Only expose the constructor here.
def pair (c : Refinement.Context) (p : Pattern) :=
  (Derive.reduce c.env c.limit [] false 128 ⟨512,[]⟩ p []).map Prod.fst

theorem pair_ok {c : Refinement.Context} {p a b : Pattern} {σ : Nat → Spec.Term}
    (cl : ∀ i, Closed (σ i)) (eq : pair c p = some (.ctor ``PProd.mk [a,b])) :
    Returns c (fill σ p) [] (.ctor ``PProd.mk [fill σ a,fill σ b]) := by
  obtain ⟨⟨_,_⟩,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact .of_gives (Soundness.reduce_ok (ctx := c.model) cl (by simp [Soundness.holds]) h
    ⟨0,fun _ _ => rfl⟩)

-- A child may have a different index tuple from its siblings or parent.
abbrev Arguments (q : Plan) (js : List Pattern) : Prop :=
  js.length = q.indices ∧ ∀ j ∈ js, j.bounded 0

theorem Arguments.valid {js : List Pattern} {σ : Nat → Spec.Term}
    (h : Arguments q js) (cl : ∀ i, Closed (σ i)) : q.ValidIndices (js.map (fill σ)) := by
  refine ⟨by simp [h.1],?_⟩
  intro x mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact Soundness.fill_closed cl (h.2 j hj)

inductive Packed (c : Refinement.Context) (q : Plan) (go : Pattern) (start : Nat) :
    List Nat → Pattern → Prop where
  | empty {h} : Packed c q go start [] h
  | one {i j} (bound : Arguments q j) :
    Packed c q go start [i] (.app (j.foldl Pattern.app go) (.hole (start+i)))
  | more {i j js h r a} (bound : Arguments q a) (pair : pair c h =
        some (.ctor ``PProd.mk [.app (a.foldl Pattern.app go) (.hole (start+i)), r]))
      (closed : (.app (a.foldl Pattern.app go) (.hole (start+i)) : Pattern).bounded 0 ∧ r.bounded 0)
      (tail : Packed c q go start (j::js) r) : Packed c q go start (i::j::js) h

def child (q : Plan) (go : Pattern) (pos : Nat) (p : Pattern) :
    Option {js : List Pattern // Arguments q js ∧ p = .app (js.foldl Pattern.app go) (.hole pos)} := do
  let .app fn _ := p | none
  let (_,js) ← peel q.indices fn []
  if eq : Arguments q js ∧ p = .app (js.foldl Pattern.app go) (.hole pos) then
    return ⟨js,eq⟩
  else none

def pack (c : Refinement.Context) (q : Plan) (go : Pattern) (start : Nat) :
    (is : List Nat) → (h : Pattern) → Option (PLift (Packed c q go start is h))
  | [], _ => some ⟨.empty⟩
  | [i], h => do
    let ⟨_,bound,eq⟩ ← child q go (start+i) h
    return ⟨eq.symm ▸ Packed.one bound⟩
  | i::j::js, h => do
    match eq : pair c h with
    | some (.ctor ``PProd.mk [l,r]) =>
      let ⟨_,bound,hl⟩ ← child q go (start+i) l
      if cl : l.bounded 0 ∧ r.bounded 0 then
        let ⟨tail⟩ ← pack c q go start (j::js) r
        return ⟨.more bound (by rw [eq,hl]) (hl ▸ cl) tail⟩
      else none
    | _ => none

variable {c : Refinement.Context} {q : Plan} {go h : Pattern} {name : Name}
  {row : List (Option Nat)} {k : Nat} {t : Spec.Term} {ds : List Spec.Term}

-- Reify the minor applied to the reconstructed indices. It can refer
-- to the declaration parameters and the fields but not the incoming indices.
def payload (q : Plan) (ps ds : List Spec.Term) (minor : Spec.Term) (i : Nat) :=
  if i < q.params then ps[i]?.getD .stuck
  else if i = q.params+1 then minor
  else ds[i - q.first]?.getD .stuck

def Plan.branch (q : Plan) (j : Pattern) (ρ : Locals) (ds : List Spec.Term) (minor : Spec.Term) :=
  fill (payload q (q.parameters.map ρ.read) ds minor) j

def Plan.Independent (q : Plan) (j : Pattern) :=
  ∀ (z : Inputs q) idx t ds, fill (z.assign idx t ds) j = fill (payload q z.args ds z.minor) j

-- Drop the history, then the fields, then the major. Account for the d
-- binders local to the index during the same traversal of the expression.
def parent (k : Nat) (σ : Locals) := Cases.drop 1 (Cases.drop k (Cases.drop 1 σ))

def inFrame (e : Expr) (k d : Nat) :
    Option {x : Expr // ∀ σ : Locals, Spec.read x d σ.subst = (parent k σ).read e} := do
  let x ← Inline.translate (parent k) d (fun b i =>
    some ⟨.bvar (b+d+(i+1+k+1)), fun σ => by
      simp [Spec.read, parent, Cases.drop, show ¬ (b+d+(i+1+k+1) < b+d) by omega]⟩) e 0
  return ⟨x.expr,fun σ => by
    have h := x.valid σ
    rw [Nat.zero_add] at h
    exact h⟩

structure MinorHead (q : Plan) (k : Nat) (f : Expr) (j : Pattern) (d : Nat) where
  expr : Expr
  read : ∀ σ : Locals, Spec.read expr d σ.subst = q.branch j (parent k σ)
    ((List.range k).reverse.map (Cases.drop 1 σ).subst) ((parent k σ).read f)
  fields : q.Independent j

def minorHead (q : Plan) (k : Nat) (f : Expr) (d : Nat) :
    (j : Pattern) → Option (MinorHead q k f j d)
  | .hole i => do
    if h : i < q.params then
      let ⟨x,read⟩ ← inFrame q.parameters[i] k d
      return ⟨x,fun σ => by
        have hi : i < q.parameters.length := h
        simp [Plan.branch,payload,fill,h,hi]
        exact read σ,
        fun _ _ _ _ => by simp [fill,Inputs.assign,payload,h]⟩
    if h : i = q.params+1 then
      let ⟨x,read⟩ ← inFrame f k d
      return ⟨x,fun σ => by
        simp [Plan.branch,payload,fill,h,show ¬q.params+1 < q.params by omega]
        exact read σ,
        fun _ _ _ _ => by simp [fill,payload,h,show ¬q.params+1 < q.params by omega]⟩
    if h : q.first ≤ i ∧ i - q.first < k then
      have gt : q.params+2 < i := by unfold Plan.first at h; omega
      return ⟨.bvar (d + (k - 1 - (i - q.first) + 1)),fun σ => by
        simp [Spec.read,Plan.branch,fill,payload,h.2,List.getElem_reverse,Cases.drop,
          Nat.not_lt_of_ge (Nat.le_add_right d _),show ¬ i < q.params by omega,
          show i ≠ q.params+1 by omega],
        fun _ _ _ _ => by
          simp [fill,Inputs.assign,payload,Nat.not_lt_of_ge h.1,show ¬ i < q.params by omega,
            show i ≠ q.params by omega,show i ≠ q.params+1 by omega,show i ≠ q.params+2 by omega]⟩
    else none
  | .var i =>
    if h : i < d then some ⟨.bvar i,fun _ => by simp [Spec.read,h,Plan.branch,fill],fun _ _ _ _ => rfl⟩
    else none
  -- Spec.read erases binder types. Type keeps let-bound indices live in transport checks.
  | .lam b => do
    let g ← minorHead q k f (d+1) b
    return ⟨.lam .anonymous (.sort .one) g.expr .default,
      fun σ => congrArg Spec.Term.lam (g.read σ),
      fun z is t ds => congrArg Spec.Term.lam (g.fields z is t ds)⟩
  | .letE v b => do
    let a ← minorHead q k f d v
    let g ← minorHead q k f (d+1) b
    return ⟨.letE .anonymous (.sort .one) a.expr g.expr false,
      fun σ => congr (congrArg Spec.Term.letE (a.read σ)) (g.read σ),
      fun z is t ds => by simp only [fill,a.fields z is t ds,g.fields z is t ds]⟩
  | .stuck => some ⟨.sort .zero,fun _ => rfl,fun _ _ _ _ => rfl⟩
  | .lit v => some ⟨.lit v,fun _ => rfl,fun _ _ _ _ => rfl⟩
  -- Spec records only the number of universe arguments.
  | .const n k => some ⟨.const n (List.replicate k .zero),
      fun σ => by simp [Spec.read,Plan.branch,fill],fun _ _ _ _ => rfl⟩
  | .app fn x => do
    let g ← minorHead q k f d fn
    let a ← minorHead q k f d x
    return ⟨.app g.expr a.expr,fun σ => congr (congrArg Spec.Term.app (g.read σ)) (a.read σ),
      fun z is t ds => by simp only [fill,g.fields z is t ds,a.fields z is t ds]⟩
  | .proj n i x => do
    let a ← minorHead q k f d x
    return ⟨.proj n i a.expr,fun σ => congrArg (Spec.Term.proj n i) (a.read σ),
      fun z is t ds => congrArg (Spec.Term.proj n i) (a.fields z is t ds)⟩
  | _ => none

structure Rule (c : Refinement.Context) (q : Plan) (go : Pattern)
    (name : Name) (row : List (Option Nat)) (k : Nat) (h j : Pattern) : Prop where
  built : ∃ info, c.env.find? name = some (.ctorInfo info) ∧
    Spec.primitive? c.env c.limit name q.levels = none ∧ info.levelParams.length = q.levels ∧
    info.numParams = q.params ∧ info.numFields = k
  closed : (major q name k).bounded 0
  bounded : h.bounded 0
  head : j.bounded 0
  fields : q.Independent j
  packed : Packed c q go q.first (children row) h
  valid : ∀ i ∈ children row, i < k ∧ row[i]? = some none
  step : ∀ σ, (∀ i, Closed (σ i)) → Returns c (σ (q.params+2)) [] (.ctor name ((extra q k).map (fill σ))) →
    Returns c (.app (fill σ (q.here go)) (σ (q.params+2))) []
      (.ctor ``PProd.mk [.app (.app (fill σ j) (fill σ (major q name k))) (fill σ h),fill σ h])

structure Equation (c : Refinement.Context) (f : Expr) (q : Plan) (go : Pattern)
    (name : Name) (row : List (Option Nat)) (k : Nat) where
  history : Pattern
  head : Pattern
  minor : MinorHead q k f head 0
  valid : Rule c q go name row k history head

def check (c : Refinement.Context) (f : Expr) (q : Plan) (go : Pattern)
    (name : Name) (row : List (Option Nat)) (k : Nat) :
    Option (Equation c f q go name row k) := do
  let ⟨p,step⟩ ← unroll c q go name k
  match eq : pair c p with
  | some (.ctor ``PProd.mk [m,h]) =>
    let ⟨packed⟩ ← pack c q go q.first (children row) h
    let .app (.app j _) _ := m | none
    let minor ← minorHead q k f 0 j
    let ⟨some (.ctorInfo info),lookup⟩ := (⟨_,rfl⟩ : {v // c.env.find? name = v}) | none
    if ok : m = .app (.app j (major q name k)) h ∧ j.bounded 0 ∧
        (major q name k).bounded 0 ∧ h.bounded 0 ∧
        (Spec.primitive? c.env c.limit name q.levels).isNone ∧ info.levelParams.length = q.levels ∧
        info.numParams = q.params ∧ info.numFields = k ∧
        ∀ i ∈ children row, i < k ∧ row[i]? = some none then
      return ⟨h,j,minor,by
        obtain ⟨rfl,cj,hm,hh,nop,level,np,nf,valid⟩ := ok
        refine ⟨⟨info,lookup,Option.isNone_iff_eq_none.mp nop,level,np,nf⟩,
          hm,hh,cj,minor.fields,packed,valid,fun σ cl ret => ?_⟩
        exact step σ cl ret (pair_ok cl eq)⟩
    else none
  | _ => none

theorem observe {idx : List Spec.Term} {j : Pattern} {ρ : Locals}
    (z : Inputs q) (args : z.args = q.parameters.map ρ.read) (root : Root c q go)
    (r : Rule c q go name row k h j)
    (ci : q.ValidIndices idx) (ct : Closed t) (hd : ∀ d ∈ ds, Closed d) (size : ds.length = k)
    (ret : Returns c t [] (.ctor name ds)) :
    let σ := z.assign idx t ds
    let a := fill σ (major q name k)
    let b := fill σ h
    Closed a ∧ Closed b ∧ Returns c a [] (.ctor name ds) ∧
      Closed (q.branch j ρ ds z.minor) ∧ Returns c (previous go z idx t) []
        (.ctor ``PProd.mk [.app (.app (q.branch j ρ ds z.minor) a) b, b]) := by
  intro σ a b
  have hc := closed z ci ct hd
  have fld : fill σ j = q.branch j ρ ds z.minor := by
    simp only [σ,r.fields z idx t ds,args,Plan.branch]
  refine ⟨Soundness.fill_closed hc r.closed,Soundness.fill_closed hc r.bounded,?_,?_,?_⟩
  · obtain ⟨info,lookup,prim,ar,np,nf⟩ := r.built
    unfold a σ major
    rw [Cases.fillApps,fillParams,assigned z idx t size,apps,apps,← List.foldl_append]
    exact Returns.ctor prim lookup ar (z.count.trans np.symm) (size.trans nf.symm)
  · rw [← fld]
    exact Soundness.fill_closed hc r.head
  · rw [previous,← fixed_fill z root.fresh idx t ds]
    have rr := r.step σ hc (by
      rw [show σ (q.params+2) = t by simp [σ]]
      unfold σ
      rwa [assigned z idx t size])
    rw [Plan.here,Cases.fillApps,show q.holes.map (fill σ) = idx from fillIndices z ci t ds,
      show σ (q.params+2) = t by simp [σ],fld] at rr
    exact rr

end Lean.Kernel.VM.Core.Tree.Wide
