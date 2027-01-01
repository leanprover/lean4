/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Search
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Compile a natural-valued discriminator once per reachable constructor.
Check the symbolic result against the field layout before using the tag as an index. -/

namespace Lean.Kernel.VM.Core.Key
open Lean Refinement Derive
open Soundness (Closed fill holds run_ok)

variable {c : Refinement.Context} {t : Spec.Term}

abbrev Entry := Array Value → Value
abbrev Table := Array (Option Entry)

def rowSlots (t : Spec.Term) (us : List Spec.Term) : Nat → Spec.Term
  | i + 4 => us[i]?.getD .stuck
  | _ => t

theorem fields_closed {ps : List (ValueRep c)} {vs : List Value} {us : List Spec.Term}
    (fields : RecordFields c ps vs us) : ∀ u ∈ us, Closed u := by
  induction fields with
  | nil => intro _ h; cases h
  | cons cl _ _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact cl
    · exact ih u h

theorem rowSlots_closed {ps : List (ValueRep c)} {vs : List Value} {us : List Spec.Term}
    (ct : Closed t) (fields : RecordFields c ps vs us) : ∀ k, Closed (rowSlots t us k) := by
  intro k
  match k with
  | 0 | 1 | 2 | 3 => exact ct
  | i + 4 =>
    simp only [rowSlots]
    cases h : us[i]? with
    | none => exact fun _ _ => rfl
    | some u => exact fields_closed fields u (List.mem_of_getElem? h)

def fieldHoles : Nat → Nat → List Pattern
  | 0, _ => []
  | k + 1, j => .hole j :: fieldHoles k (j + 1)

theorem fill_fieldHoles (t : Spec.Term) (us : List Spec.Term) :
    ∀ i k, i + k = us.length →
      (fieldHoles k (i + 4)).map (fill (rowSlots t us)) = us.drop i := by
  intro i k hlen
  induction k generalizing i with
  | zero =>
    have hi : us.length ≤ i := by omega
    simp [fieldHoles, List.drop_of_length_le hi]
  | succ k ih =>
    have lt : i < us.length := by omega
    rw [List.drop_eq_getElem_cons lt]
    simp only [fieldHoles, List.map_cons, fill, rowSlots, getElem?_pos us i lt, Option.getD_some]
    exact congrArg (List.cons _) (ih (i + 1) (by omega))

theorem recordFields_length {fs : FieldTypes} {vs : List Value} {us : List Spec.Term}
    (fields : RecordFields c (fs.reps c) vs us) : us.length = Cases.count fs := by
  rw [← reps_length c fs]
  generalize fs.reps c = ps at fields
  induction fields with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

structure Reader (env : Decls) (fs : FieldTypes) (cs : Case) (arg : Pattern) where
  read : Entry
  sound : ∀ (p : Program) (t : Spec.Term) (vs : Array Value) (us : List Spec.Term) (s : Store),
    EnoughBytes (contextAt env p) → (∀ i, Closed (rowSlots t us i)) →
    holds (contextAt env p).model (rowSlots t us) cs →
    RecordFields (contextAt env p) (fs.reps (contextAt env p)) vs.toList us →
    (NatRep (contextAt env p)).holds (read vs,s) (fill (rowSlots t us) arg)

theorem convert {σ cs arg h result}
    (closed : ∀ i, Closed (σ i)) (ctx : holds c.model σ cs)
    (step : Derive.run c.env c.limit cs arg = some h)
    (head : ∀ n, Returns c t [] (.nat n) → Soundness.Gives (Soundness.job c.model σ h) (.nat n))
    (ok : (NatRep c).holds result t) : (NatRep c).holds result (fill σ arg) :=
  ok.imp_left fun ⟨i,eq,bound,ret⟩ =>
    ⟨i,eq,bound,.of_gives (run_ok closed ctx step (head i ret))⟩

def compile (env : Decls) (fs : FieldTypes) (cs : Case) :
    Nat → (arg : Pattern) → Option (Reader env fs cs arg)
  | 0,_ => none
  | d+1,arg => do
    let ctx := context env
    match h : Derive.run ctx.env ctx.limit cs arg with
    | some (.num n) =>
      if fit : Scalar.bounded n then
        return ⟨fun _ => .nat n,fun p _ _ _ _ _ cl hc _ =>
          .inl ⟨_,rfl,fit,.of_gives (run_ok (ctx := (contextAt env p).model) cl hc h ⟨0,fun _ _ => rfl⟩)⟩⟩
      else none
    | some (.call j []) =>
      if hj : 4 ≤ j then
        let i := j - 4
        if ok : fs.get? i = some .nat then
          return ⟨fun vs => vs[i]!,by
            intro p t vs us s _ cl hc fields
            obtain ⟨w, u, hvs, hus, rep⟩ := fields.get (FieldTypes.reps_get ok)
            rw [Array.getElem?_toList] at hvs
            have hget : vs[i]! = w := by simp [getElem!_def, hvs]
            have hslot : rowSlots t us j = u := by
              simp only [show j = i + 4 by omega, rowSlots, hus, Option.getD_some]
            rw [hget]
            refine convert (t := u) cl hc h (fun _ ret => ?_) (rep s)
            simpa [Soundness.job, hslot] using ret.gives⟩
        else none
      else none
    | some (.jump (.proj n 0 (.hole j))) =>
      if hj : 4 ≤ j then
        let i := j - 4
        match get : fs.get? i with
        | some (.wrap layer .nat) =>
          if ok : layer.ind = n ∧ layer.valid ctx then
            return ⟨fun vs => vs[i]!,by
              intro p t vs us s _ cl hc fields
              obtain ⟨w, u, hvs, hus, rep⟩ := fields.get (FieldTypes.reps_get get)
              rw [Array.getElem?_toList] at hvs
              have hget : vs[i]! = w := by simp [getElem!_def, hvs]
              have hslot : rowSlots t us j = u := by
                rw [show j = i + 4 by omega, rowSlots, hus, Option.getD_some]
              rw [hget]
              by_cases stuck : ∃ e, w = .stuck e
              · exact .inr stuck
              refine convert (t := .proj layer.ind 0 u) cl hc h ?_
                (Wrapper.peel (P := NatRep (contextAt env p)) ok.2 (rep s) (fun e eq => stuck ⟨e,eq⟩))
              intro m ret
              rw [ok.1] at ret
              simpa [Soundness.job, fill, hslot] using ret.gives⟩
          else none
        | _ => none
      else none
    | some (.inc u) =>
      let a ← compile env fs cs d u
      return ⟨fun vs => Find.advance (a.read vs),fun p t vs us s lim cl hc fields =>
        SearchRule.advance lim cl hc h (a.sound p t vs us s lim cl hc fields)⟩
    | some (.op n [l,r]) =>
      let ⟨.nat, op⟩ ← fusibleNatOp env n | none
      let left ← compile env fs cs d l
      let right ← compile env fs cs d r
      match impl : scalar? n with
      | some (.binary f) =>
        return ⟨fun vs => f (left.read vs) (right.read vs),by
          intro p t vs us s lim cl hc fields
          refine convert (t := bin n (fill (rowSlots t us) l) (fill (rowSlots t us) r)) cl hc h ?_
            (Fusion.applyOp op impl lim
              (left.sound p t vs us s lim cl hc fields)
              (right.sound p t vs us s lim cl hc fields))
          exact fun _ ret => (ret.unapp.unapp).gives⟩
      | _ => none
    | _ => none

-- The key is hole 0. Constructor fields start at hole 4.
def step (name : Name) (fs : List Pattern) : Case := [⟨.call 0 [],name,fs⟩]

theorem atStep {σ name fs}
    (ret : Returns c (σ 0) [] (.ctor name (List.map (fill σ) fs))) : holds c.model σ (step name fs) := by
  intro a mem
  have eq := List.mem_singleton.mp mem
  subst a
  exact ⟨_,ret.gives,fun _ => rfl⟩

def row (env : Decls) (key n : Name) (fs : FieldTypes) :
    Option {get : Entry // ∀ (p : Program) (s : Store) vs us t,
      EnoughBytes (contextAt env p) → Closed t → Returns (contextAt env p) t [] (.ctor n us) →
      RecordFields (contextAt env p) (fs.reps (contextAt env p)) vs.toList us →
      (NatRep (contextAt env p)).holds (get vs,s) (.app (.const key 0) t)} := do
  let holes := fieldHoles (Cases.count fs) 4
  let r ← compile env fs (step n holes) 4 (.app (.const key 0) (.hole 0))
  return ⟨r.read,by
    intro p s vs us t lim ct ret fields
    have len := recordFields_length fields
    have eq := fill_fieldHoles t us 0 (Cases.count fs) (by omega)
    simp only [Nat.zero_add, List.drop_zero] at eq
    exact r.sound p t vs us s lim (rowSlots_closed ct fields)
      (atStep (c := contextAt env p) (σ := rowSlots t us) (fs := holes) (by rw [eq]; exact ret)) fields⟩

def read (table : Table) : Value → Value
  | .ctor _ i vs => match table[i]? with
    | some (some f) => f vs
    | _ => .stuck `tag
  | _ => .stuck `ctor

def Keeps (xs ys : Table) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃f : Entry⦄, xs[i]? = some (some f) → ys[i]? = some (some f)

theorem Keeps.trans {xs ys zs} (h : Keeps xs ys) (g : Keeps ys zs) : Keeps xs zs :=
  fun _ _ ht => g (h ht)

def table (env : Decls) (key : Name) :
    (ty : ScalarType) → (xs : Table) → Option {ys // Keeps xs ys ∧ ∀ zs, Keeps ys zs →
      ∀ p : Program, SearchRule.Projection (contextAt env p) (some key) ty (read zs)}
  | .choice l r, xs => do
    let ⟨ys,a,lh⟩ ← table env key l xs
    let ⟨zs,b,rh⟩ ← table env key r ys
    return ⟨zs,a.trans b,by
      intro ws keep p s v t lim ct val
      exact val.elim (lh ws (b.trans keep) p lim ct) (rh ws keep p lim ct)⟩
  | .record name tag fs, xs => do
    let ⟨fn,proof⟩ ← row env key name fs
    let ⟨none,empty⟩ ← evidence xs[tag]? | none
    if ok : tag < xs.size then
      return ⟨xs.set tag fn ok,by
        constructor
        · intro i f h
          have ne : tag ≠ i := by rintro rfl; rw [empty] at h; cases h
          simp [ne,h]
        · intro ws keep p s v t lim ct val
          have hit := keep (i := tag) (f := fn) (by simp)
          rcases val with ⟨vs,eq,us,ret,fields⟩|⟨reason,eq⟩
          · change v = .ctor name tag vs at eq
            rw [eq,read,hit]
            exact proof p s vs us t lim ct ret fields
          · change v = .stuck reason at eq
            rw [eq]
            exact .inr ⟨_,rfl⟩⟩
    else none
  | _,_ => none

def width : ScalarType → Nat
  | .choice l r => max (width l) (width r)
  | .record _ tag _ => tag+1
  | _ => 0

def project (env : Decls) (ty : ScalarType) :
    (name : Option Name) → Option {f // ∀ p : Program, SearchRule.Projection (contextAt env p) name ty f}
  | none => do
    if ok : ty = .nat then return ⟨id,by subst ty; intro _ _ _ _ _ _ h; exact h⟩
    else none
  | some name => do
    let n := width ty
    guard (n ≤ 1024)
    let ⟨xs,_,hit⟩ ← table env name ty (Array.replicate n none)
    return ⟨read xs,hit xs (fun _ _ h => h)⟩

abbrev Cached (env : Decls) (imports : SavedKeys) (name : Option Name) (ty : ScalarType) :=
  {f // KeysOk env imports → ∀ p : Program, SearchRule.Projection (contextAt env p) name ty f}

-- The same key function occurs in lookups, comparisons and filters. A
-- different layout can add a constructor or change the payload of a tag.
def cached {env : Decls} (imports : SavedKeys) (layouts : Layouts env)
    (ty : ScalarType) (key : Option Name) : Option (Cached env imports key ty × Layouts env) := do
  match (dependent := true) key with
  | none =>
    let ⟨f,ok⟩ ← project env ty none
    return (⟨f,fun _ => ok⟩,layouts)
  | some name =>
    let i := mixHash name.hash ty.layoutHash
    if let some k := layouts.keys[i]? then
      if h : k.name = name ∧ k.ty = ty then
        return (⟨k.read, by rw [← h.1, ← h.2]; exact fun _ => k.valid⟩,layouts)
    if let some ⟨k,hit⟩ := evidence imports[i]? then
      if h : k.name = name ∧ k.ty = ty then
        return (⟨k.read, by rw [← h.1, ← h.2]; exact fun valid => valid hit⟩,layouts)
    let ⟨f,ok⟩ ← project env ty (some name)
    let k : KeyEntry env := ⟨⟨name,ty,f⟩,ok⟩
    return (⟨f,fun _ => ok⟩,{layouts with keys := layouts.keys.insert i k})

def compare (f : Value → Value) (x y : Value) : Value :=
  match f x, f y with
  | .nat u, .nat v => .bool (u == v)
  | _, _ => .stuck `key

def sumArg (Γ : List Slot) (x : Expr) : Bool :=
  x.isBVar && (Γ[x.bvarIdx!]? matches some (.value (.choice ..)))

def comparison {env : Decls} {Γ : List Slot} (next : Lower env)
    (a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const ``Nat.beq []) a) b) ds) := do
  match (dependent := true) a,b with
  | .app (.const k []) x, .app (.const j []) y =>
    -- Table derivation can fail. Limit speculative lowering to a local
    -- discriminant and a small operand, typically a projected field.
    guard ((sumArg Γ x && y.data.approxDepth ≤ 12) || (sumArg Γ y && x.data.approxDepth ≤ 12))
    if eq : k = j then
      let u ← next Γ x ds
      let v ← next Γ y u.decls
      let ⟨α,left⟩ ← evidence u.data?
      let ⟨β,right⟩ ← evidence v.data?
      let ⟨ty,l,r⟩ ← Widen.common α β
      guard (width ty ≤ 16)
      let (⟨read,valid⟩,layouts) ← cached v.decls.imports.keys v.decls.layouts ty (some k)
      return .strictPairWith layouts (A := α) (B := β) (R := .bool) ``Nat.beq (compare read)
        u v (u.data left) (v.data right) fun keys p ρ lim s t σ hs ht => by
          subst j
          have a := valid keys p lim (ρ.read_closed x) (l _ _ _ hs)
          have b := valid keys p lim (ρ.read_closed y) (r _ _ _ ht)
          rcases a with ⟨m,hm,_,ret₁⟩ | ⟨z,hz⟩
          · rcases b with ⟨n,hn,_,ret₂⟩ | ⟨z,hz⟩
            · exact .inl ⟨m == n,by dsimp only at hm hn; simp [compare,hm,hn],
                Returns.binary (op := fun u v => Spec.bool (u == v)) rfl ret₁ ret₂ rfl⟩
            · exact .inr ⟨`key,by dsimp only at hm hz; simp [compare,hm,hz]⟩
          · exact .inr ⟨`key,by dsimp only at hz; simp [compare,hz]⟩
    else none
  | _,_ => none

end Lean.Kernel.VM.Core.Key
