/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.EmptyLoop
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Compile list folds. A left fold can use a binary natural number operation
or a loop over the compiled callback. -/

namespace Lean.Kernel.VM.Core.ListFold
open Lean Derive Refinement
open Soundness (Closed slots slots_closed fill run_ok LoopSpec tailPattern tailPattern_eq)
open ArrayOps (Spine)

def scan (combine : Binary) : Nat → Value → Value → Value
  | 0, _, _ => .stuck ``List.foldl
  | fuel + 1, acc, v =>
    match v.consView with
    | .ctor ``List.nil _ _ => acc
    | .ctor ``List.cons _ xs => scan combine fuel (binaryResult combine acc xs[0]!) xs[1]!
    | _ => .stuck ``List.foldl

variable {c : Refinement.Context} {a b f z t u : Spec.Term} {v init : Value}
  {p q : Pattern} {s : Store} {combine : Binary} {xs : List Value} {r : Option Value}

def Step (c : Refinement.Context) (combine : Binary) (f : Spec.Term) : Prop :=
  ∀ ⦃v x z u s⦄, Closed z → Closed u →
    (NatRep c).holds (v,s) z → (NatRep c).holds (x,s) u →
    (NatRep c).holds (binaryResult combine v x,s) (.app (.app f z) u)

def call (fn : Expr) : Pattern := .app (.app (raw [] 0 fn) (.hole 4)) (.hole 5)

theorem operation {fn : Expr} {n : Name}
    (closed : Inline.closedAt 0 fn) (limit : EnoughBytes c)
    (check : Derive.run c.env c.limit [] (call fn) = some (.binary n))
    (op : NatPrimitive n .nat) (impl : scalar? n = some (.binary combine)) (ρ : Locals) :
    Step c combine (ρ.read fn) := by
  intro v x z u s cz cu left right
  rcases left with ⟨m,eq,hm,ha⟩|⟨why,eq⟩
  · change v = .nat m at eq
    subst v
    rcases right with ⟨k,eq,hk,hb⟩|⟨why,eq⟩
    · change x = .nat k at eq
      subst x
      have valid : (NatRep c).holds (combine (.nat m) (.nat k),s) (bin n z u) :=
        op.sound limit impl hm hk ha hb s
      refine valid.imp_left fun ⟨i,eq,fit,ret⟩ => ⟨i,eq,fit,?_⟩
      obtain ⟨j,hj⟩ := ret.unapp.unapp.eventually
      let σ := slots z z z z z u z
      have observed : Soundness.Gives (Soundness.job c.model σ (.binary n)) (.nat i) :=
        ⟨j, fun l h => hj (l+1) (by omega)⟩
      have result := run_ok (slots_closed cz cz cz cz cz cu cz) (fun _ h => by contradiction)
        check observed
      simp only [call,fill,Soundness.fill_raw] at result
      rw [Inline.readAt closed _ ρ.subst 0] at result
      exact .of_gives result
    · change x = .stuck why at eq
      subst x
      exact .inr ⟨why,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨why,rfl⟩

theorem correct (spec : LoopSpec c.model .foldl p) (step : Step c combine f)
    (ca : Closed a) (cb : Closed b) (cf : Closed f) (cz : Closed z) (ct : Closed t)
    (acc : (NatRep c).holds (init,s) z) (layout : Chunk.Layout v xs r)
    (sp : Spine c.model (fun x z => (NatRep c).holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.call 3 []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q = some (.jump (tailPattern .foldl p)))
    (fresh : ∀ x y, fill (slots a b f z t x y) q = fill (slots a b f z t) q)
    (fuel : Nat) :
    (NatRep c).holds (scan combine fuel init v,s) (fill (slots a b f z t) q) := by
  have cs : Closed .stuck := fun _ _ => rfl
  induction fuel generalizing t v xs r q z init with
  | zero => exact .inr ⟨_,rfl⟩
  | succ k ih =>
    cases layout with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases sp with
      | nil g =>
        refine acc.imp_left fun ⟨n,eq,fit,ret⟩ => ⟨n,eq,fit, Returns.of_gives
          (run_ok (slots_closed ca cb cf cz ct cs cs) ?_ nil ret.gives)⟩
        intro i hi
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨_,g,fun _ => rfl⟩
    | @cons x xs v tail r head suffix =>
      cases sp with
      | @cons _ _ _ _ u w hv hu hw hg rest =>
        have updated : Closed (.app (.app f z) u) := by
          intro y i
          simp only [Spec.subst,cf y i,cz y i,hu y i]
        have next := ih updated hw (step cz hu acc hv) suffix rest spec.nil spec.cons
          (fun _ _ => spec.fresh ..)
        rw [← fresh u w, scan, head]
        refine next.imp_left fun ⟨n,eq,fit,ret⟩ => ⟨n,eq,fit, Returns.of_gives
          (run_ok (slots_closed ca cb cf cz ct hu hw) ?_ cons ?_)⟩
        · intro i hi
          obtain rfl := List.mem_singleton.mp hi
          exact ⟨_,hg,fun _ => rfl⟩
        · rw [Soundness.job, tailPattern_eq spec]
          exact ret.gives

theorem code {prog : Program} {Γ : List Slot} {i : Nat} {x y : Code}
    {α β fn acc src : Expr} {univ other : Level}
    (ok : Loop.detect? c.env c.limit ``List.foldl 2 = some .foldl)
    (step : ∀ ρ : Locals, EnoughBytes c → Step c combine (ρ.read fn))
    (bound : i < prog.decls.size)
    (impl : Implements prog.decls[i]!.op (.binary (scan combine (maxItems+1))))
    (initial : NatCode c prog Γ x acc .nat) (input : NatCode c prog Γ y src (.chunk .nat)) :
    NatCode c prog Γ (.call i #[x,y])
      (.app (.app (.app (.app (.app (.const ``List.foldl [univ,other]) α) β) fn) acc) src) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (initial.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .chunk .nat) h (input.ready limit bindings)) ?_
  intro init v st s' hi hv
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,_,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  have result := correct spec (step ρ limit) (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed fn)
    (ρ.read_closed acc) (ρ.read_closed src) (ScalarType.restate (ty := .nat) hi s') layout (sp s')
    nil cons (fun _ _ => rfl) (maxItems+1)
  unfold binaryResult
  split
  · exact .inr ⟨_,rfl⟩
  · split
    · exact .inr ⟨_,rfl⟩
    · exact result

def emit {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}
    (u v : Level) (α β fn : Expr) {acc src : Expr}
    (law : Loop.detect? (context env).env (context env).limit ``List.foldl 2 = some .foldl)
    (lookup : (n : Name) → Option { ty // NatPrimitive n ty })
    (y : Output env Γ src ds) (x : Output env Γ acc y.decls) :
    Option (Output env Γ (.app (.app (.app (.app (.app (.const ``List.foldl [u,v]) α) β) fn) acc) src) ds) := do
  let ⟨ok⟩ ← Inline.smallClosed? fn
  match check : Derive.run (context env).env (context env).limit [] (call fn) with
  | some (.binary n) =>
    let ⟨.nat, op⟩ ← lookup n | none
    let ⟨.nat, input⟩ ← y.list? | none
    if init : x.data? = some .nat then
      match impl : scalar? n with
      | some (.binary combine) =>
        let decl : Decl := ⟨``List.foldl,2,3,0,.prim (.binary (scan combine (maxItems+1))),false⟩
        return .scalar (x.decls.push decl) (.call x.decls.size #[x.code,y.code]) .nat
          (y.grows.trans (x.grows.trans (.push decl))) fun p fields hp => by
            obtain ⟨lt,atIndex⟩ := hp.last
            have before := (Extends.push decl).trans hp
            exact code law (fun ρ limit => operation ok limit check op impl ρ) lt
              ⟨_,_,by rw [atIndex]⟩ (x.data init p fields before)
              (input p fields (x.grows.trans before))
      | _ => none
    else none
  | _ => none

-- Recompiling the list or seed after a failed specialization is
-- exponential on nested folds. Only the nil rule applies to foldr.
def lowerFold {env : Decls} (checks : ListChecks env)
    (lookup : (n : Name) → Option { ty // NatPrimitive n ty })
    (next fallback : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.app (.const n [u,v]) α) β) fn) acc) src => do
    if n == ``List.foldr && !EmptyLoop.direct env src then return ← fallback Γ _ ds
    let y ← next Γ src ds
    if n == ``List.foldr && !(y.result matches .data (.emptyList _)) then
      return ← fallback Γ _ ds
    let x ← next Γ acc y.decls
    if let some z := EmptyLoop.fold n u v α β fn y x then return z
    let run := fun k => y.bindBoth x k (.app (.app (.app (.const n [u,v]) α) β) fn)
    if h : n = ``List.foldl then
      if let .isTrue law := checks.foldl.get then
        let z := x.foldInput α
        if let some out := emit u v α β fn law lookup y z then return h.symm ▸ out
        if ds.layouts.allowRetry then
          if let some attempt := Walk.selectFold u v α β fn law next y z then
            if let some out := attempt () then return h.symm ▸ out
            -- The callback may have compiled with a result that does not
            -- fit the accumulator. Do not retry its nested loops again.
            return ← run fallback.withoutRetry
    run fallback
  | e => fallback Γ e ds

end Lean.Kernel.VM.Core.ListFold
