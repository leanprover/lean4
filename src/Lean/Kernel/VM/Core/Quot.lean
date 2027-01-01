/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement.Arity
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Quot
import all Lean.Kernel.VM.Refinement.QuotLift
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Compile quotient elimination by binding the representative in the selected branch. -/

namespace Lean.Kernel.VM.Core.Quotients
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {e : Expr}

def branch (next : Lower env) (major rhs : Expr)
    (red : ∀ (ρ : Locals) (z : Spec.Term) (h : Soundness.Closed z),
      Returns (context env) (ρ.read major) [] (.quot z) →
      Reduces (context env) (ρ.read e) ((ρ.push z h).read rhs))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  let x ← next Γ major ds
  match kind : x.data? with
  | some (.quot ty) =>
    let b ← next (.value ty :: Γ) rhs x.decls
    return ⟨b.decls,.cases ``Quot x.code #[``Quot.mk] #[b.code],b.result,x.grows.trans b.grows,by
      intro p view keep
      have q := x.data kind p view (b.grows.trans keep)
      have body := b.sound p view keep
      refine ⟨body.plain,?_⟩
      intro vs ρ limit slots d s valid
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        refine dispatchVia (out := b.result) view s
          (Realizes.demandOfEval (ty := .quot ty) valid (q.ready limit slots)) ?_
        intro v w h hw
        rcases h with ⟨r,eq,u,ret,cl,item⟩ | stuck
        · refine .inl ⟨⟨``Quot.mk,0,.cons ty .nil⟩,#[r],.direct eq,rfl,?_⟩
          apply Realizes.expand (c := contextAt env p) _ (red ρ u cl ret)
          rw [Array.append_singleton]
          exact body.sound limit (slots.pushTerm cl (item w)) d w hw
        · exact .inr stuck⟩
  | some (.quotFn args out) =>
    let b ← next (.method args out :: Γ) rhs x.decls
    return ⟨b.decls,.cases ``Quot x.code #[``Quot.mk] #[b.code],b.result,x.grows.trans b.grows,by
      intro p view keep
      have q := x.data kind p view (b.grows.trans keep)
      have body := b.sound p view keep
      refine ⟨body.plain,?_⟩
      intro vs ρ limit slots d s valid
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d =>
        refine dispatchVia (out := b.result) view s
          (Realizes.demandOfEval (ty := .quotFn args out) valid (q.ready limit slots)) ?_
        intro v w h hw
        rcases h with ⟨r,eq,u,ret,cl,item⟩ | stuck
        · refine .inl ⟨⟨``Quot.mk,0,.method args out .nil⟩,#[r],.direct eq,rfl,?_⟩
          apply Realizes.expand (c := contextAt env p) _ (red ρ u cl ret)
          rw [Array.append_singleton]
          exact body.sound limit
            (slots.pushParameter cl rfl (Callback.ofField (c := contextAt env p) rfl (item w))) d w hw
        · exact .inr stuck⟩
  | _ => none

def unfoldHead (env : Decls) (e : Expr) :
    Option (Reduced env fun ρ => ρ.read e) := do
  let ⟨.const n us,args,source⟩ := site e [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  let app ← instantiate d.value args
  return ⟨app.expr,fun ρ => by
    have eq : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
    rw [eq]
    exact (h.unfold.applyMany _).trans (app.valid ρ)⟩

def transport (next : Lower env) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  let a ← unfoldHead env e
  let b ← unfoldHead env a.expr
  let ⟨.app (.app (.app (.app (.app (.app (.const ``Eq.rec [_,_]) _) _) _) m) rhs) pf,red⟩ ←
    unfoldHead env b.expr | none
  let ⟨.const ``Quot.liftIndepPr1 _, [_,_,_,_,_,_],valid⟩ := site pf [] | none
  if ok : Spec.hasEqRec env ∧ Spec.hasQuotTransport env then
    let shift ← Cases.weaken m 1
    return ← branch next rhs shift.expr (fun ρ u cl h => by
      have eq : (ρ.push u cl).read shift.expr = ρ.read m := shift.valid _
      rw [eq]
      refine (a.valid ρ).trans ((b.valid ρ).trans ((red ρ).trans ?_))
      refine Reduces.quotTransport (c := context env) ok.1 ok.2 ?_ h
      have proof := valid ρ
      change Spec.read pf 0 ρ.subst = _ at proof
      rw [proof]
      simp [apps,Locals.read,Spec.read,Spec.Term.isAppOfArity]) ds
  else none

structure Constructor (env : Decls) (k : Nat) where
  q : QuotVal
  prim : Spec.primitive? env 134217728 ``Quot.mk k = none
  lookup : env.find? ``Quot.mk = some (.quotInfo q)
  arity : q.levelParams.length = k
  kind : q.kind = .ctor

@[inline] def constructor? (env : Decls) (k : Nat) : Option (Constructor env k) :=
  match prim : Spec.primitive? env 134217728 ``Quot.mk k,
      lookup : env.find? ``Quot.mk with
  | none, some (.quotInfo q) =>
    if arity : q.levelParams.length = k then
      match kind : q.kind with
      | .ctor => some ⟨q,prim,lookup,arity,kind⟩
      | _ => none
    else none
  | _,_ => none

abbrev decl : Decl := ⟨``Quot.mk,3,4,0,.ctor 0 2,false⟩

def weakenList : (es : List Expr) →
    Option { ys : List Expr // ∀ (ρ : Locals) u cl, ys.map (ρ.push u cl).read = es.map ρ.read }
  | [] => some ⟨[], fun _ _ _ => rfl⟩
  | x :: xs => do
    let head ← Cases.weaken x 1
    let tail ← weakenList xs
    return ⟨head.expr :: tail.val, fun ρ u cl => by
      have eq : (ρ.push u cl).read head.expr = ρ.read x := head.valid _
      simp only [List.map_cons, eq, tail.property ρ u cl]⟩

def lower (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.const ``Quot.mk us) α) _ => do
    let ⟨_,prim,lookup,ok,kind⟩ ← constructor? env us.length
    match signatureOf? env Γ α (packLists := true) with
    | some (.data ty) =>
      return ⟨ds.push decl,.call ds.size #[.erased,.erased],
        .more (.cons ty .nil) (.data (.quot ty)),.push decl,by
          intro p _ keep
          obtain ⟨lt,atIndex⟩ := keep.last
          apply Callback.parameter
          · exact .quot lt (by rw [atIndex]) (by rw [atIndex]) (by rw [atIndex]) prim lookup ok kind
          · exact HasArity.pap (contextAt env p) lt (by rw [atIndex]; rfl)
              (by simp [Cases.count]) (by rw [atIndex]; rfl)⟩
    | some (.more args out) =>
      return ⟨ds.push decl,.call ds.size #[.erased,.erased],
        .more (.method args out .nil) (.data (.quotFn args out)),.push decl,by
          intro p _ keep
          obtain ⟨lt,atIndex⟩ := keep.last
          apply Callback.parameter
          · exact .quotFn lt (by rw [atIndex]) (by rw [atIndex]) (by rw [atIndex]) prim lookup ok kind
          · exact HasArity.pap (contextAt env p) lt (by rw [atIndex]; rfl)
              (by simp [Cases.count]) (by rw [atIndex]; rfl)⟩
    | none => none
  | .app (.app (.app (.const ``Quot.mk us) _) _) a => do
    let ⟨_,prim,lookup,ok,kind⟩ ← constructor? env us.length
    let x ← next Γ a ds
    match h : x.result with
    | .data ty =>
      return .scalar (x.decls.push decl) (.call x.decls.size #[.erased,.erased,x.code]) (.quot ty)
        (x.grows.trans (.push decl)) fun p fields keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          exact .quot lt (by rw [atIndex]) (by rw [atIndex]) (by rw [atIndex])
            prim lookup ok kind (x.raw h p fields ((Extends.push decl).trans keep))
    | .more args out =>
      return .scalar (x.decls.push decl) (.call x.decls.size #[.erased,.erased,x.code]) (.quotFn args out)
        (x.grows.trans (.push decl)) fun p fields keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          have src := x.sound p fields ((Extends.push decl).trans keep)
          rw [h] at src
          exact .quotFn rfl lt (by rw [atIndex]) (by rw [atIndex]) (by rw [atIndex])
            prim lookup ok kind src
  | e => do
    if let ⟨.const ``Quot.lift us, α :: rel :: β :: g :: pf :: a :: extra, shape⟩ := site e [] then
      match prim : Spec.primitive? env 134217728 ``Quot.lift us.length,
          lookup : env.find? ``Quot.lift with
      | none, some (.quotInfo q) =>
        if ok : q.levelParams.length = us.length then
          match kind : q.kind with
          | .lift =>
            let shift ← Cases.weaken g 1
            let extra' ← weakenList extra
            let rhs := extra'.val.foldl .app (.app shift.expr (.bvar 0))
            return ← branch next a rhs (fun ρ u cl h => by
              have src : ρ.read e = apps (apps (.const ``Quot.lift us.length)
                  [ρ.read α, ρ.read rel, ρ.read β, ρ.read g, ρ.read pf, ρ.read a])
                  (extra.map ρ.read) := by
                have hs : ρ.read e = apps (.const ``Quot.lift us.length)
                    ((α :: rel :: β :: g :: pf :: a :: extra).map ρ.read) := shape ρ
                rw [hs]
                simp [apps]
              have dst : (ρ.push u cl).read rhs = apps (.app (ρ.read g) u) (extra.map ρ.read) := by
                rw [readApps, extra'.property ρ u cl]
                have eq : (ρ.push u cl).read shift.expr = ρ.read g := shift.valid _
                change apps (.app ((ρ.push u cl).read shift.expr) u) (extra.map ρ.read) = _
                rw [eq]
              rw [src, dst]
              exact (Reduces.quotLift prim lookup ok kind h).applyMany (extra.map ρ.read)) ds
          | _ => none
        else none
      | _,_ => none
    if e.isAppOfArity ``Quot.rec 6 then return ← transport next e ds
    -- Apply the callback to the actual representative before inferring its argument layout.
    guard (e.isAppOf ``Quot.indep && e.getAppNumArgs ≥ 5)
    let app ← unfoldHead env e
    return (← next Γ app.expr ds).expand app.valid

end Lean.Kernel.VM.Core.Quotients
