/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.ListGet
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Refinement.TraversalCode
import all Lean.Kernel.VM.Refinement.Find
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive

/-! Compile a first-match search by a natural number or a natural number field. -/

namespace Lean.Kernel.VM.Core.ListFind
open Lean Refinement TraversalRule

variable {env : Decls} {elem : ScalarType} {e : Expr}

def Reads (env : Decls) (elem : ScalarType) (e : Expr) (key : Find.Probe) :=
  ∀ (p : Program) (ρ : Locals) (s : Store) x,
    (elem.rep (contextAt env p)).holds (x,s) (ρ.read (.bvar 0)) →
    (NatRep (contextAt env p)).holds (key.key x,s) (ρ.read e)

def field (env : Decls) (e : Expr) :
    Option {f : Name × Nat // ∀ (p : Program) (ρ : Locals),
      Reduces (contextAt env p) (ρ.read e) (.proj f.1 f.2 (ρ.read (.bvar 0)))} :=
  match e with
  | .proj n i (.bvar 0) => some ⟨(n,i),fun _ _ => .refl⟩
  | .app (.const name us) (.bvar 0) => do
    let ⟨d,h⟩ ← definition? env name us.length
    match eq : d.value with
    | .lam nm ty (.proj n i (.bvar 0)) bi =>
      return ⟨(n,i), fun p ρ => by
        have red := h.unfold.applyMany [ρ.read (.bvar 0)]
        rw [eq] at red
        exact red.trans (Reduces.beta (ρ := .empty) (name := nm) (d := ty)
          (b := .proj n i (.bvar 0)) (bi := bi) (ρ.read_closed (.bvar 0)))⟩
    | _ => none
  | _ => none

def probe (env : Decls) (elem : ScalarType) (e : Expr) :
    Option {k : Find.Probe // Reads env elem e k} :=
  match elem with
  | .nat => match e with
    | .bvar 0 => some ⟨.self,fun _ _ _ _ h => h⟩
    | _ => none
  | .record cn tag ts => do
    let ⟨(n,i),red⟩ ← field env e
    match look : env.find? cn with
    | some (.ctorInfo info) =>
      if ok : info.induct = n ∧ ts.get? i = some .nat then
        return ⟨.proj (fun _ _ => none) n i, by
          intro p ρ s x hx
          apply (NatRep _).expand (red p ρ)
          rcases hx with ⟨vs,eq,_,h,fields⟩ | ⟨why,eq⟩
          · change x = .ctor cn tag vs at eq
            obtain ⟨w,u,value,term,rep⟩ := fields.get (FieldTypes.reps_get ok.2)
            rw [Array.getElem?_toList] at value
            rw [eq,Find.Probe.key,Formula.project,value,Option.getD_some]
            exact (NatRep _).expand (Reduces.proj h look ok.1 term) (rep _)
          · change x = .stuck why at eq
            subst x
            exact .inr ⟨why,rfl⟩⟩
      else none
    | _ => none
  | _ => none

structure Predicate (env : Decls) (elem : ScalarType) (f : Expr) where
  key : Find.Probe
  slot : Nat
  valid : ∀ p : Program, Correct (contextAt env p) (FindRule.test key false)
    (.bvar slot) .nat elem f .bool

theorem comm (x y : Value) : FindRule.equal x y = FindRule.equal y x :=
  FindRule.test_eq .self true x y

theorem comparison {c : Refinement.Context} {op a b : Expr}
    (h : Derive.run c.env c.limit [] (.app (.app (operator 0 op) (.hole 0)) (.hole 1)) =
      some (.op ``Nat.beq [.hole 0,.hole 1])) (ρ : Locals) :
    Observes c (ρ.read (.app (.app op a) b)) (bin ``Nat.beq (ρ.read a) (ρ.read b)) :=
  validateOperation (fun σ => ⟨_,holeValues_closed σ a b,rfl,rfl,by
    simp only [Locals.read,Spec.read,Soundness.fill,operator_fill]
    rfl⟩) h ρ

def predicate (env : Decls) (elem : ScalarType) (f : Expr) :
    Option (Predicate env elem f) :=
  match f with
  | .lam _ _ (.app (.app op a) b) _ => do
    guard (Derive.fits 256 [op])
    let test := Derive.Pattern.app (.app (operator 0 op) (.hole 0)) (.hole 1)
    if eq : Derive.run (context env).env (context env).limit [] test = some (.op ``Nat.beq [.hole 0,.hole 1]) then
      match (dependent := true) a,b with
      | .bvar (k+1), field => do
        let ⟨key,h⟩ ← probe env elem field
        return ⟨key,k,by
          intro p ρ s cap lim val x u closed hx s'
          apply (ScalarType.bool.rep _).expand (Reduces.beta closed)
          apply ScalarType.observes _ (comparison (c := contextAt env p) eq _)
          rw [FindRule.test_eq,comm]
          exact Fusion.applyOp (f := FindRule.equal) .beq rfl lim (ScalarType.restate val _)
            (h p (ρ.push u closed) s' x (ScalarType.restate hx _))⟩
      | field, .bvar (k+1) => do
        let ⟨key,h⟩ ← probe env elem field
        return ⟨key,k,by
          intro p ρ s cap lim val x u closed hx s'
          apply (ScalarType.bool.rep _).expand (Reduces.beta closed)
          apply ScalarType.observes _ (comparison (c := contextAt env p) eq _)
          rw [FindRule.test_eq]
          exact Fusion.applyOp (f := FindRule.equal) .beq rfl lim
            (h p (ρ.push u closed) s' x (ScalarType.restate hx _)) (ScalarType.restate val _)⟩
      | _,_ => none
    else none
  | _ => none

def lower (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``List.find? [_]) _) f) src => do
    guard f.isLambda
    let y ← next Γ src ds
    let ⟨elem,base⟩ ← y.list?
    let fn ← predicate env elem f
    if ok : Γ[fn.slot]? = some (.value .nat) ∧ FindRule.check (context env) then
      let d : Decl := ⟨``List.find?,2,3,0,.prim fn.key.prim .anonymous (.find fn.key),false⟩
      return .scalar (y.decls.push d) (.call y.decls.size #[.var (Γ.length-1-fn.slot),y.code])
        (optionalResult elem) (y.grows.trans (.push d)) fun p fields hp => by
          obtain ⟨lt,atIndex⟩ := hp.last
          apply optionalLayout.code
          exact FindRule.code ⟨lt,by rw [atIndex],_,_,by rw [atIndex]⟩ ok.2
            (.var ok.1) (base p fields ((Extends.push d).trans hp)) (fn.valid p)
    else none
  | _ => none

end Lean.Kernel.VM.Core.ListFind
