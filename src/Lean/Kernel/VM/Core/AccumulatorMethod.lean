/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Core.Select
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Open the generated matcher and select its recursor rule. At this point
the constructor fields and all accumulators already have slots. Their
order in the matcher's argument list does not matter.
-/

namespace Lean.Kernel.VM.Core.Accumulator
open Lean Refinement Derive History

variable {c : Refinement.Context} {env : Decls} {k : Kind}

def ctor : Kind → Bool → Name
  | .nat, false => ``Nat.zero
  | .nat, true => ``Nat.succ
  | .list .., false => ``List.nil
  | .list .., true => ``List.cons

def fields (ρ : Locals) : Kind → Bool → List Spec.Term
  | _, false => []
  | .nat, true => [ρ.subst 0]
  | .list .., true => [ρ.subst 1,ρ.subst 0]

def Exposed (c : Refinement.Context) (k : Kind) (full : Bool) (ρ : Locals) (t : Spec.Term) :=
  ∃ v, Returns c t [] v ∧ ∀ ind, Spec.unpack ind v = some (ctor k full,fields ρ k full)

-- Rule, minor premise and matcher alternative can each expose a new λ at the head.
def expose (env : Decls) (n : Nat) (e : Expr) :
    Option {y : Expr // ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read y)} := do
  let k+1 := n | return ⟨e,fun _ => .refl⟩
  let ⟨fn,args,shape⟩ := site e []
  unless fn.isLambda && !args.isEmpty do return ⟨e,fun _ => .refl⟩
  let b ← beta fn args
  let ⟨y,h⟩ ← expose env k b.expr
  return ⟨y,fun ρ => by
    have eq : ρ.read e = apps (ρ.read fn) (args.map ρ.read) := shape ρ
    rw [eq]
    exact (b.valid ρ).trans (h ρ)⟩

def peelCases (env : Decls) (fuel : Nat) (e : Expr) :
    Option {y : Expr // ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read y)} := do
  let .const n _ := e.getAppFn | none
  if env.find? n matches some (.recInfo _) then return ⟨e,fun _ => .refl⟩
  let j+1 := fuel | none
  let ⟨x,red⟩ ← unfoldStep env e
  let ⟨y,h⟩ ← peelCases env j x
  return ⟨y,fun ρ => (red ρ).trans (h ρ)⟩

def select (env : Decls) (k : Kind) (full : Bool) (major : Expr)
    (fuel : Nat) (e : Expr) :
    Option {y : Expr // ∀ ρ : Locals, Exposed (context env) k full ρ (ρ.read major) →
      Reduces (context env) (ρ.read e) (ρ.read y)} := do
  let ⟨b,red⟩ ← peelCases env fuel e
  let ⟨.const n us,args,source⟩ := site b [] | none
  let ⟨.recInfo _,h⟩ ← evidence (env.find? n) | none
  let r ← eliminator us.length h args source
  let ⟨rule,hr⟩ ← evidence (r.recursor.rules.find? (·.ctor == ctor k full))
  let fs := match k,full with
    | _, false => []
    | .nat, true => [Expr.bvar 0]
    | .list .., true => [Expr.bvar 1,Expr.bvar 0]
  if ok : Lean.Kernel.VM.Closed.same r.major major ∧ rule.nfields = fs.length then
    let rhs ← instantiate rule.rhs (r.before ++ fs ++ r.after)
    let ⟨alt,openHead⟩ ← expose env 3 rhs.expr
    guard (!recursive env r.recursor rule alt)
    return ⟨alt,by
      intro ρ ex
      obtain ⟨v,hv,shape⟩ := ex
      have eq : ρ.read r.major = ρ.read major := Lean.Kernel.VM.Closed.same_agree ok.1 _ _
      rw [← eq] at hv
      have values : fs.map ρ.read = fields ρ k full := by cases k <;> cases full <;> rfl
      have app := rhs.valid (c := context env) ρ
      rw [List.map_append,List.map_append,values] at app
      apply (red ρ).trans
      apply (r.reduce ρ hv (shape _) hr ?_).trans (app.trans (openHead ρ))
      rw [← values,List.length_map]
      exact ok.2⟩
  else none

def count (k : Kind) (full : Bool) := if full then k.index else 0

def values (n : Nat) (σ : Locals) := (List.range n).reverse.map σ.subst

abbrev Rules (env : Decls) := Std.TreeMap UInt64 (Minor env)

-- Carry matcher arguments in a scope until the constructor is known.
def wrapper {e : Expr} (fuel : Nat) (f : Select.Frame env e) :
    Option (Select.Frame env e) := do
  let .const n _ := f.body.getAppFn | none
  if env.find? n matches some (.recInfo _) then return f
  let j+1 := fuel | none
  wrapper j (← Select.advance f)

-- Compute the rule on the open method, independently of any arguments.
def prepareRule (env : Decls) (k : Kind) (full : Bool) (e : Expr) :
    Option (Minor env) := do
  let f ← wrapper (env := env) (e := e) 3 ⟨id,Select.Scope.root,e,[],fun _ => .refl⟩
  let ⟨.const name us,args,source⟩ := site f.body [] | none
  let ⟨.recInfo _,hit⟩ ← evidence (env.find? name) | none
  let r ← eliminator us.length hit args source
  -- Only the field count enters the syntactic reduction.
  let ts := match k,full with
    | _, false => FieldTypes.nil
    | .nat, true => .cons .nat .nil
    | .list .., true => .cons .erased (.cons .erased .nil)
  let row : Row := ⟨ctor k full,full.toNat,ts⟩
  let major ← f.scope.resolve r.major
  let ⟨x,proof⟩ ← Select.action f r row
  return ⟨e,major.expr,r.inductiveVal,row.name,Cases.count ts,x,by
    intro ρ γ v fields ret view shift vals
    have eq : ρ.read major.expr = (f.subst ρ).read r.major := major.valid ρ
    exact proof ρ γ (eq ▸ ret) view shift vals⟩

-- Reduce the open application before substituting the caller's operands.
def opened (m : Minor env) : Option (Minor env) := do
  guard (m.expr.isApp && m.expr.getAppFn.isLambda)
  let ⟨y,h⟩ ← expose env 3 m.expr
  return { m with expr := y, source := fun ρ σ _ _ ret view drop fields =>
    (m.source ρ σ ret view drop fields).trans (h σ) }

def preselect (env : Decls) (k : Kind) (full : Bool) (n : Nat)
    (major e : Expr) (rules : Rules env) :
    Option (Rules env × {y : Expr // ∀ ρ : Locals, Exposed (context env) k full ρ (ρ.read major) →
      Reduces (context env) (ρ.read e) (ρ.read y)}) := do
  let ⟨.const name us,args,source⟩ := site e [] | none
  let ⟨d,h⟩ ← definition? env name us.length
  let ⟨body,hit⟩ ← evidence (DirectMinor.peel args.length d.value)
  let key := mixHash body.hash (ctor k full).hash
  let (m,rules) ← match rules[key]? with
    | some m => pure (m,rules)
    | none => do
      let m ← prepareRule env k full body
      let m := (opened m).getD m
      pure (m,rules.insert key m)
  let xs := args.reverse
  let ⟨subject,atMajor⟩ ← evidence xs[n+1]?
  let width := count k full
  if ok : m.ctor = ctor k full ∧ m.arity = width ∧ Closed.same m.target body ∧
      Closed.same m.subject (.bvar (n+1)) ∧ Closed.same subject major then
    let entries := (List.range width).map Expr.bvar ++ xs
    let y ← Inline.translate (fun ρ => Batch.bindings ρ .empty entries) 0
      (Batch.substitute false entries entries.toArray rfl) m.expr 0
    return (rules,⟨y.expr,fun ρ exposed => by
      let σ := Batch.bindings ρ .empty xs
      let γ := Batch.bindings ρ .empty entries
      obtain ⟨ctorEq,arity,target,subj,input⟩ := ok
      have drop : Cases.drop m.arity γ = σ := by
        rw [arity]
        cases k <;> cases full <;> rfl
      have vals : (List.range m.arity).reverse.map γ.subst = fields ρ k full := by
        rw [arity]
        cases k <;> cases full <;> rfl
      have read : σ.read m.subject = ρ.read major := by
        have eq : σ.read m.subject = σ.read (.bvar (n+1)) := Closed.same_agree subj _ _
        rw [eq]
        change σ.subst (n+1) = _
        rw [Batch.bindingAt,atMajor]
        exact Closed.same_agree input _ _
      have root : ρ.read e = apps (.const name us.length) (args.map ρ.read) := source ρ
      have same : σ.read body = σ.read m.target := (Closed.same_agree target _ _).symm
      rw [root,show ρ.read y.expr = γ.read m.expr from y.valid ρ]
      apply (h.unfold.applyMany _).trans
      apply (Reduces.betaMany (DirectMinor.peelBeta hit ρ .empty)).trans
      rw [show (Batch.bindings ρ .empty args.reverse).read body = _ from same]
      obtain ⟨v,hv,view⟩ := exposed
      exact m.source σ γ (v := v) (by rwa [read]) (by rw [ctorEq]; exact view _) drop vals⟩)
  else none

def openMethod (selectMinor : Bool) (env : Decls) (k : Kind) (full : Bool) (n : Nat)
    (major e : Expr) (rules : Rules env) :
    Option (Rules env × {y : Expr // ∀ ρ : Locals, Exposed (context env) k full ρ (ρ.read major) →
      Reduces (context env) (ρ.read e) (ρ.read y)}) := do
  if selectMinor then
    if let some branch := preselect env k full n major e rules then return branch
  let ⟨src,red⟩ ← unfoldStep env e
  -- Guards may precede the match. In that case the ordinary branch
  -- compiler still sees the constructor and its history argument.
  if selectMinor then
    if let some ⟨b,obs⟩ := select env k full major 3 src then
      return (rules,⟨b,fun ρ exp => (red ρ).trans (obs ρ exp)⟩)
  return (rules,⟨src,fun ρ _ => red ρ⟩)

def arm (selectMinor : Bool) (env : Decls) (k : Kind) (full : Bool)
    (n : Nat) (f major : Expr) (rules : Rules env) :
    Option (Rules env × {b : Expr // ∀ σ : Locals, Exposed (context env) k full σ (σ.read major) →
      let saved := Cases.drop (count k full) σ
      Observes (context env)
        (apps (.app (.app ((Cases.drop 1 (Cases.drop n saved)).read f) (σ.read major)) (saved.subst n))
          (values n saved)) (σ.read b)}) := do
  let d := count k full
  let g ← Cases.weaken f (1+n+d)
  let inputs := (List.range n).reverse.map fun i => Expr.bvar (i+d)
  let root := Expr.app (.app g.expr major) (.bvar (n+d))
  let ⟨rules,b,obs⟩ ← openMethod selectMinor env k full n major (inputs.foldl Expr.app root) rules
  return (rules,⟨b,fun σ exp v hv => by
    have result := obs σ exp hv
    have hg : σ.read g.expr = (Cases.drop 1 (Cases.drop n (Cases.drop d σ))).read f := by
      rw [show σ.read g.expr = (Cases.drop (1+n+d) σ).read f from g.valid σ]
      simp only [Cases.drop,Nat.add_assoc]
    have items : inputs.map σ.read = values n (Cases.drop d σ) := by
      simp only [inputs,values,List.map_map,Function.comp_def,Locals.read,Spec.read,Cases.drop]
      rfl
    rw [readApps,items] at result
    change Returns _ (apps (.app (.app (σ.read g.expr) (σ.read major)) (σ.subst (n+d))) _) [] v at result
    rwa [hg] at result⟩)

end Lean.Kernel.VM.Core.Accumulator
