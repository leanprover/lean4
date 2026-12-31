/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Std.Data.HashSet.Basic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Arity
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Refinement.FixRules
import all Lean.Kernel.VM.Refinement.FixRun
import all Lean.Kernel.VM.Refinement.FixCall
import all Lean.Kernel.VM.DeriveProofs

/-! Compile a decreasing-measure fixed point. Compute the measure once, then
pass a callback with one less unit of fuel to each recursive step. -/

namespace Lean.Kernel.VM.Core.FixedPoint
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

structure Prepared (env : Decls) (Γ : List Slot) (ds : DeclBuffer env)
    (H F : Expr) (α δ : ScalarType) where
  decls : DeclBuffer env
  index : Nat
  measure : Code
  step : Code
  result : ScalarType
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Nonempty (Fix.Layout p index) ∧ (∃ go, Fix.Rules (contextAt env p) go) ∧
    Callback (contextAt env p) p Γ measure H (Fix.domain δ) .nat ∧
    Callback (contextAt env p) p Γ step F (Fix.signature α result) result

def prepare (next : Lower env) (B H F : Expr) (α δ : ScalarType) (ds : DeclBuffer env) :
    Option (Prepared env Γ ds H F α δ) := do
  let ⟨go,rules⟩ ← Fix.check (context env)
  let .lam _ _ result _ := B | none
  let some (.data ty) := signatureOf? env (.ignored :: Γ) result (packLists := true) | none
  let β := match ty,α with
    | .chunk .bottom, .chunk _ => α
    | _,_ => ty
  let measure ← immediate (Γ := Γ) next H (Fix.domain δ) ds
  let ⟨ty,metric⟩ ← Walk.step? measure (Fix.domain δ)
  let ⟨size⟩ ← Widen.into ty .nat
  let args := Fix.signature α β
  let step ← immediate (Γ := Γ) next F args measure.decls
  let ⟨out,callback⟩ ← Walk.step? step args
  let ⟨w⟩ ← Widen.into out β
  let stop : Decl := ⟨`WellFounded.Nat.fix.stop,0,0,0,.unknown,false⟩
  let ds₁ := step.decls.push stop
  let body := fixLoop ds₁.size step.decls.size
  let cache := α matches .choice ..
  let loop : Decl := ⟨`WellFounded.Nat.fix.step,3,7,0,
    .body (if cache then .memo ds₁.size body else body),false⟩
  let ds₂ := ds₁.push loop
  let root : Decl := ⟨``WellFounded.Nat.fix,5,28,0,.body (fixBody ds₁.size),false⟩
  let grow := (Extends.push stop).trans ((Extends.push loop).trans (.push root))
  return ⟨ds₂.push root,ds₂.size,measure.code,step.code,β,
    measure.grows.trans (step.grows.trans grow),by
      intro p fields keep
      have more := (Extends.push root).trans keep
      obtain ⟨lt,atIndex⟩ := keep.last
      obtain ⟨loopLt,loopAt⟩ := more.last
      obtain ⟨stopLt,stopAt⟩ := ((Extends.push loop).trans more).last
      refine ⟨⟨⟨ds₁.size,step.decls.size,fixBody ds₁.size,lt,by rw [atIndex],
        by rw [atIndex],.inl rfl,loopLt,?_,by rw [loopAt],?_⟩⟩,
        ⟨go,rules.inc,rules.base,rules.recur,rules.fresh,rules.bounded⟩,
        size.callback (metric p fields (step.grows.trans (grow.trans keep))),
        w.callback (callback p fields (grow.trans keep))⟩
      · rw [loopAt]
        dsimp only [loop]
        split
        · exact .inr rfl
        · exact .inl rfl
      exact Unavailable.unknown (p := p) (i := step.decls.size) ⟨stopLt,by rw [stopAt]⟩ (by rw [stopAt])⟩

def inductiveOf (env : Decls) : ScalarType → Option Name
  | .choice a _ => inductiveOf env a
  | .record n .. => do
    let some (.ctorInfo info) := env.find? n | none
    return info.induct
  | _ => none

abbrev Visit (α : Type) [BEq α] [Hashable α] := StateM (Std.HashMap α ScalarType)

def cached {α β : Type} {m : Type → Type} [Monad m] [BEq α] [Hashable α] (key : α)
    (work : Unit → StateT (Std.HashMap α β) m β) : StateT (Std.HashMap α β) m β := do
  if let some y := (← get)[key]? then return y
  let y ← work ()
  modify (·.insert key y)
  return y

-- A child can introduce constructors absent from the outer spine. Cache
-- each traversal with its incoming join, since a sibling can change it.
mutual
def collectAux (env : Decls) (ind : Name) :
    ScalarType → ScalarType → Visit (ScalarType × ScalarType) ScalarType
  | t@(.choice x y), out => cached (t,out) fun _ => do
    collectAux env ind y (← collectAux env ind x out)
  | t@(.record _ _ fs), out => cached (t,out) fun _ => do
    unless inductiveOf env t == some ind do return out
    let some ⟨joined,_,_⟩ := Widen.common out t | return out
    children env ind fs joined
  | _, out => pure out

def children (env : Decls) (ind : Name) :
    FieldTypes → ScalarType → Visit (ScalarType × ScalarType) ScalarType
  | .cons (.emptyList ty) rest, out | .cons (.list ty) rest, out | .cons (.chunk ty) rest, out => do
    children env ind rest (← collectAux env ind ty out)
  | .cons _ rest, out | .method _ _ rest, out | .saturated _ _ rest, out => children env ind rest out
  | .nil, out => pure out
end

def collect (env : Decls) (ind : Name) (elem : ScalarType) : ScalarType :=
  (collectAux env ind elem elem).run' {}

-- A recursive call may replace lists in its state with mapped spines
-- or child lists. Products of changing operands use the same layouts.
mutual
def expand (env : Decls) : ScalarType → Visit ScalarType ScalarType
  | .emptyList elem | .list elem | .chunk elem => cached (.chunk elem) fun _ => do
    let some ind := inductiveOf env elem | return .chunk elem
    return .chunk (collect env ind elem)
  | t@(.record name tag fs) => cached t fun _ => do
    return .record name tag (← domainFields env fs)
  | t => pure t

def domainFields (env : Decls) : FieldTypes → Visit ScalarType FieldTypes
  | .cons a rest => do return .cons (← expand env a) (← domainFields env rest)
  | fs => pure fs
end

def domain (env : Decls) (t : ScalarType) : ScalarType := (expand env t).run' {}

-- Mutual well-founded recursion passes the arguments as a nested PSum.
-- Join the concrete child layouts of each inductive in the domain.
structure Groups where
  seen : Std.HashSet ScalarType := {}
  domains : Std.HashMap Name ScalarType := {}

mutual
def members (env : Decls) (x : ScalarType) (acc : Groups) : Groups := Id.run do
  unless x matches .choice .. | .record .. do
    match x with
    | .emptyList a | .chunk a | .list a => return members env a acc
    | _ => return acc
  let ⟨seen,domains⟩ := acc
  let (found,seen) := seen.containsThenInsert x
  if found then return ⟨seen,domains⟩
  match x with
  | .choice l r => return members env r (members env l ⟨seen,domains⟩)
  | .record _ _ fs =>
    let domains := match inductiveOf env x with
      | none => domains
      | some ind =>
        match Widen.common (domains.getD ind .bottom) x with
        | some ⟨ty,_,_⟩ => domains.insert ind ty
        | none => domains
    return fieldMembers env fs ⟨seen,domains⟩
  | _ => return acc

def fieldMembers (env : Decls) : FieldTypes → Groups → Groups
  | .cons a rest, acc => fieldMembers env rest (members env a acc)
  | .method _ _ rest, acc | .saturated _ _ rest, acc => fieldMembers env rest acc
  | .nil, acc => acc
end

def sumType (groups : Groups) :
    Expr → StateM (Std.HashMap Expr (Option ScalarType)) (Option ScalarType)
  | e@(.app (.app (.const ``PSum _) l) r) => cached e fun _ => do
    let left ← sumType groups l
    let right ← sumType groups r
    match left,right with
    | some a,some b =>
      return some (.choice (.record ``PSum.inl 0 (.cons a .nil))
        (.record ``PSum.inr 1 (.cons b .nil)))
    | some a,none => return some (.record ``PSum.inl 0 (.cons a .nil))
    | none,some b => return some (.record ``PSum.inr 1 (.cons b .nil))
    | _,_ => return none
  | .app (.const ``List _) elem => do return (← sumType groups elem).map .chunk
  | .const ind _ => pure (groups.domains[ind]?.filter (· != .bottom))
  | _ => pure none

def sumDomain (env : Decls) (root : ScalarType) (e : Expr) :=
  ((sumType (members env root {}) e).run' {} : Option ScalarType)

-- Only the initial measure sees the unmodified input. The recursive
-- callback must also accept the layouts of all descendants.
def input (env : Decls) (A : Expr) (ty : ScalarType) :
    { out : ScalarType // Widen ty out } := Id.run do
  let expanded := if A.isAppOf ``PSum then
    (sumDomain env ty A).getD ty
  else domain env ty
  if ty == expanded then return ⟨ty,.refl⟩
  let some ⟨w⟩ := Widen.into ty expanded | return ⟨ty,.refl⟩
  return ⟨expanded,w⟩

def lower (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.const ``WellFounded.Nat.fix [u,v]) A) B) H) F => do
    let some (.data α) := signatureOf? env Γ A (packLists := true) | none
    let entry ← prepare (Γ := Γ) next B H F α α ds
    return ⟨entry.decls,.call entry.index #[.erased,.erased,entry.measure,entry.step],
      .more (Fix.domain α) (.data entry.result),entry.grows,by
        intro p fields keep
        obtain ⟨⟨layout⟩,⟨go,rules⟩,size,step⟩ := entry.valid p fields keep
        apply Callback.parameter
        · exact Fix.pap (A := A) (B := B) (us := [u,v]) layout (.ofFields fields) rfl rules rfl size step
        · exact HasArity.pap (contextAt env p) layout.bound (by rw [layout.arity]; rfl)
            (by simp [Cases.count,Fix.domain]) (by rw [layout.op]; rfl)⟩
  | .app (.app (.app (.app (.app (.const ``WellFounded.Nat.fix [u,v]) A) B) H) F) X => do
    let x := (← next Γ X ds).foldInput A
    match eq : x.data? with
    | none => none
    | some δ =>
      let ⟨α,w⟩ := input env A δ
      let entry ← prepare (Γ := Γ) next B H F α δ x.decls
      return .scalar entry.decls (.call entry.index #[.erased,.erased,entry.measure,entry.step,x.code])
        entry.result (x.grows.trans entry.grows) fun p fields keep => by
          obtain ⟨⟨layout⟩,⟨go,rules⟩,size,step⟩ := entry.valid p fields keep
          exact Fix.saturatedWith (A := A) (B := B) (us := [u,v]) layout (.ofFields fields) rfl rules rfl
            size step (x.data eq p fields (entry.grows.trans keep)) (w _)
  | _ => none

end Lean.Kernel.VM.Core.FixedPoint
