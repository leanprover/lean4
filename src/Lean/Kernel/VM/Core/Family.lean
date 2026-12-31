/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Unavailable
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Spec

import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Core.LoopProofs
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement.Closure

import all Lean.Kernel.VM.Core.TreeJump
import all Lean.Kernel.VM.Core.HistoryProofs
import all Lean.Kernel.VM.Core.AccumulatorRun
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.TreeRules
import all Lean.Kernel.VM.Refinement.TreeValue
import all Lean.Kernel.VM.Symbolic

import all Lean.Kernel.VM.Core.TreeRun
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Definition

import all Lean.Kernel.VM.Refinement.Family
import all Lean.Kernel.VM.Core.FamilySource
import all Lean.Kernel.VM.Core.FamilyPath
import all Lean.Kernel.VM.Core.FamilyRun
import all Lean.Kernel.VM.Core.TreeArm

/-! Emit a branch table and a delayed recursive call for each recursive constructor. -/

namespace Lean.Kernel.VM.Core.Tree.Linear
open Lean Refinement Derive
variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}
  {rows : FamilyRows} {ps : FieldTypes}
  {out : MethodResult} {f : Expr}

abbrev Cert := Program → Nat → Nat → Name → List (Option Nat) → Code → Prop

structure Table (env : Decls) (cert : Cert)
    (start : Nat) (rest : FamilyRows) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  arms : Nat → List Code
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    ∀ id, ∀ {i name row}, rest[i]? = some (name,row) →
      ∃ b, (arms id)[i]? = some b ∧ cert p id (start+i) name row b

structure Alternative (env : Decls) (cert : Cert)
    (tag : Nat) (name : Name) (row : List (Option Nat)) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Nat → Code
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    ∀ id, cert p id tag name row (code id)

def alternative (next : Lower env) (f : Expr) (q : Wide.Plan) (go : Pattern)
    (rows : FamilyRows) (ps : FieldTypes) (out : MethodResult) (stop : Code)
    (test : {emit : Nat → Code // emit = Wide.probe q rows})
    (uniform : Bool) (tag : Nat) (name : Name) (row : List (Option Nat)) (ds : DeclBuffer env) :
    Option (Alternative env (fun p => Wide.Compiled env p Γ f q go rows ps out stop) tag name row ds) := do
  let ⟨ts,layout⟩ ← evidence (Family.fields (.family rows ps) ps row)
  if eq : Cases.count ts = row.length then
    let ⟨hist,j,minor,rule⟩ ← Wide.check (context env) f q go name row (Cases.count ts)
    if let some x := arm (Γ := Γ) next f name tag ts (Wide.history out row uniform) q minor ds then
      if let some ⟨widen⟩ := adapt x.ty out then
        return ⟨x.decls,fun id => .letE (Wide.init test.val Γ id stop row) x.code,x.grows,by
          intro p view keep id
          refine ⟨ts,hist,j,layout,eq,rule,.inr ⟨x.code,uniform,by rw [test.property],?_⟩⟩
          intro vs σ limit slots d s valid live
          have r := x.valid p view keep vs σ limit slots d s valid live
          exact ⟨widen _ _ _ _ r.1,r.2⟩⟩
    -- The minor may be unsupported even though its history is usable.
    return ⟨ds,fun _ => stop,.refl,fun _ _ _ _ => ⟨ts,hist,j,layout,eq,rule,.inl rfl⟩⟩
  else none

def table {cert : Cert}
    (compile : ∀ i n row ds, Option (Alternative env cert i n row ds)) :
    (start : Nat) → (rest : FamilyRows) → (ds : DeclBuffer env) →
      Option (Table env cert start rest ds)
  | _, [], ds => some ⟨ds,fun _ => [],.refl,by simp⟩
  | start, (name,row) :: rest, ds => do
    let x ← compile start name row ds
    let tail ← table compile (start+1) rest x.decls
    return ⟨tail.decls,fun id => x.code id :: tail.arms id,
      x.grows.trans tail.grows,by
        intro p view keep id i ctor fields get
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at get
          obtain ⟨rfl,rfl⟩ := get
          exact ⟨_,rfl,x.valid p view (tail.grows.trans keep) id⟩
        | succ i =>
          rw [show start+(i+1) = start+1+i by omega]
          exact tail.valid p view keep id (i := i) get⟩

structure Entry (env : Decls) (Γ : List Slot) (f : Expr)
    (q : Wide.Plan) (rows : FamilyRows) (ps : FieldTypes)
    (out : MethodResult) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  go : Pattern
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    ∀ {xs ρ}, EnoughBytes (contextAt env p) → Slots (contextAt env p) p Γ xs ρ →
    ∀ (z : Wide.Inputs q), z.args = q.parameters.map ρ.read → z.minor = ρ.read f →
    ∀ {i t x}, q.ValidIndices i → Soundness.Closed t →
      FamilyValue (contextAt env p) rows (ps.reps (contextAt env p)) x t →
        Ready env p xs x out code (z.invoke i t)

-- Only constructors with children can support a further projection.
def uniformArity (rows : FamilyRows) : Bool := Id.run do
  let mut arity := 0
  for (_,row) in rows do
    let n := row.count none
    if n > 0 then
      if arity != 0 && n != arity then return false
      arity := n
  return true

def build (next : Lower env) (f : Expr) (q : Wide.Plan)
    (rows : FamilyRows) (ps : FieldTypes) (out : MethodResult) (ds : DeclBuffer env) :
    Option (Entry env Γ f q rows ps out ds) := do
  let ⟨go,root⟩ ← Wide.root (context env) q
  let ⟨.ctorInfo info,lookup⟩ ← evidence (env.find? ``PProd.mk) | none
  if pair : info.induct = ``PProd then
    let r := ds.intern (.unknown q.recursor) ⟨q.recursor,0,0,0,.unknown,false⟩ rfl
    let stop := Code.call r.id #[]
    let test := Wide.probe q rows
    let ts ← table (alternative (Γ := Γ) next f q go rows ps out stop ⟨test,rfl⟩ (uniformArity rows))
      0 rows r.table
    let id := ts.decls.size
    let code := Wide.body q Γ rows (ts.arms id)
    let head : Decl := ⟨q.recursor,Γ.length+1,0,0,.body code,false⟩
    let seek : Decl := ⟨q.recursor,Γ.length+2,0,0,.body (Wide.search q Γ rows id stop),false⟩
    return ⟨(ts.decls.push head).push seek,code,go,
      ((r.grows.trans ts.grows).trans (.push _)).trans (.push _),by
        intro p view keep xs ρ limit slots z args minor idx t x ci ct item
        have first := (Extends.push _).trans keep
        have tail := (Extends.push _).trans first
        obtain ⟨bound,index⟩ := first.last
        obtain ⟨bound',index'⟩ := keep.last
        have pushed : (ts.decls.push head).size = ts.decls.size + 1 := by
          rw [← DeclBuffer.size_eq, DeclBuffer.toArray_push, Array.size_push, DeclBuffer.size_eq]
        rw [pushed] at bound' index'
        obtain ⟨lt,atStop⟩ := r.atIndex (ts.grows.trans tail)
        refine Wide.run (id := id) (stop := stop) view limit slots
          ⟨⟨bound,by rw [index],by rw [index]⟩,bound',by rw [index'],by rw [index'],
            Unavailable.unknown (p := p) (i := r.id) ⟨lt,by rw [atStop]⟩ (by rw [atStop]),
            info,lookup,pair⟩ z args minor root ?_ ci ct item
        intro i name row get
        simpa only [Nat.zero_add] using ts.valid p view tail id get⟩
  else none

def emit (next : Lower env) (ind name : Name) (levels : List Level) (numLevels : Nat)
    (params idx : List Expr) (m n f : Expr) (rows : FamilyRows) (ps : FieldTypes)
    (source : ∀ ρ : Locals, ρ.read e = .app (.app (apps (.app
      (apps (.const name levels.length) (params.map ρ.read))
      (ρ.read m)) (idx.map ρ.read)) (ρ.read n)) (ρ.read f))
    (x : Output env Γ n ds) {src : ScalarType} (hx : x.data? = some src) :
    Option (Output env Γ e ds) := do
  let ⟨input,_,w⟩ ← Widen.common (.family rows ps) src
  if eq : input = .family rows ps then
    have cast : Widen src (.family rows ps) := eq ▸ w
    let motive ← idx.foldlM (fun b _ => match b with
      | .lam _ _ body _ => some body
      | _ => none) m
    let .lam _ dom ty _ := motive | none
    -- Reuse the major's payload layout when the result has exactly the same type.
    let out ← if ty == dom.liftLooseBVars 0 1 then pure (.data (.family rows ps))
      else familySignature? env (List.replicate (idx.length+1) .ignored ++ Γ) ty (!idx.isEmpty)
    let q : Wide.Plan := ⟨name,levels.length,ind,numLevels,params,idx.length⟩
    let entry ← build (Γ := Γ) next f q rows ps out x.decls
    return ⟨entry.decls,.letE x.code entry.code,out,x.grows.trans entry.grows,
      fun p view keep => by
        refine ⟨by cases out <;> rfl,?_⟩
        intro xs ρ limit slots d s valid
        rw [slotRep]
        cases d
        · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
        rename_i d
        rw [eval_letE,source]
        apply Realizes.tick
        have major := cast.code (x.data hx p view (entry.grows.trans keep))
        refine Realizes.bind (major.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
        intro v u value
        let z : Wide.Inputs q := ⟨params.map ρ.read,ρ.read m,ρ.read f,
          List.length_map _,by
            intro u mem
            obtain ⟨arg,_,rfl⟩ := List.mem_map.mp mem
            exact ρ.read_closed arg,ρ.read_closed m,ρ.read_closed f⟩
        have indices : q.ValidIndices (idx.map ρ.read) := by
          refine ⟨List.length_map _,?_⟩
          intro a mem
          obtain ⟨arg,_,rfl⟩ := List.mem_map.mp mem
          exact ρ.read_closed arg
        exact entry.valid p view keep limit slots z rfl rfl indices (ρ.read_closed n) value.1 d u value.2⟩
  else none

end Lean.Kernel.VM.Core.Tree.Linear
