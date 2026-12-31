/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Closed
import all Lean.Kernel.VM.Spec

/-!
A loop stores its major premise in the newest slot. Check that the recursive
argument in the ι-rule repeats the application with only this slot changed.
Each recursive result gets its own slot in the minor premise.
-/

namespace Lean.Kernel.VM.Core.Loop
open Lean Refinement

variable {env : Decls} {e : Expr} {r : Eliminator env e}

structure Root (env : Decls) (e : Expr) where
  major : Expr
  body : Expr
  recursor : Eliminator env body
  slot : recursor.major = .bvar 0
  source : ∀ ρ : Locals, (ρ.bind major).read body = ρ.read e

def splitLast (es : List Expr) :
    Option {as : List Expr × Expr // es = as.1 ++ [as.2]} :=
  match es with
  | [] => none
  | [x] => some ⟨([],x),rfl⟩
  | x::y::xs => do
    let ⟨⟨ys,b⟩,eq⟩ ← splitLast (y::xs)
    return ⟨(x::ys,b),congrArg (x :: ·) eq⟩

def root {val : RecursorVal} {n : Name} (us : List Level)
    (lookup : env.find? n = some (.recInfo val)) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n us.length) (args.map ρ.read)) :
    Option (Root env e) := do
  let ⟨⟨front,major⟩,all⟩ ← splitLast args
  guard (front.length == val.getMajorIdx)
  let ⟨xs,agree⟩ ← weakenAll 1 front
  let body := (xs ++ [Expr.bvar 0]).foldl Expr.app (.const n us)
  let recursor ← eliminator (e := body) us.length lookup (xs ++ [Expr.bvar 0])
    (fun ρ => readApps ρ (.const n us) (xs ++ [Expr.bvar 0]))
  match eq : recursor.major with
  | .bvar 0 =>
    return ⟨major,body,recursor,eq,fun ρ => by
      change args = front ++ [major] at all
      unfold body
      rw [readApps,shape,all,List.map_append,List.map_append,agree]
      rfl⟩
  | _ => none

def replace (n i : Nat) (σ : Locals) : Locals :=
  (Cases.drop 1 (Cases.drop n σ)).push (σ.subst i) (σ.closed i)

def again (n i : Nat) (e : Expr) :
    Option (Inline.Translation (replace n i) 0 e 0) :=
  Inline.translate _ 0 (fun d j =>
    let k := if j = 0 then i else j+n
    some ⟨.bvar (d+k), fun σ => by
      simp only [Spec.read,Nat.add_zero,ite_eq_right (show ¬(d+k < d) by omega),Nat.add_sub_cancel_left]
      cases j with
      | zero => rfl
      | succ j => simp [replace,Cases.drop,Locals.push,Soundness.push,k,Nat.add_assoc]⟩) e 0

-- Every recursive call reads the original fields, including when a previous
-- call's result has already been pushed.
def bindChild (e : Expr) (n : Nat) (σ τ : Locals) (i : Nat) : Locals :=
  let γ := replace n i σ
  τ.push (γ.read e) (γ.read_closed e)

structure Children (e app : Expr) (n : Nat) where
  indices : List Nat
  body : Expr
  bound : ∀ i ∈ indices, i < n
  exact : ∀ σ, (indices.foldl (bindChild e n σ) σ).read body = σ.read app

def collect (r : Eliminator env e) (row : Row) (rule : RecursorRule) (app : Expr) :
    Option (Children e app (Cases.count row.fields)) := do
  let n := Cases.count row.fields
  if !recursive env r.recursor rule app then
    return ⟨[],app,by simp,fun _ => rfl⟩
  match (dependent := true) app with
  | .app fn call =>
    let .app _ (.bvar j) := call | none
    if hj : j < n then
      let repeated ← again n j e
      if h : Lean.Kernel.VM.Closed.same call repeated.expr then
        let xs ← if r.recursor.getMajorInduct == ``List && r.nested row fn then
          some (⟨[],fn,by simp,fun _ => rfl⟩ : Children e fn n)
          else collect r row rule fn
        let f ← Cases.weaken xs.body 1
        return ⟨xs.indices ++ [j],.app f.expr (.bvar 0),by
          intro i mem
          rcases List.mem_append.mp mem with prev | last
          · exact xs.bound _ prev
          · simpa only [List.mem_singleton.mp last] using hj,by
          intro σ
          let τ := xs.indices.foldl (bindChild e n σ) σ
          have eq : (bindChild e n σ τ j).read f.expr = τ.read xs.body := f.valid _
          rw [List.foldl_append]
          change Spec.Term.app ((bindChild e n σ τ j).read f.expr) ((replace n j σ).read e) =
            .app (σ.read fn) (σ.read call)
          rw [eq,show τ.read xs.body = σ.read fn from xs.exact σ]
          exact congrArg _ ((Lean.Kernel.VM.Closed.same_agree h 0 σ.subst).trans (repeated.valid σ)).symm⟩
      else none
    else none
  | _ => none

structure Step (r : Eliminator env e) (row : Row) where
  indices : List Nat
  body : Expr
  bound : ∀ i ∈ indices, i < Cases.count row.fields
  source : ∀ (ρ σ : Locals) {v fs},
    Returns (context env) (ρ.read r.major) [] v →
    Spec.unpack r.inductiveVal v = some (row.name,fs) →
    Cases.drop (Cases.count row.fields) σ = ρ →
    (List.range (Cases.count row.fields)).reverse.map σ.subst = fs →
    Reduces (context env) (ρ.read e)
      ((indices.foldl (bindChild e (Cases.count row.fields) σ) σ).read body)

def step (r : Eliminator env e) (row : Row) : Option (Step r row) := do
  let ⟨rule,app,red⟩ ← r.raw row
  let xs ← collect r row rule app
  guard (!xs.indices.isEmpty)
  return ⟨xs.indices,xs.body,xs.bound,fun ρ σ {_ _} ret view shift values => by
    rw [xs.exact]
    exact red ρ σ ret view shift values⟩

end Lean.Kernel.VM.Core.Loop
