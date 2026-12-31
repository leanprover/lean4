/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Enter a minor premise under the constructor fields when the ι-rule applies
it to these fields in order. Other minor premises need no substitution. -/

namespace Lean.Kernel.VM.Core.DirectMinor
open Refinement
open Soundness (Closed)

def peel (n : Nat) (e : @& Expr) : Option Expr :=
  match n, e with
  | 0, e => some e
  | n+1, .lam _ _ body _ => peel n body
  | _, _ => none

theorem peelBeta {xs : List Expr} {f b : Expr}
    (h : DirectMinor.peel xs.length f = some b) (ρ base : Locals) :
    Beta base f (xs.map ρ.read) ((Batch.bindings ρ base xs.reverse).read b) := by
  induction xs generalizing f base with
  | nil =>
    simp [DirectMinor.peel] at h
    subst f
    exact .nil
  | cons x xs ih =>
    cases f <;> try cases h
    have eq : ∀ ys, Batch.bindings ρ base (ys ++ [x]) =
        Batch.bindings ρ (base.push (ρ.read x) (ρ.read_closed x)) ys := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih => simp only [List.cons_append,Batch.bindings,ih]
    rw [List.reverse_cons,eq]
    exact .cons (ρ.read_closed _) (ih h _)

theorem locals_ext {a b : Locals} (h : ∀ i, a.subst i = b.subst i) : a = b := by
  cases a; cases b; cases funext h; rfl

theorem peel_ok {n : Nat} {e y : Expr} (h : peel n e = some y) (σ : Locals) :
    Beta (Cases.drop n σ) e ((List.range n).reverse.map σ.subst) (σ.read y) := by
  induction n generalizing e with
  | zero =>
    simp [peel] at h
    subst e
    exact .nil
  | succ n ih =>
    cases e <;> try cases h
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    refine .cons (σ.closed n) ?_
    have equal : (Cases.drop (n+1) σ).push (σ.subst n) (σ.closed n) = Cases.drop n σ := by
      apply locals_ext
      intro i
      cases i with
      | zero => simp [Cases.drop, Locals.push, Soundness.push]
      | succ i => simp only [Cases.drop,Locals.push,Soundness.push]; congr 1; omega
    rw [equal]
    exact ih h

def matchFields (d : Nat) (k : Nat) (e : Expr) :
    Option {i // ∀ ρ : Locals, ρ.read e =
      apps (ρ.subst i) ((List.range' d k).reverse.map ρ.subst)} := do
  match (dependent := true) k,e with
  | 0, .bvar i => return ⟨i,fun _ => rfl⟩
  | k+1, .app f (.bvar i) =>
    if h : i = d then
      let ⟨q,ok⟩ ← matchFields (d+1) k f
      return ⟨q,fun ρ => by
        change Spec.Term.app (ρ.read f) (ρ.subst i) = _
        rw [ok ρ,h,List.range'_succ,List.reverse_cons,List.map_append]
        unfold apps
        rw [List.foldl_append]
        rfl⟩
    else none
  | _,_ => none

def minor (n : Nat) (e : Expr) (args : List Expr := []) :
    Option {q : Nat × List Expr // ∀ γ : Locals, apps (γ.read e) (args.map γ.read) =
      apps (apps (γ.subst q.1) ((List.range' 0 n).reverse.map γ.subst)) (q.2.map γ.read)} := do
  if let some ⟨i,h⟩ := matchFields 0 n e then
    return ⟨(i,args),fun γ => by rw [h]⟩
  match (dependent := true) e with
  | .app f x => minor n f (x :: args)
  | _ => none

def vector (xs : List Spec.Term) (cl : ∀ t ∈ xs, Closed t) (base : Locals := Locals.empty) :
    Locals where
  subst i := xs[i]?.getD (base.subst (i-xs.length))
  closed i := by
    match h : xs[i]? with
    | some t => exact cl t (List.mem_of_getElem? h)
    | none => exact base.closed _

theorem drop_vector (xs : List Spec.Term) (cl : ∀ t ∈ xs, Closed t) (base : Locals) :
    Cases.drop xs.length (vector xs cl base) = base := by
  apply locals_ext
  intro i
  simp [Cases.drop,vector]

theorem realize {n : Nat} {e y : Expr} (h : peel n e = some y)
    (xs : List Spec.Term) (cl : ∀ t ∈ xs, Closed t) (len : xs.length = n)
    (base : Locals := Locals.empty) :
    Beta base e xs.reverse ((vector xs cl base).read y) := by
  subst n
  let σ := vector xs cl base
  have entries : (List.range xs.length).map σ.subst = xs := by
    apply List.ext_getElem (by simp)
    intro i hi h
    simp [List.getElem_map, List.getElem_range, σ, vector, List.getElem?_eq_getElem h]
  have ok := peel_ok h σ
  rw [show Cases.drop xs.length σ = base from drop_vector xs cl base,List.map_reverse,entries] at ok
  exact ok

theorem fields_get (σ : Locals) (n : Nat) (front : List Spec.Term)
    (cl : ∀ t ∈ (List.range n).map σ.subst ++ front, Closed t) :
    (List.range' 0 n).reverse.map (vector ((List.range n).map σ.subst ++ front) cl).subst =
      (List.range n).reverse.map σ.subst := by
  simp only [← List.range_eq_range']
  apply List.map_congr_left
  intro i hi
  simp at hi
  simp [vector,List.getElem?_append_left (show i < ((List.range n).map σ.subst).length by simpa using hi),
    List.getElem?_eq_getElem (show i < ((List.range n).map σ.subst).length by simpa using hi)]

theorem entriesClosed (front : List Expr) (n : Nat) (ρ σ : Locals) :
    ∀ t ∈ (List.range n).map σ.subst ++ front.reverse.map ρ.read, Closed t := by
  intro t ht
  rcases List.mem_append.mp ht with left | right
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp left
    exact σ.closed j
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp right
    exact ρ.read_closed x

def scope (front : List Expr) (n : Nat) (σ : Locals) : Locals :=
  vector _ (entriesClosed front n (Cases.drop n σ) σ)

-- Drop unused induction hypotheses while shifting the remaining references.
def discard (γ : Locals → Locals) (args : List Expr) (e : Expr) :
    Option {b // ∀ {c : Refinement.Context} (σ : Locals),
      Reduces c (apps (σ.read e) (args.map (γ σ).read)) (σ.read b)} := do
  if zero : args = [] then
    return ⟨e,fun σ => by subst args; exact .refl⟩
  let ⟨body,h⟩ ← evidence (peel args.length e)
  let xs := fun σ => (args.map (γ σ).read).reverse
  have length (σ : Locals) : (xs σ).length = args.length := by simp [xs]
  have cl (σ : Locals) : ∀ t ∈ xs σ, Closed t := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact (γ σ).read_closed z
  let out ← Inline.translate (fun σ => vector (xs σ) (cl σ) σ) 0 (fun d i =>
    if le : args.length ≤ i then
      some ⟨.bvar (d+(i-args.length)),fun σ => by
        have atEnd : (xs σ)[i]? = none := List.getElem?_eq_none (by simpa [length] using le)
        simp [Spec.read,show ¬d+(i-args.length)<d by omega,vector,atEnd,length]⟩
    else none) body 0
  return ⟨out.expr,by
    intro c σ
    have eq : σ.read out.expr = (vector (xs σ) (cl σ) σ).read body := out.valid σ
    rw [eq]
    have red := Reduces.betaMany (c := c) (realize h (xs σ) (cl σ) (length σ) σ)
    simpa only [xs,List.reverse_reverse] using red⟩

theorem selected {n i : Nat} {e y m : Expr} {c : Refinement.Context} {front : List Expr}
    (h : peel (front.length + n) e = some y)
    {extra : List Expr}
    (raw : ∀ γ : Locals, γ.read y =
      apps (apps (γ.subst i) ((List.range' 0 n).reverse.map γ.subst)) (extra.map γ.read))
    (ix : n ≤ i) (hit : front.reverse[i-n]? = some m) (ρ σ : Locals) (shift : Cases.drop n σ = ρ) :
    Reduces c (apps (Spec.term e) (front.map ρ.read ++ (List.range n).reverse.map σ.subst))
      (apps (apps (ρ.read m) ((List.range n).reverse.map σ.subst)) (extra.map (scope front n σ).read)) := by
  let entries := (List.range n).map σ.subst ++ front.reverse.map ρ.read
  have cl := entriesClosed front n ρ σ
  have len : entries.length = front.length + n := by simp [entries,Nat.add_comm]
  have which : (vector entries cl).subst i = ρ.read m := by
    have le : ((List.range n).map σ.subst).length ≤ i := by simpa
    simp [vector,entries,List.getElem?_append_right le,List.getElem?_map,hit,-List.map_reverse]
  have args : entries.reverse = front.map ρ.read ++ (List.range n).reverse.map σ.subst := by
    simp [entries]
  have result := Reduces.betaMany (c := c) (realize h entries cl len)
  rw [args,raw,which,fields_get] at result
  subst ρ
  exact result

-- A generated catch-all branch often passes a different proof to the same
-- continuation in each row. Expose its body before compiling the table.
def applyMinor (f : Expr) (args : List Expr) :
    Option (Expansion fun ρ => apps (ρ.read f) (args.map ρ.read)) :=
  match f,args with
  | .lam _ _ (.app (.bvar 0) (.const n us)) _, [x] => do
    let r ← beta x [.const n us]
    return ⟨r.expr,fun ρ => (Reduces.beta (ρ.read_closed x)).trans (r.valid ρ)⟩
  | f,args => beta f args

-- Most rules only pass the constructor fields to the selected minor.
def finish (front : List Expr) (n : Nat) (more after : List Expr) (z : Expr) :
    Option {y // ∀ {c : Refinement.Context} (σ : Locals), Reduces c
      (apps (apps (σ.read z) (more.map (scope front n σ).read)) (after.map (Cases.drop n σ).read))
      (σ.read y)} := do
  if empty : more = [] ∧ after = [] then
    if !z.isApp || !z.getAppFn.isLambda then
      return ⟨z,fun σ => by rw [empty.1,empty.2]; exact .refl⟩
  let ⟨b,dropped⟩ ← discard (scope front n) more z
  let ⟨extra,hl⟩ ← weakenAll n after
  let ⟨fn,args,applied⟩ := site b extra
  let step ← applyMinor fn args
  return ⟨step.expr,fun σ => by
    refine ((dropped σ).applyMany _).trans ?_
    rw [← hl σ,applied σ]
    exact step.valid σ⟩

def branchOf {env : Decls} {e : Expr} (r : @& Eliminator env e)
    (row : @& Row) (front : @& {xs : Array Expr // xs = r.before.reverse.toArray})
    (rule : @& RecursorRule) (h : r.recursor.rules.find? (·.ctor == row.name) = some rule) :
    Option {b // Source r row b} := do
  let n := Cases.count row.fields
  if len : rule.nfields = n then
    let ⟨y,eq⟩ ← evidence (peel (front.val.size+n) rule.rhs)
    let ⟨(i,more),raw⟩ ← minor n y
    if ix : n ≤ i then
      let ⟨m,hit⟩ ← evidence (front.val[i-n]?)
      let ⟨z,hb⟩ ← evidence (peel n m)
      let ⟨out,done⟩ ← finish r.before n more r.after z
      return ⟨out,by
        intro ρ σ v fs ret view shift values
        simp only [front.property, List.size_toArray, List.length_reverse, List.getElem?_toArray] at eq hit
        have first := selected (c := context env) (extra := more) eq raw ix hit ρ σ shift
        have second := Reduces.betaMany (c := context env) (peel_ok hb σ)
        rw [show Cases.drop n σ = ρ from shift] at second
        have initial := (first.trans (second.applyMany _)).applyMany (r.after.map ρ.read)
        have last := done (c := context env) σ
        rw [show Cases.drop n σ = ρ from shift] at last
        subst fs
        apply (r.reduce ρ ret view h ?_).trans
        rw [apps,List.foldl_append]
        exact initial.trans last
        simpa [n] using len⟩
    else none
  else none

def branch {env : Decls} {e : Expr} (r : @& Eliminator env e) (row : @& Row)
    (front : @& {xs : Array Expr // xs = r.before.reverse.toArray}) :
    Option {b // Source r row b} :=
  go r.recursor.rules rfl
where
  go (rules : @& List RecursorRule)
      (eq : r.recursor.rules.find? (·.ctor == row.name) = rules.find? (·.ctor == row.name)) :
      Option {b // Source r row b} :=
    match rules with
    | [] => none
    | x :: xs =>
      if hit : x.ctor == row.name then branchOf r row front x (by simpa [List.find?,hit] using eq)
      else go xs (by simpa [List.find?,hit] using eq)

end Lean.Kernel.VM.Core.DirectMinor
