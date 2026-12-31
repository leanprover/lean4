/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Expr
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Spec

/-!
Select the ι-rule in the environment. The rule receives the parameters,
motives, minor premises and constructor fields. The fields occupy fresh
slots, so the other arguments must move under these binders.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

structure Row where
  name : Name
  tag : Nat
  fields : FieldTypes

structure Eliminator (env : Decls) (e : Expr) where
  recursor : RecursorVal
  inductiveVal : InductiveVal
  names : Array Name
  names_eq : names = inductiveVal.ctors.toArray
  major : Expr
  front : Array Expr
  after : List Expr
  reduce : ∀ (ρ : Locals) {value ctor fields rule},
    Returns (context env) (ρ.read major) [] value →
    Spec.unpack inductiveVal value = some (ctor,fields) →
    recursor.rules.find? (·.ctor == ctor) = some rule →
    rule.nfields = fields.length →
    Reduces (context env) (ρ.read e)
      (apps (Spec.term rule.rhs) (front.toList.reverse.map ρ.read ++ fields ++ after.map ρ.read))

variable {env : Decls} {e : Expr}

def Eliminator.before (r : Eliminator env e) : List Expr := r.front.toList.reverse

def Eliminator.prefix (r : Eliminator env e) : {xs : Array Expr // xs = r.before.reverse.toArray} :=
  ⟨r.front,by simp [before]⟩

def Eliminator.motive? (r : Eliminator env e) : Option Expr :=
  if r.recursor.numParams < r.front.size then r.front[r.front.size-1-r.recursor.numParams]?
  else none

@[inline] def evidence (a : Option α) : Option {x // a = some x} :=
  match a with
  | none => none
  | some v => some ⟨v,rfl⟩

def makeEliminator {r : RecursorVal} {n : Name} (k : Nat)
    (lookup : env.find? n = some (.recInfo r)) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n k) (args.map ρ.read))
    (major : Expr) (before : Array Expr) (after : List Expr)
    (hm : args[r.getMajorIdx]? = some major)
    (front : args.take r.getFirstIndexIdx = before.toList.reverse)
    (back : args.drop (r.getMajorIdx+1) = after) :
    Option (Eliminator env e) := do
  let ⟨.inductInfo ind,h⟩ ← evidence (env.find? r.getMajorInduct) | none
  let ⟨.sort u,hu⟩ ← evidence (some ind.type.getForallBody) | none
  if ok : (Spec.primitive? env 134217728 n k).isNone ∧
        r.levelParams.length = k ∧ Spec.canReduceRec r ind u then
    return ⟨r, ind, ind.ctors.toArray, rfl, major, before, after, by
      intro ρ v ctor fields rule ret view found len
      rw [shape,← front,← back,List.map_take,List.map_drop]
      exact Reduces.recursor (Option.isNone_iff_eq_none.mp ok.1) lookup ok.2.1
        (by simp [List.getElem?_map,hm]) h (Option.some.inj hu) ok.2.2 ret view found len⟩
  else none

def eliminator {r : RecursorVal} {n : Name} (k : Nat)
    (lookup : env.find? n = some (.recInfo r)) (args : List Expr)
    (shape : ∀ ρ : Locals, ρ.read e = apps (.const n k) (args.map ρ.read)) :
    Option (Eliminator env e) := do
  let ⟨major, hm⟩ ← evidence (args[r.getMajorIdx]?)
  makeEliminator k lookup args shape major (args.take r.getFirstIndexIdx).toArray.reverse
    (args.drop (r.getMajorIdx+1)) hm (by simp) rfl

theorem readRev (ρ : Locals) (e : Expr) (xs : Array Expr) :
    apps (ρ.read e) (xs.toList.reverse.map ρ.read) =
      apps (ρ.read e.getAppFn) ((e.getAppRevArgsAux xs).toList.reverse.map ρ.read) := by
  induction e generalizing xs with
  | app f x ih =>
    rw [Expr.getAppFn,Expr.getAppRevArgsAux,← ih]
    simp only [Array.toList_push,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    rfl
  | _ => rfl

-- Cases wrappers commonly leave the major premise last. Keep this final
-- application separate so the argument spine already is the minor prefix.
def recursorSite (env : Decls) (e : Expr) : Option (Eliminator env e) :=
  match e with
  | .app fn x => do
    let ⟨.const name us,hit⟩ ← evidence (some fn.getAppFn) | none
    let ⟨.recInfo r,lookup⟩ ← evidence (env.find? name) | none
    let spine := fn.getAppRevArgsAux (.emptyWithCapacity r.getMajorIdx)
    let args := spine.toList.reverse
    have shape : ∀ ρ : Locals,
        ρ.read (.app fn x) = apps (.const name us.length) ((args ++ [x]).map ρ.read) := by
      intro ρ
      have h := readRev ρ fn (.emptyWithCapacity r.getMajorIdx)
      rw [Option.some.inj hit] at h
      change Spec.Term.app (ρ.read fn) (ρ.read x) = _
      rw [List.map_append, apps, List.foldl_append]
      exact congrArg (fun t => Spec.Term.app t (ρ.read x)) h
    have len : args.length = spine.size := by simp [args]
    if ok : r.getMajorIdx = spine.size ∧ r.getFirstIndexIdx = spine.size then
      makeEliminator us.length lookup (args ++ [x]) shape x spine []
        (by rw [ok.1,← len]; simp) (by rw [ok.2,← len]; simp [args]) (by rw [ok.1,← len]; simp)
    else eliminator us.length lookup (spine.reverse.toList ++ [x]) (by simpa [args] using shape)
  | _ => none

def weakenAll (n : Nat) (args : List Expr) :
    Option {xs : List Expr // ∀ ρ : Locals, xs.map ρ.read = args.map (Cases.drop n ρ).read} :=
  match args with
  | [] => some ⟨[],fun _ => rfl⟩
  | a::args => do
    let x ← Cases.weaken a n
    let ⟨xs,rest⟩ ← weakenAll n args
    return ⟨x.expr::xs,fun ρ => by
      have eq : ρ.read x.expr = (Cases.drop n ρ).read a := x.valid ρ
      simp only [List.map_cons,eq,rest]⟩

-- Unused induction hypotheses disappear when we apply the minor premise.
-- A surviving induction hypothesis requires a call to a compiled loop.
-- Only the selected rule can introduce recursive calls. Its binder
-- types contain a copy of every minor premise type.
-- The rule's recursive constants keep their universe parameters during β.
-- An unrelated elimination (e.g. Nat.below in a projection's type) may
-- refer to the same recursor at a different universe.
def recursive (env : Decls) (r : RecursorVal) (rule : RecursorRule) (e : Expr) : Bool :=
  (e.find? fun
    | f@(.const n _) =>
      match env.find? n with
      | some (.recInfo other) =>
        other.all == r.all && (rule.rhs.getLambdaBody.find? (· == f)).isSome
      | _ => false
    | _ => false).isSome

-- Substitute only variables and literals. Leave surviving recursive calls
-- to the loop compiler.
def Eliminator.iota (r : Eliminator env e) :
    Option {b : Expr // ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read b)} := do
  let ⟨.const n us,args,source⟩ := site r.major [] | none
  let ⟨.ctorInfo info,lookup⟩ ← evidence (env.find? n) | none
  let fields := args.drop info.numParams
  guard (fields.all fun x => x.isBVar || x.isLit)
  let ⟨rule,h⟩ ← evidence (r.recursor.rules.find? (·.ctor == n))
  if ok : (Spec.primitive? env 134217728 n us.length).isNone ∧
      info.levelParams.length = us.length ∧ info.numParams ≤ args.length ∧
      info.numFields = fields.length ∧ rule.nfields = fields.length then
    let app ← instantiate rule.rhs (r.before ++ fields ++ r.after)
    let ⟨fn,operands,body⟩ := site app.expr []
    let step ← beta fn operands
    guard (!recursive env r.recursor rule step.expr)
    return ⟨step.expr,by
      intro ρ
      obtain ⟨prim,arity,bound,num,len⟩ := ok
      have ret : Returns (context env) (ρ.read r.major) [] (.ctor n (fields.map ρ.read)) := by
        have shape : ρ.read r.major = apps (.const n us.length) (args.map ρ.read) := source ρ
        rw [shape]
        have val := Returns.ctor (c := context env) (params := (args.take info.numParams).map ρ.read)
          (fields := fields.map ρ.read) (Option.isNone_iff_eq_none.mp prim) lookup arity
          (by simp [Nat.min_eq_left bound]) (by simp [num])
        rwa [← List.map_append,
          show args.take info.numParams ++ fields = args from List.take_append_drop ..] at val
      have red := app.valid (c := context env) ρ
      rw [List.map_append,List.map_append] at red
      have b : ρ.read app.expr = apps (ρ.read fn) (operands.map ρ.read) := body ρ
      rw [b] at red
      exact (r.reduce ρ ret rfl h (by simpa using len)).trans (red.trans (step.valid ρ))⟩
  else none

def Source (r : Eliminator env e) (row : Row) (b : Expr)
    (target : Expr := e) (subject : Expr := r.major) :=
    ∀ (ρ σ : Locals) {v fs},
      Returns (context env) (ρ.read subject) [] v →
      Spec.unpack r.inductiveVal v = some (row.name,fs) →
      Cases.drop (Cases.count row.fields) σ = ρ →
      (List.range (Cases.count row.fields)).reverse.map σ.subst = fs →
      Reduces (context env) (ρ.read target) (σ.read b)

-- All constructors with the same field count enter the same number
-- of binders. Weaken the minor premises only once for that depth.
structure Shifted (r : Eliminator env e) (n : Nat) where
  front : List Expr
  extra : List Expr
  first : ∀ ρ : Locals, front.map ρ.read = r.before.map (Cases.drop n ρ).read
  last : ∀ ρ : Locals, extra.map ρ.read = r.after.map (Cases.drop n ρ).read

def Eliminator.shift (r : Eliminator env e) (n : Nat) : Option (Shifted r n) := do
  if h : n = 0 then return ⟨r.before,r.after,by subst n; intro; rfl,by subst n; intro; rfl⟩
  let ⟨front,first⟩ ← weakenAll n r.before
  let ⟨extra,last⟩ ← weakenAll n r.after
  return ⟨front,extra,first,last⟩

def Eliminator.raw (r : Eliminator env e) (row : Row)
    (args : Option (Shifted r (Cases.count row.fields)) := none) :
    Option (RecursorRule × {b // Source r row b}) := do
  let ⟨rule,h⟩ ← evidence (r.recursor.rules.find? (·.ctor == row.name))
  let n := Cases.count row.fields
  if len : rule.nfields = n then
    let ⟨front,extra,first,last⟩ ← args <|> r.shift n
    let fields := (List.range n).reverse.map Expr.bvar
    let app ← instantiate rule.rhs (front ++ fields ++ extra)
    return ⟨rule,app.expr,by
      intro ρ σ v fs ret view shift values
      have read : fields.map σ.read = fs := by
        simpa [fields,Function.comp_def,Locals.read,Spec.read,n] using values
      have red := app.valid (c := context env) σ
      rw [List.map_append,List.map_append,first,last,read] at red
      rw [shift] at red
      apply (r.reduce ρ ret view h ?_).trans red
      rw [← values]
      simpa using len⟩
  else none

-- A nested recursor can descend through a concrete constructor field or
-- the head of a list. A list tail uses the loop back edge instead.
def concreteRows : ScalarType → Bool
  | .record .. | .bottom => true
  | .choice a b => concreteRows a && concreteRows b
  | _ => false

def Eliminator.nested (r : Eliminator env e) (row : Row) (app : Expr) : Bool := Id.run do
  unless r.recursor.numMotives > 1 && r.after.isEmpty && app.getAppFn.isLambda do return false
  let n := Cases.count row.fields
  let xs := app.getAppArgs
  unless xs.size > n do return false
  for i in [:n] do
    unless xs[i]! == .bvar (n-1-i) do return false
  for x in xs[n...*] do
    let .app fn (.bvar j) := x | return false
    unless j < n do return false
    let some ty := row.fields.get? (n-1-j) | return false
    let .const name _ := fn.getAppFn | return false
    let some (.recInfo q) := env.find? name | return false
    unless q.all == r.recursor.all && q.getMajorIdx == fn.getAppNumArgs do return false
    if r.recursor.getMajorInduct == ``List then
      unless j == 1 && q.getMajorInduct != ``List && concreteRows ty do return false
    else if q.getMajorInduct == ``List then
      unless ty matches .emptyList _ | .list _ | .chunk _ do return false
    else
      unless concreteRows ty do return false
  return true

def Eliminator.branch (r : Eliminator env e) (row : Row) (descend := false)
    (args : Option (Shifted r (Cases.count row.fields)) := none) :
    Option {b // Source r row b} := do
  let ⟨rule,app,red⟩ ← r.raw row args
  let ⟨fn,args,source⟩ := site app []
  let step ← beta fn args
  if recursive env r.recursor rule step.expr then
    guard (descend && r.nested row app)
    return ⟨app,red⟩
  return ⟨step.expr,by
    intro ρ σ v fs ret view shift values
    have eq : σ.read app = apps (σ.read fn) (args.map σ.read) := source σ
    have raw := red ρ σ ret view shift values
    rw [eq] at raw
    exact raw.trans (step.valid σ)⟩

end Lean.Kernel.VM.Core
