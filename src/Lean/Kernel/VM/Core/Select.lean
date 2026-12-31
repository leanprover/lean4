/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude

import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Cases
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.DirectMinor
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.KnownCase
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Batch
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Unavailable

/-! Enter a sequence of definition bodies without substituting all their
arguments. Resolve the major premise and the selected arm in their scopes. -/

namespace Lean.Kernel.VM.Core.Select
open Lean Refinement

-- Substitution deferred until the first use of a variable.
inductive Scope : (Locals → Locals) → Type where
  | root : Scope id
  | lambdaFrame {xs : List Expr} (args : {vs : Array Expr // vs = xs.reverse.toArray}) :
      Scope (fun ρ => Batch.bindings ρ ρ xs.reverse)
  | frame {σ} (outer : Scope σ) {xs : List Expr} (args : {vs : Array Expr // vs = xs.reverse.toArray}) :
      Scope (fun ρ => Batch.bindings (σ ρ) .empty xs.reverse)

namespace Scope
variable {σ : Locals → Locals}

def extend (s : Scope σ) (xs : List Expr) :
    Scope (fun ρ => Batch.bindings (σ ρ) .empty xs.reverse) :=
  .frame s ⟨xs.toArray.reverse,List.reverse_toArray⟩

def lambdaArgs (xs : List Expr) : Scope (fun ρ => Batch.bindings ρ ρ xs.reverse) :=
  .lambdaFrame ⟨xs.toArray.reverse,List.reverse_toArray⟩

@[inline] def lookup {xs : List Expr} (args : {vs : Array Expr // vs = xs.reverse.toArray})
    {shift : Nat} (read : ∀ e, Option (Inline.Translation σ shift e 0)) (i : Nat) :
    Option (Inline.Replacement (fun ρ => Batch.bindings (σ ρ) .empty xs.reverse) shift 0 i) := do
  let ⟨a,hit⟩ ← evidence args.val[i]?
  let y ← read a
  return ⟨y.expr,fun ρ => by
    rw [Batch.bindingAt,show xs.reverse[i]? = some a from by simpa [args.property] using hit]
    exact y.valid ρ⟩

-- Combine substitution with lifting across the binders in inner scopes.
def resolveAt {σ : Locals → Locals} (s : Scope σ) (n : Nat) (e : Expr) (shift : Nat) :
    Option (Inline.Translation σ shift e n) :=
  match s with
  | .root =>
    if h : shift = 0 then some ⟨e,by subst shift; intro; rfl⟩
    else if h : n = 0 then h.symm ▸ Inline.lift e shift
    else Inline.translate id shift (fun d i =>
      some ⟨.bvar (d+shift+i), fun ρ => by
        simp [Spec.read,show ¬(d+shift+i < d+shift) by omega]⟩) e n
  | .lambdaFrame (xs := xs) args =>
    Inline.translate _ shift (fun d i => do
      let x ← Batch.substitute true xs.reverse args.val args.property (d+shift) i
      return ⟨x.expr,x.valid⟩) e n
  | .frame outer args =>
    match n, e with
    | 0, .bvar i => do
      let x ← lookup args (fun a => outer.resolveAt 0 a shift) i
      return ⟨x.expr, x.valid⟩
    | n, e =>
      Inline.translate _ shift (fun d i => do
        let x ← lookup args (fun a => outer.resolveAt 0 a (d+shift)) i
        return ⟨x.expr, fun ρ => by simpa using x.valid ρ⟩) e n

def resolve (s : Scope σ) (e : Expr) : Option (Inline.Translation σ 0 e 0) :=
  s.resolveAt 0 e 0

-- A motive is only used to predict the result layout. Each selected arm
-- still has to produce a certificate for that layout.
def hint {σ : Locals → Locals} (s : Scope σ) (e : Expr) : Option Expr :=
  match s with
  | .root => some e
  | .lambdaFrame args => some (e.instantiate args.val)
  | .frame outer args =>
    if e.looseBVarRange ≤ args.val.size then outer.hint (e.instantiate args.val)
    else none

-- A matcher often forwards its motive as fun x => motive (C x). If
-- the result is closed, no arguments or constructor terms are needed.
def result? {σ : Locals → Locals} (s : Scope σ) (e : @& Expr)
    (args after : Nat) (depth : Nat := 0) : Option Expr :=
  if args == 0 && after == 0 && !e.hasLooseBVars then some e else
  match e with
  | .lam _ _ body _ =>
    if args == 0 then none else result? s body (args-1) after (depth+1)
  | .forallE _ _ body _ =>
    if args != 0 || after == 0 then none else result? s body 0 (after-1) (depth+1)
  | .app f _ => result? s f (args+1) after depth
  | .bvar i =>
    if i < depth then none else
    match s with
    | .frame outer xs =>
      match xs.val[i-depth]? with
      | some x => result? outer x args after 0
      | none => none
    | _ => none
  | _ => none
termination_by (sizeOf s, sizeOf e)
decreasing_by all_goals simp_wf; simp +arith; omega

def get (s : Scope σ) (i : Nat) : Option (Inline.Replacement σ 0 0 i) :=
  match s with
  | .root => some ⟨.bvar i,fun _ => rfl⟩
  | .lambdaFrame (xs := xs) args => Batch.substitute true xs.reverse args.val args.property 0 i
  | .frame outer args => lookup args outer.resolve i

-- Preserve the n fields bound by the constructor and substitute only the outer slots.
def bind (σ : Locals → Locals) (n : Nat) (ρ : Locals) : Locals where
  subst i := if i < n then ρ.subst i else (σ (Cases.drop n ρ)).subst (i-n)
  closed i := by
    split
    · exact ρ.closed _
    · exact (σ (Cases.drop n ρ)).closed _

theorem push_drop (ρ : Locals) (n : Nat) :
    Soundness.push (Cases.drop (n+1) ρ).subst (ρ.subst n) = (Cases.drop n ρ).subst := by
  funext i
  cases i <;> simp [Soundness.push,Cases.drop,Nat.add_comm,Nat.add_left_comm]

-- Instantiate the protected binders in both readings with the same fields.
theorem under {x y : Expr} {ρ τ : Locals} {n : Nat}
    (same : ∀ i, i < n → ρ.subst i = τ.subst i)
    (read : Spec.read x n (Cases.drop n ρ).subst = Spec.read y n (Cases.drop n τ).subst) :
    ρ.read x = τ.read y := by
  induction n with
  | zero => exact read
  | succ n ih =>
    apply ih (fun i h => same i (by omega))
    have step := congrArg (fun t => Spec.subst t (ρ.subst n) n) read
    rw [Soundness.read_push _ _ (Cases.drop (n+1) ρ).closed, push_drop,
      same n (by omega), Soundness.read_push _ _ (Cases.drop (n+1) τ).closed, push_drop] at step
    exact step

theorem drop_bind (σ : Locals → Locals) (n : Nat) (ρ : Locals) :
    Cases.drop n (bind σ n ρ) = σ (Cases.drop n ρ) := by
  apply DirectMinor.locals_ext
  intro i
  simp [Cases.drop,bind,show ¬ i+n < n by omega]

-- Start under the n constructor fields so field-only subtrees can be reused.
def resolveUnder (s : Scope σ) (n : Nat) (b : Expr) :
    Option (Inline.Translation (Scope.bind σ n) 0 b 0) := do
  let y ← s.resolveAt n b 0
  return ⟨y.expr,fun ρ => by
    refine under (x := y.expr) (y := b) (ρ := ρ) (τ := bind σ n ρ) (n := n)
      (fun i h => by simp [bind,h]) ?_
    rw [drop_bind]
    exact y.valid (Cases.drop n ρ)⟩

theorem fields_bind (σ : Locals → Locals) (n : Nat) (ρ : Locals) :
    (List.range n).reverse.map (bind σ n ρ).subst = (List.range n).reverse.map ρ.subst := by
  apply List.map_congr_left
  intro i h
  have lt : i < n := by simpa using h
  simp [bind,lt]

theorem pushed_fields (ρ γ : Locals) (n : Nat) (xs : List Expr) :
    (List.range' xs.length n).reverse.map (Batch.bindings ρ γ xs.reverse).subst =
      (List.range n).reverse.map γ.subst := by
  rw [List.range'_eq_map_range,← List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Function.comp_apply,Batch.bindingAt]

theorem supplied (ρ γ : Locals) (xs : List Expr) :
    (List.range xs.length).reverse.map (Batch.bindings ρ γ xs.reverse).subst = xs.map ρ.read := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_map,List.length_reverse,List.length_range] at hi
  simp only [List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range]
  rw [Batch.bindingAt,List.getElem?_eq_getElem (by simp; omega)]
  simp [List.getElem_reverse,show xs.length - 1 - (xs.length - 1 - i) = i by omega]

-- An eta wrapper that forwards fields and trailing operands can be
-- removed only when those operands are supplied at the call site.
def forwarded (env : Decls) (σ : Locals → Locals) (n : Nat) (body : Expr)
    (tail : List Expr) : Option {j : Nat // ∀ γ : Locals, Reduces (context env)
      (apps ((bind σ n γ).read body) (tail.map (Cases.drop n γ).read))
      (apps (apps ((σ (Cases.drop n γ)).subst j) ((List.range n).reverse.map γ.subst))
        (tail.map (Cases.drop n γ).read))} := do
  let k := if tail.isEmpty then 0 else body.getNumHeadLambdas
  let xs := tail.take k
  let ⟨b,h⟩ ← evidence (DirectMinor.peel xs.length body)
  let ⟨j,raw⟩ ← DirectMinor.matchFields 0 (xs.length+n) b
  if le : xs.length+n ≤ j then
    return ⟨j-xs.length-n,fun γ => by
      let ρ := Cases.drop n γ
      have step := Reduces.betaMany (c := context env) (DirectMinor.peelBeta h ρ (bind σ n γ))
      have input : (Batch.bindings ρ (bind σ n γ) xs.reverse).subst j =
          (σ (Cases.drop n γ)).subst (j-xs.length-n) := by
        rw [Batch.bindingAt,List.getElem?_eq_none (by simp; omega)]
        simp [bind,show ¬ j-xs.length < n by omega]
      rw [raw,← List.range_eq_range',List.range_add,← List.range'_eq_map_range,List.reverse_append,List.map_append,
        pushed_fields,fields_bind,supplied,input] at step
      have app := step.applyMany ((tail.drop k).map ρ.read)
      unfold apps at app
      rw [← List.foldl_append,← List.foldl_append,List.append_assoc,← List.map_append,
        show xs ++ tail.drop k = tail from List.take_append_drop k tail,List.foldl_append] at app
      exact app⟩
  else none

-- Follow forwarded fields before substituting a caller's continuation.
-- A wrapper such as fun a b => k a b need not lift k across either binder.
def invoke {σ : Locals → Locals} (env : Decls) (s : Scope σ) (n i : Nat)
    (tail : List Expr) : Option {b : Expr // ∀ γ : Locals, Reduces (context env)
      (apps (apps ((σ (Cases.drop n γ)).subst i) ((List.range n).reverse.map γ.subst))
        (tail.map (Cases.drop n γ).read)) (apps (γ.read b) (tail.map (Cases.drop n γ).read))} :=
  match s with
  | .root | .lambdaFrame _ => none
  | .frame (σ := τ) outer (xs := xs) args => do
    let ⟨x,hit⟩ ← evidence args.val[i]?
    let some ⟨body,equal⟩ := evidence (DirectMinor.peel n x) | do
      let v ← outer.resolve x
      let ⟨b,h⟩ ← evidence (DirectMinor.peel n v.expr)
      return ⟨b,fun γ => by
        simp only [Batch.bindingAt,show xs.reverse[i]? = some x from by simpa [args.property] using hit]
        rw [← show (Cases.drop n γ).read v.expr = (τ (Cases.drop n γ)).read x from v.valid _]
        exact (Reduces.betaMany (DirectMinor.peel_ok h γ)).applyMany _⟩
    have applied : ∀ γ : Locals, Reduces (context env)
        (apps ((Batch.bindings (τ (Cases.drop n γ)) .empty xs.reverse).subst i)
          ((List.range n).reverse.map γ.subst)) ((bind τ n γ).read body) := by
      intro γ
      rw [Batch.bindingAt,show xs.reverse[i]? = some x from by simpa [args.property] using hit]
      have h := Reduces.betaMany (c := context env) (DirectMinor.peel_ok equal (bind τ n γ))
      rwa [drop_bind,fields_bind] at h
    if outer matches .frame .. then
      if let some ⟨j,red⟩ := forwarded env τ n body tail then
        if let some ⟨out,next⟩ := outer.invoke env n j tail then
          return ⟨out,fun γ => ((applied γ).applyMany _).trans ((red γ).trans (next γ))⟩
    let y ← outer.resolveUnder n body
    return ⟨y.expr,fun γ => by
      rw [show γ.read y.expr = (bind τ n γ).read body from y.valid γ]
      exact (applied γ).applyMany _⟩

end Scope

variable {env : Decls} {e : Expr} {σ : Locals → Locals}

def Scope.args (scope : Scope σ) : (xs : List Expr) →
    Option {ys : List Expr // ∀ ρ : Locals, ys.map ρ.read = xs.map (σ ρ).read}
  | [] => some ⟨[],fun _ => rfl⟩
  | x :: xs => do
    let a ← scope.resolve x
    let ⟨ys,h⟩ ← scope.args xs
    return ⟨a.expr :: ys,fun ρ => by
      have eq : ρ.read a.expr = (σ ρ).read x := a.valid ρ
      simp only [List.map_cons,eq,h]⟩

structure Frame (env : Decls) (e : Expr) where
  subst : Locals → Locals
  scope : Scope subst
  body : Expr
  after : List Expr
  valid : ∀ ρ : Locals, Reduces (context env) (ρ.read e)
    (apps ((subst ρ).read body) (after.map ρ.read))

def enter {n k d} (scope : Scope σ) (info : SafeDefinition (context env) n k d)
    (xs extra : List Expr) (source : ∀ ρ : Locals, Reduces (context env) (ρ.read e)
      (apps (.const n k) (xs.map (σ ρ).read ++ extra.map ρ.read)))
    (arity := d.value.getNumHeadLambdas) : Option (Frame env e) := do
  let front := if xs.length > arity then xs.take arity else xs
  let extraArgs := if xs.length > arity then xs.drop arity else []
  let ⟨tail,rest⟩ ← scope.args extraArgs
  match h : DirectMinor.peel front.length d.value with
  | none => none
  | some body =>
    return ⟨_,scope.extend front,body,tail ++ extra,fun ρ => by
      have beta := Reduces.betaMany (c := context env) (DirectMinor.peelBeta h (σ ρ) .empty)
      have join := ((info.unfold.applyMany _).trans beta).applyMany
        (extraArgs.map (σ ρ).read ++ extra.map ρ.read)
      simp only [List.map_append,rest]
      have splitArgs : front ++ extraArgs = xs := by
        unfold front extraArgs
        split <;> simp
      apply (source ρ).trans
      rw [show xs.map (σ ρ).read = front.map (σ ρ).read ++ extraArgs.map (σ ρ).read by
          rw [← List.map_append,splitArgs], List.append_assoc,apps,List.foldl_append]
      exact join⟩

def advance (f : Frame env e) : Option (Frame env e) := do
  let ⟨.const n us,args,shape⟩ := site f.body [] | none
  let ⟨_,info⟩ ← definition? env n us.length
  enter f.scope info args f.after fun ρ => by
    have eq : (f.subst ρ).read f.body = apps (.const n us.length) (args.map (f.subst ρ).read) :=
      shape (f.subst ρ)
    rw [apps,List.foldl_append,show (args.map (f.subst ρ).read).foldl Spec.Term.app (.const n us.length) =
      (f.subst ρ).read f.body from eq.symm]
    exact f.valid ρ

-- Bind the arguments of a large continuation in their original scopes.
-- For a local operand, a let can avoid traversing the entire body.
-- Keep computed operands visible to expose recursive hypotheses.
def bindLocals (env : Decls) (x : Expr) (args : List Expr) :
    Option (Expansion fun ρ => apps (ρ.read x) (args.map ρ.read)) :=
  match x, args with
  | b, [] => some ⟨b,fun _ => .refl⟩
  | .lam name dom b bi, a :: tail => do
    guard (isProofType env dom (keepEta := true) || !b.hasLooseBVar 0 ||
      (a.isBVar && b.approxDepth ≥ 64))
    let ⟨xs,rest⟩ ← weakenAll 1 tail
    let y ← bindLocals env b xs
    return ⟨.letE name dom a y.expr false,fun ρ => by
      refine ((Reduces.beta (ρ.read_closed a)).applyMany (tail.map ρ.read)).trans ?_
      have h := y.valid (c := ‹Refinement.Context›) (ρ.bind a)
      rw [rest] at h
      refine h.trans ?_
      intro args v r
      obtain ⟨_|fuel,run⟩ := r
      · contradiction
      refine ⟨fuel,?_⟩
      simp only [Spec.eval, Locals.read, Spec.read, Spec.step,
        Soundness.read_push y.expr ρ.subst ρ.closed] at run
      exact run⟩
  | _, _ => none

def finish (env : Decls) (n : Nat) (x : Expr) (after : List Expr) :
    Option {y : Expr // ∀ γ : Locals,
      Reduces (context env) (apps (γ.read x) (after.map (Cases.drop n γ).read)) (γ.read y)} := do
  if h : after = [] then return ⟨x,fun _ => by rw [h,List.map_nil]; exact .refl⟩
  let ⟨tail,rest⟩ ← weakenAll n after
  if x.approxDepth ≥ 16 then
    if let some y := bindLocals env x tail then
      return ⟨y.expr,fun ρ => by
        have h := y.valid (c := context env) ρ
        rw [rest] at h
        exact h⟩
  let ⟨fn,args,shape⟩ := site x tail
  let step ← beta fn args
  return ⟨step.expr,fun γ => by
    have applied := step.valid (c := context env) γ
    rw [← shape γ,rest] at applied
    exact applied⟩

-- For (fun k => k arg) (fun h => body), lift body over the constructor
-- fields. A computed arg may depend on them, so skip it only if h is unused.
def fallback (n : Nat) (b : Expr) (after : List Expr) :
    Option {y : Expr // ∀ γ : Locals, Reduces (context env)
      (apps ((Scope.bind σ n γ).read b) (after.map (Cases.drop n γ).read)) (γ.read y)} := do
  match (dependent := true) b,after with
  | .lam _ _ (.app (.bvar 0) arg) _, [.lam nm dom body bi] =>
    let frame := fun γ => (Scope.bind σ n γ).push
      ((Cases.drop n γ).read (.lam nm dom body bi))
      ((Cases.drop n γ).read_closed (.lam nm dom body bi))
    let inputs := fun γ => (Cases.drop n γ).push ((frame γ).read arg) ((frame γ).read_closed arg)
    let x ← Inline.translate inputs 0 (fun d i =>
      match i with
      | 0 => do
        match h : arg with
        | .const name us => some ⟨.const name us,fun _ => by unfold inputs; rw [h]; rfl⟩
        | _ => none
      | i+1 => some ⟨.bvar (d+(i+n)),fun γ => by
          simp [Spec.read,inputs,Locals.push,Soundness.push,Cases.drop,show ¬d+(i+n)<d by omega]⟩) body 0
    return ⟨x.expr,fun γ => by
      refine (Reduces.beta ((Cases.drop n γ).read_closed (.lam nm dom body bi))).trans ?_
      change Reduces _ (.app ((Cases.drop n γ).read (.lam nm dom body bi))
        ((frame γ).read arg)) _
      rw [show γ.read x.expr = (inputs γ).read body from x.valid γ]
      exact Reduces.beta ((frame γ).read_closed arg)⟩
  | _,_ => none

-- A selected minor may ignore a trailing fallback. If it applies a caller's
-- lambda to the constructor fields in order, keep the original lambda body.
def resolveArm (s : Scope σ) (n : Nat) (b : Expr) (after : List Expr)
    (tail : List Expr := []) :
    Option {y : Expr // ∀ γ : Locals, Reduces (context env)
      (apps (apps ((Scope.bind σ n γ).read b) (after.map (Cases.drop n γ).read))
        (tail.map (Cases.drop n γ).read)) (apps (γ.read y) (tail.map (Cases.drop n γ).read))} := do
  if let some x := fallback (env := env) (σ := σ) n b after then
    return ⟨x.val,fun γ => (x.property γ).applyMany _⟩
  if let some ⟨body,equal⟩ := evidence (DirectMinor.peel after.length b) then
    if let some ⟨i,raw⟩ := DirectMinor.matchFields after.length n body then
      if le : n ≤ i - after.length ∧ after.length ≤ i then
        if let some ⟨t,next⟩ := s.invoke env n (i-after.length-n) tail then
          return ⟨t,by
            intro γ
            refine ((Reduces.betaMany (DirectMinor.peelBeta equal _ _)).applyMany _).trans ?_
            rw [raw,Scope.pushed_fields,Scope.fields_bind]
            have hv : (Batch.bindings (Cases.drop n γ) (Scope.bind σ n γ)
                after.reverse).subst i = (σ (Cases.drop n γ)).subst (i-after.length-n) := by
              rw [Batch.bindingAt,List.getElem?_eq_none
                (show after.reverse.length ≤ i by simpa using le.2)]
              simp only [List.length_reverse]
              exact (show (Scope.bind σ n γ).subst (i-after.length) =
                  (σ (Cases.drop n γ)).subst (i-after.length-n) by
                simp [Scope.bind,Nat.not_lt_of_ge le.1])
            rw [hv]
            exact next γ⟩
  if h : after = [] then
    let selected ← s.resolveUnder n b
    return ⟨selected.expr,fun γ => by
      rw [h,show γ.read selected.expr = (Scope.bind σ n γ).read b from selected.valid γ]
      exact .refl⟩
  else none

def action (f : Frame env e) (r : Eliminator env f.body) (z : Row) :
    Option {b : Expr // ∀ (ρ γ : Locals) {v fs},
      Returns (context env) ((f.subst ρ).read r.major) [] v →
      Spec.unpack r.inductiveVal v = some (z.name,fs) →
      Cases.drop (Cases.count z.fields) γ = ρ →
      (List.range (Cases.count z.fields)).reverse.map γ.subst = fs →
      Reduces (context env) (ρ.read e) (γ.read b)} := do
  let n := Cases.count z.fields
  let ⟨b,source⟩ ← DirectMinor.branch r z r.prefix
  let ⟨selected,atFields⟩ ← resolveArm (env := env) f.scope n b []
  let ⟨y,step⟩ ← finish env n selected f.after
  return ⟨y,by
    intro ρ γ v fs ret unpack shift values
    have drop : Cases.drop n (Scope.bind f.subst n γ) = f.subst ρ := by
      rw [Scope.drop_bind,shift]
    have fields : (List.range n).reverse.map (Scope.bind f.subst n γ).subst = fs :=
      (Scope.fields_bind ..).trans values
    have h := source (f.subst ρ) _ ret unpack drop fields
    have applied := step γ
    rw [shift] at applied
    exact (f.valid ρ).trans (((h.trans (atFields γ)).applyMany _).trans applied)⟩

-- A wrong prediction hits the blocked arm. The proof does not assume the tag equality.
def lower (next : Lower env) (Γ : List Slot) (ds : DeclBuffer env)
    (f : Frame env e) (r : Eliminator env f.body) (tag : Nat) :
    Option (Output env Γ e ds) := do
  let a ← f.scope.resolve r.major
  let major ← next Γ a.expr ds
  match value : major.data? with
  | none => none
  | some ty =>
    let ⟨rows,layout⟩ ← KnownCase.reachable r ty
    match unique : rows.filter (fun z => z.tag == tag) with
    | [z] =>
      if ok : z.tag = tag ∧ rows.all (fun w => decide (w.tag < r.names.size)) then
        let ⟨b,branch⟩ ← action f r z
        let x ← next (Cases.frame Γ z.fields true) b major.decls
        let stop := x.decls.intern (.unknown .anonymous) ⟨.anonymous,0,0,0,.unknown,false⟩ rfl
        let codes := Array.replicate r.names.size (Code.call stop.id #[])
        let arms := codes.set! z.tag x.code
        return ⟨stop.table,.cases r.recursor.getMajorInduct major.code r.names arms,
          x.result,major.grows.trans (x.grows.trans stop.grows),by
          intro p view keep
          have read := major.data value p view (x.grows.trans (stop.grows.trans keep))
          refine ⟨by cases x.result <;> rfl,?_⟩
          intro vs ρ limit slots depth s valid
          cases depth with
          | zero =>
            rw [eval.eq_def]
            exact fun h => False.elim (h rfl)
          | succ depth =>
            refine dispatchWith view read limit slots ?_ s valid
            intro v u h live
            rcases layout p view _ _ _ h with ⟨w,fields,us,y,mem,sh,lookup,ret,unpack,cells⟩ | stuck
            · refine .inl ⟨w,fields,sh,lookup,?_⟩
              have lt : w.tag < codes.size := by
                simpa [codes] using List.all_eq_true.mp ok.2 w mem
              unfold arms
              by_cases eq : z.tag = w.tag
              · have hz : w ∈ rows.filter (fun v => v.tag == tag) :=
                  List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr (eq.symm.trans ok.1)⟩
                rw [unique] at hz
                obtain rfl : w = z := List.mem_singleton.mp hz
                rw [Array.getElem!_set!_self _ _ _ lt]
                obtain ⟨γ,frame,shift,vals⟩ := Cases.pushWith (methods := true) (fun _ => rfl) u slots cells
                rw [Array.toArray_toList] at frame
                have eq : ρ.read a.expr = (f.subst ρ).read r.major := a.valid ρ
                rw [eq] at ret
                exact ((x.sound p view (stop.grows.trans keep)).sound limit frame depth u live).expand
                  (branch ρ γ ret unpack shift vals)
              · rw [Array.getElem!_set!_ne _ _ _ _ eq,getElem!_pos codes w.tag lt]
                simp only [codes,Array.getElem_replicate]
                obtain ⟨bound,index⟩ := stop.atIndex keep
                have blocked := Unavailable.unknown (p := p) (i := stop.id) ⟨bound,by rw [index]⟩
                  (by rw [index]) (contextAt env p) .bottom (vs ++ fields) (ρ.read e) depth u live
                intro fuel
                exact ⟨Widen.blocked x.result _ _ _ _ (blocked fuel).1,(blocked fuel).2⟩
            · exact .inr stuck⟩
      else none
    | _ => none

def specializeRow {a b : Expr} {r : Eliminator env b}
    (s : Scope σ) (major : ∀ ρ : Locals, ρ.read a = (σ ρ).read r.major)
    (after : List Expr)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read e) (apps ((σ ρ).read b) (after.map ρ.read)))
    (z : Row) (input : {t // Source r z t}) : Option {x // Source r z x e a} := do
    let ⟨t,h⟩ := input
    let n := Cases.count z.fields
    -- Resolve the fallback against the selected branch before applying the
    -- remaining arguments to its result.
    let arity := if after matches .lam .. :: _ then 1 else 0
    let ⟨x,step⟩ ← resolveArm (env := env) s n t (after.take arity) (after.drop arity)
    let ⟨y,applied⟩ ← finish env n x (after.drop arity)
    return ⟨y,by
      intro ρ γ v us ret unpack shift values
      rw [major] at ret
      have drop : Cases.drop (Cases.count z.fields) (Scope.bind σ (Cases.count z.fields) γ) = σ ρ :=
        (Scope.drop_bind ..).trans (congrArg σ shift)
      have fields := (Scope.fields_bind σ (Cases.count z.fields) γ).trans values
      have app := (step γ).trans (applied γ)
      rw [apps, apps, ← List.foldl_append, ← List.map_append, List.take_append_drop, shift] at app
      exact (red ρ).trans (((h _ _ ret unpack drop fields).applyMany _).trans app)⟩

-- In a unary catch-all the outer variables already have the required
-- indices. The payload slot can stand for the ignored argument.
theorem hideField {c p slot Γ vs γ} (t : Spec.Term) (cl : Soundness.Closed t)
    (h : Slots c p (slot :: Γ) vs γ) :
    Slots c p (.ignored :: Γ) vs ((Cases.drop 1 γ).push t cl) := by
  refine ⟨h.size,?_,?_,?_⟩
  · rintro (_|i) ty hit s
    · cases hit; exact trivial
    · exact h.valid (i+1) _ hit s
  · rintro (_|i) id moves ty hit
    · cases hit
    · exact h.recursive (i+1) _ _ _ hit
  · rintro (_|i) id dst src acc children hit
    · cases hit
    · exact h.loop (i+1) _ _ _ _ _ hit

def padSlot (padding : Bool) (x : Code) :=
  if padding then Code.letE .erased x else x

def aligned : (ts : FieldTypes) → (pad : Bool) →
    Option (PLift ((ts = .nil ∧ pad = true) ∨ ∃ elem, ts = .cons elem .nil ∧ pad = false))
  | .nil, true => some ⟨.inl ⟨rfl,rfl⟩⟩
  | .cons elem .nil, false => some ⟨.inr ⟨elem,rfl,rfl⟩⟩
  | _, _ => none

def fallbackRow {a b : Expr} {r : Eliminator env b} {nm dom body bi}
    (major : ∀ ρ : Locals, ρ.read a = (σ ρ).read r.major)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read e)
      (.app ((σ ρ).read b) (ρ.read (.lam nm dom body bi))))
    (Γ : List Slot) (focus : Row) (padding : Array Bool) : (arm : Arm r) →
    Option (PLift (arm.row = focus ∨ (arm.row.tag ≠ focus.tag ∧ arm.row.tag < r.names.size ∧
      ∀ p code out, Parameter (contextAt env p) p (.ignored :: Γ) code body (MethodResult.slot out) →
        Branch p r Γ arm.row (padSlot padding[arm.row.tag]! code) out e a)))
  | ⟨⟨name,tag,fields⟩,x,source⟩ => do
    if same : tag = focus.tag then
      if ok : name = focus.name ∧ fields = focus.fields then
        return ⟨.inl (by change Row.mk name tag fields = focus; rw [same,ok.1,ok.2])⟩
      else none
    else if lt : tag < r.names.size then
      let some ⟨pad⟩ := aligned fields padding[tag]! | none
      match (dependent := true) x with
      | .lam _ _ (.app (.bvar 0) arg) _ =>
        return ⟨.inr ⟨same,lt,by
          intro p code out compiled d vs ρ fs γ v us limit slots ret unpack shift values s valid
          rw [major] at ret
          let n := Cases.count fields
          have drop := (Scope.drop_bind σ n γ).trans (congrArg σ shift)
          have names := (Scope.fields_bind σ n γ).trans values
          let k := Expr.lam nm dom body bi
          let τ := (Scope.bind σ n γ).push (ρ.read k) (ρ.read_closed k)
          have step := (source _ _ ret unpack drop names).app (ρ.read k)
          have first := step.trans (Reduces.beta (ρ.read_closed k))
          have second := Reduces.beta (c := context env) (ρ := ρ) (b := body)
            (name := nm) (d := dom) (bi := bi) (τ.read_closed arg)
          refine Realizes.expand ?_ ((red ρ).trans (first.trans second))
          rcases pad with ⟨rfl,ok⟩ | ⟨elem,rfl,ok⟩
          · change Slots _ _ Γ _ γ at slots
            have eq : γ = ρ := by
              have drop : Cases.drop 0 γ = γ := by apply DirectMinor.locals_ext; intro; rfl
              exact drop.symm.trans shift
            rw [eq] at slots
            simp only [padSlot,ok,↓reduceIte]
            cases d with
            | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
            | succ d =>
              rw [eval_letE]
              apply Realizes.tick
              refine Realizes.bind ((NatCode.erased (e := body)).sound limit slots d _ valid)
                (fun _ => NoRefuel.eval _ _ _ _) ?_
              intro value st hv
              exact compiled.sound limit (slots.pushParameter (slot := .ignored) (v := value)
                (s := st) (τ.read_closed arg) rfl trivial) d st hv.2
          · have frame := hideField (τ.read arg) (τ.read_closed arg) slots
            rw [show Cases.drop 1 γ = ρ from shift] at frame
            simp only [padSlot,ok]
            exact compiled.sound limit frame d s valid⟩⟩
      | _ => none
    else none

-- A unary arm can hide its field in the ignored fallback slot. Pad
-- nullary arms with an erased value so both use the same compiled body.
def sparseTable {a b : Expr} {r : Eliminator env b}
    (next : Lower env) (Γ : List Slot) (ds : DeclBuffer env)
    (s : Scope σ) (major : ∀ ρ : Locals, ρ.read a = (σ ρ).read r.major)
    (after : List Expr)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read e) (apps ((σ ρ).read b) (after.map ρ.read)))
    (arms : List (Arm r)) : Option (Table r Γ (arms.map (·.row)) ds e a) := do
  match (dependent := true) after with
  | [.lam nm dom body bi] => do
    let some focus := arms.find? (fun x => !(x.expr matches .lam _ _ (.app (.bvar 0) _) _)) | none
    let padding := arms.foldl (fun pad arm => if arm.row.fields matches .nil then
        pad.setIfInBounds arm.row.tag true else pad) (Array.replicate r.names.size false)
    let check := fallbackRow (nm := nm) (dom := dom) (body := body) (bi := bi) major red Γ focus.row padding
    if good : arms.all (fun arm => (check arm).isSome) ∧ focus.row.tag < r.names.size ∧
        padding.size = r.names.size then
      guard (!body.hasLooseBVar 0)
      let ⟨x,step⟩ ← specializeRow s major [.lam nm dom body bi] red focus.row ⟨focus.expr,focus.source⟩
      let full := lowerArm next (Cases.frame Γ focus.row.fields true) x ds
      let other ← next (.ignored :: Γ) body full.decls
      let ⟨out,l,h⟩ ← Widen.combine full.result other.result
      have size := good.2.2
      let codes := padding.map (padSlot · other.code)
      return ⟨other.decls,codes.set! focus.row.tag full.code,out,full.grows.trans other.grows,
        by simp [codes,size],by
          intro p ok keep z hz
          obtain ⟨arm,mem,rfl⟩ := List.mem_map.mp hz
          have hit := List.all_eq_true.mp good.1 arm mem
          obtain ⟨⟨choice⟩,_⟩ := Option.isSome_iff_exists.mp hit
          rcases choice with eq | ⟨ne,lt,defaultCase⟩
          · rw [eq,Array.getElem!_set!_self _ _ _ (by simpa [codes,size] using good.2.1)]
            apply widen l
            intro d vs ρ fs γ v us limit slots ret unpack shift values st produced
            exact ((full.sound p ok (other.grows.trans keep)).sound limit slots d st produced).expand
              (step ρ γ ret unpack shift values)
          · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm ne),getElem!_pos _ _ (by simpa [codes,size] using lt),
                Array.getElem_map]
            rw [getElem!_pos padding _ (by simpa [size] using lt)] at defaultCase
            exact widen h (defaultCase _ _ _ (other.sound p ok keep))⟩
    else none
  | _ => none

def specialize {a b : Expr} {r : Eliminator env b}
    (s : Scope σ) (major : ∀ ρ : Locals, ρ.read a = (σ ρ).read r.major)
    (after : List Expr)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read e) (apps ((σ ρ).read b) (after.map ρ.read))) :
    (arms : List (Arm r)) → Option {ys : List (Arm r e a) //
      ys.map (·.row) = arms.map (·.row)}
  | [] => some ⟨[],rfl⟩
  | ⟨z,t,h⟩::xs => do
    let ⟨y,applied⟩ ← specializeRow s major after red z ⟨t,h⟩
    let ⟨ys,ok⟩ ← specialize s major after red xs
    return ⟨⟨z,y,applied⟩ :: ys,congrArg (z :: ·) ok⟩

def unfoldCases (env : Decls) (body : Expr) :
    Option {b : Expr // ∀ γ : Locals, Reduces (context env) (γ.read body) (γ.read b)} := do
  if let .const n _ := body.getAppFn then
    if env.find? n matches some (.recInfo _) then return ⟨body,fun _ => .refl⟩
  let ⟨.const n us,args,source⟩ := site body [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  guard (env.find? (d.value.getLambdaBody.getAppFn.constName?.getD .anonymous) matches some (.recInfo _))
  let step ← instantiate d.value args
  return ⟨step.expr,fun γ => by
    have eq : γ.read body = apps (.const n us.length) (args.map γ.read) := source γ
    rw [eq]
    exact (h.unfold.applyMany _).trans (step.valid γ)⟩

def staging (env : Decls) (body : @& Expr) (applied := false) : Option Staging := do
  let .const n _ := body.getAppFn | none
  constantHead env n body (some applied)

def dispatchFrame (next : Lower env) (Γ : List Slot) (ds : DeclBuffer env)
    (plan : Staging) (first : Frame env e) : Option (Output env Γ e ds) := do
  let f ← match plan with
    | .nested => do advance (← advance first)
    | .single => advance first
    | .immediate => pure first
    | .inlineOnly => none
  let r ← recursorSite env f.body
  let a ← f.scope.resolve r.major
  -- Preserve a blocked test through nested matchers.
  let raw ← next Γ a.expr ds
  let major := KnownCase.tag (raw.forMajor r.recursor.getMajorInduct)
  if major.result matches .data .bottom then return blockedCall Γ e ds .bottom
  match value : major.data? with
  | none => none
  | some ty =>
    let (layouts,hint) := branchHint env Γ major.decls.layouts r (multiple ty) fun m =>
      f.scope.result? m 1 f.after.length <|> do
        motiveResult? (← f.scope.hint m) a.expr f.after
    if let some result := delayHint env r hint then
      let pick := pickRow r (r.recursor.numMotives > 1 && concreteRows ty)
        r.prefix
      let selected := fun z => (pick z).bind
        (specializeRow (e := e) (a := a.expr) (r := r) f.scope a.valid f.after f.valid z)
      if let some ⟨t,cover⟩ := delayedTable (b := e) (a := a.expr) r Γ result selected ty
          {major.decls with layouts} then
        return ⟨t.decls,.cases r.recursor.getMajorInduct major.code r.names t.codes,
          t.result,major.grows.trans t.grows,fun p view h =>
            dispatch view (major.data value p view (t.grows.trans h)) cover (t.valid p view h)⟩
    let ⟨rows,layout⟩ ← KnownCase.reachable r ty
    let ⟨arms,eq⟩ ← prepare r (r.recursor.numMotives > 1 && concreteRows ty)
      r.prefix rows
    let ds := {major.decls with layouts}
    let sparse := if (f.after matches [.lam ..]) && (arms matches _ :: _ :: _ :: _) then
        sparseTable (e := e) (a := a.expr) (r := r) next Γ ds f.scope a.valid f.after f.valid arms
      else none
    let t ← sparse <|> do
      let ⟨mapped,ok⟩ ← specialize (e := e) (a := a.expr) (r := r)
        f.scope a.valid f.after f.valid arms
      let t ← table next hint r Γ r.names.size rfl mapped ds
      pure (ok ▸ t)
    return ⟨t.decls,.cases r.recursor.getMajorInduct major.code r.names t.codes,
      t.result,major.grows.trans t.grows,fun p view h =>
        dispatch view (major.data value p view (t.grows.trans h)) (eq.symm ▸ layout)
          (t.valid p view h)⟩

-- Examine the small matcher before substituting the caller's continuations.
def staged {n k d} (next : Lower env) (Γ : List Slot) (info : SafeDefinition (context env) n k d)
    (xs : List Expr) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (xs.map ρ.read))
    (ds : DeclBuffer env) (planned : Option Staging := none) (arity := d.value.getNumHeadLambdas) :
    Option (Output env Γ e ds) := do
  let plan ← planned <|> staging env d.value.getLambdaBody (xs.length > arity)
  let first ← enter Scope.root info xs [] (e := e) (arity := arity) fun ρ => by
    simp only [source,List.map_nil,List.append_nil,id_eq]
    exact .refl
  dispatchFrame next Γ ds plan first

-- Resolve a matcher under a lambda in the caller's scope. This leaves the
-- unselected continuations untouched when a matcher has many large arms.
def lambdaCase (next : Lower env) (Γ : List Slot) (s : Site e []) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  let ⟨body,hit⟩ ← evidence (DirectMinor.peel s.args.length s.fn)
  let frame : Frame env e := ⟨_,Scope.lambdaArgs s.args,body,[],fun ρ => by
    have eq : ρ.read e = apps (ρ.read s.fn) (s.args.map ρ.read) := s.valid ρ
    rw [eq]
    exact Reduces.betaMany (DirectMinor.peelBeta hit ρ ρ)⟩
  let first ← advance frame
  let plan ← staging env first.body
  dispatchFrame next Γ ds plan first

-- A recursor on an erased or blocked variable cannot select a row.
-- Check the major before substituting all the unused minor premises.
@[inline] def noSubject (env : Decls) (Γ : List Slot) (body : Expr) (arity : Nat)
    (xs : List Expr) : Bool := Id.run do
  let .app fn (.bvar j) := body.getLambdaBody | return false
  unless j < arity && arity ≤ xs.length do return false
  let some (.bvar i) := xs[arity-1-j]? | return false
  unless Γ[i]? matches some (.value .bottom) | some (.value .erased) do return false
  let .const n _ := fn.getAppFn | return false
  let some (.recInfo r) := env.find? n | return false
  -- K-reduction, in particular Eq.rec, can ignore the major premise.
  return !r.k && fn.getAppNumArgs == r.getMajorIdx

-- A constructor eliminator first applies casesOn and then the recursor.
-- Look for the literal tag before processing either list of minor premises.
def predict {n k d} (next : Lower env) (Γ : List Slot) (info : SafeDefinition (context env) n k d)
    (xs : List Expr) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (xs.map ρ.read))
    (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  guard (xs.any (· matches .lit (.natVal _)))
  let first ← enter Scope.root info xs [] (e := e) fun ρ => by
    simp only [source,List.map_nil,List.append_nil,id_eq]
    exact .refl
  let f ← advance first
  let r ← recursorSite env f.body
  guard (r.recursor.numMotives == 1 && !f.after.isEmpty)
  let motive ← r.motive?
  let m ← f.scope.resolve motive
  let tag ← Lean.Kernel.VM.Core.guardedTag r.recursor.getMajorInduct m.expr
  lower next Γ ds f r tag

def guarded {n k d} (next : Lower env) (Γ : List Slot) (info : SafeDefinition (context env) n k d)
    (xs : List Expr) (source : ∀ ρ : Locals, ρ.read e = apps (.const n k) (xs.map ρ.read))
    (ds : DeclBuffer env) (planned : Option Staging := none) (arity := d.value.getNumHeadLambdas) :
    Option (Output env Γ e ds) := do
  if let some x := predict (e := e) next Γ info xs source ds then return x
  let extra := xs.drop arity
  -- Avoid distributing a computed argument over every reachable row.
  let cheap := fun (x : Expr) => x.isBVar ||
    x.getAppFn.constName?.any (fun n => env.find? n matches some (.thmInfo _))
  let useful : Bool := match extra with
    | [] => xs.any Expr.isLambda
    | .lam .. :: rest => rest.all cheap
    | _ => extra.all cheap
  guard useful
  staged (e := e) next Γ info xs source ds planned arity

end Lean.Kernel.VM.Core.Select
