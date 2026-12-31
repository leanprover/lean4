/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! A conditional returning a function selects the same arm after application. -/

namespace Lean.Kernel.VM.Refinement.CallbackCases
open Lean Derive Soundness Cases

variable {c : Context} {p : Program} {Γ : List Slot} {args : FieldTypes}
  {ret : MethodResult} {n : Name} {u : Level} {ty prop d yes no : Expr} {x : Code} {arms : Array Code}

def pending (k : Nat) := (List.range k).reverse.map fun i => Pattern.hole (i + 6)

def conditional (n : Name) (u : Level) (ty prop d yes no : Expr) : Expr :=
  .app (.app (.app (.app (.app (.const n [u]) ty) prop) d) yes) no

def selected (n : Name) (prop d branch : Expr) : Expr :=
  if n == ``dite then .app branch (.app (.app (.const ``Decidable.reflects_decide []) prop) d)
  else branch

def branchPattern (n : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const n 1) (.hole 1)) (.hole 2)) (.hole 0)) (.hole 3)) (.hole 4)

def prefixArgs (n : Name) : List Pattern :=
  if n == ``dite then [.app (.app (.const ``Decidable.reflects_decide 0) (.hole 2)) (.hole 0)]
  else []

def selectsBranch (c : Context) (n : Name) (k : Nat) :=
  Branch.check c ((pending k).foldl .app (branchPattern n)) (.jump (.proj ``Decidable 0 (.hole 0)))
    (prefixArgs n ++ pending k)

def inputs (ρ σ : Locals) (ty prop d yes no : Expr) : Nat → Spec.Term
  | 0 => ρ.read d
  | 1 => ρ.read ty
  | 2 => ρ.read prop
  | 3 => ρ.read yes
  | 4 => ρ.read no
  | 5 => .stuck
  | i+6 => σ.subst i

theorem closed (ρ σ : Locals) (i : Nat) : Closed (inputs ρ σ ty prop d yes no i) := by
  match i with
  | 0 => exact ρ.read_closed _
  | 1 => exact ρ.read_closed _
  | 2 => exact ρ.read_closed _
  | 3 => exact ρ.read_closed _
  | 4 => exact ρ.read_closed _
  | 5 => exact fun _ _ => rfl
  | i+6 => exact σ.closed i

-- A function is observed after applying all its arguments. Check that the
-- conditional forwards the same argument stack to the selected branch.
def Select (c : Context) (e cond no yes : Expr) (k : Nat) :=
  ∀ (ρ σ : Locals) (us : List Spec.Term), us.length = k →
    (List.range us.length).reverse.map σ.subst = us →
    ∀ b, Returns c (ρ.read cond) [] (boolHead b) →
      Observes c (apps (ρ.read e) us) (apps (ρ.read (if b then yes else no)) us)

theorem applied {ρ σ : Locals} {us : List Spec.Term} {b : Bool}
    {pat : Pattern} {input : Head} {extra : List Pattern}
    (ok : Branch.check c ((pending us.length).foldl .app pat) input (extra ++ pending us.length))
    (values : (List.range us.length).reverse.map σ.subst = us)
    (test : Gives (job c.model (inputs ρ σ ty prop d yes no) input) (boolHead b)) :
    let φ := inputs ρ σ ty prop d yes no
    Observes c (apps (fill φ pat) us)
      (apps (apps (φ (if b then 3 else 4)) (extra.map (fill φ))) us) := by
  intro φ
  have hh (i : Nat) : φ (i+6) = σ.subst i := rfl
  have vals : (pending us.length).map (fill φ) = us := by
    simpa [pending,List.map_map,Function.comp_def,fill,hh] using values
  have red : fill φ ((pending us.length).foldl .app pat) = apps (fill φ pat) us := by
    rw [fillApps, vals]
  have eq : apps (φ (if b then 3 else 4)) ((extra ++ pending us.length).map (fill φ)) =
      apps (apps (φ (if b then 3 else 4)) (extra.map (fill φ))) us := by
    rw [List.map_append, vals, apps, List.foldl_append]; rfl
  intro v hv
  rw [← red]
  have h := of_decide_eq_true (List.all_eq_true.mp ok b (by cases b <;> simp))
  refine Returns.of_gives (run_ok (ctx := c.model) (closed ρ σ) ?_ h ?_)
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact ⟨_,test,fun _ => rfl⟩
  · rw [← eq] at hv
    have r := (Returns.apps_iff _).mp hv
    rw [List.append_nil] at r
    exact r.gives

theorem decideSelect {k : Nat}
    (proj : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0)))))
    (ok : selectsBranch c n k) :
    Select c (conditional n u ty prop d yes no) (.app (.app (.const ``Decidable.decide []) prop) d)
      (selected n prop d no) (selected n prop d yes) k := by
  intro ρ σ us size values b test
  have h := applied (c := c) (ρ := ρ) (ty := ty) (prop := prop) (d := d) (yes := yes) (no := no)
    (pat := branchPattern n) (input := .jump (.proj ``Decidable 0 (.hole 0))) (extra := prefixArgs n)
    (by rw [size]; exact ok) values (b := b)
    (Branch.decideInv (prop := ρ.read prop) (inst := ρ.read d) proj test).gives
  unfold selected
  unfold prefixArgs at h
  by_cases eq : n == ``dite <;> simp only [eq,ite_true,ite_false,Bool.false_eq_true] at h ⊢ <;>
    cases b <;> exact h

def selectsBool (c : Context) (pat : Pattern) (k : Nat) :=
  Branch.check c ((pending k).foldl .app pat) (.call 0 []) (pending k)

theorem boolSelect {k : Nat} {e : Expr} {pat : Pattern}
    (shape : ∀ ρ σ, fill (inputs ρ σ ty ty d yes no) pat = ρ.read e)
    (ok : selectsBool c pat k) : Select c e d no yes k := by
  intro ρ σ us size values b test
  have h := applied (c := c) (ρ := ρ) (ty := ty) (prop := ty) (d := d) (yes := yes) (no := no)
    (pat := pat) (input := .call 0 []) (extra := []) (by rw [size]; exact ok)
    values (b := b) test.gives
  dsimp only at h
  rw [shape] at h
  cases b <;> exact h

-- A stack is observed only when all groups of arguments have been supplied.
def arity : MethodResult → Nat
  | .data _ => 0
  | .more args out => count args + arity out
termination_by structural x => x

theorem stack {vs us} (items : RecordFields c (args.reps c) vs us) :
    us.length = count args ∧ ∀ t ∈ us, Closed t := by
  induction vs generalizing args us with
  | nil => cases args <;> cases items; exact ⟨rfl,by simp⟩
  | cons _ _ ih =>
    cases args <;> cases items
    all_goals
      rename_i ht _ fields
      obtain ⟨eq,h⟩ := ih fields
      exact ⟨congrArg Nat.succ eq,List.forall_mem_cons.mpr ⟨ht,h⟩⟩

theorem reverseStack {us : List Spec.Term} (h : ∀ t ∈ us, Closed t) :
    ∃ σ : Locals, (List.range us.length).reverse.map σ.subst = us := by
  suffices ∀ xs : List Spec.Term, (∀ t ∈ xs, Closed t) →
      ∃ σ : Locals, (List.range xs.length).map σ.subst = xs by
    obtain ⟨σ,eq⟩ := this us.reverse (by simpa)
    exact ⟨σ, by simpa using congrArg List.reverse eq⟩
  intro xs
  induction xs with
  | nil => exact fun _ => ⟨.empty,rfl⟩
  | cons t xs ih =>
    intro all
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp all
    obtain ⟨σ,eq⟩ := ih hs
    refine ⟨σ.push t ht,?_⟩
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact congrArg (List.cons t) eq

theorem observe (out : MethodResult) {v t u} (h : (out.rep c p).holds v t)
    (obs : ∀ us : List Spec.Term, us.length = arity out → (∀ a ∈ us, Closed a) →
      Observes c (apps u us) (apps t us)) : (out.rep c p).holds v u := by
  cases out with
  | data ty => exact ScalarType.observes h (obs [] rfl (by simp))
  | more args out =>
    refine ⟨⟨h.1.1,fun vs us fields s ok d live => ?_⟩,h.2⟩
    obtain ⟨result,after⟩ := h.1.2 vs us fields s ok d live
    refine ⟨observe out result ?_,after⟩
    intro ws len all
    obtain ⟨size,closed⟩ := stack fields
    have r := obs (us ++ ws) (by rw [List.length_append,size,len,arity])
      (List.forall_mem_append.mpr ⟨closed,all⟩)
    simpa only [apps,List.foldl_append] using r
termination_by structural out

def locals (ρ : Locals) : List Expr → Locals
  | [] => .empty
  | x :: xs => (locals ρ xs).push (ρ.read x) (ρ.read_closed x)

theorem subst (ρ : Locals) (xs : List Expr) :
    (List.range xs.length).map (locals ρ xs).subst = xs.map ρ.read := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact congrArg (List.cons (ρ.read x)) ih

theorem appliedArgs (ρ : Locals) (args : List Expr)
    (proj : Definition c.env ``Decidable.decide 0 (.lam (.lam (.proj ``Decidable 0 (.var 0)))))
    (ok : selectsBranch c n args.length) {b : Bool}
    (test : Returns c (ρ.read (.app (.app (.const ``Decidable.decide []) prop) d)) [] (boolHead b)) :
    Observes c (apps (ρ.read (conditional n u ty prop d yes no)) (args.map ρ.read))
      (apps (ρ.read (selected n prop d (if b then yes else no))) (args.map ρ.read)) := by
  have h := decideSelect (ty := ty) (u := u) (yes := yes) (no := no) (prop := prop) (d := d)
    proj ok ρ (locals ρ args.reverse) (args.map ρ.read) (by simp)
    (by simpa using congrArg List.reverse (subst ρ args.reverse)) b test
  cases b <;> exact h

theorem choose {e cond body : Expr} (stuck : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (select : Select c e cond no yes (arity (.more args ret)))
    (arg : Branch.Condition c p Γ x cond yes body)
    (lhs : Parameter c p Γ arms[0]! no (.method args ret))
    (rhs : Parameter c p Γ arms[1]! body (.method args ret)) :
    Parameter c p Γ (.cases ``Bool x #[``Bool.false,``Bool.true] arms) e (.method args ret) := by
  refine ⟨rfl,?_⟩
  intro env ρ lim slots
  refine Branch.dispatchIf (Callback.blocked (.more args ret) c p) stuck (arg lim slots) ?_
  intro b test depth s valid live
  have sel : Parameter c p Γ arms[b.toNat]! (if b then body else no) (.method args ret) := by
    cases b
    · exact lhs
    · exact rhs
  obtain ⟨f,after⟩ := sel.sound lim slots depth s valid live
  refine ⟨observe (.more args ret) f ?_,after⟩
  intro us size all
  obtain ⟨σ,values⟩ := reverseStack all
  have obs := select ρ σ us size values b test.1
  cases b
  · exact obs
  · exact fun _ ret => obs ((test.2 rfl).applyMany us ret)

end Lean.Kernel.VM.Refinement.CallbackCases
