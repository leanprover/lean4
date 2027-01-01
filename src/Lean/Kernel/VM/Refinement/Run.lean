/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
# Refinement rules for the VM

`Realizes P s m t` specifies the result of the VM action `m` started in store
`s`. If fuel remains, the value and final store must represent `t` according
to `P`. An arrow specifies what happens when the VM applies a closure in a
later store. The argument may itself be a function.
-/

namespace Lean.Kernel.VM.Refinement
open Soundness (Closed)

abbrev ValueRep (c : Context) := Rep c (Value × Store)

variable {c : Context} {P Q : ValueRep c} {p : Program} {s : Store} {ρ : Locals}
  {depth : Nat} {env : Array Value} {x y : Code} {a b d : Expr}
  {name : Name} {bi : BinderInfo} {nd : Bool} {t u : Spec.Term}

def Realizes (R : Rep c (α × Store)) (s : Store) (m : EvalM α) (t : Spec.Term) :=
  (m s).2.left ≠ 0 → R.holds (m s) t

theorem Realizes.expand {R : Rep c (α × Store)} {m : EvalM α}
    (h : Realizes R s m u) (r : Reduces c t u) : Realizes R s m t :=
  fun hf => R.expand r (h hf)

def debit (s : Store) : Store := { s with left := s.left - 1 }

theorem Realizes.var {i : Nat} (h : P.holds (env[i]!, debit s) t) :
    Realizes P s (eval p (depth+1) env (.var i)) t := by
  intro hf
  have hs := (NoRefuel.eval _ _ _ _).start hf
  rw [eval.eq_def]
  simp only [bind_eq, tick_pos s hs, ite_true]
  exact h

theorem Realizes.letE
    (rhs : Realizes P (debit s) (eval p depth env x) (ρ.read a))
    (body : ∀ v s', P.holds (v, s') (ρ.read a) →
      Realizes Q s' (eval p depth (env.push v) y) ((ρ.bind a).read b)) :
    Realizes Q s (eval p (depth+1) env (.letE x y)) (ρ.read (.letE name d a b nd)) := by
  intro hf
  have hs := (NoRefuel.eval _ _ _ _).start hf
  rw [eval_letE] at hf ⊢
  simp only [bind_eq, tick_pos s hs, ite_true] at hf ⊢
  have hx := rhs ((NoRefuel.eval _ _ _ _).start hf)
  exact Rep.letE hx fun h => body _ _ h hf

def Forced (p : Program) (depth : Nat) (P : ValueRep c) : ValueRep c :=
  Rep.lazy (fun x y => force p depth x.1 x.2 = y ∧ y.2.left ≠ 0) P

theorem Realizes.forceResult {m : EvalM Value} (h : Realizes (Forced p depth P) s m t) :
    Realizes P s (m >>= force p depth) t := by
  intro hf
  rw [bind_eq] at hf ⊢
  exact h ((NoRefuel.force _ _ _).start hf) ⟨rfl, hf⟩

abbrev Future := Store → Store → Prop

def Applies (p : Program) (future : Future) (f x y : Value × Store) :=
  future f.2 x.2 ∧ ∃ depth, apply p depth f.1 #[x.1] x.2 = y ∧ y.2.left ≠ 0

def Arrow (p : Program) (future : Future) (P Q : ValueRep c) : ValueRep c :=
  Rep.arrow (Applies p future) P Q

variable {future : Future}

theorem apply_fn (p : Program) (d : Nat) (body : Code) (env : Array Value) (x : Value) :
    apply p (d+2) (.fn 1 body env) #[x] = eval p (d+1) (env.push x) body := by
  rw [apply.eq_def]
  funext s
  simp only [Array.isEmpty, force.eq_def]
  rw [← Array.append_singleton]
  rfl

theorem Realizes.lambda
    (body : ∀ (v : Value) (s' : Store) (t : Spec.Term) (ht : Closed t) (k : Nat),
      future (debit s) s' → P.holds (v, s') t →
      Realizes Q s' (eval p (k+1) (env.push v) y) ((ρ.push t ht).read b)) :
    Realizes (Arrow p future P Q) s (eval p (depth+1) env (.lam 1 y))
      (ρ.read (.lam name d b bi)) := by
  intro hf
  have hs := (NoRefuel.eval _ _ _ _).start hf
  rw [eval.eq_def]
  simp only [bind_eq, tick_pos s hs, ite_true]
  apply Rep.lambda
  intro arg out t ht harg hcall
  obtain ⟨later, k, hk, live⟩ := hcall
  change apply p k (.fn 1 y env) #[arg.1] arg.2 = out at hk
  subst out
  cases k with
  | zero =>
    rw [apply.eq_def] at live
    exact False.elim (live rfl)
  | succ k =>
    cases k with
    | zero =>
      rw [apply.eq_def] at live
      simp only [force.eq_def] at live
      exact False.elim (live rfl)
    | succ k =>
      rw [apply_fn] at live ⊢
      exact body _ _ _ ht _ later harg live

def Singleton (future : Future) (s : Store) (P : ValueRep c) : Rep c (Array Value × Store) where
  holds xs t := future s xs.2 ∧ ∃ x, xs.1 = #[x] ∧ P.holds (x, xs.2) t
  expand _ _ _ red h := by
    obtain ⟨hs, x, hx, hp⟩ := h
    exact ⟨hs, x, hx, P.expand red hp⟩

theorem Realizes.app {args : Array Code}
    (fn : Realizes (Arrow p future P Q) (debit s) (eval p depth env x) (ρ.read b))
    (arg : ∀ v s', (Arrow p future P Q).holds (v, s') (ρ.read b) →
      Realizes (Singleton future s' P) s' (evalArgs p depth env args) (ρ.read a)) :
    Realizes Q s (eval p (depth+1) env (.app x args)) (ρ.read (.app b a)) := by
  intro hf
  have hs := (NoRefuel.eval _ _ _ _).start hf
  rw [eval_app] at hf ⊢
  simp only [bind_eq, tick_pos s hs, ite_true] at hf ⊢
  have hs₂ := (NoRefuel.apply _ _ _ _).start hf
  have hfn := fn ((NoRefuel.evalArgs _ _ _ _).start hs₂)
  obtain ⟨later, v, hv, harg⟩ := arg _ _ hfn hs₂
  unfold debit at hv
  rw [hv] at hf ⊢
  exact Rep.app hfn harg ⟨later, depth, rfl, hf⟩

theorem Realizes.bind {R : Rep c (α × Store)} {S : Rep c (β × Store)}
    {m : EvalM α} {k : α → EvalM β}
    (h : Realizes R s m t) (spent : ∀ x, NoRefuel (k x))
    (next : ∀ x s', R.holds (x, s') t → Realizes S s' (k x) u) :
    Realizes S s (m >>= k) u := by
  intro hf
  rw [bind_eq] at hf ⊢
  exact next _ _ (h ((spent _).start hf)) hf

theorem Realizes.tick {m : EvalM Value} (h : Realizes P (debit s) m t) :
    Realizes P s (do unless ← tick do return .stuck `fuel
                     m) t := by
  intro hf
  by_cases hs : s.left = 0
  · simp only [bind_eq, tick_zero s hs, Bool.false_eq_true, ite_false] at hf
    exact False.elim (hf hs)
  · simp only [bind_eq, tick_pos s hs, ite_true] at hf ⊢
    exact h hf

abbrev Fields := Array Value → Store → List Spec.Term → Prop

def Constructor (c : Context) (n : Name) (tag : Nat) (fields : Fields) : ValueRep c :=
  Rep.ctor c n fun x fs => ∃ vs, x.1 = .ctor n tag vs ∧ fields vs x.2 fs

variable {n ind : Name} {tag i : Nat} {fields : Fields}

theorem Realizes.proj {info : ConstructorVal}
    (obj : Realizes (Constructor c n tag fields) (debit s) (demand p depth env x) t)
    (lookup : c.env.find? n = some (.ctorInfo info)) (htype : info.induct = ind)
    (select : ∀ vs s' fs, fields vs s' fs →
      ∃ u, fs[i]? = some u ∧ P.holds (vs[i]?.getD (.stuck ind), s') u) :
    Realizes P s (eval p (depth+1) env (.proj ind i x)) (.proj ind i t) := by
  rw [eval.eq_def]
  apply Realizes.tick
  simp only [exposeSlot_demand]
  refine Realizes.bind obj ?_ ?_
  · intro v
    split
    · exact .pure _
    · split <;> exact .pure _
  · intro v s' h _
    obtain ⟨fs, hv, vs, heq, hfields⟩ := h
    change v = .ctor n tag vs at heq
    subst v
    obtain ⟨u, hi, hu⟩ := select vs s' fs hfields
    exact P.expand (Reduces.proj hv lookup htype hi) hu

theorem Realizes.cases {ctors : Array Name} {alts : Array Code} {branch : List Spec.Term → Spec.Term}
    (obj : Realizes (Constructor c n tag fields) (debit s) (demand p depth env x) t)
    (lookup : ctors[tag]? = some n)
    (reduce : ∀ fs, Returns c t [] (.ctor n fs) → Reduces c u (branch fs))
    (body : ∀ vs s' fs, fields vs s' fs →
      Realizes P s' (eval p depth (extend env vs) alts[tag]!) (branch fs)) :
    Realizes P s (eval p (depth+1) env (.cases ind x ctors alts)) u := by
  rw [eval.eq_def]
  apply Realizes.tick
  simp only [exposeSlot_demand]
  refine Realizes.bind obj ?_ ?_
  · intro v
    repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
  · intro v s' h
    obtain ⟨fs, hv, vs, heq, hfields⟩ := h
    change v = .ctor n tag vs at heq
    subst v
    obtain ⟨index, _⟩ := Array.getElem?_eq_some_iff.mp lookup
    simp only [index, ite_true]
    exact (body vs s' fs hfields).expand (reduce fs hv)

def Answer (c : Context) : ValueRep c where
  holds x t :=
    match x.1 with
    | .ctor ``Bool.true .. => Returns c t [] (.ctor ``Bool.true [])
    | .ctor ``Bool.false .. => Returns c t [] (.ctor ``Bool.false [])
    | _ => True
  expand _ _ x red h := by
    split at h <;> first | trivial | exact red h

def initial (p : Program) (fuel : Nat) (profile : Bool) : Store :=
  { left := fuel, state := {p.state with decls := p.decls}
    calls := if profile then .replicate p.decls.size 0 else #[] }

/-- A compiler proof must establish `main` for the emitted program. -/
theorem run_sound {e : Expr} {fuel : Nat} {profile : Bool} {depth : Nat}
    (closed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (main : Realizes (Forced p (executionDepth fuel depth) (Answer c)) (initial p fuel profile)
      (eval p (executionDepth fuel depth) #[] p.main) (Spec.term e))
    (defined : (run p fuel profile depth).answer ≠ .undef) :
    ∃ n, Spec.evalBool c.env e n c.limit = (run p fuel profile depth).answer := by
  have check := main.forceResult
  unfold Realizes initial at check
  unfold run execute executeFrom at defined ⊢
  simp only [StateT.run] at defined ⊢
  generalize ((eval p (executionDepth fuel depth) #[] p.main >>= force p (executionDepth fuel depth)) _) = out at check defined ⊢
  rcases out with ⟨v, s'⟩
  by_cases h : s'.left = 0
  · simp [h] at defined
  specialize check h
  simp only [Answer] at check
  simp only [beq_iff_eq, h, ite_false] at defined ⊢
  split at check
  · exact check.evalBool closed
  · exact check.evalBool closed
  · split at defined <;> exfalso <;> solve_by_elim

end Lean.Kernel.VM.Refinement
