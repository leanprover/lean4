/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Memo
import all Lean.Kernel.VM.Spec

/-!
Each cache entry comes from a live execution in the same program, with
both caches valid. A constant is identified by its declaration index. A memoized call
also records its arguments and the code at the corresponding declaration.
-/

namespace Lean.Kernel.VM.Refinement

def Nullary (p : Program) (i : Nat) (body : Code) :=
  i < p.decls.size ∧ p.decls[i]!.arity = 0 ∧ p.decls[i]!.op = .body body

def ZeroArity (p : Program) (i : Nat) :=
  i < p.decls.size ∧ p.decls[i]!.arity = 0

def MemoBody (p : Program) (i : Nat) (body : Code) :=
  i < p.decls.size ∧ p.decls[i]!.op = .body (.memo i body)

inductive Produced (p : Program) : Std.HashMap Nat Value → Memo.Table → Prop where
  | initial : Produced p {} {}
  | save {i s s' v d} (decl : ZeroArity p i)
      (before : Produced p s.constants s.memo)
      (run : invoke p d i #[] s = (v, s')) (live : s'.left ≠ 0)
      (concrete : ∀ j, v ≠ .thunk j) (after : Produced p s'.constants s'.memo) :
      Produced p (s'.constants.insert i v) s'.memo
  | touch {xs m i} (h : Produced p xs m) : Produced p xs (Memo.touch m i)
  | memoSave {id env code s u v d i} (decl : MemoBody p id code)
      (before : Produced p s.constants s.memo)
      (ran : eval p d env code s = (v, u)) (live : u.left ≠ 0)
      (after : Produced p u.constants u.memo) :
      Produced p u.constants (Memo.insert u.memo i id env v)

variable {p : Program} {s : Store} {xs : Std.HashMap Nat Value} {m : Memo.Table} {i : Nat} {body : Code}
  {c : Context} {P : ValueRep c} {t : Spec.Term}

theorem Produced.read (h : Produced p xs m) (i : Nat) :
    xs.getD i .erased = .erased ∨
    ∃ (s s' : Store) (d : Nat), Produced p s.constants s.memo ∧
      invoke p d i #[] s = (xs.getD i .erased, s') ∧ s'.left ≠ 0 ∧
      ∀ j, xs.getD i .erased ≠ .thunk j := by
  induction h with
  | initial => simp
  | touch _ ih | memoSave _ _ _ _ _ _ ih => exact ih
  | @save j prev post v k hd before run live concrete after _ ih =>
    rw [Std.HashMap.getD_insert]
    split
    · rename_i eq
      obtain rfl := beq_iff_eq.mp eq
      exact .inr ⟨prev, post, k, before, run, live, concrete⟩
    · exact ih

def Remember (p : Program) (P : ValueRep c) : ValueRep c where
  holds result t := P.holds result t ∧ Produced p result.2.constants result.2.memo
  expand _ _ _ red h := ⟨P.expand red h.1, h.2⟩

def Independent (P : ValueRep c) :=
  ∀ ⦃v s t⦄, P.holds (v, s) t → ∀ s', P.holds (v, s') t

def Cacheable (P : ValueRep c) :=
  ∀ ⦃v s t⦄, (∀ j, v ≠ .thunk j) → P.holds (v,s) t → ∀ u, P.holds (v,u) t

theorem Independent.cacheable (h : Independent P) : Cacheable P := fun _ _ _ _ hv => h hv

def CorrectBody (p : Program) (P : ValueRep c) (body : Code) (t : Spec.Term) :=
  ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (eval p d #[] body) t

def CorrectConstant (p : Program) (P : ValueRep c) (i : Nat) (t : Spec.Term) :=
  ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (invoke p d i #[]) t

theorem Produced.hit (h : Produced p xs m) (present : xs.getD i .erased ≠ .erased)
    (ih : CorrectConstant p P i t) (indep : Cacheable P) (s : Store) : P.holds (xs.getD i .erased, s) t := by
  obtain ⟨s₀, s₁, d, valid, run, live, concrete⟩ := (h.read i).resolve_left present
  have result := ih d s₀ valid
  unfold Realizes at result
  rw [run] at result
  exact indep concrete (result live).1 s

def countCall (s : Store) (i : Nat) : Store :=
  if !s.calls.isEmpty then {s with calls := s.calls.modify i (· + 1)} else s

theorem countCall_constants : (countCall s i).constants = s.constants := by
  unfold countCall
  split <;> rfl

theorem countCall_memo : (countCall s i).memo = s.memo := by
  unfold countCall
  split <;> rfl

theorem invoke_body {k : Nat} {args : Array Value} (bound : i < p.decls.size)
    (h : p.decls[i]!.op = .body body) :
    invoke p (k+1) i args s = eval p k args body (countCall s i) := by
  rw [invoke.eq_def]
  simp only [get_bind_eq, entry_eq p _ i bound, h, countCall]
  split <;> rfl

theorem Realizes.invokeCached {d : Nat} (valid : Produced p s.constants s.memo)
    (decl : ZeroArity p i) (ih : CorrectConstant p P i t) (indep : Cacheable P) :
    Realizes (Remember p P) s (do
      let v ← invoke p d i #[]
      if v matches .thunk .. then return v
      modify fun u => {u with constants := u.constants.insert i v}
      return v) t := by
  intro live
  rw [bind_eq] at live ⊢
  have result := ih d s valid
  unfold Realizes at result
  generalize heval : invoke p d i #[] s = out at live result ⊢
  obtain ⟨v, u⟩ := out
  have ready (non : ∀ j, v ≠ .thunk j) (ok : u.left ≠ 0) :
      (Remember p P).holds (v,{ u with constants := u.constants.insert i v }) t := by
    obtain ⟨val, after⟩ := result ok
    exact ⟨indep non val _, .save decl valid heval ok non after⟩
  cases v <;> first | exact result live | exact ready (by intro j h; contradiction) live

theorem Realizes.callCached {d : Nat} (valid : Produced p s.constants s.memo)
    (decl : ZeroArity p i) (ih : CorrectConstant p P i t) (indep : Cacheable P) :
    Realizes (Remember p P) s (call p d i #[]) t := by
  rw [call.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    intro live
    simp only [entry_eq p _ i decl.1, decl.2, Array.size_empty, Nat.lt_irrefl, gt_iff_lt, ite_false, bne_self_eq_false,
      Bool.false_eq_true, get_bind_eq] at live ⊢
    split at live
    · exact Realizes.invokeCached valid decl ih indep live
    · rename_i h
      have present : s.constants.getD i .erased ≠ .erased := h
      exact ⟨valid.hit present ih indep _, valid⟩

theorem evalArgs_empty (p : Program) (d : Nat) (env : Array Value) (s : Store) :
    evalArgs p (d+1) env #[] s = (#[], s) := by
  rw [evalArgs.eq_def]
  rfl

theorem Realizes.constantValue {d : Nat} {env : Array Value} (valid : Produced p s.constants s.memo)
    (decl : ZeroArity p i) (ih : CorrectConstant p P i t) (indep : Cacheable P) :
    Realizes (Remember p P) s (eval p d env (.call i #[])) t := by
  rw [eval.eq_def]
  simp only [PackedCtor.normal, PackedCtor.finish, ← evalArgs.eq_def]
  cases d with
  | zero => exact fun live => False.elim (live rfl)
  | succ k =>
    apply Realizes.tick
    intro live
    simp only [entry_eq p _ i decl.1, ignore_get, decl.2, Array.isEmpty_empty, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, BEq.rfl, Bool.true_and, ite_true, ite_false, get_bind_eq] at live ⊢
    split at live
    · generalize h : p.decls[i]!.op = op at live ⊢
      have useCall : Realizes (Remember p P) (debit s) (do
          let vs ← evalArgs p k env #[]
          call p k i vs) t := by
        intro live
        cases k with
        | zero =>
          rw [bind_eq, evalArgs.eq_def] at live
          exact False.elim ((NoRefuel.call _ _ _ _).start live rfl)
        | succ k =>
          simp only [bind_eq, evalArgs_empty] at live ⊢
          exact Realizes.callCached valid decl ih indep live
      cases op <;> try exact useCall live
      rename_i prim key cert
      cases prim <;> exact useCall live
    · rename_i h
      have present : s.constants.getD i .erased ≠ .erased := h
      exact ⟨valid.hit present ih indep _, valid⟩

theorem Realizes.constant {d : Nat} {env : Array Value} (valid : Produced p s.constants s.memo)
    (decl : ZeroArity p i) (ih : CorrectConstant p P i t) (indep : Independent P) :
    Realizes (Remember p P) s (eval p d env (.call i #[])) t :=
  Realizes.constantValue valid decl ih indep.cacheable

theorem CorrectBody.invoke (decl : Nullary p i body)
    (ih : CorrectBody p P body t) : CorrectConstant p P i t := by
  intro k s' ok
  cases k with
  | zero =>
    rw [invoke.eq_def]
    exact fun live => False.elim (live rfl)
  | succ k =>
    unfold Realizes
    rw [invoke_body decl.1 decl.2.2]
    exact ih k (countCall s' i) (by rwa [countCall_constants, countCall_memo])

theorem Realizes.nullaryValue {d : Nat} {env : Array Value} (valid : Produced p s.constants s.memo)
    (decl : Nullary p i body) (ih : CorrectBody p P body t) (indep : Cacheable P) :
    Realizes (Remember p P) s (eval p d env (.call i #[])) t := by
  exact Realizes.constantValue valid ⟨decl.1,decl.2.1⟩ (ih.invoke decl) indep

theorem Realizes.nullary {d : Nat} {env : Array Value} (valid : Produced p s.constants s.memo)
    (decl : Nullary p i body) (ih : CorrectBody p P body t) (indep : Independent P) :
    Realizes (Remember p P) s (eval p d env (.call i #[])) t :=
  Realizes.nullaryValue valid decl ih indep.cacheable

end Lean.Kernel.VM.Refinement
