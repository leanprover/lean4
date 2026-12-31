/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Memo
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Memo
import all Lean.Kernel.VM.Spec

/-!
A memoized function may have many source calls with the same argument values.
A hit can use the proof for the current source call at the earlier execution.
The representation of the result must be independent of the store.
-/

namespace Lean.Kernel.VM.Refinement

variable {c : Context} {P : ValueRep c} {p : Program} {s : Store} {m : Memo.Table}
  {t : Spec.Term} {id i d : Nat} {xs : Std.HashMap Nat Value} {env : Array Value} {code : Code} {v : Value}

theorem Produced.valid (h : Produced p xs m) :
    Memo.Valid (fun id env v => ∃ code s u d, MemoBody p id code ∧
      Produced p s.constants s.memo ∧ eval p d env code s = (v, u) ∧ u.left ≠ 0) m := by
  induction h with
  | initial => exact Memo.Valid.empty
  | touch _ ih => exact ih.touch
  | save _ _ _ _ _ _ _ ih => exact ih
  | memoSave decl before ran live _ _ ih =>
    exact ih.insert ⟨_, _, _, _, decl, before, ran, live⟩

def CorrectMemo (p : Program) (env : Array Value) (code : Code) (P : ValueRep c) (t : Spec.Term) :=
  ∀ d s, Produced p s.constants s.memo → Realizes (Remember p P) s (eval p d env code) t

theorem Produced.memoHit {j : Nat} (valid : Produced p xs m) (decl : MemoBody p id code)
    (found : Memo.find? m i id env (Memo.key id env) = some (j,v)) (body : CorrectMemo p env code P t)
    (indep : Independent P) (s : Store) : P.holds (v, s) t := by
  obtain ⟨other, prev, post, k, linked, h, ran, live⟩ := valid.valid.hit found
  cases linked.2.symm.trans decl.2
  have result := body k prev h
  unfold Realizes at result
  rw [ran] at result
  exact indep (result live).1 s

theorem Realizes.memo (valid : Produced p s.constants s.memo) (decl : MemoBody p id code)
    (body : CorrectMemo p env code P t) (indep : Independent P) :
    Realizes (Remember p P) s (eval p (d+1) env (.memo id code)) t := by
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  simp only at live ⊢
  generalize Memo.index id env = i at live ⊢
  have prev : Produced p (debit s).constants (debit s).memo := valid
  simp only [get_bind_eq] at live ⊢
  cases hit : Memo.find? (debit s).memo i id env (Memo.key id env) with
  | some pair =>
    obtain ⟨j,v⟩ := pair
    simp only
    exact ⟨prev.memoHit decl hit body indep _, prev.touch⟩
  | none =>
    simp only [hit, bind_eq] at live ⊢
    have result := body d (debit s) prev
    unfold Realizes at result
    generalize ran : eval p d env code (debit s) = out at result live ⊢
    obtain ⟨v,u⟩ := out
    have hu : u.left ≠ 0 := live
    obtain ⟨h, after⟩ := result hu
    have saved := Produced.memoSave (i := i) decl prev ran hu after
    exact ⟨indep h _, saved⟩

theorem NatCode.memo {Γ e ty} (decl : MemoBody p id code) (src : NatCode c p Γ code e ty) :
    NatCode c p Γ (.memo id code) e ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  exact Realizes.memo valid decl (src.ready limit slots) ty.independent

end Lean.Kernel.VM.Refinement
