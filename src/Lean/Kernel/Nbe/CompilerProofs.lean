/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Character
import all Lean.Kernel.Nbe.Stream
import all Lean.Kernel.Nbe.ByteFold
import Init.ByCases
import Init.Data.Array.Bootstrap
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Numeric
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe.Plan
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.BuiltinProofs
import all Lean.Kernel.Nbe.Machine

/-!
Correctness of the constant compiler. `projection_eq` justifies direct projection,
and `resolve_eq` relates cached code to unfolding a constant in the abstract machine.
-/

namespace Lean.Kernel.Nbe.Fast

open Machine

theorem KnownCtor.project_eq {ctx : Context} {s : Name} (c : KnownCtor ctx s)
    (i : Nat) (args : Args) : c.project i args = Machine.project ctx s i args := by
  funext v
  cases v <;> try rfl
  case ctor name fields =>
    simp only [KnownCtor.project]
    split
    · rename_i h
      obtain ⟨info, he, hi⟩ := c.ok
      rw [← beq_iff_eq.mp h]
      simp only [Machine.project, he, hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases fields[i]? <;> rfl
    · rfl

theorem projection_eq (ctx : Context) (budget : Nat) (e : Expr) (locals : Array Closure)
    (args : Args) (p : Projection) (h : projection? budget e = some p)
    (c : KnownCtor ctx p.typeName) :
    p.apply ctx args c = enter ctx e locals args := by
  induction budget generalizing e locals args p with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case lam _ _ body _ =>
      unfold projection? at h
      split at h
      · cases h
        cases args <;> simp [Projection.apply, enter, close, local?, KnownCtor.project_eq]
      · cases hb : projection? n body with
        | none => simp [hb] at h
        | some q =>
          simp only [hb, Option.map_some, Option.some.injEq] at h
          subst p
          cases args with
          | nil => rfl
          | cons x xs =>
            simp only [enter, Projection.apply, List.drop_succ_cons]
            exact ih _ _ xs q hb c

theorem compileRec_eq (ctx : Context) (r : RecursorVal) (args : Args) :
    (compileRec ctx r).run args = reduceRec ctx r args := by
  simp only [compileRec, reduceRec, Id.run, pure, Pure.pure]
  by_cases h : r.getMajorIdx < args.length
  · rw [List.getElem?_eq_getElem h]
    cases recInduct? ctx r with
    | none => rfl
    | some ind =>
      simp only [Code.run]
      rw [List.drop_eq_getElem_cons h, Soundness.index_eq]
      rfl
  · have hl := Nat.le_of_not_gt h
    cases recInduct? ctx r <;> simp [Code.run, List.drop_eq_nil_of_le hl, hl]

theorem compileBody_eq (ctx : Context) (e : Expr) (args : Args) :
    (compileBody ctx e).run args = .eval (.mk e #[]) args := by
  unfold compileBody
  repeat' first | rfl | split

theorem compileOrdinary_eq (ctx : Context) (name : Name) (arity : Nat) (args : Args) :
    (compileOrdinary ctx name arity).run args = ordinary ctx name arity args := by
  unfold compileOrdinary ordinary
  split
  · rename_i h
    rw [ordinaryWith, primitive?, h]
    rfl
  · rename_i h
    rw [ordinaryWith, primitive?, h]
    rfl
  · rename_i h
    have hp : primitive? ctx name arity = none := by rw [primitive?, h]
    split
    · rename_i hf
      rw [ordinaryWith, hp]
      simp [hf, Code.run]
    · rename_i info hf
      split
      · rename_i ha
        simp [ordinaryWith, hp, hf, ha, Code.run]
      · rename_i ha
        cases info <;> try rfl
        all_goals simp only [ordinaryWith, hp, hf, ha, Bool.false_eq_true, ↓reduceIte] <;> try rfl
        case recInfo r => exact compileRec_eq ctx r args
        case defnInfo d =>
          split
          · rfl
          · cases Builtin.compile? ctx d.value with
            | none =>
              cases Formula.compile? ctx d.value with
              | none => exact compileBody_eq ctx d.value args
              | some => rfl
            | some => rfl
        all_goals split <;> rfl

theorem compileBase_eq (ctx : Context) (name : Name) (arity : Nat) (args : Args) :
    (compileBase ctx name arity).run args = constantBase ctx name arity args := by
  unfold compileBase constantBase
  have he : (compileOrdinary ctx name arity).run = ordinary ctx name arity :=
    funext (compileOrdinary_eq ctx name arity)
  cases specialized? ctx name arity
  case some => rfl
  dsimp only
  cases Derive.TreeRec.detect? ctx.env ctx.maxBytes name arity
  case some => rfl
  dsimp only
  split
  · exact congrArg (fun slow => DecideNat.apply ctx (Thunk.mk fun _ => Character.checkDecision ctx) slow args) he
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · simp only [Code.run, he]
  split
  · simp only [Code.run, he]
  cases Derive.Search.detect? ctx.env ctx.maxBytes name arity
  case some => rfl
  dsimp only
  cases Derive.SortLoop.detect? ctx.env ctx.maxBytes name arity
  case some => rfl
  dsimp only
  cases Derive.Merge.detect? ctx.env ctx.maxBytes name arity
  case some => rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · simp only [Code.run, he]
  split
  · simp only [Code.run, he]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases Derive.Loop.detect? ctx.env ctx.maxBytes name arity
  · cases method? ctx name arity <;> cases Order.check ctx name arity <;>
      cases ByteFold.compile? ctx name arity <;> cases Numeric.compile? ctx name arity <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      first | rfl | exact compileOrdinary_eq .. | simp only [Code.run, he]
  · rename_i op
    cases op <;> rfl

theorem compile_eq (ctx : Context) (name : Name) (arity : Nat) (args : Args) :
    (compile ctx name arity).run args = constant ctx name arity args := by
  unfold compile constant
  dsimp only
  cases Machine.shortcut? ctx name arity with
  | none => exact compileBase_eq ..
  | some op => exact congrArg (fun slow => op slow args) (funext (compileBase_eq ctx name arity))

theorem resolve_eq {ctx : Context} (table : Table ctx) (name : Name) (arity : Nat) (args : Args) :
    (resolve table name arity).1.run args = constant ctx name arity args := by
  simp only [resolve]
  repeat' first | exact compile_eq .. | split
  all_goals
    rename_i he _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2, he]
    exact compile_eq ..

end Lean.Kernel.Nbe.Fast
