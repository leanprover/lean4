/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ArrayUpdate
import all Lean.Kernel.VM.Refinement.Vector
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec

/-! Relate the three runtime arguments of an array or vector update. -/

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {s : Store} {id arity : Nat} {ty data : ScalarType}
  {n : Name} {env vs : Array Value} {x y w : Code}

theorem Arguments.trailing (c : Context) {post : Array Value → Store → Prop} {k : Nat}
    (valid : Produced p s.constants s.memo) (strict : Strict vs)
    (done : ∀ u, Produced p u.constants u.memo → Strict (vs ++ Array.replicate k .erased) →
      post (vs ++ Array.replicate k .erased) u) :
    Arguments p env post s vs (List.replicate k .erased) := by
  induction k generalizing s vs with
  | zero =>
    simp at done
    exact .nil (done s valid strict)
  | succ k ih =>
    rw [List.replicate_succ]
    refine Arguments.erased c valid strict ?_
    intro u valid strict
    apply ih valid strict
    rw [Array.replicate_succ', ← Array.append_assoc, Array.append_singleton] at done
    exact done

theorem Arguments.update {t b z out : Spec.Term} {k : Nat}
    (op : Value → Value → Value → Value)
    (valid : Produced p s.constants s.memo) (strict : Strict vs)
    (len : vs.size + 3 + k = arity)
    (base : Ready c p env x data t) (index : Ready c p env y .nat b)
    (item : Ready c p env w ty z)
    (result : ∀ ⦃v j r u⦄, (data.rep c).holds (v,u) t → (NatRep c).holds (j,u) b →
      (ty.rep c).holds (r,u) z → (data.rep c).holds (op v j r,u) out)
    (impl : ∀ ⦃f⦄, builtin? n = some f → ∀ v j r,
      f.run ((((vs.push v).push j).push r) ++ Array.replicate k .erased) = op v j r) :
    Arguments p env (InputsOk c p n arity data out) s vs (x :: y :: w :: List.replicate k .erased) := by
  refine Arguments.scalar base valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar index valid strict ?_
  intro j _ valid strict hj
  refine Arguments.scalar item valid strict ?_
  intro r _ valid strict hr
  refine Arguments.trailing c valid strict ?_
  intro u valid strict
  refine ⟨by simpa using len, strict, valid, ?_⟩
  intro f hf
  rw [impl hf]
  exact result (ScalarType.restate hv u) (ScalarType.restate (ty := .nat) hj u) (ScalarType.restate hr u)

variable {Γ : List Slot} {a t b z k : Expr} {u : Level}

theorem NatCode.update (link : GeneralLink p id n 4)
    (which : n = ``Array.set! ∨ n = ``Array.setIfInBounds) (ok : Update.check c n)
    (base : NatCode c p Γ x t (.array ty)) (index : NatCode c p Γ y b .nat)
    (item : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,x,y,w])
      (.app (.app (.app (.app (.const n [u]) a) t) b) z) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.update (k := 0) (Update.write n) valid strict rfl (base.ready limit slots) (index.ready limit slots)
    (item.ready limit slots) ?_ ?_
  · exact fun _ _ _ _ hv hi hx => Update.scalar n ok limit (ρ.read_closed a) (ρ.read_closed t)
      (ρ.read_closed b) (ρ.read_closed z) hv hi hx
  · intro f hf v j r
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl

theorem NatCode.vectorUpdate (link : GeneralLink p id n 5)
    (which : n = ``Vector.set! ∨ n = ``Vector.setIfInBounds) (ok : Update.checkVector c n)
    (base : NatCode c p Γ x t (Vec.rep ty)) (index : NatCode c p Γ y b .nat)
    (item : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,.erased,x,y,w])
      (.app (.app (.app (.app (.app (.const n [u]) a) k) t) b) z) (Vec.rep ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.erased c valid strict ?_
  intro _ valid strict
  refine Arguments.update (k := 0) (Update.write n) valid strict rfl (base.ready limit slots) (index.ready limit slots)
    (item.ready limit slots) ?_ ?_
  · exact fun _ _ _ _ hv hi hx => Update.vectorScalar ok limit (ρ.read_closed a) (ρ.read_closed k)
      (ρ.read_closed t) (ρ.read_closed b) (ρ.read_closed z) hv hi hx
  · intro f hf v j r
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl

theorem NatCode.vectorSet {h : Expr} (link : GeneralLink p id ``Vector.set 6)
    (ok : Update.checkVectorSet c)
    (base : NatCode c p Γ x t (Vec.rep ty)) (index : NatCode c p Γ y b .nat)
    (item : NatCode c p Γ w z ty) :
    NatCode c p Γ (.call id #[.erased,.erased,x,y,w,.erased])
      (.app (.app (.app (.app (.app (.app (.const ``Vector.set [u]) a) k) t) b) z) h) (Vec.rep ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.erased c valid strict ?_
  intro _ valid strict
  refine Arguments.update (k := 1) Update.writeChecked valid strict rfl (base.ready limit slots)
    (index.ready limit slots) (item.ready limit slots) ?_ ?_
  · exact fun _ _ _ _ hv hi hx => Update.vectorSet ok (ρ.read_closed a) (ρ.read_closed k)
      (ρ.read_closed t) (ρ.read_closed b) (ρ.read_closed z) (ρ.read_closed h) hv hi hx
  · intro f hf v j r
    exact ArrayEdit.linked hf rfl

end Lean.Kernel.VM.Refinement
