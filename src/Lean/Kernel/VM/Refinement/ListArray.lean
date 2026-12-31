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
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Array and list conversion preserves the source spine and its element representations. -/

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {ty : ScalarType}
  {name : Name} {Γ : List Slot} {a t : Expr} {x : Code} {u : Level}

theorem unpackList {v : Value} {xs : List Value} {r : Option Value} (layout : Chunk.Layout v xs r)
    (acc : Array Value) (small : acc.size ≤ maxItems) :
    (arrayOfList v acc = .array (acc ++ xs.toArray) ∧ acc.size + xs.length ≤ maxItems ∧ r = none) ∨
    arrayOfList v acc = .stuck ``Array.mk := by
  induction layout generalizing acc with
  | nil =>
    left
    rw [arrayOfList]
    simp [Value.consView,small]
  | blocked => exact .inr (by rw [arrayOfList]; rfl)
  | @cons x xs v tail r head _ ih =>
    rw [arrayOfList,head]
    simp only
    by_cases h : acc.size < maxItems
    · have step := ih (acc.push x) (by simpa)
      rw [dite_eq_left h]
      have eq : acc ++ (x::xs).toArray = acc.push x ++ xs.toArray := by
        apply Array.toList_inj.mp
        simp
      rw [eq, List.length_cons, show acc.size + (xs.length + 1) = (acc.push x).size + xs.length by
        simp; omega]
      exact step
    · exact .inr (by rw [dite_eq_right h])

theorem packArray (xs : Array Value) : listOfArray xs = packList xs.toList := by
  simp [listOfArray, packList, ← Array.foldr_toList]

theorem NatCode.toArray (link : GeneralLink p id name 2)
    (which : name = ``Array.mk ∨ name = ``List.toArray) (ok : Packed.checkArray c name)
    (src : NatCode c p Γ x t (.chunk ty)) : NatCode c p Γ (.call id #[.erased,x])
      (.app (.app (.const name [u]) a) t) (.array ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (src.ready limit slots) valid strict ?_
  intro v store valid strict hv
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  have eq : f.run #[.erased,v] = arrayOfList v := by
    rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl
  change (StoredArrayRep (ty.rep c)).holds (f.run #[.erased,v],store) _
  rw [eq]
  obtain ⟨vs,r,layout,items⟩ := Chunk.expose hv
  rcases unpackList layout #[] (Nat.zero_le _) with ⟨read,small,rfl⟩|stuck
  · rw [read, Array.empty_append]
    exact Packed.array (ρ := ρ) (t := t) (u := u) (a := a) (xs := vs.toArray) ok
      (by simpa [Packed.Cells, Packed.Spine] using items) (by simpa using small) store
  · rw [stuck]
    exact .inr ⟨_,rfl⟩

theorem arrayElements {v : Value} (ok : ArrayOps.toList c.model)
    (ρ : Locals) (base : (StoredArrayRep (ty.rep c)).holds (v,s) (ρ.read t))
    {xs : Array Value} (eq : v = .array xs) :
    (ListRep (ty.rep c)).holds (listOfArray xs,s)
      (ρ.read (.app (.app (.const ``Array.toList [u]) a) t)) := by
  subst v
  obtain ⟨ys,he,_,arr⟩|⟨why,he⟩ := base
  case inr => contradiction
  change Value.array xs = .array ys at he
  cases he
  exact .inl ⟨_,packArray _,fun u => ArrayEdit.project ok (ρ.read_closed a) (ρ.read_closed t)
    (arrayIndependent ty.independent arr u)⟩

theorem listProjection {result : Expr}
    (fields : ∀ xs, p.fields? ``Array (.array xs) = some (``Array.mk, #[listOfArray xs]))
    (stuck : ∀ reason, p.fields? ``Array (.stuck reason) = none)
    (view : ∀ (ρ : Locals) (xs : Array Value) (s : Store),
      (StoredArrayRep (ty.rep c)).holds (.array xs,s) (ρ.read t) →
      (ListRep (ty.rep c)).holds (listOfArray xs,s) (ρ.read result))
    (src : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.proj ``Array 0 x) result (.list ty) := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  rw [eval.eq_def]
  simp only [exposeSlot_demand]
  apply Realizes.tick
  refine Realizes.bind (Realizes.demandOfEval (ty := .array ty) valid
    (src.ready limit slots)) ?_ ?_
  · intro v
    split
    · exact .pure _
    · split <;> exact .pure _
  intro v store hv _
  obtain ⟨h, prev⟩ := hv
  rcases h with ⟨xs, eq, small, arr⟩ | ⟨why, eq⟩
  · change v = .array xs at eq
    subst v
    simp only [fields]
    exact ⟨view ρ xs store (.inl ⟨xs,rfl,small,arr⟩),prev⟩
  · change v = .stuck why at eq
    subst v
    simp only [stuck]
    exact ⟨(ScalarType.list ty).stuck _ _ _ _,prev⟩

theorem NatCode.listProj (fields : ∀ xs, p.fields? ``Array (.array xs) = some (``Array.mk, #[listOfArray xs]))
    (stuck : ∀ reason, p.fields? ``Array (.stuck reason) = none)
    (ok : ArrayOps.toList c.model) (src : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.proj ``Array 0 x) (.app (.app (.const ``Array.toList [u]) a) t) (.list ty) :=
  listProjection fields stuck (fun ρ _ _ base =>
    arrayElements (ty := ty) (t := t) (u := u) (a := a) ok ρ base rfl) src

theorem NatCode.projectArray {info : ConstructorVal}
    (fields : ∀ xs, p.fields? ``Array (.array xs) = some (``Array.mk, #[listOfArray xs]))
    (stuck : ∀ reason, p.fields? ``Array (.stuck reason) = none)
    (lookup : c.env.find? ``Array.mk = some (.ctorInfo info)) (ind : info.induct = ``Array)
    (src : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.proj ``Array 0 x) (.proj ``Array 0 t) (.list ty) := by
  refine listProjection fields stuck ?_ src
  intro ρ xs s base
  obtain ⟨ys,he,_,arr⟩|⟨why,he⟩ := base
  case inr => contradiction
  change Value.array xs = .array ys at he
  cases he
  refine .inl ⟨_,packArray _,fun u => ?_⟩
  obtain ⟨ts,ret,ys,item,eq,rfl,_,spine⟩ := arrayIndependent ty.independent arr u
  cases eq
  exact spine.lift fun _ h => (Reduces.proj (i := 0) (u := item) ret lookup ind rfl (Returns.of_gives h)).gives

theorem NatCode.toList (link : GeneralLink p id ``Array.toList 2)
    (ok : ArrayOps.toList c.model) (src : NatCode c p Γ x t (.array ty)) :
    NatCode c p Γ (.call id #[.erased,x]) (.app (.app (.const ``Array.toList [u]) a) t) (.list ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (src.ready limit slots) valid strict ?_
  intro v store valid strict hv
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  rcases hv with ⟨xs,eq,small,arr⟩|⟨why,eq⟩
  · change v = .array xs at eq
    subst v
    change (ListRep (ty.rep c)).holds (f.run #[.erased,.array xs],store) _
    rw [show f.run #[.erased,.array xs] = listOfArray xs from ArrayEdit.linked hf rfl]
    exact arrayElements (ty := ty) (t := t) (u := u) (a := a) ok ρ (.inl ⟨xs,rfl,small,arr⟩) rfl
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩


end Lean.Kernel.VM.Refinement
