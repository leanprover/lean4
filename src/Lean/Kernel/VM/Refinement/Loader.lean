/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init
import all Lean.Expr
import all Lean.Kernel.VM.Run

/-! Loading a block preserves previous declarations and resolved blocks. -/

namespace Lean.Kernel.VM.Refinement.Linker
open Lean

structure Earlier (x y : Array Decl) : Prop where
  size : x.size ≤ y.size
  get : ∀ i, i < x.size → x[i]! = y[i]!

namespace Earlier
variable {x y z : Array Decl}

theorem refl (x) : Earlier x x := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem trans (h : Earlier x y) (k : Earlier y z) : Earlier x z :=
  ⟨Nat.le_trans h.size k.size, fun i hi => (h.get i hi).trans (k.get i (Nat.lt_of_lt_of_le hi h.size))⟩

theorem push (h : Earlier x y) (d : Decl) : Earlier x (y.push d) := by
  apply h.trans
  constructor
  · simp
  · intro i hi
    have le : i < (y.push d).size := by simp; omega
    rw [getElem!_pos y i hi, getElem!_pos (y.push d) i le, Array.getElem_push_lt hi]

theorem append (h : Earlier x y) (ds : Array Decl) : Earlier x (y ++ ds) := by
  apply h.trans
  constructor
  · simp
  · intro i hi
    have le : i < (y ++ ds).size := by simp; omega
    rw [getElem!_pos y i hi, getElem!_pos (y ++ ds) i le, Array.getElem_append_left hi]

theorem set (h : Earlier x y) (i : Nat) (d : Decl) (le : x.size ≤ i) :
    Earlier x (y.set! i d) := by
  constructor
  · simpa using h.size
  · intro j hj
    rw [h.get j hj]
    have hj' := Nat.lt_of_lt_of_le hj h.size
    have ne : i ≠ j := by omega
    simp [Array.set!, Array.setIfInBounds]
    split <;> simp [hj', ne, Array.getElem_set_ne]
end Earlier

structure Extends (x y : Table) : Prop where
  decls : Earlier x.decls y.decls
  blocks : ∀ (i : Nat) b, x.blocks[i]? = some b → y.blocks[i]? = some b

theorem Extends.refl (x) : Extends x x := ⟨.refl _, fun _ _ h => h⟩

theorem Extends.trans {x y z} (h : Extends x y) (k : Extends y z) : Extends x z :=
  ⟨h.decls.trans k.decls, fun i b e => k.blocks i b (h.blocks i b e)⟩

def Loader (p : Program) := p.state.frozen = false ∧
  ∀ (id k : Nat) (e : Expr) (s : Table), s.blocks[id]? = none →
    let t := p.load id k e s.decls.size s
    Extends s t ∧ ∃ body, t.blocks[id]? = some body

end Lean.Kernel.VM.Refinement.Linker
