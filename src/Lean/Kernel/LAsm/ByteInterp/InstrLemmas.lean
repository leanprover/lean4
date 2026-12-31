/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Instr

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp

theorem hotOp_wf_call_iff {fns : Array FnMeta} {curFnIdx entry codeLen numSlots retCount : Nat}
    {fnIdx : UInt32} {argBase retBase : Slot} :
    HotOp.wf fns curFnIdx entry codeLen numSlots retCount (.call fnIdx argBase retBase) = true ↔
      ∃ h : fnIdx.toNat < fns.size, fnIdx.toNat < curFnIdx ∧
        argBase.toNat + (fns[fnIdx.toNat]'h).arity.toNat ≤ numSlots ∧
        retBase.toNat + (fns[fnIdx.toNat]'h).retCount.toNat ≤ numSlots := by
  dsimp only [HotOp.wf]
  split <;> grind

theorem codeSliceAt_get? {code : Array Instr} {base : Nat} {ins : List Instr}
    (h : CodeSliceAt code base ins) {i : Nat} (hi : i < ins.length) :
    code[base + i]? = some (ins[i]'hi) := by
  rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) h.bound)]
  rw [h.getEq i hi]

theorem codeSliceAt_singleton_get? {code : Array Instr} {base : Nat} {x : Instr}
    (h : CodeSliceAt code base [x]) : code[base]? = some x := by
  simpa using codeSliceAt_get? h (i := 0) (by simp)

theorem codeSliceAt_append_left {code : Array Instr} {base : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code base (xs ++ ys)) : CodeSliceAt code base xs :=
  ⟨by have := h.bound; grind, fun i hi => by have := h.getEq i (by grind); grind⟩

theorem codeSliceAt_append_right {code : Array Instr} {base : Nat} {xs ys : List Instr}
    (h : CodeSliceAt code base (xs ++ ys)) : CodeSliceAt code (base + xs.length) ys :=
  ⟨by have := h.bound; grind, fun i hi => by have := h.getEq (xs.length + i) (by grind); grind⟩

theorem codeSliceAt_cons_head? {code : Array Instr} {base : Nat} {x : Instr} {xs : List Instr}
    (h : CodeSliceAt code base (x :: xs)) : code[base]? = some x := by
  have h0 := codeSliceAt_get? h (i := 0) (by simp)
  simpa using h0

theorem codeSliceAt_cons_tail {code : Array Instr} {base : Nat} {x : Instr} {xs : List Instr}
    (h : CodeSliceAt code base (x :: xs)) : CodeSliceAt code (base + 1) xs := by
  simpa using codeSliceAt_append_right (xs := [x]) (ys := xs) h

theorem codeSliceAt_mono_array {code₁ code₂ : Array Instr} {base : Nat} {ins : List Instr}
    (h : CodeSliceAt code₁ base ins) (hsz : code₁.size ≤ code₂.size)
    (heq : ∀ (k : Nat) (hk : k < code₁.size),
      code₂[k]'(Nat.lt_of_lt_of_le hk hsz) = code₁[k]'hk) :
    CodeSliceAt code₂ base ins :=
  ⟨Nat.le_trans h.bound hsz, fun i hi =>
    (heq (base + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) h.bound)).trans
      (h.getEq i hi)⟩

theorem codeSliceAt_self_append (a : Array Instr) (ins : List Instr) :
    CodeSliceAt (a ++ ins.toArray) a.size ins :=
  ⟨by simp, fun i hi => by simp [Array.getElem_append_right (by omega : a.size ≤ a.size + i)]⟩

end Lean.Kernel.LAsm.ByteInterp
