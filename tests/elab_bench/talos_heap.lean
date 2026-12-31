/-
Extracted from cajal-technologies/talos at 33d92eb2ce0c90786dfc58ee9e590e3c74079024.
Adapted on 2026-12-27 for standalone Lean benchmarks.
SPDX-License-Identifier: AGPL-3.0-only
-/
module

import all Std.Data.ExtTreeMap.Basic

/-! Talos memory separation checks on finite maps of bytes. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Std
namespace Wasm.SepLogic

structure MemoryKey where
  memId : Nat
  addr  : UInt32
  deriving DecidableEq, Ord, BEq, Repr

private theorem ord_then_eq_self (x : Ordering) : x.then .eq = x := by
  rcases x with _ | _ | _ <;> rfl

private theorem memKey_compare_eq (a b : MemoryKey) :
    compare a b = (compare a.memId b.memId).then (compare a.addr b.addr) := by
  simp only [compare, Ord.compare, instOrdMemoryKey.ord, ord_then_eq_self]

private theorem ord_gt_then (x : Ordering) : Ordering.gt.then x = .gt := rfl
private theorem ord_eq_then (x : Ordering) : Ordering.eq.then x = x := rfl
private theorem ord_lt_then (x : Ordering) : Ordering.lt.then x = .lt := rfl
private theorem ord_isLE_gt : Ordering.gt.isLE = false := rfl
private theorem ord_isLE_lt : Ordering.lt.isLE = true := rfl

private theorem then_orient {α β : Type} [Ord α] [Ord β]
    [OrientedCmp (compare (α := α))] [OrientedCmp (compare (α := β))]
    (a1 b1 : α) (a2 b2 : β) :
    (compare a1 b1).then (compare a2 b2) =
      ((compare b1 a1).then (compare b2 a2)).swap := by
  rw [OrientedCmp.eq_swap (cmp := compare (α := α)) (a := a1) (b := b1)]
  rw [OrientedCmp.eq_swap (cmp := compare (α := β)) (a := a2) (b := b2)]
  rcases compare b1 a1 with _ | _ | _ <;>
  rcases compare b2 a2 with _ | _ | _ <;>
  rfl

private theorem then_isLE_trans {α β : Type} [Ord α] [Ord β]
    [OrientedCmp (compare (α := α))]
    [TransCmp (compare (α := α))] [LawfulEqCmp (compare (α := α))]
    [TransCmp (compare (α := β))]
    (a1 b1 c1 : α) (a2 b2 c2 : β)
    (hab : ((compare a1 b1).then (compare a2 b2)).isLE = true)
    (hbc : ((compare b1 c1).then (compare b2 c2)).isLE = true) :
    ((compare a1 c1).then (compare a2 c2)).isLE = true := by
  rcases h₁ : compare a1 b1 with _ | _ | _ <;> rcases h₂ : compare b1 c1 with _ | _ | _
  · have hac := TransCmp.isLE_trans (cmp := compare (α := α)) (b := b1)
      (show (compare a1 b1).isLE = true from by rw [h₁]; exact ord_isLE_lt)
      (show (compare b1 c1).isLE = true from by rw [h₂]; exact ord_isLE_lt)
    rcases h₃ : compare a1 c1 with _ | _ | _
    · simp
    · exfalso
      have hac_eq := LawfulEqCmp.eq_of_compare (cmp := compare (α := α)) h₃
      rw [← hac_eq] at h₂
      have h1s := OrientedCmp.eq_swap (cmp := compare (α := α)) (a := a1) (b := b1)
      rw [h₁, h₂] at h1s; exact absurd h1s (by decide)
    · rw [h₃, ord_isLE_gt] at hac; exact absurd hac (by decide)
  · have heq := LawfulEqCmp.eq_of_compare (cmp := compare (α := α)) h₂
    simp [← heq, h₁]
  · simp only [h₂, ord_gt_then, ord_isLE_gt] at hbc; exact absurd hbc (by decide)
  · have heq := LawfulEqCmp.eq_of_compare (cmp := compare (α := α)) h₁
    rw [← heq] at h₂
    simp [h₂]
  · simp only [h₁, h₂, ord_eq_then] at hab hbc
    have hac : compare a1 c1 = .eq := by
      rw [(LawfulEqCmp.eq_of_compare (cmp := compare (α := α)) h₁).trans
          (LawfulEqCmp.eq_of_compare (cmp := compare (α := α)) h₂)]
      exact ReflCmp.compare_self
    rw [hac, ord_eq_then]; exact TransCmp.isLE_trans hab hbc
  · simp only [h₂, ord_gt_then, ord_isLE_gt] at hbc; exact absurd hbc (by decide)
  · simp only [h₁, ord_gt_then, ord_isLE_gt] at hab; exact absurd hab (by decide)
  · simp only [h₁, ord_gt_then, ord_isLE_gt] at hab; exact absurd hab (by decide)
  · simp only [h₁, ord_gt_then, ord_isLE_gt] at hab; exact absurd hab (by decide)

instance instOrientedCmpMemoryKey : OrientedCmp (compare (α := MemoryKey)) where
  eq_swap {a b} := by
    rw [memKey_compare_eq a b, memKey_compare_eq b a]
    exact then_orient a.memId b.memId a.addr b.addr

instance instTransCmpMemoryKey : TransCmp (compare (α := MemoryKey)) where
  isLE_trans {a b c} hab hbc := by
    rw [memKey_compare_eq] at hab hbc ⊢
    exact then_isLE_trans a.memId b.memId c.memId a.addr b.addr c.addr hab hbc

abbrev WasmHeapMap := fun V => ExtTreeMap MemoryKey V compare

def get? (t : WasmHeapMap (Option UInt8)) (k : MemoryKey) := t[k]?

def insert (t : WasmHeapMap (Option UInt8)) (k : MemoryKey) (v : Option UInt8) :=
  t.alter k (fun _ => some v)

def u64Byte (v : UInt64) (n : Nat) : UInt8 :=
  match n with
  | 0 => v.toUInt8
  | 1 => (v >>> 8).toUInt8
  | 2 => (v >>> 16).toUInt8
  | 3 => (v >>> 24).toUInt8
  | 4 => (v >>> 32).toUInt8
  | 5 => (v >>> 40).toUInt8
  | 6 => (v >>> 48).toUInt8
  | _ => (v >>> 56).toUInt8

def u32Byte (v : UInt32) (n : Nat) : UInt8 :=
  match n with
  | 0 => v.toUInt8
  | 1 => (v >>> 8).toUInt8
  | 2 => (v >>> 16).toUInt8
  | _ => (v >>> 24).toUInt8

def store32Heap (σ : WasmHeapMap (Option UInt8)) (memId : Nat) (addr value : UInt32) :
    WasmHeapMap (Option UInt8) :=
  insert
    (insert
      (insert
        (insert σ ⟨memId, addr⟩ (some (u32Byte value 0)))
        ⟨memId, addr + 1⟩ (some (u32Byte value 1)))
      ⟨memId, addr + 2⟩ (some (u32Byte value 2)))
    ⟨memId, addr + 3⟩ (some (u32Byte value 3))

def store64Heap (σ : WasmHeapMap (Option UInt8)) (memId : Nat) (addr : UInt32)
    (value : UInt64) : WasmHeapMap (Option UInt8) :=
  insert
    (insert
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert σ ⟨memId, addr⟩ (some (u64Byte value 0)))
                ⟨memId, addr + 1⟩ (some (u64Byte value 1)))
              ⟨memId, addr + 2⟩ (some (u64Byte value 2)))
            ⟨memId, addr + 3⟩ (some (u64Byte value 3)))
          ⟨memId, addr + 4⟩ (some (u64Byte value 4)))
        ⟨memId, addr + 5⟩ (some (u64Byte value 5)))
      ⟨memId, addr + 6⟩ (some (u64Byte value 6)))
    ⟨memId, addr + 7⟩ (some (u64Byte value 7))

private def swapWordsHeap : WasmHeapMap (Option UInt8) :=
  store32Heap (store32Heap ∅ 0 0 11) 0 4 22

end Wasm.SepLogic

/-! ## Decision proofs -/

namespace Wasm.SepLogic

/-! From `CodeLib.SepLogic.SmallStepAdequacyExamples`. -/

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
                ⟨0, 0 + 2⟩ (some (u32Byte 11 2)))
              ⟨0, 0 + 3⟩ (some (u32Byte 11 3)))
            ⟨0, 4⟩ (some (u32Byte 22 0)))
          ⟨0, 4 + 1⟩ (some (u32Byte 22 1)))
        ⟨0, 4 + 2⟩ (some (u32Byte 22 2)))
      ⟨0, 4 + 3⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
                  ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
                ⟨0, 0 + 2⟩ (some (u64Byte 9833440827789222417 2)))
              ⟨0, 0 + 3⟩ (some (u64Byte 9833440827789222417 3)))
            ⟨0, 0 + 4⟩ (some (u64Byte 9833440827789222417 4)))
          ⟨0, 0 + 5⟩ (some (u64Byte 9833440827789222417 5)))
        ⟨0, 0 + 6⟩ (some (u64Byte 9833440827789222417 6)))
      ⟨0, 0 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
              ⟨0, 0 + 2⟩ (some (u32Byte 11 2)))
            ⟨0, 0 + 3⟩ (some (u32Byte 11 3)))
          ⟨0, 4⟩ (some (u32Byte 22 0)))
        ⟨0, 4 + 1⟩ (some (u32Byte 22 1)))
      ⟨0, 4 + 2⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
                ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
              ⟨0, 0 + 2⟩ (some (u64Byte 9833440827789222417 2)))
            ⟨0, 0 + 3⟩ (some (u64Byte 9833440827789222417 3)))
          ⟨0, 0 + 4⟩ (some (u64Byte 9833440827789222417 4)))
        ⟨0, 0 + 5⟩ (some (u64Byte 9833440827789222417 5)))
      ⟨0, 0 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
            ⟨0, 0 + 2⟩ (some (u32Byte 11 2)))
          ⟨0, 0 + 3⟩ (some (u32Byte 11 3)))
        ⟨0, 4⟩ (some (u32Byte 22 0)))
      ⟨0, 4 + 1⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
              ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
            ⟨0, 0 + 2⟩ (some (u64Byte 9833440827789222417 2)))
          ⟨0, 0 + 3⟩ (some (u64Byte 9833440827789222417 3)))
        ⟨0, 0 + 4⟩ (some (u64Byte 9833440827789222417 4)))
      ⟨0, 0 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
          ⟨0, 0 + 2⟩ (some (u32Byte 11 2)))
        ⟨0, 0 + 3⟩ (some (u32Byte 11 3)))
      ⟨0, 4⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert
          (insert
            (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
            ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
          ⟨0, 0 + 2⟩ (some (u64Byte 9833440827789222417 2)))
        ⟨0, 0 + 3⟩ (some (u64Byte 9833440827789222417 3)))
      ⟨0, 0 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
        ⟨0, 0 + 2⟩ (some (u32Byte 11 2)))
      ⟨0, 0 + 3⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert
          (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
          ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
        ⟨0, 0 + 2⟩ (some (u64Byte 9833440827789222417 2)))
      ⟨0, 0 + 3⟩ = none := by decide

example :
    get?
      (insert (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ (some (u32Byte 11 1)))
      ⟨0, 0 + 2⟩ = none := by decide +kernel

example :
    get?
      (insert
        (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0)))
        ⟨0, 0 + 1⟩ (some (u64Byte 9833440827789222417 1)))
      ⟨0, 0 + 2⟩ = none := by decide

example : get? (insert ∅ ⟨0, 0⟩ (some (u32Byte 11 0))) ⟨0, 0 + 1⟩ = none := by decide +kernel

example : get? (insert ∅ ⟨0, 0⟩ (some (u64Byte 9833440827789222417 0))) ⟨0, 0 + 1⟩ = none := by decide

example : get? (store32Heap (store32Heap ∅ 0 0 33) 0 4 11) ⟨0, 8 + 1⟩ = none := by decide +kernel

example : get? (store32Heap (store32Heap ∅ 0 0 33) 0 4 11) ⟨0, 8 + 2⟩ = none := by decide +kernel

example : get? (store32Heap (store32Heap ∅ 0 0 33) 0 4 11) ⟨0, 8 + 3⟩ = none := by decide +kernel

example : get? (store32Heap (store32Heap ∅ 0 0 33) 0 4 11) ⟨0, 8⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 33) ⟨0, 4 + 1⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 33) ⟨0, 4 + 2⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 33) ⟨0, 4 + 3⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 33) ⟨0, 4⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 67305985) ⟨0, 8 + 1⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 67305985) ⟨0, 8 + 2⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 67305985) ⟨0, 8 + 3⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 67305985) ⟨0, 8⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 9) ⟨0, 4 + 1⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 9) ⟨0, 4 + 2⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 9) ⟨0, 4 + 3⟩ = none := by decide +kernel

example : get? (store32Heap ∅ 0 0 9) ⟨0, 4⟩ = none := by decide +kernel

example : get? swapWordsHeap ⟨0, 8 + 1⟩ = none := by decide +kernel

example : get? swapWordsHeap ⟨0, 8 + 2⟩ = none := by decide +kernel

example : get? swapWordsHeap ⟨0, 8 + 3⟩ = none := by decide +kernel

example : get? swapWordsHeap ⟨0, 8⟩ = none := by decide +kernel

example : get? ∅ ⟨0, 0 + 1⟩ = none := by decide +kernel

example : get? ∅ ⟨0, 0 + 2⟩ = none := by decide +kernel

example : get? ∅ ⟨0, 0 + 3⟩ = none := by decide +kernel

example : get? ∅ ⟨0, 0⟩ = none := by decide

example : get? ∅ ⟨0, 16 + 1⟩ = none := by decide

example : get? ∅ ⟨0, 16 + 2⟩ = none := by decide

example : get? ∅ ⟨0, 16 + 3⟩ = none := by decide

example : get? ∅ ⟨0, 16⟩ = none := by decide

/-! From `Project.FloatReinterpret.Spec`. -/

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048572 + 1⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048572 + 2⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048572 + 3⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048572⟩ = none := by decide

/-! From `Project.FloatRound.Spec`. -/

example : get? (store32Heap (store32Heap ∅ 0 1048540 0) 0 1048556 0) ⟨0, 1048572 + 1⟩ = none := by decide

example : get? (store32Heap (store32Heap ∅ 0 1048540 0) 0 1048556 0) ⟨0, 1048572 + 2⟩ = none := by decide

example : get? (store32Heap (store32Heap ∅ 0 1048540 0) 0 1048556 0) ⟨0, 1048572 + 3⟩ = none := by decide

example : get? (store32Heap (store32Heap ∅ 0 1048540 0) 0 1048556 0) ⟨0, 1048572⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048540 0) ⟨0, 1048556 + 1⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048540 0) ⟨0, 1048556 + 2⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048540 0) ⟨0, 1048556 + 3⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048540 0) ⟨0, 1048556⟩ = none := by decide

example : get? ∅ ⟨0, 1048540 + 1⟩ = none := by decide

example : get? ∅ ⟨0, 1048540 + 2⟩ = none := by decide

example : get? ∅ ⟨0, 1048540 + 3⟩ = none := by decide

example : get? ∅ ⟨0, 1048540⟩ = none := by decide

/-! From `Project.SwapElements.SwapSepLogic`. -/

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert
                    (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                    ⟨0, 0⟩ (some (u64Byte 11 0)))
                  ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
                ⟨0, 0 + 2⟩ (some (u64Byte 11 2)))
              ⟨0, 0 + 3⟩ (some (u64Byte 11 3)))
            ⟨0, 0 + 4⟩ (some (u64Byte 11 4)))
          ⟨0, 0 + 5⟩ (some (u64Byte 11 5)))
        ⟨0, 0 + 6⟩ (some (u64Byte 11 6)))
      ⟨0, 0 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert
                    (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                    ⟨0, 0⟩ (some (u64Byte 42 0)))
                  ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
                ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
              ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
            ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
          ⟨0, 0 + 5⟩ (some (u64Byte 42 5)))
        ⟨0, 0 + 6⟩ (some (u64Byte 42 6)))
      ⟨0, 0 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert
                    (store64Heap
                      (store32Heap
                        (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0)
                        0 1048572 0)
                      0 0 11)
                    ⟨0, 8⟩ (some (u64Byte 22 0)))
                  ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
                ⟨0, 8 + 2⟩ (some (u64Byte 22 2)))
              ⟨0, 8 + 3⟩ (some (u64Byte 22 3)))
            ⟨0, 8 + 4⟩ (some (u64Byte 22 4)))
          ⟨0, 8 + 5⟩ (some (u64Byte 22 5)))
        ⟨0, 8 + 6⟩ (some (u64Byte 22 6)))
      ⟨0, 8 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
                  ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
                ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
              ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
            ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
          ⟨0, 0 + 5⟩ (some (u64Byte 42 5)))
        ⟨0, 0 + 6⟩ (some (u64Byte 42 6)))
      ⟨0, 0 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0)))
                  ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
                ⟨0, 1048552 + 2⟩ (some (u64Byte 0 2)))
              ⟨0, 1048552 + 3⟩ (some (u64Byte 0 3)))
            ⟨0, 1048552 + 4⟩ (some (u64Byte 0 4)))
          ⟨0, 1048552 + 5⟩ (some (u64Byte 0 5)))
        ⟨0, 1048552 + 6⟩ (some (u64Byte 0 6)))
      ⟨0, 1048552 + 7⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                  ⟨0, 0⟩ (some (u64Byte 11 0)))
                ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
              ⟨0, 0 + 2⟩ (some (u64Byte 11 2)))
            ⟨0, 0 + 3⟩ (some (u64Byte 11 3)))
          ⟨0, 0 + 4⟩ (some (u64Byte 11 4)))
        ⟨0, 0 + 5⟩ (some (u64Byte 11 5)))
      ⟨0, 0 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                  ⟨0, 0⟩ (some (u64Byte 42 0)))
                ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
              ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
            ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
          ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
        ⟨0, 0 + 5⟩ (some (u64Byte 42 5)))
      ⟨0, 0 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert
                  (store64Heap
                    (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                    0 0 11)
                  ⟨0, 8⟩ (some (u64Byte 22 0)))
                ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
              ⟨0, 8 + 2⟩ (some (u64Byte 22 2)))
            ⟨0, 8 + 3⟩ (some (u64Byte 22 3)))
          ⟨0, 8 + 4⟩ (some (u64Byte 22 4)))
        ⟨0, 8 + 5⟩ (some (u64Byte 22 5)))
      ⟨0, 8 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
                ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
              ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
            ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
          ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
        ⟨0, 0 + 5⟩ (some (u64Byte 42 5)))
      ⟨0, 0 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0)))
                ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
              ⟨0, 1048552 + 2⟩ (some (u64Byte 0 2)))
            ⟨0, 1048552 + 3⟩ (some (u64Byte 0 3)))
          ⟨0, 1048552 + 4⟩ (some (u64Byte 0 4)))
        ⟨0, 1048552 + 5⟩ (some (u64Byte 0 5)))
      ⟨0, 1048552 + 6⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                ⟨0, 0⟩ (some (u64Byte 11 0)))
              ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
            ⟨0, 0 + 2⟩ (some (u64Byte 11 2)))
          ⟨0, 0 + 3⟩ (some (u64Byte 11 3)))
        ⟨0, 0 + 4⟩ (some (u64Byte 11 4)))
      ⟨0, 0 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                ⟨0, 0⟩ (some (u64Byte 42 0)))
              ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
            ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
          ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
        ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
      ⟨0, 0 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert
                (store64Heap
                  (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                  0 0 11)
                ⟨0, 8⟩ (some (u64Byte 22 0)))
              ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
            ⟨0, 8 + 2⟩ (some (u64Byte 22 2)))
          ⟨0, 8 + 3⟩ (some (u64Byte 22 3)))
        ⟨0, 8 + 4⟩ (some (u64Byte 22 4)))
      ⟨0, 8 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
              ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
            ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
          ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
        ⟨0, 0 + 4⟩ (some (u64Byte 42 4)))
      ⟨0, 0 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0)))
              ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
            ⟨0, 1048552 + 2⟩ (some (u64Byte 0 2)))
          ⟨0, 1048552 + 3⟩ (some (u64Byte 0 3)))
        ⟨0, 1048552 + 4⟩ (some (u64Byte 0 4)))
      ⟨0, 1048552 + 5⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
              ⟨0, 0⟩ (some (u64Byte 11 0)))
            ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
          ⟨0, 0 + 2⟩ (some (u64Byte 11 2)))
        ⟨0, 0 + 3⟩ (some (u64Byte 11 3)))
      ⟨0, 0 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
              ⟨0, 0⟩ (some (u64Byte 42 0)))
            ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
          ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
        ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
      ⟨0, 0 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert
              (store64Heap
                (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
                0 0 11)
              ⟨0, 8⟩ (some (u64Byte 22 0)))
            ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
          ⟨0, 8 + 2⟩ (some (u64Byte 22 2)))
        ⟨0, 8 + 3⟩ (some (u64Byte 22 3)))
      ⟨0, 8 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
            ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
          ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
        ⟨0, 0 + 3⟩ (some (u64Byte 42 3)))
      ⟨0, 0 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0)))
            ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
          ⟨0, 1048552 + 2⟩ (some (u64Byte 0 2)))
        ⟨0, 1048552 + 3⟩ (some (u64Byte 0 3)))
      ⟨0, 1048552 + 4⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
            ⟨0, 0⟩ (some (u64Byte 11 0)))
          ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
        ⟨0, 0 + 2⟩ (some (u64Byte 11 2)))
      ⟨0, 0 + 3⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
            ⟨0, 0⟩ (some (u64Byte 42 0)))
          ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
        ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
      ⟨0, 0 + 3⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert
            (store64Heap
              (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
              0 0 11)
            ⟨0, 8⟩ (some (u64Byte 22 0)))
          ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
        ⟨0, 8 + 2⟩ (some (u64Byte 22 2)))
      ⟨0, 8 + 3⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
          ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
        ⟨0, 0 + 2⟩ (some (u64Byte 42 2)))
      ⟨0, 0 + 3⟩ = none := by decide

example :
    get?
      (insert
        (insert (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0))) ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
        ⟨0, 1048552 + 2⟩ (some (u64Byte 0 2)))
      ⟨0, 1048552 + 3⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
          ⟨0, 0⟩ (some (u64Byte 11 0)))
        ⟨0, 0 + 1⟩ (some (u64Byte 11 1)))
      ⟨0, 0 + 2⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
          ⟨0, 0⟩ (some (u64Byte 42 0)))
        ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
      ⟨0, 0 + 2⟩ = none := by decide

example :
    get?
      (insert
        (insert
          (store64Heap
            (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
            0 0 11)
          ⟨0, 8⟩ (some (u64Byte 22 0)))
        ⟨0, 8 + 1⟩ (some (u64Byte 22 1)))
      ⟨0, 8 + 2⟩ = none := by decide

example :
    get?
      (insert
        (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0)))
        ⟨0, 0 + 1⟩ (some (u64Byte 42 1)))
      ⟨0, 0 + 2⟩ = none := by decide

example :
    get?
      (insert (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0))) ⟨0, 1048552 + 1⟩ (some (u64Byte 0 1)))
      ⟨0, 1048552 + 2⟩ = none := by decide

example :
    get?
      (insert
        (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
        ⟨0, 0⟩ (some (u64Byte 11 0)))
      ⟨0, 0 + 1⟩ = none := by decide

example :
    get?
      (insert
        (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
        ⟨0, 0⟩ (some (u64Byte 42 0)))
      ⟨0, 0 + 1⟩ = none := by decide

example :
    get?
      (insert
        (store64Heap
          (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
          0 0 11)
        ⟨0, 8⟩ (some (u64Byte 22 0)))
      ⟨0, 8 + 1⟩ = none := by decide

example :
    get? (insert (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ (some (u64Byte 42 0))) ⟨0, 0 + 1⟩ = none := by decide

example : get? (insert ∅ ⟨0, 1048552⟩ (some (u64Byte 0 0))) ⟨0, 1048552 + 1⟩ = none := by decide

example :
    get?
      (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
      ⟨0, 0⟩ = none := by decide

example : get? (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) ⟨0, 1048572 + 1⟩ = none := by decide

example : get? (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) ⟨0, 1048572 + 2⟩ = none := by decide

example : get? (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) ⟨0, 1048572 + 3⟩ = none := by decide

example : get? (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) ⟨0, 1048572⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048568 0) ⟨0, 1048572 + 1⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048568 0) ⟨0, 1048572 + 2⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048568 0) ⟨0, 1048572 + 3⟩ = none := by decide

example : get? (store32Heap ∅ 0 1048568 0) ⟨0, 1048572⟩ = none := by decide

example :
    get?
      (store64Heap
        (store32Heap (store32Heap (store64Heap ∅ 0 1048552 0) 0 1048568 0) 0 1048572 0)
        0 0 11)
      ⟨0, 8⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 0⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048568 + 1⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048568 + 2⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048568 + 3⟩ = none := by decide

example : get? (store64Heap ∅ 0 1048552 0) ⟨0, 1048568⟩ = none := by decide

example : get? ∅ ⟨0, 1048552⟩ = none := by decide

example : get? ∅ ⟨0, 1048568 + 1⟩ = none := by decide

example : get? ∅ ⟨0, 1048568 + 2⟩ = none := by decide

example : get? ∅ ⟨0, 1048568 + 3⟩ = none := by decide

example : get? ∅ ⟨0, 1048568⟩ = none := by decide

end Wasm.SepLogic
