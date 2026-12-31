/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Boxed
import Lean.Kernel.LAsm.MemLemmas

open Lean.Kernel.LAsm

public section

namespace Lean.Kernel.LAsm.ByteInterp

theorem Instr.wf_tgt_in_range {P : Boxed.Prog} {curFnIdx : Nat} {fn : FnMeta} {ins : Instr}
    {tgt : UInt32} (hwf : ins.wf P curFnIdx fn = true) (htgt : ins.tgt? = some tgt) :
    fn.entry.toNat ≤ tgt.toNat ∧ tgt.toNat < fn.entry.toNat + fn.codeLen.toNat := by
  cases ins with
  | slow _ | fp _ => cases htgt
  | hot op =>
    cases op <;> simp only [Instr.tgt?] at htgt <;> cases htgt
    all_goals simp only [Instr.wf, HotOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf; omega

theorem Boxed.Prog.Wf.codeSizeU32 {P : Boxed.Prog} (hwf : P.Wf) : P.code.size < 2 ^ 32 :=
  Nat.lt_trans hwf.codeSizeLimit (by decide)

theorem Boxed.Prog.Wf.codeByteSize_lt_u32 {P : Boxed.Prog} (hwf : P.Wf) :
    P.code.size * 8 < 2 ^ 32 := by
  have := hwf.codeSizeLimit
  unfold codeLimit at this
  omega

theorem closed_next_in_range_get? {P : Boxed.Prog} {curFnIdx : Nat} {fn : FnMeta}
    (hfn : fn.Wf P curFnIdx)
    {pc : Nat} {ins : Instr} (hle : fn.entry.toNat ≤ pc)
    (hlt : pc < fn.entry.toNat + fn.codeLen.toNat)
    (hget : P.code[pc]? = some ins) (hnot : ins.isTerminator = false) :
    pc + 1 < fn.entry.toNat + fn.codeLen.toNat ∧ pc + 1 < P.code.size := by
  have := hfn.codeBound
  have := hfn.termEnd pc hle hlt
  grind

end Lean.Kernel.LAsm.ByteInterp

namespace Lean.Kernel.LAsm.ByteInterp.Boxed

theorem frameGet_eq_getElem (f : List UInt64) (s : Slot) (h : s.toNat < f.length) :
    frameGet f s = f[s.toNat]'h := by
  simp [frameGet, List.getD_eq_getElem?_getD, h]

private theorem frameGet_eq_zero_of_ge (f : List UInt64) (s : Slot) (h : f.length ≤ s.toNat) :
    frameGet f s = 0 := by
  simp [frameGet, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

@[simp] theorem frameSet_length (f : List UInt64) (s : Slot) (v : UInt64) :
    (frameSet f s v).length = f.length :=
  List.length_set

@[simp] theorem frameGet_frameSet_same (f : List UInt64) (s : Slot) (v : UInt64)
    (h : s.toNat < f.length) : frameGet (frameSet f s v) s = v := by
  grind [frameGet, frameSet]

theorem frameGet_frameSet_ne (f : List UInt64) (s s' : Slot) (v : UInt64) (hne : s' ≠ s) :
    frameGet (frameSet f s v) s' = frameGet f s' := by
  grind [frameGet, frameSet]

@[simp] theorem readSlice_zero (f : List UInt64) (base : Nat) : readSlice f base 0 = [] :=
  rfl

@[simp] theorem readSlice_length (f : List UInt64) (base k : Nat) :
    (readSlice f base k).length = k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih => simp [readSlice, ih]

theorem readSlice_getElem (f : List UInt64) (base k i : Nat) (hi : i < k) :
    (readSlice f base k)[i]'(by simp [hi]) = f.getD (base + i) 0 := by
  induction k generalizing base i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [readSlice]
    | succ j =>
      simp only [readSlice, List.getElem_cons_succ]
      rw [ih (base + 1) j (by omega)]
      grind

@[simp] theorem writeSlice_nil (f : List UInt64) (base : Nat) : writeSlice f base [] = f :=
  rfl

@[simp] theorem writeSlice_length (f : List UInt64) (base : Nat) (vs : List UInt64) :
    (writeSlice f base vs).length = f.length := by
  induction vs generalizing f base with
  | nil => rfl
  | cons v vs ih => simp [writeSlice, ih]

theorem getElem_writeSlice (f : List UInt64) (base : Nat) (vs : List UInt64) (i : Nat)
    (hi : i < (writeSlice f base vs).length) :
    (writeSlice f base vs)[i]'hi =
      if h : base ≤ i ∧ i < base + vs.length then vs[i - base]'(by omega)
      else f[i]'(by simpa using hi) := by
  induction vs generalizing f base with
  | nil => grind [writeSlice]
  | cons v rest ih =>
    simp only [writeSlice] at hi ⊢
    rw [ih (f.set base v) (base + 1) hi]
    grind

theorem frameGet_writeSlice_in (f : List UInt64) (base : Nat) (vs : List UInt64) (s : Slot)
    (hlo : base ≤ s.toNat) (hhi : s.toNat < base + vs.length) (hb : base + vs.length ≤ f.length) :
    frameGet (writeSlice f base vs) s = vs[s.toNat - base]'(by omega) := by
  rw [frameGet_eq_getElem _ _ (by rw [writeSlice_length]; omega), getElem_writeSlice]
  simp [hlo, hhi]

theorem frameGet_writeSlice_out (f : List UInt64) (base : Nat) (vs : List UInt64) (s : Slot)
    (hout : s.toNat < base ∨ base + vs.length ≤ s.toNat) :
    frameGet (writeSlice f base vs) s = frameGet f s := by
  by_cases hlt : s.toNat < f.length
  · rw [frameGet_eq_getElem _ _ (by rwa [writeSlice_length]), frameGet_eq_getElem _ _ hlt,
      getElem_writeSlice]
    grind
  · have hge := Nat.le_of_not_lt hlt
    rw [frameGet_eq_zero_of_ge _ _ (by simp [hge]), frameGet_eq_zero_of_ge _ _ hge]

@[simp] theorem initFrame_length (numSlots : Nat) (args : List UInt64) :
    (initFrame numSlots args).length = numSlots := by
  grind [initFrame]

theorem getElem_initFrame_lt (numSlots : Nat) (args : List UInt64) (i : Nat)
    (hi : i < args.length) (hnum : i < numSlots) :
    (initFrame numSlots args)[i]'(by simp [hnum]) = args[i]'hi := by
  grind [initFrame]

theorem getElem_initFrame_ge (numSlots : Nat) (args : List UInt64) (i : Nat)
    (hge : args.length ≤ i) (hnum : i < numSlots) :
    (initFrame numSlots args)[i]'(by simp [hnum]) = 0 := by
  grind [initFrame]

theorem frameGet_initFrame_ge (numSlots : Nat) (args : List UInt64) (s : Slot)
    (hge : args.length ≤ s.toNat) : frameGet (initFrame numSlots args) s = 0 := by
  grind [frameGet, initFrame]

theorem inRange_iff (p : BitVec 64) (n : Nat) (a : BitVec 64) :
    inRange p n a = true ↔ ∃ i < n, a = p + BitVec.ofNat 64 i := by
  simp only [inRange, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨(a - p).toNat, h, by bv_omega⟩
  · rintro ⟨i, hi, rfl⟩
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem pc_add_one_toNat_u32 {pc : UInt32} {codeSize : Nat} (hlt : pc.toNat < codeSize)
    (hsz : codeSize < 2 ^ 32) : (pc + 1 : UInt32).toNat = pc.toNat + 1 := by
  grind

private theorem allUnmapped_union_both {m₁ m₂ : Mem 64} {p : BitVec 64} {n : Nat}
    (h : allUnmapped (m₁.union m₂) p n) : allUnmapped m₁ p n ∧ allUnmapped m₂ p n := by
  constructor <;> intro i hi <;> have := h i hi <;> grind [Mem.union]

theorem disjoint_at_of_allUnmapped {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h : allUnmapped m p bs.length) : m.inter (bs.At p) = ∅ :=
  Mem.inter_empty_of_disjoint (fun a ham hab => by
    rcases (mem_At_iff bs p a).mp hab with ⟨i, hi, rfl⟩
    simp [Mem.mem_iff_isSome, h i hi] at ham)

theorem unmapRegion_disjoint {ro m : Mem 64} {p : BitVec 64} {n : Nat} (hd : ro.inter m = ∅) :
    ro.inter (unmapRegion m p n) = ∅ :=
  Mem.inter_empty_of_disjoint (fun a hro hu => by
    unfold unmapRegion at hu
    by_cases hin : inRange p n a = true <;> simp [hin] at hu
    exact Mem.not_mem_of_inter_empty hd hro hu)

theorem stackAllocNextState_disjoint_romem {s : State} {d saveSlot : Slot} {size : UInt32}
    {alignLog2 : UInt8} {bs : List UInt8} (hd : s.romem.inter s.m = ∅)
    (hok : stackAllocOk s size alignLog2) (hbs : bs.length = size.toNat) :
    let s' := stackAllocNextState s d saveSlot size alignLog2 bs
    s'.romem.inter s'.m = ∅ := by
  obtain ⟨_, _, _, _, _, _, _, hun⟩ := hok
  exact Mem.inter_union_right_iff.mpr
    ⟨hd, disjoint_at_of_allUnmapped (by rw [hbs]; exact (allUnmapped_union_both hun).1)⟩

theorem Wp.mono {P : Prog} {s : State} {Q₁ Q₂ : Mem 64 → List UInt64 → Prop}
    (h : Wp P s Q₁) (hQ : ∀ m rets, Q₁ m rets → Q₂ m rets) : Wp P s Q₂ :=
  Eventually.mono h (fun _ ⟨resBase, hget, hstk, hq⟩ => ⟨resBase, hget, hstk, hQ _ _ hq⟩)

theorem Wp.done {P : Prog} {s : State} {resBase : Slot} {Q : Mem 64 → List UInt64 → Prop}
    (hget : P.code[s.pc.toNat]? = some (.hot (.ret resBase))) (hstk : s.stk = [])
    (hq : Q s.m (readSlice s.frame resBase.toNat s.retCount.toNat)) : Wp P s Q :=
  Eventually.done ⟨resBase, hget, hstk, hq⟩

theorem Wp.step_hot {P : Prog} {s : State} {op : HotOp} {K : State → Prop}
    {Q : Mem 64 → List UInt64 → Prop} (hget : P.code[s.pc.toNat]? = some (.hot op))
    (hop : hotWp P s op K) (hk : ∀ s', K s' → Wp P s' Q) : Wp P s Q :=
  Eventually.step (by simpa [stepWp, instrWp, hget] using hop) hk

theorem Wp.step_slow {P : Prog} {s : State} {op : SlowOp} {K : State → Prop}
    {Q : Mem 64 → List UInt64 → Prop} (hget : P.code[s.pc.toNat]? = some (.slow op))
    (hop : slowWp P s op K) (hk : ∀ s', K s' → Wp P s' Q) : Wp P s Q :=
  Eventually.step (by simpa [stepWp, instrWp, hget] using hop) hk

theorem Wp.step_fp {P : Prog} {s : State} {op : FpOp} {Q : Mem 64 → List UInt64 → Prop}
    (hget : P.code[s.pc.toNat]? = some (.fp op)) (hk : Wp P (interpFp s op) Q) : Wp P s Q :=
  Eventually.step (mid := (· = interpFp s op)) (by simp [stepWp, instrWp, hget])
    (fun _ heq => heq ▸ hk)

end Lean.Kernel.LAsm.ByteInterp.Boxed
