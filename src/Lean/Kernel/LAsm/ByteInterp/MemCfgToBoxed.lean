/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import all Lean.Kernel.LAsm.Align
import all Lean.Kernel.LAsm.State
import Lean.Kernel.LAsm.MemCfg.Impl.Interp
import all Lean.Kernel.LAsm.MemCfg.Impl.InterpLemmas
import all Lean.Kernel.LAsm.MemCfg.Impl.Semantics
import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations
import Lean.Kernel.LAsm.ByteInterp.ByteArrayLemmas
import Lean.Kernel.LAsm.ByteInterp.MemRefines
import all Lean.Kernel.LAsm.ByteInterp.OpEmit
import Lean.Kernel.LAsm.ByteInterp.BoxedLemmas
import Lean.Kernel.LAsm.ByteInterp.InstrLemmas
import Lean.Kernel.LAsm.ByteInterp.OpInterpLemmas
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.TypesLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp

open Lean.Kernel.LAsm.MemCfg.Impl
open Lean.Kernel.LAsm.MemCfg.Impl.Interp (byteArrayFnSig ByteArrayRetTy)

structure MemLayout where
  roBytes       : ByteArray
  rwBytes       : ByteArray
  entryMaxStack : Nat

def MemLayout.rwBase (l : MemLayout) : Nat :=
  Interp.alignUp (Interp.dataStart + l.roBytes.size) 4096

def MemLayout.dataEnd (l : MemLayout) : Nat :=
  l.rwBase + l.rwBytes.size

def MemLayout.addr1 (l : MemLayout) : Nat :=
  Interp.alignUp l.dataEnd 16

def MemLayout.addr2 (l : MemLayout) (bs₁ : ByteArray) : Nat :=
  Interp.alignUp (l.addr1 + bs₁.size) 16

def MemLayout.addr3 (l : MemLayout) (bs₁ bs₂ : ByteArray) : Nat :=
  Interp.alignUp (l.addr2 bs₁ + bs₂.size) 16

def MemLayout.spLo3 (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) : Nat :=
  Interp.alignUp (l.addr3 bs₁ bs₂ + bs₃.size) 16

def MemLayout.spInit3 (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) : Nat :=
  l.spLo3 bs₁ bs₂ bs₃ + l.entryMaxStack

def MemLayout.args3 (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) : List UInt64 :=
  [UInt64.ofNat l.addr1, UInt64.ofNat bs₁.size,
   UInt64.ofNat (l.addr2 bs₁), UInt64.ofNat bs₂.size,
   UInt64.ofNat (l.addr3 bs₁ bs₂), UInt64.ofNat bs₃.size]

def padAppend (b : ByteArray) (off : Nat) (seg : ByteArray) : ByteArray :=
  b ++ zeroBytes (off - b.size) ++ seg

def MemLayout.initData (l : MemLayout) : ByteArray :=
  padAppend (padAppend ByteArray.empty Interp.dataStart l.roBytes) l.rwBase l.rwBytes

def MemLayout.initMem3 (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) : ByteArray :=
  let b := padAppend (padAppend (padAppend l.initData l.addr1 bs₁) (l.addr2 bs₁) bs₂)
    (l.addr3 bs₁ bs₂) bs₃
  padAppend b (l.spInit3 bs₁ bs₂ bs₃) ByteArray.empty

def MemLayout.spLo1 (l : MemLayout) : Nat :=
  Interp.alignUp l.dataEnd 16

def MemLayout.spInit1 (l : MemLayout) : Nat :=
  l.spLo1 + l.entryMaxStack

def MemLayout.initMem1 (l : MemLayout) : ByteArray :=
  padAppend l.initData l.spInit1 ByteArray.empty

def emitFreeSlots (freeSlots : List Nat) : List Instr :=
  freeSlots.map (fun sv => .slow (.stackFree (UInt16.ofNat sv)))

def emitRet (rs : List Ty) (xs : vars (Arg CompileVar) rs) (depth : Nat)
    (freeSlots : List Nat) : List Instr × Nat :=
  match rs, xs with
  | [], () => (emitFreeSlots freeSlots ++ [.hot (.ret 0)], depth)
  | [_], (.var (.slot s), ()) => (emitFreeSlots freeSlots ++ [.hot (.ret s)], depth)
  | _, _ =>
    (copyArgsTo depth xs ++ emitFreeSlots freeSlots ++ [.hot (.ret (UInt16.ofNat depth))],
      depth + rs.length)

def emitGoto {ts : List Ty} (xs : vars (Arg CompileVar) ts) (lbl : CompileLabel ts)
    (depth : Nat) : List Instr × Nat :=
  match ts, xs with
  | [], () => ([.hot (.jmp (UInt32.ofNat lbl.pc))], depth)
  | [_], (a, ()) => (emitCopyTo lbl.paramBase a ++ [.hot (.jmp (UInt32.ofNat lbl.pc))], depth)
  | _, _ =>
    (copyArgsTo depth xs ++ movSlice lbl.paramBase depth ts.length ++
        [.hot (.jmp (UInt32.ofNat lbl.pc))],
      depth + ts.length)

def bodyLen {rs : List Ty} (freeLen depth : Nat) : Body CompileVar rs → Nat
  | .ret xs =>
    match rs, xs with
    | [], () | [_], (.var (.slot _), ()) => freeLen + 1
    | _, _ => (copyArgsTo depth xs).length + freeLen + 1
  | .call (t' := t') _ xs k =>
    (copyArgsTo depth xs).length + 1 + bodyLen freeLen (depth + t'.length) (k (slotVars depth t'))
  | .letin (t' := t') xs op k =>
    (emitOp depth (depth + t'.length) op xs).1.length +
      bodyLen freeLen (depth + t'.length) (k (slotVars depth t'))
  | .memop (t' := t') xs op k =>
    (emitMemOp depth (depth + t'.length) op xs).1.length +
      bodyLen freeLen (depth + t'.length) (k (slotVars depth t'))
  | .ite c e_t e_f =>
    match c with
    | .imm b => if b == 1#1 then bodyLen freeLen depth e_t else bodyLen freeLen depth e_f
    | .var (.slot _) => 1 + bodyLen freeLen depth e_t + bodyLen freeLen depth e_f
  | .goto (t' := ts) xs lbl =>
    match ts, xs with
    | [], () => 1
    | [_], (a, ()) => (emitCopyTo lbl.paramBase a).length + 1
    | _, _ => (copyArgsTo depth xs).length + ts.length + 1
  | .loop (t_c := t_c) (t_b := t_b) init body after =>
    let loopDepth := depth + max t_c.length t_b.length
    let dumC : CompileLabel t_c := { pc := 0, paramBase := depth }
    let dumB : CompileLabel t_b := { pc := 0, paramBase := depth }
    (copyArgsTo depth init).length +
      bodyLen freeLen loopDepth (body dumC dumB (slotVars depth t_c)) +
      bodyLen freeLen (depth + t_b.length) (after (slotVars depth t_b))
  | .unreach => 1

def emitBody {rs : List Ty} (freeSlots : List Nat) (depth pc : Nat) :
    Body CompileVar rs → List Instr × Nat × Nat
  | .ret xs =>
    let (c, ms) := emitRet rs xs depth freeSlots
    (c, ms, 0)
  | .call (l_d := l_d) (t' := t') fn xs k =>
    let cArgs := copyArgsTo depth xs
    let (ck, msk, stk) :=
      emitBody freeSlots (depth + t'.length) (pc + cArgs.length + 1) (k (slotVars depth t'))
    let argBase : Slot := if l_d.isEmpty then 0 else UInt16.ofNat depth
    let retBase : Slot := if t'.isEmpty then 0 else UInt16.ofNat depth
    (cArgs ++ [.hot (.call (UInt32.ofNat fn.idx) argBase retBase)] ++ ck,
      max (max (depth + l_d.length) (depth + t'.length)) msk,
      max fn.maxStack stk)
  | .letin (t' := t') xs op k =>
    let (co, mso) := emitOp depth (depth + t'.length) op xs
    let (ck, msk, stk) :=
      emitBody freeSlots (depth + t'.length) (pc + co.length) (k (slotVars depth t'))
    (co ++ ck, max (max (depth + t'.length) mso) msk, stk)
  | .memop (t' := t') xs op k =>
    let (cm, msm) := emitMemOp depth (depth + t'.length) op xs
    let (ck, msk, stk) :=
      emitBody freeSlots (depth + t'.length) (pc + cm.length) (k (slotVars depth t'))
    (cm ++ ck, max (max (depth + t'.length) msm) msk, stk)
  | .ite c e_t e_f =>
    match c with
    | .imm b =>
      if b == 1#1 then emitBody freeSlots depth pc e_t else emitBody freeSlots depth pc e_f
    | .var (.slot sc) =>
      let (ct, mst, stt) := emitBody freeSlots depth (pc + 1) e_t
      let pcF := pc + 1 + ct.length
      let (cf, msf, stf) := emitBody freeSlots depth pcF e_f
      (.hot (.beqz sc (UInt32.ofNat pcF)) :: (ct ++ cf), max mst msf, max stt stf)
  | .goto xs lbl =>
    let (c, ms) := emitGoto xs lbl depth
    (c, ms, 0)
  | .loop (t_c := t_c) (t_b := t_b) init body after =>
    let cInit := copyArgsTo depth init
    let loopDepth := depth + max t_c.length t_b.length
    let pcLoop := pc + cInit.length
    let dumC : CompileLabel t_c := { pc := 0, paramBase := depth }
    let dumB : CompileLabel t_b := { pc := 0, paramBase := depth }
    let pcAfter := pcLoop + bodyLen freeSlots.length loopDepth (body dumC dumB (slotVars depth t_c))
    let lblC : CompileLabel t_c := { pc := pcLoop, paramBase := depth }
    let lblB : CompileLabel t_b := { pc := pcAfter, paramBase := depth }
    let (cb, msb, stb) := emitBody freeSlots loopDepth pcLoop (body lblC lblB (slotVars depth t_c))
    let (ca, msa, sta) :=
      emitBody freeSlots (depth + t_b.length) pcAfter (after (slotVars depth t_b))
    (cInit ++ cb ++ ca, max loopDepth (max msb msa), max stb sta)
  | .unreach => ([.slow .trap], depth, 0)

def checkFnWf (P : Boxed.Prog) (curFnIdx : Nat) (fn : FnMeta) : Bool :=
  decide (fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size) &&
  decide (0 < fn.codeLen.toNat) &&
  decide (fn.arity.toNat ≤ fn.numSlots.toNat) &&
  decide (fn.retCount.toNat ≤ fn.numSlots.toNat) &&
  Nat.all fn.codeLen.toNat (fun k _ =>
    match P.code[fn.entry.toNat + k]? with
    | some ins => ins.wf P curFnIdx fn
    | none => false) &&
  fn.closed P.code

def checkProgWf (P : Boxed.Prog) : Bool :=
  decide (P.code.size < codeLimit) &&
  decide (P.fns.size ≤ maxFastDepth) &&
  Nat.all P.fns.size (fun i _ =>
    match P.fns[i]? with
    | some fn => checkFnWf P i fn
    | none => false)

def compileFuncDef {w : AddrWidth} {as rs : List Ty} (pc depth : Nat) (freeSlots : List Nat) :
    FuncDef w CompileVar as rs → Except String (List Instr × Nat × Nat)
  | .stackalloc size align k =>
    if size == 0 then
      match compileFuncDef (pc + 1) (depth + 1) freeSlots (k (.slot (UInt16.ofNat depth))) with
      | .ok (code, ms, stk) =>
        .ok (.hot (.movi (UInt16.ofNat depth) (UInt64.ofNat align.bytes)) :: code,
          max (depth + 1) ms, stk)
      | .error e => .error e
    else if size < 2 ^ 31 then
      match compileFuncDef (pc + 1) (depth + 2) ((depth + 1) :: freeSlots)
          (k (.slot (UInt16.ofNat depth))) with
      | .ok (code, ms, stk) =>
        .ok (.slow (.stackAlloc (UInt16.ofNat depth) (UInt16.ofNat (depth + 1))
              (UInt32.ofNat size) (UInt8.ofNat align.log2)) :: code,
          max (depth + 2) ms, size + align.bytes + stk)
      | .error e => .error e
    else
      .error "stackalloc size must be < 2^31"
  | .body b =>
    let (code, ms, stk) := emitBody freeSlots depth pc (b (slotVars 0 as))
    .ok (code, max (max as.length rs.length) (max depth ms), stk)

structure CompileState where
  code    : Array Instr := #[]
  fns     : Array FnMeta := #[]
  roBytes : ByteArray := ByteArray.empty
  rwBytes : ByteArray := ByteArray.empty

structure CompiledProg (sig : List FnTy) where
  prog    : Boxed.Prog
  exports : fns CompileFn sig
  roBytes : ByteArray
  rwBytes : ByteArray

def CompiledProg.exportFn {sig : List FnTy} (cp : CompiledProg sig)
    (idx : Fin sig.length) : CompileFn sig[idx].1 sig[idx].2 :=
  fns.get cp.exports idx

def CompiledProg.layout {sig : List FnTy} (cp : CompiledProg sig)
    (idx : Fin sig.length) : MemLayout :=
  { roBytes := cp.roBytes, rwBytes := cp.rwBytes,
    entryMaxStack := (fns.get cp.exports idx).maxStack }

def CompiledProg.rwBase {sig : List FnTy} (cp : CompiledProg sig) : Nat :=
  Interp.alignUp (Interp.dataStart + cp.roBytes.size) 4096

def CompiledProg.dataEnd {sig : List FnTy} (cp : CompiledProg sig) : Nat :=
  cp.rwBase + cp.rwBytes.size

def checkExportsIdx (n : Nat) : {sig : List FnTy} → fns CompileFn sig → Bool
  | [], () => true
  | _ :: _, (fn, rest) => decide (fn.idx < n) && checkExportsIdx n rest

def compileModAux {w : AddrWidth} {sig : List FnTy} (st : CompileState) :
    MemCfg.Impl.Module w CompileVar sig → Except String (CompiledProg sig)
  | .letro align init k =>
    let off := Interp.alignUp st.roBytes.size align.bytes
    if off + Interp.ByteArrayExpr.staticSize init < 2 ^ 32 then
      compileModAux { st with roBytes := padAppend st.roBytes off (Interp.ByteArrayExpr.eval init) }
        (k (.roAddr (UInt32.ofNat off)))
    else
      .error "rodata size must be < 2^32"
  | .letmem align init k =>
    let off := Interp.alignUp st.rwBytes.size align.bytes
    if off + Interp.ByteArrayExpr.staticSize init < 2 ^ 32 then
      compileModAux { st with rwBytes := padAppend st.rwBytes off (Interp.ByteArrayExpr.eval init) }
        (k (.rwAddr (UInt32.ofNat off)))
    else
      .error "rwdata size must be < 2^32"
  | .letfn (t_r := t_r) argts f k =>
    if st.fns.size < maxFastDepth then
      match compileFuncDef st.code.size argts.length [] f with
      | .error e => .error e
      | .ok (code, numSlots, maxStk) =>
        if numSlots ≤ 256 then
          if st.code.size + code.length < codeLimit then
            let fnMeta : FnMeta :=
              { entry := UInt32.ofNat st.code.size
                codeLen := UInt32.ofNat code.length
                arity := UInt16.ofNat argts.length
                retCount := UInt16.ofNat t_r.length
                numSlots := UInt16.ofNat numSlots }
            compileModAux
              { st with code := st.code ++ code.toArray, fns := st.fns.push fnMeta }
              (k { idx := st.fns.size, maxStack := maxStk })
          else
            .error "code size must be < codeLimit"
        else
          .error "function exceeds 256 slots"
    else
      .error "too many functions"
  | .ret fs =>
    if checkExportsIdx st.fns.size fs then
      let rwBase := Interp.alignUp (Interp.dataStart + st.roBytes.size) 4096
      let prog : Boxed.Prog :=
        { code := st.code
          fns := st.fns
          roBase := UInt64.ofNat Interp.dataStart
          rwBase := UInt64.ofNat rwBase }
      if checkProgWf prog then
        .ok { prog, exports := fs, roBytes := st.roBytes, rwBytes := st.rwBytes }
      else
        .error "program failed wf check"
    else
      .error "invalid export function index"

def compileModule {w : AddrWidth} {sig : List FnTy} (mod : PModuleTy w sig) :
    Except String (CompiledProg sig) :=
  compileModAux {} (mod CompileVar)

theorem align_props (a : Align) :
    2 ^ (UInt8.ofNat a.log2).toNat = a.bytes ∧
    UInt8.ofNat a.log2 ≤ 12 ∧
    0 < a.bytes ∧
    a.bytes ∣ 4096 := by
  have hle : a.log2 ≤ 12 := a.log2_le_12
  have h8 : (UInt8.ofNat a.log2).toNat = a.log2 := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨by rw [h8, a.bytes_eq_two_pow_log2], UInt8.le_iff_toNat_le.mpr (by rw [h8]; exact hle),
    a.bytes_pos, a.bytes_dvd_4096⟩

theorem alignUp_ge (n a : Nat) : n ≤ Interp.alignUp n a := by
  unfold Interp.alignUp
  split
  · exact Nat.le_refl n
  · next h =>
    have ha : 0 < a := Nat.pos_of_ne_zero (by simpa using h)
    have := Nat.mod_lt (n + a - 1) ha
    have := Nat.div_add_mod (n + a - 1) a
    rw [Nat.mul_comm]
    omega

theorem alignUp_dvd (n : Nat) {a : Nat} (ha : 0 < a) : a ∣ Interp.alignUp n a := by
  unfold Interp.alignUp
  simp [Nat.ne_of_gt ha, Nat.dvd_mul_left]

theorem alignUp_le_add (n : Nat) {a : Nat} (ha : 0 < a) :
    Interp.alignUp n a < n + a := by
  unfold Interp.alignUp
  split
  · next h => have := beq_iff_eq.mp h; omega
  · have := Nat.div_mul_le_self (n + a - 1) a
    omega

theorem byteArray_toList_length (b : ByteArray) : b.toList.length = b.size := by
  simp only [ByteArray.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

theorem byteArrayExpr_eval_size {var : Var} (e : ByteArrayExpr var) :
    (Interp.ByteArrayExpr.eval e).size = Interp.ByteArrayExpr.staticSize e := by
  cases e with
  | literal _ => rfl
  | uninit _ => exact Array.size_replicate

def SegmentAt (buf : ByteArray) (off : Nat) (src : ByteArray) : Prop :=
  ∃ hle : off + src.size ≤ buf.size,
    ∀ (i : Nat) (hi : i < src.size), buf[off + i]'(by omega) = src[i]'hi

theorem padAppend_spec {b seg : ByteArray} {off : Nat} (hle : b.size ≤ off) :
    (padAppend b off seg).size = off + seg.size ∧
    SegmentAt (padAppend b off seg) off seg ∧
    ∀ {src o}, SegmentAt b o src → SegmentAt (padAppend b off seg) o src := by
  have hpre : (b ++ zeroBytes (off - b.size)).size = off := by
    rw [ByteArray.size_append, zeroBytes_size]
    omega
  have hsz : (padAppend b off seg).size = off + seg.size := by
    rw [padAppend, ByteArray.size_append, hpre]
  refine ⟨hsz, ⟨hsz ▸ Nat.le_refl _, fun i hi => ?_⟩, fun {src o} ⟨hs, hg⟩ => ?_⟩
  · unfold padAppend
    rw [ByteArray.getElem_append_right (by omega)]
    simp [hpre]
  · refine ⟨by omega, fun i hi => ?_⟩
    unfold padAppend
    rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_left (by omega)]
    exact hg i hi

theorem segmentAt_trans {a b c : ByteArray} {o₁ o₂ : Nat}
    (h₁ : SegmentAt a o₁ b) (h₂ : SegmentAt b o₂ c) : SegmentAt a (o₁ + o₂) c := by
  obtain ⟨hl₁, hg₁⟩ := h₁
  obtain ⟨hl₂, hg₂⟩ := h₂
  refine ⟨by omega, fun i hi => ?_⟩
  simpa [Nat.add_assoc] using (hg₁ (o₂ + i) (by omega)).trans (hg₂ i hi)

theorem nat_all_true {n : Nat} {p : (i : Nat) → i < n → Bool}
    (h : Nat.all n p = true) (i : Nat) (hi : i < n) : p i hi = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Nat.all_succ, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact ih h.1 hlt
    · exact h.2

theorem checkProgWf_sound {P : Boxed.Prog} (h : checkProgWf P = true) : P.Wf := by
  simp only [checkProgWf, checkFnWf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hcs, hfs⟩, hall⟩ := h
  refine ⟨hcs, hfs, fun i hi => ?_⟩
  have hfi := nat_all_true hall i hi
  simp only [Array.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at hfi
  obtain ⟨⟨⟨⟨⟨hbd, hpos⟩, har⟩, hret⟩, hwfI⟩, hcl⟩ := hfi
  refine ⟨hbd, hpos, har, hret, fun pc hle hlt => ?_, fun pc hle hlt hend => ?_⟩
  · have hpc : (P.fns[i]'hi).entry.toNat + (pc - (P.fns[i]'hi).entry.toNat) = pc := by omega
    simpa [hpc, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hbd)] using
      nat_all_true hwfI (pc - (P.fns[i]'hi).entry.toNat) (by omega)
  · unfold FnMeta.closed at hcl
    have hpc : (P.fns[i]'hi).entry.toNat + (P.fns[i]'hi).codeLen.toNat - 1 = pc := by omega
    simpa [hpos, hpc, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlt hbd)] using hcl

def SameParamBase : ∀ ts, CompileLabel ts → CompileLabel ts → Prop :=
  fun _ l₁ l₂ => l₁.paramBase = l₂.paramBase

theorem emitBody_length_eq {rs : List Ty} (freeSlots : List Nat) (depth pc : Nat)
    {b₁ b₂ : Body CompileVar rs}
    (h : Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq) b₁ b₂) :
    (emitBody freeSlots depth pc b₁).1.length = bodyLen freeSlots.length depth b₂ := by
  cases h with
  | ret hxs =>
    have heq := Args.Forall₂_eq_iff.mp hxs
    subst heq
    rename_i xs
    cases rs with
    | nil =>
      cases xs
      simp [emitBody, emitRet, emitFreeSlots, bodyLen]
    | cons _ ts =>
      cases ts with
      | nil =>
        rcases xs with ⟨a, ⟨⟩⟩
        cases a with
        | imm _ =>
          simp [emitBody, emitRet, emitFreeSlots, bodyLen]
          omega
        | var v =>
          cases v <;> (simp [emitBody, emitRet, emitFreeSlots, bodyLen]; try omega)
      | cons _ _ =>
        simp [emitBody, emitRet, emitFreeSlots, bodyLen]
        omega
  | call hf hxs hk =>
    subst hf
    have heq := Args.Forall₂_eq_iff.mp hxs
    subst heq
    simp only [emitBody, bodyLen, List.length_append, List.length_singleton]
    rw [emitBody_length_eq freeSlots _ _ (hk _ _ (Vars.Forall₂_eq_iff.mpr rfl))]
  | letin hxs hk | memop hxs hk =>
    have heq := Args.Forall₂_eq_iff.mp hxs
    subst heq
    simp only [emitBody, bodyLen, List.length_append]
    rw [emitBody_length_eq freeSlots _ _ (hk _ _ (Vars.Forall₂_eq_iff.mpr rfl))]
  | ite hc ht hf =>
    have heq := Arg.Forall₂_eq_iff.mp hc
    subst heq
    rename_i c _ _ _ _
    cases c with
    | imm _ =>
      simp only [emitBody, bodyLen]
      split <;> exact emitBody_length_eq freeSlots depth pc ‹_›
    | var cv =>
      cases cv with
      | slot _ =>
        simp only [emitBody, bodyLen, List.length_cons, List.length_append]
        rw [emitBody_length_eq freeSlots depth _ ht, emitBody_length_eq freeSlots depth _ hf]
        omega
  | goto hxs hl =>
    have heq := Args.Forall₂_eq_iff.mp hxs
    subst heq
    unfold SameParamBase at hl
    rename_i ts xs _ _
    cases ts with
    | nil =>
      cases xs
      rfl
    | cons _ ts =>
      cases ts with
      | nil =>
        rcases xs with ⟨_, ⟨⟩⟩
        simp [emitBody, emitGoto, bodyLen, hl]
      | cons _ _ =>
        simp [emitBody, emitGoto, bodyLen, movSlice_length]
        omega
  | @loop t_c t_b init _ body₁ _ _ _ hinit hbody hafter =>
    have heq := Args.Forall₂_eq_iff.mp hinit
    subst heq
    simp only [emitBody, bodyLen, List.length_append]
    let d := depth + max t_c.length t_b.length
    let p := pc + (copyArgsTo depth init).length
    have hlB := emitBody_length_eq freeSlots d p
      (hbody
        { pc := p, paramBase := depth }
        { pc := 0, paramBase := depth }
        { pc := p + bodyLen freeSlots.length d
            (body₁ { pc := 0, paramBase := depth }
              { pc := 0, paramBase := depth } (slotVars depth t_c)),
          paramBase := depth }
        { pc := 0, paramBase := depth }
        rfl rfl (slotVars depth t_c) (slotVars depth t_c) (Vars.Forall₂_eq_iff.mpr rfl))
    rw [hlB, emitBody_length_eq freeSlots _ _ (hafter _ _ (Vars.Forall₂_eq_iff.mpr rfl))]
  | unreach => rfl

theorem compileFuncDef_bounds {w : AddrWidth} {as rs : List Ty} {pc depth : Nat}
    {freeSlots : List Nat} {f : FuncDef w CompileVar as rs} {code : List Instr} {ms stk : Nat}
    (h : compileFuncDef pc depth freeSlots f = .ok (code, ms, stk)) :
    as.length ≤ ms ∧ rs.length ≤ ms := by
  induction f generalizing pc depth freeSlots code ms stk with
  | stackalloc _ _ _ ih =>
    unfold compileFuncDef at h
    split at h
    · cases h1 : compileFuncDef .. with
      | error _ => rw [h1] at h; cases h
      | ok r => rcases r with ⟨_, _, _⟩; rw [h1] at h; cases h; have := ih _ h1; omega
    · split at h
      · cases h1 : compileFuncDef .. with
        | error _ => rw [h1] at h; cases h
        | ok r => rcases r with ⟨_, _, _⟩; rw [h1] at h; cases h; have := ih _ h1; omega
      · cases h
  | body _ =>
    unfold compileFuncDef at h
    cases h
    omega

theorem checkExportsIdx_sound {n : Nat} :
    ∀ {sig : List FnTy} {fs : fns CompileFn sig},
      checkExportsIdx n fs = true → ∀ idx : Fin sig.length, (fns.get fs idx).idx < n
  | [], (), _, idx => Fin.elim0 idx
  | _ :: _, (_, _), h, ⟨0, _⟩ => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  | _ :: _, (_, _), h, ⟨i + 1, hi⟩ =>
    checkExportsIdx_sound (Bool.and_eq_true_iff.mp h).2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩

structure CompileModPost {sig : List FnTy} (st : CompileState) (cp : CompiledProg sig) : Prop where
  wf      : cp.prog.Wf
  roBase  : cp.prog.roBase = UInt64.ofNat Interp.dataStart
  rwBase  : cp.prog.rwBase = UInt64.ofNat cp.rwBase
  roLt    : cp.roBytes.size < 2 ^ 32
  rwLt    : cp.rwBytes.size < 2 ^ 32
  codeLe  : st.code.size ≤ cp.prog.code.size
  codeExt : ∀ (i : Nat) (hi : i < st.code.size),
    cp.prog.code[i]'(Nat.lt_of_lt_of_le hi codeLe) = st.code[i]'hi
  fnsLe   : st.fns.size ≤ cp.prog.fns.size
  fnsExt  : ∀ (i : Nat) (hi : i < st.fns.size),
    cp.prog.fns[i]'(Nat.lt_of_lt_of_le hi fnsLe) = st.fns[i]'hi
  roSeg   : SegmentAt cp.roBytes 0 st.roBytes
  rwSeg   : SegmentAt cp.rwBytes 0 st.rwBytes
  expIdx  : ∀ (idx : Fin sig.length), (cp.exportFn idx).idx < cp.prog.fns.size

theorem segmentAt_self (b : ByteArray) : SegmentAt b 0 b :=
  ⟨by omega, fun i hi => by simp⟩

theorem compileModAux_post {w : AddrWidth} {sig : List FnTy} {st : CompileState}
    {m : MemCfg.Impl.Module w CompileVar sig} {cp : CompiledProg sig}
    (h : compileModAux st m = .ok cp)
    (hroLt : st.roBytes.size < 2 ^ 32) (hrwLt : st.rwBytes.size < 2 ^ 32) :
    CompileModPost st cp := by
  induction m generalizing st with
  | letro align init _ ih =>
    unfold compileModAux at h
    dsimp only at h
    split at h
    · have ⟨hsz, _, hpres⟩ := padAppend_spec (seg := Interp.ByteArrayExpr.eval init)
        (alignUp_ge st.roBytes.size align.bytes)
      have hp := ih _ h (by rw [hsz, byteArrayExpr_eval_size]; assumption) hrwLt
      exact { hp with roSeg := segmentAt_trans hp.roSeg (hpres (segmentAt_self _)) }
    · cases h
  | letmem align init _ ih =>
    unfold compileModAux at h
    dsimp only at h
    split at h
    · have ⟨hsz, _, hpres⟩ := padAppend_spec (seg := Interp.ByteArrayExpr.eval init)
        (alignUp_ge st.rwBytes.size align.bytes)
      have hp := ih _ h hroLt (by rw [hsz, byteArrayExpr_eval_size]; assumption)
      exact { hp with rwSeg := segmentAt_trans hp.rwSeg (hpres (segmentAt_self _)) }
    · cases h
  | @letfn t_r argts f k ih =>
    unfold compileModAux at h
    dsimp only at h
    split at h
    · cases hc : compileFuncDef st.code.size argts.length [] f with
      | error _ => rw [hc] at h; cases h
      | ok res =>
        rcases res with ⟨code, numSlots, maxStk⟩
        rw [hc] at h
        dsimp only at h
        split at h
        · split at h
          · have hp := ih _ h hroLt hrwLt
            exact { hp with
              codeLe := by have := hp.codeLe; simp at this; omega
              codeExt := fun j hj => by
                rw [hp.codeExt j (by simp; omega), Array.getElem_append_left hj]
              fnsLe := by have := hp.fnsLe; simp at this; omega
              fnsExt := fun i hi => by
                rw [hp.fnsExt i (by simp; omega), Array.getElem_push_lt hi] }
          · cases h
        · cases h
    · cases h
  | ret fs =>
    unfold compileModAux at h
    dsimp only at h
    split at h
    · next hchk =>
      split at h
      · cases h
        exact ⟨checkProgWf_sound ‹_›, rfl, rfl, hroLt, hrwLt, Nat.le_refl _, fun _ _ => rfl,
          Nat.le_refl _, fun _ _ => rfl, segmentAt_self _, segmentAt_self _,
          checkExportsIdx_sound hchk⟩
      · cases h
    · cases h

theorem initData_spec (l : MemLayout) :
    l.initData.size = l.rwBase + l.rwBytes.size ∧
    SegmentAt l.initData Interp.dataStart l.roBytes ∧
    SegmentAt l.initData l.rwBase l.rwBytes ∧
    Interp.dataStart + l.roBytes.size ≤ l.rwBase := by
  have hgeRo : Interp.dataStart + l.roBytes.size ≤ l.rwBase := alignUp_ge _ 4096
  let b0 := padAppend ByteArray.empty Interp.dataStart l.roBytes
  have ⟨hs0, hsegRo0, _⟩ := padAppend_spec (b := ByteArray.empty) (off := Interp.dataStart)
    (seg := l.roBytes) (by simp)
  have ⟨hs1, hsegRw1, hp1⟩ := padAppend_spec (b := b0) (off := l.rwBase) (seg := l.rwBytes)
    (by dsimp only [b0]; rw [hs0]; exact hgeRo)
  exact ⟨hs1, hp1 hsegRo0, hsegRw1, hgeRo⟩

theorem initMem3_spec (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) :
    let buf := l.initMem3 bs₁ bs₂ bs₃
    buf.size = l.spInit3 bs₁ bs₂ bs₃ ∧
    SegmentAt buf Interp.dataStart l.roBytes ∧
    SegmentAt buf l.rwBase l.rwBytes ∧
    SegmentAt buf l.addr1 bs₁ ∧
    SegmentAt buf (l.addr2 bs₁) bs₂ ∧
    SegmentAt buf (l.addr3 bs₁ bs₂) bs₃ ∧
    Interp.dataStart + l.roBytes.size ≤ l.rwBase ∧
    l.rwBase + l.rwBytes.size ≤ l.addr1 ∧
    l.addr1 + bs₁.size ≤ l.addr2 bs₁ ∧
    l.addr2 bs₁ + bs₂.size ≤ l.addr3 bs₁ bs₂ ∧
    l.addr3 bs₁ bs₂ + bs₃.size ≤ l.spLo3 bs₁ bs₂ bs₃ := by
  have ⟨hs1, hsegRo, hsegRw, hgeRo⟩ := initData_spec l
  have hgeA1 : l.rwBase + l.rwBytes.size ≤ l.addr1 := alignUp_ge _ 16
  have hgeA2 : l.addr1 + bs₁.size ≤ l.addr2 bs₁ := alignUp_ge _ 16
  have hgeA3 : l.addr2 bs₁ + bs₂.size ≤ l.addr3 bs₁ bs₂ := alignUp_ge _ 16
  have hgeSp : l.addr3 bs₁ bs₂ + bs₃.size ≤ l.spLo3 bs₁ bs₂ bs₃ := alignUp_ge _ 16
  let b2 := padAppend l.initData l.addr1 bs₁
  let b3 := padAppend b2 (l.addr2 bs₁) bs₂
  let b4 := padAppend b3 (l.addr3 bs₁ bs₂) bs₃
  have ⟨hs2, hseg1, hp2⟩ := padAppend_spec (b := l.initData) (off := l.addr1) (seg := bs₁)
    (by rw [hs1]; exact hgeA1)
  have ⟨hs3, hseg2, hp3⟩ := padAppend_spec (b := b2) (off := l.addr2 bs₁) (seg := bs₂)
    (by dsimp only [b2]; rw [hs2]; exact hgeA2)
  have ⟨hs4, hseg3, hp4⟩ := padAppend_spec (b := b3) (off := l.addr3 bs₁ bs₂) (seg := bs₃)
    (by dsimp only [b3]; rw [hs3]; exact hgeA3)
  have hsp : l.spLo3 bs₁ bs₂ bs₃ + l.entryMaxStack = l.spInit3 bs₁ bs₂ bs₃ := rfl
  have ⟨hs5, _, hp5⟩ := padAppend_spec (b := b4) (off := l.spInit3 bs₁ bs₂ bs₃)
    (seg := ByteArray.empty) (by dsimp only [b4]; rw [hs4]; omega)
  exact ⟨by simpa [MemLayout.initMem3] using hs5,
    hp5 (hp4 (hp3 (hp2 hsegRo))),
    hp5 (hp4 (hp3 (hp2 hsegRw))),
    hp5 (hp4 (hp3 hseg1)),
    hp5 (hp4 hseg2),
    hp5 hseg3,
    hgeRo, hgeA1, hgeA2, hgeA3, hgeSp⟩

theorem initMem3_size (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) :
    (l.initMem3 bs₁ bs₂ bs₃).size = l.spInit3 bs₁ bs₂ bs₃ :=
  (initMem3_spec l bs₁ bs₂ bs₃).1

theorem initMem1_spec (l : MemLayout) :
    let buf := l.initMem1
    buf.size = l.spInit1 ∧
    SegmentAt buf Interp.dataStart l.roBytes ∧
    SegmentAt buf l.rwBase l.rwBytes ∧
    Interp.dataStart + l.roBytes.size ≤ l.rwBase ∧
    l.rwBase + l.rwBytes.size ≤ l.spLo1 := by
  have ⟨hs1, hsegRo, hsegRw, hgeRo⟩ := initData_spec l
  have hgeSp : l.rwBase + l.rwBytes.size ≤ l.spLo1 := alignUp_ge _ 16
  have hsp : l.spLo1 + l.entryMaxStack = l.spInit1 := rfl
  have ⟨hs2, _, hp2⟩ := padAppend_spec (b := l.initData) (off := l.spInit1)
    (seg := ByteArray.empty) (by rw [hs1]; omega)
  exact ⟨by simpa only [MemLayout.initMem1, ByteArray.size_empty, Nat.add_zero] using hs2,
    hp2 hsegRo, hp2 hsegRw, hgeRo, hgeSp⟩

theorem initMem1_size (l : MemLayout) : l.initMem1.size = l.spInit1 :=
  (initMem1_spec l).1

theorem layout_bounds (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray) :
    l.addr1 + bs₁.size ≤ l.spInit3 bs₁ bs₂ bs₃ ∧
    l.addr2 bs₁ + bs₂.size ≤ l.spInit3 bs₁ bs₂ bs₃ ∧
    l.addr3 bs₁ bs₂ + bs₃.size ≤ l.spInit3 bs₁ bs₂ bs₃ := by
  have ⟨_, _, _, _, _, _, _, _, h1, h2, h3⟩ := initMem3_spec l bs₁ bs₂ bs₃
  unfold MemLayout.spInit3
  omega

theorem mem_inter_union_left {w} {m₁ m₂ m₃ : Mem w}
    (h1 : m₁.inter m₃ = ∅) (h2 : m₂.inter m₃ = ∅) : (m₁.union m₂).inter m₃ = ∅ :=
  Mem.inter_symm_empty (Mem.inter_union_right_iff.mpr
    ⟨Mem.inter_symm_empty h1, Mem.inter_symm_empty h2⟩)

abbrev DomainSub {n : Nat} (m₁ m₂ : Mem n) : Prop :=
  ∀ k, k ∈ m₁ → k ∈ m₂

def StackFreeZone (ro m : Mem 64) (spLo sp : UInt64) : Prop :=
  ∀ a : BitVec 64, spLo.toNat ≤ a.toNat → a.toNat < sp.toNat → (ro.union m) a = none

structure MemInv {w : AddrWidth} (romem mOrig : Mem w.bits) (spLo sp : UInt64)
    (m : Mem w.bits) : Prop where
  disjR   : romem.inter m = ∅
  sub     : DomainSub m mOrig
  zone    : StackFreeZone (embedMem romem) (embedMem m) spLo sp
  topFree : romem (BitVec.allOnes w.bits) = none ∧ m (BitVec.allOnes w.bits) = none

theorem stackFreeZone_of_domainSub {ro m₁ m₂ : Mem 64} {spLo sp : UInt64}
    (hz : StackFreeZone ro m₂ spLo sp) (hsub : DomainSub m₁ m₂) :
    StackFreeZone ro m₁ spLo sp := by
  intro a hlo hhi
  have h0 := hz a hlo hhi
  cases hro : ro a with
  | some _ => simp [Mem.union, hro] at h0
  | none =>
    cases hm : m₁ a with
    | none => simp [Mem.union, hro, hm]
    | some _ =>
      have hk2 := hsub a (by simp [hm])
      cases hm2 : m₂ a with
      | none => simp [hm2] at hk2
      | some _ => simp [Mem.union, hro, hm2] at h0

theorem topFree_of_domainSub {w : AddrWidth} {m₁ m₂ : Mem w.bits}
    (ht : m₂ (BitVec.allOnes w.bits) = none) (hsub : DomainSub m₁ m₂) :
    m₁ (BitVec.allOnes w.bits) = none := by
  cases hm : m₁ (BitVec.allOnes w.bits)
  · rfl
  · exact absurd (hsub (BitVec.allOnes w.bits) (by simp [hm])) (by simp [ht])

theorem MemInv.of_sub {w : AddrWidth} {ro mO m₁ m₂ : Mem w.bits} {spLo sp : UInt64}
    (h : MemInv ro mO spLo sp m₁) (hsub : DomainSub m₂ m₁) :
    MemInv ro mO spLo sp m₂ :=
  ⟨Mem.inter_empty_of_disjoint (fun k hr hm => Mem.not_mem_of_inter_empty h.disjR hr (hsub k hm)),
   fun k hk => h.sub k (hsub k hk),
   stackFreeZone_of_domainSub h.zone (fun k hk => by
     simp only [Mem.mem_iff_isSome, embedMem] at hk ⊢
     split at hk
     · simp only [*, ↓reduceIte]; exact hsub _ hk
     · cases hk),
   ⟨h.topFree.1, topFree_of_domainSub h.topFree.2 hsub⟩⟩

theorem unmapRegion_reclaimSlab {mEnd m' : Mem 64} {p : BitVec 64} {sz : Nat}
    {bs : List UInt8} (hlen : bs.length = sz)
    (hdisj : m'.inter (bs.At p) = ∅) (hunion : (bs.At p).union m' = mEnd) :
    Boxed.unmapRegion mEnd p sz = m' := by
  have hir : ∀ a, Boxed.inRange p bs.length a = true ↔ a ∈ bs.At p := fun a => by
    rw [Boxed.inRange_iff, mem_At_iff]
  funext a
  unfold Boxed.unmapRegion
  by_cases hin : Boxed.inRange p sz a = true
  · simp only [hin, ↓reduceIte]
    have hnot :=
      Mem.not_mem_of_inter_empty (Mem.inter_symm_empty hdisj) ((hir a).mp (hlen.symm ▸ hin))
    cases hm : m' a with
    | none => rfl
    | some _ => simp [hm] at hnot
  · simp only [hin, Bool.false_eq_true, ↓reduceIte, ← hunion, Mem.union]
    have hnot : a ∉ bs.At p := fun h => hin (hlen ▸ (hir a).mpr h)
    cases hb : (bs.At p) a with
    | none => simp
    | some _ => exact absurd (by simp [hb]) hnot

theorem stackAlloc_bounds {s : Boxed.State} {size : Nat} {align : Align}
    (hsz : size < 2 ^ 31) (hspLe : s.sp ≤ s.spInit)
    (hlo4k : 4096 ≤ s.spLo.toNat) (hfit : s.spLo.toNat + (size + align.bytes) ≤ s.sp.toNat)
    (hz : StackFreeZone s.romem s.m s.spLo s.sp) :
    let sz32 := UInt32.ofNat size
    let log2 := UInt8.ofNat align.log2
    let pBv := Boxed.stackAllocPtr s.sp sz32 log2
    let p := UInt64.ofBitVec pBv
    Boxed.stackAllocOk s sz32 log2 ∧ pBv ≠ 0#64 ∧ pBv.toNat % align.bytes = 0 ∧
    pBv.toNat + size < 2 ^ 64 ∧ p.toNat + size ≤ s.sp.toNat ∧
    s.sp.toNat - p.toNat ≤ size + align.bytes ∧
    (∀ bs : List UInt8, bs.length = size →
      StackFreeZone s.romem (s.m.union (bs.At pBv)) s.spLo p ∧
      s.m.inter (bs.At pBv) = ∅ ∧ s.romem.inter (bs.At pBv) = ∅) := by
  let pBv := Boxed.stackAllocPtr s.sp (UInt32.ofNat size) (UInt8.ofNat align.log2)
  have ⟨hpow, hlog, haPos, _⟩ := align_props align
  have hszNat : (UInt32.ofNat size).toNat = size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hszLe : (UInt32.ofNat size).toUInt64 ≤ s.sp := by
    rw [UInt64.le_iff_toNat_le, UInt32.toNat_toUInt64, hszNat]
    omega
  have hspLt := s.sp.toNat_lt
  have hspInitLe := UInt64.le_iff_toNat_le.mp hspLe
  have hpEq : pBv.toNat = ((s.sp.toNat - size) / align.bytes) * align.bytes := by
    dsimp only [pBv]
    unfold Boxed.stackAllocPtr
    rw [alignMask_and_toBitVec _ hlog, hpow, UInt64.toNat_sub_of_le _ _ hszLe,
      UInt32.toNat_toUInt64, hszNat, BitVec.toNat_ofNat]
    have := Nat.div_mul_le_self (s.sp.toNat - size) align.bytes
    exact Nat.mod_eq_of_lt (by omega)
  have := Nat.mod_lt (s.sp.toNat - size) haPos
  have := Nat.div_add_mod (s.sp.toNat - size) align.bytes
  have hpLo : s.spLo.toNat ≤ pBv.toNat := by rw [hpEq, Nat.mul_comm]; omega
  have hpHi : pBv.toNat + size ≤ s.sp.toNat := by rw [hpEq, Nat.mul_comm]; omega
  have hpDiff : s.sp.toNat - pBv.toNat ≤ size + align.bytes := by rw [hpEq, Nat.mul_comm]; omega
  have hun : Boxed.allUnmapped (s.romem.union s.m) pBv size := by
    intro i hi
    have hadd : (pBv + BitVec.ofNat 64 i).toNat = pBv.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hz _ (by omega) (by omega)
  have hok : Boxed.stackAllocOk s (UInt32.ofNat size) (UInt8.ofNat align.log2) := by
    refine ⟨hlog, by omega, hspLe, hszLe,
      UInt64.lt_iff_toNat_lt.mpr (by change 0 < pBv.toNat; omega),
      UInt64.le_iff_toNat_le.mpr hpLo, ?_, by rwa [hszNat]⟩
    change pBv.toNat + (UInt32.ofNat size).toNat ≤ s.spInit.toNat
    omega
  have hpNe : pBv ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    simp at this
    omega
  have hpLt : pBv.toNat + size < 2 ^ 64 := by omega
  refine ⟨hok, hpNe, by rw [hpEq, Nat.mul_mod_left], hpLt, hpHi, hpDiff, fun bs hbs => ?_⟩
  have hdisjAll := Boxed.disjoint_at_of_allUnmapped (by rwa [hbs])
  have ⟨hdRo, hdM⟩ := Mem.inter_union_right_iff.mp (Mem.inter_symm_empty hdisjAll)
  refine ⟨fun a halo hahi => ?_, Mem.inter_symm_empty hdM, Mem.inter_symm_empty hdRo⟩
  have hnotB : a ∉ bs.At pBv := fun hmem => by
    rcases (mem_At_iff ..).mp hmem with ⟨i, hi, rfl⟩
    have hadd : (pBv + BitVec.ofNat 64 i).toNat = pBv.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    change (pBv + BitVec.ofNat 64 i).toNat < pBv.toNat at hahi
    omega
  have h0 := hz a halo (by change a.toNat < pBv.toNat at hahi; omega)
  cases hb : (bs.At pBv) a with
  | some _ => exact absurd (by simp [hb]) hnotB
  | none =>
    rw [← Mem.union_assoc]
    show ((s.romem.union s.m).union (bs.At pBv)) a = none
    simp only [Mem.union, hb]
    exact h0

def FrameEqBelow (d : Nat) (f₁ f₂ : List UInt64) : Prop :=
  ∀ i : Slot, i.toNat < d → Boxed.frameGet f₂ i = Boxed.frameGet f₁ i

theorem frameEqBelow_trans {d : Nat} {f₁ f₂ f₃ : List UInt64}
    (h12 : FrameEqBelow d f₁ f₂) (h23 : FrameEqBelow d f₂ f₃) : FrameEqBelow d f₁ f₃ :=
  fun i hi => (h23 i hi).trans (h12 i hi)

theorem frameEqBelow_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {f₁ f₂ : List UInt64}
    (h : FrameEqBelow d₂ f₁ f₂) : FrameEqBelow d₁ f₁ f₂ :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hle)

theorem slotsMatch_of_frameEqBelow {f₁ f₂ : List UInt64} {base depth : Nat} {ts : List Ty}
    {vs : vars Ty.Interp ts} (hbd : base + ts.length ≤ depth) (hd : depth ≤ 65536)
    (hfe : FrameEqBelow depth f₁ f₂) (hm : SlotsMatch f₁ base vs) : SlotsMatch f₂ base vs := by
  induction ts generalizing base with
  | nil => trivial
  | cons _ _ ih =>
    rcases vs with ⟨_, _⟩
    simp only [List.length_cons] at hbd
    exact ⟨(hfe (UInt16.ofNat base) (by rw [u16_ofNat_toNat (by omega)]; omega)).trans hm.1,
      ih (by omega) hm.2⟩

theorem u32_ofNat_of_slice {code : Array Instr} {pc : Nat} {ins : List Instr}
    (hsz : code.size < 2 ^ 32) (hsl : CodeSliceAt code pc ins) : (UInt32.ofNat pc).toNat = pc := by
  have := hsl.bound
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem u32_add_one_of_slice {code : Array Instr} {pc : Nat} {x : Instr} {xs : List Instr}
    (hsz : code.size < 2 ^ 32) (hsl : CodeSliceAt code pc (x :: xs)) :
    (UInt32.ofNat pc + 1 : UInt32) = UInt32.ofNat (pc + 1) := by
  have h1 := hsl.bound
  simp only [List.length_cons] at h1
  have hpc := u32_ofNat_of_slice hsz hsl
  apply UInt32.toNat.inj
  rw [Boxed.pc_add_one_toNat_u32 (pc := UInt32.ofNat pc) (by omega) hsz, hpc,
    UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem opPost_state_eq {s0 s1 : Boxed.State} {k d : Nat} {pc' : UInt32} {m' : Mem 64}
    (hp : OpPost s0 s1 k d m') (hpc : s1.pc = pc') :
    s1 = { s0 with pc := pc', frame := s1.frame, m := m' } := by
  cases s1
  cases s0
  simp only [Boxed.State.mk.injEq] at hpc ⊢
  exact ⟨hpc, trivial, hp.romemEq, hp.memEq, hp.stkEq, hp.retCountEq,
    hp.spEq, hp.spLoEq, hp.spInitEq, hp.slabsEq⟩

theorem zeroExtend_ofNat_eq {w : AddrWidth} {n : Nat} (hn : n < 2 ^ w.bits) :
    (BitVec.ofNat w.bits n).zeroExtend 64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hn])

theorem at_topFree {w : AddrWidth} {a : BitVec w.bits} {bs : List UInt8}
    (hb : a.toNat + bs.length < 2 ^ w.bits) : (bs.At a) (BitVec.allOnes w.bits) = none := by
  rw [Mem.At_apply_of_le (by omega), dite_eq_right (by rw [BitVec.toNat_allOnes]; omega)]

structure BodyCtx {w : AddrWidth} (P : Boxed.Prog) (rs : List Ty) (env : Body.Env w)
    (Q_sem : Body.State w → vars Ty.Interp rs → Prop) where
  fn         : FnMeta
  stk        : List Boxed.SavedFrame
  spLo       : UInt64
  spInit     : UInt64
  spRet      : UInt64
  slabsRet   : List (BitVec 64 × Nat × UInt64)
  freeSlots  : List Nat
  baseDepth  : Nat
  fBase      : List UInt64
  mOrig      : Mem w.bits
  Q_box      : Mem 64 → List UInt64 → Prop
  numSlotsLe : fn.numSlots.toNat ≤ 256
  codeLt     : P.code.size < 2 ^ 32
  fnsLt      : P.fns.size < 2 ^ 32
  spLo4k     : 4096 ≤ spLo.toNat
  spLeInit   : spRet ≤ spInit
  spInitLt   : spInit.toNat < 2 ^ w.bits
  retOk : ∀ (pc : Nat) (resBase : Slot) (f : List UInt64) (s_sem : Body.State w)
      (rets : vars Ty.Interp rs),
    CodeSliceAt P.code pc (emitFreeSlots freeSlots ++ [.hot (.ret resBase)]) →
    f.length = fn.numSlots.toNat →
    FrameEqBelow baseDepth fBase f →
    Boxed.readSlice f resBase.toNat rs.length = encVars rets →
    Q_sem s_sem rets →
    DomainSub s_sem.mem mOrig →
    Boxed.Wp P
      { pc := UInt32.ofNat pc, frame := f, romem := embedMem env.ro, m := embedMem s_sem.mem,
        stk, retCount := fn.retCount, sp := spRet, spLo, spInit, slabs := slabsRet }
      Q_box

abbrev BodyCtx.mkState {w P rs env Q_sem} (ctx : BodyCtx (w := w) P rs env Q_sem)
    (pc : Nat) (f : List UInt64) (m : Mem w.bits) : Boxed.State :=
  { pc := UInt32.ofNat pc
    frame := f
    romem := embedMem env.ro
    m := embedMem m
    stk := ctx.stk
    retCount := ctx.fn.retCount
    sp := ctx.spRet
    spLo := ctx.spLo
    spInit := ctx.spInit
    slabs := ctx.slabsRet }

def LabelRel {w : AddrWidth} {P : Boxed.Prog} {rs : List Ty} {env : Body.Env w}
    {Q_sem : Body.State w → vars Ty.Interp rs → Prop}
    (ctx : BodyCtx P rs env Q_sem) (f_cur : List UInt64) (depth_cur : Nat) :
    ∀ ts, CompileLabel ts → Pre w ts → Prop :=
  fun ts lbl pre =>
    ∃ ownerDepth : Nat,
      ownerDepth ≤ lbl.paramBase ∧ lbl.paramBase + ts.length ≤ depth_cur ∧
      ∀ (f_jump : List UInt64) (s_sem : Body.State w) (xs : vars Ty.Interp ts),
        pre s_sem xs →
        f_jump.length = ctx.fn.numSlots.toNat →
        FrameEqBelow ownerDepth f_cur f_jump →
        SlotsMatch f_jump lbl.paramBase xs →
        MemInv env.ro ctx.mOrig ctx.spLo ctx.spRet s_sem.mem →
        Boxed.Wp P (ctx.mkState lbl.pc f_jump s_sem.mem) ctx.Q_box

def FnRel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    (P : Boxed.Prog) :
    ∀ as rs, CompileFn as rs → Fn as rs → Prop :=
  fun as rs cf fwp =>
    ∃ (hIdx : cf.idx < P.fns.size),
      let callee := P.fns[cf.idx]'hIdx
      callee.arity.toNat = as.length ∧ callee.retCount.toNat = rs.length ∧
      callee.arity.toNat ≤ callee.numSlots.toNat ∧
      ∀ (romem : Mem w.bits) (s_sem : Body.State w) (xs : vars Ty.Interp as)
        (Q_sem : Body.State w → vars Ty.Interp rs → Prop) (Q_box : Mem 64 → List UInt64 → Prop)
        (f : List UInt64) (stk : List Boxed.SavedFrame)
        (sp spLo spInit : UInt64) (slabs : List (BitVec 64 × Nat × UInt64)),
        runFn fwp ⟨romem⟩ s_sem xs Q_sem →
        f.length = callee.numSlots.toNat →
        SlotsMatch f 0 xs →
        MemInv romem s_sem.mem spLo sp s_sem.mem →
        4096 ≤ spLo.toNat →
        sp ≤ spInit →
        spInit.toNat < 2 ^ w.bits →
        spLo.toNat + cf.maxStack ≤ sp.toNat →
        (∀ (pc : Nat) (resBase : Slot) (f_end : List UInt64) (s_end : Body.State w)
            (rets : vars Ty.Interp rs),
          CodeSliceAt P.code pc [.hot (.ret resBase)] →
          Boxed.readSlice f_end resBase.toNat rs.length = encVars rets →
          Q_sem s_end rets →
          DomainSub s_end.mem s_sem.mem →
          Boxed.Wp P
            { pc := UInt32.ofNat pc, frame := f_end, romem := embedMem romem,
              m := embedMem s_end.mem, stk, retCount := callee.retCount,
              sp, spLo, spInit, slabs }
            Q_box) →
        Boxed.Wp P
          { pc := callee.entry, frame := f, romem := embedMem romem, m := embedMem s_sem.mem,
            stk, retCount := callee.retCount, sp, spLo, spInit, slabs }
          Q_box

abbrev BodyGoal {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    (P : Boxed.Prog) {rs : List Ty} (env : Body.Env w)
    (s_sem : Body.State w) (b_sem : Body (WpVarFn w Fn) rs)
    (Q_sem : Body.State w → vars Ty.Interp rs → Prop) : Prop :=
  ∀ (ctx : BodyCtx P rs env Q_sem) (depth pc : Nat) (f : List UInt64)
    (b_comp : Body CompileVar rs),
    ctx.baseDepth ≤ depth →
    f.length = ctx.fn.numSlots.toNat →
    FrameEqBelow ctx.baseDepth ctx.fBase f →
    CodeSliceAt P.code pc (emitBody ctx.freeSlots depth pc b_comp).1 →
    (emitBody ctx.freeSlots depth pc b_comp).2.1 ≤ ctx.fn.numSlots.toNat →
    ctx.spLo.toNat + (emitBody ctx.freeSlots depth pc b_comp).2.2 ≤ ctx.spRet.toNat →
    MemInv env.ro ctx.mOrig ctx.spLo ctx.spRet s_sem.mem →
    Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq) b_comp b_comp →
    (∀ (f' : List UInt64) (d' : Nat), depth ≤ d' → FrameEqBelow depth f f' →
      Body.Forall₂ (ValRel P f' d') (LabelRel ctx f' d') (FnRel runFn P) b_comp b_sem) →
    Boxed.Wp P (ctx.mkState pc f s_sem.mem) ctx.Q_box

abbrev LoopGoal {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    (P : Boxed.Prog) {rs : List Ty} (env : Body.Env w)
    (s_sem : Body.State w) (b_sem : Body (WpVarFn w Fn) rs)
    (Q_sem : Body.State w → vars Ty.Interp rs → Prop) : Prop :=
  ∀ {t_c t_b : List Ty} {init_s : args (WpVarFn w Fn) t_c}
    {body_s : Pre w t_c → Pre w t_b → vars Ty.Interp t_c → Body (WpVarFn w Fn) rs}
    {after_s : vars Ty.Interp t_b → Body (WpVarFn w Fn) rs},
    b_sem = @Body.loop (WpVarFn w Fn) rs t_c t_b init_s body_s after_s →
    ∀ (ctx : BodyCtx P rs env Q_sem) (depth pcLoop bLen : Nat) (f : List UInt64)
      (body_c : CompileLabel t_c → CompileLabel t_b → vars CompileVal t_c → Body CompileVar rs)
      (after_c : vars CompileVal t_b → Body CompileVar rs),
    let loopDepth := depth + max t_c.length t_b.length
    let lblC : CompileLabel t_c := { pc := pcLoop, paramBase := depth }
    let lblB : CompileLabel t_b := { pc := pcLoop + bLen, paramBase := depth }
    ctx.baseDepth ≤ depth →
    f.length = ctx.fn.numSlots.toNat →
    FrameEqBelow ctx.baseDepth ctx.fBase f →
    SlotsMatch f depth (evalArgs init_s) →
    loopDepth ≤ ctx.fn.numSlots.toNat →
    CodeSliceAt P.code pcLoop
      (emitBody ctx.freeSlots loopDepth pcLoop (body_c lblC lblB (slotVars depth t_c))).1 →
    CodeSliceAt P.code (pcLoop + bLen)
      (emitBody ctx.freeSlots (depth + t_b.length) (pcLoop + bLen)
        (after_c (slotVars depth t_b))).1 →
    (emitBody ctx.freeSlots loopDepth pcLoop
      (body_c lblC lblB (slotVars depth t_c))).2.1 ≤ ctx.fn.numSlots.toNat →
    (emitBody ctx.freeSlots (depth + t_b.length) (pcLoop + bLen)
      (after_c (slotVars depth t_b))).2.1 ≤ ctx.fn.numSlots.toNat →
    ctx.spLo.toNat + (emitBody ctx.freeSlots loopDepth pcLoop
      (body_c lblC lblB (slotVars depth t_c))).2.2 ≤ ctx.spRet.toNat →
    ctx.spLo.toNat + (emitBody ctx.freeSlots (depth + t_b.length) (pcLoop + bLen)
      (after_c (slotVars depth t_b))).2.2 ≤ ctx.spRet.toNat →
    MemInv env.ro ctx.mOrig ctx.spLo ctx.spRet s_sem.mem →
    Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq)
      (body_c lblC lblB (slotVars depth t_c)) (body_c lblC lblB (slotVars depth t_c)) →
    Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq)
      (after_c (slotVars depth t_b)) (after_c (slotVars depth t_b)) →
    (∀ f' d', depth ≤ d' → FrameEqBelow depth f f' →
      ∀ c₁ c₂ b₁ b₂, LabelRel ctx f' d' t_c c₁ c₂ → LabelRel ctx f' d' t_b b₁ b₂ →
        ∀ a₁ a₂, Vars.Forall₂ (ValRel P f' d') t_c a₁ a₂ →
          Body.Forall₂ (ValRel P f' d') (LabelRel ctx f' d') (FnRel runFn P)
            (body_c c₁ b₁ a₁) (body_s c₂ b₂ a₂)) →
    (∀ f' d', depth ≤ d' → FrameEqBelow depth f f' →
      ∀ a₁ a₂, Vars.Forall₂ (ValRel P f' d') t_b a₁ a₂ →
        Body.Forall₂ (ValRel P f' d') (LabelRel ctx f' d') (FnRel runFn P)
          (after_c a₁) (after_s a₂)) →
    Boxed.Wp P (ctx.mkState pcLoop f s_sem.mem) ctx.Q_box

theorem body_and_loop_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {P : Boxed.Prog} {rs : List Ty}
    {env : Body.Env w} {s_sem : Body.State w} {b_sem : Body (WpVarFn w Fn) rs}
    {Q_sem : Body.State w → vars Ty.Interp rs → Prop}
    (hwp : Body.Wp runFn env s_sem b_sem Q_sem) :
    BodyGoal runFn P env s_sem b_sem Q_sem ∧ LoopGoal runFn P env s_sem b_sem Q_sem := by
  induction hwp with
  | @ret s_sem _ xs_sem hq =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms _ hmi _ hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @ret xs_comp _ hxs =>
      have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
      have hnumLe := ctx.numSlotsLe
      have hgen :
          (emitBody ctx.freeSlots depth pc (.ret xs_comp)).1 =
            copyArgsTo depth xs_comp ++ emitFreeSlots ctx.freeSlots ++
              [.hot (.ret (UInt16.ofNat depth))] →
          depth + rs.length ≤ ctx.fn.numSlots.toNat →
          Boxed.Wp P (ctx.mkState pc f s_sem.mem) ctx.Q_box := fun hceq hms' => by
        rw [hceq, List.append_assoc] at hslice
        have hsliceCopy :
            CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
              (copyArgsTo depth xs_comp) := by
          change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
          rw [hpc32]
          exact codeSliceAt_append_left hslice
        refine (copyArgsTo_sound (s := ctx.mkState pc f s_sem.mem) ctx.codeLt (Nat.le_refl _)
          (by rwa [hflen]) (by change f.length ≤ 65536; omega) hsliceCopy hxs).trans ?_
        rintro s1 ⟨hp1, hsm1⟩
        have hslice2 := codeSliceAt_append_right hslice
        have huD := u16_ofNat_toNat (n := depth) (by omega)
        have hpc1 : s1.pc = UInt32.ofNat (pc + (copyArgsTo depth xs_comp).length) :=
          UInt32.toNat.inj (by rw [hp1.pcEq, hpc32, u32_ofNat_of_slice ctx.codeLt hslice2])
        have hs1 := opPost_state_eq hp1 hpc1
        have hread : Boxed.readSlice s1.frame (UInt16.ofNat depth).toNat rs.length =
            encVars (evalArgs xs_sem) := by
          rw [huD]
          exact readSlice_of_slotsMatch (by omega) hsm1
        exact hs1.symm ▸ ctx.retOk _ (UInt16.ofNat depth) s1.frame s_sem _
          hslice2 (hp1.frameLen.trans hflen)
          (frameEqBelow_trans hfb (frameEqBelow_mono hbd hp1.frameBelow))
          hread hq hmi.sub
      cases rs with
      | nil =>
        cases xs_comp
        cases xs_sem
        exact ctx.retOk pc 0 f s_sem ()
          (by simpa [emitBody, emitRet] using hslice) hflen hfb rfl hq hmi.sub
      | cons r_hd ts =>
        cases ts with
        | nil =>
          rcases xs_comp with ⟨a, ⟨⟩⟩
          rcases xs_sem with ⟨_, ⟨⟩⟩
          cases a with
          | imm _ =>
            exact hgen (by simp [emitBody, emitRet]) (by simpa [emitBody, emitRet] using hms)
          | var cv =>
            cases cv with
            | slot sl =>
              cases hxs.1 with
              | @var _ v2 hsl =>
                have hslRd : Boxed.readSlice f sl.toNat 1 = encVars (ts := [r_hd]) (v2, ()) := by
                  simp [Boxed.readSlice, encVars]
                  exact hsl.2
                exact ctx.retOk pc sl f s_sem (v2, ())
                  (by simpa [emitBody, emitRet] using hslice) hflen hfb hslRd hq hmi.sub
            | roAddr _ | rwAddr _ =>
              exact hgen (by simp [emitBody, emitRet]) (by simpa [emitBody, emitRet] using hms)
        | cons _ _ =>
          exact hgen (by simp [emitBody, emitRet]) (by simpa [emitBody, emitRet] using hms)

  | @call l_d t' s_sem _ xs_sem _ _ Q' hf _ ihk =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms hstk hmi hself hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @call _ _ fn_c _ xs_c _ k_c _ hfn hxs _ =>
      rcases hfn with ⟨hIdx, har, hret, harLe, hcallee⟩
      simp only [emitBody] at hslice hms hstk
      have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
      have hnumLe := ctx.numSlotsLe
      have hslice' : CodeSliceAt P.code pc
          (copyArgsTo depth xs_c ++
            (.hot (.call (UInt32.ofNat fn_c.idx)
              (if l_d.isEmpty then 0 else UInt16.ofNat depth)
              (if t'.isEmpty then 0 else UInt16.ofNat depth)) ::
            (emitBody ctx.freeSlots (depth + t'.length)
              (pc + (copyArgsTo depth xs_c).length + 1) (k_c (slotVars depth t'))).1)) := by
        simpa [List.append_assoc] using hslice
      have hsliceCopy : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
          (copyArgsTo depth xs_c) := by
        change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
        rw [hpc32]
        exact codeSliceAt_append_left hslice'
      have hsliceR := codeSliceAt_append_right hslice'
      refine (copyArgsTo_sound (s := ctx.mkState pc f s_sem.mem) ctx.codeLt (Nat.le_refl _)
        (by change depth + l_d.length ≤ f.length; omega)
        (by change f.length ≤ 65536; omega) hsliceCopy hxs).trans ?_
      rintro s1 ⟨hp1, hsm1⟩
      let argBase : Slot := if l_d.isEmpty then 0 else UInt16.ofNat depth
      let retBase : Slot := if t'.isEmpty then 0 else UInt16.ofNat depth
      have hgetCall : P.code[s1.pc.toNat]? =
          some (.hot (.call (UInt32.ofNat fn_c.idx) argBase retBase)) := by
        rw [hp1.pcEq, hpc32]
        exact codeSliceAt_cons_head? hsliceR
      have hidx32 : (UInt32.ofNat fn_c.idx).toNat = fn_c.idx := by
        have := ctx.fnsLt
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hgetFn : P.fns[(UInt32.ofNat fn_c.idx).toNat]? = some (P.fns[fn_c.idx]'hIdx) := by
        rw [hidx32, Array.getElem?_eq_getElem hIdx]
      refine Boxed.Wp.step_hot hgetCall ⟨P.fns[fn_c.idx]'hIdx, hgetFn, fun tail htail => ?_⟩
        (fun _ h => h)
      have huD := u16_ofNat_toNat (n := depth) (by omega)
      have hArgsEq : Boxed.readSlice s1.frame argBase.toNat (P.fns[fn_c.idx]'hIdx).arity.toNat =
          encVars (evalArgs xs_sem) := by
        cases l_d with
        | nil => cases xs_sem; rw [har]; rfl
        | cons _ _ =>
          simp only [argBase, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, huD, har]
          exact readSlice_of_slotsMatch (by omega) hsm1
      have hNextEq : Boxed.callNextState s1 (P.fns[fn_c.idx]'hIdx) argBase retBase tail =
          { pc := (P.fns[fn_c.idx]'hIdx).entry
            frame :=
              Boxed.readSlice s1.frame argBase.toNat (P.fns[fn_c.idx]'hIdx).arity.toNat ++ tail
            romem := embedMem env.ro
            m := embedMem s_sem.mem
            stk := {
              pc := s1.pc + 1
              frame := s1.frame
              retBase
              retCount := ctx.fn.retCount } :: ctx.stk
            retCount := (P.fns[fn_c.idx]'hIdx).retCount
            sp := ctx.spRet
            spLo := ctx.spLo
            spInit := ctx.spInit
            slabs := ctx.slabsRet } := by
        simp [Boxed.callNextState, hp1.romemEq, hp1.memEq, hp1.stkEq, hp1.retCountEq,
          hp1.spEq, hp1.spLoEq, hp1.spInitEq, hp1.slabsEq]
      rw [hNextEq]
      refine hcallee env.ro s_sem (evalArgs xs_sem) Q' ctx.Q_box _ _
        ctx.spRet ctx.spLo ctx.spInit ctx.slabsRet
        hf (by simp [htail]; omega) (slotsMatch_append hArgsEq (by omega))
        ⟨hmi.disjR, fun _ h => h, hmi.zone, hmi.topFree⟩
        ctx.spLo4k ctx.spLeInit ctx.spInitLt (by omega) ?_
      intro pc_r resBase f_end s_end rets hslR hrsR hqR hsubR
      have hgetRet : P.code[(UInt32.ofNat pc_r).toNat]? = some (.hot (.ret resBase)) := by
        rw [u32_ofNat_of_slice ctx.codeLt hslR]
        exact codeSliceAt_singleton_get? hslR
      refine Boxed.Wp.step_hot hgetRet (K := (· = _)) rfl ?_
      rintro _ rfl
      have hpcK : (s1.pc + 1 : UInt32) =
          UInt32.ofNat (pc + (copyArgsTo depth xs_c).length + 1) := by
        have hs1Pc : s1.pc = UInt32.ofNat (pc + (copyArgsTo depth xs_c).length) :=
          UInt32.toNat.inj (by rw [hp1.pcEq, hpc32, u32_ofNat_of_slice ctx.codeLt hsliceR])
        rw [hs1Pc]
        exact u32_add_one_of_slice ctx.codeLt hsliceR
      have hselfK : Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq)
          (k_c (slotVars depth t')) (k_c (slotVars depth t')) := by
        cases hself with
        | call _ _ hkS => exact hkS _ _ (Vars.Forall₂_eq_iff.mpr rfl)
      have hfeW : FrameEqBelow depth s1.frame
          (Boxed.writeSlice s1.frame retBase.toNat (encVars rets)) := by
        cases t' with
        | nil => cases rets; exact fun _ _ => rfl
        | cons _ _ =>
          simp only [retBase, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, huD]
          exact fun j hj => Boxed.frameGet_writeSlice_out _ _ _ j (.inl hj)
      have hsmW : SlotsMatch (Boxed.writeSlice s1.frame retBase.toNat (encVars rets))
          depth rets := by
        cases t' with
        | nil => cases rets; trivial
        | cons t₀ ts' =>
          simp only [retBase, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, huD]
          exact slotsMatch_writeSlice (by rw [hp1.frameLen, hflen]; omega)
            (by rw [hp1.frameLen, hflen]; omega)
      dsimp only
      rw [hpcK, hret, hrsR]
      refine (ihk s_end rets hqR).1 ctx (depth + t'.length) _
        (Boxed.writeSlice s1.frame retBase.toNat (encVars rets)) (k_c (slotVars depth t'))
        (by omega) (by rw [Boxed.writeSlice_length, hp1.frameLen, hflen])
        (frameEqBelow_trans hfb (frameEqBelow_mono hbd (frameEqBelow_trans hp1.frameBelow hfeW)))
        (codeSliceAt_cons_tail hsliceR)
        (Nat.le_trans (Nat.le_max_right _ _) hms)
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstk)
        (hmi.of_sub hsubR) hselfK ?_
      intro f' d' hd' hfe'
      have hfeTot := frameEqBelow_trans (frameEqBelow_trans hp1.frameBelow hfeW)
        (frameEqBelow_mono (by omega) hfe')
      cases hrel f' d' (by omega) hfeTot with
      | call _ _ hkR =>
        exact hkR _ _ (varsRel_slotVars (by omega) (by omega)
          (slotsMatch_of_frameEqBelow (Nat.le_refl _) (by omega) hfe' hsmW))

  | @letin s_sem t' _ _ _ _ _ op hop _ ihk =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms hstk hmi hself hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @letin _ _ xs_c _ _ k_c _ hxs _ =>
      simp only [emitBody, Nat.max_le] at hslice hms hstk
      have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
      have hnumLe := ctx.numSlotsLe
      have hsliceOp : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
          (emitOp depth (depth + t'.length) op xs_c).1 := by
        change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
        rw [hpc32]
        exact codeSliceAt_append_left hslice
      refine (emitOp_sound (s := ctx.mkState pc f s_sem.mem) op ctx.codeLt
        (Nat.le_refl _) (Nat.le_refl _) (hflen.symm ▸ hms.1.2)
        (by change f.length ≤ 65536; omega) hsliceOp hxs hop).trans ?_
      rintro s1 ⟨hp1, res, hsm1, hR⟩
      have hsliceK := codeSliceAt_append_right hslice
      have hpc1 : s1.pc = UInt32.ofNat
          (pc + (emitOp depth (depth + t'.length) op xs_c).1.length) :=
        UInt32.toNat.inj (by rw [hp1.pcEq, hpc32, u32_ofNat_of_slice ctx.codeLt hsliceK])
      have hs1 := opPost_state_eq hp1 hpc1
      have hselfK : Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq)
          (k_c (slotVars depth t')) (k_c (slotVars depth t')) := by
        cases hself with
        | letin _ hkS => exact hkS _ _ (Vars.Forall₂_eq_iff.mpr rfl)
      refine hs1.symm ▸ (ihk res hR).1 ctx (depth + t'.length) _ s1.frame
        (k_c (slotVars depth t')) (by omega) (hp1.frameLen.trans hflen)
        (frameEqBelow_trans hfb (frameEqBelow_mono hbd hp1.frameBelow))
        hsliceK hms.2 hstk hmi hselfK ?_
      intro f' d' hd' hfe'
      have hfeTot := frameEqBelow_trans hp1.frameBelow (frameEqBelow_mono (by omega) hfe')
      cases hrel f' d' (by omega) hfeTot with
      | letin _ hkR =>
        exact hkR _ _ (varsRel_slotVars (by omega) (by omega)
          (slotsMatch_of_frameEqBelow (Nat.le_refl _) (by omega) hfe' hsm1))

  | @memop s_sem t' _ _ _ _ _ op hop _ ihk =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms hstk hmi hself hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @memop _ _ xs_c _ _ k_c _ hxs _ =>
      simp only [emitBody, Nat.max_le] at hslice hms hstk
      have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
      have hnumLe := ctx.numSlotsLe
      have hsliceOp : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
          (emitMemOp depth (depth + t'.length) op xs_c).1 := by
        change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
        rw [hpc32]
        exact codeSliceAt_append_left hslice
      refine (emitMemOp_sound (s := ctx.mkState pc f s_sem.mem) op rfl rfl
        hmi.topFree.1 hmi.topFree.2 ctx.codeLt
        (Nat.le_refl _) (Nat.le_refl _) (hflen.symm ▸ hms.1.2)
        (by change f.length ≤ 65536; omega) (embedMem_inter_empty hmi.disjR)
        hsliceOp hxs hop).trans ?_
      rintro s1 ⟨m1, hm1, hp1, hsub1, res, hsm1, hR⟩
      have hsliceK := codeSliceAt_append_right hslice
      have hpc1 : s1.pc = UInt32.ofNat
          (pc + (emitMemOp depth (depth + t'.length) op xs_c).1.length) :=
        UInt32.toNat.inj (by rw [hp1.pcEq, hpc32, u32_ofNat_of_slice ctx.codeLt hsliceK])
      have hs1 := opPost_state_eq hp1 hpc1
      rw [hm1] at hs1
      have hselfK : Body.Forall₂ (fun _ => Eq) SameParamBase (fun _ _ => Eq)
          (k_c (slotVars depth t')) (k_c (slotVars depth t')) := by
        cases hself with
        | memop _ hkS => exact hkS _ _ (Vars.Forall₂_eq_iff.mpr rfl)
      refine hs1.symm ▸ (ihk ⟨m1⟩ res hR).1 ctx (depth + t'.length) _ s1.frame
        (k_c (slotVars depth t')) (by omega) (hp1.frameLen.trans hflen)
        (frameEqBelow_trans hfb (frameEqBelow_mono hbd hp1.frameBelow))
        hsliceK hms.2 hstk (hmi.of_sub hsub1) hselfK ?_
      intro f' d' hd' hfe'
      have hfeTot := frameEqBelow_trans hp1.frameBelow (frameEqBelow_mono (by omega) hfe')
      cases hrel f' d' (by omega) hfeTot with
      | memop _ hkR =>
        exact hkR _ _ (varsRel_slotVars (by omega) (by omega)
          (slotsMatch_of_frameEqBelow (Nat.le_refl _) (by omega) hfe' hsm1))

  | @ite s_sem c_s _ _ _ _ _ iht ihf =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms hstk hmi hself hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @ite c_c _ t_c f_c _ _ hc _ _ =>
      cases hself with
      | ite _ hselfT hselfF =>
        have hrelT : ∀ f' d', depth ≤ d' → FrameEqBelow depth f f' →
            Body.Forall₂ (ValRel P f' d') (LabelRel ctx f' d') (FnRel runFn P) t_c _ :=
          fun f' d' hd' hfe' => by cases hrel f' d' hd' hfe' with | ite _ h _ => exact h
        have hrelF : ∀ f' d', depth ≤ d' → FrameEqBelow depth f f' →
            Body.Forall₂ (ValRel P f' d') (LabelRel ctx f' d') (FnRel runFn P) f_c _ :=
          fun f' d' hd' hfe' => by cases hrel f' d' hd' hfe' with | ite _ _ h => exact h
        cases c_c with
        | imm b =>
          cases hc
          simp only [emitBody] at hslice hms hstk
          by_cases hb : (b == 1#1) = true <;>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hslice hms hstk
          · exact (iht (by simpa [Arg.eval] using hb)).1 ctx depth pc f t_c
              hbd hflen hfb hslice hms hstk hmi hselfT hrelT
          · have hb0 : b = 0#1 := (BitVec.eq_zero_or_eq_one b).resolve_right (by simpa using hb)
            exact (ihf hb0).1 ctx depth pc f f_c
              hbd hflen hfb hslice hms hstk hmi hselfF hrelF
        | var cv =>
          cases cv with
          | slot sc =>
            cases hc with
            | @var _ v hval =>
              simp only [emitBody, Nat.max_le] at hslice hms hstk
              let pcF := pc + 1 + (emitBody ctx.freeSlots depth (pc + 1) t_c).1.length
              have hgetBr : P.code[(ctx.mkState pc f s_sem.mem).pc.toNat]? =
                  some (.hot (.beqz sc (UInt32.ofNat pcF))) := by
                change P.code[(UInt32.ofNat pc).toNat]? = _
                rw [u32_ofNat_of_slice ctx.codeLt hslice]
                exact codeSliceAt_cons_head? hslice
              refine Boxed.Wp.step_hot hgetBr (K := (· = _)) rfl ?_
              rintro _ rfl
              have hsliceTF := codeSliceAt_cons_tail hslice
              rcases BitVec.eq_zero_or_eq_one v with h0 | h1
              · have hbz : (Boxed.frameGet f sc == 0) = true :=
                  beq_iff_eq.mpr (hval.2.trans ((encTy_bool_eq_zero _).mpr h0))
                simp only [hbz, ↓reduceIte]
                exact (ihf h0).1 ctx depth pcF f f_c hbd hflen hfb
                  (codeSliceAt_append_right hsliceTF) hms.2
                  (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstk)
                  hmi hselfF hrelF
              · have hbz : (Boxed.frameGet f sc == 0) = false :=
                  beq_eq_false_iff_ne.mpr (fun he => by
                    have := (encTy_bool_eq_zero _).mp (hval.2.symm.trans he)
                    rw [h1] at this; cases this)
                simp only [hbz, Bool.false_eq_true, ↓reduceIte,
                  u32_add_one_of_slice ctx.codeLt hslice]
                exact (iht h1).1 ctx depth (pc + 1) f t_c hbd hflen hfb
                  (codeSliceAt_append_left hsliceTF) hms.1
                  (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstk)
                  hmi hselfT hrelT

  | @goto ts s_sem l_s _ xs_sem hl =>
    refine ⟨?_, fun heq => by cases heq⟩
    intro ctx depth pc f b_comp _ hflen _ hslice hms _ hmi _ hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @goto _ xs_c _ lbl_c _ hxs hlbl =>
      rcases hlbl with ⟨ownerDepth, hOwPb, hPbD, hJump⟩
      have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
      have hnumLe := ctx.numSlotsLe
      cases ts with
      | nil =>
        cases xs_c
        cases xs_sem
        have hgetJmp : P.code[(UInt32.ofNat pc).toNat]? =
            some (.hot (.jmp (UInt32.ofNat lbl_c.pc))) := by
          rw [hpc32]
          exact codeSliceAt_singleton_get? (by simpa [emitBody, emitGoto] using hslice)
        refine Boxed.Wp.step_hot hgetJmp (K := (· = _)) rfl ?_
        rintro _ rfl
        exact hJump f s_sem () hl hflen (fun _ _ => rfl) trivial hmi
      | cons t ts =>
        cases ts with
        | nil =>
          rcases xs_c with ⟨a, ⟨⟩⟩
          rcases xs_sem with ⟨va, ⟨⟩⟩
          simp only [emitBody, emitGoto] at hslice hms
          simp only [List.length_singleton] at hPbD
          have hsliceCopy : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
              (emitCopyTo lbl_c.paramBase a) := by
            change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
            rw [hpc32]
            exact codeSliceAt_append_left hslice
          refine (emitCopyTo_sound (s := ctx.mkState pc f s_sem.mem) ctx.codeLt
            (by change lbl_c.paramBase < f.length; omega)
            (by change f.length ≤ 65536; omega) hsliceCopy hxs.1).trans ?_
          rintro s1 ⟨hp1, hv1⟩
          have hgetJmp : P.code[s1.pc.toNat]? =
              some (.hot (.jmp (UInt32.ofNat lbl_c.pc))) := by
            rw [hp1.pcEq, hpc32]
            exact codeSliceAt_singleton_get? (codeSliceAt_append_right hslice)
          refine Boxed.Wp.step_hot hgetJmp (K := (· = _)) rfl ?_
          rintro _ rfl
          rw [show { s1 with pc := UInt32.ofNat lbl_c.pc } =
            ctx.mkState lbl_c.pc s1.frame s_sem.mem by rw [opPost_state_eq hp1 rfl]]
          exact hJump s1.frame s_sem (va.eval, ()) hl (hp1.frameLen.trans hflen)
            (frameEqBelow_mono hOwPb hp1.frameBelow) ⟨hv1, trivial⟩ hmi
        | cons t₂ rest =>
          simp only [emitBody, emitGoto] at hslice hms
          have hslice' : CodeSliceAt P.code pc
              (copyArgsTo depth xs_c ++
                (movSlice lbl_c.paramBase depth (t :: t₂ :: rest).length ++
                  [.hot (.jmp (UInt32.ofNat lbl_c.pc))])) := by
            simpa [List.append_assoc] using hslice
          have hsliceCopy : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
              (copyArgsTo depth xs_c) := by
            change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
            rw [hpc32]
            exact codeSliceAt_append_left hslice'
          refine (copyArgsTo_sound (s := ctx.mkState pc f s_sem.mem) ctx.codeLt (Nat.le_refl _)
            (by rwa [hflen]) (by change f.length ≤ 65536; omega) hsliceCopy hxs).trans ?_
          rintro s1 ⟨hp1, hsm1⟩
          have hslice2 := codeSliceAt_append_right hslice'
          have hsliceMov : CodeSliceAt P.code s1.pc.toNat
              (movSlice lbl_c.paramBase depth (t :: t₂ :: rest).length) := by
            rw [hp1.pcEq, hpc32]
            exact codeSliceAt_append_left hslice2
          refine (movSlice_sound ctx.codeLt hPbD (by rwa [hp1.frameLen, hflen])
            (by rw [hp1.frameLen]; change f.length ≤ 65536; omega) hsliceMov hsm1).trans ?_
          rintro s2 ⟨hp2, hsm2⟩
          have hgetJmp : P.code[s2.pc.toNat]? =
              some (.hot (.jmp (UInt32.ofNat lbl_c.pc))) := by
            rw [hp2.pcEq, hp1.pcEq, hpc32]
            simpa [movSlice_length] using
              codeSliceAt_singleton_get? (codeSliceAt_append_right hslice2)
          refine Boxed.Wp.step_hot hgetJmp (K := (· = _)) rfl ?_
          rintro _ rfl
          have hs2eq := opPost_state_eq
            ((hp1.weaken (by omega : lbl_c.paramBase ≤ depth)).trans (hp1.memEq ▸ hp2)) rfl
          rw [show { s2 with pc := UInt32.ofNat lbl_c.pc } =
            ctx.mkState lbl_c.pc s2.frame s_sem.mem by rw [hs2eq]]
          exact hJump s2.frame s_sem _ hl (hp2.frameLen.trans (hp1.frameLen.trans hflen))
            (frameEqBelow_trans (frameEqBelow_mono (by omega) hp1.frameBelow)
              (frameEqBelow_mono hOwPb hp2.frameBelow))
            hsm2 hmi

  | @loop s_sem Q_sem t_b t_c init_w body_w after_w P_c P_b _ _ _ ihbody ihcont ihafter =>
    have hLoop : LoopGoal runFn P env s_sem
        (@Body.loop (WpVarFn w Fn) rs t_c t_b init_w body_w after_w) Q_sem := by
      intro _ _ _ _ _ heq ctx depth pcLoop bLen f body_c after_c loopDepth lblC lblB
        hbd hflen hfb hsm hld hsliceB hsliceA hmsB hmsA hstkB hstkA
        hmi hselfB hselfA hrelB hrelA
      cases heq
      have hnumLe := ctx.numSlotsLe
      refine ihbody.1 ctx loopDepth pcLoop f (body_c lblC lblB (slotVars depth t_c))
        (by omega) hflen hfb hsliceB hmsB hstkB hmi hselfB ?_
      intro f' d' hd' hfe'
      have hfe0 := frameEqBelow_mono (by omega : depth ≤ loopDepth) hfe'
      have hlblC : LabelRel ctx f' d' t_c lblC P_c := by
        refine ⟨depth, Nat.le_refl _, by dsimp only [lblC, loopDepth] at hd' ⊢; omega,
          fun fJ sJ arg_c hpc hflJ hfeJ hsmJ hmiJ => ?_⟩
        have hfeTot := frameEqBelow_trans hfe0 hfeJ
        exact (ihcont sJ arg_c hpc).2 rfl ctx depth pcLoop bLen fJ body_c after_c
          hbd hflJ (frameEqBelow_trans hfb (frameEqBelow_mono hbd hfeTot))
          (by rwa [evalArgs_varArgs]) hld hsliceB hsliceA hmsB hmsA hstkB hstkA hmiJ
          hselfB hselfA
          (fun f'' d'' hd'' hfe'' => hrelB f'' d'' hd'' (frameEqBelow_trans hfeTot hfe''))
          (fun f'' d'' hd'' hfe'' => hrelA f'' d'' hd'' (frameEqBelow_trans hfeTot hfe''))
      have hlblB : LabelRel ctx f' d' t_b lblB P_b := by
        refine ⟨depth, Nat.le_refl _, by dsimp only [lblB, loopDepth] at hd' ⊢; omega,
          fun fJ sJ arg_b hpb hflJ hfeJ hsmJ hmiJ => ?_⟩
        have hfeTot := frameEqBelow_trans hfe0 hfeJ
        refine (ihafter sJ arg_b hpb).1 ctx (depth + t_b.length) (pcLoop + bLen) fJ
          (after_c (slotVars depth t_b))
          (by omega) hflJ (frameEqBelow_trans hfb (frameEqBelow_mono hbd hfeTot))
          hsliceA hmsA hstkA hmiJ hselfA ?_
        intro f'' d'' hd'' hfe''
        have hfeAll := frameEqBelow_trans hfeTot
          (frameEqBelow_mono (by omega : depth ≤ depth + t_b.length) hfe'')
        exact hrelA f'' d'' (by omega) hfeAll _ _
          (varsRel_slotVars (by omega) (by omega)
            (slotsMatch_of_frameEqBelow (Nat.le_refl _) (by omega) hfe'' hsmJ))
      exact hrelB f' d' (by omega) hfe0 lblC P_c lblB P_b hlblC hlblB _ _
        (varsRel_slotVars (by omega) (by omega)
          (slotsMatch_of_frameEqBelow (by omega) (by omega) hfe' hsm))
    refine ⟨?_, hLoop⟩
    intro ctx depth pc f b_comp hbd hflen hfb hslice hms hstk hmi hself hrel
    cases hrel f depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @loop _ _ init_c init_s body_c body_s after_c after_s hinit _ _ =>
      cases hself with
      | loop _ hselfB hselfA =>
        simp only [emitBody, Nat.max_le] at hslice hms hstk
        have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
        have hnumLe := ctx.numSlotsLe
        let loopDepth := depth + max t_c.length t_b.length
        let pcLoop := pc + (copyArgsTo depth init_c).length
        let dumC : CompileLabel t_c := { pc := 0, paramBase := depth }
        let dumB : CompileLabel t_b := { pc := 0, paramBase := depth }
        let bLen := bodyLen ctx.freeSlots.length loopDepth
          (body_c dumC dumB (slotVars depth t_c))
        let lblC : CompileLabel t_c := { pc := pcLoop, paramBase := depth }
        let lblB : CompileLabel t_b := { pc := pcLoop + bLen, paramBase := depth }
        have hcbLen : (emitBody ctx.freeSlots loopDepth pcLoop
            (body_c lblC lblB (slotVars depth t_c))).1.length = bLen :=
          emitBody_length_eq ctx.freeSlots loopDepth pcLoop
            (hselfB lblC dumC lblB dumB rfl rfl _ _ (Vars.Forall₂_eq_iff.mpr rfl))
        have hsliceBA := codeSliceAt_append_right (by simpa [List.append_assoc] using hslice)
        have hsliceCopy : CodeSliceAt P.code (ctx.mkState pc f s_sem.mem).pc.toNat
            (copyArgsTo depth init_c) := by
          change CodeSliceAt P.code (UInt32.ofNat pc).toNat _
          rw [hpc32]
          exact codeSliceAt_append_left (by simpa [List.append_assoc] using hslice)
        have hsliceB := codeSliceAt_append_left hsliceBA
        have hsliceA : CodeSliceAt P.code (pcLoop + bLen)
            (emitBody ctx.freeSlots (depth + t_b.length) (pcLoop + bLen)
              (after_c (slotVars depth t_b))).1 := by
          have h := codeSliceAt_append_right hsliceBA
          rwa [hcbLen] at h
        refine (copyArgsTo_sound (s := ctx.mkState pc f s_sem.mem) ctx.codeLt (Nat.le_refl _)
          (by change depth + t_c.length ≤ f.length; omega)
          (by change f.length ≤ 65536; omega) hsliceCopy hinit).trans ?_
        rintro s1 ⟨hp1, hsm1⟩
        have hpc1 : s1.pc = UInt32.ofNat pcLoop :=
          UInt32.toNat.inj (by rw [hp1.pcEq, hpc32, u32_ofNat_of_slice ctx.codeLt hsliceBA])
        have hfb1 := frameEqBelow_trans hfb (frameEqBelow_mono hbd hp1.frameBelow)
        have hfl1 := hp1.frameLen.trans hflen
        have hrelB := fun f' d' hd' hfe' => by
          cases hrel f' d' hd' (frameEqBelow_trans hp1.frameBelow hfe') with
          | loop _ hb _ => exact hb
        have hrelA := fun f' d' hd' hfe' => by
          cases hrel f' d' hd' (frameEqBelow_trans hp1.frameBelow hfe') with
          | loop _ _ ha => exact ha
        have hselfB' := hselfB lblC lblC lblB lblB rfl rfl (slotVars depth t_c)
          (slotVars depth t_c) (Vars.Forall₂_eq_iff.mpr rfl)
        have hselfA' := hselfA (slotVars depth t_b)
          (slotVars depth t_b) (Vars.Forall₂_eq_iff.mpr rfl)
        have hstkB := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstk
        have hstkA := Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstk
        exact (opPost_state_eq hp1 hpc1).symm ▸
          hLoop rfl ctx depth pcLoop bLen s1.frame body_c after_c hbd hfl1 hfb1 hsm1
            hms.1 hsliceB hsliceA hms.2.1 hms.2.2
            hstkB hstkA hmi hselfB' hselfA' hrelB hrelA

theorem body_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {P : Boxed.Prog} {rs : List Ty} {env : Body.Env w}
    {s_sem : Body.State w} {b_sem : Body (WpVarFn w Fn) rs}
    {Q_sem : Body.State w → vars Ty.Interp rs → Prop}
    (hwp : Body.Wp runFn env s_sem b_sem Q_sem) : BodyGoal runFn P env s_sem b_sem Q_sem :=
  (body_and_loop_sound hwp).1

theorem funcDef_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {P : Boxed.Prog} {as rs : List Ty}
    {romem : Mem w.bits} {Q_sem : Body.State w → vars Ty.Interp rs → Prop}
    {f_comp : FuncDef w CompileVar as rs} {f_sem : FuncDef w (WpVarFn w Fn) as rs}
    {code : List Instr} {ms stk pc depth : Nat} {freeSlots : List Nat}
    (hcomp : compileFuncDef pc depth freeSlots f_comp = .ok (code, ms, stk))
    (hself : FuncDef.Forall₂ (fun _ => Eq) (fun _ _ => Eq) f_comp f_comp)
    (ctx : BodyCtx P rs ⟨romem⟩ Q_sem) (s_sem : Body.State w) (xs : vars Ty.Interp as)
    (hwp : FuncDef.Wp runFn ⟨romem⟩ s_sem f_sem xs Q_sem)
    (hasLe : as.length ≤ depth) (hdEq : ctx.baseDepth = depth)
    (hfsEq : ctx.freeSlots = freeSlots) (hflen : ctx.fBase.length = ctx.fn.numSlots.toNat)
    (hsm : SlotsMatch ctx.fBase 0 xs) (hslice : CodeSliceAt P.code pc code)
    (hms : ms ≤ ctx.fn.numSlots.toNat) (hstk : ctx.spLo.toNat + stk ≤ ctx.spRet.toNat)
    (hmi : MemInv romem ctx.mOrig ctx.spLo ctx.spRet s_sem.mem)
    (hrel : ∀ f' d', depth ≤ d' → FrameEqBelow depth ctx.fBase f' →
      FuncDef.Forall₂ (ValRel P f' d') (FnRel runFn P) f_comp f_sem) :
    Boxed.Wp P (ctx.mkState pc ctx.fBase s_sem.mem) ctx.Q_box := by
  induction f_comp generalizing Q_sem f_sem code ms stk pc depth freeSlots ctx s_sem with
  | stackalloc size align k_c ih =>
    cases hrel ctx.fBase depth (Nat.le_refl _) (fun _ _ => rfl) with
    | @stackalloc _ _ _ k_s _ =>
      cases hself with
      | stackalloc hkSelf =>
        unfold compileFuncDef at hcomp
        have hpc32 := u32_ofNat_of_slice ctx.codeLt hslice
        have hnumLe := ctx.numSlotsLe
        by_cases hsz0 : (size == 0) = true <;>
          simp only [hsz0, Bool.false_eq_true, ↓reduceIte] at hcomp
        · have hszEq : size = 0 := beq_iff_eq.mp hsz0
          cases hc' :
              compileFuncDef (pc + 1) (depth + 1) freeSlots
                (k_c (.slot (UInt16.ofNat depth))) with
          | error _ => rw [hc'] at hcomp; cases hcomp
          | ok res =>
            rcases res with ⟨code', ms', stk'⟩
            rw [hc'] at hcomp
            simp only [Except.ok.injEq, Prod.mk.injEq] at hcomp
            obtain ⟨rfl, rfl, rfl⟩ := hcomp
            have hgetMov : P.code[(ctx.mkState pc ctx.fBase s_sem.mem).pc.toNat]? =
                some (.hot (.movi (UInt16.ofNat depth) (UInt64.ofNat align.bytes))) := by
              change P.code[(UInt32.ofNat pc).toNat]? = _
              rw [hpc32]
              exact codeSliceAt_cons_head? hslice
            refine Boxed.Wp.step_hot hgetMov (K := (· = _)) rfl ?_
            rintro _ rfl
            rw [u32_add_one_of_slice ctx.codeLt hslice]
            let a : BitVec w.bits := BitVec.ofNat w.bits align.bytes
            have ⟨_, _, haPos, haDvd⟩ := align_props align
            have ⟨hwLo, hwHi⟩ := addrWidth_bits_bounds w
            have haLt : align.bytes < 2 ^ w.bits := by
              have := Nat.le_of_dvd (by decide : 0 < 4096) haDvd; omega
            have haToNat : a.toNat = align.bytes := by simp [a, Nat.mod_eq_of_lt haLt]
            have h0At : ByteArray.empty.toList.At a = ∅ := by
              rw [ByteArray.toList_eq_data_toList]; funext _; rfl
            have haNe : a ≠ 0 := fun h => by
              have h0 := congrArg BitVec.toNat h
              rw [haToNat] at h0; change align.bytes = 0 at h0; omega
            have hwp' := hwp a ByteArray.empty haNe (by simp [hszEq]) (by simp [haToNat])
              (by rw [haToNat, hszEq]; exact haLt)
              (by rw [h0At]; exact ⟨Mem.inter_empty_right _, Mem.inter_empty_right _⟩)
            rw [h0At, Mem.union_empty_right, Body.State.withMem_mem] at hwp'
            let f1 := Boxed.frameSet ctx.fBase (UInt16.ofNat depth) (UInt64.ofNat align.bytes)
            have huD := u16_ofNat_toNat (n := depth) (by omega)
            have hfe01 : FrameEqBelow depth ctx.fBase f1 := fun i hi =>
              Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega)
            let ctx1 : BodyCtx P rs ⟨romem⟩
                (fun state' r => ∃ (memM : Mem w.bits) (b' : ByteArray),
                  b'.size = size ∧ memM.inter (b'.toList.At a) = ∅ ∧
                  (b'.toList.At a).union memM = state'.mem ∧ Q_sem ⟨memM⟩ r) :=
              { ctx with
                baseDepth := depth + 1
                fBase := f1
                retOk := fun pc' resBase f' s' rets hsl' hfl' hfb' hrs' hq' hsub' => by
                  rcases hq' with ⟨memM, b', hblen', _, hu', hq0⟩
                  have hbs0 := List.eq_nil_of_length_eq_zero
                    ((byteArray_toList_length b').trans (hblen'.trans hszEq))
                  rw [hbs0] at hu'
                  have h0 : ([] : List UInt8).At a = ∅ := funext (fun _ => rfl)
                  rw [h0, Mem.union_empty_left] at hu'
                  cases s'
                  dsimp only [Body.State.mem] at hu' hsub' ⊢
                  subst hu'
                  exact ctx.retOk pc' resBase f' ⟨memM⟩ rets hsl' hfl'
                    (frameEqBelow_trans (hdEq ▸ hfe01) (frameEqBelow_mono (by omega) hfb'))
                    hrs' hq0 hsub' }
            refine ih _ hc' (hkSelf _ _ rfl) ctx1 s_sem hwp' (by omega) rfl hfsEq
              (by simp [ctx1, f1, hflen])
              (slotsMatch_of_frameEqBelow (by omega) (by omega) hfe01 hsm)
              (codeSliceAt_cons_tail hslice) (by dsimp only [ctx1]; omega) hstk hmi ?_
            intro f' d' hd' hfe'
            cases hrel f' d' (by omega)
              (frameEqBelow_trans hfe01 (frameEqBelow_mono (by omega) hfe')) with
            | stackalloc hkR =>
              refine hkR _ a ⟨by omega, ?_⟩
              rw [hfe' (UInt16.ofNat depth) (by omega),
                Boxed.frameGet_frameSet_same _ _ _ (by rw [hflen]; omega)]
              apply UInt64.toNat.inj
              rw [encTy_toNat, haToNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        · by_cases hszLt : size < 2 ^ 31 <;>
            simp only [hszLt, ↓reduceIte] at hcomp
          · cases hc' :
                compileFuncDef (pc + 1) (depth + 2) ((depth + 1) :: freeSlots)
                  (k_c (.slot (UInt16.ofNat depth))) with
            | error _ => rw [hc'] at hcomp; cases hcomp
            | ok res =>
              rcases res with ⟨code', ms', stk'⟩
              rw [hc'] at hcomp
              simp only [Except.ok.injEq, Prod.mk.injEq] at hcomp
              obtain ⟨rfl, rfl, rfl⟩ := hcomp
              have hfitAlloc :
                  (ctx.mkState pc ctx.fBase s_sem.mem).spLo.toNat + (size + align.bytes) ≤
                    (ctx.mkState pc ctx.fBase s_sem.mem).sp.toNat := by
                dsimp only [BodyCtx.mkState]
                omega
              obtain ⟨hok, hpNe, hpAl, hpLt, hpHi, hpDiff, hBs⟩ :=
                stackAlloc_bounds (s := ctx.mkState pc ctx.fBase s_sem.mem) (align := align)
                  hszLt ctx.spLeInit ctx.spLo4k hfitAlloc hmi.zone
              have hgetAlloc : P.code[(ctx.mkState pc ctx.fBase s_sem.mem).pc.toNat]? =
                  some (.slow (.stackAlloc (UInt16.ofNat depth) (UInt16.ofNat (depth + 1))
                    (UInt32.ofNat size) (UInt8.ofNat align.log2))) := by
                change P.code[(UInt32.ofNat pc).toNat]? = _
                rw [hpc32]
                exact codeSliceAt_cons_head? hslice
              refine Boxed.Wp.step_slow hgetAlloc (K := fun s' => Boxed.Wp P s' ctx.Q_box)
                ⟨hok, fun bs hbs => ?_⟩ (fun _ h => h)
              have hsz32 : (UInt32.ofNat size).toNat = size := by
                rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              rw [hsz32] at hbs
              obtain ⟨hz1, hdisjM, hdisjRo⟩ := hBs bs hbs
              let pBv := Boxed.stackAllocPtr ctx.spRet (UInt32.ofNat size) (UInt8.ofNat align.log2)
              let p := UInt64.ofBitVec pBv
              let pW : BitVec w.bits := pBv.truncate w.bits
              have hspInitLe := UInt64.le_iff_toNat_le.mp ctx.spLeInit
              have hspInitLt := ctx.spInitLt
              have hpWLt : pBv.toNat + size < 2 ^ w.bits :=
                Nat.lt_of_le_of_lt (Nat.le_trans hpHi hspInitLe) hspInitLt
              have hpWTn : pW.toNat = pBv.toNat := by
                simp only [pW, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
                  Nat.mod_eq_of_lt (by omega : pBv.toNat < 2 ^ w.bits)]
              have hpWAt : ∀ bs' : List UInt8, bs'.length = size →
                  embedMem (bs'.At pW) = bs'.At pBv := fun bs' hbs' => by
                rw [embedMem_At (by omega)]
                congr 1
                exact BitVec.eq_of_toNat_eq (by simp [hpWTn, pBv.isLt])
              have hdisjRoW : romem.inter (bs.At pW) = ∅ :=
                inter_empty_of_embedMem (by rwa [hpWAt bs hbs])
              let ba : ByteArray := ⟨bs.toArray⟩
              have hbaList : ba.toList = bs := ByteArray.toList_eq_data_toList ba
              have hwp' := hwp pW ba
                (fun h => hpNe (BitVec.eq_of_toNat_eq (by rw [← hpWTn, h]; rfl)))
                (by change bs.toArray.size = size; simpa using hbs) (by rwa [hpWTn])
                (by rwa [hpWTn])
                (by rw [hbaList]; exact ⟨inter_empty_of_embedMem (by rwa [hpWAt bs hbs]), hdisjRoW⟩)
              rw [hbaList] at hwp'
              have hpc1 := u32_add_one_of_slice ctx.codeLt hslice
              let f1 := Boxed.frameSet (Boxed.frameSet ctx.fBase (UInt16.ofNat (depth + 1))
                ctx.spRet) (UInt16.ofNat depth) p
              have huD := u16_ofNat_toNat (n := depth) (by omega)
              have huD1 := u16_ofNat_toNat (n := depth + 1) (by omega)
              have hfe01 : FrameEqBelow depth ctx.fBase f1 := fun i hi => by
                dsimp only [f1]
                rw [Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega),
                  Boxed.frameGet_frameSet_ne _ _ _ _ (fun h => by subst h; omega)]
              have hsp1Le : p ≤ ctx.spInit := by
                rw [UInt64.le_iff_toNat_le]
                have : p.toNat + size ≤ ctx.spRet.toNat := hpHi
                omega
              let ctx1 : BodyCtx P rs ⟨romem⟩
                  (fun state' r => ∃ (memM : Mem w.bits) (b' : ByteArray),
                    b'.size = size ∧ memM.inter (b'.toList.At pW) = ∅ ∧
                    (b'.toList.At pW).union memM = state'.mem ∧ Q_sem ⟨memM⟩ r) :=
                { ctx with
                  spRet := p
                  slabsRet := (pBv, size, ctx.spRet) :: ctx.slabsRet
                  freeSlots := (depth + 1) :: freeSlots
                  baseDepth := depth + 2
                  fBase := f1
                  mOrig := ctx.mOrig.union (bs.At pW)
                  spLeInit := hsp1Le
                  retOk := fun pc' resBase f' s' rets hsl' hfl' hfb' hrs' hq' hsub' => by
                    rcases hq' with ⟨memM, b', hblen', hd', hu', hq0⟩
                    have hblenL : b'.toList.length = size :=
                      (byteArray_toList_length b').trans hblen'
                    have hsl'' : CodeSliceAt P.code pc'
                        (.slow (.stackFree (UInt16.ofNat (depth + 1))) ::
                          (emitFreeSlots freeSlots ++ [.hot (.ret resBase)])) := by
                      simpa [emitFreeSlots] using hsl'
                    have hsave : Boxed.frameGet f' (UInt16.ofNat (depth + 1)) = ctx.spRet := by
                      rw [hfb' (UInt16.ofNat (depth + 1)) (by omega)]
                      dsimp only [f1]
                      rw [Boxed.frameGet_frameSet_ne _ _ _ _
                          (u16_ofNat_ne (by omega) (by omega) (by omega)),
                        Boxed.frameGet_frameSet_same _ _ _ (by rw [hflen]; omega)]
                    have hunmap := unmapRegion_reclaimSlab hblenL
                      (by rw [← hpWAt b'.toList hblenL]; exact embedMem_inter_empty hd')
                      (by rw [← hpWAt b'.toList hblenL, ← embedMem_union, hu'])
                    have hpc'1 := u32_add_one_of_slice ctx.codeLt hsl''
                    have hsub0 : DomainSub memM ctx.mOrig :=
                      Mem.reclaim_mem_subset (hbs.trans hblenL.symm) hd' hu' hsub'
                    have hgetFree : P.code[(UInt32.ofNat pc').toNat]? =
                        some (.slow (.stackFree (UInt16.ofNat (depth + 1)))) := by
                      rw [u32_ofNat_of_slice ctx.codeLt hsl'']
                      exact codeSliceAt_cons_head? hsl''
                    refine Boxed.Wp.step_slow hgetFree
                      ⟨hsave, show _ = _ from rfl⟩ (fun _ h => ?_)
                    subst h
                    rw [hunmap, hpc'1]
                    exact ctx.retOk (pc' + 1) resBase f' ⟨memM⟩ rets
                      (hfsEq ▸ codeSliceAt_cons_tail hsl'') hfl'
                      (frameEqBelow_trans (hdEq ▸ hfe01) (frameEqBelow_mono (by omega) hfb'))
                      hrs' hq0 hsub0 }
              have hNext : Boxed.stackAllocNextState (ctx.mkState pc ctx.fBase s_sem.mem)
                  (UInt16.ofNat depth) (UInt16.ofNat (depth + 1))
                  (UInt32.ofNat size) (UInt8.ofNat align.log2) bs =
                  ctx1.mkState (pc + 1) f1 (s_sem.mem.union (bs.At pW)) := by
                dsimp only [Boxed.stackAllocNextState, ctx1, BodyCtx.mkState, pBv, p, f1]
                rw [hpc1, hsz32, embedMem_union, hpWAt bs hbs]
              rw [hNext]
              have hpStk : ctx.spLo.toNat + stk' ≤ p.toNat := by
                have : ctx.spRet.toNat - p.toNat ≤ size + align.bytes := hpDiff
                have : p.toNat + size ≤ ctx.spRet.toNat := hpHi
                omega
              have hmi1 : MemInv romem ctx1.mOrig ctx1.spLo ctx1.spRet
                  (s_sem.mem.union (bs.At pW)) :=
                ⟨Mem.inter_union_right_iff.mpr ⟨hmi.disjR, hdisjRoW⟩,
                 fun k hk => (Mem.mem_union_iff ..).mpr
                   (((Mem.mem_union_iff ..).mp hk).elim (fun h => .inl (hmi.sub k h)) .inr),
                 by rw [embedMem_union, hpWAt bs hbs]; exact hz1,
                 ⟨hmi.topFree.1, by simp only [Mem.union, hmi.topFree.2,
                   at_topFree (by omega : pW.toNat + bs.length < 2 ^ w.bits)]; rfl⟩⟩
              refine ih _ hc' (hkSelf _ _ rfl) ctx1 ⟨s_sem.mem.union (bs.At pW)⟩ hwp'
                (by omega) rfl rfl (by simp [ctx1, f1, hflen])
                (slotsMatch_of_frameEqBelow (by omega) (by omega) hfe01 hsm)
                (codeSliceAt_cons_tail hslice) (by dsimp only [ctx1]; omega) hpStk hmi1 ?_
              intro f' d' hd' hfe'
              cases hrel f' d' (by omega)
                (frameEqBelow_trans hfe01 (frameEqBelow_mono (by omega) hfe')) with
              | stackalloc hkR =>
                refine hkR _ pW ⟨by omega, ?_⟩
                rw [hfe' (UInt16.ofNat depth) (by omega),
                  Boxed.frameGet_frameSet_same _ _ _ (by simp [hflen]; omega)]
                apply UInt64.toNat.inj
                rw [encTy_toNat, hpWTn]
                rfl
          · cases hcomp
  | body b_c =>
    cases hrel ctx.fBase depth (Nat.le_refl _) (fun _ _ => rfl) with
    | body _ =>
      cases hself with
      | body hselfB =>
        unfold compileFuncDef at hcomp
        simp only [Except.ok.injEq, Prod.mk.injEq] at hcomp
        obtain ⟨rfl, rfl, rfl⟩ := hcomp
        simp only [Nat.max_le] at hms
        have hnumLe := ctx.numSlotsLe
        refine body_sound hwp ctx depth pc ctx.fBase (b_c (slotVars 0 as)) (by omega) hflen
          (fun _ _ => rfl) (hfsEq ▸ hslice) (hfsEq ▸ hms.2.2) (hfsEq ▸ hstk) hmi
          (hselfB SameParamBase _ _ (Vars.Forall₂_eq_iff.mpr rfl)) ?_
        intro f' d' hd' hfe'
        cases hrel f' d' hd' hfe' with
        | body hbR =>
          exact hbR (LabelRel ctx f' d') (slotVars 0 as) xs
            (varsRel_slotVars (by omega) (by omega)
              (slotsMatch_of_frameEqBelow (by omega) (by omega) hfe' hsm))

def RoRwRel (P : Boxed.Prog) : ∀ t, CompileVal t → Ty.Interp t → Prop
  | _, .roAddr off, v => P.roBase + off.toUInt64 = encTy v
  | _, .rwAddr off, v => P.rwBase + off.toUInt64 = encTy v
  | _, .slot _, _ => False

def RoRwSub (P : Boxed.Prog) (RV : ∀ t, CompileVal t → Ty.Interp t → Prop) : Prop :=
  ∀ t cv v, RoRwRel P t cv v → RV t cv v

def MemSubRange {w : AddrWidth} (m : Mem w.bits) (base len : Nat)
    (backing : ByteArray) : Prop :=
  ∀ (a : BitVec w.bits) (b : UInt8), m a = some b →
    base ≤ a.toNat ∧ a.toNat < base + len ∧
    ∃ h : a.toNat - base < backing.size, backing[a.toNat - base]'h = b

theorem memSubRange_none {w : AddrWidth} {m : Mem w.bits} {base len : Nat}
    {backing : ByteArray} (hsub : MemSubRange m base len backing) (a : BitVec w.bits)
    (hge : base + len ≤ a.toNat) : m a = none := by
  cases hm : m a with
  | none => rfl
  | some b => have ⟨_, _, _⟩ := hsub _ b hm; omega

theorem memSubRange_embedMem_none {w : AddrWidth} {m : Mem w.bits} {base len : Nat}
    {backing : ByteArray} (hsub : MemSubRange m base len backing) (a : BitVec 64)
    (hge : base + len ≤ a.toNat) : embedMem m a = none := by
  unfold embedMem
  split
  · next ha => exact memSubRange_none hsub _ (by simpa [Nat.mod_eq_of_lt ha] using hge)
  · rfl

theorem memSubRange_disjoint_at {w : AddrWidth} {m : Mem w.bits} {base len off : Nat}
    {backing seg : ByteArray} (hsub : MemSubRange m base len backing)
    (hdisj : base + len ≤ off ∨ off + seg.size ≤ base) (hlt : off + seg.size < 2 ^ w.bits) :
    m.inter (seg.toList.At (BitVec.ofNat w.bits off)) = ∅ :=
  Mem.inter_empty_of_disjoint (fun a ham hab => by
    cases hm : m a with
    | none => simp [hm] at ham
    | some b =>
      have ⟨_, _, _⟩ := hsub a b hm
      have hlen := byteArray_toList_length seg
      have ⟨_, _⟩ := Mem.mem_At_toNat_range (by omega) hab
      omega)

theorem memSubRange_union_at {w : AddrWidth} {m : Mem w.bits} {base len off : Nat}
    {backing seg : ByteArray} (hsub : MemSubRange m base len backing) (hge : len ≤ off)
    (hseg : SegmentAt backing off seg) (hlt : base + off + seg.size < 2 ^ w.bits) :
    MemSubRange (m.union (seg.toList.At (BitVec.ofNat w.bits (base + off)))) base
      (off + seg.size) backing := by
  obtain ⟨hle, hget⟩ := hseg
  intro a b hu
  have hlen := byteArray_toList_length seg
  simp only [Mem.union] at hu
  cases hb : (seg.toList.At (BitVec.ofNat w.bits (base + off))) a with
  | some b' =>
    have hbEq : b' = b := by cases hma : m a <;> simp [hb, hma] at hu <;> exact hu
    subst hbEq
    have hmemA : a ∈ seg.toList.At (BitVec.ofNat w.bits (base + off)) := by simp [hb]
    have ⟨hlo, hhi⟩ := Mem.mem_At_toNat_range (w := w.bits) (by omega) hmemA
    have hbase : (BitVec.ofNat w.bits (base + off)).toNat = base + off := by
      simp [Nat.mod_eq_of_lt (by omega : base + off < 2 ^ w.bits)]
    rw [Mem.At_apply_of_le (by omega), dite_eq_left (by omega), Option.some.injEq] at hb
    subst hb
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hidx : a.toNat - (base + off) < seg.size := by omega
    have hlst : seg.toList[a.toNat - (base + off)]'(by omega) =
        seg[a.toNat - (base + off)]'hidx := by
      simp only [ByteArray.toList_eq_data_toList, ByteArray.getElem_eq_getElem_data,
        Array.getElem_toList]
    have hpos : a.toNat - base = off + (a.toNat - (base + off)) := by omega
    simp only [hbase]
    rw [hlst, ← hget _ hidx]
    congr 1
  | none =>
    have hma : m a = some b := by
      cases h1 : m a with
      | none => simp [hb, h1] at hu
      | some _ => simp [hb, h1] at hu; exact congrArg some hu
    have ⟨h1, h2, h3, h4⟩ := hsub a b hma
    exact ⟨h1, by omega, h3, h4⟩

theorem allocData_step {w : AddrWidth} {var₁ var₂ : Var} {state : Module.State w}
    {align : Align} {init₁ : ByteArrayExpr var₁} {init₂ : ByteArrayExpr var₂}
    {base off : Nat} {k : BitVec w.bits → Mem w.bits → Prop}
    (hr : ByteArrayExpr.Forall₂ init₁ init₂) (hwp : allocDataWp state align init₂ k)
    (h4k : 4096 ≤ base) (halignB : align.bytes ∣ base) (halignO : align.bytes ∣ off)
    (hlt : base + off + (Interp.ByteArrayExpr.eval init₁).size < 2 ^ w.bits)
    (hdM : state.mem.inter
      ((Interp.ByteArrayExpr.eval init₁).toList.At (BitVec.ofNat w.bits (base + off))) = ∅)
    (hdRo : state.romem.inter
      ((Interp.ByteArrayExpr.eval init₁).toList.At (BitVec.ofNat w.bits (base + off))) = ∅) :
    k (BitVec.ofNat w.bits (base + off))
      ((Interp.ByteArrayExpr.eval init₁).toList.At (BitVec.ofNat w.bits (base + off))) := by
  let a := BitVec.ofNat w.bits (base + off)
  have haNat : a.toNat = base + off := by
    simp [a, Nat.mod_eq_of_lt (by omega : base + off < 2 ^ w.bits)]
  have haNe : a ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    simp [haNat] at this
    omega
  have haAl : a.toNat % align.bytes = 0 := by
    rw [haNat]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_add halignB halignO)
  have haLt : a.toNat + (Interp.ByteArrayExpr.eval init₁).size < 2 ^ w.bits := by rwa [haNat]
  cases hr with
  | literal _ => exact hwp a haNe haAl haLt ⟨hdM, hdRo⟩
  | uninit n =>
    exact hwp (Interp.ByteArrayExpr.eval (.uninit n))
      (byteArrayExpr_eval_size (.uninit n)) a haNe haAl haLt ⟨hdM, hdRo⟩

theorem module_sound {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {sig : List FnTy} {st : CompileState}
    {m_comp : MemCfg.Impl.Module w CompileVar sig} {m_sem : MemCfg.Impl.Module w (WpVarFn w Fn) sig}
    {cp : CompiledProg sig} {state : Module.State w}
    {Q : Module.State w → fns Fn sig → Prop}
    (hcomp : compileModAux st m_comp = .ok cp) (hwp : Module.Wp runFn state m_sem Q)
    (hself : Module.Forall₂ (fun _ => Eq) (fun _ _ => Eq) m_comp m_comp)
    (hrel : ∀ RV, RoRwSub cp.prog RV → Module.Forall₂ RV (FnRel runFn cp.prog) m_comp m_sem)
    (hroLt : st.roBytes.size < 2 ^ 32) (hrwLt : st.rwBytes.size < 2 ^ 32)
    (hdataLt : cp.dataEnd < 2 ^ w.bits)
    (hroSub : MemSubRange state.romem Interp.dataStart st.roBytes.size cp.roBytes)
    (hrwSub : MemSubRange state.mem cp.rwBase st.rwBytes.size cp.rwBytes) :
    ∃ (state' : Module.State w) (fs_sem : fns Fn sig),
      Fns.Forall₂ (FnRel runFn cp.prog) sig cp.exports fs_sem ∧
      MemSubRange state'.romem Interp.dataStart cp.roBytes.size cp.roBytes ∧
      MemSubRange state'.mem cp.rwBase cp.rwBytes.size cp.rwBytes ∧
      Q state' fs_sem := by
  induction m_comp generalizing st m_sem state with
  | letro align init k_c ih =>
    cases hrel (RoRwRel cp.prog) (fun _ _ _ h => h) with
    | @letro _ _ _ _ k_s hr _ =>
      cases hself with
      | letro _ hkSelf =>
        unfold compileModAux at hcomp
        dsimp only at hcomp
        by_cases hOffLt :
            Interp.alignUp st.roBytes.size align.bytes +
              Interp.ByteArrayExpr.staticSize init < 2 ^ 32 <;>
          simp only [hOffLt, ↓reduceIte] at hcomp
        · have hEvalSz := byteArrayExpr_eval_size init
          have hge := alignUp_ge st.roBytes.size align.bytes
          have ⟨hnewSz, hsegNew, _⟩ := padAppend_spec (seg := Interp.ByteArrayExpr.eval init) hge
          have hroLt' : (padAppend st.roBytes (Interp.alignUp st.roBytes.size align.bytes)
              (Interp.ByteArrayExpr.eval init)).size < 2 ^ 32 := by
            rw [hnewSz, hEvalSz]; exact hOffLt
          have hpost := compileModAux_post hcomp hroLt' hrwLt
          have hsegCp := segmentAt_trans hpost.roSeg hsegNew
          simp only [Nat.zero_add] at hsegCp
          have ⟨_, _, haPos, ha4k⟩ := align_props align
          have hge1 : Interp.dataStart + cp.roBytes.size ≤ cp.rwBase :=
            alignUp_ge _ 4096
          have hsegLe := hsegCp.1
          have h4k : Interp.dataStart = 4096 := rfl
          have ⟨_, hwHi⟩ := addrWidth_bits_bounds w
          have hde : cp.rwBase + cp.rwBytes.size = cp.dataEnd := rfl
          have haLt : Interp.dataStart + Interp.alignUp st.roBytes.size align.bytes +
              (Interp.ByteArrayExpr.eval init).size < 2 ^ w.bits := by omega
          have hwp' := allocData_step (align := align) hr
            (base := Interp.dataStart) (off := Interp.alignUp st.roBytes.size align.bytes)
            hwp (by omega) ha4k (alignUp_dvd _ haPos) haLt
            (memSubRange_disjoint_at hrwSub (.inr (by omega)) haLt)
            (memSubRange_disjoint_at hroSub (.inl (by omega)) haLt)
          have hRoRel : RoRwRel cp.prog w
              (.roAddr (UInt32.ofNat (Interp.alignUp st.roBytes.size align.bytes)))
              (BitVec.ofNat w.bits
                (Interp.dataStart + Interp.alignUp st.roBytes.size align.bytes)) := by
            simp only [RoRwRel, hpost.roBase]
            apply UInt64.toNat.inj
            simp [encTy_toNat, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_ofNat',
              Nat.mod_eq_of_lt (by omega :
                Interp.dataStart + Interp.alignUp st.roBytes.size align.bytes < 2 ^ w.bits),
              Nat.mod_eq_of_lt (by omega : Interp.alignUp st.roBytes.size align.bytes < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : Interp.dataStart < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega :
                Interp.dataStart + Interp.alignUp st.roBytes.size align.bytes < 2 ^ 64)]
          refine ih _ hcomp hwp' (hkSelf _ _ rfl)
            (fun RV hsub => by
              cases hrel RV hsub with | letro _ hk => exact hk _ _ (hsub _ _ _ hRoRel))
            hroLt' hrwLt
            (by rw [hnewSz]; exact memSubRange_union_at hroSub hge hsegCp haLt) hrwSub
        · cases hcomp
  | letmem align init k_c ih =>
    cases hrel (RoRwRel cp.prog) (fun _ _ _ h => h) with
    | @letmem _ _ _ _ k_s hr _ =>
      cases hself with
      | letmem _ hkSelf =>
        unfold compileModAux at hcomp
        dsimp only at hcomp
        by_cases hOffLt :
            Interp.alignUp st.rwBytes.size align.bytes +
              Interp.ByteArrayExpr.staticSize init < 2 ^ 32 <;>
          simp only [hOffLt, ↓reduceIte] at hcomp
        · have hEvalSz := byteArrayExpr_eval_size init
          have hge := alignUp_ge st.rwBytes.size align.bytes
          have ⟨hnewSz, hsegNew, _⟩ := padAppend_spec (seg := Interp.ByteArrayExpr.eval init) hge
          have hrwLt' : (padAppend st.rwBytes (Interp.alignUp st.rwBytes.size align.bytes)
              (Interp.ByteArrayExpr.eval init)).size < 2 ^ 32 := by
            rw [hnewSz, hEvalSz]; exact hOffLt
          have hpost := compileModAux_post hcomp hroLt hrwLt'
          have hsegCp := segmentAt_trans hpost.rwSeg hsegNew
          simp only [Nat.zero_add] at hsegCp
          have ⟨_, _, haPos, ha4k⟩ := align_props align
          have hge1 : Interp.dataStart + cp.roBytes.size ≤ cp.rwBase :=
            alignUp_ge _ 4096
          have hrwBaseLt : cp.rwBase < Interp.dataStart + cp.roBytes.size + 4096 :=
            alignUp_le_add _ (by decide)
          have hroLe : st.roBytes.size ≤ cp.roBytes.size := by simpa using hpost.roSeg.1
          have hroCpLt := hpost.roLt
          have h4k : Interp.dataStart = 4096 := rfl
          have ⟨_, hwHi⟩ := addrWidth_bits_bounds w
          have hsegLe := hsegCp.1
          have hde : cp.rwBase + cp.rwBytes.size = cp.dataEnd := rfl
          have haLt : cp.rwBase + Interp.alignUp st.rwBytes.size align.bytes +
              (Interp.ByteArrayExpr.eval init).size < 2 ^ w.bits := by omega
          have hwp' := allocData_step (align := align) hr
            (base := cp.rwBase) (off := Interp.alignUp st.rwBytes.size align.bytes)
            hwp (by omega) (Nat.dvd_trans ha4k (alignUp_dvd _ (by decide)))
            (alignUp_dvd _ haPos) haLt
            (memSubRange_disjoint_at hrwSub (.inl (by omega)) haLt)
            (memSubRange_disjoint_at hroSub (.inl (by omega)) haLt)
          have hRwRel : RoRwRel cp.prog w
              (.rwAddr (UInt32.ofNat (Interp.alignUp st.rwBytes.size align.bytes)))
              (BitVec.ofNat w.bits
                (cp.rwBase + Interp.alignUp st.rwBytes.size align.bytes)) := by
            simp only [RoRwRel, hpost.rwBase]
            apply UInt64.toNat.inj
            simp [encTy_toNat, UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_ofNat',
              Nat.mod_eq_of_lt (by omega :
                cp.rwBase + Interp.alignUp st.rwBytes.size align.bytes < 2 ^ w.bits),
              Nat.mod_eq_of_lt (by omega : cp.rwBase < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : Interp.alignUp st.rwBytes.size align.bytes < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega :
                cp.rwBase + Interp.alignUp st.rwBytes.size align.bytes < 2 ^ 64)]
          refine ih _ hcomp hwp' (hkSelf _ _ rfl)
            (fun RV hsub => by
              cases hrel RV hsub with | letmem _ hk => exact hk _ _ (hsub _ _ _ hRwRel))
            hroLt hrwLt'
            hroSub (by rw [hnewSz]; exact memSubRange_union_at hrwSub hge hsegCp haLt)
        · cases hcomp
  | @letfn t_r argts f_c k_c ih =>
    cases hrel (RoRwRel cp.prog) (fun _ _ _ h => h) with
    | @letfn _ _ _ f_s _ k_s _ _ =>
      cases hself with
      | letfn hfSelf hkSelf =>
        obtain ⟨F, hF, hwpK⟩ := hwp
        unfold compileModAux at hcomp
        dsimp only at hcomp
        by_cases hFnsLt : st.fns.size < maxFastDepth <;>
          simp only [hFnsLt, ↓reduceIte] at hcomp
        · cases hc : compileFuncDef st.code.size argts.length [] f_c with
          | error _ => rw [hc] at hcomp; cases hcomp
          | ok res =>
            rcases res with ⟨code, numSlots, maxStk⟩
            rw [hc] at hcomp
            dsimp only at hcomp
            by_cases hNumLe : numSlots ≤ 256 <;>
              simp only [hNumLe, ↓reduceIte] at hcomp
            · by_cases hCodeLt : st.code.size + code.length < codeLimit <;>
                simp only [hCodeLt, ↓reduceIte] at hcomp
              · have hpost := compileModAux_post hcomp hroLt hrwLt
                let fnMeta : FnMeta :=
                  { entry := UInt32.ofNat st.code.size
                    codeLen := UInt32.ofNat code.length
                    arity := UInt16.ofNat argts.length
                    retCount := UInt16.ofNat t_r.length
                    numSlots := UInt16.ofNat numSlots }
                have hIdx : st.fns.size < cp.prog.fns.size := by
                  have := hpost.fnsLe; simp at this; omega
                have hFnEq : cp.prog.fns[st.fns.size]'hIdx = fnMeta := by
                  simpa [Array.getElem_push_eq] using hpost.fnsExt st.fns.size (by simp)
                have hFnWf := hpost.wf.fnsWf st.fns.size hIdx
                rw [hFnEq] at hFnWf
                have ⟨hArLe, hRetLe⟩ := compileFuncDef_bounds hc
                have hNumSlots : fnMeta.numSlots.toNat = numSlots := u16_ofNat_toNat (by omega)
                have hRetCount : fnMeta.retCount.toNat = t_r.length := u16_ofNat_toNat (by omega)
                have hSlice : CodeSliceAt cp.prog.code st.code.size code :=
                  codeSliceAt_mono_array (codeSliceAt_self_append st.code code)
                    hpost.codeLe hpost.codeExt
                have hFnRel : FnRel runFn cp.prog argts t_r
                    { idx := st.fns.size, maxStack := maxStk } F := by
                  refine ⟨hIdx,
                    by rw [hFnEq]; exact u16_ofNat_toNat (by omega),
                    by rw [hFnEq]; exact hRetCount,
                    by rw [hFnEq]; exact hFnWf.arityLe,
                    ?_⟩
                  intro romem' s' xs' Q_s Q_b f' stk' sp' spLo' spInit' slabs'
                    hwpF hfl' hsm' hmi' hlo4k' hspLe' hspInitLt' hstk' hretOk'
                  rw [hFnEq] at hfl' ⊢
                  let ctx : BodyCtx cp.prog t_r ⟨romem'⟩ Q_s :=
                    { fn := fnMeta
                      stk := stk'
                      spLo := spLo'
                      spInit := spInit'
                      spRet := sp'
                      slabsRet := slabs'
                      freeSlots := []
                      baseDepth := argts.length
                      fBase := f'
                      mOrig := s'.mem
                      Q_box := Q_b
                      numSlotsLe := by omega
                      codeLt := hpost.wf.codeSizeU32
                      fnsLt := Nat.lt_of_le_of_lt hpost.wf.fnsSizeLe (by decide)
                      spLo4k := hlo4k'
                      spLeInit := hspLe'
                      spInitLt := hspInitLt'
                      retOk := fun pc' resBase f_end s_end rets hsl' _ _ hrsE hqE hsubE => by
                        rw [← hFnEq]
                        exact hretOk' pc' resBase f_end s_end rets
                          (by simpa [emitFreeSlots] using hsl') hrsE hqE hsubE }
                  refine funcDef_sound hc hfSelf ctx s' xs' (hF ⟨romem'⟩ s' Q_s xs' hwpF)
                    (Nat.le_refl _) rfl rfl hfl' hsm' hSlice (hNumSlots ▸ Nat.le_refl _)
                    hstk' hmi' ?_
                  intro f'' d'' _ _
                  have hsub : RoRwSub cp.prog (ValRel cp.prog f'' d'') := fun _ cv _ h => by
                    cases cv with
                    | slot _ => cases h
                    | roAddr _ | rwAddr _ => exact h
                  cases hrel (ValRel cp.prog f'' d'') hsub with
                  | letfn hfR _ => exact hfR
                refine ih _ hcomp hwpK (hkSelf _ _ rfl)
                  (fun RV hsub => by cases hrel RV hsub with | letfn _ hk => exact hk _ _ hFnRel)
                  hroLt hrwLt hroSub hrwSub
              · cases hcomp
            · cases hcomp
        · cases hcomp
  | ret fs =>
    cases hrel (RoRwRel cp.prog) (fun _ _ _ h => h) with
    | ret hfs =>
      unfold compileModAux at hcomp
      dsimp only at hcomp
      split at hcomp
      · split at hcomp
        · cases hcomp
          exact ⟨state, _, hfs, hroSub, hrwSub, hwp⟩
        · cases hcomp
      · cases hcomp

theorem memRefines_of_memSubRange {w : AddrWidth} {buf backing : ByteArray} {m : Mem w.bits}
    {base len : Nat} (hseg : SegmentAt buf base backing)
    (hsub : MemSubRange m base len backing) : MemRefines buf (embedMem m) := fun p b hm => by
  obtain ⟨hle, hget⟩ := hseg
  simp only [embedMem] at hm
  split at hm
  · next hp =>
    obtain ⟨hlo, _, hidx, heq⟩ := hsub _ b hm
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hp]
      at hlo hidx heq
    exact ⟨by omega, by simpa [Nat.add_sub_of_le hlo, heq] using hget (p.toNat - base) hidx⟩
  · cases hm

theorem memRefines_of_segmentAt {buf src : ByteArray} {off : Nat}
    (hseg : SegmentAt buf off src) (h2p64 : buf.size ≤ 2 ^ 64) :
    MemRefines buf (src.toList.At (BitVec.ofNat 64 off)) := by
  obtain ⟨hle, hget⟩ := hseg
  have hlen := byteArray_toList_length src
  exact memRefines_atBytes_of_eq_slice (by omega) h2p64 (fun i hi => by
    have hg := hget i (by omega)
    rw [hg]
    simp only [ByteArray.toList_eq_data_toList, ByteArray.getElem_eq_getElem_data,
      Array.getElem_toList])

theorem cast_fnRel {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {P : Boxed.Prog} {p q : FnTy} (h : p = q)
    {cf : CompileFn p.1 p.2} {f : Fn p.1 p.2} (hr : FnRel runFn P p.1 p.2 cf f) :
    FnRel runFn P q.1 q.2 (h ▸ cf) (h ▸ f) := by
  subst h; exact hr

theorem cast_compileFn_idx {p q : FnTy} (h : p = q) (cf : CompileFn p.1 p.2) :
    (h ▸ cf : CompileFn q.1 q.2).idx = cf.idx := by
  subst h; rfl

theorem cast_compileFn_maxStack {p q : FnTy} (h : p = q) (cf : CompileFn p.1 p.2) :
    (h ▸ cf : CompileFn q.1 q.2).maxStack = cf.maxStack := by
  subst h; rfl

theorem entry_run_boxedWp {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    {runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop}
    {P : Boxed.Prog} {as rs : List Ty} {cf : CompileFn as rs} {f_sem : Fn as rs}
    (hFnRel : FnRel runFn P as rs cf f_sem) (hpwf : P.Wf)
    {romem m₀ : Mem w.bits} {xs : vars Ty.Interp as}
    {Q_sem : Body.State w → vars Ty.Interp rs → Prop} {Q_box : Mem 64 → List UInt64 → Prop}
    {spLo spInit : UInt64}
    (hcall : runFn f_sem ⟨romem⟩ ⟨m₀⟩ xs Q_sem)
    (hmi : MemInv romem m₀ spLo spInit m₀)
    (hlo4k : 4096 ≤ spLo.toNat) (hspInitLt : spInit.toNat < 2 ^ w.bits)
    (hstk : spLo.toNat + cf.maxStack ≤ spInit.toNat)
    (hretOk : ∀ (s_end : Body.State w) (rets : vars Ty.Interp rs),
      Q_sem s_end rets → DomainSub s_end.mem m₀ → Q_box (embedMem s_end.mem) (encVars rets)) :
    ∃ (hfn : cf.idx < P.fns.size),
      (encVars xs).length = (P.fns[cf.idx]'hfn).arity.toNat ∧
      Boxed.Wp P (Boxed.State.init (P.fns[cf.idx]'hfn) (encVars xs)
        (embedMem romem) (embedMem m₀) spInit spLo) Q_box := by
  rcases hFnRel with ⟨hfn, har, hret, harLe, hcallee⟩
  refine ⟨hfn, by rw [encVars_length, har], ?_⟩
  have htake : (encVars xs).take (P.fns[cf.idx]'hfn).numSlots.toNat = encVars xs :=
    List.take_of_length_le (by rw [encVars_length, ← har]; exact harLe)
  have hsmInit : SlotsMatch (Boxed.initFrame (P.fns[cf.idx]'hfn).numSlots.toNat (encVars xs))
      0 xs := by
    simpa [Boxed.initFrame, htake] using slotsMatch_append (args := encVars xs)
      (tail := List.replicate ((P.fns[cf.idx]'hfn).numSlots.toNat - (encVars xs).length) 0)
      rfl (by have := (P.fns[cf.idx]'hfn).arity.toNat_lt; omega)
  refine hcallee romem ⟨m₀⟩ xs Q_sem Q_box
    (Boxed.initFrame (P.fns[cf.idx]'hfn).numSlots.toNat (encVars xs)) []
    spInit spLo spInit []
    hcall (by simp) hsmInit hmi hlo4k (UInt64.le_refl _) hspInitLt hstk ?_
  intro pc' resBase f_end s_end rets hsl' hrs' hq' hsubEnd
  refine Boxed.Wp.done
    (by rw [u32_ofNat_of_slice hpwf.codeSizeU32 hsl']; exact codeSliceAt_singleton_get? hsl')
    rfl ?_
  rw [hret, hrs']
  exact hretOk s_end rets hq' hsubEnd

theorem fn_idx_transport {P : Boxed.Prog} {i j : Nat} (hij : i = j)
    (hi : i < P.fns.size) {args : List UInt64} {romem m₀ : Mem 64} {spInit spLo : UInt64}
    {Q : Mem 64 → List UInt64 → Prop}
    (har : args.length = (P.fns[i]'hi).arity.toNat)
    (hwp : Boxed.Wp P (Boxed.State.init (P.fns[i]'hi) args romem m₀ spInit spLo) Q) :
    ∃ (hj : j < P.fns.size),
      args.length = (P.fns[j]'hj).arity.toNat ∧
      Boxed.Wp P (Boxed.State.init (P.fns[j]'hj) args romem m₀ spInit spLo) Q := by
  subst hij; exact ⟨hi, har, hwp⟩

theorem topCallWp_boxedWp {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {sig : List FnTy} {mod : PModuleTy w sig} (hwf : Module.Wf mod)
    {cp : CompiledProg sig} (hcomp : compileModule mod = .ok cp)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hfits : (cp.layout idx).spInit3 bs₁ bs₂ bs₃ + 8 < USize.size)
    (hfitsW : (cp.layout idx).spInit3 bs₁ bs₂ bs₃ < 2 ^ w.bits)
    (hwp : Interp.TopCallWpFn runFn mod idx hi bs₁ bs₂ bs₃ Q) :
    let l := cp.layout idx
    ∃ (hfn : (cp.exportFn idx).idx < cp.prog.fns.size) (romem m₀ : Mem 64),
      cp.prog.Wf ∧
      (l.args3 bs₁ bs₂ bs₃).length = (cp.prog.fns[(cp.exportFn idx).idx]'hfn).arity.toNat ∧
      MemRefines (l.initMem3 bs₁ bs₂ bs₃) (romem.union m₀) ∧
      romem.inter m₀ = ∅ ∧
      Boxed.Wp cp.prog
        (Boxed.State.init (cp.prog.fns[(cp.exportFn idx).idx]'hfn)
          (l.args3 bs₁ bs₂ bs₃) romem m₀
          (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃))
          (UInt64.ofNat (l.spLo3 bs₁ bs₂ bs₃)))
        (fun m' rets =>
          ∃ (bs₁' bs₂' bs₃' : ByteArray),
            m'.loadBytes (BitVec.ofNat 64 l.addr1) bs₁.size = some bs₁'.toList ∧
            m'.loadBytes (BitVec.ofNat 64 (l.addr2 bs₁)) bs₂.size = some bs₂'.toList ∧
            m'.loadBytes (BitVec.ofNat 64 (l.addr3 bs₁ bs₂)) bs₃.size = some bs₃'.toList ∧
            Q (bs₁', bs₂', bs₃', (rets.headD 0).toBitVec)) := by
  have hpost := compileModAux_post hcomp (by decide) (by decide)
  let l := cp.layout idx
  change l.spInit3 bs₁ bs₂ bs₃ + 8 < USize.size at hfits
  change l.spInit3 bs₁ bs₂ bs₃ < 2 ^ w.bits at hfitsW
  have hlt64 : l.spInit3 bs₁ bs₂ bs₃ + 8 < 2 ^ 64 := Nat.lt_of_lt_of_le hfits USize.size_le
  have ⟨_, hwHi⟩ := addrWidth_bits_bounds w
  have ⟨hsz, hsegRo, hsegRw, hseg1, hseg2, hseg3, hgeRo, hgeA1, hgeA2, hgeA3, hgeSp⟩ :=
    initMem3_spec l bs₁ bs₂ bs₃
  have h4k : Interp.dataStart = 4096 := rfl
  have hroEq : cp.roBytes = l.roBytes := rfl
  have hrwEq : cp.rwBytes = l.rwBytes := rfl
  have hrwBaseEq : cp.rwBase = l.rwBase := rfl
  have hde : l.rwBase + l.rwBytes.size = cp.dataEnd := rfl
  have hspDef : l.spLo3 bs₁ bs₂ bs₃ + l.entryMaxStack = l.spInit3 bs₁ bs₂ bs₃ := rfl
  obtain ⟨st', fs_sem, hFsRel, hroSub, hrwSub, hAlloc⟩ :=
    module_sound hcomp hwp
      (hwf CompileVal CompileVal CompileLabel CompileLabel CompileFn CompileFn
        (fun _ => Eq) (fun _ _ => Eq))
      (fun RV _ => hwf CompileVal Ty.Interp CompileLabel (Pre w)
        CompileFn Fn RV (FnRel runFn cp.prog))
      (by decide) (by decide) (by omega)
      (fun _ _ h => by simp [Module.State.empty, Module.State.romem] at h)
      (fun _ _ h => by simp [Module.State.empty, Module.State.mem] at h)
  rw [hroEq] at hroSub
  rw [hrwBaseEq, hrwEq] at hrwSub
  let bv1 := BitVec.ofNat w.bits l.addr1
  let bv2 := BitVec.ofNat w.bits (l.addr2 bs₁)
  let bv3 := BitVec.ofNat w.bits (l.addr3 bs₁ bs₂)
  have hbvNat : ∀ n, n < 2 ^ w.bits → (BitVec.ofNat w.bits n).toNat = n := fun n hn => by
    simp [Nat.mod_eq_of_lt hn]
  have hbvNe : ∀ n, 0 < n → n < 2 ^ w.bits → BitVec.ofNat w.bits n ≠ 0 := fun n hpos hn h0 => by
    have := congrArg BitVec.toNat h0
    simp [Nat.mod_eq_of_lt hn] at this
    omega
  have hAtDisj : ∀ {o1 o2} {x1 x2 : ByteArray}, o1 + x1.size ≤ o2 → o2 + x2.size < 2 ^ w.bits →
      (x1.toList.At (BitVec.ofNat w.bits o1)).inter (x2.toList.At (BitVec.ofNat w.bits o2)) = ∅ :=
    fun {o1 o2 x1 x2} h1 h2 =>
      Mem.inter_empty_of_disjoint (fun a ha1 ha2 => by
        have := byteArray_toList_length x1
        have := byteArray_toList_length x2
        have := Mem.mem_At_toNat_range (by omega) ha1
        have := Mem.mem_At_toNat_range (by omega) ha2
        omega)
  have hd_ro_1 := memSubRange_disjoint_at hroSub (.inl (by omega))
    (by omega : l.addr1 + bs₁.size < 2 ^ w.bits)
  have hd_ro_2 := memSubRange_disjoint_at hroSub (.inl (by omega))
    (by omega : l.addr2 bs₁ + bs₂.size < 2 ^ w.bits)
  have hd_ro_3 := memSubRange_disjoint_at hroSub (.inl (by omega))
    (by omega : l.addr3 bs₁ bs₂ + bs₃.size < 2 ^ w.bits)
  have hd_m_1 := memSubRange_disjoint_at hrwSub (.inl (by omega))
    (by omega : l.addr1 + bs₁.size < 2 ^ w.bits)
  have hd_m_2 : (st'.mem.union (bs₁.toList.At bv1)).inter (bs₂.toList.At bv2) = ∅ :=
    mem_inter_union_left
      (memSubRange_disjoint_at hrwSub (.inl (by omega)) (by omega))
      (hAtDisj (by omega) (by omega))
  have hd_m_3 : ((st'.mem.union (bs₁.toList.At bv1)).union (bs₂.toList.At bv2)).inter
      (bs₃.toList.At bv3) = ∅ :=
    mem_inter_union_left
      (mem_inter_union_left
        (memSubRange_disjoint_at hrwSub (.inl (by omega)) (by omega))
        (hAtDisj (x1 := bs₁) (x2 := bs₃) (by omega) (by omega)))
      (hAtDisj (x1 := bs₂) (x2 := bs₃) (by omega) (by omega))
  let m₀ : Mem w.bits :=
    ((st'.mem.union (bs₁.toList.At bv1)).union (bs₂.toList.At bv2)).union (bs₃.toList.At bv3)
  have hsep : m₀ =⋆ (Eq st'.initState.mem ⋆ Eq (bs₁.toList.At bv1) ⋆
      Eq (bs₂.toList.At bv2) ⋆ Eq (bs₃.toList.At bv3)) :=
    ⟨_, _, rfl, hd_m_3, ⟨_, _, rfl, hd_m_2, ⟨_, _, rfl, hd_m_1, rfl, rfl⟩, rfl⟩, rfl⟩
  have hCall := hAlloc bv1 bv2 bv3 m₀
    (hbvNe _ (by omega) (by omega)) (hbvNe _ (by omega) (by omega)) (hbvNe _ (by omega) (by omega))
    (by rw [hbvNat _ (by omega)]; omega)
    (by rw [hbvNat _ (by omega)]; omega)
    (by rw [hbvNat _ (by omega)]; omega)
    hsep hd_ro_1 hd_ro_2 hd_ro_3
  have hdisjRoRw : st'.romem.inter st'.mem = ∅ :=
    Mem.inter_empty_of_disjoint (fun a h1 h2 => by
      cases hr1 : st'.romem a with
      | none => simp [hr1] at h1
      | some b1 =>
        cases hr2 : st'.mem a with
        | none => simp [hr2] at h2
        | some b2 =>
          have ⟨_, _, _⟩ := hroSub a b1 hr1
          have ⟨_, _, _⟩ := hrwSub a b2 hr2
          omega)
  have hdisjAll : st'.romem.inter m₀ = ∅ :=
    Mem.inter_union_right_iff.mpr
      ⟨Mem.inter_union_right_iff.mpr
        ⟨Mem.inter_union_right_iff.mpr ⟨hdisjRoRw, hd_ro_1⟩, hd_ro_2⟩,
       hd_ro_3⟩
  have hEmbAt : ∀ {off} {b : ByteArray}, off + b.size < 2 ^ w.bits →
      embedMem (b.toList.At (BitVec.ofNat w.bits off)) = b.toList.At (BitVec.ofNat 64 off) :=
    fun {off b} ho => by
      have := byteArray_toList_length b
      rw [embedMem_At (by rw [hbvNat _ (by omega)]; omega), zeroExtend_ofNat_eq (by omega)]
  have h2p64Buf : (l.initMem3 bs₁ bs₂ bs₃).size ≤ 2 ^ 64 := by omega
  have href : MemRefines (l.initMem3 bs₁ bs₂ bs₃)
      ((embedMem st'.romem).union (embedMem m₀)) := by
    simp only [m₀, bv1, bv2, bv3, embedMem_union,
      hEmbAt (by omega : l.addr1 + bs₁.size < 2 ^ w.bits),
      hEmbAt (by omega : l.addr2 bs₁ + bs₂.size < 2 ^ w.bits),
      hEmbAt (by omega : l.addr3 bs₁ bs₂ + bs₃.size < 2 ^ w.bits)]
    exact memRefines_union (memRefines_of_memSubRange hsegRo hroSub)
      (memRefines_union (memRefines_union (memRefines_union
        (memRefines_of_memSubRange hsegRw hrwSub)
        (memRefines_of_segmentAt hseg1 h2p64Buf))
        (memRefines_of_segmentAt hseg2 h2p64Buf))
        (memRefines_of_segmentAt hseg3 h2p64Buf))
  have hAtTop : ∀ {off} {b : ByteArray}, off + b.size < 2 ^ w.bits →
      (b.toList.At (BitVec.ofNat w.bits off)) (BitVec.allOnes w.bits) = none := fun ho =>
    at_topFree (by rw [hbvNat _ (by omega), byteArray_toList_length]; exact ho)
  have hm₀Top : m₀ (BitVec.allOnes w.bits) = none := by
    simp [m₀, bv1, bv2, bv3, Mem.union,
      memSubRange_none hrwSub (BitVec.allOnes w.bits) (by simp only [BitVec.toNat_allOnes]; omega),
      hAtTop (by omega : l.addr1 + bs₁.size < _),
      hAtTop (by omega : l.addr2 bs₁ + bs₂.size < _),
      hAtTop (by omega : l.addr3 bs₁ bs₂ + bs₃.size < _)]
  have hz : StackFreeZone (embedMem st'.romem) (embedMem m₀)
      (UInt64.ofNat (l.spLo3 bs₁ bs₂ bs₃))
      (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃)) := fun a hlo _ => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hlo
    have hnoneAt : ∀ {off} {b : ByteArray}, off + b.size ≤ l.spLo3 bs₁ bs₂ bs₃ →
        embedMem (b.toList.At (BitVec.ofNat w.bits off)) a = none := fun {off b} hle => by
      rw [hEmbAt (by omega)]
      cases h : (b.toList.At (BitVec.ofNat 64 off)) a with
      | none => rfl
      | some _ =>
        have := byteArray_toList_length b
        have hmemA : a ∈ b.toList.At (BitVec.ofNat 64 off) := by simp [h]
        have ⟨_, _⟩ := Mem.mem_At_toNat_range (w := 64) (by omega) hmemA
        omega
    simp [m₀, bv1, bv2, bv3, embedMem_union, Mem.union,
      memSubRange_embedMem_none hroSub a (by omega),
      memSubRange_embedMem_none hrwSub a (by omega),
      hnoneAt (by omega : l.addr1 + bs₁.size ≤ _),
      hnoneAt (by omega : l.addr2 bs₁ + bs₂.size ≤ _),
      hnoneAt (by omega : l.addr3 bs₁ bs₂ + bs₃.size ≤ _)]
  let xsSem : vars Ty.Interp (byteArrayFnSig w).1 :=
    (bv1, BitVec.ofNat w.bits bs₁.size, bv2, BitVec.ofNat w.bits bs₂.size,
      bv3, BitVec.ofNat w.bits bs₃.size, ())
  have hArgsEq : encVars xsSem = l.args3 bs₁ bs₂ bs₃ := by
    have hEq : ∀ n, n < 2 ^ w.bits →
        encTy (t := (w : Ty)) (BitVec.ofNat w.bits n) = UInt64.ofNat n := fun n hn =>
      UInt64.toNat.inj (by
        simp [encTy_toNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)])
    simp only [xsSem, encVars, MemLayout.args3, bv1, bv2, bv3,
      hEq l.addr1 (by omega), hEq bs₁.size (by omega),
      hEq (l.addr2 bs₁) (by omega), hEq bs₂.size (by omega),
      hEq (l.addr3 bs₁ bs₂) (by omega), hEq bs₃.size (by omega)]
  have hspLoNat : (UInt64.ofNat (l.spLo3 bs₁ bs₂ bs₃)).toNat = l.spLo3 bs₁ bs₂ bs₃ := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hspInitNat : (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃)).toNat = l.spInit3 bs₁ bs₂ bs₃ := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFnRel := cast_fnRel hi (Fns.Forall₂_get hFsRel idx)
  have hIdxEq : (hi ▸ cp.exportFn idx :
      CompileFn (byteArrayFnSig w).1 (byteArrayFnSig w).2).idx = (cp.exportFn idx).idx :=
    cast_compileFn_idx hi (cp.exportFn idx)
  have hStkEq : (hi ▸ cp.exportFn idx :
      CompileFn (byteArrayFnSig w).1 (byteArrayFnSig w).2).maxStack = l.entryMaxStack :=
    cast_compileFn_maxStack hi (cp.exportFn idx)
  dsimp only [CompiledProg.exportFn] at hIdxEq hStkEq
  obtain ⟨hfn, har, hbwp⟩ := entry_run_boxedWp hFnRel hpost.wf (xs := xsSem)
    (Q_box := fun m' rets =>
      ∃ (bs₁' bs₂' bs₃' : ByteArray),
        m'.loadBytes (BitVec.ofNat 64 l.addr1) bs₁.size = some bs₁'.toList ∧
        m'.loadBytes (BitVec.ofNat 64 (l.addr2 bs₁)) bs₂.size = some bs₂'.toList ∧
        m'.loadBytes (BitVec.ofNat 64 (l.addr3 bs₁ bs₂)) bs₃.size = some bs₃'.toList ∧
        Q (bs₁', bs₂', bs₃', (rets.headD 0).toBitVec))
    (spLo := UInt64.ofNat (l.spLo3 bs₁ bs₂ bs₃))
    (spInit := UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃))
    hCall
    ⟨hdisjAll, fun _ h => h, hz,
      ⟨memSubRange_none hroSub (BitVec.allOnes w.bits)
        (by simp only [BitVec.toNat_allOnes]; omega), hm₀Top⟩⟩
    (by omega) (by omega)
    (by rw [hStkEq]; omega)
    (fun s_end ⟨val, ⟨⟩⟩ ⟨bs₁', bs₂', bs₃', h1, h2, h3, ⟨R, hsep'⟩, hQ⟩ hsubEnd => by
      have hl1 := byteArray_toList_length bs₁'
      have hl2 := byteArray_toList_length bs₂'
      have hl3 := byteArray_toList_length bs₃'
      obtain ⟨hld1, hld2, hld3⟩ := Mem.loadBytes_sep3 (by omega) (by omega) (by omega) hsep'
      have hldEmb : ∀ {off n bs}, off < 2 ^ w.bits →
          s_end.mem.loadBytes (BitVec.ofNat w.bits off) n = some bs →
          (embedMem s_end.mem).loadBytes (BitVec.ofNat 64 off) n = some bs := fun ho h =>
        zeroExtend_ofNat_eq ho ▸ embedMem_loadBytes (topFree_of_domainSub hm₀Top hsubEnd) h
      exact ⟨bs₁', bs₂', bs₃',
        by simpa [hl1, h1] using hldEmb (by omega) hld1,
        by simpa [hl2, h2] using hldEmb (by omega) hld2,
        by simpa [hl3, h3] using hldEmb (by omega) hld3,
        by simpa [encVars, encTy] using hQ⟩)
  rw [hArgsEq] at har hbwp
  obtain ⟨hfn', har', hbwp'⟩ := fn_idx_transport hIdxEq hfn har hbwp
  exact ⟨hfn', embedMem st'.romem, embedMem m₀, hpost.wf, har', href,
    embedMem_inter_empty hdisjAll, hbwp'⟩

def decVars : (ts : List Ty) → List UInt64 → vars Ty.Interp ts
  | [], _ => ()
  | t :: ts, u :: us => (decTy t u, decVars ts us)
  | t :: ts, [] => (decTy t 0, decVars ts [])

@[simp] theorem decVars_encVars : ∀ {ts : List Ty} (vs : vars Ty.Interp ts),
    decVars ts (encVars vs) = vs
  | [], () => rfl
  | _ :: _, (v, vs) => by simp only [decVars, encVars, decTy_encTy, decVars_encVars vs]

theorem callWp_boxedWp {w : AddrWidth} {Fn : List Ty → List Ty → Type}
    (runFn : ∀ {as rs}, Fn as rs → Body.Env w → Body.State w → vars Ty.Interp as →
      (Body.State w → vars Ty.Interp rs → Prop) → Prop)
    {sig : List FnTy} {mod : PModuleTy w sig} (hwf : Module.Wf mod)
    {cp : CompiledProg sig} (hcomp : compileModule mod = .ok cp)
    (idx : Fin sig.length)
    {xs : vars Ty.Interp sig[idx].1} {Q : vars Ty.Interp sig[idx].2 → Prop}
    (hfits : (cp.layout idx).spInit1 + 8 < USize.size)
    (hfitsW : (cp.layout idx).spInit1 < 2 ^ w.bits)
    (hwp : Interp.CallWpAtFn runFn mod idx xs Q) :
    let ef := cp.exportFn idx
    let l := cp.layout idx
    ∃ (hfn : ef.idx < cp.prog.fns.size) (romem m₀ : Mem 64),
      cp.prog.Wf ∧
      (encVars xs).length = (cp.prog.fns[ef.idx]'hfn).arity.toNat ∧
      MemRefines l.initMem1 (romem.union m₀) ∧
      romem.inter m₀ = ∅ ∧
      Boxed.Wp cp.prog
        (Boxed.State.init (cp.prog.fns[ef.idx]'hfn)
          (encVars xs) romem m₀
          (UInt64.ofNat l.spInit1)
          (UInt64.ofNat l.spLo1))
        (fun _ rets => Q (decVars sig[idx].2 rets)) := by
  have hpost := compileModAux_post hcomp (by decide) (by decide)
  let l := cp.layout idx
  change l.spInit1 + 8 < USize.size at hfits
  change l.spInit1 < 2 ^ w.bits at hfitsW
  have hlt64 : l.spInit1 + 8 < 2 ^ 64 := Nat.lt_of_lt_of_le hfits USize.size_le
  have ⟨_, hwHi⟩ := addrWidth_bits_bounds w
  have ⟨_, hsegRo, hsegRw, hgeRo, hgeSp⟩ := initMem1_spec l
  have h4k : Interp.dataStart = 4096 := rfl
  have hroEq : cp.roBytes = l.roBytes := rfl
  have hrwEq : cp.rwBytes = l.rwBytes := rfl
  have hrwBaseEq : cp.rwBase = l.rwBase := rfl
  have hde : l.rwBase + l.rwBytes.size = cp.dataEnd := rfl
  have hspDef : l.spLo1 + (fns.get cp.exports idx).maxStack = l.spInit1 := rfl
  obtain ⟨st', fs_sem, hFsRel, hroSub, hrwSub, hCall⟩ :=
    module_sound hcomp hwp
      (hwf CompileVal CompileVal CompileLabel CompileLabel CompileFn CompileFn
        (fun _ => Eq) (fun _ _ => Eq))
      (fun RV _ => hwf CompileVal Ty.Interp CompileLabel (Pre w)
        CompileFn Fn RV (FnRel runFn cp.prog))
      (by decide) (by decide) (by omega)
      (fun _ _ h => by simp [Module.State.empty, Module.State.romem] at h)
      (fun _ _ h => by simp [Module.State.empty, Module.State.mem] at h)
  rw [hroEq] at hroSub
  rw [hrwBaseEq, hrwEq] at hrwSub
  have hdisj : st'.romem.inter st'.mem = ∅ :=
    Mem.inter_empty_of_disjoint (fun a h1 h2 => by
      cases hr1 : st'.romem a with
      | none => simp [hr1] at h1
      | some b1 =>
        cases hr2 : st'.mem a with
        | none => simp [hr2] at h2
        | some b2 =>
          have ⟨_, _, _⟩ := hroSub a b1 hr1
          have ⟨_, _, _⟩ := hrwSub a b2 hr2
          omega)
  have hz : StackFreeZone (embedMem st'.romem) (embedMem st'.mem)
      (UInt64.ofNat l.spLo1) (UInt64.ofNat l.spInit1) := fun a hlo _ => by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hlo
    simp [Mem.union,
      memSubRange_embedMem_none hroSub a (by omega),
      memSubRange_embedMem_none hrwSub a (by omega)]
  have hspLoNat : (UInt64.ofNat l.spLo1).toNat = l.spLo1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hspInitNat : (UInt64.ofNat l.spInit1).toNat = l.spInit1 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hfn, har, hbwp⟩ := entry_run_boxedWp (Fns.Forall₂_get hFsRel idx) hpost.wf (xs := xs)
    (Q_box := fun _ rets => Q (decVars sig[idx].2 rets))
    (spLo := UInt64.ofNat l.spLo1) (spInit := UInt64.ofNat l.spInit1)
    hCall
    ⟨hdisj, fun _ h => h, hz,
      ⟨memSubRange_none hroSub (BitVec.allOnes w.bits)
        (by simp only [BitVec.toNat_allOnes]; omega),
       memSubRange_none hrwSub (BitVec.allOnes w.bits)
        (by simp only [BitVec.toNat_allOnes]; omega)⟩⟩
    (by omega) (by omega) (by omega)
    (fun _ rets hq _ => by simpa only [decVars_encVars] using hq)
  exact ⟨hfn, embedMem st'.romem, embedMem st'.mem, hpost.wf, har,
    memRefines_union (memRefines_of_memSubRange hsegRo hroSub)
      (memRefines_of_memSubRange hsegRw hrwSub),
    embedMem_inter_empty hdisj, hbwp⟩

end Lean.Kernel.LAsm.ByteInterp
