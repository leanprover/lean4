module

import all LAsm.ByteInterp.Prog
import LAsm.ByteInterp.Encode
import LAsm.ByteInterp.BoxedLemmas
import LAsm.ByteInterp.BoxedToPacked
import all LAsm.MemCfg.Impl.Interp
import all LAsm.MemCfg.Impl.Semantics
import all LAsm.State
import all LAsm.Types
import all LAsm.Align
import LAsm.TypesLemmas
import all LAsm.Ops
import LAsm.MemLemmas
meta import all LAsm.ByteInterp.Prog
meta import LAsm.ByteInterp.Encode
meta import LAsm.MemCfg.Impl.Interp

namespace LAsm.ByteInterp.Examples.Disagree

open LAsm LAsm.MemCfg.Impl

private def writeByteFn (var : Var) : FuncDef .W64 var [] [] :=
  .stackalloc 1 .a1 fun p =>
  .body fun () =>
  .memop (.var p, .imm 0x42#64, ()) (.store .W8 (.alu .W64)) fun () =>
  .ret ()

private def readByteFn (var : Var) : FuncDef .W64 var [] [.u64] :=
  .stackalloc 1 .a1 fun p =>
  .body fun () =>
  .memop (.var p, ()) (.load .W8 (.alu .W64) .zext) fun (v, ()) =>
  .ret (.var v, ())

private def mainFn (var : Var) (wb : var.fn [] []) (rb : var.fn [] [.u64]) :
    FuncDef .W64 var [] [.u64] :=
  .body fun () => .call wb () fun () => .call rb () fun (v, ()) => .ret (.var v, ())

private def exampleMod : PModuleTy .W64 [([], [.u64])] := fun var =>
  .letfn [] (writeByteFn var) fun wb =>
  .letfn [] (readByteFn var) fun rb =>
  .letfn [] (mainFn var wb rb) fun main => .ret (main, ())

-- Hand-lowered from `exampleMod` until `ByteInterp.MemCfg` lands.
private def prog : Boxed.Prog :=
  { code := #[
      .slow (.stackAlloc 0 1 1 0), .hot (.movi 2 0x42), .hot (.sb 2 0 0),
      .slow (.stackFree 1), .hot (.ret 0),
      .slow (.stackAlloc 0 1 1 0), .hot (.lbu 2 0 0), .slow (.stackFree 1), .hot (.ret 2),
      .hot (.call 0 0 0), .hot (.call 1 0 0), .hot (.ret 0)]
    fns := #[
      { entry := 0, codeLen := 5, arity := 0, retCount := 0, numSlots := 3 },
      { entry := 5, codeLen := 4, arity := 0, retCount := 1, numSlots := 3 },
      { entry := 9, codeLen := 3, arity := 0, retCount := 1, numSlots := 1 }]
    roBase := 4096, rwBase := 4096 }

private def spLo : UInt64 := 4096
private def spInit : UInt64 := 4098
private def initBuf : ByteArray := zeroBytes 4098
private def initState : Boxed.State := Boxed.State.init prog.fns[2] [] ∅ ∅ spInit spLo

private theorem prog_encodeChecked_isOk : prog.encodeChecked.isOk = true := by
  decide +kernel

private def packedProg : Packed.Prog :=
  match h : prog.encodeChecked with
  | .ok pp => pp
  | .error _ => False.elim (by have hk := prog_encodeChecked_isOk; rw [h] at hk; cases hk)

private theorem prog_encodeChecked_eq : prog.encodeChecked = .ok packedProg := by
  unfold packedProg
  split
  · assumption
  · rename_i h; have hk := prog_encodeChecked_isOk; rw [h] at hk; cases hk

private theorem prog_wf : prog.Wf := by
  have hall : ∀ i : Fin 3,
      prog.fns[i].entry.toNat + prog.fns[i].codeLen.toNat ≤ prog.code.size ∧
      0 < prog.fns[i].codeLen.toNat ∧
      prog.fns[i].arity.toNat ≤ prog.fns[i].numSlots.toNat ∧
      prog.fns[i].retCount.toNat ≤ prog.fns[i].numSlots.toNat ∧
      ∀ pc : Fin 12, prog.fns[i].entry.toNat ≤ pc.val →
        pc.val < prog.fns[i].entry.toNat + prog.fns[i].codeLen.toNat →
        prog.code[pc].wf prog i.val prog.fns[i] = true ∧
          (pc.val + 1 = prog.fns[i].entry.toNat + prog.fns[i].codeLen.toNat →
            prog.code[pc].isTerminator = true) := by
    decide +kernel
  refine ⟨by decide, by decide, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall ⟨i, hi⟩
  exact ⟨h1, h2, h3, h4,
    fun pc hlo hhi => (h5 ⟨pc, Nat.lt_of_lt_of_le hhi h1⟩ hlo hhi).1,
    fun pc hlo hhi hend => (h5 ⟨pc, Nat.lt_of_lt_of_le hhi h1⟩ hlo hhi).2 hend⟩

private theorem at_ne {p a : BitVec 64} {b : UInt8} (h : a ≠ p) : ([b].At p) a = none := by
  have hne : (a - p).toNat ≠ 0 := fun h0 => by
    apply h; rw [← BitVec.sub_add_cancel a p, BitVec.eq_of_toNat_eq (y := 0#64) h0]; simp
  exact List.getElem?_eq_none (show 1 ≤ (a - p).toNat by omega)

private theorem load1 (p : BitVec 64) (b : UInt8) : ([b].At p).loadBytes p 1 = some [b] :=
  Mem.loadBytes_At [b] p (by simp)

private theorem store1_eq (p : BitVec 64) (b0 b1 : UInt8) :
    ([b0].At p).storeBytes p [b1] = [b1].At p := by
  funext a; by_cases h : a = p
  · subst h; simp [Mem.storeBytes, Mem.union, List.At]
  · simp [Mem.storeBytes, Mem.union, at_ne h]

private theorem unmap1 (p : BitVec 64) (b : UInt8) : Boxed.unmapRegion ([b].At p) p 1 = ∅ := by
  funext a
  by_cases h : a = p
  · simp [Boxed.unmapRegion, Boxed.inRange, h]
  · simp [Boxed.unmapRegion, Boxed.inRange_iff, h, at_ne]

private theorem toBytes1_66 : Nat.toBytes 1 66 = [0x42] := by decide

private theorem ba_singleton {b : ByteArray} (hb : b.size = 1) : ∃ x : UInt8, b.toList = [x] := by
  have hl : b.toList.length = 1 := by
    rw [ByteArray.toList_eq_data_toList, Array.length_toList]; exact hb
  match h : b.toList with | [x] => exact ⟨x, rfl⟩ | [] | _ :: _ :: _ => simp [h] at hl

private theorem memLoad1 (p : BitVec 64) (b : UInt8) :
    Boxed.memLoad ([b].At p) p 1 = some b.toUInt64 := by
  simp only [Boxed.memLoad, load1, Nat.ofBytes, List.foldr, Nat.zero_mul, Nat.zero_add]
  exact congrArg some (UInt64.toNat.inj (by have := b.toNat_lt; simp))

private theorem memStore1 (p : BitVec 64) (b : UInt8) :
    Boxed.memStore ([b].At p) p 0x42 1 = some ([0x42].At p) := by
  simp [Boxed.memStore, load1, toBytes1_66, store1_eq]

private theorem allocOk {s : Boxed.State} (hro : s.romem = ∅) (hm : s.m = ∅)
    (hsp : s.sp = 4098) (hlo : s.spLo = 4096) (hi : s.spInit = 4098) :
    Boxed.stackAllocOk s 1 0 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, fun _ _ => by simp [hro, hm]⟩ <;>
    simp [Boxed.stackAllocPtr, alignMask, hsp, hlo, hi] <;> decide

local macro "simp_state" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [Boxed.stackAllocNextState, Boxed.callNextState, Boxed.dispAddr,
    Boxed.frameGet, Boxed.frameSet, Boxed.stackAllocPtr, alignMask, sext32i, spInit, initState,
    Boxed.State.init, Boxed.initFrame, prog, unmap1, memStore1, memLoad1] $loc)

private theorem boxed_wp_true : Boxed.Wp prog initState (fun _ _ => True) := by
  have hot : ∀ {s op Q}, prog.code[s.pc.toNat]? = some (.hot op) →
      Boxed.hotWp prog s op (Boxed.Wp prog · Q) → Boxed.Wp prog s Q :=
    fun hc hk => Boxed.Wp.step_hot hc hk (fun _ h => h)
  have slow : ∀ {s op Q}, prog.code[s.pc.toNat]? = some (.slow op) →
      Boxed.slowWp prog s op (Boxed.Wp prog · Q) → Boxed.Wp prog s Q :=
    fun hc hk => Boxed.Wp.step_slow hc hk (fun _ h => h)
  apply hot (op := .call 0 0 0) rfl
  refine ⟨prog.fns[0], rfl, fun t0 ht0 => ?_⟩
  match t0, ht0 with
  | [_, _, _], _ =>
    apply slow (op := .stackAlloc 0 1 1 0) rfl
    refine ⟨allocOk rfl rfl rfl rfl rfl, fun bs0 hbs0 => ?_⟩
    match bs0, hbs0 with
    | [b0], _ =>
      apply hot (op := .movi 2 0x42) rfl; dsimp only [Boxed.hotWp]
      apply hot (op := .sb 2 0 0) rfl
      refine ⟨[0x42].At 4097#64, by simp_state at ⊢, ?_⟩
      apply slow (op := .stackFree 1) rfl; refine ⟨rfl, ?_⟩
      apply hot (op := .ret 0) rfl; dsimp only [Boxed.hotWp]
      apply hot (op := .call 1 0 0) rfl; refine ⟨prog.fns[1], rfl, fun t1 ht1 => ?_⟩
      match t1, ht1 with
      | [_, _, _], _ =>
        apply slow (op := .stackAlloc 0 1 1 0) rfl
        refine ⟨allocOk rfl (by simp_state at ⊢) rfl rfl rfl, fun bs1 hbs1 => ?_⟩
        match bs1, hbs1 with
        | [b1], _ =>
          apply hot (op := .lbu 2 0 0) rfl
          refine ⟨b1.toUInt64, by simp_state at ⊢, ?_⟩
          apply slow (op := .stackFree 1) rfl; refine ⟨rfl, ?_⟩
          apply hot (op := .ret 2) rfl; dsimp only [Boxed.hotWp]
          exact Boxed.Wp.done rfl rfl trivial

private theorem packed_wp :
    (Prog.mk packedProg).Wp 2 [] initBuf spInit (fun out =>
      ∃ m', out.1.size = initBuf.size ∧
        MemRefines out.1 ((∅ : Mem 64).union m') ∧ (∅ : Mem 64).inter m' = ∅ ∧ True) :=
  BoxedToPacked.fn_wp (P := prog) (fnIdx := 2) (by decide) prog_wf
    (checkEncoded_of_encodeChecked prog_encodeChecked_eq) rfl
    (by have := USize.le_size; simp [BufFit, initBuf]; omega)
    (fun _ _ h => by simp at h) (by simp) (by simp [initBuf, spInit]) boxed_wp_true

private theorem peel {s : Boxed.State} {Q} {ins : Instr} (hw : Boxed.Wp prog s Q)
    (hc : prog.code[s.pc.toNat]? = some ins)
    (hnd : ∀ rb, ins = .hot (.ret rb) → s.stk = [] → False) {P : Prop}
    (k : ∀ mid, Boxed.instrWp prog s ins mid → (∀ s', mid s' → Boxed.Wp prog s' Q) → P) : P := by
  cases hw with
  | done hd =>
    obtain ⟨rb, hr, hs, _⟩ := hd; rw [hc] at hr; exact absurd hs (hnd rb (Option.some.inj hr))
  | step hs hk => rw [Boxed.stepWp, hc] at hs; exact k _ hs hk

local macro "peel_step " h:term " => " hs:ident hk:ident " : " ins:term : tactic =>
  `(tactic| refine peel $h (ins := $ins) rfl
    (by simp [Boxed.stackAllocNextState, Boxed.callNextState]) (fun _ $hs:ident $hk:ident => ?_))

private theorem boxed_wp_not_det (r : UInt64) :
    ¬ Boxed.Wp prog initState (fun _ rs => rs = [r]) := by
  have hRun : Boxed.Wp prog initState (fun _ rs => rs = [r]) → ∀ b : UInt8, [b.toUInt64] = [r] := by
    intro h b
    peel_step h => hs hk : .hot (.call 0 0 0)
    obtain ⟨_, hf, ht⟩ := hs; cases hf
    peel_step hk _ (ht [0, 0, 0] rfl) => hs hk : .slow (.stackAlloc 0 1 1 0)
    peel_step hk _ (hs.2 [0] rfl) => hs hk : .hot (.movi 2 0x42)
    peel_step hk _ hs => hs hk : .hot (.sb 2 0 0)
    obtain ⟨_, hm, ht⟩ := hs
    simp_state at hm
    cases hm
    peel_step hk _ ht => hs hk : .slow (.stackFree 1)
    peel_step hk _ hs.2 => hs hk : .hot (.ret 0)
    peel_step hk _ hs => hs hk : .hot (.call 1 0 0)
    obtain ⟨_, hf, ht⟩ := hs; cases hf
    peel_step hk _ (ht [0, 0, 0] rfl) => hs hk : .slow (.stackAlloc 0 1 1 0)
    peel_step hk _ (hs.2 [b] rfl) => hs hk : .hot (.lbu 2 0 0)
    obtain ⟨_, hm, ht⟩ := hs
    simp_state at hm
    cases hm
    peel_step hk _ ht => hs hk : .slow (.stackFree 1)
    peel_step hk _ hs.2 => hs hk : .hot (.ret 2)
    cases hk _ hs with
    | done hd => obtain ⟨_, hr, _, hq⟩ := hd; cases hr; exact hq
    | step hs _ => cases hs
  intro h
  have h0 := hRun h 0; rw [← hRun h 1] at h0; exact absurd h0 (by decide)

private theorem memCfg_wp_true :
    Module.Wp (fun f => f) Module.State.empty (exampleMod (WpVar .W64)) (fun s (main, ()) =>
      main s.initEnv s.initState () (fun _ _ => True)) := by
  let fn {as rs} (f : FuncDef .W64 (WpVar .W64) as rs) : FnWp .W64 as rs :=
    fun env s a Q => FuncDef.Wp (fun f => f) env s f a Q
  let Fwb := fn (writeByteFn (WpVar .W64))
  let Frb := fn (readByteFn (WpVar .W64))
  refine ⟨Fwb, fun _ _ _ () h => h, Frb, fun _ _ _ () h => h,
    fn (mainFn (WpVar .W64) Fwb Frb), fun _ _ _ () h => h, ?_⟩
  refine Body.Wp.call (Q' := fun s' _ => s' = Body.State.empty) ?_ ?_
  · intro a b _ hb _ _ mb _
    obtain ⟨x, hx⟩ := ba_singleton hb
    refine Body.Wp.memop (Q' := fun s' _ => s' = ⟨[0x42].At a⟩) ?_ fun _ _ hs => ?_
    · refine MemOp.Wp.store ?_ ?_
      · simp [Arg.eval, Module.State.empty, Module.State.initState, Body.State.mem,
          Body.State.withMem, mb, hx, load1]
      · simp [Arg.eval, Module.State.empty, Module.State.initState, Body.State.mem,
          Body.State.withMem, mb, hx, toBytes1_66, store1_eq]
    · subst hs
      exact Body.Wp.ret ⟨∅, ⟨#[0x42]⟩, rfl, Mem.inter_empty_left _, by
        simp [Body.State.mem, ByteArray.toList_eq_data_toList], rfl⟩
  · intro s' () hs'; subst hs'
    refine Body.Wp.call (Q' := fun _ _ => True) ?_ fun _ _ _ => Body.Wp.ret trivial
    intro a b _ hb _ _ mb _
    obtain ⟨x, hx⟩ := ba_singleton hb
    refine Body.Wp.memop (Q' := fun s' _ => s' = ⟨[x].At a⟩) ?_ fun _ _ hs => ?_
    · refine MemOp.Wp.load_mem (bs := [x]) ?_ ?_
      · simp [Arg.eval, Body.State.empty, Body.State.mem, Body.State.withMem, mb, hx, load1]
      · simp [Body.State.empty, Body.State.mem, Body.State.withMem, mb, hx]
    · subst hs
      exact Body.Wp.ret ⟨∅, b, hb, Mem.inter_empty_left _, by simp [Body.State.mem, hx], trivial⟩

private theorem memCfg_wp_not_det (r : BitVec 64) :
    ¬ Module.Wp (fun f => f) Module.State.empty (exampleMod (WpVar .W64)) (fun s (main, ()) =>
      main s.initEnv s.initState () (fun _ (v, ()) => v = r)) := by
  rintro ⟨Fwb, hwb, Frb, hrb, Fmain, hmain, hcall⟩
  cases hmain Body.Env.empty Body.State.empty _ () hcall with | call h1 hk1 =>
  cases hwb Body.Env.empty Body.State.empty _ () h1 1#64 ⟨#[0]⟩ (by decide) rfl (by simp)
    (by decide) (by simp) with
  | memop hmo hkm =>
  cases hkm _ () hmo.2.2 with | ret hpost =>
  obtain ⟨memM, b', hb', hdisj, hunion, hqwb⟩ := hpost
  obtain ⟨x, hx⟩ := ba_singleton hb'
  have hmem : memM = ∅ := by
    funext k; by_cases hk : k = 1#64
    · subst hk; have := congrFun hdisj 1#64; simp [Mem.inter, hx, List.At] at this; exact this
    · have := congrFun hunion k
      simp [Arg.eval, Body.State.empty, Body.State.mem, Body.State.withMem, Mem.union, hx,
        ByteArray.toList_eq_data_toList, toBytes1_66, store1_eq, at_ne hk] at this
      exact this
  cases hk1 ⟨memM⟩ () hqwb with | call h2 hk2 =>
  have hRun : ∀ b : UInt8, BitVec.zeroExtend 64 (BitVec.ofNat 8 b.toNat) = r := fun b => by
    cases hrb Body.Env.empty Body.State.empty _ () (hmem ▸ h2) 1#64 ⟨#[b]⟩ (by decide) rfl
      (by simp) (by decide) (by simp) with
    | memop hmo2 hkm2 =>
    obtain ⟨_, bs, hld | hro, hq2⟩ := hmo2
    · have hbs : bs = [b] := by
        simp only [Arg.eval, Body.State.empty, Body.State.mem, Body.State.withMem,
          Mem.union_empty_left, ByteArray.toList_eq_data_toList, MemWidth.bytes_W8] at hld
        rw [BitVec.setWidth_eq, load1] at hld
        exact Option.some.inj hld.symm
      subst hbs
      cases hkm2 _ _ hq2 with | ret hpr =>
      obtain ⟨memM', _, _, _, _, hqrb⟩ := hpr
      cases hk2 ⟨memM'⟩ _ hqrb with | ret hfin =>
      simp only [evalArgs, Arg.eval, Nat.ofBytes, ExtMode.extend, DataWidth.bits,
        DataWidth.bytes, AluWidth.bytes] at hfin
      rw [MemWidth.bits_W8] at hfin
      simpa using hfin
    · simp [Body.Env.empty, Body.Env.ro, Mem.loadBytes, Mem.get?] at hro
  have h0 := hRun 0; rw [← hRun 1] at h0; exact absurd h0 (by decide)

private def byteInterpResult : List UInt64 :=
  ((Prog.mk packedProg).interpOfWp 2 [] initBuf spInit ⟨_, packed_wp⟩).2

private def memCfgResult : Option (BitVec 64) :=
  match Interp.Module.interp Module.State.empty Interp.dataStart
      (exampleMod (Interp.InterpVar .W64)) with
  | .ok (state₀, _, (main, ())) =>
    match main 10 state₀.initEnv (Interp.stackTop .W64) state₀.initState () with
    | .ok (_, (v, ())) => some v
    | _ => none
  | _ => none

private theorem memCfg_result : memCfgResult = some 0#64 := by decide

#guard byteInterpResult == [0x42]
#guard memCfgResult == some 0#64
#guard byteInterpResult.map UInt64.toBitVec != [0#64]

end LAsm.ByteInterp.Examples.Disagree
