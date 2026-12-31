module

import Lean.Kernel.LAsm
import Lean.Kernel.LAsm.ByteInterp
import Lean.Kernel.LAsm.MemLemmas
import all Lean.Kernel.LAsm.Examples.Underspec
import all Lean.Kernel.LAsm.Syntax
import all Lean.Kernel.LAsm.Semantics
import all Lean.Kernel.LAsm.State
import all Lean.Kernel.LAsm.Ops
import all Lean.Kernel.LAsm.MemCfg.Impl.Semantics
import Lean.Kernel.LAsm.MemCfg.Impl.Interp
meta import Lean.Kernel.LAsm
meta import Lean.Kernel.LAsm.ByteInterp
meta import Lean.Kernel.LAsm.Examples.Underspec
meta import Lean.Kernel.LAsm.MemCfg.Impl.Interp

/-!
# Cross-Interpreter Disagreement Regression Test (`Lean.Kernel.LAsm.Tests.DisagreeTest`)

Confirms on the same `Wp`-safe module (`Lean.Kernel.LAsm.Examples.Underspec.exampleMod`):
1. `CallWp` is genuinely nondeterministic (`∀ r, ¬ CallWp exampleMod 0 () (Eq (r, ()))`).
2. `ByteInterp` evaluates `exampleMod` to `0x42#64` (reusing the stale stack byte),
   while the reference `MemCfg.Impl.Interp` evaluates it to `0#64` (zero-initializing
   stack frames), witnessing `0x42#64 ≠ 0#64`.
-/

namespace Lean.Kernel.LAsm.Tests.DisagreeTest

open Lean.Kernel.LAsm Lean.Kernel.LAsm.Examples.Underspec

theorem load1 (a : BitVec 64) (x : UInt8) :
    ([x].At a).loadBytes a 1 = some [x] :=
  Mem.loadBytes_At [x] a (by change 1 ≤ 2 ^ 64; decide)

theorem memCfg_wp_not_det (r : BitVec 64) :
    ¬ CallWp exampleMod 0 () (Eq (r, ())) := by
  intro hcall
  dsimp only [CallWp, Module.Wp, Fn.Wp, Module.State.empty, Module.State.initEnv,
    Module.State.initState, exampleMod, Module.letfn, Module.ret, FnDef.stackAlloc, FnDef.body,
    Body.call, Body.memop, Body.ret, writeByteFn, readByteFn, mainFn,
    MemCfg.Impl.Module.Wp, fns.get, Body.Env.ro] at hcall
  rcases hcall with ⟨wb, hwb, rb, hrb, main, hmain, hcall⟩
  have hcall := hmain _ _ _ _ hcall
  cases hcall with | call h1 hk1 =>
  have h1 := hwb _ _ _ _ h1
  cases h1 1#64 ⟨#[0]⟩ (by decide) rfl (by simp only [Align.bytes_a1, Nat.mod_one]) (by decide)
    ⟨Mem.inter_empty_left _, Mem.inter_empty_left _⟩ with
  | memop hmo hkm =>
  cases hkm _ () hmo.2.2 with | ret hpost =>
  obtain ⟨memM, b', hb', hdisj, hunion, hqwb⟩ := hpost
  match hbl : b'.toList, (ByteArray.length_toList b').trans hb' with
  | [_], _ =>
    rw [hbl] at hdisj hunion
    have hmem : memM = ∅ := by
      funext k
      by_cases hk : k = 1#64
      · subst hk; exact congrFun hdisj 1#64
      · have hat (y : UInt8) : ([y].At 1#64) k = none := by
          rw [Mem.At_apply_of_le (by change (1#64).toNat + 1 ≤ 2 ^ 64; decide)]
          grind [BitVec.eq_of_toNat_eq]
        have hu := congrFun hunion k
        simp only [Body.State.mem, Body.State.withMem, Arg.eval,
          Mem.union, Mem.storeBytes, MemWidth.bytes_W8,
          ByteArray.toList_eq_data_toList, BitVec.setWidth_eq,
          show Nat.toBytes 1 (0x42#64).toNat = [0x42] by decide] at hu
        simp only [hat, Mem.empty_apply] at hu
        cases hmk : memM k <;> simp [hmk] at hu ⊢
    cases hk1 _ () hqwb with | call h2 hk2 =>
    have h2 := hrb _ _ _ _ h2
    have hRun (b : UInt8) : BitVec.zeroExtend 64 (BitVec.ofNat 8 b.toNat) = r := by
      rw [hmem] at h2
      cases h2 1#64 ⟨#[b]⟩ (by decide) rfl (by simp only [Align.bytes_a1, Nat.mod_one]) (by decide)
        ⟨Mem.inter_empty_left _, Mem.inter_empty_left _⟩ with
      | memop hmo2 hkm2 =>
      obtain ⟨_, bs, hld | hro, hq2⟩ := hmo2
      · simp only [Arg.eval, Body.State.mem, Body.State.withMem, Mem.union_empty_left,
          ByteArray.toList_eq_data_toList, MemWidth.bytes_W8, BitVec.setWidth_eq, load1] at hld
        cases hld
        cases hkm2 _ _ hq2 with | ret hpr =>
        obtain ⟨memM', _, _, _, _, hqrb⟩ := hpr
        cases hk2 _ _ hqrb with | ret hfin =>
        simp only [evalArgs, Arg.eval, Nat.ofBytes, ExtMode.extend, DataWidth.bits,
          DataWidth.bytes, AluWidth.bytes] at hfin
        rw [MemWidth.bits_W8] at hfin
        simpa only [List.foldr, Nat.zero_mul, Nat.zero_add] using (congrArg Prod.fst hfin).symm
      · exact absurd (Mem.loadBytes_some_mem hro MemWidth.W8.bytes_pos) (Mem.not_mem_empty _)
    exact absurd ((hRun 0).trans (hRun 1).symm) (by decide)

def byteInterpResult : Option (BitVec 64) :=
  (ByteInterp.eval1OfWp? exampleMod exampleMod_wf () ⟨_, exampleMod_callWp_byte⟩).map Prod.fst

def memCfgResult : Option (BitVec 64) :=
  match MemCfg.Impl.Interp.evalFuel 20 (fun var => (exampleMod var).impl) 0 () with
  | .ok (v, ()) => some v
  | _ => none

#guard byteInterpResult == some 0x42#64
#guard memCfgResult == some 0#64
#guard byteInterpResult != memCfgResult

end Lean.Kernel.LAsm.Tests.DisagreeTest
