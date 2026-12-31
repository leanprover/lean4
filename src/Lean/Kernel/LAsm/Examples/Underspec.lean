/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm
public import Lean.Kernel.LAsm.ByteInterp
import Lean.Kernel.LAsm.SemanticsLemmas
import Lean.Kernel.LAsm.MemLemmas
meta import Lean.Kernel.LAsm
meta import Lean.Kernel.LAsm.ByteInterp

/-!
# Underspecified and Nondeterministic `LAsm` Semantics (`Underspec`)

Demonstrates:
1. Uninitialized stack memory (`writeByteFn` then `readByteFn`): verified using
   separation-logic framing (`⋆ F`) and `Body.Wp.call_ret`. Reading an uninitialized stack slot
   is safe and yields an arbitrary byte (`v.toNat < 256`).
2. Public negative `¬ CallWp` theorems via `ByteInterp.CompiledMod.evalOfWp_sound`:
   refuting `CallWp ... (fun _ => False)` and out-of-range / wrong concrete outputs using
   only the public `LAsm` + `Lean.Kernel.LAsm.ByteInterp` interface, witnessed by live `ByteInterp` runs.
3. Uninitialized mutable globals (`ByteArrayExpr.uninit`): safe to load as an arbitrary byte
   via one-way `ByteArrayExpr.Wp.uninit`.
4. Underspecified FP operations (`Op.exts`, `Op.ftosi` on NaN, `Op.fadd` qNaN payload) and
   total masked shifts (`Op.shl` with `% 64`): safe via one-way `Op.Wp.*` intro rules, plus
   `evalOfWp_sound` negative `¬ CallWp` refutation.
-/

namespace Lean.Kernel.LAsm.Examples.Underspec

open Lean.Kernel.LAsm

theorem ba_singleton {b : ByteArray} (hb : b.size = 1) : ∃ x : UInt8, b.toList = [x] :=
  match b.toList, (ByteArray.length_toList b).trans hb with
  | [x], _ => ⟨x, rfl⟩

theorem zext8_64_lt_256 (x : UInt8) :
    (ExtMode.zext.extend DataWidth.W64.bits
      (BitVec.ofNat MemWidth.W8.bits (Nat.ofBytes [x]))).toNat < 256 := by
  have hx : x.toNat < 256 := x.toBitVec.isLt
  simp only [ExtMode.extend, DataWidth.bits, DataWidth.bytes, AluWidth.bytes]
  rw [MemWidth.bits_W8]
  simp only [Nat.ofBytes, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

public section

/-! ### 1. Uninitialized stack slot: separation-logic `⋆ F` + `Body.Wp.call_ret` -/

def writeByteFn (var : Var) : FnDef .W64 var [] [] :=
  .stackAlloc 1 .a1 fun p =>
  .body fun () =>
  .memop (.var p, .imm 0x42#64, ()) (.store .W8 .W64) fun () =>
  .ret ()

def readByteFn (var : Var) : FnDef .W64 var [] [.u64] :=
  .stackAlloc 1 .a1 fun p =>
  .body fun () =>
  .memop (.var p, ()) (.load .W8 .W64 .zext) fun (v, ()) =>
  .ret (.var v, ())

def mainFn (var : Var) (wb : var.fn [] []) (rb : var.fn [] [.u64]) :
    FnDef .W64 var [] [.u64] :=
  .body fun () =>
  .call wb () fun () =>
  .call rb () fun (v, ()) =>
  .ret (.var v, ())

def exampleMod : PModule .W64 [([], [.u64])] := fun var =>
  .letfn (writeByteFn var) fun wb =>
  .letfn (readByteFn var) fun rb =>
  .letfn (mainFn var wb rb) fun main =>
  .ret (main, ())

theorem exampleMod_wf : exampleMod.Wf := by lasm_wf

/-- `writeByteFn` preserves any caller separation-logic frame `F` and reclaims its stack byte. -/
theorem writeByte_wp {env : Body.Env .W64} {s : Body.State .W64}
    (F : Mem 64 → Prop) (hF : s.mem =⋆ F) :
    FnDef.Wp env s (writeByteFn (Var.sem .W64)) () (Post.ret fun s' () => s'.mem =⋆ F) := by
  refine FnDef.Wp.stackAlloc_sep hF fun p b s₀ _ hsz _ _ hsep0 => ?_
  apply FnDef.Wp.body
  obtain ⟨x, hx⟩ := ba_singleton hsz
  apply Body.Wp.memop
  refine MemOp.Wp.store_sep (oldBs := [x]) (F := F) MemWidth.bytes_W8.symm
    (by simpa only [hx, Arg.eval_var] using hsep0) ?_
  intro m₁ hsep1
  simp only [Arg.eval_var, Arg.eval_imm, MemWidth.bytes_W8] at hsep1
  apply Body.Wp.ret
  refine Post.stackDealloc_sep (Nat.toBytes_length 1 _)
    (by simpa only [Body.State.mem_withMem] using hsep1)
    fun s' hF' => Post.ret.intro hF'

/-- `readByteFn` reads an arbitrary uninitialized stack byte (`< 256`) and preserves frame `F`. -/
theorem readByte_wp {env : Body.Env .W64} {s : Body.State .W64}
    (F : Mem 64 → Prop) (hF : s.mem =⋆ F) :
    FnDef.Wp env s (readByteFn (Var.sem .W64)) ()
      (Post.ret fun s' (v, ()) => (s'.mem =⋆ F) ∧ v.toNat < 256) := by
  refine FnDef.Wp.stackAlloc_sep hF fun p b s₀ _ hsz _ _ hsep0 => ?_
  apply FnDef.Wp.body
  obtain ⟨x, hx⟩ := ba_singleton hsz
  apply Body.Wp.memop
  refine MemOp.Wp.load_mem_sep (bs := [x]) (F := F) MemWidth.bytes_W8.symm
    (by simpa only [hx, Arg.eval_var] using hsep0) ?_
  apply Body.Wp.ret
  refine Post.stackDealloc_sep (bs := [x]) rfl
    (by simpa only [hx, Body.State.mem_withMem] using hsep0) fun s' hF' => ?_
  exact Post.ret.intro ⟨hF', zext8_64_lt_256 x⟩

/-- `mainFn` composes `writeByteFn` and `readByteFn` via `Body.Wp.call_ret` with frame `F`. -/
theorem main_wp {env : Body.Env .W64} {s : Body.State .W64}
    {wb : Fn .W64 [] []} {rb : Fn .W64 [] [.u64]}
    (F : Mem 64 → Prop) (hF : s.mem =⋆ F)
    (hwb : ∀ s', (s'.mem =⋆ F) → wb.Wp env s' () (Post.ret fun s'' () => s''.mem =⋆ F))
    (hrb : ∀ s', (s'.mem =⋆ F) →
      rb.Wp env s' () (Post.ret fun s'' (v, ()) => (s''.mem =⋆ F) ∧ v.toNat < 256)) :
    FnDef.Wp env s (mainFn (Var.sem .W64) wb rb) ()
      (Post.ret fun s' (v, ()) => (s'.mem =⋆ F) ∧ v.toNat < 256) := by
  apply FnDef.Wp.body
  refine Body.Wp.call_ret (hwb s hF) fun s₁ () hF₁ => ?_
  refine Body.Wp.call_ret (hrb s₁ hF₁) fun s₂ (v, ()) ⟨hF₂, hv⟩ => ?_
  apply Body.Wp.ret
  apply Post.ret.intro
  simp only [evalArgs, Arg.eval_var]
  exact ⟨hF₂, hv⟩

/-- `exampleMod` is safe (never UB) and returns some byte value `< 256`. -/
theorem exampleMod_callWp_byte :
    CallWp exampleMod 0 () (fun (v, ()) => v.toNat < 256) := by
  apply Module.Wp.letfn; intro ms₁ wb _ _ hwb
  apply Module.Wp.letfn; intro ms₂ rb hsub₁₂ _ hrb
  apply Module.Wp.letfn; intro ms₃ main hsub₂₃ _ hmain
  apply Module.Wp.ret
  have hwbEnv : ms₁.initEnv.Sub ms₃.initEnv := hsub₁₂.trans hsub₂₃
  have hrun := hmain _ _ _ _ (Body.Env.Sub.refl _) <|
    main_wp (Eq ms₃.initState.mem) rfl
      (fun _ hF => hwb _ _ _ _ hwbEnv (writeByte_wp _ hF))
      (fun _ hF => hrb _ _ _ _ hsub₂₃ (readByte_wp _ hF))
  exact hrun.mono (Post.Imp.ret fun _ (_, ()) h => h.2)

theorem exampleMod_callWp_true :
    CallWp exampleMod 0 () (fun _ => True) :=
  exampleMod_callWp_byte.mono fun _ _ => trivial

/-- Public negative `¬ CallWp` via `CompiledMod.evalOfWp_sound`:
`exampleMod` cannot satisfy the vacuous `False` postcondition. -/
theorem exampleMod_not_false {cm : ByteInterp.CompiledMod [([], [.u64])]}
    (hcomp : ByteInterp.compile exampleMod = .ok cm)
    (hfits : cm.memFitsCall 0 = true) :
    ¬ CallWp exampleMod 0 () (fun _ => False) := fun h =>
  cm.evalOfWp_sound exampleMod_wf hcomp 0 hfits h

/-- Public negative `¬ CallWp` via `CompiledMod.evalOfWp_sound`:
`exampleMod` cannot be proved to return any value `≥ 256`. -/
theorem exampleMod_not_ge_256 {cm : ByteInterp.CompiledMod [([], [.u64])]}
    (hcomp : ByteInterp.compile exampleMod = .ok cm)
    (hfits : cm.memFitsCall 0 = true) (r : BitVec 64) (hr : 256 ≤ r.toNat) :
    ¬ CallWp exampleMod 0 () (Eq (r, ())) := fun h => by
  have hlt := cm.evalOfWp_sound exampleMod_wf hcomp 0 hfits exampleMod_callWp_byte
  have heq := cm.evalOfWp_sound exampleMod_wf hcomp 0 hfits h
  rw [← heq] at hlt
  omega

/-! ### 2. Uninitialized mutable globals (`ByteArrayExpr.uninit`) -/

theorem uninit_wp_size :
    (ByteArrayExpr.uninit (var := Var.sem .W64) 1).Wp (fun b => b.size = 1) :=
  ByteArrayExpr.Wp.uninit fun _ hb => hb

def uninitGlobalMod : PModule .W64 [([], [.u64])] := fun _var =>
  .letmem .a1 (.uninit 1) fun p =>
  .letfn (.body (as := []) fun () =>
    .memop (.var p, ()) (.load .W8 .W64 .zext) fun (v, ()) =>
    .ret (.var v, ())) fun f =>
  .ret (f, ())

theorem uninitGlobalMod_wf : uninitGlobalMod.Wf := by lasm_wf

theorem uninitGlobal_callWp :
    CallWp uninitGlobalMod 0 () (fun (v, ()) => v.toNat < 256) := by
  refine Module.Wp.letmem_sep (R := Eq (∅ : Mem 64))
    (by simp only [Module.State.initState_empty, Body.State.mem_empty]) ?_
  apply ByteArrayExpr.Wp.uninit
  intro b hsz ms₁ p _ _ _ _ hsep₁ _
  apply Module.Wp.letfn; intro ms₂ f _ hmem₁₂ hf
  apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  obtain ⟨x, hx⟩ := ba_singleton hsz
  obtain ⟨R', hsep₂⟩ := hmem₁₂.sep hsep₁
  apply Body.Wp.memop
  refine MemOp.Wp.load_mem_sep (bs := [x]) (F := R') MemWidth.bytes_W8.symm
    (by simpa only [hx, Arg.eval_var] using hsep₂) ?_
  exact Body.Wp.ret (Post.ret.intro (zext8_64_lt_256 x))

theorem uninitGlobal_not_false {cm : ByteInterp.CompiledMod [([], [.u64])]}
    (hcomp : ByteInterp.compile uninitGlobalMod = .ok cm)
    (hfits : cm.memFitsCall 0 = true) :
    ¬ CallWp uninitGlobalMod 0 () (fun _ => False) := fun h =>
  cm.evalOfWp_sound uninitGlobalMod_wf hcomp 0 hfits h

/-! ### 3. Underspecified FP operations & total masked shifts: `Op.Wp` + `evalOfWp_sound` -/

/-- `Op.exts` on NaN produces some quiet NaN (`FloatFmt.isQNaN`). -/
theorem exts_nan_wp_isQNaN :
    Op.Wp .exts (0x7fc00000#32, ()) (fun (r, ()) => FloatFmt.Fp64.isQNaN r = true) :=
  Op.Wp.exts (fun _ hr => hr)

/-- `Op.ftosi` on NaN is safe (no UB), though its result is underspecified. -/
theorem ftosi_nan_wp_true :
    Op.Wp (.ftosi (f := .Fp64) (w := .W64)) (0x7ff8000000000000#64, ()) (fun _ => True) :=
  Op.Wp.ftosi (by
    unfold FloatFmt.truncTo
    rw [show FloatFmt.Fp64.unpack 0x7ff8000000000000#64 = .notANumber from rfl]
    exact fun _ => trivial)

/-- Floating-point addition on NaN produces some quiet NaN (`FloatFmt.isQNaN`). -/
theorem fadd_nan_wp_isQNaN :
    Op.Wp (.fadd (f := .Fp64)) (0x7ff8000000000000#64, 0#64, ())
      (fun (r, ()) => FloatFmt.Fp64.isQNaN r = true) :=
  Op.Wp.fadd (fun _ hr => hr)

def shiftMod : PModule .W64 [([.u64], [.u64])] := fun _var =>
  .letfn (.body (as := [.u64]) fun (s, ()) =>
    .letin (.imm 1#64, .var s, ()) (.shl (w := .W64)) fun (v, ()) =>
    .ret (.var v, ())) fun f =>
  .ret (f, ())

theorem shiftMod_wf : shiftMod.Wf := by lasm_wf

/-- Shifts are total and masked modulo 64 (`1#64 <<< (s.toNat % 64)`). -/
theorem shiftMod_callWp (s : BitVec 64) :
    CallWp shiftMod 0 (s, ()) (Eq (1#64 <<< (s.toNat % 64), ())) := by
  apply Module.Wp.letfn; intro ms' f _ _ hf
  apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  apply Body.Wp.letin
  apply Op.Wp.shl
  apply Body.Wp.ret
  apply Post.ret.intro
  simp only [evalArgs, Arg.eval_var, Arg.eval_imm]
  rfl

/-- Public negative `¬ CallWp`: exact shift spec refutes any other concrete return value. -/
theorem shiftMod_not_eq {cm : ByteInterp.CompiledMod [([.u64], [.u64])]}
    (hcomp : ByteInterp.compile shiftMod = .ok cm)
    (hfits : cm.memFitsCall 0 = true)
    (s r : BitVec 64) (hne : r ≠ 1#64 <<< (s.toNat % 64)) :
    ¬ CallWp shiftMod 0 (s, ()) (Eq (r, ())) := fun h => by
  have hok := cm.evalOfWp_sound shiftMod_wf hcomp 0 hfits (shiftMod_callWp s)
  have hbad := cm.evalOfWp_sound shiftMod_wf hcomp 0 hfits h
  exact hne (congrArg Prod.fst (hbad.trans hok.symm))

def extsMod : PModule .W64 [([FloatFmt.Fp32], [FloatFmt.Fp64])] := fun _var =>
  .letfn (.body (as := [FloatFmt.Fp32]) fun (x, ()) =>
    .letin (.var x, ()) .exts fun (v, ()) =>
    .ret (.var v, ())) fun f =>
  .ret (f, ())

theorem extsMod_wf : extsMod.Wf := by lasm_wf

/-- `Op.exts` is safe (no UB) for all inputs (qNaN on NaN, exact widened float otherwise). -/
theorem extsMod_safe (x : BitVec 32) :
    CallWp extsMod 0 (x, ()) (fun _ => True) := by
  apply Module.Wp.letfn; intro ms' f _ _ hf
  apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  apply Body.Wp.letin
  apply Op.Wp.exts
  simp only [Arg.eval_var]
  cases (FloatFmt.Fp32.unpack x).convert .binary64 with
  | notANumber => intro _ _; apply Body.Wp.ret; exact Post.ret.intro trivial
  | infinity _ | zero _ | finite _ _ _ _ => apply Body.Wp.ret; exact Post.ret.intro trivial

/-- Exact widening of `1.0f32` (`0x3f800000`) to `1.0f64` (`0x3ff0000000000000`). -/
theorem extsMod_one :
    CallWp extsMod 0 (0x3f800000#32, ()) (Eq (0x3ff0000000000000#64, ())) := by
  apply Module.Wp.letfn; intro ms' f _ _ hf
  apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  apply Body.Wp.letin
  apply Op.Wp.exts
  simp only [Arg.eval_var]
  apply Body.Wp.ret
  apply Post.ret.intro
  simp only [evalArgs, Arg.eval_var]
  rfl

end

/-! ### 4. Live `ByteInterp` execution checks (witnessing `compile` + `memFits1`) -/

def runMod1 {as : List Ty} {r : Ty} (mod : PModule .W64 [(as, [r])]) (hwf : mod.Wf)
    (xs : vars Ty.Interp as) (hwp : ∃ Q, CallWp mod 0 xs Q) : Option r.Interp :=
  (ByteInterp.eval1OfWp? mod hwf xs hwp).map Prod.fst

#guard runMod1 exampleMod exampleMod_wf () ⟨_, exampleMod_callWp_byte⟩ == some 0x42#64
#guard ((runMod1 uninitGlobalMod uninitGlobalMod_wf () ⟨_, uninitGlobal_callWp⟩).map
  (fun v => decide (v.toNat < 256))) == some true
#guard runMod1 shiftMod shiftMod_wf (5#64, ()) ⟨_, shiftMod_callWp 5#64⟩ == some (1#64 <<< 5)
#guard runMod1 shiftMod shiftMod_wf (64#64, ()) ⟨_, shiftMod_callWp 64#64⟩ == some 1#64
#guard runMod1 extsMod extsMod_wf (0x3f800000#32, ()) ⟨_, extsMod_safe 0x3f800000#32⟩ ==
  some 0x3ff0000000000000#64
#guard (runMod1 extsMod extsMod_wf (0x7fc00000#32, ()) ⟨_, extsMod_safe 0x7fc00000#32⟩).map
  FloatFmt.Fp64.isQNaN == some true

end Lean.Kernel.LAsm.Examples.Underspec
