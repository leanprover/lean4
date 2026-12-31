/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module

prelude
public import Init
public import Lean.Kernel.LAsm.MemCfg.Impl.SyntaxRelations
import all Lean.Kernel.LAsm.ByteInterp.Prog
import Lean.Kernel.LAsm.ByteInterp.Encode
import all Lean.Kernel.LAsm.ByteInterp.MemCfgToBoxed
import Lean.Kernel.LAsm.ByteInterp.BoxedToPacked
import Lean.Kernel.LAsm.MemLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp

open Lean.Kernel.LAsm.MemCfg.Impl

structure CompiledModData where
  w       : AddrWidth
  prog    : Prog
  entryFn : Nat
  layout  : MemLayout

def CompiledModImpl : Type := CompiledModData

public structure CompiledMod : Type where
  private mk ::
  private impl : CompiledModImpl

public def CompiledMod.memFits (cm : CompiledMod) (bs₁ bs₂ bs₃ : ByteArray) : Bool :=
  let sp := cm.impl.layout.spInit3 bs₁ bs₂ bs₃
  decide (sp + 8 < USize.size ∧ sp < 2 ^ cm.impl.w.bits)

public def compile {w : AddrWidth} (mod : PModuleTy w (byteArraySig w)) :
    Except String CompiledMod :=
  match compileMod mod with
  | .error e => .error e
  | .ok cp =>
    match cp.prog.encodeChecked with
    | .error e => .error s!"encodeChecked failed: {reprStr e}"
    | .ok pp => .ok ⟨{ w, prog := Prog.mk pp, entryFn := cp.entryFn, layout := cp.layout }⟩

def extractRet (l : MemLayout) (bs₁ bs₂ bs₃ : ByteArray)
    (out : ByteArray × List UInt64) : ByteArrayRetTy :=
  let a₁ := l.addr1
  let a₂ := l.addr2 bs₁
  let a₃ := l.addr3 bs₁ bs₂
  (out.1.extract a₁ (a₁ + bs₁.size),
   out.1.extract a₂ (a₂ + bs₂.size),
   out.1.extract a₃ (a₃ + bs₃.size),
   (out.2.headD 0).toBitVec)

theorem extract_eq_of_loadBytes {mem : ByteArray} {m : Mem 64} {off n : Nat}
    {bs : ByteArray} (h2p64 : mem.size < 2 ^ 64) (href : MemRefines mem m)
    (hb : off + n ≤ mem.size) (hld : m.loadBytes (BitVec.ofNat 64 off) n = some bs.toList) :
    mem.extract off (off + n) = bs := by
  have hlen : bs.size = n := by
    have := Mem.loadBytes_length hld
    simpa [ByteArray.toList_eq_data_toList] using this
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    have hi : i < n := by simp at hi1; omega
    have hg := Mem.loadBytes_getElem hld i hi
    have haddr : (BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat = off + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hlt, heq⟩ := href _ _ hg
    change (mem.extract off (off + n))[i]'hi1 = bs.data[i]'hi2
    rw [ByteArray.getElem_extract]
    simpa [haddr, ByteArray.toList_eq_data_toList] using heq

theorem callWp_progWp {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hwp : CallWp mod bs₁ bs₂ bs₃ Q) :
    cm.impl.prog.Wp cm.impl.entryFn
      (cm.impl.layout.args3 bs₁ bs₂ bs₃)
      (cm.impl.layout.initMem3 bs₁ bs₂ bs₃)
      (UInt64.ofNat (cm.impl.layout.spInit3 bs₁ bs₂ bs₃))
      (fun out => Q (extractRet cm.impl.layout bs₁ bs₂ bs₃ out)) := by
  cases hc : compileMod mod with
  | error _ => simp [compile, hc] at hcomp
  | ok cp =>
    cases he : cp.prog.encodeChecked with
    | error _ => simp [compile, hc, he] at hcomp
    | ok pp =>
      simp only [compile, hc, he, Except.ok.injEq] at hcomp
      subst hcomp
      have ⟨hf, hfw⟩ : cp.layout.spInit3 bs₁ bs₂ bs₃ + 8 < USize.size ∧
          cp.layout.spInit3 bs₁ bs₂ bs₃ < 2 ^ w.bits := of_decide_eq_true hfits
      have hsz := initMem3_size cp.layout bs₁ bs₂ bs₃
      have h2p64 : cp.layout.spInit3 bs₁ bs₂ bs₃ < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by omega) USize.size_le
      obtain ⟨hfn, romem, m₀, hpwf, hlen, href, hdisj, hbwp⟩ :=
        callWp_boxedWp hwf hc hf hfw hwp
      have hspFit : (UInt64.ofNat (cp.layout.spInit3 bs₁ bs₂ bs₃)).toNat ≤
          (cp.layout.initMem3 bs₁ bs₂ bs₃).size := by
        rw [hsz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2p64]
        exact Nat.le_refl _
      obtain ⟨c0, hinit, hpwp⟩ := BoxedToPacked.fn_wp hfn hpwf (checkEncoded_of_encodeChecked he)
        hlen (by rw [BufFit, hsz]; exact hf) href hdisj hspFit hbwp
      refine ⟨c0, hinit, hpwp.mono (fun mem' rets ⟨m', hsz', href', _, bs₁', bs₂', bs₃',
        hl1, hl2, hl3, hq⟩ => ?_)⟩
      have hszM : mem'.size = cp.layout.spInit3 bs₁ bs₂ bs₃ := hsz'.trans hsz
      have hrefM := memRefines_union_right href'
      have ⟨hb1, hb2, hb3⟩ := layout_bounds cp.layout bs₁ bs₂ bs₃
      simp only [extractRet,
        extract_eq_of_loadBytes (by omega) hrefM (by omega) hl1,
        extract_eq_of_loadBytes (by omega) hrefM (by omega) hl2,
        extract_eq_of_loadBytes (by omega) hrefM (by omega) hl3]
      exact hq

public def CompiledMod.callInterpOfWp (cm : CompiledMod)
    {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod) (hcomp : compile mod = .ok cm)
    (bs₁ bs₂ bs₃ : ByteArray) (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    (h : ∃ Q, CallWp mod bs₁ bs₂ bs₃ Q) : ByteArrayRetTy :=
  let l := cm.impl.layout
  let out := cm.impl.prog.interpOfWp cm.impl.entryFn
    (l.args3 bs₁ bs₂ bs₃)
    (l.initMem3 bs₁ bs₂ bs₃)
    (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃))
    (Exists.elim h fun _ hQ => ⟨_, callWp_progWp hwf hcomp hfits hQ⟩)
  extractRet l bs₁ bs₂ bs₃ out

end Lean.Kernel.LAsm.ByteInterp
