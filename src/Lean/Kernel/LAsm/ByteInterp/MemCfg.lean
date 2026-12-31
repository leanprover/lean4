/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Wf
public import Lean.Kernel.LAsm.Semantics
import all Lean.Kernel.LAsm.Syntax
import all Lean.Kernel.LAsm.Wf
import all Lean.Kernel.LAsm.Semantics
import all Lean.Kernel.LAsm.ByteInterp.Prog
import Lean.Kernel.LAsm.ByteInterp.Encode
import Lean.Kernel.LAsm.ByteInterp.OpEmit
import all Lean.Kernel.LAsm.ByteInterp.MemCfgToBoxed
import Lean.Kernel.LAsm.ByteInterp.BoxedToPacked
import Lean.Kernel.LAsm.MemLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp

open Lean.Kernel.LAsm (PModule CallWp TopCallWp byteArrayFnSig ByteArrayRetTy fns)

structure CompiledModData (sig : List FnTy) where
  w       : AddrWidth
  prog    : Prog
  exports : fns CompileFn sig
  roBytes : ByteArray
  rwBytes : ByteArray

def CompiledModData.exportFn {sig : List FnTy}
    (d : CompiledModData sig) (idx : Fin sig.length) : CompileFn sig[idx].1 sig[idx].2 :=
  fns.get d.exports idx

def CompiledModData.layout {sig : List FnTy}
    (d : CompiledModData sig) (idx : Fin sig.length) : MemLayout :=
  { roBytes := d.roBytes, rwBytes := d.rwBytes,
    entryMaxStack := (fns.get d.exports idx).maxStack }

public structure CompiledMod (sig : List FnTy) : Type where
  private mk ::
  private impl : CompiledModData sig

@[expose] public section

abbrev CompiledMod1 (as rs : List Ty) : Type := CompiledMod [(as, rs)]

end

public def compile {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig) :
    Except String (CompiledMod sig) :=
  match compileModule (fun var => (mod var).impl) with
  | .error e => .error e
  | .ok cp =>
    match cp.prog.encodeChecked with
    | .error e => .error s!"encodeChecked failed: {reprStr e}"
    | .ok pp =>
      .ok ⟨{ w, prog := Prog.mk pp, exports := cp.exports,
             roBytes := cp.roBytes, rwBytes := cp.rwBytes }⟩

@[expose] public def compile1 {w : AddrWidth} {as rs : List Ty} (mod : PModule w [(as, rs)]) :
    Except String (CompiledMod1 as rs) :=
  compile mod

public def CompiledMod.memFits {sig : List FnTy} (cm : CompiledMod sig)
    (idx : Fin sig.length) (bs₁ bs₂ bs₃ : ByteArray) : Bool :=
  let sp := (cm.impl.layout idx).spInit3 bs₁ bs₂ bs₃
  decide (sp + 8 < USize.size ∧ sp < 2 ^ cm.impl.w.bits)

public def CompiledMod.memFitsCall {sig : List FnTy} (cm : CompiledMod sig)
    (idx : Fin sig.length) : Bool :=
  let sp := (cm.impl.layout idx).spInit1
  decide (sp + 8 < USize.size ∧ sp < 2 ^ cm.impl.w.bits)

@[expose] public def CompiledMod1.memFits1 {as rs : List Ty} (cm : CompiledMod1 as rs) : Bool :=
  cm.memFitsCall 0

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
    simpa only [ByteArray.toList_eq_data_toList, Array.length_toList, ByteArray.size_data]
      using this
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hi : i < n := by simp only [ByteArray.size_data, ByteArray.size_extract] at hi1; omega
    have hg := Mem.loadBytes_getElem hld i hi
    have haddr : (BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat = off + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hlt, heq⟩ := href _ _ hg
    change (mem.extract off (off + n))[i]'hi1 = bs.data[i]'hi2
    rw [ByteArray.getElem_extract]
    simpa only [haddr, ByteArray.toList_eq_data_toList, Array.getElem_toList] using heq

theorem boxedToPackedWp {P : Boxed.Prog} {pp : Packed.Prog} {fnIdx : Nat}
    {args : List UInt64} {mem : ByteArray} {spInit : Nat} {spLo : UInt64}
    {romem m₀ : Mem 64} {Q_b : Mem 64 → List UInt64 → Prop} {Q : ByteArray × List UInt64 → Prop}
    (hfn : fnIdx < P.fns.size) (hpwf : P.Wf) (he : P.encodeChecked = .ok pp)
    (hlen : args.length = (P.fns[fnIdx]'hfn).arity.toNat)
    (hsz : mem.size = spInit) (hf : spInit + 8 < USize.size)
    (href : MemRefines mem (romem.union m₀)) (hdisj : romem.inter m₀ = ∅)
    (hbwp : Boxed.Wp P (Boxed.State.init (P.fns[fnIdx]'hfn) args romem m₀
      (UInt64.ofNat spInit) spLo) Q_b)
    (hpost : ∀ mem' rets m', mem'.size = spInit → MemRefines mem' (romem.union m') →
      romem.inter m' = ∅ → Q_b m' rets → Q (mem', rets)) :
    (Prog.mk pp).Wp fnIdx args mem (UInt64.ofNat spInit) Q := by
  have h2p64 : spInit < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega) USize.size_le
  have hspFit : (UInt64.ofNat spInit).toNat ≤ mem.size := by
    rw [hsz, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2p64]; exact Nat.le_refl _
  obtain ⟨c0, hinit, hpwp⟩ := BoxedToPacked.fn_wp hfn hpwf (checkEncoded_of_encodeChecked he)
    hlen (by rw [BufFit, hsz]; exact hf) href hdisj hspFit hbwp
  exact ⟨c0, hinit, hpwp.mono fun mem' rets ⟨m', hsz', href', hdisj', hq⟩ =>
    hpost mem' rets m' (hsz'.trans hsz) href' hdisj' hq⟩

theorem compile_eq_ok {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    {cm : CompiledMod sig} (hcomp : compile mod = .ok cm) :
    ∃ cp pp, compileModule (fun var => (mod var).impl) = .ok cp ∧
      cp.prog.encodeChecked = .ok pp ∧
      cm = ⟨{ w, prog := Prog.mk pp, exports := cp.exports,
              roBytes := cp.roBytes, rwBytes := cp.rwBytes }⟩ := by
  cases hc : compileModule (fun var => (mod var).impl) with
  | error _ => simp only [compile, hc] at hcomp; cases hcomp
  | ok cp =>
    cases he : cp.prog.encodeChecked with
    | error _ => simp only [compile, hc, he] at hcomp; cases hcomp
    | ok pp =>
      simp only [compile, hc, he, Except.ok.injEq] at hcomp
      exact ⟨cp, pp, rfl, he, hcomp.symm⟩

theorem topCallWp_progWp {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits idx bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hwp : TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) :
    let l := cm.impl.layout idx
    cm.impl.prog.Wp (cm.impl.exportFn idx).idx
      (l.args3 bs₁ bs₂ bs₃)
      (l.initMem3 bs₁ bs₂ bs₃)
      (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃))
      (fun out => Q (extractRet l bs₁ bs₂ bs₃ out)) := by
  obtain ⟨cp, pp, hc, he, rfl⟩ := compile_eq_ok hcomp
  have ⟨hf, hfw⟩ : (cp.layout idx).spInit3 bs₁ bs₂ bs₃ + 8 < USize.size ∧
      (cp.layout idx).spInit3 bs₁ bs₂ bs₃ < 2 ^ w.bits := of_decide_eq_true hfits
  have h2p64 : (cp.layout idx).spInit3 bs₁ bs₂ bs₃ < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) USize.size_le
  obtain ⟨hfn, romem, m₀, hpwf, hlen, href, hdisj, hbwp⟩ :=
    topCallWp_boxedWp Lean.Kernel.LAsm.Fn.runRaw hwf hc idx hi hf hfw hwp
  refine boxedToPackedWp (spInit := (cp.layout idx).spInit3 bs₁ bs₂ bs₃)
    hfn hpwf he hlen (initMem3_size (cp.layout idx) bs₁ bs₂ bs₃) hf href hdisj hbwp
    fun mem' rets m' hszM href' _ ⟨bs₁', bs₂', bs₃', hl1, hl2, hl3, hq⟩ => ?_
  have hrefM := memRefines_union_right href'
  have ⟨hb1, hb2, hb3⟩ := layout_bounds (cp.layout idx) bs₁ bs₂ bs₃
  change Q (extractRet (cp.layout idx) bs₁ bs₂ bs₃ (mem', rets))
  simp only [extractRet,
    extract_eq_of_loadBytes (by omega) hrefM (by omega) hl1,
    extract_eq_of_loadBytes (by omega) hrefM (by omega) hl2,
    extract_eq_of_loadBytes (by omega) hrefM (by omega) hl3]
  exact hq

public def CompiledMod.topCallInterpOfWp {w : AddrWidth} {sig : List FnTy} (cm : CompiledMod sig)
    {mod : PModule w sig} (hwf : mod.Wf) (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) (hfits : cm.memFits idx bs₁ bs₂ bs₃ = true)
    (h : ∃ Q, TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) : ByteArrayRetTy :=
  let l := cm.impl.layout idx
  let out := cm.impl.prog.interpOfWp (cm.impl.exportFn idx).idx
    (l.args3 bs₁ bs₂ bs₃)
    (l.initMem3 bs₁ bs₂ bs₃)
    (UInt64.ofNat (l.spInit3 bs₁ bs₂ bs₃))
    (Exists.elim h fun _ hQ => ⟨_, topCallWp_progWp hwf hcomp idx hi hfits hQ⟩)
  extractRet l bs₁ bs₂ bs₃ out

theorem callWp_progWp {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) {xs : vars Ty.Interp sig[idx].1}
    (hfits : cm.memFitsCall idx = true) {Q : vars Ty.Interp sig[idx].2 → Prop}
    (hwp : CallWp mod idx xs Q) :
    let l := cm.impl.layout idx
    cm.impl.prog.Wp (cm.impl.exportFn idx).idx
      (encVars xs)
      l.initMem1
      (UInt64.ofNat l.spInit1)
      (fun out => Q (decVars sig[idx].2 out.2)) := by
  obtain ⟨cp, pp, hc, he, rfl⟩ := compile_eq_ok hcomp
  let l := cp.layout idx
  have ⟨hf, hfw⟩ : l.spInit1 + 8 < USize.size ∧ l.spInit1 < 2 ^ w.bits :=
    of_decide_eq_true hfits
  obtain ⟨hfn, romem, m₀, hpwf, hlen, href, hdisj, hbwp⟩ :=
    callWp_boxedWp Lean.Kernel.LAsm.Fn.runRaw hwf hc idx hf hfw hwp
  exact boxedToPackedWp hfn hpwf he hlen (initMem1_size l) hf href hdisj hbwp
    fun _ _ _ _ _ _ hq => hq

public def CompiledMod.evalOfWp {w : AddrWidth} {sig : List FnTy} (cm : CompiledMod sig)
    {mod : PModule w sig} (hwf : mod.Wf) (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (hfits : cm.memFitsCall idx = true)
    (h : ∃ Q, CallWp mod idx xs Q) : vars Ty.Interp sig[idx].2 :=
  let l := cm.impl.layout idx
  let out := cm.impl.prog.interpOfWp (cm.impl.exportFn idx).idx
    (encVars xs)
    l.initMem1
    (UInt64.ofNat l.spInit1)
    (Exists.elim h fun _ hQ => ⟨_, callWp_progWp hwf hcomp idx hfits hQ⟩)
  decVars sig[idx].2 out.2

@[expose] public def CompiledMod1.eval1OfWp {w : AddrWidth} {as rs : List Ty}
    (cm : CompiledMod1 as rs) {mod : PModule w [(as, rs)]} (hwf : mod.Wf)
    (hcomp : compile1 mod = .ok cm) (xs : vars Ty.Interp as) (hfits : cm.memFits1 = true)
    (h : ∃ Q, CallWp mod 0 xs Q) : vars Ty.Interp rs :=
  cm.evalOfWp hwf hcomp 0 xs hfits h

public def evalOfWp? {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig) (hwf : mod.Wf)
    (idx : Fin sig.length) (xs : vars Ty.Interp sig[idx].1)
    (h : ∃ Q, CallWp mod idx xs Q) : Option (vars Ty.Interp sig[idx].2) :=
  match hcomp : compile mod with
  | .error _ => none
  | .ok cm =>
    if hfit : cm.memFitsCall idx = true then
      some (cm.evalOfWp hwf hcomp idx xs hfit h)
    else none

@[expose] public def eval1OfWp? {w : AddrWidth} {as rs : List Ty} (mod : PModule w [(as, rs)])
    (hwf : mod.Wf) (xs : vars Ty.Interp as)
    (h : ∃ Q, CallWp mod 0 xs Q) : Option (vars Ty.Interp rs) :=
  evalOfWp? mod hwf 0 xs h

public def topCallInterpOfWp? {w : AddrWidth} {sig : List FnTy} (mod : PModule w sig)
    (hwf : mod.Wf) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    (bs₁ bs₂ bs₃ : ByteArray) (h : ∃ Q, TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) :
    Option ByteArrayRetTy :=
  match hcomp : compile mod with
  | .error _ => none
  | .ok cm =>
    if hfit : cm.memFits idx bs₁ bs₂ bs₃ = true then
      some (cm.topCallInterpOfWp hwf hcomp idx hi bs₁ bs₂ bs₃ hfit h)
    else none

end Lean.Kernel.LAsm.ByteInterp
