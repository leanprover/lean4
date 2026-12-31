/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.MemCfg
import Lean.Kernel.LAsm.ByteInterp.ProgLemmas
import all Lean.Kernel.LAsm.ByteInterp.MemCfg

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp.CompiledMod

open Lean.Kernel.LAsm (PModule CallWp TopCallWp byteArrayFnSig ByteArrayRetTy)

public theorem topCallInterpOfWp_sound {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits idx bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hQ : TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) :
    Q (cm.topCallInterpOfWp hwf hcomp idx hi bs₁ bs₂ bs₃ hfits ⟨Q, hQ⟩) := by
  unfold CompiledMod.topCallInterpOfWp
  exact Prog.interpOfWp_sound (topCallWp_progWp hwf hcomp idx hi hfits hQ)

public theorem topCallInterpOfWp_eq_of_wp {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits idx bs₁ bs₂ bs₃ = true)
    {y : ByteArrayRetTy} (hy : TopCallWp mod idx hi bs₁ bs₂ bs₃ (Eq y))
    (pf : ∃ Q, TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) :
    cm.topCallInterpOfWp hwf hcomp idx hi bs₁ bs₂ bs₃ hfits pf = y :=
  (topCallInterpOfWp_sound hwf hcomp idx hi hfits hy).symm

public theorem evalOfWp_sound {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length)
    {xs : vars Ty.Interp sig[idx].1} (hfits : cm.memFitsCall idx = true)
    {Q : vars Ty.Interp sig[idx].2 → Prop} (hQ : CallWp mod idx xs Q) :
    Q (cm.evalOfWp hwf hcomp idx xs hfits ⟨Q, hQ⟩) := by
  unfold CompiledMod.evalOfWp
  exact Prog.interpOfWp_sound (callWp_progWp hwf hcomp idx hfits hQ)

public theorem evalOfWp_eq_of_wp {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) {cm : CompiledMod sig} (hcomp : compile mod = .ok cm)
    (idx : Fin sig.length)
    {xs : vars Ty.Interp sig[idx].1} (hfits : cm.memFitsCall idx = true)
    {y : vars Ty.Interp sig[idx].2} (hy : CallWp mod idx xs (Eq y))
    (pf : ∃ Q, CallWp mod idx xs Q) :
    cm.evalOfWp hwf hcomp idx xs hfits pf = y :=
  (evalOfWp_sound hwf hcomp idx hfits hy).symm

end Lean.Kernel.LAsm.ByteInterp.CompiledMod

namespace Lean.Kernel.LAsm.ByteInterp.CompiledMod1

open Lean.Kernel.LAsm (PModule CallWp)

public theorem eval1OfWp_sound {w : AddrWidth} {as rs : List Ty} {mod : PModule w [(as, rs)]}
    (hwf : mod.Wf) {cm : CompiledMod1 as rs} (hcomp : compile1 mod = .ok cm)
    {xs : vars Ty.Interp as} (hfits : cm.memFits1 = true)
    {Q : vars Ty.Interp rs → Prop} (hQ : CallWp mod 0 xs Q) :
    Q (cm.eval1OfWp hwf hcomp xs hfits ⟨Q, hQ⟩) :=
  CompiledMod.evalOfWp_sound hwf hcomp 0 hfits hQ

public theorem eval1OfWp_eq_of_wp {w : AddrWidth} {as rs : List Ty} {mod : PModule w [(as, rs)]}
    (hwf : mod.Wf) {cm : CompiledMod1 as rs} (hcomp : compile1 mod = .ok cm)
    {xs : vars Ty.Interp as} (hfits : cm.memFits1 = true)
    {y : vars Ty.Interp rs} (hy : CallWp mod 0 xs (Eq y))
    (pf : ∃ Q, CallWp mod 0 xs Q) :
    cm.eval1OfWp hwf hcomp xs hfits pf = y :=
  (eval1OfWp_sound hwf hcomp hfits hy).symm

end Lean.Kernel.LAsm.ByteInterp.CompiledMod1

namespace Lean.Kernel.LAsm.ByteInterp

open Lean.Kernel.LAsm (PModule CallWp TopCallWp byteArrayFnSig ByteArrayRetTy)

public theorem evalOfWp?_sound {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) (idx : Fin sig.length) {xs : vars Ty.Interp sig[idx].1}
    {Q : vars Ty.Interp sig[idx].2 → Prop} (hQ : CallWp mod idx xs Q)
    {r : vars Ty.Interp sig[idx].2} (hr : evalOfWp? mod hwf idx xs ⟨Q, hQ⟩ = some r) :
    Q r := by
  unfold evalOfWp? at hr
  split at hr
  · cases hr
  · split at hr
    · cases Option.some.inj hr; exact CompiledMod.evalOfWp_sound hwf ‹_› idx ‹_› hQ
    · cases hr

public theorem eval1OfWp?_sound {w : AddrWidth} {as rs : List Ty} {mod : PModule w [(as, rs)]}
    (hwf : mod.Wf) {xs : vars Ty.Interp as} {Q : vars Ty.Interp rs → Prop}
    (hQ : CallWp mod 0 xs Q) {r : vars Ty.Interp rs}
    (hr : eval1OfWp? mod hwf xs ⟨Q, hQ⟩ = some r) : Q r :=
  evalOfWp?_sound hwf 0 hQ hr

public theorem topCallInterpOfWp?_sound {w : AddrWidth} {sig : List FnTy} {mod : PModule w sig}
    (hwf : mod.Wf) (idx : Fin sig.length) (hi : sig[idx] = byteArrayFnSig w)
    {bs₁ bs₂ bs₃ : ByteArray} {Q : ByteArrayRetTy → Prop}
    (hQ : TopCallWp mod idx hi bs₁ bs₂ bs₃ Q) {r : ByteArrayRetTy}
    (hr : topCallInterpOfWp? mod hwf idx hi bs₁ bs₂ bs₃ ⟨Q, hQ⟩ = some r) : Q r := by
  unfold topCallInterpOfWp? at hr
  split at hr
  · cases hr
  · split at hr
    · cases Option.some.inj hr; exact CompiledMod.topCallInterpOfWp_sound hwf ‹_› idx hi ‹_› hQ
    · cases hr

end Lean.Kernel.LAsm.ByteInterp
