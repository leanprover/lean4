/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module

prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Prog
public import Lean.Kernel.LAsm.ByteInterp.ProgLemmas
public import Lean.Kernel.LAsm.ByteInterp.MemCfg
public import Lean.Kernel.LAsm.MemCfg.Impl.InterpLemmas
import all Lean.Kernel.LAsm.ByteInterp.MemCfgLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp.CompiledMod

open Lean.Kernel.LAsm.MemCfg.Impl

public theorem callInterpOfWp_sound {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    Q (cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits ⟨Q, hQ⟩) :=
  Lean.Kernel.LAsm.ByteInterp.callInterpOfWp_sound hwf hcomp hfits hQ

public theorem callInterpOfWp_eq_memCfg {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm) {bs₁ bs₂ bs₃ : ByteArray}
    (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) (pf₁ pf₂ : ∃ Q, CallWp mod bs₁ bs₂ bs₃ Q)
    (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    (halloc : Interp.Module.allocFits mod bs₁ bs₂ bs₃ = true) :
    cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits pf₁ =
      Interp.callInterpOfWp mod hwf bs₁ bs₂ bs₃ halloc pf₂  :=
  Lean.Kernel.LAsm.ByteInterp.callInterpOfWp_eq_memCfg hwf hcomp hfits halloc h

end Lean.Kernel.LAsm.ByteInterp.CompiledMod
