module

public import LAsm.ByteInterp.Prog
public import LAsm.ByteInterp.ProgLemmas
public import LAsm.ByteInterp.MemCfg
public import LAsm.MemCfg.Impl.InterpLemmas
import all LAsm.ByteInterp.MemCfgLemmas

namespace LAsm.ByteInterp.CompiledMod

open LAsm.MemCfg.Impl

public theorem callInterpOfWp_sound {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    Q (cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits ⟨Q, hQ⟩) :=
  LAsm.ByteInterp.callInterpOfWp_sound hwf hcomp hfits hQ

public theorem callInterpOfWp_eq_memCfg {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm) {bs₁ bs₂ bs₃ : ByteArray}
    (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) (pf₁ pf₂ : ∃ Q, CallWp mod bs₁ bs₂ bs₃ Q)
    (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    (halloc : Interp.Module.allocFits mod bs₁ bs₂ bs₃ = true) :
    cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits pf₁ =
      Interp.callInterpOfWp mod hwf bs₁ bs₂ bs₃ halloc pf₂  :=
  LAsm.ByteInterp.callInterpOfWp_eq_memCfg hwf hcomp hfits halloc h

end LAsm.ByteInterp.CompiledMod
