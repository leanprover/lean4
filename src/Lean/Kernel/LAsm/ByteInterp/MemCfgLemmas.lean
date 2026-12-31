module

import LAsm.MemCfg.Impl.InterpLemmas
import all LAsm.ByteInterp.MemCfg
import LAsm.ByteInterp.ProgLemmas

namespace LAsm.ByteInterp

open LAsm.MemCfg.Impl

theorem callInterpOfWp_sound {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    {Q : ByteArrayRetTy → Prop} (hQ : CallWp mod bs₁ bs₂ bs₃ Q) :
    Q (cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits ⟨Q, hQ⟩) := by
  unfold CompiledMod.callInterpOfWp
  exact Prog.interpOfWp_sound (callWp_progWp hwf hcomp hfits hQ)

theorem callInterpOfWp_eq_memCfg {w : AddrWidth} {mod : PModuleTy w (byteArraySig w)}
    (hwf : Module.Wf mod)
    {cm : CompiledMod} (hcomp : compile mod = .ok cm)
    {bs₁ bs₂ bs₃ : ByteArray} (hfits : cm.memFits bs₁ bs₂ bs₃ = true)
    (halloc : Interp.Module.allocFits mod bs₁ bs₂ bs₃ = true)
    (h : ∃ y, CallWp mod bs₁ bs₂ bs₃ (Eq y)) :
    cm.callInterpOfWp hwf hcomp bs₁ bs₂ bs₃ hfits (h.elim fun y hy => ⟨Eq y, hy⟩) =
      Interp.callInterpOfWp mod hwf bs₁ bs₂ bs₃ halloc (h.elim fun y hy => ⟨Eq y, hy⟩) :=
  let ⟨y, hy⟩ := h
  (callInterpOfWp_sound hwf hcomp hfits hy).symm.trans
    (Interp.callInterp_sound (Eq y) mod hwf bs₁ bs₂ bs₃ halloc ⟨y, hy⟩ hy)

end LAsm.ByteInterp
