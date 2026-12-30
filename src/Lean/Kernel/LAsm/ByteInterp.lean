module

public import LAsm.ByteInterp.MemCfg
import LAsm.ByteInterp.ProgLemmas
import all LAsm.ByteInterp.MemCfg

namespace LAsm.ByteInterp.CompiledMod

open LAsm (PModule TopCallWp byteArrayFnSig ByteArrayRetTy)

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

end LAsm.ByteInterp.CompiledMod
