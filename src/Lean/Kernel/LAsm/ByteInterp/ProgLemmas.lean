/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ByteInterp.Prog
import all Lean.Kernel.LAsm.ByteInterp.Prog
import Lean.Kernel.LAsm.ByteInterp.PackedLemmas

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp.Prog

public theorem Wp.mono {prog : Prog} {fnIdx : Nat} {args : List UInt64} {mem : ByteArray}
    {sp : UInt64} {Q₁ Q₂ : ByteArray × List UInt64 → Prop}
    (h : prog.Wp fnIdx args mem sp Q₁) (hQ : ∀ out, Q₁ out → Q₂ out) :
    prog.Wp fnIdx args mem sp Q₂ :=
  let ⟨c0, hinit, hp⟩ := h
  ⟨c0, hinit, hp.mono (fun mem' rets hq => hQ (mem', rets) hq)⟩

public theorem interpOfWp_sound {prog : Prog} {fnIdx : Nat} {args : List UInt64}
    {mem : ByteArray} {sp : UInt64} {Q : ByteArray × List UInt64 → Prop}
    (hQ : prog.Wp fnIdx args mem sp Q) :
    Q (prog.interpOfWp fnIdx args mem sp ⟨Q, hQ⟩) := by
  obtain ⟨c0, hinit, hp⟩ := hQ
  unfold interpOfWp
  split
  · next hm => rw [hinit] at hm; cases hm
  · next c0' hm =>
    cases Option.some.inj (hm.symm.trans hinit)
    rw [Packed.interpOfWp_irrel _ hp]
    exact Packed.interpOfWp_sound prog.impl c0 hp

end Lean.Kernel.LAsm.ByteInterp.Prog
