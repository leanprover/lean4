/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
import Lean.Kernel.LAsm.ByteInterp.Packed

open Lean.Kernel.LAsm

namespace Lean.Kernel.LAsm.ByteInterp

def ProgImpl : Type := Packed.Prog

public structure Prog : Type where
  private mk ::
  private impl : ProgImpl

public def Prog.Wp (prog : Prog) (fnIdx : Nat) (args : List UInt64)
    (mem : ByteArray) (sp : UInt64) (Q : ByteArray × List UInt64 → Prop) : Prop :=
  ∃ c0, Packed.State.init prog.impl fnIdx args mem sp = some c0 ∧
    Packed.Wp prog.impl c0 (fun mem' rets => Q (mem', rets))

public def Prog.interpOfWp (prog : Prog) (fnIdx : Nat) (args : List UInt64)
    (mem : ByteArray) (sp : UInt64) (h : ∃ Q, prog.Wp fnIdx args mem sp Q) :
    ByteArray × List UInt64 :=
  match hm : Packed.State.init prog.impl fnIdx args mem sp with
  | none =>
    False.elim (by obtain ⟨_, _, hc, _⟩ := h; rw [hm] at hc; cases hc)
  | some c0 =>
    Packed.interpOfWp prog.impl c0 (Q := fun _ _ => True) (by
      obtain ⟨_, _, hc, hp⟩ := h
      rw [hm] at hc
      cases hc
      exact hp.mono (fun _ _ _ => trivial))

end Lean.Kernel.LAsm.ByteInterp
