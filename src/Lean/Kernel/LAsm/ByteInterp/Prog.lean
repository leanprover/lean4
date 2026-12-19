module

import LAsm.ByteInterp.Packed

namespace LAsm.ByteInterp

private def ProgImpl : Type := Packed.Prog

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

end LAsm.ByteInterp
