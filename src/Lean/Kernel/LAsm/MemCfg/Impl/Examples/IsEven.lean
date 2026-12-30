module

import LAsm.TypesLemmas
import all LAsm.MemCfg.Impl.Interp
import all LAsm.MemCfg.Impl.Semantics
import all LAsm.MemCfg.Impl.SemanticsLemmas
import all LAsm.State
import all LAsm.Ops

open LAsm LAsm.MemCfg.Impl

local macro "step" : tactic =>
  `(tactic| (refine Body.Wp.letin_cps ?_;
             dsimp only [evalArgs, Arg.eval];
             first | apply Op.Wp.const | apply Op.Wp.shl | apply Op.Wp.eq))

variable (var : Var)

def isEvenSpec {aw : AddrWidth} {w : AluWidth} : FnWp aw [w] [.bool] := fun _ _ (x, ()) Q =>
  ∀ state r, (r = 1#1 ↔ x.toNat % 2 = 0) → Q state (r, ())

def isEvenBody {w : AluWidth} (x : var.val w) : Body var [.bool] :=
  .letin () (.const (t := w) 0) fun (c0, ()) =>
  .letin () (.const (t := w) (.ofNat _ (w.bits - 1))) fun (cHi, ()) =>
  .letin (.var x, .var cHi, ()) .shl fun (lsb, ()) =>
  .letin (.var lsb, .var c0, ()) .eq fun (even, ()) =>
  .ret (.var even, ())

theorem isEven_wp {aw : AddrWidth} {w : AluWidth} {env : Body.Env aw} {state : Body.State aw}
    (x : BitVec w.bits) Q (hQ : isEvenSpec env state (x, ()) Q) :
    Body.Wp (fun f => f) env state (isEvenBody (WpVar aw) x) (fun _ x => Q state x) := by
  unfold isEvenBody
  step; step; step; step
  apply Body.Wp.ret
  dsimp only [evalArgs, Arg.eval]
  apply hQ state
  have := w.bits_pos
  have := Nat.lt_two_pow_self (n := w.bits)
  have : x.getLsbD 0 = false → x <<< (w.bits - 1) = 0 := fun _ =>
    BitVec.eq_of_getLsbD_eq fun _ _ => by grind
  grind [BitVec.getLsbD, BitVec.ofBool]

#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W32) Body.State.empty
  (isEvenBody (Interp.InterpVar .W32) 7#32)
#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W32) Body.State.empty
  (isEvenBody (Interp.InterpVar .W32) 42#32)
#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W64) Body.State.empty
  (isEvenBody (Interp.InterpVar .W64) 7#64)
#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W64) Body.State.empty
  (isEvenBody (Interp.InterpVar .W64) 42#64)
