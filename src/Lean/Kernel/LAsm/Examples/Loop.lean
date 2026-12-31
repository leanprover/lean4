/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm
import Lean.Kernel.LAsm.SemanticsLemmas
import Lean.Kernel.LAsm.ByteInterp
meta import Lean.Kernel.LAsm
meta import Lean.Kernel.LAsm.ByteInterp

/-!
# Public-API Loop Identity (`Loop`)

Demonstrates verifying an `AluWidth`- and `AddrWidth`-polymorphic loop-identity module
(`loopIdentMod`) over the public `LAsm` interface: proves `PFnDef.Wf`/`PModule.Wf` via
`by lasm_wf`, proves `FnDef.Wp` via `Body.Wp.loop_nat`, and verifies `CallWp` with live
`ByteInterp` checks.
-/

namespace Lean.Kernel.LAsm.Examples.Loop

open Lean.Kernel.LAsm

local macro "step" : tactic =>
  `(tactic| (refine Body.Wp.letin ?_;
             simp only [evalArgs, Arg.eval_var];
             first | apply Op.Wp.const | apply Op.Wp.eq | apply Op.Wp.add))

public section

/-- Count `i` up from `0` until `i = x`, returning `x`. -/
def loopIdentFn (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    PFnDef aw [w] [w] := fun _var =>
  .body fun (x, ()) =>
  .letin () (.const (t := w) 0) fun (c0, ()) =>
  .letin () (.const (t := w) 1) fun (c1, ()) =>
  Body.loop (t_c := [w]) (t_b := [w]) (.var c0, ())
    (fun lc lb (i, ()) =>
      .letin (.var i, .var x, ()) .eq fun (eqx, ()) =>
      .ite (.var eqx)
        (Body.goto (.var i, ()) lb)
        (.letin (.var i, .var c1, ()) .add fun (i2, ()) =>
          Body.goto (.var i2, ()) lc))
    (fun (i, ()) => .ret (.var i, ()))

def loopIdentMod (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    PModule aw [([w], [w])] := fun var =>
  Module.letfn (loopIdentFn aw w var) fun f =>
  Module.ret (f, ())

theorem loopIdentFn_wf (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    (loopIdentFn aw w).Wf := by
  lasm_wf

theorem loopIdentMod_wf (aw : AddrWidth := .W64) (w : AluWidth := .W64) :
    (loopIdentMod aw w).Wf := by
  lasm_wf

theorem loopIdentFn_wp {aw : AddrWidth} {w : AluWidth} {env : Body.Env aw} {state : Body.State aw}
    (x : BitVec w.bits) (Q : Post aw [w]) (hQ : Q state (x, ())) :
    FnDef.Wp env state (loopIdentFn aw w (Var.sem aw)) (x, ()) Q := by
  have _ : 1 < 2 ^ w.bits := Nat.one_lt_two_pow (Nat.ne_of_gt w.bits_pos)
  unfold loopIdentFn; apply FnDef.Wp.body; step; step
  let P_c : Nat → Pre aw [w] := fun n s' (i, ()) =>
    s' = state ∧ i.toNat ≤ x.toNat ∧ x.toNat - i.toNat = n
  let P_b : Pre aw [w] := fun s' (i, ()) => s' = state ∧ i = x
  refine Body.Wp.loop_nat P_c P_b x.toNat
    (by simp only [P_c, evalArgs, Arg.eval_var]; grind) ?_ ?_
  · intro n s' (i, ()) hI
    step
    apply Body.Wp.ite_ofBool <;> intro h
    · exact Body.Wp.goto (by simp only [P_b, evalArgs, Arg.eval_var]; grind)
    · step
      exact Body.Wp.goto ⟨x.toNat - (i + 1).toNat,
        by simp only [P_c, evalArgs, Arg.eval_var] at hI ⊢; grind [BitVec.toNat_eq]⟩
  · intro s' (i, ()) hP
    exact Body.Wp.ret (by simp only [P_b, evalArgs, Arg.eval_var] at hP ⊢; grind)

theorem loopIdent_callWp (aw : AddrWidth := .W64) (w : AluWidth := .W64) (x : BitVec w.bits) :
    CallWp (loopIdentMod aw w) 0 (x, ()) (Eq (x, ())) := by
  apply Module.Wp.letfn; intro ms' f _ _ hf; apply Module.Wp.ret
  apply hf _ _ _ _ (Body.Env.Sub.refl _)
  exact loopIdentFn_wp x _ (Post.ret.intro rfl)

end

def runLoopIdent (aw : AddrWidth) (w : AluWidth) (x : BitVec w.bits) :
    Option (BitVec w.bits) :=
  (ByteInterp.eval1OfWp? (loopIdentMod aw w) (loopIdentMod_wf aw w) (x, ())
    ⟨_, loopIdent_callWp aw w x⟩).map Prod.fst

#guard runLoopIdent .W32 .W32 7#32 == some 7#32
#guard runLoopIdent .W64 .W32 13#32 == some 13#32
#guard runLoopIdent .W64 .W64 42#64 == some 42#64

end Lean.Kernel.LAsm.Examples.Loop
