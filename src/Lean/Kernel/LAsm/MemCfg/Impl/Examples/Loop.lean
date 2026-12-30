module

import all LAsm.MemCfg.Impl.Semantics
import all LAsm.MemCfg.Impl.SemanticsLemmas
import all LAsm.MemCfg.Impl.Interp
import all LAsm.State
import all LAsm.Ops

open LAsm LAsm.MemCfg.Impl

local macro "step" : tactic =>
  `(tactic| (refine Body.Wp.letin_cps ?_;
             dsimp only [evalArgs, Arg.eval];
             first | apply Op.Wp.const | apply Op.Wp.eq | apply Op.Wp.add))

variable (var : Var)

def loopIdentSpec {aw : AddrWidth} {w : AluWidth} : FnWp aw [w] [w] := fun _ state (x, ()) Q =>
  ∀ r, (r = x) → Q state (r, ())

/-
L_c (i):
  if i = x
    then goto L_b i
    else
      let i2 = i + 1
      goto L_c i2
L_b (y):
  ret y
-/
def loopIdentBody {w : AluWidth} (x : var.val w) : Body var [w] :=
  .letin () (.const (t := w) 0) fun (c0, ()) =>
  .letin () (.const (t := w) 1) fun (c1, ()) =>
  @Body.loop var [w] [w] [w]
    (.var c0, ())
    (fun l_c l_b (i, ()) =>
      .letin (.var i, .var x, ()) .eq fun (eqy, ()) =>
      .ite (.var eqy)
        (@Body.goto var [w] [w] (.var i, ()) l_b)
        (.letin (.var i, .var c1, ()) .add fun (i2, ()) =>
          @Body.goto var [w] [w] (.var i2, ()) l_c))
    (fun (i, ()) =>
      .ret (.var i, ()))

theorem loop_ident_wp {aw : AddrWidth} {w : AluWidth} {env : Body.Env aw} {state : Body.State aw}
    (x : BitVec w.bits) (Q : BitVec w.bits → Prop)
    (hQ : loopIdentSpec env state (x, ()) (fun _ (x, ()) => Q x)) :
    Body.Wp (fun f => f) env state (loopIdentBody (WpVar aw) x) (fun _ (x, ()) => Q x) := by
  unfold loopIdentBody
  step; step
  let I : Nat → Pre aw [w] := fun n state' (i, ()) =>
    state' = state ∧ i.toNat ≤ x.toNat ∧ x.toNat - i.toNat = n
  let P_b : Pre aw [w] := fun state' (i, ()) =>
    state' = state ∧ i = x
  refine Body.Wp.loop_measure I P_b (n := x.toNat)
    (by dsimp only [I, evalArgs, Arg.eval]; grind) ?_ ?_
  · intro n state' ⟨i, ⟨⟩⟩ hI
    step
    apply Body.Wp.ite <;> dsimp only [Arg.eval] <;> intro h
    · exact Body.Wp.goto (by dsimp only [P_b, evalArgs, Arg.eval]; grind)
    · step
      apply Body.Wp.goto
      exact ⟨x.toNat - (i + 1).toNat,
        by dsimp only [I, evalArgs, Arg.eval]; grind [BitVec.toNat_eq]⟩
  · intro state' ⟨i, ⟨⟩⟩ hP
    exact Body.Wp.ret (by dsimp only [P_b, evalArgs, Arg.eval] at hP ⊢; grind [loopIdentSpec])

#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W32) Body.State.empty
  (loopIdentBody (Interp.InterpVar .W32) 7#32)
#reduce Interp.Body.interp 999 Body.Env.empty (Interp.stackTop .W64) Body.State.empty
  (loopIdentBody (Interp.InterpVar .W64) 42#64)
