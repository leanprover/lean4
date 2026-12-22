module

public import LAsm.MemCfg.Impl.Semantics
public import LAsm.MemCfg.Impl.SemanticsLemmas
public import LAsm.MemCfg.Impl.Interp

open LAsm LAsm.Impl LAsm.MemCfg.Impl

local macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [evalArgs, Arg.eval, Op.Wp]))
local notation "W" => (AluWidth.W64 : Ty)

variable (var : Var)

def isEvenSpec : FnWp [W] [.bool] := fun _ _ (x, ()) Q =>
  ∀ state r, (r = 1#1 ↔ x.toNat % 2 = 0) → Q state (r, ())

def isEvenBody (x : var.val W) : Body var [.bool] :=
  .letin () (.const (t := W) 0) fun (c0, ()) =>
  .letin () (.const (t := W) 63) fun (c63, ()) =>
  .letin (.var x, .var c63, ()) .shl fun (lsb, ()) =>
  .letin (.var lsb, .var c0, ()) .eq fun (even, ()) =>
  .ret (.var even, ())

theorem isEven_wp {env state} x Q (hQ : isEvenSpec env state (x, ()) Q) :
    Body.Wp env state (isEvenBody WpVar x) (fun _ x => Q state x) := by
  unfold isEvenBody
  step
  step
  step
  step
  apply Body.Wp.ret
  dsimp only [evalArgs, Arg.eval]
  apply hQ state
  have h63 : (63 : BitVec 64).toNat % AluWidth.W64.bits = 63 := by grind
  by_cases h : x <<< 63 = (0 : BitVec 64) <;> grind

#reduce Interp.Body.interp 999 ⟨∅⟩ Interp.stackTop ⟨∅⟩ (isEvenBody Interp.InterpVar (.ofNat _ 7))
#reduce Interp.Body.interp 999 ⟨∅⟩ Interp.stackTop ⟨∅⟩ (isEvenBody Interp.InterpVar (.ofNat _ 42))
