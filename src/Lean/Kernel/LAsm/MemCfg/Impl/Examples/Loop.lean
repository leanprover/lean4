module

public import LAsm.MemCfg.Impl.Semantics
public import LAsm.MemCfg.Impl.SemanticsLemmas
public import LAsm.MemCfg.Impl.Interp

open LAsm LAsm.Impl LAsm.MemCfg.Impl

local macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [evalArgs, Arg.eval, Op.Wp]))
local notation "W" => (AluWidth.W64 : Ty)

variable (var : Var)

def loopIdentSpec : FnWp [W] [W] := fun _ state (x, ()) Q =>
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
def loopIdentBody (x : var.val W) : Body var [W] :=
  .letin () (.const (t := W) 0) fun (c0, ()) =>
  .letin () (.const (t := W) 1) fun (c1, ()) =>
  @Body.loop var [W] [W] [W]
    (.var c0, ())
    (fun l_c l_b (i, ()) =>
      .letin (.var i, .var x, ()) .eq fun (eqy, ()) =>
      .ite (.var eqy)
        (@Body.goto var [W] [W] (.var i, ()) l_b)
        (.letin (.var i, .var c1, ()) .add fun (i2, ()) =>
          @Body.goto var [W] [W] (.var i2, ()) l_c))
    (fun (i, ()) =>
      .ret (.var i, ()))

theorem loop_ident_wp {env state} (x : BitVec 64) (Q : BitVec 64 → Prop)
    (hQ : loopIdentSpec env state (x, ()) (fun _ (x, ()) => Q x)) :
    Body.Wp env state (loopIdentBody WpVar x) (fun _ (x, ()) => Q x) := by
  unfold loopIdentBody
  step
  step
  let I : Nat → Pre [W] := fun n state' (i, ()) =>
    state' = state ∧ i.toNat ≤ x.toNat ∧ x.toNat - i.toNat = n
  let P_b : Pre [W] := fun state' (i, ()) =>
    state' = state ∧ i = x
  refine Body.Wp.loop_measure I P_b (n := x.toNat)
    ⟨rfl, Nat.zero_le _, Nat.sub_zero _⟩ ?_ ?_
  · intro n state' ⟨i, ⟨⟩⟩ hI
    rcases hI with ⟨rfl, hle, hsub⟩
    step
    apply Body.Wp.ite <;> dsimp only [Arg.eval]
    · intro heq
      have hix : i = x := by
        by_cases h : i = x
        · exact h
        · simp [h] at heq
      exact Body.Wp.goto ⟨rfl, hix⟩
    · intro hne
      have hix : i ≠ x := by
        intro heq
        simp [heq] at hne
      step
      apply Body.Wp.goto
      dsimp only [evalArgs, Arg.eval]
      have hlt : i.toNat < x.toNat := by
        have : i.toNat ≠ x.toNat := fun h => hix (BitVec.eq_of_toNat_eq h)
        omega
      have hxlt : x.toNat < 2 ^ 64 := x.isLt
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      have hadd : (i + 1).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, h1]
        dsimp only [Ty.width, Width.bits, DataWidth.bits, DataWidth.bytes, AluWidth.bytes]
        omega
      exact ⟨x.toNat - (i + 1).toNat, by omega, rfl, by omega, rfl⟩
  · intro state' ⟨i, ⟨⟩⟩ hP
    rcases hP with ⟨rfl, hix⟩
    exact Body.Wp.ret (hQ i hix)

#reduce Interp.Body.interp 999 ⟨∅⟩ Interp.stackTop ⟨∅⟩ (loopIdentBody Interp.InterpVar (.ofNat _ 7))
#reduce Interp.Body.interp 999 ⟨∅⟩ Interp.stackTop ⟨∅⟩ (loopIdentBody Interp.InterpVar (.ofNat _ 42))
