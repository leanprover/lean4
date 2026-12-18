module

public import LAsm.MemCfg.Impl.Semantics
public import LAsm.MemCfg.Impl.SemanticsLemmas
public import LAsm.MemCfg.Impl.Interp

local macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [Op.Wp]))
local notation "W" => (AluWidth.W64 : type)

variable (Var : VarTy)

def isEvenSpec : FnWp [W] .bool := fun _ _ (x, ()) Q =>
  ∀ state r, (r = 1#1 ↔ x.toNat % 2 = 0) → Q state r

def isEvenBody (x : Var.var W) : Body Var .bool :=
  .letin [] () (.const (t := W) 0) fun (c0, ()) =>
  .letin [] () (.const (t := W) 63) fun (c63, ()) =>
  .letin [W, W] (x, c63, ()) .shl fun (lsb, ()) =>
  .letin [W, W] (lsb, c0, ()) .eq fun (even, ()) =>
  .ret even

theorem isEven_wp {env state} x Q (hQ : isEvenSpec env state (x, ()) Q) :
    Body.Wp env state (isEvenBody WpVar x) (fun _ x => Q state x) := by
  unfold isEvenBody
  step
  step
  step
  intro r hr
  have hr' : r = x <<< 63 := hr (by decide)
  rw [hr']
  step
  apply Body.Wp.ret
  apply hQ state
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  split
  · rename_i h
    simp only [BitVec.toNat_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      type.width, Width.bits, DataWidth.bits, DataWidth.bytes, AluWidth.bytes, h0] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rename_i h
    simp only [BitVec.toNat_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      type.width, Width.bits, DataWidth.bits, DataWidth.bytes, AluWidth.bytes, h0] at h
    exact ⟨fun h1 => (by cases h1), fun heven => absurd (by omega) h⟩

#reduce Body.interp 999 ⟨∅⟩ stackTop ⟨∅⟩ (isEvenBody InterpVar (.ofNat _ 7))
#reduce Body.interp 999 ⟨∅⟩ stackTop ⟨∅⟩ (isEvenBody InterpVar (.ofNat _ 42))
