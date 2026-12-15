module

public import Simple.Semantics
public import Simple.SemanticsLemmas
public import Simple.Interp

macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [Op.Wp]))
local notation "W" => type.u64

variable (var : type → Type) (label : List type → Type) (fn : List type → type → Type)

def isEvenSpec : FnWp [W] .bool := fun _ (x, ()) Q =>
  ∀ mem r, (r = true ↔ x.toNat % 2 = 0) → Q mem r

def isEvenBody (x : var W) : Body var label fn .bool :=
  .letin [] () (.const 0) fun (c0, ()) =>
  .letin [] () (.const 63) fun (c63, ()) =>
  .letin [W, W] (x, c63, ()) .shl fun (lsb, ()) =>
  .letin [W, W] (lsb, c0, ()) .ceql fun (even, ()) =>
  .ret even

theorem isEven_wp {mem} (x : BitVec 64) (Q : Mem 64 → Bool → Prop) (hQ : isEvenSpec mem (x, ()) (fun mem y => Q mem y)) :
    Body.Wp mem (isEvenBody type.Interp Pre FnWp x) (fun _ x => Q mem x) := by
  unfold isEvenBody
  step
  step
  step
  intros r hr; rw [hr] <;> simp
  step
  simp
  apply Body.Wp.ret
  apply hQ mem
  grind

#reduce Body.interp 999 ∅ (isEvenBody type.Interp LabelVal FnValRes (.ofNat _ 7))
#reduce Body.interp 999 ∅ (isEvenBody type.Interp LabelVal FnValRes (.ofNat _ 42))
