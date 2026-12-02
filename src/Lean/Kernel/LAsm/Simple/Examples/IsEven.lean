module

public import Simple.Semantics
public import Simple.Interp

theorem Body.Wp.letin_cps {t t' argts args} {op : Op argts t'} {k} {Q : type.Interp t → Prop} :
  op.Wp _ args (fun x => Body.Wp (k x) Q) →
  Body.Wp (.letin _ args op k) Q :=
  fun h => .letin h (fun _ hx => hx)

macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [Op.Wp]))
local notation "W" => type.word

variable (var : type → Type) (label : List type → Type) (fn : List type → type → Type)

def isEvenSpec : FnWp [W] W := fun (x, ()) Q =>
  ∀ r, (r ≠ 0 ↔ x.toNat % 2 = 0) → Q r

def isEvenBody (x : var W) : Body var label fn W :=
  .letin [] () (.const 0) fun c0 =>
  .letin [] () (.const 63) fun c63 =>
  .letin [W, W] (x, c63, ()) .shl fun lsb =>
  .letin [W, W] (lsb, c0, ()) .ceq fun even =>
  .ret even

theorem isEven_wp (x : BitVec 64) (Q : BitVec 64 → Prop) (hQ : isEvenSpec (x, ()) Q) :
    Body.Wp (isEvenBody type.Interp Pre FnWp x) Q := by
  unfold isEvenBody
  step
  step
  step
  intros r hr; rw [hr] <;> simp
  step
  simp
  apply Body.Wp.ret
  apply hQ
  grind

#check Body.interp 999 (isEvenBody type.Interp LabelVal FnVal (.ofNat _ 7))
#check Body.interp 999 (isEvenBody type.Interp LabelVal FnVal (.ofNat _ 42))
