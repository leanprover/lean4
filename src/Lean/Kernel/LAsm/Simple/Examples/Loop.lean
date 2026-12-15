module

public import Simple.Semantics
public import Simple.SemanticsLemmas
public import Simple.Interp

macro "step" : tactic => `(tactic| (refine Body.Wp.letin_cps ?_; dsimp only [Op.Wp]))
local notation "W" => type.u64

variable (var : type → Type) (label : List type → Type) (fn : List type → type → Type)

def loopIdentSpec : FnWp [W] W := fun mem (x, ()) Q =>
  ∀ r, (r = x) → Q mem r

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
def loopIdentBody (x : var W): Body var label fn W :=
  .letin [] () (.const 0) fun (c0, ()) =>
  .letin [] () (.const 1) fun (c1, ()) =>
  @.loop var label fn W [W] [W]
    (c0, ())
    (fun l_c l_b (i, ()) =>
      .letin [W, W] (i, x, ()) .cnel fun (eqy, ()) =>
      .ite eqy
        (@.goto var label fn W [W] (i, ()) l_b)
         (.letin [W, W] (i, c1, ()) .add fun (i2, ()) =>
          @.goto var label fn W [W] (i2, ()) l_c
        ))
    (fun (i, ()) =>
      .ret i
    )

theorem loop_ident_wp {mem} (x: BitVec 64) (Q : BitVec 64 → Prop) (hQ : loopIdentSpec mem (x, ()) (fun _  x => Q x)) :
    Body.Wp mem (loopIdentBody type.Interp Pre FnWp x) (fun _ x => Q x) := by
  sorry

#reduce Body.interp 999 ∅ (loopIdentBody type.Interp LabelVal FnValRes (.ofNat _ 7))
#reduce Body.interp 999 ∅ (loopIdentBody type.Interp LabelVal FnValRes (.ofNat _ 42))
