/-!
Regression test for #16937: `fixpoint_induct` for `partial_fixpoint` definitions whose
value is itself a `PProd` must not mistake that `PProd` for the packing of a `mutual` block.
-/

def q : Option Nat ×' Option Nat := ⟨none, q.1⟩
partial_fixpoint

/--
info: q.fixpoint_induct (motive : Option Nat ×' Option Nat → Prop) (adm : Lean.Order.admissible motive)
  (h : ∀ (q' : Option Nat ×' Option Nat), Lean.Order.PartialOrder.rel q' q → motive q' → motive ⟨none, q'.fst⟩) :
  motive q
-/
#guard_msgs in #check q.fixpoint_induct

-- In a `mutual` block, the last function's `PProd` result must not be split further.
mutual
def f (n : Nat) : Option Nat ×' Option Nat := ⟨(g n).1, none⟩
partial_fixpoint
def g (n : Nat) : Option Nat ×' Option Nat := ⟨(f (n + 1)).2, (g n).1⟩
partial_fixpoint
end

/--
info: f.fixpoint_induct (motive_1 motive_2 : (Nat → Option Nat ×' Option Nat) → Prop) (adm_1 : Lean.Order.admissible motive_1)
  (adm_2 : Lean.Order.admissible motive_2)
  (h_1 :
    ∀ (g' : Nat → Option Nat ×' Option Nat),
      Lean.Order.PartialOrder.rel g' g → motive_2 g' → motive_1 fun n => ⟨(g' n).fst, none⟩)
  (h_2 :
    ∀ (f' g' : Nat → Option Nat ×' Option Nat),
      Lean.Order.PartialOrder.rel f' f →
        Lean.Order.PartialOrder.rel g' g →
          motive_1 f' → motive_2 g' → motive_2 fun n => ⟨(f' (n + 1)).snd, (g' n).fst⟩) :
  motive_1 f
-/
#guard_msgs in #check f.fixpoint_induct
