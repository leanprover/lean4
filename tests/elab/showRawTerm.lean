/-! `show_raw_term`: suggestions in raw syntax, as a term and as a tactic. Auxiliary declarations
created while elaborating the argument (matchers, abstracted proofs) are inlined, so that the
suggestion does not refer to them. -/

-- the matcher `match_1` is inlined to `Nat.casesOn`
/--
info: Try this:
  [apply] raw⟦ fun (n : @Nat) => (@Nat.casesOn.{1} (fun (x : @Nat) => @Nat) n (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1)) (fun (n_1 : @Nat) => n_1)) ⟧
-/
#guard_msgs in
def f1 : Nat → Nat := show_raw_term fun n => match n with | 0 => 1 | k+1 => k

-- `grind` abstracts its proof into an auxiliary lemma
/--
info: Try this:
  [apply] raw⟦ (@And.intro p p h (@Classical.byContradiction p (fun (h_1 : (@Not p)) => (@id.{0} @False (@Eq.mp.{0} @True @False (@Eq.trans.{1} Prop @True p @False (@Eq.symm.{1} Prop p @True (@eq_true p h)) (@eq_false p h_1)) @True.intro))))) ⟧
-/
#guard_msgs in
theorem f2 (p : Prop) (h : p) : p ∧ p := show_raw_term ⟨h, by grind⟩

-- implicit lambdas are made explicit
/--
info: Try this:
  [apply] raw⟦ fun {α : Type} (x : α) => x ⟧
-/
#guard_msgs in
def f3 : {α : Type} → α → α := show_raw_term fun x => x

-- remaining goals become typed holes, named after the goal if it has a name
/--
info: Try this:
  [apply] refine raw⟦ (@And.intro p q (?left : p) (?right : q)) ⟧
-/
#guard_msgs in
theorem f4 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  show_raw_term constructor
  · exact hp
  · exact hq

/--
info: Try this:
  [apply] refine raw⟦ fun (n : @Nat) => (?_ : (@Eq.{1} @Nat (@HAdd.hAdd.{0, 0, 0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) n (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0))) n)) ⟧
-/
#guard_msgs in
theorem f5 : ∀ n : Nat, n + 0 = n := by
  show_raw_term intro n; refine ?_
  rfl

/--
info: Try this:
  [apply] exact raw⟦ fun (n : @Nat) => (@Eq.refl.{1} @Nat (@HAdd.hAdd.{0, 0, 0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) n (@OfNat.ofNat.{0} @Nat 0 (@instOfNatNat 0)))) ⟧
-/
#guard_msgs in
theorem f6 : ∀ n : Nat, n + 0 = n := by
  show_raw_term intro n; rfl

-- a goal that occurs twice is printed once, so that the suggestion has one goal again
/--
info: Try this:
  [apply] refine raw⟦ raw_let $s := (?a : p);
  (@And.intro p p $s $s) ⟧
-/
#guard_msgs in
theorem f7 (p : Prop) (hp : p) : p ∧ p := by
  show_raw_term refine ⟨?a, ?a⟩
  exact hp


-- and the suggestion indeed leaves one goal
example (p : Prop) (hp : p) : p ∧ p := by
  refine raw⟦ raw_let $s := (?a : p);
    (@And.intro p p $s $s) ⟧
  exact hp
