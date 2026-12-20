/-! `show_raw_term`: suggestions in raw syntax, as a term and as a tactic. Auxiliary declarations
created while elaborating the argument (matchers, abstracted proofs) are inlined, so that the
suggestion does not refer to them. -/

-- the matcher `match_1` is inlined to `Nat.casesOn`
/--
info: Try this:
  [apply] raw⟦ fun (n : @Nat) => case.{1} n : @Nat returns @Nat { zero => (@OfNat.ofNat.{0} @Nat 1 (@instOfNatNat 1)) | succ n_1 => n_1 } ⟧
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

-- reserved names such as equation lemmas are created on first use, also when parsing
def sq (n : Nat) : Nat := n * n
example : ∀ n, sq n = n * n := raw⟦ @sq.eq_1 ⟧

-- and they are not inlined when elaborating the term creates them
def sq₂ (n : Nat) : Nat := n * n

/--
info: Try this:
  [apply] raw⟦ raw_let $Eq_1 := (@Eq.{1} @Nat);
  raw_let $sq₂ := (@sq₂ n);
  raw_let $hMul := (@HMul.hMul.{0, 0, 0} @Nat @Nat @Nat (@instHMul.{0} @Nat @instMulNat) n n);
  raw_let $Eq := ($Eq_1 $sq₂ $hMul);
  raw_let $Eq_2 := ($Eq_1 $hMul $hMul);
  (@Eq.mpr.{0} $Eq $Eq_2 (@id.{0} (@Eq.{1} Prop $Eq $Eq_2) (@congrArg.{1, 1} @Nat Prop $sq₂ $hMul (fun (_a : @Nat) => ($Eq_1 _a $hMul)) (@sq₂.eq_1 n))) (@Eq.refl.{1} @Nat $hMul)) ⟧
-/
#guard_msgs in
example (n : Nat) : sq₂ n = n * n := show_raw_term by rw [sq₂]
