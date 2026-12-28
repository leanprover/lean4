import Std.WP

/-!
`vcgen` continues with the inner goal of `⊤ ⊑ (pre ⊑ wp …)` and `⊤ ⊑ ⦃pre⦄ prog ⦃post⦄`. The
`@[vcgen_rintro]` rule `RustM.holds.intro` produces both goals.
-/

open Std.WP Lean.Order

set_option experimental.vcgen true

abbrev RustM := Except String
abbrev RustM.holds (x : RustM Bool) : Prop := wp x (fun b => b = true) ⊥

@[vcgen_rintro]
theorem RustM.holds.intro {x : RustM Bool} {G : Prop} (hk : wp x (fun r => r = true → G) ⊥) :
    x.holds → G := by
  intro h
  cases x with
  | ok a => exact hk h
  | error e =>
    have h' : (⊥ : String → Prop) e := h
    rw [bot_apply, bot_prop_eq] at h'
    exact h'.elim

def foo (x : Nat) : RustM Nat :=
  if x ≤ 100 then pure (x + 1) else throw "error"

@[reducible] def foo.pre (x : Nat) : RustM Bool := pure (x ≤ 50)
@[reducible] def foo.post (x r : Nat) : RustM Bool := pure (r ≤ x + 1)

-- The rule destructures the precondition of the triple and leaves an entailment.
theorem foo.spec (x : Nat) :
    ⦃ (foo.pre x).holds ⦄ foo x ⦃ fun res => (foo.post x res).holds ⦄ := by
  vcgen [foo] with finish

def bar (x : Nat) : RustM Nat := do
  let y ← foo x
  let z ← foo y
  pure (y + z)

-- The rule destructures the postcondition of `foo.spec` and leaves an entailment.
example (x : Nat) (hx : x ≤ 25) : ⦃ True ⦄ bar x ⦃ fun r => r ≤ 2 * x + 3 ⦄ := by
  vcgen [bar, foo.spec] with finish

-- The inner entailment and the inner triple have the carrier `Nat → Prop`.
example (x : Nat) : (foo.pre x).holds →
    (fun s => s = x) ⊑ wp (get : StateT Nat RustM Nat) (fun r _ => r ≤ 50) ⊥ := by
  vcgen with finish

example (x : Nat) : (foo.pre x).holds →
    ⦃ fun s => s = x ⦄ (get : StateT Nat RustM Nat) ⦃ fun r _ => r ≤ 50 ⦄ := by
  vcgen with finish
