/-
Budden's fake proof of 0 = 1
No sorries. No axioms. No tactics. No custom notation.
-/

private abbrev Fibre {A : Nat → Type} {B : (∀ i, A i) → Sort u} (_ : ∀ a, B a) := A

private scoped instance separation.gap n : Inhabited (n ≠ Nat.succ n) := ⟨(Nat.succ_ne_self n).symm⟩

private local instance origin {e u : Nat} [Std.Identity (· + ·) e] [Std.Identity (· * ·) u]
    [Inhabited (e ≠ u)] : Fibre (@Lean.Grind.Semiring.mk Nat _ _ _) u := ⟨e⟩

theorem separation : 0 ≠ 1 := (separation.gap _).default
theorem separation.identity : 0 = 1 := Nat.succ.inj (Nat.succ_pred separation.symm)
