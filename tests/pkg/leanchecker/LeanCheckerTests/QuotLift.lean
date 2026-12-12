-- Test: replaying a declaration that uses `Quot.lift` but not `Quot` (#15643)
--
-- `a_append` refers to `Quot.lift` and `Quot.mk`, but not syntactically to `Quot`. The kernel adds
-- all four quotient constants together, so `replay` must add them when it first reaches any of
-- them. Whether `Quot` itself was reached first depends on the declaration name.

theorem a_append (h : ∀ a b : Nat, a = b → a + 1 = b + 1) :
    Quot.lift (· + 1) h (Quot.mk Eq 4) = 5 := rfl
