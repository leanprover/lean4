module

/-!
Termination checking of an exposed definition with a `let rec` that captures local variables
and has a `by` proof mentioning the recursive call. The proof is abstracted into an auxiliary
theorem applied to `m.aux q₀`, which termination checking must see through.
Reported in a comment on #10723.
-/

@[expose] public def m (q₀ : Nat) (as : List Nat) : List Nat :=
  let rec aux : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux xs).val, by simp⟩
  (aux as).val

@[expose] public def mStructural (q₀ : Nat) (as : List Nat) : List Nat :=
  let rec aux : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux xs).val, by simp⟩
  termination_by structural l => l
  (aux as).val

@[expose] public def mWF (q₀ : Nat) (as : List Nat) : List Nat :=
  let rec aux : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux xs).val, by simp⟩
  termination_by l => l.length
  (aux as).val

section
variable (q₁ : Nat)

@[expose] public def mVar (q₀ : Nat) (as : List Nat) : List Nat :=
  let rec aux : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀, q₁], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux xs).val, by simp⟩
  (aux as).val

end

-- Two `let rec`s with closures of different sizes
@[expose] public def mTwo (q₀ q₁ : Nat) (as : List Nat) : List Nat :=
  let rec aux₁ : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux₁ xs).val, by simp⟩
  let rec aux₂ : List Nat → {l : List Nat // l ≠ []}
    | []      => ⟨[q₀, q₁], List.cons_ne_nil _ _⟩
    | x :: xs => ⟨x :: (aux₂ xs).val, by simp⟩
  (aux₁ as).val ++ (aux₂ as).val
