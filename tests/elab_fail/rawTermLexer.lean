/-!
Lexical errors in raw terms: an unterminated `«` in a name is an error, and the range of an error at
a multi-byte character ends at that character's boundary (an empty range at the end of the input).
-/

-- unterminated `«`, in a local and in a constant name
example : Nat := raw⟦ (@Nat.succ «foo) ⟧
example : Nat := raw⟦ @Nat.«succ ⟧

-- errors at multi-byte characters
example : Nat := raw⟦ (@Nat.succ ∘) ⟧
example : Nat := raw⟦ αβ ⟧
example : Nat := raw⟦ "\ü" ⟧

-- at the end of the input
example : Nat := raw⟦ (@Nat.succ ⟧
