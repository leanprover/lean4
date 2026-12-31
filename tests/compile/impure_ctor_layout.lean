module

/-! Retaining a borrowed constructor whose only field disappears during impure lowering
must also work when the constructor is an immediate. -/

inductive Token (σ : Type) where
  | empty (x : ST.Out σ (PLift True))
  | full (n : Nat)

@[noinline] def retain (t : @& Token σ) := some t

def test : Bool :=
  runST fun _ s =>
    let t := Token.empty ⟨⟨trivial⟩, s⟩
    ⟨(retain t).isSome, s⟩

public def main : IO Unit := do
  unless test do throw <| IO.userError "failed to retain Token.empty"
