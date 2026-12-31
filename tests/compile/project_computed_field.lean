module

/-! Exercise projected polymorphic fields in the generated code for a computed field. -/

public section

inductive Node (α : Type) where
  | leaf (x : α)
  | branch (l r : Node α)
with
  @[computed_field]
  count : (α : Type) → Node α → Nat
    | _, .leaf _ => 1
    | _, .branch l r => count _ l + count _ r
deriving Inhabited, Repr

def main : IO Unit := do
  let t : Node String := .branch (.leaf "a") (.leaf "b")
  unless Node.count _ t == 2 do throw <| IO.userError "wrong size"
