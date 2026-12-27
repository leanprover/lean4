module

import Lean.Data.Name

/-! Check repeated calls to native predicates, ordering comparisons, character reads and closures. -/

open Lean

@[noinline] private def kindMatches (stx : Syntax) (kind : Name) : Bool :=
  stx.isOfKind kind

@[noinline] private def viaClosure (p : Syntax → Name → Bool) (s : Syntax) (k : Name) :=
  p s k

@[noinline] private def atStart (s : String) := s.toList.headD 'x'

public def main (args : List String) : IO Unit := do
  let x := ("A" ++ toString args.length).toName
  let y := ("B" ++ toString args.length).toName
  let s := Syntax.node .none x #[.missing]
  for _ in [:128] do
    unless kindMatches s x && !kindMatches s y && viaClosure Syntax.isOfKind s x do
      throw <| IO.userError "bad predicate"
    unless x.quickCmp x == .eq && x.quickCmp y != .eq && x.quickCmp y != y.quickCmp x do
      throw <| IO.userError "bad ordering"
    unless atStart "λ" == 'λ' && atStart "🍎" == '🍎' do
      throw <| IO.userError "bad character"
