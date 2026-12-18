module

public import Lean

/-! # Formatting alternatives with ambiguous syntax

Regression tests for #14611. In `p1 <|> p2`, the rightmost syntax node can be a
choice inside a branch. Formatting it must leave the branch's other tokens accessible.
-/

open Lean PrettyPrinter

syntax "GG" : term
syntax "GG" : term

-- The short branch can consume `$x` on its own. In `demo : $x`, the colon must
-- remain visible while the formatter tries the longer branch.
open Lean.Parser in
@[term_parser] public meta def choiceBranch := leading_parser
  "demo" >> ((" : " >> (ident <|> termParser)) <|>
             (" := " >> (ident <|> termParser)) <|>
             (ppSpace >> (ident <|> termParser)))

-- Exercise the formatter independently of the parenthesizer.
#guard_msgs in
#eval show CoreM Unit from do
  for src in ["demo : GG", "demo := GG", "demo GG", "inferInstanceAs $ GG",
      "`(demo : $x)", "`(demo := $x)", "`(demo $x)", "`(demo : $x:ident)"] do
    let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term src
    let out := (← formatTerm stx).pretty
    unless out == src do throwError "expected '{src}', got '{out}'"

-- Check the full pretty printer on an ambiguous binder, a result type, an
-- unambiguous binder, a tactic sequence and an antiquotation splice.
#guard_msgs in
#eval show CoreM Unit from do
  for src in ["def foo (y : GG) : Nat := 0", "def bar : GG := 0", "def baz (y : Nat) : Nat := 0",
      "example (X Y : Nat) : True := by\n  have h : ∃ y : GG, y = y := ⟨_, rfl⟩\n  trivial",
      "#check `(tactic| simp [$xs,*])"] do
    let env ← getEnv
    let stx ← ofExcept <| Parser.runParserCategory env `command src
    let out := (← ppCategory `command stx).pretty
    let stx' ← ofExcept <| Parser.runParserCategory env `command out
    unless stx == stx' do throwError "pretty-printing changed '{src}' to '{out}'"

def satisfies (_ : Nat) (_ : Nat) : Prop := True
def validates (_ : Nat) (_ : Bool) : Prop := True
local infixl:51 " ⊨ " => satisfies
local infixl:51 " ⊨ " => validates

-- The suggestion must retain the proof inside `show`.
/--
info: Try this:
  [apply] simpa only [and_true] using
    (show M ⊨ T from by
      have keep (x : M ⊨ T) := x
      exact keep h)
-/
#guard_msgs in
example (M T : Nat) (h : M ⊨ T) : M ⊨ T ∧ True := by
  simpa? using (show M ⊨ T from by
    have keep (x : M ⊨ T) := x
    exact keep h)
