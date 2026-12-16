module

public import Lean

/-! # Pretty-printing `choice` nodes from duplicate syntax declarations

Regression tests for #14611. An ambiguous binder type can cause the formatter to backtrack
or silently drop the rest of a tactic sequence.
-/

open Lean PrettyPrinter

/-- Pretty-print command source at the given width. -/
def ppCommand (src : String) (width : Nat := 100) : CoreM String := do
  match Parser.runParserCategory (← getEnv) `command src "<test>" with
  | .error e => throwError e
  | .ok stx => return (← ppCategory `command stx).pretty width

syntax "GG" : term
syntax "GG" : term

-- Either branch can end in an overloaded term or an ambiguous antiquotation.
open Lean.Parser in
@[term_parser] public meta def choiceBranch := leading_parser
  "demo" >> ((" : " >> (ident <|> termParser)) <|> (" := " >> (ident <|> termParser)))

-- Test the formatter directly, without running the parenthesizer first.
#guard_msgs in
#eval show CoreM Unit from do
  for src in ["demo : GG", "demo := GG", "`(demo : $x)", "`(demo := $x)", "inferInstanceAs $ GG"] do
    let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term src
    let out := (← formatTerm stx).pretty
    unless out == src do throwError "expected '{src}', got '{out}'"

-- The choice covers the type, but the binder formatter also needs the preceding `:`.
/--
info: def foo (y : GG) : Nat :=
  0
-/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← ppCommand "def foo (y : GG) : Nat := 0")

/--
info: def bar : GG :=
  0
-/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← ppCommand "def bar : GG := 0")

/--
info: def baz (y : Nat) : Nat :=
  0
-/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← ppCommand "def baz (y : Nat) : Nat := 0")

-- A backtrack in `sepByIndent` can truncate the tactic sequence.
/--
info: example (X Y : Nat) : True := by
  have h : ∃ y : GG, y = y := ⟨_, rfl⟩
  trivial
-/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← ppCommand
    "example (X Y : Nat) : True := by\n  have h : ∃ y : GG, y = y := ⟨_, rfl⟩\n  trivial")

-- An antiquotation can itself have several parses, as in a list of simp arguments.
/-- info: #check `(tactic| simp [$xs,*]) -/
#guard_msgs in
#eval show CoreM Unit from do
  IO.println (← ppCommand "#check `(tactic| simp [$xs,*])")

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
