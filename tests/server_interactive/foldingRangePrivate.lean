--^ textDocument/foldingRange
--^ $/lean/extraFoldingRanges
module

/-!
Folding ranges of kind `private`: the values of public declarations that are not exposed in
`textDocument/foldingRange`, and the runs of private commands in `$/lean/extraFoldingRanges`.
-/

namespace Foo
theorem directlyAfterNamespace : True := by
  trivial

public def publicDef : Nat :=
  1

/-- A private helper. -/
theorem helper : True := by
  trivial

private def privateDef : Nat :=
  2
#eval privateDef

@[expose] public def exposedDef : Nat :=
  3

public abbrev publicAbbrev : Nat :=
  4

public theorem publicThm : True := by
  trivial

example : True := by
  trivial

set_option pp.all true in
#check publicDef

public section

def inPublicSection : Nat :=
  5

open Nat in
private def privateWithOpen : Nat :=
  6

end

/-- A public structure. -/
public structure PublicStructure where
  x : Nat
  y : Nat

inductive PrivateInductive where
  | a
  | b

#guard_msgs in
public def publicInGuardMsgs : Nat :=
  7
private def directlyAfterPublic : Nat :=
  8

/-- info: Nat : Type -/
#guard_msgs in
#check Nat

#guard_msgs in
open Nat

/-- info: 1 -/
#guard_msgs in
#eval
  1

public section

#eval
  1

end

/--
A private helper with a doc comment on several lines.
-/
theorem helperWithLongDoc : True := by
  trivial

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

end Foo
