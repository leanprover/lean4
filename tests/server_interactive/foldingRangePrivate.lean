--^ textDocument/foldingRange
module

/-!
Folding ranges of kind `private` for runs of private commands and for the values of public
declarations that are not exposed.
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

end Foo
