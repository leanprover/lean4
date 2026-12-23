module
public meta import Lean.Elab.Command
public meta import Lean.Elab.InfoTree.Util

/-!
Tests the `DeclInfo` nodes that the elaborators of declarations add to the info tree. The nodes must
be outside of the holes for asynchronous elaboration, so the test does not substitute the holes.
-/

open Lean Elab Command

/--
Elaborates `cmd` and shows the `DeclInfo` nodes of its info trees with the flags that are `true`.
`startsAtCommand` shows that the node includes the modifiers of the declaration.

Fails if `isExposed` of a node differs from what the environment exports for the declaration.
-/
elab "#decl_info " cmd:command : command => do
  elabCommand cmd
  let env ← getEnv
  for tree in (← getInfoState).trees do
    tree.foldInfoM (init := ()) fun _ info _ => do
      let .ofCustomInfo { stx, value } := info | return
      let some decl := value.get? Term.DeclInfo | return
      let mut flags := #[]
      if decl.isPublic then
        flags := flags.push "isPublic"
      if let some declValue := decl.value? then
        if declValue.isExposed then
          flags := flags.push "isExposed"
        if declValue.isProof then
          flags := flags.push "isProof"
        flags := flags.push "hasValue"
        if declValue.isExposed != env.hasExposedBody decl.declName then
          throwError "`isExposed` of `{privateToUserName decl.declName}` is {declValue.isExposed}, but \
            `Environment.hasExposedBody` is {env.hasExposedBody decl.declName}"
      if stx.getPos? == cmd.raw.getPos? then
        flags := flags.push "startsAtCommand"
      logInfo m!"{privateToUserName decl.declName}: {" ".intercalate flags.toList}"

/-- info: privThm: isProof hasValue startsAtCommand -/
#guard_msgs in
#decl_info
theorem privThm : True := trivial

/-- info: pubThm: isPublic isProof hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public theorem pubThm : True := trivial

/-- info: asyncThm: isPublic isProof hasValue -/
#guard_msgs in
#decl_info
set_option Elab.async true in
public theorem asyncThm : True := by
  trivial

/-- info: privDef: hasValue startsAtCommand -/
#guard_msgs in
#decl_info
private def privDef : Nat := 1

/-- info: defaultDef: hasValue startsAtCommand -/
#guard_msgs in
#decl_info
def defaultDef : Nat := 1

/-- info: pubDef: isPublic hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public def pubDef : Nat := 1

/-- info: pubExposedDef: isPublic isExposed hasValue startsAtCommand -/
#guard_msgs in
#decl_info
@[expose] public def pubExposedDef : Nat := 1

/-- info: pubAbbrev: isPublic isExposed hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public abbrev pubAbbrev : Nat := 1

/-- info: instPub: isPublic isExposed hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public instance instPub : Inhabited Nat := ⟨0⟩

/-- info: instPriv: hasValue startsAtCommand -/
#guard_msgs in
#decl_info
instance instPriv : Inhabited Nat := ⟨0⟩

/-- info: instProp: isPublic isProof hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public instance instProp : Nonempty Nat := ⟨0⟩

/-- info: noExposeAbbrev: isPublic hasValue startsAtCommand -/
#guard_msgs in
#decl_info
@[no_expose] public abbrev noExposeAbbrev : Nat := 1

/-- info: opaqueWithValue: isPublic hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public opaque opaqueWithValue : Nat := 1

/-- info: opaqueWithoutValue: isPublic startsAtCommand -/
#guard_msgs in
#decl_info
public opaque opaqueWithoutValue : Nat

/-- info: _example: isProof hasValue startsAtCommand -/
#guard_msgs in
#decl_info
example : True := trivial

/-- info: _example: isProof hasValue startsAtCommand -/
#guard_msgs in
#decl_info
public example : True := trivial

/-- info: S: isPublic startsAtCommand -/
#guard_msgs in
#decl_info
/-- A doc comment. -/
public structure S where
  x : Nat

/-- info: I: startsAtCommand -/
#guard_msgs in
#decl_info
inductive I where
  | a

/-- info: ax: isPublic startsAtCommand -/
#guard_msgs in
#decl_info
public axiom ax : True

/--
info: mutualExposed: isPublic isExposed hasValue
---
info: mutualOther: isPublic isExposed hasValue
-/
#guard_msgs in
#decl_info
mutual
@[expose] public def mutualExposed : Nat → Nat
  | 0 => 0
  | n + 1 => mutualOther n
public def mutualOther : Nat → Nat
  | 0 => 0
  | n + 1 => mutualExposed n
end

public section

/-- info: inPublicSection: isPublic hasValue startsAtCommand -/
#guard_msgs in
#decl_info
def inPublicSection : Nat := 1

/-- info: privInPublicSection: hasValue startsAtCommand -/
#guard_msgs in
#decl_info
private def privInPublicSection : Nat := 1

end

@[expose] public section

/-- info: inExposeSection: isPublic isExposed hasValue startsAtCommand -/
#guard_msgs in
#decl_info
def inExposeSection : Nat := 1

/-- info: noExposeInExposeSection: isPublic hasValue startsAtCommand -/
#guard_msgs in
#decl_info
@[no_expose] def noExposeInExposeSection : Nat := 1

end
