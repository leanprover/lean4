module
import Lean

/-! Regression tests for #14708: autoParam helpers for section variables must respect visibility. -/

open Lean Meta Elab Command

variable (h : True := by trivial)

public theorem explicitPublic : h = h := rfl
private theorem explicitPrivate : h = h := rfl
theorem defaultPrivate : h = h := rfl

mutual
  public def mutualPublic : h = h := rfl
  def mutualPrivate : h = h := rfl
end

public section

theorem sectionPublic : h = h := rfl
private theorem sectionPrivate : h = h := rfl

public axiom publicAxiom : h = h

example : True.intro = True.intro := explicitPublic
example : True.intro = True.intro := sectionPublic
example : True.intro = True.intro := mutualPublic

run_cmd do
  for decl in [``explicitPublic, ``sectionPublic, ``mutualPublic, ``publicAxiom] do
    let .forallE _ type _ _ := (← getConstInfo decl).type | throwError "expected binder"
    let some (.const helper _) := type.getAutoParamTactic? | throwError "expected helper"
    if isPrivateName helper then
      throwError "public declaration has private helper: {helper}"
    withExporting do
      discard <| getConstInfo helper
    if (← getConstInfo decl).type.hasSorry then
      throwError "unexpected sorry"
  for decl in [``explicitPrivate, ``defaultPrivate, ``sectionPrivate] do
    let .forallE _ type _ _ := (← getConstInfo decl).type | throwError "expected binder"
    let some (.const helper _) := type.getAutoParamTactic? | throwError "expected helper"
    unless isPrivateName helper do
      throwError "private declaration has public helper: {helper}"
  unless isPrivateName ``mutualPrivate do
    throwError "mutual declaration should remain private"
  for exporting in [false, true] do
    withExporting (isExporting := exporting) do
      runTermElabM fun vars => do
        let some (.const helper _) := (← inferType vars[0]!).getAutoParamTactic?
          | throwError "expected helper"
        unless isPrivateName helper == !exporting do
          throwError "helper visibility does not match exporting state"

run_cmd do
  let declName := mkPrivateName (← getEnv) `privateDefinition
  withDeclNameForAuxNaming declName <| withExporting do
    unless isPrivateName (← mkAuxDeclName `_proof) do
      throwError "helpers named after private declarations must remain private"

/-! A section variable that refers to a private declaration cannot be used by a public declaration. -/

private def secretNat : Nat := 3

section
variable (n : Nat := secretNat)

/--
error: section variable `n` refers to a private declaration, so it cannot be used by the public declaration `usesPrivateDefault`. Make the declarations it refers to public, or make `usesPrivateDefault` private. Error when elaborating the variable for export:
  Unknown identifier `secretNat`
  ⏎
  Note: A private declaration `secretNat` (from the current module) exists but would need to be public to access here.
-/
#guard_msgs in
public theorem usesPrivateDefault : n = n := rfl

-- Public declarations that do not use the variable, and private ones that do, are unaffected.
public def doesNotUseVariable : Nat := 1
private theorem privateUsesPrivateDefault : n = n := rfl
end

section
variable (h : secretNat = 3 := by rfl)

/--
error: section variable `h` refers to a private declaration, so it cannot be used by the public declaration `usesPrivateAutoParam`. Make the declarations it refers to public, or make `usesPrivateAutoParam` private. Error when elaborating the variable for export:
  Unknown identifier `secretNat`
  ⏎
  Note: A private declaration `secretNat` (from the current module) exists but would need to be public to access here.
-/
#guard_msgs in
public theorem usesPrivateAutoParam : h = h := rfl

private theorem privateUsesPrivateAutoParam : h = h := rfl
end
