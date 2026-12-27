import Lean

open Lean Parser Meta Elab Do


syntax (name := myReturn) "myreturn" : doElem

@[doElem_elab myReturn] def elabMyReturn : DoElab := fun _stx dec => do
  elabDoElem (← `(doElem| return 42)) dec

/--
error: No `ControlInfo` inference handler found for `myReturn` in syntax ⏎
  myreturn
Register a handler with `@[doElem_control_info myReturn]`.
-/
#guard_msgs (error) in
#eval Id.run do
  for i in [1, 2, 3] do
    myreturn
  return 0

@[doElem_control_info myReturn] def controlInfoMyReturn : ControlInfoHandler := fun _stx => do
  return { numRegularExits := 0, returnsEarly := true }

/-- info: 42 -/
#guard_msgs in
#eval Id.run do
  for i in [1, 2, 3] do
    myreturn
  return 0

syntax (name := myIf) "myif" term " then" doSeq " else" doSeq : doElem

@[doElem_elab myIf] def elabMyIf : DoElab := fun stx dec => do
  let `(doElem| myif $cond:term then $thenSeq else $elseSeq) := stx | throwUnsupportedSyntax
  elabDoElem (← `(doElem| if $cond then $thenSeq else $elseSeq)) dec

/--
error: No `ControlInfo` inference handler found for `myIf` in syntax ⏎
  myif i > 1 then
    return 23 else
    continue
Register a handler with `@[doElem_control_info myIf]`.
-/
#guard_msgs (error) in
#eval Id.run do
  for i in [1, 2, 3] do
    myif i > 1 then return 23 else continue
  return 0

@[doElem_control_info myIf] def controlInfoMyIf : ControlInfoHandler := fun stx => do
  let `(doElem| myif $_:term then $thenSeq else $elseSeq) := stx | throwUnsupportedSyntax
  let thenInfo ← inferControlInfoSeq thenSeq
  let elseInfo ← inferControlInfoSeq elseSeq
  return thenInfo.alternative elseInfo

/-- info: 26 -/
#guard_msgs in
#eval Id.run do
  let mut x := 0
  for i in [1, 2, 3] do
    myif i > 2 then return x + 23 else x := x + i; continue
  return 0

/-!
The handler of a custom element shares the `ControlInfoCache` of its `do` block, so a handler runs
once per nested element.
-/

syntax (name := countIf) "countif" term " then" doSeq " else" doSeq : doElem

@[doElem_elab countIf] def elabCountIf : DoElab := fun stx dec => do
  let `(doElem| countif $cond:term then $thenSeq else $elseSeq) := stx | throwUnsupportedSyntax
  elabDoElem (← `(doElem| if $cond then $thenSeq else $elseSeq)) dec

@[doElem_control_info countIf] def controlInfoCountIf : ControlInfoHandler := fun stx => do
  let `(doElem| countif $c:term then $thenSeq else $elseSeq) := stx | throwUnsupportedSyntax
  logInfo m!"handler: {c}"
  return (← inferControlInfoSeq thenSeq).alternative (← inferControlInfoSeq elseSeq)

/--
info: handler: b₂
---
info: handler: b₃
---
info: handler: b₄
-/
#guard_msgs in
def nestedCountIf (b₁ b₂ b₃ b₄ : Bool) : Nat := Id.run do
  let mut x := 0
  countif b₁ then
    countif b₂ then
      countif b₃ then
        countif b₄ then
          x := x + 1
        else x := x + 2
      else x := x + 3
    else x := x + 4
  else x := x + 5
  return x
