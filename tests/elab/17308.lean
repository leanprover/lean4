import Lean

/-!
`do` blocks with 300 binds, 600 `let`s or 600 actions in sequence elaborate at the default `maxRecDepth`. `do` blocks that
are nested 600 levels deep, and a macro that expands to itself, exceed `maxRecDepth`.
-/

open Lean Elab Command

abbrev Items := Array (TSyntax ``Parser.Term.doSeqItem)

def sequence (n : Nat) (name : Ident) (mkItem : Ident → Nat → CommandElabM (TSyntax ``Parser.Term.doSeqItem)) :
    CommandElabM Unit := do
  let items : Items ← (Array.range n).mapM fun i => mkItem (mkIdent (.mkSimple s!"x{i}")) i
  elabCommand (← `(def $name (a : Nat) : StateM Nat Nat := do
    $items*
    return a))

set_option linter.unusedVariables false

run_cmd sequence 300 (mkIdent `binds) fun x i => `(Parser.Term.doSeqItem| let $x:ident ← pure (a + $(quote i)))
run_cmd sequence 600 (mkIdent `lets) fun x i => `(Parser.Term.doSeqItem| let $x:ident := a + $(quote i))
run_cmd sequence 600 (mkIdent `letMuts) fun x i => `(Parser.Term.doSeqItem| let mut $x:ident := a + $(quote i))
run_cmd sequence 600 (mkIdent `actions) fun _ i => `(Parser.Term.doSeqItem| set (a + $(quote i)))
run_cmd sequence 300 (mkIdent `nestedActions) fun _ i => `(Parser.Term.doSeqItem| set ((← get) + $(quote i)))

/-- info: (7, 606) -/
#guard_msgs in
#eval (actions 7).run 0

def nested (n : Nat) : CommandElabM Unit := do
  let body ← (Array.range n).foldlM (init := ← `(doSeq| modify (· + 1))) fun body _ =>
    `(doSeq| do $body:doSeq)
  elabCommand (← `(example : StateM Nat Unit := do $body))

syntax "loop_forever" : doElem
macro_rules
  | `(doElem| loop_forever) => `(doElem| do
      modify (· + 1)
      loop_forever)

def throwsMaxRecDepth (x : CommandElabM Unit) : CommandElabM Unit := do
  let msgs := (← get).messages
  modify ({ · with messages := {} })
  let mut found := false
  try
    x
    for msg in (← get).messages.toList do
      if (← msg.data.toString).contains "maximum recursion depth" then found := true
  catch ex =>
    found := ex.isRuntime
  modify ({ · with messages := msgs })
  unless found do throwError "expected a `maxRecDepth` error"

run_cmd throwsMaxRecDepth (nested 600)
run_cmd throwsMaxRecDepth do
  elabCommand (← `(example : StateM Nat Unit := do loop_forever))
