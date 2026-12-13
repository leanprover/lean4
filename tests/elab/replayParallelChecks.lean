import Lean

/-!
`Kernel.Environment.replay` checks declarations in parallel, adding each to the environment before
its check has finished. Check that an ill-typed declaration is still rejected when valid
declarations precede, use and follow it, and that the failure reported is the first one in replay
order even when a later declaration fails immediately.
-/

open Lean

def replayConsts (cs : List ConstantInfo) : MetaM Unit := do
  let some importEnv := (← getEnv).importEnv?
    | unreachable!
  let consts : Std.HashMap Name ConstantInfo := cs.foldl (init := ∅) fun m ci => m.insert ci.name ci
  discard <| importEnv.toKernelEnv.replay consts

def thm (name : Name) (type value : Expr) : ConstantInfo :=
  .thmInfo { name, levelParams := [], type, value }

def good (name : Name) : ConstantInfo := thm name (mkConst ``True) (mkConst ``True.intro)

def bad : ConstantInfo := thm `bad (mkConst ``False) (mkConst ``True.intro)

/-- Proves `False` from `bad`, so it is well-typed given `bad` and replayed after it. -/
def usesBad : ConstantInfo := thm `usesBad (mkConst ``False) (mkConst `bad)

def manyGood : List ConstantInfo := (List.range 200).map fun i => good (.mkNum `good i)

run_meta replayConsts manyGood

/--
error: while replaying declaration 'bad':
(kernel) declaration type mismatch, 'bad' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_meta replayConsts (manyGood ++ [bad, usesBad])

/-- An inductive type listing a constructor that is not stored, which fails without a kernel check. -/
def brokenInd : MetaM ConstantInfo := do
  let .inductInfo val ← getConstInfo ``True | unreachable!
  -- Depends on `usesBad`, so it is replayed after `bad`.
  let type := .forallE `h (mkConst `usesBad) val.type .default
  return .inductInfo { val with name := `Broken, all := [`Broken], ctors := [`Broken.missing], type }

/--
error: while replaying declaration 'bad':
(kernel) declaration type mismatch, 'bad' has type
  True
but it is expected to have type
  False
-/
#guard_msgs in
run_meta do replayConsts (manyGood ++ [bad, usesBad, ← brokenInd])
