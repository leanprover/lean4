/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

prelude
import Lean.CoreM
public import Lean.AddDecl
import Lean.Util.FoldConsts

/-!
# `Lean.Kernel.Environment.replay`

`replay env constantMap` will "replay" all the constants in `constantMap : HashMap Name ConstantInfo` into `env`,
sending each declaration to the kernel for checking.
Declarations other than inductive types and the quotient constants are checked in parallel.

`replay` does not send constructors or recursors in `constantMap` to the kernel,
but rather checks that they are identical to constructors or recursors generated in the environment
after replaying any inductive definitions occurring in `constantMap`.

`replay` can be used either as:
* a verifier for a `Kernel.Environment`, by sending everything to the kernel, or
* a mechanism to safely transfer constants from one `Kernel.Environment` to another.

-/

namespace Lean.Kernel.Environment

namespace Replay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo
  /-- The maximum number of kernel checks in flight; unlimited if `none`. -/
  jobs? : Option Nat

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}
  /-- Pending kernel checks, in replay order, of declarations added to `env` without checking. -/
  checks : Array (Name × Task (Except Kernel.Exception Unit)) := #[]
  /-- The unfinished `checks` as of the last time `Context.jobs?` was reached. -/
  running : Array (Task (Except Kernel.Exception Unit)) := #[]
  /-- Set when replay fails, to stop the remaining checks. -/
  cancelTk : IO.CancelToken

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

def kernelExceptionToString (ex : Kernel.Exception) : IO String :=
  ex.toMessageData {} |>.toString

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError (← kernelExceptionToString ex)

/-- Waits for all pending kernel checks, throwing the first failure in replay order. -/
def waitChecks : M Unit := do
  for (name, check) in (← get).checks do
    if let .error ex := check.get then
      throw <| .userError s!"while replaying declaration '{name}':\n{← kernelExceptionToString ex}"

/-- Blocks while `jobs` kernel checks are running. -/
def waitForJob (jobs : Nat) : M Unit := do
  while (← get).running.size ≥ jobs do
    let t :: ts := (← get).running.toList | return
    discard <| IO.waitAny (t :: ts)
    let running ← (← get).running.filterM fun t => return !(← IO.hasFinished t)
    modify fun s => { s with running }

/--
Adds a declaration.

Inductive types and the quotient constants are checked immediately, as the kernel derives further
constants from them. Any other declaration is added without checking, and is checked in a separate
task against the environment preceding it, which is the environment a sequential replay checks it
in. `waitChecks` reports the failures of these tasks. With `jobs? = some 1`, every declaration is
checked immediately.
-/
def addDecl (name : Name) (d : Declaration) : M Unit := do
  let env := (← get).env
  let jobs? := (← read).jobs?
  if d matches .inductDecl .. | .quotDecl || jobs? == some 1 then
    match env.addDeclCore 0 0 d (cancelTk? := none) with
    | .ok env => modify fun s => { s with env }
    | .error ex => throwKernelException ex
  else
    if let some jobs := jobs? then
      waitForJob jobs
    let cancelTk := (← get).cancelTk
    let check := Task.spawn fun _ => (env.addDeclCore 0 0 d (cancelTk? := cancelTk)).map fun _ => ()
    match env.addDeclWithoutChecking d with
    | .ok env =>
      modify fun s => { s with
        env, checks := s.checks.push (name, check)
        running := if jobs?.isSome then s.running.push check else s.running }
    | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo   info =>
          addDecl name (Declaration.defnDecl   info)
        | .thmInfo    info =>
          -- Ignore duplicate theorems. This code is identical to that in `finalizeImport` before it
          -- added extended duplicates support for the module system, which is not relevant for us
          -- here as we always load all .olean information. We need this case *because* of the module
          -- system -- as we have more data loaded than it, we might encounter duplicate private
          -- theorems where elaboration under the module system would have only one of them in scope.
          if let some (.thmInfo info') := (← get).env.find? ci.name then
            if info.name == info'.name &&
              info.type == info'.type &&
              info.levelParams == info'.levelParams &&
              info.all == info'.all
            then
              return
          addDecl name (Declaration.thmDecl    info)
        | .axiomInfo  info =>
          addDecl name (Declaration.axiomDecl  info)
        | .opaqueInfo info =>
          addDecl name (Declaration.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          -- Only the members of `info.all` are sent to the kernel, so `name` must be among them.
          unless info.all.contains name do
            throw <| .userError s!"inductive type '{name}' is not listed in its own `all` field"
          let all ← info.all.mapM fun n => do
            let some (ConstantInfo.inductInfo val) := (← read).newConstants[n]?
              | throw <| .userError s!"'{n}', listed in the `all` field of '{name}', is not a stored inductive type"
            pure val
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun val => do
            pure (val, ← val.ctors.mapM fun n => do
              let some ci@(ConstantInfo.ctorInfo _) := (← read).newConstants[n]?
                | throw <| .userError s!"'{n}', listed as a constructor of '{val.name}', is not a stored constructor"
              pure ci)
          -- Make sure we are really finished with the other types and the constructors.
          for (val, ctors) in ctorInfo do
            replayConstants (ConstantInfo.inductInfo val).getUsedConstantsAsSet
            for ctor in ctors do
              replayConstants ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨val, ctors⟩ =>
            { name := val.name
              type := val.type
              ctors := ctors.map fun ci => { name := ci.name, type := ci.type }
              isImpredicative := val.isImpredicative
              isK := val.isK
              hasProjections := val.hasProjections
              hasEta := val.hasEta
              hasLargeElim := val.hasLargeElim }
          addDecl name (Declaration.inductDecl lparams nparams types false)
          -- The kernel computes the remaining fields (`numIndices`, `isRec`, ...) itself;
          -- the stored values must agree with them.
          for val in all do
            unless (← get).env.find? val.name == some (.inductInfo val) do
              throw <| .userError s!"Invalid inductive type {val.name}"
        -- We postpone checking constructors,
        -- and at the end make sure they are identical
        -- to the constructors generated when we replay the inductives.
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        -- Similarly we postpone checking recursors.
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          -- The kernel adds all four quotient constants at once, so none of them may be added again.
          let quotNames := Declaration.quotDecl.getNames
          unless quotNames.contains name do
            throw <| .userError s!"'{name}' is not a quotient constant"
          for n in quotNames do
            modify fun s => { s with remaining := s.remaining.erase n, pending := s.pending.erase n }
          -- `Quot.lift` and `Quot.ind` have types that reference `Eq`,
          -- so we need to ensure `Eq` is replayed before adding the quotient declaration.
          replayConstant `Eq
          addDecl name (Declaration.quotDecl)
          for n in quotNames do
            if let some ci := (← read).newConstants[n]? then
              unless (← get).env.find? n == some ci do
                throw <| .userError s!"Invalid quotient constant {n}"
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| .userError s!"while replaying declaration '{name}':\n{ex}"

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end Replay

open Replay

/--
"Replay" some constants into a `Kernel.Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed inductive types, recursors or constructors,
or if a key of `newConstants` differs from the name of the constant stored under it.

At most `jobs?` declarations are checked in parallel, with no limit other than the number of worker
threads if it is `none`. `some 1` checks declarations one after another on the calling thread.
-/
public def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment)
    (jobs? : Option Nat := none) : IO Kernel.Environment := do
  for (n, ci) in newConstants.toList do
    -- Constructors and recursors are checked by their own name after replay, so an entry
    -- under a different key would otherwise never be checked.
    unless n == ci.name do
      throw <| .userError s!"declaration '{ci.name}' is stored under the name '{n}'"
  -- We skip unsafe constants, and also partial constants.
  -- Dropping them from the map, not just from `remaining`, makes an `unsafe` constructor or
  -- recursor of a safe inductive type count as missing, rather than escape comparison with the
  -- one the kernel generates.
  let newConstants := newConstants.filter fun _ ci => !ci.isUnsafe && !ci.isPartial
  let remaining : NameSet := newConstants.fold (init := ∅) fun s n _ => s.insert n
  let cancelTk ← IO.CancelToken.new
  let (_, s) ← StateRefT'.run (s := { env, remaining, cancelTk }) do
    ReaderT.run (r := { newConstants, jobs? }) do
      try
        try
          -- The kernel reduces the bytes of a string literal to a byte array literal, and the data of
          -- a byte array literal to `Array.mk [UInt8.ofNat n, ...]`, so these constants are needed to
          -- check any declaration that reduces a string or byte array literal, but
          -- `getUsedConstants` does not report them (`leanexport` exports them for the same reason).
          -- Replay them (if present) before anything else.
          replayConstant ``String
          replayConstant ``ByteArray
          replayConstant ``UInt8.ofNat
          for n in remaining do
            replayConstant n
        finally
          -- Also on failure, as an earlier declaration whose check is still pending may be the
          -- actual cause, in which case its failure is the one thrown.
          waitChecks
        checkPostponedConstructors
        checkPostponedRecursors
      finally
        cancelTk.set
  return s.env

end Kernel.Environment

@[deprecated Kernel.Environment.replay +typeChanged (since := "2026-07-14")]
public def Environment.replay (newConstants : Std.HashMap Name ConstantInfo) (env : Environment) :
    IO Environment := do
  return .ofKernelEnv (← env.toKernelEnv.replay newConstants)
