/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import Lean.Meta.Tactic.Simp.Types
public section
namespace Lean.Meta.Simp

/-!
# Instance arguments after definitional rewrites (`backward.dsimp.preventMistypedInstances`)

When `simp` or `dsimp` rewrites an argument of an application definitionally, an instance argument
whose type depends on that argument can stop matching its expected type at `.instances`
transparency. This module keeps such instance arguments usable.

`fixInstanceArgs` runs after every rebuild of an application whose arguments changed. It checks the
affected instance arguments from left to right and adopts a resynthesized instance where the old one
no longer matches. Most applications need nothing else.

If an instance argument does not match and has no usable replacement, `revertDependencies` puts back
the changed arguments that its type depends on. This refuses all rewrites in these arguments. Then
the check runs again.
-/

/-- The binder domain of the `j`-th argument of `fType`, instantiated with `args[0..j-1]`. -/
private def instantiatedBinderDomain? (fType : Expr) (args : Array Expr) (j : Nat) :
    MetaM (Option Expr) := do
  let mut t := fType
  for i in *...j do
    t ← whnfD t
    let .forallE _ _ b _ := t | return none
    t := b.instantiate1 args[i]!
  t ← whnfD t
  let .forallE _ d _ _ := t | return none
  return some d

/--
Whether the argument described by `info` can hold an instance that the check compares. Explicit
arguments count as well, because `ParamInfo.isInstance` excludes explicit binders. Whether their
type is a class is decided once the binder domain is instantiated.
-/
private def isCandidate (info : ParamInfo) : Bool :=
  info.isInstance || info.binderInfo.isExplicit

/-- An instance argument that does not match its expected type and has no usable replacement. -/
structure BrokenInstanceArg where
  /-- Its position in the application. -/
  pos : Nat
  /-- The instance argument. -/
  inst : Expr
  /-- Its type. -/
  actual : Expr
  /-- The type it is expected to have. -/
  expected : Expr

/-- The outcome of checking one instance argument. -/
private inductive InstanceArgFix where
  | keep
  | adopt (inst : Expr)
  | broken (b : BrokenInstanceArg)

/--
Checks the `j`-th argument of `f` against its binder domain, instantiated with `args`: keep it if it
matches at `.instances` transparency (binder types of instance families excepted, see
`isInstanceTypeDefEq`), or if its type is not a class or is exempted by
`toleratesMistypedInstanceType`.
Otherwise synthesize an instance of the domain and adopt it if it is definitionally equal to the
current argument at `.implicit` transparency (at `.default` under
`backward.isDefEq.respectTransparency false`), as `isDefEq` compares instance-implicit arguments.
-/
private def fixInstanceArg (fType : Expr) (info : ParamInfo) (args : Array Expr) (j : Nat) :
    MetaM InstanceArgFix := do
  let some expected ← instantiatedBinderDomain? fType args j | return .keep
  match ← isClass? expected with
  | some className => if (← toleratesMistypedInstanceType className expected) then return .keep
  | none => unless info.isInstance do return .keep
  let inst := args[j]!
  let actual ← inferType inst
  if ← withNewMCtxDepth <| (try isInstanceTypeDefEq expected actual catch _ => pure false) then
    return .keep
  withNewMCtxDepth do
    let some inst' ← (try
        match ← trySynthInstance expected with
        | .some v => pure (some v)
        | _ => pure none
      catch _ => pure none)
      | return .broken { pos := j, inst, actual, expected }
    let mode := if (← getOptionFlags).respectTransparency then .implicit else .default
    if ← withTransparency mode <| isDefEqGuarded inst inst' then
      return .adopt inst'
    return .broken { pos := j, inst, actual, expected }

/--
Checks, from left to right, the candidate instance arguments of `f` that depend on a position marked
in `changed`, and adopts resynthesized instances. An adopted instance counts as changed itself, so
later instance arguments that depend on it are checked as well. Returns the new arguments, or the
first instance argument without a usable replacement.

Adoptions only affect positions further right, which the same pass reaches later, so one pass
suffices.
-/
def fixInstanceArgs (e fType : Expr) (infos : Array ParamInfo) (args : Array Expr)
    (changed : Array Bool) : MetaM (Except BrokenInstanceArg (Array Expr)) := do
  let n := min infos.size args.size
  let mut args := args
  let mut changed := changed
  for j in *...n do
    let info := infos[j]!
    unless isCandidate info && info.backDeps.any (fun i => changed[i]?.getD false) do continue
    match ← fixInstanceArg fType info args j with
    | .keep => pure ()
    | .adopt inst' =>
      if inst' != args[j]! then
        trace[Meta.Tactic.simp.mistypedInstances] "adopted resynthesized instance \
          in{indentExpr e}\nold instance{indentExpr args[j]!}\nnew instance{indentExpr inst'}"
        args := args.set! j inst'
        changed := changed.set! j true
    | .broken b => return .error b
  return .ok args

/--
Warns once per `simp` call about a refused rewrite, unless `warning.simp.mistypedInstance` is off.
-/
private def warnRefusal (msg : MessageData) : SimpM Unit := do
  unless (← get).resynthWarned do
    modify fun s => { s with resynthWarned := true }
    if warning.simp.mistypedInstance.get (← getOptions) then
      logWarning <| msg ++ .note m!"Disable this warning with `set_option \
        warning.simp.mistypedInstance false`, or the whole check with `set_option \
        backward.dsimp.preventMistypedInstances false`."

/--
Puts back the original values of the changed arguments that the type of the instance argument at
`pos` depends on, and of the instance arguments that depend on a position put back. Only puts back
arguments that are definitionally equal to their original values, because the proof of the enclosing
rewrite is only valid for those. Returns the new arguments and the positions of the dependencies put
back.
-/
private def revertDependencies (infos : Array ParamInfo) (origArgs args : Array Expr) (pos : Nat) :
    MetaM (Array Expr × Array Nat) := do
  let n := min infos.size args.size
  let putBack (args : Array Expr) (i : Nat) : MetaM (Option (Array Expr)) := do
    if args[i]! != origArgs[i]! &&
        (← withNewMCtxDepth <| withDefault <| isDefEqGuarded args[i]! origArgs[i]!) then
      return some (args.set! i origArgs[i]!)
    return none
  let mut args := args
  let mut reverted : Array Nat := #[]
  for i in infos[pos]!.backDeps do
    if i < n then
      if let some args' ← putBack args i then
        args := args'
        reverted := reverted.push i
  for k in *...n do
    let info := infos[k]!
    unless isCandidate info && info.backDeps.any reverted.contains do continue
    unless info.isInstance || (← isClass? (← inferType origArgs[k]!)).isSome do continue
    if let some args' ← putBack args k then
      args := args'
  return (args, reverted)

/--
Keeps the instance arguments of the application `orig` usable after its arguments changed to those
of `new`. If an instance argument has no usable replacement, puts back the changed arguments that
its type depends on and checks again.

`dsimp` calls it on every application that it rebuilds. All changes are definitional, so a proof
of `orig = new` remains valid for the result.
-/
def preventMistypedInstances (orig new : Expr) : SimpM Expr := do
  unless (← readThe Simp.Context).resynthInstances do return new
  unless orig.isApp && new.isApp && new.getAppNumArgs == orig.getAppNumArgs do return new
  let origArgs := orig.getAppArgs
  let newArgs := new.getAppArgs
  if origArgs == newArgs then return new
  let f := new.getAppFn
  let infos := (← getFunInfoNArgs f newArgs.size).paramInfo
  let fType ← inferType f
  let changedFrom (args : Array Expr) :=
    (Array.range args.size).map fun i => args[i]! != origArgs[i]!
  let mut args := newArgs
  -- Every round puts back at least one argument. The bound covers instance arguments that depend on
  -- each other, whose adoption and putting back could otherwise alternate.
  for _ in *...(args.size + 1) do
    match ← fixInstanceArgs orig fType infos args (changedFrom args) with
    | .ok fixed => return mkAppN f fixed
    | .error b =>
      let (args', reverted) ← revertDependencies infos origArgs args b.pos
      if reverted.isEmpty then return mkAppN f args
      trace[Meta.Tactic.simp.mistypedInstances] "put back arguments in{indentExpr orig}\n\
        instance argument{indentExpr b.inst}\nhas type{indentExpr b.actual}\n\
        but is expected to have type{indentExpr b.expected}"
      let simplified := reverted.map fun i => m!"{indentExpr origArgs[i]!}\nto{indentExpr args[i]!}"
      let what := if h : simplified.size = 1 then m!"the argument{simplified[0]}"
        else m!"the arguments" ++ MessageData.joinSep simplified.toList m!"\nand"
      warnRefusal m!"The simplifier did not simplify {what}\ninside{indentExpr orig}\nbecause \
        the instance argument{indentExpr b.inst}\nwould then not have the expected type at \
        `.instances` transparency, and no usable replacement instance was found."
      args := args'
  return mkAppN f args

/-- `preventMistypedInstances` for the result `r` of simplifying the application `e` with `simp`. -/
def preventMistypedInstancesInResult (e : Expr) (r : Result) : SimpM Result := do
  let eNew ← preventMistypedInstances e r.expr
  if eNew == r.expr then return r
  if eNew == e then return { expr := e }
  return { r with expr := eNew }

/--
Returns `pre` and `post` for `dsimp`'s walk through a term with `Meta.transformWithCache`, such that
`post` first runs `preventMistypedInstances` on every application that the walk rebuilt. Returns
`pre` and `post` unchanged if `backward.dsimp.preventMistypedInstances` is off.

`post` receives only the rebuilt application. So the new `pre` records the original application,
and the new `post` takes it back. This relies on the order in which `transformWithCache` calls the
steps: after `pre` returns `.continue` for an application, the walk visits its children, rebuilds
it, and calls `post` exactly once with the rebuilt application. `post` receives an application in
no other case, and a cache hit skips both steps.
-/
def preventMistypedInstancesSteps (pre post : DSimproc) : SimpM (DSimproc × DSimproc) := do
  unless (← readThe Simp.Context).resynthInstances do return (pre, post)
  let origApps ← IO.mkRef (#[] : Array Expr)
  let pre' : DSimproc := fun e => do
    let step ← pre e
    if let .continue e? := step then
      let e := e?.getD e
      if e.isApp then origApps.modify (·.push e)
    return step
  let post' : DSimproc := fun e => do
    unless e.isApp do return (← post e)
    let apps ← origApps.get
    let some orig := apps.back? | post e
    origApps.set apps.pop
    post (← preventMistypedInstances orig e)
  return (pre', post')

end Lean.Meta.Simp
