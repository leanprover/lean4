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
whose type depends on that argument can become mistyped: its type then agrees with its expected
type only above `.instances` transparency. Here, an instance of a propositional class or of a class
marked `@[tolerate_mistyped_instances]` never counts as mistyped (see
`toleratesMistypedInstanceType`).
With this module, `simp` and `dsimp` repair mistyped instance arguments, or, if that is
impossible, revert the rewrites in the arguments that they depend on.

`fixInstanceArgs` runs after every rebuild of an application whose arguments changed. It checks the
affected instance arguments from left to right and adopts a resynthesized instance where the old one
no longer matches. Most applications need nothing else.

If an instance argument is mistyped and has no usable replacement, `simp` puts back the original
values of the arguments that its type depends on, except instance arguments, and checks again. This
refuses all rewrites in these arguments. If `simp` cannot put back any of them, it keeps the
mistyped instance argument and reports it in a trace message.

Because all rewrites of an argument are reverted at once, `simp` sometimes reverts more rewrites
than necessary. We chose this approach for its simplicity, but may refine it in the future.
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

/-- A mistyped instance argument without a usable replacement. -/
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
Checks the `j`-th argument in the argument list `args` against its binder type according to the
function type `fType`. If the argument is a mistyped instance, Lean tries to synthesize an instance
of the binder's expected type and adopts it if it is definitionally equal to the current argument,
at implicit transparency (or default transparency under
`backward.isDefEq.respectTransparency false`).

Returns whether the argument is to be kept unchanged, needs to be replaced by a different instance,
or is irreparably broken.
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

If an instance argument is replaced by a resynthesized instance, that only affects positions further
right, so one left-to-right pass suffices.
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
Puts back the original values of the changed arguments that the expected type of the mistyped
instance argument at position `pos` depends on. Returns the new arguments and the positions put
back.

If `hasProof` is set, `simp` proved `orig = new` with a proof term, which stays valid only if the
new arguments are definitionally equal to the ones it was built for. So `simp` then only puts back
arguments that are definitionally equal to their original values at `.implicit` transparency. An
argument can differ when a `@[congr]` lemma rewrote it with a proof. Such a lemma usually supplies
fitting instance arguments itself, so this case is rare.

`simp` never puts back instance arguments, because an instance argument whose own dependencies keep
their rewritten values would then be mistyped itself.
-/
private def revertDependencies (infos : Array ParamInfo) (origArgs args : Array Expr) (pos : Nat)
    (hasProof : Bool) : MetaM (Array Expr × Array Nat) := do
  let n := min infos.size args.size
  let mut args := args
  let mut reverted : Array Nat := #[]
  for i in infos[pos]!.backDeps do
    unless i < n && args[i]! != origArgs[i]! do continue
    if infos[i]!.isInstance || (← isClass? (← inferType origArgs[i]!)).isSome then continue
    if hasProof then
      unless ← withNewMCtxDepth <| withTransparency .implicit <|
          isDefEqGuarded args[i]! origArgs[i]! do continue
    args := args.set! i origArgs[i]!
    reverted := reverted.push i
  return (args, reverted)

/--
Repairs the mistyped instance arguments of the application `orig` after its arguments changed to
those in `new`. If an instance argument cannot be repaired, `simp` puts back arguments that its type
depends on and checks again (see `revertDependencies`).

`dsimp` calls it on every application that it rebuilds. `hasProof` says whether `simp` proved
`orig = new` with a proof term (`true`) or definitionally (`false`).
-/
def preventMistypedInstances (orig new : Expr) (hasProof := false) : SimpM Expr := do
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
  -- Every round puts back at least one argument that is not an instance argument, and nothing
  -- changes such an argument again, so the loop ends after at most `args.size` refusals.
  for _ in *...(args.size + 1) do
    match ← fixInstanceArgs orig fType infos args (changedFrom args) with
    | .ok fixed => return mkAppN f fixed
    | .error b =>
      let (args', reverted) ← revertDependencies infos origArgs args b.pos hasProof
      if reverted.isEmpty then
        trace[Meta.Tactic.simp.mistypedInstances] "kept a mistyped instance argument \
          in{indentExpr orig}\ninstance argument{indentExpr b.inst}\nhas type\
          {indentExpr b.actual}\nbut is expected to have type{indentExpr b.expected}\n\
          because simp could not put back any argument that its type depends on"
        return mkAppN f args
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
  let eNew ← preventMistypedInstances e r.expr (hasProof := r.proof?.isSome)
  if eNew == r.expr then return r
  if eNew == e then return { expr := e }
  return { r with expr := eNew }

/--
`dsimp` walks through a term with `Meta.transformWithCache`, which calls two dsimprocs at every
node: `pre` before it visits the children of the node, and `post` after it rebuilt the node from
the new children. This function takes `dsimp`'s `pre` and `post` and returns wrapped versions, such
that `post` first runs `preventMistypedInstances` on every application that the walk rebuilt. If
`backward.dsimp.preventMistypedInstances` is off, it returns them unchanged.

`post` receives only the rebuilt application, but `preventMistypedInstances` also needs the
original one. So the wrapped `pre` pushes each application for which it lets the walk visit the
children onto a stack, and the wrapped `post` pops it. This relies on the order in which
`transformWithCache` calls the steps: after `pre` returns `.continue` for an application, the walk
visits its children, rebuilds the application, and calls `post` exactly once with it. `post`
receives an application in no other case, and a cache hit skips both steps.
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
    let some orig ← origApps.modifyGet fun apps => (apps.back?, apps.pop) | post e
    post (← preventMistypedInstances orig e)
  return (pre', post')

end Lean.Meta.Simp
