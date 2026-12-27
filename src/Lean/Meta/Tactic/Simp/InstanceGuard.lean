/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import Lean.Meta.SynthInstance
public section
namespace Lean.Meta.Simp.Guarded

/-!
# Guards against mistyped instance arguments (`backward.dsimp.preventMistypedInstances`)

When `simp` or `dsimp` rewrites an argument of an application definitionally, an instance argument
whose type depends on that argument can become mistyped: its type then agrees with its expected
type only above `.instances` transparency. Here, an instance of a propositional class or of a class
marked `@[tolerate_mistyped_instances]` never counts as mistyped (see
`toleratesMistypedInstanceType`).

An instance argument is *usable* if it is not mistyped, or if instance synthesis finds an instance
of the expected type that is definitionally equal to it at `.implicit` transparency. When `isDefEq`
assigns an instance metavariable, it accepts a mistyped instance under the same condition
(see `synthInstanceTypedMVarAndUnify`).

With the option, `simp` and `dsimp` refuse every definitional rewrite after which an instance
argument that was usable is not usable any more. They never change an instance argument for this
purpose.

A `StepGuard` makes this decision for the term at one position: it rebuilds the enclosing
applications with the proposed term and checks their instance arguments. `dsimp` builds the guard
for a subterm from the guard of the enclosing term while it walks through a term (see
`Simp.GuardedDSimp`).
-/

/--
Decides whether the term at one position may be replaced by the given term. Returns `none` if so,
and the reason for the refusal otherwise.
-/
abbrev StepGuard := Expr → MetaM (Option MessageData)

/--
Whether `inst` is usable at a position that expects an instance of type `expected`: either its type
agrees with `expected` at `.instances` transparency, or instance synthesis finds an instance of
`expected` that is definitionally equal to `inst` at `.implicit` transparency (`.default` under
`backward.isDefEq.respectTransparency false`).
-/
private def isUsableInstance (expected inst : Expr) : MetaM Bool := do
  let actual ← inferType inst
  if ← withNewMCtxDepth <| (try isInstanceTypeDefEq expected actual catch _ => pure false) then
    return true
  withNewMCtxDepth do
    let some inst' ← (try
        match ← trySynthInstance expected with
        | .some v => pure (some v)
        | _ => pure none
      catch _ => pure none)
      | return false
    let mode := if (← getOptionFlags).respectTransparency then .implicit else .default
    withTransparency mode <| isDefEqGuarded inst inst'

/--
An object that allows for iterating through the instantiated expected types of a
function type's binders, under given arguments, lazily instantiating only when it is necessary.
-/
private structure TypeCursor where
  /--
  The type that remains of the function type after the binders of the arguments before `pos` were
  peeled off. It has loose bound variables for the arguments at the positions `start...pos`.
  -/
  type  : Expr
  /-- The arguments of the function. -/
  args  : Array Expr
  /-- The position of the first argument that `type` still has a loose bound variable for. -/
  start : Nat := 0
  /-- The position of the next argument. -/
  pos   : Nat := 0

/--
The binder of the next argument: its domain, instantiated with the earlier arguments, its binder
info, and the cursor for the argument after it.
-/
private def TypeCursor.next? (c : TypeCursor) :
    MetaM (Option (Expr × BinderInfo × TypeCursor)) := do
  if let .forallE _ d b bi := c.type then
    return some (d.instantiateRevRange c.start c.pos c.args, bi,
      { c with type := b, pos := c.pos + 1 })
  let .forallE _ d b bi ← whnfD (c.type.instantiateRevRange c.start c.pos c.args) | return none
  return some (d, bi, { c with type := b, start := c.pos, pos := c.pos + 1 })

/--
Compares the application `f args` with `f' args'`, which has the same number of arguments. Returns
`none` if every instance argument that is usable in `f args` is usable in `f' args'`, and otherwise
a description of the first instance argument that is not.

An instance argument is an argument of class type whose binder is not explicit.
-/
def checkInstanceArgs (f : Expr) (args : Array Expr) (f' : Expr) (args' : Array Expr) :
    MetaM (Option MessageData) := do
  let mut c : TypeCursor := { type := ← inferType f, args }
  let mut c' : TypeCursor :=
    { type := ← if f == f' then pure c.type else inferType f', args := args' }
  for j in *...args.size do
    let some (d, _, cNext) ← c.next? | return none
    let some (d', bi, cNext') ← c'.next? | return none
    c := cNext
    c' := cNext'
    let inst := args[j]!
    let inst' := args'[j]!
    if bi.isExplicit || (d == d' && inst == inst') then continue
    let some className ← isClass? d' | continue
    if ← toleratesMistypedInstanceType className d' then continue
    if ← isUsableInstance d' inst' then continue
    -- An instance argument that was not usable before does not count.
    unless ← isUsableInstance d inst do continue
    return some m!"the instance argument{indentExpr inst'}\nof{indentExpr (mkAppN f' args')}\n\
      would then not have the expected type{indentExpr d'}\nat `.instances` transparency, and no \
      usable replacement instance was found"
  return none

/--
Whether the parameter can take an instance argument (a non-explicit argument of class type, see
`checkInstanceArgs`). `ParamInfo.isInstance` alone misses binders such as `[i : α]` and `{i : α}`,
whose type becomes a class only through earlier arguments.
-/
def couldBeInstanceParam (info : ParamInfo) : Bool :=
  info.isInstance || info.binderInfo.isInstImplicit
    || (!info.binderInfo.isExplicit && !info.backDeps.isEmpty)

/--
Returns true at least when the type of an instance argument of an application with `numArgs`
arguments, whose head has the parameters `infos`, can depend on the argument at position `i`. This
is a cheap test that decides whether the argument needs a guard. It is `true` if the application has
more arguments than `infos` describes, because the types of the extra arguments come from the result
type of the head.
-/
def couldHaveInstanceDeps (infos : Array ParamInfo) (numArgs i : Nat) : Bool :=
  numArgs > infos.size || infos.any (start := i + 1) fun info =>
    couldBeInstanceParam info && info.backDeps.contains i

/--
The guard for a subterm of a term `e` with the guard `outer?`, where `rebuild x` is `e` with the
subterm replaced by `x`. The new guard must only be used where the local context extends the
current one, as is the case while `dsimp` visits the subterm.
-/
def subtermGuard (outer? : Option StepGuard) (rebuild : Expr → MetaM Expr) : Option StepGuard :=
  outer?.map fun outer x => do outer (← rebuild x)

/--
The guard for a part of the application `f args` with the guard `outer?`: the argument at position
`i`, or the head if `i? = none`. If `check` is set, the new guard also checks the instance
arguments of `f args` (see `checkInstanceArgs`), with the local instances of the current context.
-/
def appGuard (outer? : Option StepGuard) (f : Expr) (args : Array Expr) (i? : Option Nat)
    (check : Bool) : MetaM (Option StepGuard) := do
  let plug (x : Expr) : Expr × Array Expr :=
    match i? with
    | some i => (f, args.set! i x)
    | none => (x, args)
  unless check do
    return subtermGuard outer? fun x => let (f', args') := plug x; pure (mkAppN f' args')
  let lctx ← getLCtx
  let localInsts ← getLocalInstances
  return some fun x => do
    let (f', args') := plug x
    if let some reason ← withLCtx lctx localInsts (checkInstanceArgs f args f' args') then
      return some reason
    match outer? with
    | some outer => outer (mkAppN f' args')
    | none => return none

end Lean.Meta.Simp.Guarded
