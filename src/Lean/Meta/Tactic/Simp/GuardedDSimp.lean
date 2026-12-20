/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import Lean.Meta.Tactic.Simp.Types
import Init.While
public section
namespace Lean.Meta.Simp.Guarded

/-!
# The walk of `dsimp` under `backward.dsimp.preventMistypedInstances true`

Under the option `backward.dsimp.preventMistypedInstances true`, `dsimp` must reject rewrites of
application arguments that leave dependent instance arguments unrepairably mistyped. By
"unrepairably mistyped", we mean that the instance's type is not the expected one, up to instance
transparency, and the instance is also not definitionally equal to the canonical one of the expected
type, at implicit transparency.

Checking for mistyped instances after every single rewrite can be expensive, and mistyped instances
are assumed to be the exception. So `dsimp` first applies many rewrites to an application and checks
at the end whether it caused mistyped instances.
Only if there are mistyped instances, `dsimp` repeats its work on the affected application
subterm, but this time refusing all individual rewrites, including inside of deeper subterms,
that would leave an instance of the application mistyped.

`dsimp` normally walks through a term with `Meta.transformWithCache`. In order to make the
additional check possible, `dsimp` relies on a more specialized implementation,
`guardedTransformWithCache`, which is provided in this module. During the visits, `dsimp` maintains
a guard function, which scans all surrounding applications for mistyped instances. A term has a
guard only if an enclosing application is in its pessimistic second pass, or if `simp` passed a
guard for an argument of its congruence step (see `dsimpArg`).

The implementation uses heuristics to decide when to proceed optimistically vs. pessimistically.
The optimistic heuristics are much cheaper because they do not need to re-check all the surrounding
instance arguments after every single rewrite, and rewrites can only be cached in the absence of
guards.
The optimistic heuristics are also the reason why `dsimp` sometimes accepts joint rewrites as long
as they together leave no mistyped instances, while refusing such joint rewrites in other cases
if the individual rewrites would leave mistyped instances around.
-/

/--
Runs `step` on `e` under the guard of `e`, if there is one, and checks every result that differs
from `e`.

If the guard refuses a result that `drewritePre` or `drewritePost` produced with a theorem, the step
runs again and continues with the next theorem (see `State.lastRewrite?`). The result of a
`dsimproc` or of a reduction is refused as a whole.
-/
def guardedStep (guard? : Option StepGuard) (step : DSimproc) : DSimproc := fun e => do
  let some guard := guard? | step e
  let mut resume? : Option (Nat × Nat) := none
  repeat
    modify fun s => { s with resumeRewrite? := resume?, lastRewrite? := none }
    let r ← step e
    modify fun s => { s with resumeRewrite? := none }
    let eNew := match r with
      | .done eNew | .visit eNew => eNew
      | .continue eNew? => eNew?.getD e
    if eNew == e then return r
    let thm? := (← get).lastRewrite?
    let how ← match thm? with
      | some (_, _, origin) => pure m!"with {← ppOrigin origin} "
      | none => pure m!""
    if ← admitsStep guard e eNew how then return r
    -- If the guard refuses a rewrite, point `resume?` to the last tried theorem, so that
    -- the next step in this loop continues trying lemmas where we left off.
    let some (j, i, _) := thm? | return .continue
    if resume?.any fun (j', i') => j < j' || (j == j' && i <= i') then return .continue
    resume? := some (j, i)
  return .continue

/-- The parameters of `guardedTransformWithCache`. -/
private structure Walk where
  pre           : Option StepGuard → DSimproc
  post          : Option StepGuard → DSimproc
  usedLetOnly   : Bool
  skipInstances : Bool

private abbrev WalkM := MonadCacheT ExprStructEq Expr SimpM

/--
Runs `x`, the visit below a binder, with an empty cache if the binder added a local instance, and
restores the cache afterwards. The guard runs instance synthesis, so a result of the walk can depend
on the local instances, while the cache uses only the term as its key.
-/
private def withCacheBelowBinder (numLocalInstances : Nat) (x : WalkM α) : WalkM α := do
  if (← getLocalInstances).size == numLocalInstances then return ← x
  let saved ← MonadHashMapCacheAdapter.getCache (α := ExprStructEq) (β := Expr)
  MonadHashMapCacheAdapter.modifyCache (α := ExprStructEq) (β := Expr) fun _ => {}
  try
    x
  finally
    MonadHashMapCacheAdapter.modifyCache (α := ExprStructEq) (β := Expr) fun _ => saved

mutual

private partial def visit (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr := do
  let some guard := guard?
    | checkCache { val := e : ExprStructEq } fun _ => visitSteps w none e
  -- If simplification without a guard yields a term that passes the guard, take that result,
  -- otherwise try again more slowly, considering the guard in every step.
  let eNew ← visit w none e
  if eNew == e then return e
  if (← guard eNew).isNone then return eNew
  visitSteps w guard? e

/-- Visits `e` step by step: `pre`, the subterms of `e`, `post`. -/
private partial def visitSteps (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr :=
  withIncRecDepth do
    (Core.checkSystem "dsimp" : MetaM Unit)
    match (← w.pre guard? e) with
    | .done e  => pure e
    | .visit e => visit w guard? e
    | .continue e? => visitChildren w guard? (e?.getD e)

private partial def visitChildren (w : Walk) (guard? : Option StepGuard) (e : Expr) :
    WalkM Expr := do
  match e with
  | .forallE ..    => visitForall w guard? #[] e
  | .lam ..        => visitLambda w guard? #[] e
  | .letE ..       => visitLet w guard? #[] e
  | .app ..        => visitApp w guard? e
  | .mdata _ b     =>
    let b ← visit w (subtermGuard guard? fun b => pure (e.updateMData! b)) b
    visitPost w guard? (e.updateMData! b)
  | .proj _ _ b    =>
    let b ← visit w (subtermGuard guard? fun b => pure (e.updateProj! b)) b
    visitPost w guard? (e.updateProj! b)
  | _              => visitPost w guard? e

private partial def visitPost (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr := do
  match (← w.post guard? e) with
  | .done e      => pure e
  | .visit e     => visit w guard? e
  | .continue e? => pure (e?.getD e)

/--
Visits the lambda telescope whose remaining part is `e`, with loose bound variables for the
binders `fvars` that the walk already entered.
-/
private partial def visitLambda (w : Walk) (guard? : Option StepGuard) (fvars : Array Expr)
    (e : Expr) : WalkM Expr := do
  match e with
  | .lam n d b c =>
    let eInst := e.instantiateRev fvars
    let dGuard? := subtermGuard guard? fun d =>
      mkLambdaFVars fvars (eInst.updateLambdaE! d eInst.bindingBody!)
    let numLocalInstances := (← getLocalInstances).size
    withLocalDecl n c (← visit w dGuard? (d.instantiateRev fvars)) fun x =>
      withCacheBelowBinder numLocalInstances <| visitLambda w guard? (fvars.push x) b
  | e =>
    let rebuild (b : Expr) := mkLambdaFVars (usedLetOnly := w.usedLetOnly) fvars b
    let b ← visit w (subtermGuard guard? rebuild) (e.instantiateRev fvars)
    visitPost w guard? (← rebuild b)

private partial def visitForall (w : Walk) (guard? : Option StepGuard) (fvars : Array Expr)
    (e : Expr) : WalkM Expr := do
  match e with
  | .forallE n d b c =>
    let eInst := e.instantiateRev fvars
    let dGuard? := subtermGuard guard? fun d =>
      mkForallFVars fvars (eInst.updateForallE! d eInst.bindingBody!)
    let numLocalInstances := (← getLocalInstances).size
    withLocalDecl n c (← visit w dGuard? (d.instantiateRev fvars)) fun x =>
      withCacheBelowBinder numLocalInstances <| visitForall w guard? (fvars.push x) b
  | e =>
    let rebuild (b : Expr) := mkForallFVars (usedLetOnly := w.usedLetOnly) fvars b
    let b ← visit w (subtermGuard guard? rebuild) (e.instantiateRev fvars)
    visitPost w guard? (← rebuild b)

private partial def visitLet (w : Walk) (guard? : Option StepGuard) (fvars : Array Expr)
    (e : Expr) : WalkM Expr := do
  match e with
  | .letE n t v b nondep =>
    let eInst := e.instantiateRev fvars
    let t := t.instantiateRev fvars
    let v := v.instantiateRev fvars
    let rebuild (t v : Expr) :=
      mkLetFVars (usedLetOnly := w.usedLetOnly) (generalizeNondepLet := false) fvars
        (eInst.updateLetE! t v eInst.letBody!)
    let t' ← visit w (subtermGuard guard? fun t => rebuild t v) t
    let v ← visit w (subtermGuard guard? fun v => rebuild t' v) v
    let numLocalInstances := (← getLocalInstances).size
    withLetDecl n t' v (nondep := nondep) fun x =>
      withCacheBelowBinder numLocalInstances <| visitLet w guard? (fvars.push x) b
  | e =>
    let rebuild (b : Expr) :=
      mkLetFVars (usedLetOnly := w.usedLetOnly) (generalizeNondepLet := false) fvars b
    let b ← visit w (subtermGuard guard? rebuild) (e.instantiateRev fvars)
    visitPost w guard? (← rebuild b)

/--
Visits the application `e` in up to two passes.

In the first pass, `dsimp` visits the head and the arguments without the check of `e` itself, and
then checks the instance arguments of the new application once (`checkInstanceArgs`). If that check
fails, the second pass starts again from the old head and arguments (see `visitAppGuarded`).

The guard passed to `visitApp` is used in its first pass, too. So `dsimp` usually finds the refused
rewrite with that guard alone, and `e` needs no second pass. This matters for the cost: in the
second pass, the guards contain the check of `e` in addition to the checks of the enclosing
applications.
-/
private partial def visitApp (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr :=
  e.withApp fun f args => do
    let infos := (← getFunInfoNArgs f args.size).paramInfo
    let refusal? := (← getThe Simp.State).refusal?
    -- First pass: optimistically descend into the head and the arguments, one after the other,
    -- honoring `guard?` but ignoring mistyped instance arguments of the currently visited
    -- application.
    -- Only in the end do we check for mistyped instance arguments at the current level.
    let fNew ← visit w (← appGuard guard? f args none (check := false)) f
    let infosNew ← if fNew == f then pure infos else pure (← getFunInfoNArgs fNew args.size).paramInfo
    let mut argsNew := args
    for i in *...args.size do
      if w.skipInstances && infosNew[i]?.any (·.isInstance) then continue
      let guard? ← appGuard guard? fNew argsNew (some i) (check := false)
      argsNew := argsNew.set! i (← visit w guard? args[i]!)
    -- If we refused some lemmas due to `guard?` and still made some progress, it is possible that
    -- some of the refused lemmas would now apply. This is detected and handled at a higher level in
    -- the call stack, via the loop in `visitAppGuarded`.
    let hasInstances (infos : Array ParamInfo) := args.size > infos.size || infos.any couldBeInstanceParam
    unless hasInstances infos || hasInstances infosNew do
      return ← visitPost w guard? (mkAppN fNew argsNew)
    if (fNew == f && argsNew == args) || (← checkInstanceArgs f args fNew argsNew).isNone then
      return ← visitPost w guard? (mkAppN fNew argsNew)
    -- Second pass: The first pass left mistyped instances around.
    -- The second visit finds the refusals that still stand. We fall back to applying rewrites
    -- to the head and the arguments one lemma or dsimproc at a time, ensuring that we apply
    -- exactly the lemmas that are applicable.
    modifyThe Simp.State ({ · with refusal? })
    let (f, args) ← visitAppGuarded w guard? f args
    visitPost w guard? (mkAppN f args)

/--
Visits the head `f` and the arguments `args` of an application when the
more optimistic first pass, which only checked for mistyped instances at the currently visited
application's level after applying all lemmas together, failed.

This pessimistic second pass tries again, passing along a guard that also checks for mistyped
instances at the level of the current application.

If `dsimp` refused a rewrite during a round and the head or an argument changed, it visits them
again, because the refused rewrite can be admissible now. The refusals of deeper visits count too,
for example those in the first pass of a nested application.
-/
private partial def visitAppGuarded (w : Walk) (guard? : Option StepGuard) (f : Expr)
    (args : Array Expr) : WalkM (Expr × Array Expr) := do
  let mut f := f
  let mut args := args
  let mut again := true
  while again do
    let numRefused := (← getThe Simp.State).numRefused
    let refusal? := (← getThe Simp.State).refusal?
    let fOld := f
    let argsOld := args
    f ← visit w (← appGuard guard? f args none (check := true)) f
    let infos := (← getFunInfoNArgs f args.size).paramInfo
    for i in *...args.size do
      if w.skipInstances && infos[i]?.any (·.isInstance) then continue
      let check := infos[i]?.any couldBeInstanceParam || couldHaveInstanceDeps infos args.size i
      args := args.set! i (← visit w (← appGuard guard? f args (some i) check) args[i]!)
    -- A rewrite that `dsimp` kept in this round can make a refused one admissible.
    again := (← getThe Simp.State).numRefused > numRefused && (f != fOld || args != argsOld)
    -- The next round finds the refusals that still stand.
    if again then modifyThe Simp.State ({ · with refusal? })
  return (f, args)

end

/--
`Meta.transformWithCache` for `dsimp` under `backward.dsimp.preventMistypedInstances`. `pre` and
`post` receive the guard of the term that they are called on, and `guard?` is the guard of `input`.
-/
def guardedTransformWithCache (input : Expr) (cache : Std.HashMap ExprStructEq Expr)
    (pre post : Option StepGuard → DSimproc) (guard? : Option StepGuard := none)
    (usedLetOnly := false) (skipInstances := false) :
    SimpM (Expr × Std.HashMap ExprStructEq Expr) :=
  StateRefT'.run (visit { pre, post, usedLetOnly, skipInstances } guard? input) cache

end Lean.Meta.Simp.Guarded
