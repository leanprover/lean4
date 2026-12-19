/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import Lean.Meta.Tactic.Simp.Types
import Init.While
public section
namespace Lean.Meta.Simp

/-!
# The walk of `dsimp` under `backward.dsimp.preventMistypedInstances`

`dsimp` normally walks through a term with `Meta.transformWithCache`. Under the option, every
rewrite must pass the guard of the term that it replaces (see `Simp.InstanceGuard`), and that guard
depends on the enclosing applications. `transformWithCache` does not tell its steps where they are,
so this module has a walk of its own, `guardedTransformWithCache`. It visits the same terms in the
same order and calls the same steps, and in addition:

* It builds the guard of each subterm from the guard of the enclosing term (see `subtermGuard` and
  `appGuard`).
* At an application, it first simplifies the head and the arguments as usual, and then checks the
  instance arguments of the new application once (`checkInstanceArgs`). So rewrites that are
  admissible only together pass, for example the rewrites of the three type arguments of
  `HAdd.hAdd`.
* If that check fails, it visits the head and the arguments again from their old values, and now
  the guard of each one contains the check of the application. A visit with a guard first tries the
  complete result of `dsimp` for the visited term as one rewrite. If the guard refuses it, the walk
  goes through the term step by step and runs every step with the guard (`guardedStep`). So `dsimp`
  works step by step only on the path from the application to a refused rewrite.
* When `dsimp` refused a rewrite in the arguments of such an application and the head or an
  argument changed, it visits them again, because the refused rewrite can be admissible now.

Only a visit without a guard uses the cache of `dsimp`, because the result of a visit with a guard
depends on the guard.
-/

/--
Runs `step` on `e` under the guard of `e`, if there is one, and checks every result that differs
from `e`.

If the guard refuses a result that `drewritePre` or `drewritePost` produced with a theorem, the step
runs again and continues with the next theorem (see `State.lastRewrite?`). The result of a
`dsimproc` or of a reduction is refused as a whole.
-/
def guardedStep (guard? : Option StepGuard) (step : DSimproc) : DSimproc := fun e => do
  modify fun s => { s with lastRewrite? := none }
  let some guard := guard? | do
    let r ← step e
    modify fun s => { s with lastRewrite? := none }
    return r
  let mut last? : Option (Nat × Nat) := none
  repeat
    let r ← step e
    let eNew := match r with
      | .done eNew | .visit eNew => eNew
      | .continue eNew? => eNew?.getD e
    let thm? := (← get).lastRewrite?
    if eNew == e then
      modify fun s => { s with lastRewrite? := none }
      return r
    let how ← match thm? with
      | some (_, _, origin) => pure m!"with {← ppOrigin origin} "
      | none => pure m!""
    if ← admitsStep guard e eNew how then
      modify fun s => { s with lastRewrite? := none }
      return r
    -- A rerun continues after this theorem, so the position grows and the loop ends.
    let some (j, i, _) := thm? | break
    if last?.any fun (j', i') => j < j' || (j == j' && i <= i') then break
    last? := some (j, i)
  modify fun s => { s with lastRewrite? := none }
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
  try x finally MonadHashMapCacheAdapter.modifyCache (α := ExprStructEq) (β := Expr) fun _ => saved

mutual

private partial def visit (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr := do
  let some guard := guard?
    | checkCache { val := e : ExprStructEq } fun _ => visitSteps w none e
  -- The complete result of `dsimp` for `e` is the first candidate, as one rewrite.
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

private partial def visitApp (w : Walk) (guard? : Option StepGuard) (e : Expr) : WalkM Expr :=
  e.withApp fun f args => do
    let infos := (← getFunInfoNArgs f args.size).paramInfo
    let refusal? := (← getThe Simp.State).refusal?
    -- First without the check of this application, which then sees all rewrites together.
    let fNew ← visit w (← appGuard guard? f args none (check := false)) f
    let infosNew ← if fNew == f then pure infos else pure (← getFunInfoNArgs fNew args.size).paramInfo
    let mut argsNew := args
    for i in *...args.size do
      if w.skipInstances && infosNew[i]?.any (·.isInstance) then continue
      let guard? ← appGuard guard? fNew argsNew (some i) (check := false)
      argsNew := argsNew.set! i (← visit w guard? args[i]!)
    let hasInstances (infos : Array ParamInfo) := args.size > infos.size || infos.any isInstanceParam
    unless hasInstances infos || hasInstances infosNew do
      return ← visitPost w guard? (mkAppN fNew argsNew)
    if (fNew == f && argsNew == args) || (← checkInstanceArgs f args fNew argsNew).isNone then
      return ← visitPost w guard? (mkAppN fNew argsNew)
    -- The second visit finds the refusals that still stand.
    modifyThe Simp.State ({ · with refusal? })
    let (f, args) ← visitAppGuarded w guard? f args
    visitPost w guard? (mkAppN f args)

/--
Visits the head `f` and the arguments `args` of an application whose instance arguments do not
admit all rewrites together. Here the guard of each part contains the check of the application.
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
      let check := infos[i]?.any isInstanceParam || hasInstanceDeps infos args.size i
      args := args.set! i (← visit w (← appGuard guard? f args (some i) check) args[i]!)
    -- A rewrite that `dsimp` kept in this round can make a refused one admissible. The admission
    -- counter does not tell this, because it also counts admissions inside first passes that
    -- `visitApp` discards.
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

end Lean.Meta.Simp
