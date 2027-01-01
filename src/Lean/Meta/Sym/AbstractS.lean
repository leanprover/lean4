/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import Lean.Meta.Sym.SymM
import Lean.Meta.Sym.ReplaceS
import Lean.Meta.Sym.MaxFVar
import Init.Omega
namespace Lean.Meta.Sym
open Lean.Meta.Sym.Internal

/--
Helper function for implementing `abstractFVars` (and possible variants in the future).
-/
@[inline] def abstractFVarsCore (e : Expr) (lctx : LocalContext)
    (maxFVar : PHashMap ExprPtr (Option FVarId))
    (minFVarId : FVarId) (toDeBruijn? : FVarId → Option Nat) : AlphaShareBuilderM Expr := do
  let minIndex := (lctx.find? minFVarId).get!.index
  replaceS' e fun e offset => do
    match e with
    | .fvar fvarId =>
      if let some bidx := toDeBruijn? fvarId then
        mkBVarS (offset + bidx)
      else
        return some e
    | .lit _ | .mvar _ | .bvar _ | .const _ _ | .sort _ =>
      /-
      Avoid `e.hasFVar` check.
      **Note**: metavariables are safe to skip because we assume their local contexts never include
      the free variables being abstracted (they were created before entering binders).
      -/
      return some e
    | _ =>
      -- Non-atomic expressions.
      if !e.hasFVar then
        -- Stop visiting: `e` does not contain free variables.
        return some e
      let some maxFVarId? := maxFVar.find? ⟨e⟩
        | return none -- maxFVar information is not available, keep visiting
      let maxIndex := (lctx.find? maxFVarId?.get!).get!.index
      if maxIndex < minIndex then
        -- Stop visiting: maximal free variable in `e` is smaller than minimal free variable being abstracted.
        return some e
      else
        -- Keep visiting
        return none

/--
Abstracts free variables `xs[start...*]` in expression `e`, converting them to de Bruijn indices.

Assumptions:
- The local context of the metavariables occurring in `e` do not include the free variables being
  abstracted. This invariant holds when abstracting over binders during pattern matching/unification:
  metavariables in the pattern were created before entering the binder, so their contexts exclude
  the bound variable's corresponding fvar.

- If `xs[start...*]` is not empty, then the minimal variable is `xs[start]`.

- Subterms whose `maxFVar` is below `minFVarId` are skipped entirely. This function does not assume
the `maxFVar` cache contains information for every subterm in `e`.
-/
public def abstractFVarsRange (e : Expr) (start : Nat) (xs : Array Expr) : SymM Expr := do
  if !e.hasFVar then return e
  if h : start < xs.size then
    let toDeBruijn? (fvarId : FVarId) : Option Nat :=
      let rec go (bidx : Nat) (i : Nat) (h : i < xs.size) : Option Nat :=
        if xs[i].fvarId! == fvarId then
          some bidx
        else if i > start then
          go (bidx + 1) (i - 1) (by omega)
        else
          none
      go 0 (xs.size - 1) (by omega)
    liftBuilderM <| abstractFVarsCore e (← getLCtx) (← get).maxFVar xs[start].fvarId! toDeBruijn?
  else
    return e

/--
Abstracts free variables `xs[0...n)` in expression `e`, converting them to de Bruijn indices:
`xs[n-1]` becomes `#0`, ..., `xs[0]` becomes `#(n-1)`. This is the `Sym` counterpart of
`Expr.abstractRange`, and it is the operation needed for the type of the binder `xs[n]` when
rebuilding a telescope.

Makes the same assumptions as `abstractFVarsRange`; the minimal variable must be `xs[0]`.
-/
public def abstractFVarsPrefix (e : Expr) (n : Nat) (xs : Array Expr) : SymM Expr := do
  if !e.hasFVar then return e
  let n := min n xs.size
  if h : 0 < n then
    have : n ≤ xs.size := Nat.min_le_right ..
    let toDeBruijn? (fvarId : FVarId) : Option Nat :=
      let rec go (bidx : Nat) (i : Nat) (h : i < n) : Option Nat :=
        if xs[i].fvarId! == fvarId then
          some bidx
        else if i > 0 then
          go (bidx + 1) (i - 1) (by omega)
        else
          none
      go 0 (n - 1) (by omega)
    liftBuilderM <| abstractFVarsCore e (← getLCtx) (← get).maxFVar xs[0].fvarId! toDeBruijn?
  else
    return e

/--
Abstracts free variables `xs` in expression `e`, converting them to de Bruijn indices.

It is an abbreviation for `abstractFVarsRange e 0 xs`.
-/
public abbrev abstractFVars (e : Expr) (xs : Array Expr) : SymM Expr := do
  abstractFVarsRange e 0 xs

/--
Similar to `mkLambdaFVars`, but uses the more efficient `abstractFVars` and `abstractFVarsPrefix`,
and makes the same assumption made by these functions.
-/
public def mkLambdaFVarsS (xs : Array Expr) (e : Expr) : SymM Expr := do
  let b ← abstractFVars e xs
  xs.size.foldRevM (init := b) fun i _ b => do
    let x := xs[i]
    let decl ← x.fvarId!.getDecl
    let type ← abstractFVarsPrefix decl.type i xs
    mkLambdaS decl.userName decl.binderInfo type b

/--
Similar to `mkForallFVars`, but uses the more efficient `abstractFVars` and `abstractFVarsPrefix`,
and makes the same assumption made by these functions.
-/
public def mkForallFVarsS (xs : Array Expr) (e : Expr) : SymM Expr := do
  let b ← abstractFVars e xs
  xs.size.foldRevM (init := b) fun i _ b => do
    let x := xs[i]
    let decl ← x.fvarId!.getDecl
    let type ← abstractFVarsPrefix decl.type i xs
    mkForallS decl.userName decl.binderInfo type b

/--
Abstracts free variables `xs[0...n)` in the proof `e`, like `abstractFVarsPrefix`. It builds the result
with the plain `Expr` constructors, because proofs stay out of the table of maximally shared terms.
It returns a subterm unchanged if the maximal free variable of the subterm (see `getMaxFVar?`)
precedes `xs[0]`.
-/
def abstractFVarsPrefixProof (e : Expr) (n : Nat) (xs : Array Expr) : SymM Expr := do
  let n := min n xs.size
  if !e.hasFVar || n == 0 then return e
  let minIndex := (← xs[0]!.fvarId!.getDecl).index
  let ys := xs.extract 0 n
  let toDeBruijn? (fvarId : FVarId) : Option Nat :=
    ys.findIdx? (·.fvarId! == fvarId) |>.map (n - 1 - ·)
  let cached (e : Expr) (offset : Nat) (k : StateT (Std.HashMap (ExprPtr × Nat) Expr) SymM Expr) :
      StateT (Std.HashMap (ExprPtr × Nat) Expr) SymM Expr := do
    if !e.hasFVar then return e
    if let some maxFVarId ← getMaxFVar? e then
      if (← maxFVarId.getDecl).index < minIndex then return e
    let key := (⟨e⟩, offset)
    if let some r := (← get)[key]? then return r
    let r ← k
    modify (·.insert key r)
    return r
  let rec visit (e : Expr) (offset : Nat) : StateT (Std.HashMap (ExprPtr × Nat) Expr) SymM Expr := do
    match e with
    | .fvar fvarId => return (toDeBruijn? fvarId).map (mkBVar <| offset + ·) |>.getD e
    | .lit _ | .mvar _ | .bvar _ | .const _ _ | .sort _ => return e
    | .app f a => cached e offset do return e.updateApp! (← visit f offset) (← visit a offset)
    | .mdata _ b => cached e offset do return e.updateMData! (← visit b offset)
    | .proj _ _ b => cached e offset do return e.updateProj! (← visit b offset)
    | .forallE _ d b _ =>
      cached e offset do return e.updateForallE! (← visit d offset) (← visit b (offset + 1))
    | .lam _ d b _ =>
      cached e offset do return e.updateLambdaE! (← visit d offset) (← visit b (offset + 1))
    | .letE _ t v b _ => cached e offset do
      return e.updateLetE! (← visit t offset) (← visit v offset) (← visit b (offset + 1))
  visit e 0 |>.run' {}

/--
The counterpart of `mkLambdaFVarsS` for proofs: it abstracts with `abstractFVarsPrefixProof` and binds
with `mkLambda`. Makes the same assumptions as `abstractFVarsRange`.
-/
public def mkLambdaFVarsProof (xs : Array Expr) (e : Expr) : SymM Expr := do
  let b ← abstractFVarsPrefixProof e xs.size xs
  xs.size.foldRevM (init := b) fun i _ b => do
    let decl ← xs[i].fvarId!.getDecl
    return mkLambda decl.userName decl.binderInfo (← abstractFVarsPrefixProof decl.type i xs) b

end Lean.Meta.Sym
