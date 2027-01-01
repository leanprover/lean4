/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Verif.VerifiedLcnfImpure.Base.PassManager
public import Verif.VerifiedLcnfImpure.Base.LiveVars
public import Verif.VerifiedLcnfImpure.Base.DependsOn
public import Verif.VerifiedLcnfImpure.Base.PhaseExt
public import Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Lean.Compiler.LCNF.Basic

@[expose] public section

namespace Lean.Compiler.LCNF

/-!
This module implements the insertion of reset-reuse instructions into lambda pure as described in
"Counting Immutable Beans" (https://arxiv.org/pdf/1908.05647). The insertion happens before we
add low-level reference counting and other memory management related operations. In addition to the
IR specified in the paper this implementation supports join points and several operations for
unboxed data.

The algorithm attempts to identify situations where we potentially free a piece of memory and
shortly after re-allocate memory of the same shape as the memory that was just freed. It then
inserts addition instructions to attempt to reuse the memory right away instead of going through the
allocator.

For this the paper defines three functions:
- `R` (called `Decl.insertResetReuse` here) which looks for candidates that might be eligible for
  reuse. For these variables it invokes `D`.
- `D` which looks for code regions in which the target variable is dead (i.e. no longer read from),
  it then invokes `S`. If `S` succeeds it inserts a `reset` instruction to match the `reuse`
  inserted by `S`.
- `S` which looks for allocations where reusing the target variable could be useful and replaces the
  allocation instructions with `reuse` instructions, otherwise fails and returns the code unmodified.
-/

structure Context where
  /--
  Contains all variables in `cases` statements in the current path
  and variables that are already in `reset` statements when we
  invoke `insertResetReuse`.

  We use this information to prevent double-reset in code such as
  ```
  case x_i with
  | Prod.mk =>
    case x_i with
    | Prod.mk =>
    ...
  ```

  A variable can already be in a `reset` statement when we
  invoke `insertResetReuse` because we execute it with and without `relaxedReuse`.
  -/
  alreadyFound : PersistentHashSet FVarId := {}
  /--
  If `relaxedReuse = true`, then allow memory cells from different
  constructors to be reused. For example, we can reuse a `PSigma.mk`
  to allocate a `Prod.mk`. To avoid counterintuitive behavior,
  we first try `relaxedReuse := false`, and then `relaxedReuse := true`.
  -/
  relaxedReuse : Bool
  ownedness : Std.HashMap FVarId Ownedness

abbrev ReuseM := ReaderT Context CompilerM

/-- Keep final allocations that the C emitter can replace by an immutable result.
At this stage, byte arguments have not yet been boxed. -/
def isStaticReturn (info : CtorInfo) (args : Array (Arg .impure)) : CompilerM Bool := do
  unless info.size == 1 && info.usize == 0 && info.ssize == 0 do return false
  let #[.fvar x] := args | return false
  if info.cidx == 0 && (← getType x) == ImpureType.uint8 then return true
  match ← findLetValue? (pu := .impure) x with
  | some (.ctor i #[]) => return i.size == 0 && i.usize == 0 && i.ssize == 0
  | some (.lit (.nat n)) => return !Nat.isPossibleRef n
  | _ => return false

def mayReuse (c₁ c₂ : CtorInfo) : ReuseM Bool :=
  return c₁.size == c₂.size && c₁.usize == c₂.usize && c₁.ssize == c₂.ssize &&
  /- The following condition is a heuristic.
     If `relaxedReuse = false`, then we don't want to reuse cells from
     different constructors even when they are compatible
     because it produces counterintuitive behavior. -/
  ((← read).relaxedReuse || c₁.name.getPrefix == c₂.name.getPrefix)

/--
This function corresponds to `S` from the paper. Assuming that `x` is dead in `c`, `S` attempts to
find potential reuse opportunities for the memory used for `x`. If it finds them it inserts `reset`,
`reuse` pairs, otherwise returns the code unchanged.
-/
def S (x : FVarId) (info : CtorInfo) (c : Code .impure) : ReuseM (Code .impure) := do
  let w ← mkFreshFVarId
  let (c, changed) ← go w c
  if changed then
    let decl := {
      fvarId := w,
      binderName := (← mkFreshBinderName),
      type := ImpureType.tobject,
      value := .reset info.size x
    }
    modifyLCtx fun lctx => lctx.addLetDecl decl
    return .let decl c
  else
    return c
where
  go (w : FVarId) (c : Code .impure) : ReuseM (Code .impure × Bool) := do
    match c with
    | .let decl@{ value := .ctor info' ys _, .. } k =>
      if (← mayReuse info info') && !(k.isReturnOf decl.fvarId && (← isStaticReturn info' ys)) then
        let updateNecessary := info.cidx != info'.cidx
        let code := .let (← decl.update decl.type (.reuse w info' updateNecessary ys)) k
        return (code, true)
      else
        let (k, changed) ← go w k
        return (c.updateCont! k, changed)
    | .jp decl k =>
      let (value, changed) ← go w decl.value
      if changed then
        return (c.updateFun! (← decl.updateValue value) k, changed)
      else
        let (k, changed) ← go w k
        return (c.updateCont! k, changed)
    | .cases cs =>
      let result ← cs.alts.mapM fun alt => do
        let (altCode, changed) ← go w alt.getCode
        return (alt.updateCode altCode, changed)
      let (alts, altsChanged) := result.unzip
      return (c.updateAlts! alts, altsChanged.any id)
    | .returnValues .. | .return .. | .jmp .. | .unreach .. => return (c, false)
    | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ | .letValues _ _ _ k | .let _ k =>
      let (k, changed) ← go w k
      return (c.updateCont! k, changed)
    | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!
  termination_by sizeOf c

def isCtorUsing (instr : CodeDecl .impure) (x : FVarId) : Bool :=
  match instr with
  | .let { value := .ctor _ args _, .. }
  | .let { value := .reuse _ _ _ args _, .. } => args.any (·.dependsOn { x })
  | _ => false

inductive UseClassification where
  /--
  The value under scrutiny is passed as an owned argument to a function
  -/
  | ownedArg
  /--
  The value under scrutiny is used but not as an owned argument.
  -/
  | other
  /--
  The value under scrutiny is not used.
  -/
  | none

/--
Check how the variable `x` is used in `instr` if at all.
-/
def classifyUse (instr : CodeDecl .impure) (x : FVarId) : ReuseM UseClassification := do
  match instr with
  | .let { value := .fap f args _, .. } | .letValues _ f args =>
    if let some sig := ← getImpureSignature? f then
      let mut result := .none
      for arg in args, param in sig.params do
        if let .fvar y := arg then
          if y == x then
            result :=
              match result, param.borrow with
              | .ownedArg, true => .other
              | .ownedArg, false => .ownedArg
              | .other, _ => .other
              | .none, true => .other
              | .none, false => .ownedArg
      return result
    else
      if args.any (·.dependsOn { x }) then
        return .ownedArg
      else
        return .none
  | .let { value := e@(.pap ..), .. } | .let { value := e@(.fvar ..), .. } =>
    if e.dependsOn { x } then
      return .ownedArg
    else
      return .none
  | _ =>
    if instr.dependsOn { x } then
      return .other
    else
      return .none

mutual


/--
This function corresponds to `D` from the paper. It looks for positions in `c` where `x` is not live
anymore and then invokes `S` to look for reuse opportunities after these positions.
-/
def D (x : FVarId) (info : CtorInfo) (c : Code .impure) : ReuseM (Code .impure) := do
  let (c, xAlive) ← go c
  if xAlive then
    return c
  else
    S x info c
termination_by (sizeOf c, 1)
where
  /--
  Given `go c`, the resulting pair `(newC, alive)` contains the new body `newC`, and `alive = true`
  if `x` is live during any point in `c`. Once we find a subexpression with `alive = false` we can
  start to attempt reset-reuse insertion through `S`.

  Note that, in the function `D` defined in the paper, for each `let x := e; F`, `D` checks whether
  `x` is live in `F` or not. This is great for clarity but it is expensive: `O(n^2)` where `n` is
  the size of the function body.
  -/
  go (c : Code .impure) : ReuseM (Code .impure × Bool) := do
    match c with
    | .cases cs =>
      if ← c.isFVarLiveIn x then
        /- If `x` is live in `c`, we recursively process each branch. -/
        let alts ← cs.alts.mapMonoM (·.mapCodeM (D x info))
        return (c.updateAlts! alts, true)
      else
        return (c, false)
    | .jp decl k =>
      let (k, found) ← go k
      let (value, _ /- found' -/ ) ← go decl.value
      /-
      If `found' == true`, then `go k` must also have returned `(k, true)` since
      we assume the IR does not have dead join points. So, if `x` is live in `decl`,
      then it must also live in `k` since `decl` is reachable from `k` with a `jmp`.
      On the other hand, `x` may be live in `k` but dead in `decl`.
      -/
      return (c.updateFun! (← decl.updateValue value) k, found)
    | .letValues _ _ _ k | .let _ k | .sset _ _ _ _ _ k _ | .uset _ _ _ k _ =>
      let instr := c.toCodeDecl!
      if isCtorUsing instr x then
        /-
        If the scrutinee `x` (the one that is providing memory) is being
        stored in a constructor, then reuse will probably not be able to reuse memory at runtime.
        It may work only if the new cell is consumed, but we ignore this case.
        -/
        return (c, true)
      else
        let (k, found) ← go k
        if found then
          return (c.updateCont! k, true)
        else
          match (← classifyUse instr x) with
          | .ownedArg =>
            return (c.updateCont! k, true)
          | .other =>
            let k ← S x info k
            return (c.updateCont! k, true)
          | .none =>
            return (c.updateCont! k, false)
    | .returnValues .. | .return .. | .jmp .. | .unreach .. =>
      return (c, ← c.isFVarLiveIn x)
    | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!
  termination_by (sizeOf c, 0)

end

/-- Once type parameters have been erased, an arm that changes the result type may
just return the original object. Require exactly its projections in field order. -/
def reconstructsDiscr (x : FVarId) (info : CtorInfo) (code : Code .impure) : Bool := Id.run do
  if info.size == 0 || info.usize != 0 || info.ssize != 0 then return false
  let mut k := code
  let mut fields : Array (Arg .impure) := #[]
  for i in [:info.size] do
    let .let d next := k | return false
    let .oproj j y := d.value | return false
    unless i == j && y == x do return false
    fields := fields.push (.fvar d.fvarId)
    k := next
  let .let d next := k | return false
  let .ctor info' args := d.value | return false
  return info == info' && fields == args && next.isReturnOf d.fvarId

/--
This function corresponds to `R` from the paper. It searches for memory cells that could be relevant
for reuse and then invokes `D` and `S` to attempt reuse.
-/
def Code.insertResetReuse (c : Code .impure) : ReuseM (Code .impure) := do
  match c with
  | .cases cs =>
    let alreadyFound := (← read).alreadyFound.contains cs.discr
    let borrowed := (← read).ownedness.getD cs.discr .bot == .borrow
    withReader (fun ctx => { ctx with alreadyFound := ctx.alreadyFound.insert cs.discr }) do
      let alts ← cs.alts.mapM fun alt => do
        let alt ← alt.mapCodeM (·.insertResetReuse)
        match alt with
        | .ctorAlt info k =>
          if !(← read).relaxedReuse && reconstructsDiscr cs.discr info k then
            eraseCode k
            return alt.updateCode (.return cs.discr)
          if info.isScalar || alreadyFound || borrowed then
            -- If `alreadyFound`, then we don't try to reuse memory cell to avoid
            -- double reset.
            return alt
          else
            return alt.updateCode (← D cs.discr info k)
        | .default .. => return alt
      return c.updateAlts! alts
  | .jp decl k =>
    let value ← decl.value.insertResetReuse
    let decl ← decl.updateValue value
    let k ← k.insertResetReuse
    return c.updateFun! decl k
  | .letValues _ _ _ k | .let _ k | .uset _ _ _ k _ | .sset _ _ _ _ _ k _  =>
    return c.updateCont! (← k.insertResetReuse)
  | .returnValues .. | .return .. | .jmp .. | .unreach .. => return c
  | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!
termination_by sizeOf c

def Decl.insertResetReuseCore (decl : Decl .impure) : ReuseM (Decl .impure) := do
  let value ← decl.value.mapCodeM fun code => do
    let alreadyFound ←
      if (← read).relaxedReuse then
        pure (← (collectResets code).run {}).snd
      else
        pure {}
    withReader (fun ctx => { ctx with alreadyFound }) do
      code.insertResetReuse
  return { decl with value }
where
  collectResets (c : Code .impure) : StateT (PersistentHashSet FVarId) CompilerM Unit := do
    match c with
    | .let decl k =>
      if let .reset _ var := decl.value then
        modify fun s => s.insert var
      collectResets k
    | .letValues _ _ _ k | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => collectResets k
    | .jp decl k => collectResets decl.value; collectResets k
    | .cases c => c.alts.forM (collectResets ·.getCode)
    | .unreach .. | .returnValues .. | .return .. | .jmp .. => return ()
    | .inc .. | .dec .. | .setTag .. | .oset .. | .del .. => unreachable!
  termination_by sizeOf c


def Decl.insertResetReuse (decl : Decl .impure) : CompilerM (Decl .impure) := do
  /-
  We execute the reset/reuse algorithm twice. The first time, we only reuse memory cells
  between identical constructor memory cells. That is, we do not reuse a `PSigma.mk` memory cell
  when allocating a `Prod.mk` memory cell, even though they have the same layout. Recall
  that the reset/reuse placement algorithm is a heuristic, and the first pass prevents reuses
  that are unlikely to be useful at runtime. Then, we run the procedure again,
  relaxing this restriction. If there are still opportunities for reuse, we will take advantage of them.

  The second pass addresses issue #4089.
  -/
  if (← getConfig).resetReuse then
    let ownedness ← decl.analyzePropagatedBorrows
    let decl ← decl.applyOwnedness ownedness
    let decl ← decl.insertResetReuseCore |>.run { relaxedReuse := false, ownedness }
    let decl ← decl.insertResetReuseCore |>.run { relaxedReuse := true, ownedness }
    return decl
  else
    return decl

public def insertResetReuse : Pass :=
  Pass.mkPerDeclaration `resetReuse .impure Decl.insertResetReuse 0

end Lean.Compiler.LCNF
