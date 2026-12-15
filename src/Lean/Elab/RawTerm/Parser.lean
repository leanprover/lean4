/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Basic
import Lean.Meta.SynthInstance
import Lean.Elab.RawTerm.Subst
import Init.While
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Constructions.SparseCasesOn
import Lean.Elab.RawTerm.Case
import Lean.Elab.RawTerm.Lexer
import Lean.Elab.RawTerm.Check
import Lean.ReservedNameAction
import Lean.Parser.Extension
import Lean.Parser.Term.Basic

/-!
# Raw terms

`raw⟦ … ⟧` is a fast, fully explicit input format for terms. Its body is read as one opaque
token and parsed by the hand-written recursive-descent parser in this file directly into an
`Expr`: no `Syntax` tree, no macro expansion, no unification, no typeclass resolution, no
coercions, no elaboration of numerals.

## Grammar

Every term is self-delimiting (application always needs parentheses, binders take exactly one
term as body), so the parser decides on the first character or keyword. Whitespace is
insignificant; `-- …` and `/- … -/` are comments. The body of `raw⟦ … ⟧` ends at the first `⟧`,
so it cannot occur anywhere inside, not even in comments; in string literals, write it as
`\u27e7`.

```
t ::= x                              local variable (raw binder, or local from the surrounding context)
    | @Foo.bar | @Foo.bar.{l, …}     constant, fully qualified, universe levels are mandatory
    | #3                             de Bruijn index (escape hatch)
    | 42 | "str" | b"bytes"          raw literals (`Expr.lit`; no `OfNat`), with the escapes of
                                     Lean's string literals (no string gaps or surrogates);
                                     `b"…"` is ASCII, `\xHH` any byte
    | (t t₁ … tₙ)                    application (n ≥ 0; `(t)` is just `t`)
    | (t t₁ … tₙ <| s s₁ … sₘ <| …)  `(t t₁ … tₙ (s s₁ … sₘ (…)))`: avoids closing parentheses
    | fun x : t => t                 also `λ`; binder groups `fun (x y : A) {z : B} [i : C] ⦃w : D⦄ => b`
    | ∀ x : t, t                     also `forall`; same binder groups
    | Prop | Type | Type.{l} | Sort.{l}
    | let x : t := t; t              `Expr.letE`
    | have x : t := t; t             non-dependent `letE`
    | proj @S i t                    `Expr.proj`
    | raw_let $m := t; t             meta-let: substituted during parsing, never in the `Expr`
    | $m                             use of a meta-let; `($m a b)` is beta-reduced if `$m` is a `fun`
    | ?h : t | ?_ : t                named hole of type `t`
    | ?(tac) : t                     hole of type `t`, solved by the tactics `tac` after parsing
    | ?[] : t                        instance of type `t`, found by typeclass resolution right away
                                     (in a meta-let's value: once, with its parameters as variables)
    | case[.{l}] t : T (returns t | motive t) { c₁ x… => t | c₂ y… => t … [| _ [h] => t] }

l ::= n | u | (max l l) | (imax l l) | (succ l) | l+n
```

* Names: `@` = global constant, bare = local, `$` = meta-let. Constants are never
  namespace-resolved. Name components can be quoted as `«…»`; numeric components are allowed.
* Meta-lets express sharing: a closed `$m` becomes one shared `Expr` pointer; an open one is
  lifted at most once per binder depth.
* `case` compiles to `I.casesOn`, and everything it needs is explicit:
  * The type of the major premise, `T = (@I.{us} params… indices…)`, is given. The inductive, its
    universe levels, parameters and indices are read off its application spine.
  * The motive is given: `returns R` for a non-dependent one with return type `R`, or
    `motive M` with the motive itself, e.g. `motive fun (i : …)… (x : T) => R`.
  * The motive's universe `l` is given as `case.{l}`; omit it if `I` only eliminates into `Prop`.

  Alternatives may come in any order; constructor names may be short (`succ`) or qualified
  (`@Nat.succ`).

  A last alternative `_ => t` makes the `case` a sparse `casesOn` (`mkSparseCasesOn`) with
  alternatives for the listed constructors, in the order written, and `t` for all others.
  `_ h => t` binds the hypothesis `h : HasNotBit mask (I.ctorIdx x)` that `x` is none of them.
* **No type inference.** The parser does no type inference, unification or normalization.
  Everything it needs is written explicitly: the types of holes and `let`s, the type of a `case`
  scrutinee, motives and universe levels. Type correctness is left to the kernel. Since terms are
  self-delimiting, a typed hole as an argument reads `(f (?h : T) x)`.
* `set_option raw.check true` kernel-checks each raw term right away. If that fails, the term is
  parsed again recording source positions and checked bottom-up in a single pass (Meta-level,
  shared `inferType` cache, all transparency), and the error is reported at the innermost
  ill-typed subterm. An error in a meta-let value is reported in its definition, unless the value
  was copied at a use (lifted under further binders, or a beta-reduced `($f …)`): then it is
  reported at the use, with a note naming the meta-let.
* Holes become synthetic-opaque goals in the local context of the enclosing binders. Binders are
  turned into free variables once (lazily) and all holes below them share that local context. The
  term contains `?n x₁ … xₙ` with `?n` delayed-assigned to the hole, built directly from the
  binder stack (what `elimMVarDeps` would produce, without its dependency analysis).

## Implementation

The parser builds terms with loose bound variables relative to
its own binder stack (no free variables, no `abstract`/`mkLambdaFVars` on the hot path). Free
variables for the binder stack are only created on demand ("materialized"), when a hole has to be
created in the right local context.

The parser does no type inference, unification or normalization: everything it needs is written
explicitly (types of holes and `let`s, the type of a `case` scrutinee, motives, universe levels).
Type correctness is left to the kernel, or checked right away with `check := true` (see `parse`).
-/

open Lean Meta

namespace Lean.Elab.RawTerm

/-- A binder on the parser's binder stack. `type` and `value?` are relative to the stack below. -/
structure Binder where
  name : Name
  type : Expr
  value? : Option Expr := none
  nondep : Bool := false
  bi : BinderInfo := .default
  /-- Stack index previously bound to `name`, restored when this binder is popped. -/
  shadowed? : Option Nat := none
  deriving Inhabited

/-- A meta-let whose value is being parsed: its name and the stack depth at its definition. -/
structure MetaLetDef where
  name : Name
  depth : Nat

structure Ctx where
  input : ByteArray
  /-- The current byte position. It changes on almost every byte read, and keeping it in a reference
  rather than in `State` makes parsing a list of literals about 10% faster. -/
  posRef : IO.Ref Nat
  /-- Byte offset of the input in the source file, for error positions. -/
  srcOffset : Nat
  allowHoles : Bool
  /-- Applied to the types (and values) of materialized binders and to hole types, e.g. Sym's
  preprocessing. Since binders are materialized once per depth, holes under the same binders
  share the preprocessed local context. -/
  prep : Expr → MetaM Expr := pure
    /-- Record the source position of every parsed subterm (to locate type errors, see `parse`). -/
  record : Bool := false
  /-- the meta-let whose value is being parsed, if any, for error messages -/
  metaLetDef? : Option MetaLetDef := none

/-- A hole `?(tac) : T`, to be solved by running `tac` after parsing. -/
public structure TacHole where
  mvarId : MVarId
  /-- the tactic sequence -/
  tac : Syntax

/-- The input for Lean's parser for the tactics of `?(tac)` holes, and the position of the raw
term's body in it. -/
structure TacInput where
  ictx : Parser.InputContext
  base : Nat

/-- A meta-let in scope. -/
structure MetaLet where
  value : Expr
  /-- the stack depth `value` is relative to -/
  depth : Nat
  /-- unique id of the definition, for `State.metaCopies` -/
  id : Nat
  /-- position of the definition, for error messages -/
  defPos : Nat

/-- An entry of `State.holeTele`: a binder's type, and for a dependent `let` its type and value
inside the `∀`. -/
structure HoleTeleEntry where
  type : Expr
  letTypeValue? : Option (Expr × Expr)
  deriving Inhabited

structure State where
  stack : Array Binder := #[]
  names : Std.HashMap Name Nat := {}
  metas : Std.HashMap Name MetaLet := {}
  /-- unique ids for meta-let definitions -/
  nextMetaId : Nat := 0
  /-- lifted copies of open meta-let values: (meta id, depth) ↦ value, so that all uses of a
  meta-let at the same depth share one `Expr` -/
  metaCopies : Std.HashMap (Nat × Nat) Expr := {}
  /-- free variables for `stack[0:fvars.size]` -/
  fvars : Array Expr := #[]
  /-- `lctxs[i]` is the local context containing `fvars[0:i]`; `lctxs.size = fvars.size + 1` -/
  lctxs : Array LocalContext
  linsts : Array LocalInstances
  holes : Array MVarId := #[]
  /-- the `?(tac)` holes -/
  tacHoles : Array TacHole := #[]
  /-- see `tacInput`; computed when first needed -/
  tacInput? : Option TacInput := none
  /-- the locals of the surrounding local context by name (the innermost one for each name),
  built on first use -/
  outerLocals : Option (Std.HashMap Name Expr) := none
  /-- for `stack[0:k]`, `depLets[k]` is the number of dependent `let` binders among them -/
  depLets : Array Nat := #[0]
  /-- for `stack[i]`, its types (and value), as they occur in the type of a hole's auxiliary
  metavariable (see `mkHole`) -/
  holeTele : Array HoleTeleEntry := #[]
  /-- the metavariables that occur in the term for the holes (`?m` itself at depth 0, otherwise
  the delayed-assigned `?n` of `?n x₁ … xₙ`), for kernel checking -/
  holeMVars : Array Expr := #[]
  /-- with `record`: source position of parsed subterms, by pointer (`keep` keeps them alive) -/
  positions : Std.HashMap USize Nat := {}
  keep : Array Expr := #[]
  /-- with `record`: copies of meta-let values made at a use (lifted under further binders, or
  beta-reduced) ↦ the meta-let's name and the position of its definition -/
  metaUses : Std.HashMap USize (Name × Nat) := {}
  /-- memoized lifting of meta-let values and beta-reduced arguments, shared by the whole parse,
  so that lifted copies of meta-lets that use each other share their lifted subterms -/
  liftCache : LiftCache := {}

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-! ## Errors -/

/-- Syntax for the source position of input position `p`, for error messages. -/
def refAt (p : Nat) : M Syntax := do
  let off := (← read).srcOffset
  return Syntax.ofRange ⟨⟨off + p⟩, ⟨off + p + 1⟩⟩

def errAt (p : Nat) (msg : MessageData) : M α := do
  throwErrorAt (← refAt p) msg

@[inline] def getPos : M Nat := do (← read).posRef.get
@[inline] def setPos (p : Nat) : M Unit := do (← read).posRef.set p

def err (msg : MessageData) : M α := do errAt (← getPos) msg

/-! ## Tokens (see `Lean.Elab.RawTerm.Lexer`) -/

/-- The result of a lexer function, or its error at its position. -/
def liftLex (r : Except LexError α) : M α :=
  match r with
  | .ok a => pure a
  | .error e => errAt e.pos (m!"{e.msg}" ++ (e.hint?.map (.hint' m!"{·}")).getD .nil)

/-- Advance by `n` bytes, then skip whitespace. -/
@[inline] def advance (n : Nat) : M Unit := do
  let inp := (← read).input
  setPos (skipWs inp ((← getPos) + n))

/-- Continue after a lexed value, skipping whitespace. -/
@[inline] def finishLexed (l : Lexed α) : M α := do
  setPos (skipWs (← read).input l.stop)
  return l.val

@[inline] def peek : M UInt8 := do return byteAt (← read).input (← getPos)

/-- Is the next token exactly the ASCII token `tok`? -/
def nextIsTok (tok : String) : M Bool := do return isTokAt (← read).input (← getPos) tok

def expectTok (tok : String) : M Unit := do
  if ← nextIsTok tok then advance tok.utf8ByteSize
  else err m!"expected `{tok}`"

/-- Is the next token the keyword `kw` (and not a longer identifier)? -/
def nextIsKw (kw : String) : M Bool := do return isKwAt (← read).input (← getPos) kw

/-- Read a binder name: an identifier or `_` (anonymous). -/
def readBinderName : M Name := do
  let inp := (← read).input
  if isUnderscoreAt inp (← getPos) then advance 1; return .anonymous
  let some n := scanNameAt? inp (← getPos) | err "expected identifier"
  finishLexed n

/-- Read a (dotted) name, or fail with `msg`. -/
def readName (msg : MessageData) : M Name := do
  let some n := scanNameAt? (← read).input (← getPos) | err msg
  finishLexed n

def readNat : M Nat := do
  let some n := scanNat (← read).input (← getPos) | err "expected numeral"
  finishLexed n

/-! ## Binder stack and materialization -/

def depth : M Nat := return (← get).stack.size

def pushBinder (b : Binder) : M Unit := do
  modify fun s =>
    let i := s.stack.size
    let shadowed? := if b.name.isAnonymous then none else s.names[b.name]?
    let names := if b.name.isAnonymous then s.names else s.names.insert b.name i
    { s with stack := s.stack.push { b with shadowed? }, names }

def popBinder : M Binder := modifyGet fun s =>
  let b := s.stack.back!
  let names :=
    if b.name.isAnonymous then s.names
    else match b.shadowed? with
      | some j => s.names.insert b.name j
      | none => s.names.erase b.name
  let stack := s.stack.pop
  let s := if s.depLets.size > stack.size + 1 then { s with depLets := s.depLets.pop } else s
  let s := if s.holeTele.size > stack.size then { s with holeTele := s.holeTele.pop } else s
  if s.fvars.size > stack.size then
    (b, { s with stack, names, fvars := s.fvars.pop, lctxs := s.lctxs.pop, linsts := s.linsts.pop })
  else
    (b, { s with stack, names })

/-- Ensure that free variables exist for `stack[0:d]`. -/
def materialize (d : Nat) : M Unit := do
  if (← get).fvars.size ≥ d then return
  let stack := (← get).stack
  -- take the arrays out of the state, so that they are extended in place
  let (fvars, lctxs, linsts) ← modifyGet fun s =>
    ((s.fvars, s.lctxs, s.linsts), { s with fvars := #[], lctxs := #[], linsts := #[] })
  let mut fvars := fvars
  let mut lctxs := lctxs
  let mut linsts := linsts
  for i in [fvars.size:d] do
    let b := stack[i]!
    let prep := (← read).prep
    let ty ← prep (b.type.instantiateRev fvars)
    let fid ← mkFreshFVarId
    let lctx := lctxs.back!
    let name := if b.name.isAnonymous then (Name.mkSimple "x✝") else b.name
    let lctx ← match b.value? with
      | some v => pure <| lctx.mkLetDecl fid name ty (← prep (v.instantiateRev fvars)) b.nondep
      | none => pure <| lctx.mkLocalDecl fid name ty b.bi
    let mut li := linsts.back!
    if b.bi.isInstImplicit then
      if let some className ← withLCtx lctx li (isClass? ty) then
        li := li.push { className, fvar := .fvar fid }
    fvars := fvars.push (.fvar fid)
    lctxs := lctxs.push lctx
    linsts := linsts.push li
  modify fun s => { s with fvars, lctxs, linsts }

/-- Run `k` in the local context of `stack[0:d]`, passing the free variables. -/
def withAt (d : Nat) (k : Array Expr → MetaM α) : M α := do
  materialize d
  let s ← get
  let xs := s.fvars.extract 0 d
  withLCtx s.lctxs[d]! s.linsts[d]! (k xs)

/-- The local of the surrounding local context named `n` (the innermost one), if any. -/
def outerLocal? (n : Name) : M (Option Expr) := do
  if let some m := (← get).outerLocals then return m[n]?
  let mut m : Std.HashMap Name Expr := {}
  for decl in (← get).lctxs[0]! do
    m := m.insert decl.userName decl.toExpr
  modify fun s => { s with outerLocals := some m }
  return m[n]?

/-- `e` (at stack depth `k`), with its references to the stack shifted for the type of a hole's
auxiliary metavariable, where each dependent `let` binder takes two binders (`∀ x, let x := v`):
a reference to `stack[j]` skips the extra binders of the dependent `let`s in `stack[j+1:k]`, and
`extra` more (for terms inside the `∀` of a dependent `let`). -/
def shiftForLets (depLets : Array Nat) (k extra : Nat) (e : Expr) : Expr :=
  -- `bvar i` refers to `stack[k - 1 - i]`; `instantiate` lifts the substituted ones under binders
  e.instantiate (Array.ofFn (n := e.looseBVarRange) fun i =>
    mkBVar (i + extra + depLets[k]! - depLets[k - i]!))

/-- The type `∀ xs, ty` of a hole's auxiliary metavariable, for `ty` at the current depth, with
`let` binders as `∀ x, let x := v; …` (see "Gruesome details" in `Lean.MetavarContext`). The
binders' parts are shifted once (and cached for as long as they are on the stack), so a hole
costs O(depth) plus the size of `ty`. -/
def holeType (ty : Expr) : M Expr := do
  let d ← depth
  let stack := (← get).stack
  -- extend the caches to the current stack, taking them out of the state to extend them in place
  let mut depLets ← modifyGet fun s => (s.depLets, { s with depLets := #[] })
  for k in [depLets.size - 1:d] do
    let b := stack[k]!
    depLets := depLets.push (depLets[k]! + if b.value?.isSome && !b.nondep then 1 else 0)
  modify fun s => { s with depLets }
  if depLets[d]! == 0 then
    -- no dependent `let`s: nothing to shift
    return stack.foldr (init := ty) fun b e =>
      .forallE b.name b.type e (if b.value?.isSome then .default else b.bi)
  let mut tele ← modifyGet fun s => (s.holeTele, { s with holeTele := #[] })
  for k in [tele.size:d] do
    let b := stack[k]!
    let inner := match b.value?, b.nondep with
      | some v, false => some (shiftForLets depLets k 1 b.type, shiftForLets depLets k 1 v)
      | _, _ => none
    tele := tele.push { type := shiftForLets depLets k 0 b.type, letTypeValue? := inner }
  modify fun s => { s with holeTele := tele }
  let mut e := shiftForLets depLets d 0 ty
  for k in (List.range d).reverse do
    let b := stack[k]!
    let { type := t, letTypeValue? } := tele[k]!
    e := match letTypeValue? with
      | some (t', v') => .forallE b.name t (.letE b.name t' v' e false) .default
      | none => .forallE b.name t e (if b.value?.isSome then .default else b.bi)
  return e

/-- The input for Lean's parser for `?(tac)` holes: the current file, if the raw term is its text
at `srcOffset`, so that the tactics get their positions (and columns) in the file; else the raw
term alone. -/
def tacInput : M TacInput := do
  if let some t := (← get).tacInput? then return t
  let ctx ← read
  let fileMap ← getFileMap
  let file := fileMap.source
  let source := String.fromUTF8! ctx.input
  let stop : String.Pos.Raw := ⟨ctx.srcOffset + ctx.input.size⟩
  let t : TacInput ←
    if h : stop ≤ file.rawEndPos ∧ String.Pos.Raw.extract file ⟨ctx.srcOffset⟩ stop == source then
      pure { ictx := { inputString := file, fileName := ← getFileName, fileMap, endPos := stop
                       endPos_valid := h.1 }
             base := ctx.srcOffset }
    else
      pure { ictx := Parser.mkInputContext source (← getFileName) (normalizeLineEndings := false)
             base := 0 }
  modify fun s => { s with tacInput? := some t }
  return t

/-- Make a hole `?name : ty` (relative to the current stack).

The hole `?m` lives in the local context of the materialized binder stack `xs` (shared by all
holes at that depth). In the term we put `?n x₁ … xₙ` (as bound variables), where `?n : ∀ xs, ty`
lives in the outer context and is delayed-assigned to `?m`. This is what `elimMVarDeps` would
produce for a synthetic opaque `?m`, but we build `?n`'s type directly from the binder stack in
O(depth), without `collectForwardDeps` and `abstract`. -/
def mkHole (name : Name) (ty : Expr) (tac? : Option Syntax := none) : M Expr := do
  unless (← read).allowHoles do err "holes are not allowed here"
  let d ← depth
  let prep := (← read).prep
  let mvar ← withAt d fun xs => do
    mkFreshExprMVar (← prep (ty.instantiateRev xs)) .syntheticOpaque name
  match tac? with
  | some tac => modify fun s => { s with tacHoles := s.tacHoles.push { mvarId := mvar.mvarId!, tac } }
  | none => modify fun s => { s with holes := s.holes.push mvar.mvarId! }
  if d == 0 then
    modify fun s => { s with holeMVars := s.holeMVars.push mvar }
    return mvar
  let auxType ← holeType ty
  let s ← get
  let aux ← mkFreshExprMVarAt s.lctxs[0]! s.linsts[0]! auxType .syntheticOpaque
    (numScopeArgs := d)
  assignDelayedMVar aux.mvarId! (s.fvars.extract 0 d) mvar.mvarId!
  modify fun s => { s with holeMVars := s.holeMVars.push aux }
  return mkAppN aux ((Array.range d).reverse.map mkBVar)

/-! ## Levels -/

partial def parseLevel : M Level := do
  let b ← peek
  let l ←
    if isDigitB b then pure (Level.ofNat (← readNat))
    else if b == 40 then -- `(`
      advance 1
      let l ←
        if ← nextIsKw "max" then advance 3; pure (mkLevelMax (← parseLevel) (← parseLevel))
        else if ← nextIsKw "imax" then advance 4; pure (mkLevelIMax (← parseLevel) (← parseLevel))
        else if ← nextIsKw "succ" then advance 4; pure (mkLevelSucc (← parseLevel))
        else err "expected `max`, `imax` or `succ`"
      expectTok ")"
      pure l
    else pure (mkLevelParam (← readName "expected universe level"))
  let mut l := l
  while (← peek) == 43 do -- `+`
    advance 1
    let n ← readNat
    for _ in [0:n] do l := mkLevelSucc l
  return l

/-- After a name, parse an optional `.{l, …}` universe list. -/
def parseLevelsOpt (afterName : Nat) : M (List Level) := do
  let inp := (← read).input
  if isTokAt inp afterName ".{" then
    setPos (skipWs inp (afterName+2))
    let mut ls := #[]
    if (← peek) != 125 then -- `}`
      ls := ls.push (← parseLevel)
      while (← peek) == 44 do -- `,`
        advance 1
        ls := ls.push (← parseLevel)
    expectTok "}"
    return ls.toList
  else
    setPos (skipWs inp afterName)
    return []

/-! ## Terms -/


def mkLambdas (bs : Array Binder) (body : Expr) : Expr :=
  bs.foldr (init := body) fun b e => .lam b.name b.type e b.bi

def mkForalls (bs : Array Binder) (body : Expr) : Expr :=
  bs.foldr (init := body) fun b e => .forallE b.name b.type e b.bi

def popBinders (n : Nat) : M (Array Binder) := do
  let mut bs := #[]
  for _ in [0:n] do bs := bs.push (← popBinder)
  return bs.reverse

/-- Look up the constructor named by `n` (short or fully qualified) of inductive `ind`. -/
def resolveCtor (ind : InductiveVal) (n : Name) : M ConstructorVal := do
  let full := if ind.ctors.contains n then n else ind.name ++ n
  unless ind.ctors.contains full do err m!"`{n}` is not a constructor of `{ind.name}`"
  getConstInfoCtor full

/-- Run `act` with the parse's `LiftCache`. -/
def withLiftCache (act : StateM LiftCache α) : M α := do
  -- take the cache out of the state, so that it is updated in place
  let c ← modifyGet fun s => (s.liftCache, { s with liftCache := {} })
  let (r, c) := act.run c
  modify fun s => { s with liftCache := c }
  return r

/-- `e.liftLooseBVars s d`, memoized in the parse's `LiftCache`. -/
def liftM (e : Expr) (d : Nat) (s := 0) : M Expr := withLiftCache (liftMemo e d s)

/-- `minorDomains`, in `M`. -/
def forallDomainsM (e : Expr) (args : Array Expr) (n : Nat) : M (Array Expr) := do
  let some doms ← withLiftCache (minorDomains e args n) | err "unexpected type of `casesOn`"
  return doms

/-- `e.headBeta`, with `betaMemo`. -/
def headBetaM (e : Expr) : M Expr := do
  let f := e.getAppFn
  if f.isLambda then withLiftCache (betaMemo f e.getAppArgs) else return e

/-- Information about the major premise of a `case`. -/
structure MajorInfo where
  ind : InductiveVal
  us : List Level
  params : Array Expr
  idxs : Array Expr
  /-- types of the index binders and the major binder, as a telescope relative to depth `d` -/
  motiveBinders : Array Binder

/-- Read the inductive, its universe levels, parameters and indices off the (explicitly given)
type `ty` of the major premise. This is purely syntactic: `ty` must be an application of an
inductive type constant. -/
def majorInfo (ty : Expr) : M MajorInfo := do
  let .const indName us := ty.getAppFn
    | err m!"case: the type of the major premise must be an inductive type applied to its \
        parameters and indices, got{indentExpr ty}"
  let some (.inductInfo ind) := (← getEnv).find? indName
    | err m!"case: `{indName}` is not an inductive type"
  let args := ty.getAppArgs
  unless args.size == ind.numParams + ind.numIndices do
    err m!"case: `{indName}` expects {ind.numParams} parameters and {ind.numIndices} indices, \
      got {args.size} arguments"
  let params := args.extract 0 ind.numParams
  let idxs := args.extract ind.numParams args.size
  let some bs ← withLiftCache (motiveBinders ind us params) | err "case: unexpected inductive type"
  return { ind, us, params, idxs, motiveBinders := bs.map fun (name, type) => { name, type } }

/-- The universe levels for `T.casesOn`: the motive's universe (given explicitly as `case.{u}`,
needed iff `T` has large elimination) followed by `T`'s levels. -/
def casesOnLevels (mi : MajorInfo) (casesInfo : ConstantInfo) (ls : List Level) :
    M (List Level) := do
  if casesInfo.levelParams.length == mi.us.length + 1 then
    let [u] := ls | err m!"`{casesInfo.name}` needs the motive's universe: `case.\{u}`"
    return u :: mi.us
  else
    unless ls.isEmpty do err m!"`{mi.ind.name}` only eliminates into `Prop`, omit the universe"
    return mi.us

/-- The sparse `casesOn` of `mi`'s inductive for the constructors `ctors` (see `mkSparseCasesOn`),
applied to `headArgs`, and the type of the catch-all's `HasNotBit` hypothesis. -/
def sparseCasesOnHead (mi : MajorInfo) (lvls : List Level) (headArgs : Array Expr)
    (ctors : Array ConstructorVal) (p : Nat) : M (Expr × Expr) := do
  if ctors.size == mi.ind.ctors.length then
    errAt p m!"all constructors of `{mi.ind.name}` have an alternative, so there is no catch-all; \
      use `case` without `_`"
  unless lvls.length == mi.us.length + 1 do
    errAt p m!"a catch-all needs `{mi.ind.name}` to eliminate into any universe"
  unless (← getEnv).contains (mkCtorIdxName mi.ind.name) do
    errAt p m!"a catch-all needs `{mkCtorIdxName mi.ind.name}`, which does not exist"
  let n ← mkSparseCasesOn mi.ind.name (ctors.map (·.name))
  let ty := (← getConstInfo n).type.instantiateLevelParams (← getConstInfo n).levelParams lvls
  let some hTy ← withLiftCache (catchAllHypType ty headArgs ctors.size)
    | errAt p m!"unexpected type of `{n}`"
  return (mkAppN (.const n lvls) headArgs, hTy)

/-- With `record`, note that `e` starts at `p`. The innermost (first recorded) position wins. -/
def recordPos (e : Expr) (p : Nat) : M Unit := do
  if (← read).record then
    modify fun s => { s with
      positions := if s.positions.contains (exprPtr e) then s.positions
        else s.positions.insert (exprPtr e) p
      keep := s.keep.push e }

/-- With `record`, note that `e` is a copy of the value of meta-let `n` (defined at `defPos`). -/
def recordMetaUse (e : Expr) (n : Name) (defPos : Nat) : M Unit := do
  if (← read).record then
    modify fun s => { s with metaUses := s.metaUses.insert (exprPtr e) (n, defPos) }

/-- The clauses `t : T returns R` / `t : T motive M` of a `case`. -/
structure Clauses where
  major : Expr
  info : MajorInfo
  motive : Expr

/-- A segment `f a₁ … aₙ` of an application `(f a₁ … aₙ <| …)`, starting at `pos`. -/
structure AppSeg where
  pos : Nat
  fn : Expr
  args : Array Expr
  deriving Inhabited

mutual

partial def parseTerm : M Expr := do
  if !(← read).record then return ← parseTermCore
  let p ← getPos
  let e ← parseTermCore
  recordPos e p
  return e

partial def parseTermCore : M Expr := do
  let inp := (← read).input
  let p ← getPos
  let b := byteAt inp p
  if b == 40 then parseApp -- `(`
  else if b == 64 then parseConst -- `@`
  else if b == 36 then parseMeta -- `$`
  else if b == 63 then parseHole -- `?`
  else if b == 35 then advance 1; return mkBVar (← readNat) -- `#`
  else if isDigitB b then return mkRawNatLit (← readNat)
  else if b == 34 then parseStrLit -- `"`
  else if isTokAt inp p "b\"" then parseByteArrayLit
  else
    let (c, n) := decodeAt inp p
    if c == '∀' then advance n; parseForall
    else if c == 'λ' then advance n; parseFun
    else if b != 0 && (isIdFirst c || c == '«') then
      let e := scanName inp p
      match substr inp p e with
      | "fun" => advance 3; parseFun
      | "forall" => advance 6; parseForall
      | "let" => advance 3; parseLet false
      | "raw_let" => advance 7; parseMetaLet
      | "have" => advance 4; parseLet true
      | "proj" => advance 4; parseProj
      | "Prop" => advance 4; return mkSort .zero
      | "Sort" => let ls ← parseLevelsOpt e; return mkSort (ls.headD .zero)
      | "Type" => let ls ← parseLevelsOpt e; return mkSort (mkLevelSucc (ls.headD .zero))
      | "case" => let ls ← parseLevelsOpt e; parseCase ls
      | _ =>
        let n := mkNameOf inp p e
        setPos (skipWs inp e)
        let s ← get
        if let some i := s.names[n]? then return mkBVar (s.stack.size - 1 - i)
        if let some x ← outerLocal? n then return x
        errAt p m!"unknown local `{n}` (use `@{n}` for constants)"
    else if b == 0 then err "unexpected end of input"
    else err m!"unexpected character `{c}`"

/-- An application `(f a₁ … aₙ)`, possibly continued with `<| g b₁ … bₘ <| …`, where everything
after `<|` up to the closing `)` is the last argument. The segments are collected first and
then combined, so that long chains (e.g. lists) need no deep recursion. -/
partial def parseApp : M Expr := do
  advance 1
  let segPos ← getPos
  let f ← parseTerm
  let args ← parseArgs
  if (← peek) == 41 then -- `)`
    advance 1
    return ← mkAppSeg segPos f args
  -- `<|`: collect the further segments
  let mut segs : Array AppSeg := #[{ pos := segPos, fn := f, args }]
  repeat
    advance 2
    let segPos ← getPos
    let f ← parseTerm
    let args ← parseArgs
    segs := segs.push { pos := segPos, fn := f, args }
    if (← peek) == 41 then break -- `)`
  advance 1
  let last := segs.back!
  let mut r ← mkAppSeg last.pos last.fn last.args
  recordPos r last.pos
  for seg in segs.pop.reverse do
    r ← mkAppSeg seg.pos seg.fn (seg.args.push r)
    recordPos r seg.pos
  return r
where
  /-- Arguments, up to `)` or `<|`. -/
  parseArgs : M (Array Expr) := do
    let mut args := #[]
    while (← peek) != 41 do -- `)`
      if (← peek) == 0 then err "expected `)`"
      if ← nextIsTok "<|" then break
      args := args.push (← parseTerm)
    return args
  /-- `(f args)` for the segment starting at `pos`; meta-lets whose value is a `fun` are
  beta-reduced when applied. -/
  mkAppSeg (pos : Nat) (f : Expr) (args : Array Expr) : M Expr := do
    let inp := (← read).input
    unless byteAt inp pos == 36 && f.isLambda do return mkAppN f args -- `$`
    let r ← withLiftCache (betaMemo f args)
    if (← read).record then
      if let some n := metaNameAt? inp pos then
        if let some m := (← get).metas[n]? then
          unless args.any (exprPtr · == exprPtr r) do recordMetaUse r n m.defPos
    return r

partial def parseConst : M Expr := do
  let p := (← getPos) + 1
  let some { val := n, stop } := scanNameAt? (← read).input p
    | errAt p "expected constant name after `@`"
  let ls ← parseLevelsOpt stop
  -- reserved names such as equation lemmas are created on first use
  if !(← getEnv).contains n && isReservedName (← getEnv) n then
    executeReservedNameAction n
  let some ci := (← getEnv).find? n | errAt p m!"unknown constant `{n}`"
  unless ci.levelParams.length == ls.length do
    errAt p m!"constant `{n}` expects {ci.levelParams.length} universe levels, got {ls.length}"
  return .const n ls

partial def parseMeta : M Expr := do
  let p := (← getPos) + 1
  let some l := scanNameAt? (← read).input p | errAt p "expected name after `$`"
  let n ← finishLexed l
  if let some m := (← get).metas[n]? then
    let d ← depth
    if !m.value.hasLooseBVars || d == m.depth then return m.value
    if let some c := (← get).metaCopies[(m.id, d)]? then return c
    let c ← withLiftCache (liftMemo m.value (d - m.depth))
    modify fun s => { s with metaCopies := s.metaCopies.insert (m.id, d) c }
    recordMetaUse c n m.defPos
    return c
  errAt p m!"unknown meta-let `${n}`"

partial def parseHole : M Expr := do
  let p ← getPos
  advance 1
  if (← peek) == 40 then return ← parseTacHole p -- `(`
  if (← peek) == 91 then return ← parseInstHole p -- `[`
  let name ← readBinderName
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this hole, use `?h : T`"
  mkHole name ty

/-- `?(tac) : T`: a hole that is solved by running the tactic sequence `tac` after parsing. The
tactics are parsed by Lean's parser (see `tacInput`), which decides where they end. -/
partial def parseTacHole (p : Nat) : M Expr := do
  advance 1 -- `(`
  let t ← tacInput
  let env ← getEnv
  let pmctx : Parser.ParserModuleContext :=
    { env, options := ← getOptions, currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
  let s := (Parser.andthenFn Parser.whitespace Parser.Tactic.tacticSeq.fn).run t.ictx pmctx
    (Parser.getTokenTable env)
    { Parser.mkParserState t.ictx.inputString with pos := ⟨t.base + (← getPos)⟩ }
  if let some (pos, _, e) := s.allErrors[0]? then
    errAt (pos.byteIdx - t.base) m!"cannot parse tactic: {toString e}"
  setPos (skipWs (← read).input (s.pos.byteIdx - t.base))
  unless (← peek) == 41 do err "expected `)` after the tactics of `?(…)`" -- `)`
  advance 1
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this hole, use `?(tac) : T`"
  mkHole .anonymous ty (tac? := some s.stxStack.back)

/-- `?[] : T`: an instance, found by typeclass resolution right away. -/
partial def parseInstHole (p : Nat) : M Expr := do
  advance 1
  expectTok "]"
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this instance, use `?[] : T`"
  let d ← depth
  -- in a meta-let's value, with a type that mentions the meta-let's parameters
  let note := match (← read).metaLetDef? with
    | some m =>
      if (List.range (d - m.depth)).any ty.hasLooseBVar then
        .note m!"`?[]` is solved once, where the meta-let `${m.name}` is defined, so its \
          parameters are variables here; if the instance depends on their values, write the \
          `?[]` where the meta-let is used, or make the instance a parameter of the meta-let."
      else .nil
    | none => .nil
  -- report a failure at the hole
  withRef (← refAt p) <| withAt d fun xs => do
    let inst ← try synthInstance (ty.instantiateRev xs) catch ex =>
      if ex.isRuntime then throw ex
      throwError m!"{ex.toMessageData}{note}"
    return (← instantiateMVars inst).abstract xs

partial def parseStrLit : M Expr := do
  return mkStrLit (← finishLexed (← liftLex (scanStrLit (← read).input (← getPos))))

partial def parseByteArrayLit : M Expr := do
  let bs ← liftLex (scanByteArrayLit (← read).input (← getPos))
  return .lit (.byteArrayVal (← finishLexed bs))

/-- Parse binder groups up to (and including) the token `term`, pushing them on the stack. -/
partial def parseBinders (term : String) : M Nat := do
  let mut n := 0
  repeat
    if (← nextIsTok term) then advance term.utf8ByteSize; break
    let some br := binderBracketAt? (← read).input (← getPos)
      | -- single binder `x : T`
        let name ← readBinderName
        expectTok ":"
        let ty ← parseTerm
        pushBinder { name, type := ty }
        n := n + 1
        continue
    let bi := match br with
      | .paren => BinderInfo.default | .brace => .implicit | .bracket => .instImplicit
      | .strict => .strictImplicit
    let (opening, close) := br.tokens
    advance opening.utf8ByteSize
    let mut names := #[]
    while !(← nextIsTok ":") do names := names.push (← readBinderName)
    if names.isEmpty then err "expected binder name"
    advance 1
    let ty ← parseTerm
    expectTok close
    for i in [0:names.size] do
      pushBinder { name := names[i]!, type := ty.liftLooseBVars 0 i, bi }
    n := n + names.size
  return n

partial def parseFun : M Expr := do
  let n ← parseBinders "=>"
  let body ← parseTerm
  return mkLambdas (← popBinders n) body

partial def parseForall : M Expr := do
  let n ← parseBinders ","
  let body ← parseTerm
  return mkForalls (← popBinders n) body

/-- `raw_let $m := v; body` (after `raw_let`) -/
partial def parseMetaLet : M Expr := do
  unless (← peek) == 36 do err "expected `$` and the name of the meta-let" -- `$`
  let p := (← getPos) + 1
  let some l := scanNameAt? (← read).input p | errAt p "expected name after `$`"
  let n ← finishLexed l
  expectTok ":="
  let v ← withReader ({ · with metaLetDef? := some { name := n, depth := ← depth } }) parseTerm
  expectTok ";"
  let d ← depth
  let old := (← get).metas[n]?
  modify fun s =>
    let m := { value := v, depth := d, id := s.nextMetaId, defPos := p - 1 }
    { s with metas := s.metas.insert n m, nextMetaId := s.nextMetaId + 1 }
  let body ← parseTerm
  modify fun s => { s with metas := match old with
    | some o => s.metas.insert n o
    | none => s.metas.erase n }
  return body

partial def parseLet (nondep : Bool) : M Expr := do
  let name ← readBinderName
  if (← nextIsTok ":=") then err "`let`/`have` needs a type: `let x : T := v; b`"
  expectTok ":"
  let ty ← parseTerm
  expectTok ":="
  let val ← parseTerm
  expectTok ";"
  pushBinder { name, type := ty, value? := val, nondep }
  let body ← parseTerm
  discard popBinder
  return .letE name ty val body nondep

partial def parseProj : M Expr := do
  unless (← peek) == 64 do err "expected `@StructName`" -- `@`
  let p := (← getPos) + 1
  let some l := scanNameAt? (← read).input p | errAt p "expected structure name after `@`"
  let n ← finishLexed l
  let i ← readNat
  let t ← parseTerm
  return .proj n i t

/-- Parse `t : T returns R` or `t : T motive M` of `case`: the major premise, its type's info and
the motive. `returns R` is the non-dependent motive with return type `R`, binding the indices and
the major premise with the types of the indices of `T` and `T` itself. -/
partial def parseClauses : M Clauses := do
  let major ← parseTerm
  expectTok ":"
  let ty ← parseTerm
  let mi ← majorInfo ty
  let nb := mi.motiveBinders.size
  let motive ← if (← nextIsKw "returns") then
      advance 7
      let r ← parseTerm
      for b in mi.motiveBinders do pushBinder b
      pure (mkLambdas (← popBinders nb) (← liftM r nb))
    else if (← nextIsKw "motive") then
      advance 6
      parseTerm
    else err "expected `returns R` or `motive …`"
  return { major, info := mi, motive }

partial def parseCase (ls : List Level) : M Expr := do
  let { major, info := mi, motive } ← parseClauses
  buildCases major mi motive ls

partial def buildCases (major : Expr) (mi : MajorInfo) (motive : Expr) (ls : List Level) :
    M Expr := do
  let casesOnName := mkCasesOnName mi.ind.name
  let casesInfo ← getConstInfo casesOnName
  let lvls ← casesOnLevels mi casesInfo ls
  let headArgs := mi.params ++ #[motive] ++ mi.idxs ++ #[major]
  let head := mkAppN (.const casesOnName lvls) headArgs
  let nc := mi.ind.ctors.length
  let minorTys ← forallDomainsM
    (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls) headArgs nc
  -- alternatives, in the written order
  expectTok "{"
  let mut alts : Array (ConstructorVal × Expr) := #[]
  if (← peek) == 124 then advance 1 -- `|`
  repeat
    if (← peek) == 125 then advance 1; break -- `}`
    let p ← getPos
    let wildcard := isUnderscoreAt (← read).input p
    if wildcard then
      -- the catch-all `_ [h] => b`, which makes this a sparse `casesOn`
      advance 1
      let h ← if (← nextIsTok "=>") then pure Name.anonymous else readBinderName
      expectTok "=>"
      let (sparseHead, hTy) ← sparseCasesOnHead mi lvls headArgs (alts.map (·.1)) p
      pushBinder { name := h, type := hTy }
      let body ← parseTerm
      let elseAlt := mkLambdas (← popBinders 1) body
      expectTok "}"
      return mkAppN sparseHead (alts.map (·.2) |>.push elseAlt)
    let ctorName ← if (← peek) == 64 then advance 1; readBinderName else readBinderName -- `@`
    let ctor ← resolveCtor mi.ind ctorName
    let mut fieldNames := #[]
    while !(← nextIsTok "=>") do fieldNames := fieldNames.push (← readBinderName)
    advance 2
    unless fieldNames.size == ctor.numFields do
      errAt p m!"constructor `{ctor.name}` has {ctor.numFields} fields, got {fieldNames.size} names"
    let mut t := minorTys[ctor.cidx]!
    for fn in fieldNames do
      let .forallE _ dom body _ := t | errAt p "case: unexpected minor premise type"
      pushBinder { name := fn, type := dom }
      t := body
    let body ← parseTerm
    let alt := mkLambdas (← popBinders fieldNames.size) body
    if alts.any (·.1.cidx == ctor.cidx) then errAt p m!"duplicate alternative for `{ctor.name}`"
    alts := alts.push (ctor, alt)
    if (← peek) == 124 then advance 1 -- `|`
  let mut ms := #[]
  for j in [0:nc] do
    let some (_, m) := alts.find? (·.1.cidx == j)
      | err m!"case: missing alternative for `{mi.ind.ctors[j]!}`; add it, or a catch-all `_`"
    ms := ms.push m
  return mkAppN head ms

end

/-! ## Entry point -/

public structure Result where
  expr : Expr
  /-- the goals of the holes `?h : T` -/
  holes : Array MVarId
  /-- the holes `?(tac) : T`, whose tactics the caller runs -/
  tacHoles : Array TacHole

/-- Parse `input` into an `Expr` (no type inference).

With `check := true`, the result is checked with the kernel. If that fails, the input is parsed
again, recording source positions, and checked once more bottom-up (`locateError`), so that the
error is reported at the innermost ill-typed subterm. -/
public def parse (input : String) (srcOffset : Nat := 0)
    (allowHoles := true) (prep : Expr → MetaM Expr := pure) (check := false) :
    MetaM Result := do
  let inp := input.toUTF8
  let run (record : Bool) : MetaM (Expr × State) := do
    let posRef ← IO.mkRef (skipWs inp 0)
    let ctx : Ctx :=
      { input := inp, posRef, srcOffset, allowHoles, prep, record }
    let st : State := { lctxs := #[← getLCtx], linsts := #[← getLocalInstances] }
    let go : M Expr := do
      let e ← parseTerm
      unless (← peek) == 0 && (← getPos) ≥ inp.size do err "unexpected input after term"
      return e
    (go.run ctx).run st
  let (e, s) ← run false
  if check then
    try kernelCheck e s.holeMVars
    catch ex =>
      -- parse again, recording source positions, and locate the error
      let (e', s') ← run true
      locateError srcOffset s'.positions s'.metaUses e' (skipWs inp 0)
      throwError "raw: the term is not type correct:{indentD ex.toMessageData}"
  return { expr := e, holes := s.holes, tacHoles := s.tacHoles }

end Lean.Elab.RawTerm
