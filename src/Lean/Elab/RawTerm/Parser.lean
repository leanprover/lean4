/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Check
public import Lean.Meta.SynthInstance
public import Lean.Elab.RawTerm.Subst
import Init.While
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Constructions.SparseCasesOn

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
    | ?(tac) : t                     hole of type `t`, solved right away by the tactic `tac`
    | ?[] : t                        instance of type `t`, found by typeclass resolution right away
    | match[.{l}] t : T motive m [with h] { c₁ x… => t | c₂ y… => t … [| _ [h] => t] }
    | if let[.{l}] c x… := t : T motive m [with h] then t else t

m ::= fun i… x => t                  dependent motive; the binders take no types
    | fun (i : t)… (x : t) => t | $m the motive itself
    | t                              non-dependent motive: the return type

l ::= n | u | (max l l) | (imax l l) | (succ l) | l+n
```

* Names: `@` = global constant, bare = local, `$` = meta-let. Constants are never
  namespace-resolved. Name components can be quoted as `«…»`; numeric components are allowed.
* Meta-lets express sharing: a closed `$m` becomes one shared `Expr` pointer; an open one is
  lifted at most once per binder depth.
* `match` compiles to `I.casesOn`, and everything it needs is explicit:
  * The type of the major premise, `T = (@I.{us} params… indices…)`, is given. The inductive, its
    universe levels, parameters and indices are read off its application spine.
  * The motive is given. Which form it has is decided by its first token: after `fun` or `λ`, it
    binds the indices and the major premise, as in `motive fun i… x => R`, where the binder types
    can be left out since they are those of the indices of `T` and of `T`; a meta-let `$M` is the
    motive itself; anything else is the return type `R` of a non-dependent motive, as in
    `motive @Nat`.
  * The motive's universe `l` is given as `match.{l}`; omit it if `I` only eliminates into `Prop`.

  Alternatives may come in any order; constructor names may be short (`succ`) or qualified
  (`@Nat.succ`). `with h` binds `h : I.ctorIdx x = k` in the alternative for the `k`-th
  constructor.

  A last alternative `_ => t` makes the `match` a sparse `casesOn` (`mkSparseCasesOn`) with
  alternatives for the listed constructors, in the order written, and `t` for all others.
  `_ h => t` binds the hypothesis `h : HasNotBit mask (I.ctorIdx x)` that `x` is none of them.
* `if let c x… := t : T motive m [with h] then a else b` is the `match` with the alternatives
  `c x… => a` and `_ h => b`.
* **No type inference.** The parser does no type inference, unification or normalization.
  Everything it needs is written explicitly: the types of holes and `let`s, the type of a `match`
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
explicitly (types of holes and `let`s, the type of a `match` scrutinee, motives, universe levels).
Type correctness is left to the kernel, or checked right away with `check := true` (see `parse`).
-/

public section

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

structure Ctx where
  input : ByteArray
  posRef : IO.Ref Nat
  /-- Byte offset of the input in the source file, for error positions. -/
  srcOffset : Nat
  allowHoles : Bool
  /-- Applied to the types (and values) of materialized binders and to hole types, e.g. Sym's
  preprocessing. Since binders are materialized once per depth, holes under the same binders
  share the preprocessed local context. -/
  prep : Expr → MetaM Expr := pure
  /-- Runs the tactic given as source text (and its byte offset) on a goal, for `?(tac)`. -/
  runTac? : Option (MVarId → String → Nat → MetaM Unit) := none
  /-- Record the source position of every parsed subterm (to locate type errors, see `parse`). -/
  record : Bool := false

structure State where
  stack : Array Binder := #[]
  names : Std.HashMap Name Nat := {}
  /-- meta-let name ↦ value, the stack depth it is relative to, its id, and the position of its
  definition -/
  metas : Std.HashMap Name (Expr × Nat × Nat × Nat) := {}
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
  /-- the locals of the surrounding local context by name (the innermost one for each name),
  built on first use -/
  outerLocals : Option (Std.HashMap Name Expr) := none
  /-- for `stack[0:k]`, `depLets[k]` is the number of dependent `let` binders among them -/
  depLets : Array Nat := #[0]
  /-- for `stack[i]`, its type, and for a dependent `let` its type and value inside the `∀`,
  as they occur in the type of a hole's auxiliary metavariable (see `mkHole`) -/
  holeTele : Array (Expr × Option (Expr × Expr)) := #[]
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

def errAt (p : Nat) (msg : MessageData) : M α := do
  let off := (← read).srcOffset
  throwErrorAt (Syntax.ofRange ⟨⟨off + p⟩, ⟨off + p + 1⟩⟩) msg

@[inline] def getPos : M Nat := do (← read).posRef.get
@[inline] def setPos (p : Nat) : M Unit := do (← read).posRef.set p

def err (msg : MessageData) : M α := do errAt (← getPos) msg

/-! ## Lexing -/

@[inline] def byteAt (inp : ByteArray) (i : Nat) : UInt8 :=
  if h : i < inp.size then inp[i] else 0

/-- Decode the UTF-8 character at `i`, returning it and its byte length. -/
def decodeAt (inp : ByteArray) (i : Nat) : Char × Nat :=
  let b0 := byteAt inp i
  if b0 < 0x80 then (Char.ofNat b0.toNat, 1)
  else if b0 < 0xE0 then
    let c := ((b0.toNat &&& 0x1F) <<< 6) ||| (byteAt inp (i+1)).toNat &&& 0x3F
    (Char.ofNat c, 2)
  else if b0 < 0xF0 then
    let c := ((b0.toNat &&& 0x0F) <<< 12) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 6) |||
      ((byteAt inp (i+2)).toNat &&& 0x3F)
    (Char.ofNat c, 3)
  else
    let c := ((b0.toNat &&& 0x07) <<< 18) ||| (((byteAt inp (i+1)).toNat &&& 0x3F) <<< 12) |||
      (((byteAt inp (i+2)).toNat &&& 0x3F) <<< 6) ||| ((byteAt inp (i+3)).toNat &&& 0x3F)
    (Char.ofNat c, 4)

@[inline] def isDigitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

def isIdFirst (c : Char) : Bool := c.isAlpha || c == '_' || isLetterLike c
def isIdRest (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || isLetterLike c || isSubScriptAlnum c

/-- Skip whitespace and comments (`-- …` and non-nesting `/- … -/`). -/
partial def skipWs (inp : ByteArray) (i : Nat) : Nat :=
  let b := byteAt inp i
  if b == 32 || b == 10 || b == 9 || b == 13 then skipWs inp (i+1)
  else if b == 45 && byteAt inp (i+1) == 45 then -- `--`
    skipWs inp (toEol (i+2))
  else if b == 47 && byteAt inp (i+1) == 45 then -- `/-`
    skipWs inp (toEnd (i+2))
  else i
where
  toEol (i : Nat) : Nat :=
    if i ≥ inp.size then i else if byteAt inp i == 10 then i+1 else toEol (i+1)
  toEnd (i : Nat) : Nat :=
    if i ≥ inp.size then i
    else if byteAt inp i == 45 && byteAt inp (i+1) == 47 then i+2 else toEnd (i+1)

/-- Advance by `n` bytes, then skip whitespace. -/
@[inline] def advance (n : Nat) : M Unit := do
  let inp := (← read).input
  setPos (skipWs inp ((← getPos) + n))

@[inline] def peek : M UInt8 := do return byteAt (← read).input (← getPos)

/-- Is the next token exactly the ASCII token `tok`? -/
def nextIsTok (tok : String) : M Bool := do
  let inp := (← read).input
  let p ← getPos
  let mut i := 0
  for b in tok.toUTF8 do
    if byteAt inp (p+i) != b then return false
    i := i + 1
  return true

def expectTok (tok : String) : M Unit := do
  if ← nextIsTok tok then advance tok.utf8ByteSize
  else err m!"expected `{tok}`"

/-- Scan one name component starting at `i`; returns its end, or `i` if there is none. -/
partial def scanComponent (inp : ByteArray) (i : Nat) (allowNum : Bool) : Nat :=
  let b := byteAt inp i
  if b == 0xC2 && byteAt inp (i+1) == 0xAB then -- `«`
    let rec go (j : Nat) : Nat :=
      if j ≥ inp.size then j
      else if byteAt inp j == 0xC2 && byteAt inp (j+1) == 0xBB then j+2 else go (j+1)
    go (i+2)
  else if isDigitB b then
    if allowNum then
      let rec digits (j : Nat) : Nat := if isDigitB (byteAt inp j) then digits (j+1) else j
      digits i
    else i
  else
    let (c, n) := decodeAt inp i
    if b == 0 || !isIdFirst c then i
    else
      let rec rest (j : Nat) : Nat :=
        let b := byteAt inp j
        if b < 0x80 then
          -- ASCII fast path: [A-Za-z0-9_'!?]
          if (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || isDigitB b || b == 95 || b == 39 ||
              b == 33 || b == 63 then rest (j+1) else j
        else
          let (c, n) := decodeAt inp j
          if isIdRest c then rest (j+n) else j
      rest (i+n)

/-- Scan a (possibly dotted) name starting at `i`; returns its end (`i` if there is none). -/
partial def scanName (inp : ByteArray) (i : Nat) : Nat :=
  let e := scanComponent inp i false
  if e == i then i else loop e
where
  loop (e : Nat) : Nat :=
    if byteAt inp e == 46 then -- `.`
      let e' := scanComponent inp (e+1) true
      if e' == e+1 then e else loop e'
    else e

def substr (inp : ByteArray) (s e : Nat) : String :=
  String.fromUTF8! (inp.extract s e)

/-- Build the `Name` for the (already scanned) range `[s, e)`. -/
partial def mkNameOf (inp : ByteArray) (s e : Nat) : Name :=
  go .anonymous s
where
  go (acc : Name) (i : Nat) : Name :=
    let ce := scanComponent inp i true
    let acc :=
      if byteAt inp i == 0xC2 then .str acc (substr inp (i+2) (ce-2))
      else if isDigitB (byteAt inp i) then .num acc (substr inp i ce).toNat!
      else .str acc (substr inp i ce)
    if ce < e then go acc (ce+1) else acc

/-- Is the next token the keyword `kw` (and not a longer identifier)? -/
def nextIsKw (kw : String) : M Bool := do
  if !(← nextIsTok kw) then return false
  let inp := (← read).input
  let p := (← getPos) + kw.utf8ByteSize
  let b := byteAt inp p
  if b == 46 then return false
  let (c, _) := decodeAt inp p
  return b == 0 || !isIdRest c

/-- Read a binder name: an identifier or `_` (anonymous). -/
def readBinderName : M Name := do
  let inp := (← read).input
  let p ← getPos
  if byteAt inp p == 95 && !(isIdRest (decodeAt inp (p+1)).1) then
    advance 1; return .anonymous
  let e := scanName inp p
  if e == p then err "expected identifier"
  setPos (skipWs inp e)
  return mkNameOf inp p e

def readNat : M Nat := do
  let inp := (← read).input
  let p ← getPos
  let mut e := p
  let mut n := 0
  while isDigitB (byteAt inp e) do
    n := n * 10 + (byteAt inp e - 48).toNat
    e := e + 1
  if e == p then err "expected numeral"
  setPos (skipWs inp e)
  return n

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
partial def shiftForLets (depLets : Array Nat) (k extra : Nat) (e : Expr) : Expr :=
  (go e 0).run' {}
where
  go (e : Expr) (off : Nat) : StateM (Std.HashMap (USize × Nat) Expr) Expr := do
    if e.looseBVarRange ≤ off then return e
    let key := (exprPtr e, off)
    if let some r := (← get)[key]? then return r
    let r ← match e with
      | .bvar i =>
        let j := k - 1 - (i - off)
        pure (mkBVar (i + extra + depLets[k]! - depLets[j + 1]!))
      | .app f a => do pure (e.updateApp! (← go f off) (← go a off))
      | .lam _ t b _ => do pure (e.updateLambdaE! (← go t off) (← go b (off + 1)))
      | .forallE _ t b _ => do pure (e.updateForallE! (← go t off) (← go b (off + 1)))
      | .letE _ t v b _ => do pure (e.updateLetE! (← go t off) (← go v off) (← go b (off + 1)))
      | .mdata _ b => do pure (e.updateMData! (← go b off))
      | .proj _ _ b => do pure (e.updateProj! (← go b off))
      | _ => pure e
    modify (·.insert key r)
    return r

/-- The type `∀ xs, ty` of a hole's auxiliary metavariable, for `ty` at the current depth, with
`let` binders as `∀ x, let x := v; …` (see "Gruesome details" in `Lean.MetavarContext`). The
binders' parts are shifted once (and cached for as long as they are on the stack), so a hole
costs O(depth) plus the size of `ty`. -/
def holeType (ty : Expr) : M Expr := do
  let d ← depth
  -- extend the caches to the current stack
  let s ← get
  let mut depLets := s.depLets
  for k in [depLets.size - 1:d] do
    let b := s.stack[k]!
    depLets := depLets.push (depLets[k]! + if b.value?.isSome && !b.nondep then 1 else 0)
  modify fun s => { s with depLets }
  let s ← get
  if depLets[d]! == 0 then
    -- no dependent `let`s: nothing to shift
    return s.stack.foldr (init := ty) fun b e =>
      .forallE b.name b.type e (if b.value?.isSome then .default else b.bi)
  let mut tele := s.holeTele
  for k in [tele.size:d] do
    let b := s.stack[k]!
    let inner := match b.value?, b.nondep with
      | some v, false => some (shiftForLets depLets k 1 b.type, shiftForLets depLets k 1 v)
      | _, _ => none
    tele := tele.push (shiftForLets depLets k 0 b.type, inner)
  modify fun s => { s with holeTele := tele }
  let mut e := shiftForLets depLets d 0 ty
  for k in (List.range d).reverse do
    let b := s.stack[k]!
    e := match tele[k]! with
      | (t, some (t', v')) => .forallE b.name t (.letE b.name t' v' e false) .default
      | (t, none) => .forallE b.name t e (if b.value?.isSome then .default else b.bi)
  return e

/-- Make a hole `?name : ty` (relative to the current stack).

The hole `?m` lives in the local context of the materialized binder stack `xs` (shared by all
holes at that depth). In the term we put `?n x₁ … xₙ` (as bound variables), where `?n : ∀ xs, ty`
lives in the outer context and is delayed-assigned to `?m`. This is what `elimMVarDeps` would
produce for a synthetic opaque `?m`, but we build `?n`'s type directly from the binder stack in
O(depth), without `collectForwardDeps` and `abstract`. -/
def mkHole (name : Name) (ty : Expr) : M Expr := do
  unless (← read).allowHoles do err "holes are not allowed here"
  let d ← depth
  let prep := (← read).prep
  let mvar ← withAt d fun xs => do
    mkFreshExprMVar (← prep (ty.instantiateRev xs)) .syntheticOpaque name
  modify fun s => { s with holes := s.holes.push mvar.mvarId! }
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

/-! ## Checking -/

/-- Type check `e` with the kernel, in the current local context. The kernel does not support
metavariables, so the hole metavariables `holeMVars` are replaced by free variables of the same
type. -/
def kernelCheck (e : Expr) (holeMVars : Array Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  let mut lctx ← getLCtx
  let mut subst : Std.HashMap MVarId Expr := {}
  for m in holeMVars do
    let fid ← mkFreshFVarId
    let decl ← m.mvarId!.getDecl
    lctx := lctx.mkLocalDecl fid decl.userName (← instantiateMVars decl.type)
    subst := subst.insert m.mvarId! (.fvar fid)
  let e := if subst.isEmpty then e else e.replace fun
    | .mvar m => subst[m]?
    | _ => none
  if e.hasMVar then
    -- e.g. universe metavariables of the surrounding elaboration problem
    withLCtx' lctx (Meta.check e)
    return
  match Kernel.check (← getEnv) lctx e with
  | .ok _ => return
  | .error ex => throwError (ex.toMessageData (← getOptions))


/-- Locate a type error: check `e` (as built by the parser, with source positions of its
subterms in `positions`) bottom-up, like `Meta.check`, in a single pass. Binder bodies are
instantiated with free variables as we go (`e₁` is `e` with its loose bound variables
instantiated). Each distinct subterm `e₁` is checked once, also when it occurs many times (e.g.
through a meta-let), and all `inferType` calls share Meta's cache. As in the kernel, instantiating
binder bodies costs time proportional to the term size times the binder depth. Throws an error at
the position of the innermost ill-typed subterm. -/
partial def locateError (srcOffset : Nat) (positions : Std.HashMap USize Nat)
    (metaUses : Std.HashMap USize (Name × Nat)) (e : Expr) (dflt : Nat) : MetaM Unit :=
  withTransparency .all <|
  withOptions (·.setBool `smartUnfolding false) do
  let seen ← IO.mkRef ({} : Std.HashSet USize)
  -- the instantiated subterms are kept alive, so that their addresses in `seen` stay unique
  let keep ← IO.mkRef (#[] : Array Expr)
  go seen keep none e e dflt
where
  /-- `via`: the meta-let whose substituted value the failing subterm is part of. -/
  fail (via : Option (Name × Nat)) (p : Nat) (msg : MessageData) : MetaM Unit := do
    let note ← match via with
      | none => pure MessageData.nil
      | some (n, defPos) =>
        let pos := (← getFileMap).toPosition ⟨srcOffset + defPos⟩
        pure m!"\n\nThis term comes from the meta-let `${n}` defined at line {pos.line}, \
          column {pos.column}."
    throwErrorAt (Syntax.ofRange ⟨⟨srcOffset + p⟩, ⟨srcOffset + p + 1⟩⟩)
      m!"raw: this term is not type correct:{indentD msg}{note}"
  isTypeAt (via : Option (Name × Nat)) (p : Nat) (t : Expr) : MetaM Unit := do
    let s ← whnf (← inferType t)
    unless s.isSort do fail via p m!"type expected, got{indentExpr t}\nof type{indentExpr s}"
  /-- A hint for a raw literal `a` where a term of type `ty` is expected. -/
  litHint (a ty : Expr) : MessageData :=
    match a with
    | .lit (.natVal n) =>
      if ty.isConstOf ``Nat then .nil else
      m!"\n\nHint: `{n}` is a raw `Nat` literal (`Expr.lit`), not a numeral of type{indentExpr ty}\n\
        Numerals are written `(@OfNat.ofNat.\{u} T {n} inst)`, typically through a meta-let such as \
        `raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.\{u} T k (?[] : (@OfNat.\{u} T k)));`"
    | _ => .nil
  go (seen : IO.Ref (Std.HashSet USize)) (keep : IO.Ref (Array Expr)) (via : Option (Name × Nat))
      (e e₁ : Expr) (p : Nat) : MetaM Unit := do
    -- subterms without a recorded position are reported at, and inherit `via` from, their parent
    let (p, via) := match positions[exprPtr e]? with
      | some q => (q, metaUses[exprPtr e]?)
      | none => (p, via)
    if (← seen.get).contains (exprPtr e₁) then return
    seen.modify (·.insert (exprPtr e₁))
    keep.modify (·.push e₁)
    let go := go seen keep via
    match e, e₁ with
    | .app .., .app .. =>
      -- the whole spine at once, carrying the function's type along the arguments
      let f₁ := e₁.getAppFn
      let args := e.getAppArgs
      let args₁ := e₁.getAppArgs
      go e.getAppFn f₁ p
      for i in [0:args.size] do go args[i]! args₁[i]! p
      let mut fty ← inferType f₁
      for i in [0:args₁.size] do
        unless fty.isForall do fty ← whnf fty
        let .forallE _ dom body _ := fty
          | fail via p m!"function expected{indentExpr (mkAppN f₁ (args₁.extract 0 i))}\n\
              of type{indentExpr fty}"
        let a₁ := args₁[i]!
        let aty ← inferType a₁
        unless ← isDefEq dom aty do
          fail via p m!"application type mismatch{indentExpr (mkAppN f₁ (args₁.extract 0 (i + 1)))}\n\
            argument{indentExpr a₁}\nhas type{indentExpr aty}\n\
            but is expected to have type{indentExpr dom}{litHint a₁ dom}"
        fty := body.instantiate1 a₁
    | .lam n t b bi, .lam _ t₁ b₁ _ | .forallE n t b bi, .forallE _ t₁ b₁ _ =>
      go t t₁ p
      isTypeAt via p t₁
      withLocalDecl n bi t₁ fun x => go b (b₁.instantiate1 x) p
    | .letE n t v b nd, .letE _ t₁ v₁ b₁ _ =>
      go t t₁ p; go v v₁ p
      isTypeAt via p t₁
      let vty ← inferType v₁
      unless ← isDefEq t₁ vty do
        fail via p m!"let value{indentExpr v₁}\nhas type{indentExpr vty}\n\
          but is expected to have type{indentExpr t₁}{litHint v₁ t₁}"
      withLetDecl n t₁ v₁ (nondep := nd) fun x => go b (b₁.instantiate1 x) p
    | .proj _ _ s, .proj _ _ s₁ =>
      go s s₁ p
      try discard <| inferType e₁ catch ex => fail via p ex.toMessageData
    | .mdata _ b, .mdata _ b₁ => go b b₁ p
    | _, _ => try discard <| inferType e₁ catch ex => fail via p ex.toMessageData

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
    else
      let inp := (← read).input
      let p ← getPos
      let e := scanName inp p
      if e == p then err "expected universe level"
      setPos (skipWs inp e)
      pure (mkLevelParam (mkNameOf inp p e))
  let mut l := l
  while (← peek) == 43 do -- `+`
    advance 1
    let n ← readNat
    for _ in [0:n] do l := mkLevelSucc l
  return l

/-- After a name, parse an optional `.{l, …}` universe list. -/
def parseLevelsOpt (afterName : Nat) : M (List Level) := do
  let inp := (← read).input
  if byteAt inp afterName == 46 && byteAt inp (afterName+1) == 123 then
    setPos (skipWs inp (afterName+2))
    let mut ls := #[]
    if (← peek) != 125 then
      ls := ls.push (← parseLevel)
      while (← peek) == 44 do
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

/-- Instantiate the leading `∀`s of `e` with `args` (no whnf), lifting each argument at most
once per binder offset. -/
def instForallM (e : Expr) (args : Array Expr) : M Expr := do
  let mut b := e
  for _ in args do b := b.bindingBody!
  withLiftCache (instantiateRevMemo b args)

/-- The domains of the `n` `∀`s that follow the leading `args.size` ones of `e`, instantiated
with `args` (e.g. the minor premises of `casesOn`). They are instantiated one by one, so that
nothing is substituted into the rest of the type. -/
def forallDomainsM (e : Expr) (args : Array Expr) (n : Nat) : M (Array Expr) := do
  let mut b := e
  for _ in args do b := b.bindingBody!
  let mut doms := #[]
  for j in [0:n] do
    let .forallE _ dom body _ := b | err "unexpected type of `casesOn`"
    -- `dom` is under the `j` previous binders, which it does not mention
    doms := doms.push (← withLiftCache (instantiateRevMemo (dom.lowerLooseBVars j j) args))
    b := body
  return doms

/-- `e.headBeta`, with `betaMemo`. -/
def headBetaM (e : Expr) : M Expr := do
  let f := e.getAppFn
  if f.isLambda then withLiftCache (betaMemo f e.getAppArgs) else return e

/-- Information about the major premise of a `match`/`if let`. -/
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
    | err m!"match: the type of the major premise must be an inductive type applied to its \
        parameters and indices, got{indentExpr ty}"
  let some (.inductInfo ind) := (← getEnv).find? indName
    | err m!"match: `{indName}` is not an inductive type"
  let args := ty.getAppArgs
  unless args.size == ind.numParams + ind.numIndices do
    err m!"match: `{indName}` expects {ind.numParams} parameters and {ind.numIndices} indices, \
      got {args.size} arguments"
  let params := args.extract 0 ind.numParams
  let idxs := args.extract ind.numParams args.size
  let mut t ← instForallM (ind.type.instantiateLevelParams ind.levelParams us) params
  let ni := ind.numIndices
  let mut bs := #[]
  for _ in [0:ni] do
    let .forallE n dom body _ := t | err "match: unexpected inductive type"
    bs := bs.push { name := n, type := dom }
    t := body
  let majorTy := mkAppN (.const indName us)
    ((← params.mapM (liftM · ni)) ++ (Array.range ni).reverse.map mkBVar)
  bs := bs.push { name := `x, type := majorTy }
  return { ind, us, params, idxs, motiveBinders := bs }

/-- The motive `motive` applied to the `nb` motive binders (relative to the current depth plus
those binders): the body of `motive` if it starts with `nb` `fun`s, which is the common case. -/
def motiveBody (motive : Expr) (nb : Nat) : M Expr := do
  let mut b := motive
  for _ in [0:nb] do
    let .lam _ _ b' _ := b | return ← headBetaM (mkAppN (← liftM motive nb) ((Array.range nb).reverse.map mkBVar))
    b := b'
  return b

/-- The universe levels for `T.casesOn`: the motive's universe (given explicitly as `match.{u}`,
needed iff `T` has large elimination) followed by `T`'s levels. -/
def casesOnLevels (mi : MajorInfo) (casesInfo : ConstantInfo) (ls : List Level) : M (List Level) := do
  if casesInfo.levelParams.length == mi.us.length + 1 then
    let [u] := ls | err m!"`{casesInfo.name}` needs the motive's universe: `match.\{u}`"
    return u :: mi.us
  else
    unless ls.isEmpty do err m!"`{mi.ind.name}` only eliminates into `Prop`, omit the universe"
    return mi.us

def ctorIdxApp (mi : MajorInfo) (params idxs : Array Expr) (major : Expr) : M Expr := do
  let n := mkCtorIdxName mi.ind.name
  unless (← getEnv).contains n do err m!"`{n}` does not exist"
  return mkAppN (.const n mi.us) (params ++ idxs ++ #[major])

def natTy : Expr := .const ``Nat []

/-- The sparse `casesOn` of `mi`'s inductive for the constructors `ctors` (see `mkSparseCasesOn`),
applied to `headArgs`, and the type of the catch-all's `HasNotBit` hypothesis. -/
def sparseCasesOnHead (mi : MajorInfo) (lvls : List Level) (headArgs : Array Expr)
    (ctors : Array ConstructorVal) (p : Nat) : M (Expr × Expr) := do
  if ctors.size == mi.ind.ctors.length then
    errAt p m!"all constructors of `{mi.ind.name}` have an alternative, so there is no catch-all; \
      use `match` without `_`"
  unless lvls.length == mi.us.length + 1 do
    errAt p m!"a catch-all needs `{mi.ind.name}` to eliminate into any universe"
  unless (← getEnv).contains (mkCtorIdxName mi.ind.name) do
    errAt p m!"a catch-all needs `{mkCtorIdxName mi.ind.name}`, which does not exist"
  let n ← mkSparseCasesOn mi.ind.name (ctors.map (·.name))
  let ty := (← getConstInfo n).type.instantiateLevelParams (← getConstInfo n).levelParams lvls
  let doms ← forallDomainsM ty headArgs (ctors.size + 1)
  let .forallE _ hTy _ _ := doms.back! | errAt p m!"unexpected type of `{n}`"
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

def hexDigit? (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat
  else none

/-- Decode the escape sequence after the `\` at `i - 1` in a string or byte array literal, returning
the character code and the position after the sequence. The escapes are those of Lean's string
literals, except that there are no string gaps and surrogates such as `\uD800` are rejected rather
than read as `\0`; `\uHHHH` only appears in string literals. -/
def decodeEscape (inp : ByteArray) (i : Nat) (allowU : Bool) : M (Nat × Nat) := do
  let c := byteAt inp i
  if c == 110 then return (10, i + 1) -- `n`
  if c == 116 then return (9, i + 1) -- `t`
  if c == 114 then return (13, i + 1) -- `r`
  if c == 92 || c == 34 || c == 39 then return (c.toNat, i + 1) -- `\\`, `"`, `'`
  if c == 120 then -- `xHH`
    if let (some h, some l) := (hexDigit? (byteAt inp (i+1)), hexDigit? (byteAt inp (i+2))) then
      return (h * 16 + l, i + 3)
    errAt (i - 1) "invalid escape sequence: `\\x` must be followed by two hexadecimal digits"
  if c == 117 && allowU then -- `uHHHH`
    let ds := [1, 2, 3, 4].filterMap fun k => hexDigit? (byteAt inp (i+k))
    unless ds.length == 4 do
      errAt (i - 1) "invalid escape sequence: `\\u` must be followed by four hexadecimal digits"
    let v := ds.foldl (· * 16 + ·) 0
    -- Lean's lexer silently turns surrogates into `\0`
    unless v.IsValidChar do
      errAt (i - 1) m!"invalid escape sequence: `{substr inp (i - 1) (i + 5)}` is not a Unicode \
        scalar value"
    return (v, i + 5)
  if c == 117 then
    errAt (i - 1) "invalid escape sequence: byte array literals have no `\\u` escapes, use `\\x`"
  errAt (i - 1) m!"invalid escape sequence, expected one of `\\n`, `\\t`, `\\r`, `\\\\`, `\\\"`, `\\'`, \
    `\\xHH`{if allowU then ", `\\uHHHH`" else ""}"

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
  if b == 40 then parseApp
  else if b == 64 then parseConst
  else if b == 36 then parseMeta
  else if b == 63 then parseHole
  else if b == 35 then advance 1; return mkBVar (← readNat)
  else if isDigitB b then return mkRawNatLit (← readNat)
  else if b == 34 then parseStrLit
  else if b == 98 && byteAt inp (p+1) == 34 then parseByteArrayLit -- `b"`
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
      | "match" => let ls ← parseLevelsOpt e; parseMatch ls
      | "if" =>
        setPos (skipWs inp e)
        let p' ← getPos
        let e' := scanName inp p'
        unless substr inp p' e' == "let" do err "expected `let` after `if`"
        let ls ← parseLevelsOpt e'
        parseIfLet ls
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
  if (← peek) == 41 then
    advance 1
    return ← mkAppSeg segPos f args
  -- `<|`: collect the further segments
  let mut segs : Array (Nat × Expr × Array Expr) := #[(segPos, f, args)]
  repeat
    advance 2
    let segPos ← getPos
    let f ← parseTerm
    let args ← parseArgs
    segs := segs.push (segPos, f, args)
    if (← peek) == 41 then break
  advance 1
  let (pos, g, gArgs) := segs.back!
  let mut r ← mkAppSeg pos g gArgs
  recordPos r pos
  for (pos, g, gArgs) in segs.pop.reverse do
    r ← mkAppSeg pos g (gArgs.push r)
    recordPos r pos
  return r
where
  /-- Arguments, up to `)` or `<|`. -/
  parseArgs : M (Array Expr) := do
    let inp := (← read).input
    let mut args := #[]
    while (← peek) != 41 do
      if (← peek) == 0 then err "expected `)`"
      if (← peek) == 60 && byteAt inp ((← getPos) + 1) == 124 then break -- `<|`
      args := args.push (← parseTerm)
    return args
  /-- `(f args)` for the segment starting at `pos`; meta-lets whose value is a `fun` are
  beta-reduced when applied. -/
  mkAppSeg (pos : Nat) (f : Expr) (args : Array Expr) : M Expr := do
    let inp := (← read).input
    unless byteAt inp pos == 36 && f.isLambda do return mkAppN f args
    let r ← withLiftCache (betaMemo f args)
    if (← read).record then
      let n := mkNameOf inp (pos + 1) (scanName inp (pos + 1))
      if let some (_, _, _, defPos) := (← get).metas[n]? then
        unless args.any (exprPtr · == exprPtr r) do recordMetaUse r n defPos
    return r

partial def parseConst : M Expr := do
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected constant name after `@`"
  let n := mkNameOf inp p e
  let ls ← parseLevelsOpt e
  let some ci := (← getEnv).find? n | errAt p m!"unknown constant `{n}`"
  unless ci.levelParams.length == ls.length do
    errAt p m!"constant `{n}` expects {ci.levelParams.length} universe levels, got {ls.length}"
  return .const n ls

partial def parseMeta : M Expr := do
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected name after `$`"
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  if let some (v, dv, id, defPos) := (← get).metas[n]? then
    let d ← depth
    if !v.hasLooseBVars || d == dv then return v
    if let some c := (← get).metaCopies[(id, d)]? then return c
    let c ← withLiftCache (liftMemo v (d - dv))
    modify fun s => { s with metaCopies := s.metaCopies.insert (id, d) c }
    recordMetaUse c n defPos
    return c
  errAt p m!"unknown meta-let `${n}`"

partial def parseHole : M Expr := do
  let p ← getPos
  advance 1
  if (← peek) == 40 then return ← parseTacHole p
  if (← peek) == 91 then return ← parseInstHole p
  let name ← readBinderName
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this hole, use `?h : T`"
  mkHole name ty

/-- `?(tac) : T`: a hole that is solved right away by running the tactic `tac`. The tactic
text extends to the matching `)` (parentheses in strings or comments are not special). -/
partial def parseTacHole (p : Nat) : M Expr := do
  let inp := (← read).input
  let start := (← getPos) + 1
  let mut i := start
  let mut lvl := 1
  while lvl > 0 do
    let b := byteAt inp i
    if b == 0 then errAt p "unterminated `?(…)`"
    if b == 40 then lvl := lvl + 1
    if b == 41 then lvl := lvl - 1
    i := i + 1
  let tac := substr inp start (i - 1)
  setPos (skipWs inp i)
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this hole, use `?(tac) : T`"
  let some runTac := (← read).runTac? | errAt p "`?(tac)` is not supported here"
  let off := (← read).srcOffset + start
  let d ← depth
  let v ← withAt d fun xs => do
    let mvar ← mkFreshExprMVar (ty.instantiateRev xs)
    runTac mvar.mvarId! tac off
    let v ← instantiateMVars mvar
    if v.hasExprMVar then throwError "`?({tac})` did not close the goal{indentExpr v}"
    return v.abstract xs
  return v

/-- `?[] : T`: an instance, found by typeclass resolution right away. -/
partial def parseInstHole (p : Nat) : M Expr := do
  advance 1
  expectTok "]"
  let ty ←
    if (← nextIsTok ":") && !(← nextIsTok ":=") then
      advance 1; parseTerm
    else errAt p "missing type annotation for this instance, use `?[] : T`"
  let d ← depth
  withAt d fun xs => do
    let inst ← synthInstance (ty.instantiateRev xs)
    return (← instantiateMVars inst).abstract xs

partial def parseStrLit : M Expr := do
  let inp := (← read).input
  let start ← getPos
  let mut i := start + 1
  let mut s := ""
  repeat
    if i ≥ inp.size then
      errAt start "unterminated string literal\n\nHint: the raw term ends at the first `⟧`, also inside \
        string literals; write `⟧` as `\\u27e7` there"
    let b := byteAt inp i
    if b == 34 then break
    if b == 92 then
      let (c, j) ← decodeEscape inp (i+1) (allowU := true)
      s := s.push (Char.ofNat c); i := j
    else
      let (c, n) := decodeAt inp i
      s := s.push c; i := i + n
  setPos (skipWs inp (i+1))
  return mkStrLit s

/-- Parse a byte array literal `b"…"`: ASCII characters and the escapes of string literals, with
`\xHH` for an arbitrary byte. -/
partial def parseByteArrayLit : M Expr := do
  let inp := (← read).input
  let start ← getPos
  let mut i := start + 2
  let mut bs := ByteArray.empty
  repeat
    if i ≥ inp.size then errAt start "unterminated byte array literal"
    let b := byteAt inp i
    if b == 34 then break
    if b == 92 then
      let (c, j) ← decodeEscape inp (i+1) (allowU := false)
      bs := bs.push c.toUInt8; i := j
    else if b < 128 then
      bs := bs.push b; i := i + 1
    else
      errAt i "non-ASCII character in byte array literal, use `\\x` escapes"
  setPos (skipWs inp (i+1))
  return .lit (.byteArrayVal bs)

/-- Parse binder groups up to (and including) the token `term`, pushing them on the stack. -/
partial def parseBinders (term : String) : M Nat := do
  let mut n := 0
  repeat
    if (← nextIsTok term) then advance term.utf8ByteSize; break
    let inp := (← read).input
    let p ← getPos
    let b := byteAt inp p
    let (c, cl) := decodeAt inp p
    let (bi, close) ←
      if b == 40 then pure (BinderInfo.default, ")")
      else if b == 123 then pure (BinderInfo.implicit, "}")
      else if b == 91 then pure (BinderInfo.instImplicit, "]")
      else if c == '⦃' then pure (BinderInfo.strictImplicit, "⦄")
      else
        -- single binder `x : T`
        let name ← readBinderName
        expectTok ":"
        let ty ← parseTerm
        pushBinder { name, type := ty }
        n := n + 1
        continue
    if n > 0 && close == "" then err "unreachable"
    advance (if b == 40 || b == 123 || b == 91 then 1 else cl)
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
  let inp := (← read).input
  unless (← peek) == 36 do err "expected `$` and the name of the meta-let"
  let p := (← getPos) + 1
  let e := scanName inp p
  if e == p then err "expected name after `$`"
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  expectTok ":="
  let v ← parseTerm
  expectTok ";"
  let d ← depth
  let old := (← get).metas[n]?
  modify fun s =>
    { s with metas := s.metas.insert n (v, d, s.nextMetaId, p - 1), nextMetaId := s.nextMetaId + 1 }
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
  unless (← peek) == 64 do err "expected `@StructName`"
  let inp := (← read).input
  let p := (← getPos) + 1
  let e := scanName inp p
  let n := mkNameOf inp p e
  setPos (skipWs inp e)
  let i ← readNat
  let t ← parseTerm
  return .proj n i t

/-- If the input is `fun x… =>` (or `λ`) with only untyped binder names, consume it and return the
names. -/
partial def untypedFun? : M (Option (Array Name)) := do
  let inp := (← read).input
  let p ← getPos
  let start ← if (← nextIsKw "fun") then pure (p + 3)
    else if (decodeAt inp p).1 == 'λ' then pure (p + (decodeAt inp p).2)
    else return none
  setPos (skipWs inp start)
  let mut names := #[]
  repeat
    if (← nextIsTok "=>") then advance 2; return some names
    let b ← peek
    -- a binder group: an ordinary `fun`, parsed by the caller
    if b == 40 || b == 123 || b == 91 || b == 0 || (decodeAt inp (← getPos)).1 == '⦃' then
      setPos p; return none
    let q ← getPos
    unless b == 95 || scanName inp q != q do setPos p; return none
    let n ← readBinderName
    if (← nextIsTok ":") then setPos p; return none
    names := names.push n
  return none

/-- Parse `t : T motive M [with h]` of `match`/`if let`: the major premise, its type, the motive
and the optional hypothesis name. Returns the major premise, its info, the name and the motive
applied to the motive binders (relative to the current depth plus the motive binders).

The motive is decided syntactically: `fun i… x => R` with untyped binders for the indices and the
major premise (their types are those of the indices of `T` and `T` itself); any other `fun` or a
meta-let `$M`, which is the motive itself; or else a type `R`, the non-dependent motive. -/
partial def parseClauses : M (Expr × MajorInfo × Option Name × Expr) := do
  let major ← parseTerm
  expectTok ":"
  let ty ← parseTerm
  let mi ← majorInfo ty
  unless (← nextIsKw "motive") do err "expected `motive`"
  advance 6
  let nb := mi.motiveBinders.size
  let body ← if let some n ← untypedFun? then
      unless n.size == nb do
        err m!"the motive of a `match` on `{mi.ind.name}` needs {nb} binders, one for each index \
          and one for the major premise, got {n.size}"
      for nm in n, b in mi.motiveBinders do pushBinder { b with name := nm }
      let body ← parseTerm
      discard <| popBinders nb
      pure body
    else if (← nextIsKw "fun") || (← peek) == 36 || (decodeAt (← read).input (← getPos)).1 == 'λ' then
      motiveBody (← parseTerm) nb
    else
      let p ← getPos
      let r ← parseTerm
      if r.isLambda then
        errAt p "a motive that is not a `fun` or a meta-let is the (non-dependent) return type; \
          write a motive function as `motive fun …`, without parentheses"
      liftM r nb
  let mut h? := none
  if (← nextIsKw "with") then
    advance 4
    h? := some (← readBinderName)
  return (major, mi, h?, body)

partial def parseMatch (ls : List Level) : M Expr := do
  let (major, mi, h?, T) ← parseClauses
  buildCases major mi h? T ls

partial def buildCases (major : Expr) (mi : MajorInfo) (h? : Option Name) (T : Expr)
    (ls : List Level) : M Expr := do
  let nb := mi.motiveBinders.size
  let ni := nb - 1
  for b in mi.motiveBinders do pushBinder b
  -- only `with h` needs `I.ctorIdx`, which not all inductives have
  let lhs ← if h?.isSome then ctorIdxApp mi mi.params mi.idxs major else pure major
  let motiveBody ← match h? with
    | none => pure T
    | some h =>
      let rhs ← ctorIdxApp mi (← mi.params.mapM (liftM · nb))
        ((Array.range ni).reverse.map (mkBVar ∘ (· + 1))) (mkBVar 0)
      let hyp := mkApp3 (.const ``Eq [1]) natTy (← liftM lhs nb) rhs
      pure (Expr.forallE h hyp (← liftM T 1) .default)
  let motive := mkLambdas (← popBinders nb) motiveBody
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
  if (← peek) == 124 then advance 1
  repeat
    if (← peek) == 125 then advance 1; break
    let p ← getPos
    let wildcard := (← peek) == 95 && !isIdRest (decodeAt (← read).input (p + 1)).1
    if wildcard then
      -- the catch-all `_ [h] => b`, which makes this a sparse `casesOn`
      advance 1
      if h?.isSome then
        errAt p "`with h` cannot be combined with a catch-all `_`; name its hypothesis as `_ h => …`"
      let h ← if (← nextIsTok "=>") then pure Name.anonymous else readBinderName
      expectTok "=>"
      let (sparseHead, hTy) ← sparseCasesOnHead mi lvls headArgs (alts.map (·.1)) p
      pushBinder { name := h, type := hTy }
      let body ← parseTerm
      let elseAlt := mkLambdas (← popBinders 1) body
      expectTok "}"
      return mkAppN sparseHead (alts.map (·.2) |>.push elseAlt)
    let ctorName ← if (← peek) == 64 then advance 1; readBinderName else readBinderName
    let ctor ← resolveCtor mi.ind ctorName
    let mut fieldNames := #[]
    while !(← nextIsTok "=>") do fieldNames := fieldNames.push (← readBinderName)
    advance 2
    unless fieldNames.size == ctor.numFields do
      errAt p m!"constructor `{ctor.name}` has {ctor.numFields} fields, got {fieldNames.size} names"
    let mut t := minorTys[ctor.cidx]!
    for fn in fieldNames do
      let .forallE _ dom body _ := t | errAt p "match: unexpected minor premise type"
      pushBinder { name := fn, type := dom }
      t := body
    let mut nh := 0
    if let some h := h? then
      let hyp := mkApp3 (.const ``Eq [1]) natTy (← liftM lhs fieldNames.size) (mkNatLit ctor.cidx)
      pushBinder { name := h, type := hyp }
      nh := 1
    let body ← parseTerm
    let alt := mkLambdas (← popBinders (fieldNames.size + nh)) body
    if alts.any (·.1.cidx == ctor.cidx) then errAt p m!"duplicate alternative for `{ctor.name}`"
    alts := alts.push (ctor, alt)
    if (← peek) == 124 then advance 1
  let mut ms := #[]
  for j in [0:nc] do
    let some (_, m) := alts.find? (·.1.cidx == j)
      | err m!"match: missing alternative for `{mi.ind.ctors[j]!}`; add it, or a catch-all `_`"
    ms := ms.push m
  let e := mkAppN head ms
  match h? with
  | none => return e
  | some _ => return mkApp e (mkApp2 (.const ``Eq.refl [1]) natTy lhs)

/-- `if let c x… := t : T motive M [with h] then a else b`: the sparse `casesOn` for `c`, the
`match` with alternatives `c x… => a` and `_ h => b`. -/
partial def parseIfLet (ls : List Level) : M Expr := do
  let p ← getPos
  let ctorName ← if (← peek) == 64 then advance 1; readBinderName else readBinderName
  let mut fieldNames := #[]
  while !(← nextIsTok ":=") do fieldNames := fieldNames.push (← readBinderName)
  advance 2
  let (major, mi, h?, T) ← parseClauses
  let ctor ← resolveCtor mi.ind ctorName
  unless fieldNames.size == ctor.numFields do
    errAt p m!"constructor `{ctor.name}` has {ctor.numFields} fields, got {fieldNames.size} names"
  let nb := mi.motiveBinders.size
  for b in mi.motiveBinders do pushBinder b
  let motive := mkLambdas (← popBinders nb) T
  let casesInfo ← getConstInfo (mkCasesOnName mi.ind.name)
  let lvls ← casesOnLevels mi casesInfo ls
  let headArgs := mi.params ++ #[motive] ++ mi.idxs ++ #[major]
  let minorTys ← forallDomainsM
    (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls) headArgs mi.ind.ctors.length
  let (head, hTy) ← sparseCasesOnHead mi lvls headArgs #[ctor] p
  expectTok "then"
  let mut t := minorTys[ctor.cidx]!
  for fn in fieldNames do
    let .forallE _ dom body _ := t | err "if let: unexpected minor premise type"
    pushBinder { name := fn, type := dom }
    t := body
  let a ← parseTerm
  let thenAlt := mkLambdas (← popBinders fieldNames.size) a
  expectTok "else"
  pushBinder { name := h?.getD .anonymous, type := hTy }
  let b ← parseTerm
  let elseAlt := mkLambdas (← popBinders 1) b
  return mkApp2 head thenAlt elseAlt

end

/-! ## Entry point -/

structure Result where
  expr : Expr
  holes : Array MVarId

/-- Parse `input` into an `Expr` (no type inference).

With `check := true`, the result is checked with the kernel. If that fails, the input is parsed
again, recording source positions, and checked once more bottom-up (`locateError`), so that the
error is reported at the innermost ill-typed subterm. -/
def parse (input : String) (srcOffset : Nat := 0)
    (allowHoles := true) (prep : Expr → MetaM Expr := pure)
    (runTac? : Option (MVarId → String → Nat → MetaM Unit) := none) (check := false) :
    MetaM Result := do
  let inp := input.toUTF8
  let run (record : Bool) : MetaM (Expr × State) := do
    let posRef ← IO.mkRef (skipWs inp 0)
    let ctx : Ctx :=
      { input := inp, posRef, srcOffset, allowHoles, prep, runTac?, record }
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
  return { expr := e, holes := s.holes }

end Lean.Elab.RawTerm
