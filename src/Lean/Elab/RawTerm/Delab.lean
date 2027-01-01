/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Meta.Basic
import Lean.Elab.RawTerm.Lexer
import Lean.Elab.RawTerm.Subst
import Lean.Elab.RawTerm.Case
import Init.While
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Stream
import Init.Data.String.Csimp
import Init.Data.ToString.Extra
import Lean.Meta.Transform
import Lean.Meta.InferType

/-!
Raw Lean delaborator: prints an `Expr` in the raw format.

Closed subterms that occur more than once are bound by top-level meta-lets (`$name := …;`), so
the output is linear in the size of the expression DAG (as far as closed subterms go).
-/

open Lean Meta

namespace Lean.Elab.RawTerm.Delab

def keywords : Std.HashSet String := Std.HashSet.ofList
  ["fun", "forall", "let", "have", "raw_let", "proj", "Sort", "Type", "Prop", "case",
   "as", "with", "return", "then", "else", "_"]

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdFirst c && cs.all isIdRest

/-- `n` in raw syntax, for `isPrintableName n`. -/
def nameToRaw (n : Name) : String :=
  n.toStringWithSep "." (escape := true)

/-- Whether raw terms can express `n`: `«…»` cannot quote a name component containing `»`, and `⟧`
would end the raw term. With `bare`, `n` is printed where a numeral can occur as well (e.g. a local
or a universe level parameter), so that its first component cannot be numeric. -/
def isPrintableName (n : Name) (bare : Bool) : Bool :=
  !n.isAnonymous && !(bare && n.getRoot.isNum) && !n.anyS fun s => s.contains '⟧' || s.contains '»'

def checkPrintableName (n : Name) (bare : Bool) : MetaM Unit := do
  unless isPrintableName n bare do
    throwError "raw delab: raw terms cannot express the name `{n}`: it contains `⟧` or `»`\
      {if bare then ", starts with a number" else ""} or is anonymous"

partial def checkPrintableLevel : Level → MetaM Unit
  | .param n => checkPrintableName n (bare := true)
  | .succ l => checkPrintableLevel l
  | .max a b | .imax a b => do checkPrintableLevel a; checkPrintableLevel b
  | _ => return

/-- A local name; keywords must be quoted since they are only recognized unquoted. -/
def localToRaw (n : Name) : String :=
  match n with
  | .str .anonymous s =>
    if keywords.contains s then idBeginEscape.toString ++ s ++ idEndEscape.toString else nameToRaw n
  | _ => nameToRaw n

/-- Append `l` in raw syntax to `acc`, which is extended in place. -/
partial def appendLevel (acc : String) (l : Level) : String :=
  match l.toNat with
  | some n => acc ++ toString n
  | none =>
    let k := l.getOffset
    let acc := match l.getLevelOffset with
      | .param n => acc ++ nameToRaw n
      | .max a b => appendLevel (appendLevel (acc ++ "(max ") a ++ " ") b ++ ")"
      | .imax a b => appendLevel (appendLevel (acc ++ "(imax ") a ++ " ") b ++ ")"
      -- `exprToRaw` and `printHole` reject universe metavariables
      | .mvar _ => unreachable!
      | _ => acc ++ "0"
    if k == 0 then acc else acc ++ "+" ++ toString k

/-- Append the universe levels `.{l₁, …, lₙ}` to `acc`. -/
def appendLevels (acc : String) (ls : List Level) : String := Id.run do
  let mut acc := acc ++ ".{"
  let mut first := true
  for l in ls do
    unless first do acc := acc ++ ", "
    acc := appendLevel acc l
    first := false
  return acc ++ "}"

def strLitToRaw (s : String) : String := Id.run do
  let mut r := "\""
  for c in s do
    if c == '"' then r := r ++ "\\\""
    else if c == '\\' then r := r ++ "\\\\"
    else if c == '\n' then r := r ++ "\\n"
    else if c == '\t' then r := r ++ "\\t"
    else if c == '\r' then r := r ++ "\\r"
    -- `⟧` would end the raw term
    else if c.toNat < 32 || c == '⟧' then
      r := r ++ "\\u" ++ String.ofList ((Nat.toDigits 16 (0x10000 + c.toNat)).drop 1)
    else r := r.push c
  return r ++ "\""

/-! ## Common subexpression detection -/

def isAtomic : Expr → Bool
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .const .. | .lit .. => true
  | _ => false

/-- Atomic terms are not shared, except holes: a hole that occurs several times is printed once,
with a meta-let, so that parsing gives one hole again. -/
def isUnshared (e : Expr) : Bool :=
  isAtomic e && !e.isMVar

/-! ## Sharing modulo literals

Closed subterms that only differ in their natural number literals (e.g. Mathlib numerals
`OfNat.ofNat ℝ 865 (instOfNatAtLeastTwo 865 … 864 … 863 …)`) are bound by a parametric meta-let
`raw_let $ofNat := fun (n n_1 n_2 : @Nat) => …;` and printed as `($ofNat 865 864 863)`. Literal
positions that are equal in all uses share a parameter; positions that are constant stay literal.
-/

def litMarker : Expr := .const `_raw_lit []

/-- A term with its natural number literals replaced by `litMarker`. -/
structure LitSkeleton where
  skeleton : Expr
  /-- the literals, in traversal order -/
  lits : Array Nat
  /-- the number of nodes that are not literals -/
  nodes : Nat

/-- Replace the natural number literals in `e` by `litMarker` (in a fixed traversal order). Fails
if `e` has more than `budget` nodes, no literals, or already contains `litMarker`. -/
def abstractLits (e : Expr) (budget := 200) : Option LitSkeleton :=
  match (go e).run (#[], budget) with
  | some (e', ls, n) =>
    if ls.isEmpty then none else some { skeleton := e', lits := ls, nodes := budget - n - ls.size }
  | none => none
where
  go (e : Expr) : StateT (Array Nat × Nat) Option Expr := do
    let (ls, n) ← get
    if n == 0 then failure
    set (ls, n - 1)
    match e with
    | .lit (.natVal v) => modify (fun (ls, n) => (ls.push v, n)); return litMarker
    | .app f a => return .app (← go f) (← go a)
    | .lam x t b bi => return .lam x (← go t) (← go b) bi
    | .forallE x t b bi => return .forallE x (← go t) (← go b) bi
    | .letE x t v b nd => return .letE x (← go t) (← go v) (← go b) nd
    | .proj s i e => return .proj s i (← go e)
    -- a marker in the input would be taken for a literal by `fillLits`
    | e@(.const ..) => if e == litMarker then failure else return e
    | e => return e

/-- A literal position of a pattern: a constant literal or a parameter index. -/
inductive LitPos where
  | const (v : Nat)
  | param (p : Nat)
  deriving Inhabited, BEq

/-- Inverse of `abstractLits`: fill the markers, either with a literal (`.inl v`) or with
parameter `p` (`.inr p`) of `np` parameters bound outside of `sk`. -/
def fillLits (sk : Expr) (pos : Array LitPos) (np : Nat) : Expr :=
  (go sk 0).run' 0
where
  go (e : Expr) (d : Nat) : StateM Nat Expr := do
    match e with
    | .const `_raw_lit [] =>
      let i ← modifyGet fun i => (i, i+1)
      match pos[i]! with
      | .const v => return .lit (.natVal v)
      | .param p => return .bvar (d + np - 1 - p)
    | .app f a => return .app (← go f d) (← go a d)
    | .lam x t b bi => return .lam x (← go t d) (← go b (d+1)) bi
    | .forallE x t b bi => return .forallE x (← go t d) (← go b (d+1)) bi
    | .letE x t v b nd => return .letE x (← go t d) (← go v d) (← go b (d+1)) nd
    | .proj s i e => return .proj s i (← go e d)
    | e => return e

/-- A parametric sharing pattern. -/
structure LitPattern where
  pos : Array LitPos
  nparams : Nat

def mkLitPattern (vs : Array (Array Nat)) : LitPattern := Id.run do
  let len := vs[0]!.size
  let col (i : Nat) : Array Nat := vs.map (·[i]!)
  let mut pos : Array LitPos := #[]
  let mut np := 0
  for i in 0...len do
    let c := col i
    if c.all (· == c[0]!) then
      pos := pos.push (.const c[0]!)
    else
      match (List.range i).find? (fun j => col j == c) with
      | some j => pos := pos.push pos[j]!
      | none => pos := pos.push (.param np); np := np + 1
  return { pos, nparams := np }

/-! ## Locally nameless traversal with canonical names

Under binders, both passes open binder bodies with canonical free variables, so that equal terms
stay equal `Expr`s wherever they occur: binder bodies are instantiated with *height markers*, free
variables `_raw_hgt.k` standing for a binder. A binder's height is one more than the highest height
mentioned by the binder term (or `0` if it mentions none), so it does not depend on where the
term occurs, in the spirit of the canonical names of Sato and Pollack ("External and internal
syntax of the λ-calculus", 2010). This way, an open subterm like `instHAdd R inst` is the same
`Expr` at every depth below the binders of `R` and `inst`, a closed term is the same `Expr`
everywhere, and both can be shared by a meta-let placed right after the innermost binder they
mention (their *home*), as in full laziness.

Heights are not depths: an inner binder can have the height of an outer binder that it does not
mention, and then shadows it. The printer therefore maps each height to the innermost binder with
that height.
-/

def markerPrefix : Name := `_raw_hgt

def mkMarker (k : Nat) : Expr := .fvar ⟨.num markerPrefix k⟩

def markerHeight? : Expr → Option Nat
  | .fvar ⟨.num p k⟩ => if p == markerPrefix then some k else none
  | _ => none

/-- Memoized home heights and instantiated binder bodies, shared by both passes. -/
structure Memo where
  homes : Std.HashMap Meta.Sym.ExprPtr (Option Nat) := {}
  bodies : Std.HashMap (Meta.Sym.ExprPtr × Nat) Expr := {}

def maxOpt : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | a, none => a
  | none, b => b

/-- The highest height marker in `e` (its home), if any. -/
partial def homeOf (e : Expr) : StateM Memo (Option Nat) := do
  if !e.hasFVar then return none
  if let some h := (← get).homes[(⟨e⟩ : Meta.Sym.ExprPtr)]? then return h
  let h ← match e with
    | .fvar _ => pure (markerHeight? e)
    | .app f a => do pure (maxOpt (← homeOf f) (← homeOf a))
    | .lam _ t b _ | .forallE _ t b _ => do pure (maxOpt (← homeOf t) (← homeOf b))
    | .letE _ t v b _ => do pure (maxOpt (← homeOf t) (maxOpt (← homeOf v) (← homeOf b)))
    | .mdata _ b | .proj _ _ b => homeOf b
    | _ => pure none
  modify fun m => { m with homes := m.homes.insert ⟨e⟩ h }
  return h

/-- The height of the binder `e` (a `fun`, `∀` or `let`). -/
def heightOf (e : Expr) : StateM Memo Nat :=
  return match ← homeOf e with | some k => k + 1 | none => 0

/-- The body `b` of the binder `e`, instantiated with the marker of its height. -/
def bodyOf (e b : Expr) : StateM Memo Expr := do
  let key : Meta.Sym.ExprPtr × Nat := (⟨b⟩, ← heightOf e)
  if let some r := (← get).bodies[key]? then return r
  let r := b.instantiate1 (mkMarker key.2)
  modify fun m => { m with bodies := m.bodies.insert key r }
  return r

/-- An occurrence of a term: closed terms are counted globally (`0`), open ones per binder
instance, identified by the innermost binder (term) with the term's home height. -/
abbrev OccKey := Expr × USize

structure CountState where
  counts : Std.HashMap OccKey Nat := {}
  /-- literal vectors per skeleton -/
  skeletons : Std.HashMap Expr (Std.HashSet (Array Nat)) := {}
  memo : Memo := {}

def withCountMemo (act : StateM Memo α) : StateM CountState α := do
  let m ← modifyGet fun s => (s.memo, { s with memo := {} })
  let (r, m) := act.run m
  modify fun s => { s with memo := m }
  return r

/-- Count occurrences of subterms (with binder bodies instantiated by height markers). Repeated
subterms are only descended into once (per binder instance, see `OccKey`). Also records the
literal skeletons of small subterms. `ctx` maps each height to the innermost binder with that
height. -/
partial def countOcc (e : Expr) (litPatterns : Bool) (ctx : PersistentHashMap Nat USize := {}) :
    StateM CountState Unit := do
  if isUnshared e then return
  let home ← withCountMemo (homeOf e)
  let key := (e, match home with | some k => ctx.findD k 0 | none => 0)
  let c := (← get).counts.getD key 0
  modify fun s => { s with counts := s.counts.insert key (c+1) }
  if c > 0 then return
  -- only for terms that mention no binder: open ones differ per binder height, so they would
  -- rarely be reused, and their bodies could not use other patterns
  if litPatterns && home.isNone then
    if let some { skeleton := sk, lits := ls, nodes } := abstractLits e then
      if nodes ≥ 4 then
        modify fun s => { s with skeletons := s.skeletons.alter sk fun
          | some vs => some (vs.insert ls)
          | none => some (({} : Std.HashSet (Array Nat)).insert ls) }
  let go (e : Expr) := countOcc e litPatterns ctx
  let goBody (b : Expr) := do
    let body ← withCountMemo (bodyOf e b)
    countOcc body litPatterns (ctx.insert (← withCountMemo (heightOf e)) (exprPtr e))
  match e with
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; goBody b
  | .letE _ t v b _ => go t; go v; goBody b
  | .mdata _ e => go e
  | .proj _ _ e => go e
  | _ => return

/-! ## Printing -/

/-- Raw terms have no syntax for universe metavariables. -/
def checkNoLevelMVars (e : Expr) : MetaM Unit := do
  if e.hasLevelMVar then
    throwError "raw delab: the term contains universe metavariables, which raw terms cannot \
      express{indentExpr e}"

/-- Output text, concatenated in constant time and rendered once at the end. -/
inductive Doc where
  | empty
  | str (s : String)
  | cat (a b : Doc)
  deriving Inhabited

instance : Append Doc := ⟨.cat⟩

def Doc.render (d : Doc) : String := Id.run do
  let mut out := ""
  let mut todo := #[d]
  while h : todo.size > 0 do
    let d := todo.back
    todo := todo.pop
    match d with
    | .empty => pure ()
    | .str s => out := out ++ s
    | .cat a b => todo := todo.push b |>.push a
  return out

/-- Output of one scope: the top level, or the body of a binder. Meta-lets whose home is this
scope are collected in `defOut` and printed before `out`. If the scope's text starts with a
binder keyword, it is kept apart in `leadKw`, so that the enclosing binder can group with it. -/
structure Frame where
  out : Doc := .empty
  defOut : Doc := .empty
  leadKw : Option String := none
  defs : Std.HashMap Expr String := {}
  deriving Inhabited

def Frame.text (f : Frame) : Doc :=
  f.defOut ++ (match f.leadKw with | some kw => .str kw | none => .empty) ++ f.out

/-- The numeric suffix of a binder name `base_idx`. -/
structure NameSuffix where
  base : String
  idx : Nat

/-- The printed name of a binder, and its suffix if it has one. -/
structure BinderName where
  name : String
  suffix? : Option NameSuffix := none

structure PrintState where
  /-- `frames[0]` is the top level, `frames[p+1]` the body of the binder at position `p` -/
  frames : Array Frame := #[{}]
  /-- printed names of the binders, by position -/
  names : Array String := #[]
  /-- height ↦ positions of the binders with that height, innermost first -/
  heightPos : Std.HashMap Nat (List Nat) := {}
  /-- by position: the binder (see `OccKey`) -/
  binders : Array USize := #[]
  /-- names currently in scope (binders and local context) -/
  used : Std.HashSet String := {}
  /-- per base name, the next new suffix, and the suffixes of names that left scope -/
  nameNext : Std.HashMap String Nat := {}
  nameFree : Std.HashMap String (List Nat) := {}
  /-- by position: the base name and suffix of the binder's name, if it has one -/
  nameSuffix : Array (Option NameSuffix) := #[]
  counts : Std.HashMap OccKey Nat := {}
  defNames : Std.HashSet String := {}
  defNext : Std.HashMap String Nat := {}
  patterns : Std.HashMap Expr LitPattern := {}
  memo : Memo := {}
  /-- total output size so far, for `maxBytes` -/
  size : Nat := 0
  /-- abort when the output exceeds this many bytes (0: unlimited) -/
  maxBytes : Nat := 0

abbrev PrintM := StateT PrintState MetaM

def withMemo (act : StateM Memo α) : PrintM α := do
  let m ← modifyGet fun s => (s.memo, { s with memo := {} })
  let (r, m) := act.run m
  modify fun s => { s with memo := m }
  return r

/-- Apply `f` to the current frame, in place. -/
@[inline] def modifyTop (f : Frame → Frame) : PrintM Unit :=
  modify fun st => { st with frames := st.frames.modify (st.frames.size - 1) f }

/-- Add `n` bytes to the output size, checking `maxBytes`. -/
def addSize (n : Nat) : PrintM Unit := do
  modify fun st => { st with size := st.size + n }
  let st ← get
  if st.maxBytes != 0 && st.size > st.maxBytes then
    throwError "raw delab: output exceeds {st.maxBytes} bytes"

/-- Append new text to the current frame. -/
def emit (s : String) : PrintM Unit := do
  modifyTop fun f => { f with out := f.out ++ .str s }
  addSize s.utf8ByteSize

/-- Append already emitted text (moved, so not counted again). -/
def emitDoc (d : Doc) : PrintM Unit :=
  modifyTop fun f => { f with out := f.out ++ d }

/-- Emit a binder keyword; at the start of a scope, it is kept apart (see `Frame`). -/
def emitLeadKw (kw : String) : PrintM Unit := do
  let f := (← get).frames.back!
  if f.leadKw.isNone && f.out matches .empty then
    modifyTop ({ · with leadKw := some kw })
    addSize kw.utf8ByteSize
  else
    emit kw

/-- Run `act` and return the text it emits into the current frame (instead of emitting it).
Meta-lets it defines still go to their home frames. -/
def capture (act : PrintM Unit) : PrintM Doc := do
  let f := (← get).frames.back!
  let (savedOut, savedKw) := (f.out, f.leadKw)
  modifyTop ({ · with out := .empty, leadKw := none })
  act
  let f := (← get).frames.back!
  let text := (match f.leadKw with | some kw => Doc.str kw | none => .empty) ++ f.out
  modifyTop ({ · with out := savedOut, leadKw := savedKw })
  return text

def baseName (n : Name) : String :=
  let n := n.eraseMacroScopes
  match n with
  | .str _ s => if isIdent s && !keywords.contains s then s else "x"
  | _ => "x"

/-- A name for a binder with base name `n` that is not in scope. Suffixes of names that left scope
are reused, most recent first. -/
def freshName (n : Name) : PrintM BinderName := do
  let base := baseName n
  let used := (← get).used
  if !used.contains base then return { name := base }
  let mut free := (← get).nameFree.getD base []
  let mut i := 0
  repeat
    match free with
    | j :: rest =>
      free := rest
      if !used.contains (base ++ "_" ++ toString j) then i := j; break
    | [] =>
      i := (← get).nameNext.getD base 1
      while used.contains (base ++ "_" ++ toString i) do i := i + 1
      modify fun st => { st with nameNext := st.nameNext.insert base (i + 1) }
      break
  modify fun st => { st with nameFree := st.nameFree.insert base free }
  return { name := base ++ "_" ++ toString i, suffix? := some { base, idx := i } }

/-- Enter the binder named `nm` with height `hgt`: its name comes into scope, and a frame for its
body is pushed. -/
def pushBinder (nm : BinderName) (hgt : Nat) (binder : Expr) : PrintM Unit :=
  modify fun st => { st with
    heightPos := st.heightPos.alter hgt fun ps => some (st.names.size :: ps.getD [])
    binders := st.binders.push (exprPtr binder)
    names := st.names.push nm.name
    nameSuffix := st.nameSuffix.push nm.suffix?
    used := st.used.insert nm.name
    frames := st.frames.push {} }

/-- Leave the binder with height `hgt`, returning the frame of its body. -/
def popBinder (hgt : Nat) : PrintM Frame := do
  let f := (← get).frames.back!
  modify fun st =>
    { st with
      heightPos := st.heightPos.alter hgt fun | some (_ :: ps) => some ps | _ => none
      used := st.used.erase st.names.back!
      names := st.names.pop
      nameFree := match st.nameSuffix.back! with
        | some { base, idx } => st.nameFree.alter base fun is => some (idx :: is.getD [])
        | none => st.nameFree
      nameSuffix := st.nameSuffix.pop
      binders := st.binders.pop
      frames := st.frames.pop }
  return f

def shareBase (e : Expr) : String :=
  match e.getAppFn with
  | .const n _ => match n with | .str _ s => if isIdent s then s else "s" | _ => "s"
  | .lam .. => "fn"
  | .forallE .. => "ty"
  | _ => "s"

def shareName (e : Expr) (base? : Option String := none) : PrintM String := do
  let base := base?.getD (shareBase e)
  let mut cand := base
  if (← get).defNames.contains base then
    let mut i := (← get).defNext.getD base 1
    while (← get).defNames.contains (base ++ "_" ++ toString i) do i := i + 1
    cand := base ++ "_" ++ toString i
    modify fun st => { st with defNext := st.defNext.insert base (i + 1) }
  modify fun st => { st with defNames := st.defNames.insert cand }
  return cand

/-- The current binder instance of height `k` (see `OccKey`). -/
def instanceOf (k : Nat) : PrintM USize := do
  let st ← get
  let some (p :: _) := st.heightPos[k]? | throwError "raw delab: unbound height {k}"
  return st.binders[p]!

def isShared (e : Expr) : PrintM Bool := do
  if isUnshared e || e.hasLooseBVars then return false
  let inst ← match ← withMemo (homeOf e) with
    | none => pure 0
    | some k => instanceOf k
  return (← get).counts.getD (e, inst) 0 ≥ 2

/-- The index of the frame of the scope where a meta-let for `e` is placed: the body of the
innermost binder with the height of `e`'s home. -/
def homeFrame (e : Expr) : PrintM Nat := do
  match ← withMemo (homeOf e) with
  | none => return 0
  | some k =>
    let some (p :: _) := (← get).heightPos[k]? | throwError "raw delab: unbound height {k}"
    return p + 1

/-- If `e` is printed through a literal pattern: the pattern's function and the literal
arguments. -/
def patternUse? (e : Expr) : PrintM (Option (Expr × Array Nat)) := do
  if (← get).patterns.isEmpty || isAtomic e || e.hasLooseBVars then return none
  let some { skeleton := sk, lits := ls, .. } := abstractLits e | return none
  let some pat := (← get).patterns[sk]? | return none
  let some args := patArgs pat ls | return none
  let fn := (List.range pat.nparams).foldr (init := fillLits sk pat.pos pat.nparams)
    fun _ b => .lam `n (.const ``Nat []) b .default
  return some (fn, args)
where
  /-- the parameter values for literals `ls`, if they fit the pattern -/
  patArgs (pat : LitPattern) (ls : Array Nat) : Option (Array Nat) := Id.run do
    let mut args : Array (Option Nat) := Array.replicate pat.nparams none
    for h : i in 0...ls.size do
      match pat.pos[i]! with
      | .const v => if v != ls[i] then return none
      | .param p => match args[p]! with
        | some v => if v != ls[i] then return none
        | none => args := args.set! p (some ls[i])
    return args.mapM id

/-- Is `e` printed as an application `(f a₁ … aₙ)` by `prCore`? -/
def isPlainApp (e : Expr) : PrintM Bool := do
  return e.isApp && !e.getAppFn.isMVar && !(← isShared e) && (← patternUse? e).isNone &&
    (← caseView? e).isNone

/-- Is `e` the start of a chain of at least `n` applications, each in the last argument of the
previous one? -/
def isAppChain (e : Expr) (n : Nat) : PrintM Bool := do
  let mut e := e
  for _ in 0...n do
    unless ← isPlainApp e do return false
    e := e.appArg!
  return true

/-- Split the application `e` into a head and arguments: the head is the longest shared proper
prefix of the spine, so that it is printed as a meta-let. -/
def splitApp (e : Expr) : PrintM (Expr × Array Expr) := do
  let mut f := e.appFn!
  let mut nargs := 1
  while f.isApp && !(← isShared f) do
    f := f.appFn!
    nargs := nargs + 1
  return (f, e.getBoundedAppArgs nargs)

mutual

partial def printTerm (e : Expr) : PrintM Unit := do
  if (← isShared e) then emit ("$" ++ (← defOf e)) else
  if let some (fn, args) ← patternUse? e then
    emit ("($" ++ (← defOf fn (base? := shareBase e)))
    for a in args do emit (" " ++ toString a)
    emit ")"
    return
  printCore e

/-- Return the meta-let name for the shared term `e`, emitting its definition in its home scope
if needed. -/
partial def defOf (e : Expr) (base? : Option String := none) : PrintM String := do
  let fi ← homeFrame e
  if let some n := (← get).frames[fi]!.defs[e]? then return n
  let name ← shareName e base?
  let text ← capture (printCore e)
  let head := "raw_let $" ++ name ++ " := "
  let tail := ";\n"
  addSize (head.utf8ByteSize + tail.utf8ByteSize)
  let defText := Doc.str head ++ text ++ .str tail
  modify fun st => { st with
    frames := st.frames.modify fi fun home =>
      { home with defOut := home.defOut ++ defText, defs := home.defs.insert e name } }
  return name

/-- Arguments that are binders are parenthesized for readability (`(t)` is just `t`). -/
partial def printArg (e : Expr) : PrintM Unit := do
  match e with
  | .lam .. | .forallE .. | .letE .. | .proj .. =>
    if (← isShared e) then printTerm e else emit "("; printTerm e; emit ")"
  | _ => printTerm e

/-- Print the binder `e` (a `fun`/`∀`). Consecutive binders are grouped unless a meta-let has to
be placed between them. -/
partial def printBinder (e : Expr) (isLam : Bool) (n : Name) (t b : Expr) (bi : BinderInfo) :
    PrintM Unit := do
  let kw := if isLam then "fun " else "∀ "
  emitLeadKw kw
  emit bi.leftBracket.toString
  -- the type is printed before the binder's name comes into scope
  let ty ← capture (printTerm t)
  let nm ← freshName n
  emit (nm.name ++ " : "); emitDoc ty; emit bi.rightBracket.toString
  let hgt ← withMemo (heightOf e)
  let body ← withMemo (bodyOf e b)
  pushBinder nm hgt e
  let bodyShared ← isShared body
  printTerm body
  let f ← popBinder hgt
  -- group with a directly following binder of the same kind if no meta-let sits in between
  if f.defOut matches .empty && f.leadKw == some kw && !bodyShared then
    emit " "
    emitDoc f.out
  else
    emit (if isLam then " => " else ", ")
    emitDoc f.text

/-- Print the application `e` as `(f a₁ … aₙ)`. A long chain of applications in the last argument
is printed as `(f a <| g b <| h c <| …)` rather than `(f a (g b (h c …)))`. -/
partial def printApp (e : Expr) : PrintM Unit := do
  emit "("
  let mut e := e
  let mut chain := false
  repeat
    let (f, args) ← splitApp e
    -- a shared `fun` in head position would be beta-reduced by the parser
    if f.isLambda then emit "("; printCore f; emit ")" else printTerm f
    for a in args.pop do
      emit " "
      printArg a
    let last := args.back!
    if ← (if chain then isPlainApp last else isAppChain last 4) then
      emit " <| "
      chain := true
      e := last
    else
      emit " "
      printArg last
      break
  emit ")"

partial def printCore (e : Expr) : PrintM Unit := do
  match e with
  | .bvar i => emit ("#" ++ toString i)
  | .fvar fid =>
    if let some k := markerHeight? e then
      let st ← get
      let some (p :: _) := st.heightPos[k]? | throwError "raw delab: unbound height {k}"
      emit st.names[p]!
    else
      let some decl := (← getLCtx).find? fid | throwError "raw delab: unknown free variable"
      checkPrintableName decl.userName (bare := true)
      -- the parser resolves the name to the innermost local with that name
      unless (← getLCtx).findFromUserName? decl.userName |>.any (·.fvarId == fid) do
        throwError "raw delab: the local `{decl.userName}` is shadowed by a later local of the \
          same name, which raw terms cannot express"
      emit (localToRaw decl.userName)
  | .mvar _ => printHole e
  | .sort l =>
    match l with
    | .zero => emit "Prop"
    | .succ .zero => emit "Type"
    | .succ l => checkPrintableLevel l; emit (appendLevels "Type" [l])
    | l => checkPrintableLevel l; emit (appendLevels "Sort" [l])
  | .const n ls =>
    checkPrintableName n (bare := false)
    for l in ls do checkPrintableLevel l
    emit ("@" ++ nameToRaw n)
    unless ls.isEmpty do
      emit (appendLevels "" ls)
  | .lit (.natVal n) => emit (toString n)
  | .lit (.strVal s) => emit (strLitToRaw s)
  | .lit (.byteArrayVal bs) => emit bs.quote
  | .mdata _ e => printTerm e
  | .proj s i e =>
    checkPrintableName s (bare := false)
    emit ("proj @" ++ nameToRaw s ++ " " ++ toString i ++ " ")
    printTerm e
  | .app .. =>
    if e.getAppFn.isMVar then return ← printHole e
    if let some v ← caseView? e then return ← printCase v
    printApp e
  | .lam n t b bi => printBinder e (isLam := true) n t b bi
  | .forallE n t b bi => printBinder e (isLam := false) n t b bi
  | .letE n t v b nondep =>
    emit (if nondep then "have " else "let ")
    let tDoc ← capture (printTerm t)
    let vDoc ← capture (printTerm v)
    let nm ← freshName n
    emit (nm.name ++ " : "); emitDoc tDoc
    emit " := "; emitDoc vDoc; emit "; "
    let hgt ← withMemo (heightOf e)
    let body ← withMemo (bodyOf e b)
    pushBinder nm hgt e
    printTerm body
    let f ← popBinder hgt
    emitDoc f.text

partial def printCase (v : CaseView) : PrintM Unit := do
  unless v.extra.isEmpty do emit "("
  emit "case"
  if let some l := v.motiveLvl? then
    checkPrintableLevel l
    emit (appendLevels "" [l])
  emit " "
  printTerm v.major
  emit " : "
  printTerm v.majorTy
  let nb := v.ind.numIndices + 1
  if v.nondep then
    let mut body := v.motiveFn
    for _ in 0...nb do body := body.bindingBody!
    emit " returns "
    printTerm body
  else
    emit " motive "
    printTerm v.motiveFn
  emit " {"
  for minor in v.minors, ctor in v.ctors, i in 0...v.minors.size do
    emit (if i == 0 then " " else " | ")
    emit (ctorToRaw v.ind.name ctor)
    printAltBinders minor (← getConstInfoCtor ctor).numFields
  if let some el := v.else? then
    emit " | _"
    if el.bindingBody!.hasLooseBVars then printAltBinders el 1
    else emit " => "; printTerm el.bindingBody!
  emit " }"
  unless v.extra.isEmpty do
    for a in v.extra do emit " "; printArg a
    emit ")"
where
  ctorToRaw (indName c : Name) : String :=
    match c with
    | .str p s =>
      if p == indName && isIdent s && !keywords.contains s then s else "@" ++ nameToRaw c
    | _ => "@" ++ nameToRaw c

/-- Print the `case` alternative `e`, which binds `n` fields (or the catch-all's hypothesis), as
` x₁ … xₙ => body`: the binders have no types, since the parser computes them from the `casesOn`
type. Meta-lets placed at these binders come after the `=>`. -/
partial def printAltBinders (e : Expr) (n : Nat) : PrintM Unit := do
  if n == 0 then emit " => "; return ← printTerm e
  let mut cur := e
  let mut names := #[]
  let mut hgts := #[]
  for _ in 0...n do
    let .lam x _ b _ := cur | throwError "raw delab: expected {n} binders"
    let nm ← freshName x
    let hgt ← withMemo (heightOf cur)
    let body ← withMemo (bodyOf cur b)
    pushBinder nm hgt cur
    names := names.push nm.name
    hgts := hgts.push hgt
    cur := body
  printTerm cur
  -- the text of each binder's scope goes into the enclosing scope; the outermost one after the
  -- names, so that no meta-let comes before the `=>`
  let mut text := Doc.empty
  for hgt in hgts.reverse, i in 0...n do
    let f ← popBinder hgt
    text := f.text
    if i + 1 < n then emitDoc text
  for nm in names do emit (" " ++ nm)
  emit " => "
  emitDoc text

/-- Print an unassigned metavariable `?m`, or `?m a₁ … aₙ` as built by `elimMVarDeps` under
binders, as a typed hole. A delayed-assigned `?m` is named after its pending goal. -/
partial def printHole (e : Expr) : PrintM Unit := do
  let .mvar m := e.getAppFn | unreachable!
  let goal := match (← getDelayedMVarAssignment? m) with
    | some d => d.mvarIdPending
    | none => m
  let userName := (← goal.getDecl).userName
  let ty ← instantiateForall (← instantiateMVars (← m.getDecl).type) e.getAppArgs
  checkNoLevelMVars ty
  -- the type is a new term, not seen by the counting pass: count it now
  let mut ctx : PersistentHashMap Nat USize := {}
  for (k, _) in (← get).heightPos do
    ctx := ctx.insert k (← instanceOf k)
  let (counts, memo) ← modifyGet fun st =>
    ((st.counts, st.memo), { st with counts := {}, memo := {} })
  let ((), cs) := (countOcc ty false ctx).run { counts, memo }
  modify fun st => { st with counts := cs.counts, memo := cs.memo }
  let nm := if userName.isAnonymous || userName.hasMacroScopes || !isPrintableName userName (bare := true) then "_"
    else localToRaw userName
  emit ("(?" ++ nm ++ " : ")
  printTerm ty
  emit ")"

end

/-- Replace the constants that are in the current environment but not in `oldEnv` (e.g.
matchers and abstracted proofs created while elaborating a term) by their values, so that the
term only mentions constants that exist independently of that elaboration, or that the parser
creates again (sparse `casesOn`, reserved names such as equation lemmas). Applications of
such constants are beta-reduced. Each shared subterm is visited once. -/
public def inlineNewConsts (oldEnv : Environment) (e : Expr) : CoreM Expr := do
  let env ← getEnv
  -- sparse `casesOn` and reserved names (such as equation lemmas) are kept: the parser creates
  -- them again
  let isNew (n : Name) := !oldEnv.contains n && env.contains n && !isSparseCasesOn env n &&
    !isReservedName env n
  Core.transform e fun e => do
    let .const n ls := e.getAppFn | return .continue
    unless isNew n do return .continue
    let v ← instantiateValueLevelParams (← getConstInfo n) ls (allowOpaque := true)
    let args := e.getAppArgs
    let k := min v.getNumHeadLambdas args.size
    let mut body := v
    for _ in 0...k do body := body.bindingBody!
    -- unlike `Meta.deltaExpand`, also beta-reduce where an argument (e.g. a matcher's motive or
    -- alternative) becomes the head of an application
    return .visit (mkAppN (body.instantiateBetaRevRange 0 k args) (args.extract k args.size))

/-- Print `e` in raw syntax. With `share := true`, repeated subterms become meta-lets, placed
after the innermost binder they mention. -/
public def exprToRaw (e : Expr) (share := true) (maxBytes := 0) (litPatterns := true) : MetaM String := do
  checkNoLevelMVars e
  let e := stripMData e
  let cs := if share then (countOcc e litPatterns |>.run {}).2 else {}
  let mut patterns := {}
  for (sk, vs) in cs.skeletons do
    if vs.size ≥ 2 then patterns := patterns.insert sk (mkLitPattern vs.toArray)
  let mut used : Std.HashSet String := {}
  for decl in (← getLCtx) do
    if (markerHeight? decl.toExpr).isSome then
      throwError "raw delab: the local `{decl.userName}` has the free variable id \
        `{decl.fvarId.name}`, which the raw term printer reserves for its own use"
    used := used.insert (localToRaw decl.userName)
  let ((), st) ← (printTerm e).run { counts := cs.counts, memo := cs.memo, used, maxBytes, patterns }
  return st.frames[0]!.text.render

end Lean.Elab.RawTerm.Delab
