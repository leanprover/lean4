/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Joachim Breitner
-/
module

prelude
public import Lean.Elab.RawTerm.Parser
import Init.While
import Init.Data.String.Csimp
import Init.Data.ToString.Extra
import Lean.Meta.Transform
import Lean.Meta.Constructions.SparseCasesOn

/-!
Raw Lean delaborator: prints an `Expr` in the raw format.

Closed subterms that occur more than once are bound by top-level meta-lets (`$name := …;`), so
the output is linear in the size of the expression DAG (as far as closed subterms go).
-/

public section

open Lean Meta

namespace Lean.Elab.RawTerm.Delab

def keywords : Std.HashSet String := Std.HashSet.ofList
  ["fun", "forall", "let", "have", "raw_let", "proj", "Sort", "Type", "Prop", "match", "if",
   "as", "with", "return", "then", "else", "_"]

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdFirst c && cs.all isIdRest

def componentToRaw (s : String) : String :=
  if isIdent s then s else "«" ++ s ++ "»"

def nameToRaw : Name → String
  | .anonymous => "«»"
  | .str .anonymous s => componentToRaw s
  | .str p s => nameToRaw p ++ "." ++ componentToRaw s
  | .num .anonymous n => "«" ++ toString n ++ "»"
  | .num p n => nameToRaw p ++ "." ++ toString n

/-- Whether raw terms can express `n`: `«…»` cannot quote a name component containing `»`, `⟧`
would end the raw term, and a numeric first component would be read as a string (`«7»`). -/
def isPrintableName (n : Name) : Bool :=
  !n.isAnonymous && !n.getRoot.isNum && !n.anyS fun s => s.contains '⟧' || s.contains '»'

def checkPrintableName (n : Name) : MetaM Unit := do
  unless isPrintableName n do
    throwError "raw delab: raw terms cannot express the name `{n}`: it contains `⟧` or `»`, starts \
      with a number or is anonymous"

partial def checkPrintableLevel : Level → MetaM Unit
  | .param n => checkPrintableName n
  | .succ l => checkPrintableLevel l
  | .max a b | .imax a b => do checkPrintableLevel a; checkPrintableLevel b
  | _ => return

/-- A local name; keywords must be quoted since they are only recognized unquoted. -/
def localToRaw (n : Name) : String :=
  match n with
  | .str .anonymous s => if keywords.contains s then "«" ++ s ++ "»" else componentToRaw s
  | _ => nameToRaw n

partial def levelToRaw (l : Level) : String :=
  match l.toNat with
  | some n => toString n
  | none =>
    let k := l.getOffset
    let base := match l.getLevelOffset with
      | .param n => nameToRaw n
      | .max a b => "(max " ++ levelToRaw a ++ " " ++ levelToRaw b ++ ")"
      | .imax a b => "(imax " ++ levelToRaw a ++ " " ++ levelToRaw b ++ ")"
      | .mvar _ => "?u"
      | _ => "0"
    if k == 0 then base else base ++ "+" ++ toString k

def strLitToRaw (s : String) : String := Id.run do
  let mut r := "\""
  for c in s.toList do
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

/-- Replace the natural number literals in `e` by `litMarker` (in a fixed traversal order),
returning the skeleton, the literals and the number of non-literal nodes. Fails if `e` has more
than `budget` nodes, no literals, or already contains `litMarker`. -/
def abstractLits (e : Expr) (budget := 200) : Option (Expr × Array Nat × Nat) :=
  match (go e).run (#[], budget) with
  | some (e', ls, n) => if ls.isEmpty then none else some (e', ls, budget - n - ls.size)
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
      | .const v => return mkRawNatLit v
      | .param p => return mkBVar (d + np - 1 - p)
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
  for i in [0:len] do
    let c := col i
    if c.all (· == c[0]!) then
      pos := pos.push (.const c[0]!)
    else
      match (List.range i).find? (fun j => col j == c) with
      | some j => pos := pos.push pos[j]!
      | none => pos := pos.push (.param np); np := np + 1
  return { pos, nparams := np }

/-! ## Locally nameless traversal

Both the counting and the printing pass instantiate binder bodies with *level markers*: free
variables `_raw_lvl.k` standing for a binder. A binder's level is one more than the highest level
mentioned by the binder term (or `0` if it mentions none), so it does not depend on where the
term occurs. This way, an open subterm like `instHAdd R inst` is the same `Expr` at every depth
below the binders of `R` and `inst`, a closed term is the same `Expr` everywhere, and both can be
shared by a meta-let placed right after the innermost binder they mention (their *home*).

The levels of binders are not their depths: an inner binder can have the level of an outer
binder that it does not mention, and then shadows it. The printer therefore maps each level to
the innermost binder with that level.
-/

def markerPrefix : Name := `_raw_lvl

def mkMarker (k : Nat) : Expr := .fvar ⟨.num markerPrefix k⟩

def markerLevel? : Expr → Option Nat
  | .fvar ⟨.num p k⟩ => if p == markerPrefix then some k else none
  | _ => none

/-- Memoized home levels and instantiated binder bodies, shared by both passes. Keys are
pointers; `keep` keeps the keys alive. -/
structure Memo where
  homes : Std.HashMap USize (Option Nat) := {}
  bodies : Std.HashMap (USize × Nat) Expr := {}
  keep : Array Expr := #[]

private def maxOpt : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | a, none => a
  | none, b => b

/-- The highest level marker in `e` (its home), if any. -/
partial def homeOf (e : Expr) : StateM Memo (Option Nat) := do
  if !e.hasFVar then return none
  if let some h := (← get).homes[exprPtr e]? then return h
  let h ← match e with
    | .fvar _ => pure (markerLevel? e)
    | .app f a => do pure (maxOpt (← homeOf f) (← homeOf a))
    | .lam _ t b _ | .forallE _ t b _ => do pure (maxOpt (← homeOf t) (← homeOf b))
    | .letE _ t v b _ => do pure (maxOpt (← homeOf t) (maxOpt (← homeOf v) (← homeOf b)))
    | .mdata _ b | .proj _ _ b => homeOf b
    | _ => pure none
  modify fun m => { m with homes := m.homes.insert (exprPtr e) h, keep := m.keep.push e }
  return h

/-- The level of the binder `e` (a `fun`, `∀` or `let`). -/
def levelOf (e : Expr) : StateM Memo Nat :=
  return match ← homeOf e with | some k => k + 1 | none => 0

/-- The body `b` of the binder `e`, instantiated with the marker of its level. -/
def bodyOf (e b : Expr) : StateM Memo Expr := do
  let key := (exprPtr b, ← levelOf e)
  if let some r := (← get).bodies[key]? then return r
  let r := b.instantiate1 (mkMarker key.2)
  modify fun m => { m with bodies := m.bodies.insert key r, keep := m.keep.push b }
  return r

/-- An occurrence of a term: closed terms are counted globally (`0`), open ones per binder
instance, identified by the innermost binder (term) with the term's home level. -/
abbrev OccKey := Expr × USize

structure CountState where
  counts : Std.HashMap OccKey Nat := {}
  /-- literal vectors per skeleton -/
  skeletons : Std.HashMap Expr (Std.HashSet (Array Nat)) := {}
  memo : Memo := {}

def withMemoC (act : StateM Memo α) : StateM CountState α := do
  let m ← modifyGet fun s => (s.memo, { s with memo := {} })
  let (r, m) := act.run m
  modify fun s => { s with memo := m }
  return r

/-- Count occurrences of subterms (with binder bodies instantiated by level markers). Repeated
subterms are only descended into once (per binder instance, see `OccKey`). Also records the
literal skeletons of small subterms. `ctx` maps each level to the innermost binder with that
level. -/
partial def countOcc (e : Expr) (litPatterns : Bool) (ctx : PersistentHashMap Nat USize := {}) :
    StateM CountState Unit := do
  if isUnshared e then return
  let home ← withMemoC (homeOf e)
  let key := (e, match home with | some k => ctx.findD k 0 | none => 0)
  let c := (← get).counts.getD key 0
  modify fun s => { s with counts := s.counts.insert key (c+1) }
  if c > 0 then return
  -- only for terms that mention no binder: open ones differ per binder level, so they would
  -- rarely be reused, and their bodies could not use other patterns
  if litPatterns && home.isNone then
    if let some (sk, ls, nodes) := abstractLits e then
      if nodes ≥ 4 then
        modify fun s => { s with skeletons := s.skeletons.alter sk fun
          | some vs => some (vs.insert ls)
          | none => some (({} : Std.HashSet (Array Nat)).insert ls) }
  let go (e : Expr) := countOcc e litPatterns ctx
  let goBody (b : Expr) := do
    let body ← withMemoC (bodyOf e b)
    countOcc body litPatterns (ctx.insert (← withMemoC (levelOf e)) (exprPtr e))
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

structure PState where
  /-- `frames[0]` is the top level, `frames[p+1]` the body of the binder at position `p` -/
  frames : Array Frame := #[{}]
  /-- printed names of the binders, by position -/
  names : Array String := #[]
  /-- level ↦ positions of the binders with that level, innermost first -/
  levelPos : Std.HashMap Nat (List Nat) := {}
  /-- by position: the binder (see `OccKey`) -/
  binders : Array USize := #[]
  /-- names currently in scope (binders and local context) -/
  used : Std.HashSet String := {}
  /-- per base name, the next new suffix, and the suffixes of names that left scope -/
  nameNext : Std.HashMap String Nat := {}
  nameFree : Std.HashMap String (List Nat) := {}
  /-- by position: the base name and suffix of the binder's name, if it has one -/
  nameSuffix : Array (Option (String × Nat)) := #[]
  counts : Std.HashMap OccKey Nat := {}
  defNames : Std.HashSet String := {}
  defNext : Std.HashMap String Nat := {}
  patterns : Std.HashMap Expr LitPattern := {}
  memo : Memo := {}
  /-- total output size so far, for `maxBytes` -/
  size : Nat := 0
  /-- abort when the output exceeds this many bytes (0: unlimited) -/
  maxBytes : Nat := 0

abbrev PM := StateT PState MetaM

def withMemo (act : StateM Memo α) : PM α := do
  let m ← modifyGet fun s => (s.memo, { s with memo := {} })
  let (r, m) := act.run m
  modify fun s => { s with memo := m }
  return r

/-- Apply `f` to the current frame, in place. -/
@[inline] def modifyTop (f : Frame → Frame) : PM Unit :=
  modify fun st => { st with frames := st.frames.modify (st.frames.size - 1) f }

def checkSize : PM Unit := do
  let st ← get
  if st.maxBytes != 0 && st.size > st.maxBytes then
    throwError "raw delab: output exceeds {st.maxBytes} bytes"

/-- Append new text to the current frame. -/
def emit (s : String) : PM Unit := do
  modifyTop fun f => { f with out := f.out ++ .str s }
  modify fun st => { st with size := st.size + s.utf8ByteSize }
  checkSize

/-- Append already emitted text (moved, so not counted again). -/
def emitDoc (d : Doc) : PM Unit :=
  modifyTop fun f => { f with out := f.out ++ d }

/-- Emit a binder keyword; at the start of a scope, it is kept apart (see `Frame`). -/
def emitLeadKw (kw : String) : PM Unit := do
  let f := (← get).frames.back!
  if f.leadKw.isNone && f.out matches .empty then
    modifyTop ({ · with leadKw := some kw })
    modify fun st => { st with size := st.size + kw.utf8ByteSize }
  else
    emit kw

/-- Run `act` and return the text it emits into the current frame (instead of emitting it).
Meta-lets it defines still go to their home frames. -/
def capture (act : PM Unit) : PM Doc := do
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

/-- A name for a binder with base name `n` that is not in scope, with its base and suffix.
Suffixes of names that left scope are reused, most recent first. -/
def freshName (n : Name) : PM (String × Option (String × Nat)) := do
  let base := baseName n
  let used := (← get).used
  if !used.contains base then return (base, none)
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
  return (base ++ "_" ++ toString i, some (base, i))

/-- Enter the binder named `nm` with level `lvl`: its name comes into scope, and a frame for its
body is pushed. -/
def pushBinder (nm : String × Option (String × Nat)) (lvl : Nat) (binder : Expr) : PM Unit :=
  modify fun st => { st with
    levelPos := st.levelPos.alter lvl fun ps => some (st.names.size :: ps.getD [])
    binders := st.binders.push (exprPtr binder)
    names := st.names.push nm.1
    nameSuffix := st.nameSuffix.push nm.2
    used := st.used.insert nm.1
    frames := st.frames.push {} }

/-- Leave the binder with level `lvl`, returning the frame of its body. -/
def popBinder (lvl : Nat) : PM Frame := do
  let f := (← get).frames.back!
  modify fun st =>
    { st with
      levelPos := st.levelPos.alter lvl fun | some (_ :: ps) => some ps | _ => none
      used := st.used.erase st.names.back!
      names := st.names.pop
      nameFree := match st.nameSuffix.back! with
        | some (base, i) => st.nameFree.alter base fun is => some (i :: is.getD [])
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

def shareName (e : Expr) (base? : Option String := none) : PM String := do
  let base := base?.getD (shareBase e)
  let mut cand := base
  if (← get).defNames.contains base then
    let mut i := (← get).defNext.getD base 1
    while (← get).defNames.contains (base ++ "_" ++ toString i) do i := i + 1
    cand := base ++ "_" ++ toString i
    modify fun st => { st with defNext := st.defNext.insert base (i + 1) }
  modify fun st => { st with defNames := st.defNames.insert cand }
  return cand

/-- The current binder instance of level `k` (see `OccKey`). -/
def instanceOf (k : Nat) : PM USize := do
  let st ← get
  let some (p :: _) := st.levelPos[k]? | throwError "raw delab: unbound level {k}"
  return st.binders[p]!

def isShared (e : Expr) : PM Bool := do
  if isUnshared e || e.hasLooseBVars then return false
  let inst ← match ← withMemo (homeOf e) with
    | none => pure 0
    | some k => instanceOf k
  return (← get).counts.getD (e, inst) 0 ≥ 2

/-- The index of the frame of the scope where a meta-let for `e` is placed: the body of the
innermost binder with the level of `e`'s home. -/
def homeFrame (e : Expr) : PM Nat := do
  match ← withMemo (homeOf e) with
  | none => return 0
  | some k =>
    let some (p :: _) := (← get).levelPos[k]? | throwError "raw delab: unbound level {k}"
    return p + 1

/-- If `e` is printed through a literal pattern: the pattern's function and the literal
arguments. -/
def patternUse? (e : Expr) : PM (Option (Expr × Array Nat)) := do
  if (← get).patterns.isEmpty || isAtomic e || e.hasLooseBVars then return none
  let some (sk, ls, _) := abstractLits e | return none
  let some pat := (← get).patterns[sk]? | return none
  let some args := patArgs pat ls | return none
  let fn := (List.range pat.nparams).foldr (init := fillLits sk pat.pos pat.nparams)
    fun _ b => .lam `n (.const ``Nat []) b .default
  return some (fn, args)
where
  /-- the parameter values for literals `ls`, if they fit the pattern -/
  patArgs (pat : LitPattern) (ls : Array Nat) : Option (Array Nat) := Id.run do
    let mut args : Array (Option Nat) := Array.replicate pat.nparams none
    for i in [0:ls.size] do
      match pat.pos[i]! with
      | .const v => if v != ls[i]! then return none
      | .param p => match args[p]! with
        | some v => if v != ls[i]! then return none
        | none => args := args.set! p (some ls[i]!)
    return args.mapM id

/-- A `casesOn` or sparse `casesOn` application that is printed as `match` (or `if let`). -/
structure MatchView where
  ind : InductiveVal
  /-- the motive's universe, if the inductive has large elimination -/
  motiveLvl? : Option Level
  /-- the type of the major premise -/
  majorTy : Expr
  major : Expr
  motiveFn : Expr
  /-- whether the motive does not depend on its binders, and is printed as its body -/
  nondep : Bool
  /-- the constructors of the alternatives, in order -/
  ctors : Array Name
  minors : Array Expr
  /-- the catch-all of a sparse `casesOn` -/
  else? : Option Expr
  extra : Array Expr

/-- `e` as a `match`, if parsing that gives `e` back: the motive and the alternatives must bind
the indices, the major premise and the fields with exactly the types the parser computes for
them (see `Parser.majorInfo`, `Parser.buildCases` and `Parser.sparseCasesOnHead`), and a sparse
`casesOn` must be the one that `mkSparseCasesOn` returns for its constructors. -/
def matchView? (e : Expr) : MetaM (Option MatchView) := do
  let .const c lvls := e.getAppFn | return none
  let env ← getEnv
  let (indName, ctors?) ← if isCasesOnRecursor env c then
      let .str indName _ := c | return none
      pure (indName, none)
    else if isSparseCasesOn env c then
      let some info := getSparseCasesOnInfoCore env c | return none
      unless (← findSparseCasesOn? info.indName info.insterestingCtors) == some c do return none
      pure (info.indName, some info.insterestingCtors)
    else return none
  let some (.inductInfo ind) := env.find? indName | return none
  let np := ind.numParams
  let ni := ind.numIndices
  let ctors := ctors?.getD ind.ctors.toArray
  let nalts := ctors.size + (if ctors?.isSome then 1 else 0)
  let args := e.getAppArgs
  if args.size < np + ni + 2 + nalts || e.hasLooseBVars then return none
  let casesInfo ← getConstInfo (mkCasesOnName indName)
  let (motiveLvl?, us) := if casesInfo.levelParams.length == ind.levelParams.length + 1 then
      (lvls.head?, lvls.tail) else (none, lvls)
  unless us.length == ind.levelParams.length && casesInfo.levelParams.length == lvls.length do
    return none
  let params := args.extract 0 np
  let motive := args[np]!
  let idxs := args.extract (np + 1) (np + 1 + ni)
  let major := args[np + 1 + ni]!
  let headArgs := args.extract 0 (np + ni + 2)
  let minors := args.extract (np + ni + 2) (np + ni + 2 + ctors.size)
  let else? := if ctors?.isSome then some args[np + ni + 2 + ctors.size]! else none
  let sparseTy? ← ctors?.mapM fun _ => do
    let ci ← getConstInfo c
    pure (ci.type.instantiateLevelParams ci.levelParams lvls)
  let some (minorTys, hTy?) := Id.run <|
      (go ind us params headArgs casesInfo lvls motive sparseTy? ctors.size).run' {}
    | return none
  let mut body := motive
  for _ in [0:ni + 1] do body := body.bindingBody!
  for minor in minors, ctor in ctors do
    let ctorVal ← getConstInfoCtor ctor
    unless ← fieldsMatch minor minorTys[ctorVal.cidx]! ctorVal.numFields do return none
  if let (some el, some hTy) := (else?, hTy?) then
    let .lam _ dom _ _ := el | return none
    unless dom == hTy do return none
  return some (MatchView.mk ind motiveLvl? (mkAppN (.const indName us) (params ++ idxs)) major
    motive (!body.hasLooseBVars) ctors minors else? (args.extract (np + ni + 2 + nalts)))
where
  -- whether the motive binds the parser's binder types; the parser's minor premise types (of
  -- `casesOn`) and, for a sparse `casesOn` of type `sparseTy?` with `k` alternatives, the type of
  -- its catch-all's hypothesis
  go (ind : InductiveVal) (us : List Level) (params headArgs : Array Expr) (casesInfo : ConstantInfo)
      (lvls : List Level) (motive : Expr) (sparseTy? : Option Expr) (k : Nat) :
      StateM LiftCache (Option (Array Expr × Option Expr)) := do
    let ni := ind.numIndices
    let mut t := ind.type.instantiateLevelParams ind.levelParams us
    for _ in params do t := t.bindingBody!
    t ← instantiateRevMemo t params
    let mut m := motive
    for _ in [0:ni] do
      let .forallE _ dom body _ := t | return none
      let .lam _ mdom mbody _ := m | return none
      unless mdom == dom do return none
      t := body; m := mbody
    let majorTy := mkAppN (.const ind.name us)
      ((← params.mapM (liftMemo · ni)) ++ (Array.range ni).reverse.map mkBVar)
    let .lam _ mdom _ _ := m | return none
    unless mdom == majorTy do return none
    let some doms ← domains (casesInfo.type.instantiateLevelParams casesInfo.levelParams lvls)
      headArgs ind.ctors.length | return none
    let some sparseTy := sparseTy? | return some (doms, none)
    let some sdoms ← domains sparseTy headArgs (k + 1) | return none
    let .forallE _ hTy _ _ := sdoms.back! | return none
    return some (doms, some hTy)
  -- as `Parser.forallDomainsM`
  domains (ty : Expr) (headArgs : Array Expr) (n : Nat) :
      StateM LiftCache (Option (Array Expr)) := do
    let mut b := ty
    for _ in headArgs do
      let .forallE _ _ body _ := b | return none
      b := body
    let mut doms := #[]
    for j in [0:n] do
      let .forallE _ dom body _ := b | return none
      doms := doms.push (← instantiateRevMemo (dom.lowerLooseBVars j j) headArgs)
      b := body
    return some doms
  -- whether `minor` binds `n` fields with the domains of `ty`
  fieldsMatch (minor ty : Expr) (n : Nat) : MetaM Bool := do
    let mut m := minor
    let mut t := ty
    for _ in [0:n] do
      let .lam _ mdom mbody _ := m | return false
      let .forallE _ dom body _ := t | return false
      unless mdom == dom do return false
      m := mbody; t := body
    return true

/-- Is `e` printed as an application `(f a₁ … aₙ)` by `prCore`? -/
def isPlainApp (e : Expr) : PM Bool := do
  return e.isApp && !e.getAppFn.isMVar && !(← isShared e) && (← patternUse? e).isNone &&
    (← matchView? e).isNone

/-- Is `e` the start of a chain of at least `n` applications, each in the last argument of the
previous one? -/
def isAppChain (e : Expr) (n : Nat) : PM Bool := do
  let mut e := e
  for _ in [0:n] do
    unless ← isPlainApp e do return false
    e := e.appArg!
  return true

/-- Split the application `e` into a head and arguments: the head is the longest shared proper
prefix of the spine, so that it is printed as a meta-let. -/
def splitApp (e : Expr) : PM (Expr × Array Expr) := do
  let mut f := e.appFn!
  let mut nargs := 1
  while f.isApp && !(← isShared f) do
    f := f.appFn!
    nargs := nargs + 1
  return (f, e.getBoundedAppArgs nargs)

mutual

partial def pr (e : Expr) : PM Unit := do
  if (← isShared e) then emit ("$" ++ (← defOf e)) else
  if let some (fn, args) ← patternUse? e then
    emit ("($" ++ (← defOf fn (base? := shareBase e)))
    for a in args do emit (" " ++ toString a)
    emit ")"
    return
  prCore e

/-- Return the meta-let name for the shared term `e`, emitting its definition in its home scope
if needed. -/
partial def defOf (e : Expr) (base? : Option String := none) : PM String := do
  let fi ← homeFrame e
  if let some n := (← get).frames[fi]!.defs[e]? then return n
  let name ← shareName e base?
  let text ← capture (prCore e)
  let defText := Doc.str ("raw_let $" ++ name ++ " := ") ++ text ++ .str ";\n"
  modify fun st => { st with
    size := st.size + name.utf8ByteSize + 14
    frames := st.frames.modify fi fun home =>
      { home with defOut := home.defOut ++ defText, defs := home.defs.insert e name } }
  return name

/-- Arguments that are binders are parenthesized for readability (`(t)` is just `t`). -/
partial def prArg (e : Expr) : PM Unit := do
  match e with
  | .lam .. | .forallE .. | .letE .. | .proj .. =>
    if (← isShared e) then pr e else emit "("; pr e; emit ")"
  | _ => pr e

/-- Print the binder `e` (a `fun`/`∀`). Consecutive binders are grouped unless a meta-let has to
be placed between them. -/
partial def prBinder (e : Expr) (isLam : Bool) (n : Name) (t b : Expr) (bi : BinderInfo) :
    PM Unit := do
  let (o, c) := match bi with
    | .default => ("(", ")") | .implicit => ("{", "}")
    | .instImplicit => ("[", "]") | .strictImplicit => ("⦃", "⦄")
  let kw := if isLam then "fun " else "∀ "
  emitLeadKw kw
  emit o
  -- the type is printed before the binder's name comes into scope
  let ty ← capture (pr t)
  let nm ← freshName n
  emit (nm.1 ++ " : "); emitDoc ty; emit c
  let lvl ← withMemo (levelOf e)
  let body ← withMemo (bodyOf e b)
  pushBinder nm lvl e
  let bodyShared ← isShared body
  pr body
  let f ← popBinder lvl
  -- group with a directly following binder of the same kind if no meta-let sits in between
  if f.defOut matches .empty && f.leadKw == some kw && !bodyShared then
    emit " "
    emitDoc f.out
  else
    emit (if isLam then " => " else ", ")
    emitDoc f.text

partial def prCore (e : Expr) : PM Unit := do
  match e with
  | .bvar i => emit ("#" ++ toString i)
  | .fvar fid =>
    if let some k := markerLevel? e then
      let st ← get
      let some (p :: _) := st.levelPos[k]? | throwError "raw delab: unbound level {k}"
      emit st.names[p]!
    else
      let some decl := (← getLCtx).find? fid | throwError "raw delab: unknown free variable"
      checkPrintableName decl.userName
      emit (localToRaw decl.userName)
  | .mvar _ => prHole e
  | .sort l =>
    match l with
    | .zero => emit "Prop"
    | .succ .zero => emit "Type"
    | .succ l => checkPrintableLevel l; emit ("Type.{" ++ levelToRaw l ++ "}")
    | l => checkPrintableLevel l; emit ("Sort.{" ++ levelToRaw l ++ "}")
  | .const n ls =>
    checkPrintableName n
    for l in ls do checkPrintableLevel l
    emit ("@" ++ nameToRaw n)
    unless ls.isEmpty do
      emit (".{" ++ ", ".intercalate (ls.map levelToRaw) ++ "}")
  | .lit (.natVal n) => emit (toString n)
  | .lit (.strVal s) => emit (strLitToRaw s)
  | .lit (.byteArrayVal bs) => emit bs.quote
  | .mdata _ e => pr e
  | .proj s i e =>
    checkPrintableName s
    emit ("proj @" ++ nameToRaw s ++ " " ++ toString i ++ " ")
    pr e
  | .app .. =>
    if e.getAppFn.isMVar then return ← prHole e
    if let some v ← matchView? e then return ← prMatch v
    emit "("
    -- A long chain of applications in the last argument is printed as
    -- `(f a <| g b <| h c <| …)` rather than `(f a (g b (h c …)))`.
    let mut e := e
    let mut chain := false
    repeat
      let (f, args) ← splitApp e
      -- a shared `fun` in head position would be beta-reduced by the parser
      if f.isLambda then emit "("; prCore f; emit ")" else pr f
      for a in args.pop do
        emit " "
        prArg a
      let last := args.back!
      if ← (if chain then isPlainApp last else isAppChain last 4) then
        emit " <| "
        chain := true
        e := last
      else
        emit " "
        prArg last
        break
    emit ")"
  | .lam n t b bi => prBinder e true n t b bi
  | .forallE n t b bi => prBinder e false n t b bi
  | .letE n t v b nondep =>
    emit (if nondep then "have " else "let ")
    let tDoc ← capture (pr t)
    let vDoc ← capture (pr v)
    let nm ← freshName n
    emit (nm.1 ++ " : "); emitDoc tDoc
    emit " := "; emitDoc vDoc; emit "; "
    let lvl ← withMemo (levelOf e)
    let body ← withMemo (bodyOf e b)
    pushBinder nm lvl e
    pr body
    let f ← popBinder lvl
    emitDoc f.text

partial def prMatch (v : MatchView) : PM Unit := do
  unless v.extra.isEmpty do emit "("
  let lvl := match v.motiveLvl? with | some l => ".{" ++ levelToRaw l ++ "}" | none => ""
  if let some l := v.motiveLvl? then checkPrintableLevel l
  let clauses : PM Unit := do
    pr v.major
    emit " : "
    pr v.majorTy
    emit " motive "
    let nb := v.ind.numIndices + 1
    if v.nondep then
      let mut body := v.motiveFn
      for _ in [0:nb] do body := body.bindingBody!
      -- `$m` would be read as the motive itself
      if (← isShared body) then emit "("; pr body; emit ")" else pr body
    else
      emit "fun"
      prBinderNames v.motiveFn nb
  match v.else?, v.ctors with
  | some el, #[ctor] =>
    -- `if let c x… := t … then a else b`: the fields come first but only scope over `a`
    let head ← capture clauses
    let (fields, thenDoc) ← binderScope v.minors[0]! (← getConstInfoCtor ctor).numFields
    let (h?, elseDoc) ← if el.bindingBody!.hasLooseBVars then
        let (hs, d) ← binderScope el 1
        pure (hs[0]?, d)
      else pure (none, ← capture (pr el.bindingBody!))
    emit ("if let" ++ lvl ++ " " ++ ctorToRaw v.ind.name ctor)
    for f in fields do emit (" " ++ f)
    emit " := "; emitDoc head
    if let some h := h? then emit (" with " ++ h)
    emit " then "; emitDoc thenDoc
    emit " else "; emitDoc elseDoc
  | _, _ =>
    emit ("match" ++ lvl ++ " ")
    clauses
    emit " {"
    for minor in v.minors, ctor in v.ctors, i in [0:v.minors.size] do
      emit (if i == 0 then " " else " | ")
      emit (ctorToRaw v.ind.name ctor)
      prBinderNames minor (← getConstInfoCtor ctor).numFields
    if let some el := v.else? then
      emit " | _"
      if el.bindingBody!.hasLooseBVars then prBinderNames el 1
      else emit " => "; pr el.bindingBody!
    emit " }"
  unless v.extra.isEmpty do
    for a in v.extra do emit " "; prArg a
    emit ")"
where
  ctorToRaw (indName c : Name) : String :=
    match c.replacePrefix indName .anonymous with
    | .str .anonymous s => if isIdent s && !keywords.contains s then s else "@" ++ nameToRaw c
    | _ => "@" ++ nameToRaw c

/-- Bring the `n` leading `fun`s of `e` into scope and print the body: returns the binders' names
and the text of their scope, in which the meta-lets placed at these binders come first. -/
partial def binderScope (e : Expr) (n : Nat) : PM (Array String × Doc) := do
  if n == 0 then return (#[], ← capture (pr e))
  let mut cur := e
  let mut names := #[]
  let mut lvls := #[]
  for _ in [0:n] do
    let .lam x _ b _ := cur | throwError "raw delab: expected {n} binders"
    let nm ← freshName x
    let lvl ← withMemo (levelOf cur)
    let body ← withMemo (bodyOf cur b)
    pushBinder nm lvl cur
    names := names.push nm.1
    lvls := lvls.push lvl
    cur := body
  pr cur
  -- the text of each binder's scope goes into the enclosing one
  let mut text := Doc.empty
  for lvl in lvls.reverse, i in [0:n] do
    let f ← popBinder lvl
    text := f.text
    if i + 1 < n then emitDoc text
  return (names, text)

/-- Print ` x₁ … xₙ => body` for the `n` leading `fun`s of `e`, which take no types. -/
partial def prBinderNames (e : Expr) (n : Nat) : PM Unit := do
  let (names, text) ← binderScope e n
  for nm in names do emit (" " ++ nm)
  emit " => "
  emitDoc text

/-- Print an unassigned metavariable `?m`, or `?m a₁ … aₙ` as built by `elimMVarDeps` under
binders, as a typed hole. A delayed-assigned `?m` is named after its pending goal. -/
partial def prHole (e : Expr) : PM Unit := do
  let .mvar m := e.getAppFn | unreachable!
  let goal := match (← getDelayedMVarAssignment? m) with
    | some d => d.mvarIdPending
    | none => m
  let userName := (← goal.getDecl).userName
  let ty ← instantiateForall (← instantiateMVars (← m.getDecl).type) e.getAppArgs
  checkNoLevelMVars ty
  -- the type is a new term, not seen by the counting pass: count it now
  let mut ctx : PersistentHashMap Nat USize := {}
  for (k, _) in (← get).levelPos do
    ctx := ctx.insert k (← instanceOf k)
  let (counts, memo) ← modifyGet fun st =>
    ((st.counts, st.memo), { st with counts := {}, memo := {} })
  let ((), cs) := (countOcc ty false ctx).run { counts, memo := { memo with keep := memo.keep.push ty } }
  modify fun st => { st with counts := cs.counts, memo := cs.memo }
  let nm := if userName.isAnonymous || userName.hasMacroScopes || !isPrintableName userName then "_"
    else localToRaw userName
  emit ("(?" ++ nm ++ " : ")
  pr ty
  emit ")"

end

/-- Replace the constants that are in the current environment but not in `oldEnv` (e.g.
matchers and abstracted proofs created while elaborating a term) by their values, so that the
term only mentions constants that exist independently of that elaboration. Applications of
such constants are beta-reduced. Each shared subterm is visited once. -/
partial def inlineNewConsts (oldEnv : Environment) (e : Expr) : CoreM Expr := do
  let env ← getEnv
  -- sparse `casesOn` are kept: they print as `match`, which creates them again
  let isNew (n : Name) := !oldEnv.contains n && env.contains n && !isSparseCasesOn env n
  -- `values`: the value of each new constant (with universe levels) before and after
  -- inlining, `liftCache`: see `instantiateRevMemo`; `visited`: results by input pointer (inputs
  -- are subterms of `e` or of the values in `values`, which are kept alive for this reason)
  let (r, _) ← (go isNew e).run ({}, {}, {})
  return r
where
  go (isNew : Name → Bool) (e : Expr) :
      StateT (Std.HashMap Expr (Expr × Expr) × LiftCache × Std.HashMap USize Expr) CoreM Expr := do
    if let some r := (← get).2.2[exprPtr e]? then return r
    let r ← match e with
      | .app f a => do
        if let .const n ls := e.getAppFn then
          if isNew n then
            let v ← value isNew n ls
            let args ← e.getAppArgs.mapM (go isNew)
            let (body, k) := stripLams v args.size
            let r ← withLift (instantiateRevMemo body (args.extract 0 k) (betaHead := true))
            pure (mkAppN r (args.extract k args.size))
          else pure (e.updateApp! (← go isNew f) (← go isNew a))
        else pure (e.updateApp! (← go isNew f) (← go isNew a))
      | .const n ls => if isNew n then value isNew n ls else pure e
      | .lam _ t b _ => do pure (e.updateLambdaE! (← go isNew t) (← go isNew b))
      | .forallE _ t b _ => do pure (e.updateForallE! (← go isNew t) (← go isNew b))
      | .letE _ t v b _ => do pure (e.updateLetE! (← go isNew t) (← go isNew v) (← go isNew b))
      | .mdata _ b => do pure (e.updateMData! (← go isNew b))
      | .proj _ _ b => do pure (e.updateProj! (← go isNew b))
      | _ => pure e
    modify fun (vs, lc, m) => (vs, lc, m.insert (exprPtr e) r)
    return r
  /-- The inlined value of the new constant `n` at levels `ls`. -/
  value (isNew : Name → Bool) (n : Name) (ls : List Level) :
      StateT (Std.HashMap Expr (Expr × Expr) × LiftCache × Std.HashMap USize Expr) CoreM Expr := do
    let c := mkConst n ls
    if let some (_, v) := (← get).1[c]? then return v
    let ci ← getConstInfo n
    let some v := ci.value? (allowOpaque := true)
      | throwError "raw delab: cannot inline auxiliary declaration `{n}`"
    let v₀ := v.instantiateLevelParams ci.levelParams ls
    let v ← go isNew v₀
    modify fun (vs, lc, m) => (vs.insert c (v₀, v), lc, m)
    return v
  /-- The body of `v` below its leading `fun`s, at most `n` of them, and their number. -/
  stripLams (v : Expr) (n : Nat) : Expr × Nat := Id.run do
    let mut b := v
    let mut k := 0
    while k < n do
      let .lam _ _ b' _ := b | break
      b := b'
      k := k + 1
    return (b, k)
  withLift {α} (act : StateM LiftCache α) :
      StateT (Std.HashMap Expr (Expr × Expr) × LiftCache × Std.HashMap USize Expr) CoreM α := do
    let lc ← modifyGet fun (vs, lc, m) => (lc, (vs, {}, m))
    let (r, lc) := act.run lc
    modify fun (vs, _, m) => (vs, lc, m)
    return r

/-- Print `e` in raw syntax. With `share := true`, repeated subterms become meta-lets, placed
after the innermost binder they mention. -/
def exprToRaw (e : Expr) (share := true) (maxBytes := 0) (litPatterns := true) : MetaM String := do
  checkNoLevelMVars e
  let e := stripMData e
  let cs := if share then (countOcc e litPatterns |>.run {}).2 else {}
  let mut patterns := {}
  for (sk, vs) in cs.skeletons do
    if vs.size ≥ 2 then patterns := patterns.insert sk (mkLitPattern vs.toArray)
  let mut used : Std.HashSet String := {}
  for decl in (← getLCtx) do
    if (markerLevel? decl.toExpr).isSome then
      throwError "raw delab: the local `{decl.userName}` has the free variable id \
        `{decl.fvarId.name}`, which the raw term printer reserves for its own use"
    used := used.insert (localToRaw decl.userName)
  let ((), st) ← (pr e).run { counts := cs.counts, memo := cs.memo, used, maxBytes, patterns }
  return st.frames[0]!.text.render

end Lean.Elab.RawTerm.Delab
