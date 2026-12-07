module

public import Verif.LeanExport.Spec.Json
import all Verif.LeanExport.Spec.Json
public import LeanExport.Scan.Scanner
import all LeanExport.Scan.Scanner
import all LeanExport.Scan.Records

/-!
# The lean4export line format, as a schema over JSON values

A line of the stream is a JSON text (`Verif.LeanExport.Spec.JsonText`), and
`decodeLine` says which JSON values are lines of the format and which
record each one is.  This is the format's specification: the line
scanner (`LeanExport.Scan.Scanner`) is proved to accept a
line exactly when it is the JSON text of a value `decodeLine` accepts,
with that record (`scanLineFwd_ok_iff`,
`Verif.LeanExport.Proof.Line`).

**Objects.**  Every object of the format is read by ONE generic fold,
`decodeMembers`, over its members in order: a table gives each key of
the object kind the bit that records it was seen and how its value is
read into the object's state.  A key outside the table, a key twice,
or a value of the wrong shape is an error; at the end every bit the
kind requires must be set.  The record kinds differ only in their
tables (and the bits are the scanner's seen-bits, which is what keeps
the two side by side).

**Values.**  A field that holds an index is a JSON number that is a
natural number (`-0` is the number `0`, so it is one); a `natVal`
literal is a string of decimal digits; booleans, strings, lists of
indices and lists of objects are what they say.  `binderInfo` is one
of four spellings and `hints` is `"abbrev"`, `"opaque"` or
`{"regular": n}`.

**Lines.**  A line is an object with at most one index key (`in`,
`il`, `ie`) and exactly one payload key, in either order, matched at
the end: a name payload with `in`, a level payload with `il`, an
expression payload with `ie`, a declaration with none.  The header is
the line `{"meta": {…}}`: its value is any JSON object, of which
nothing is read.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-- Why a JSON value is not a line of the format. -/
inductive DecodeErr where
  /-- a value that should be an object is not one -/
  | notObject
  /-- a key that the object kind does not have -/
  | unknownKey (k : String)
  /-- the same key twice in one object -/
  | duplicateKey (k : String)
  /-- an object that lacks a key its kind requires -/
  | missingKey
  /-- a line that mixes two kinds' keys, or has no payload -/
  | mixedKeys
  /-- a value of the wrong shape for its key -/
  | badValue (k : String)

/-! ## Values -/

/-- A JSON number that is a natural number. -/
def _root_.LeanExport.Spec.Json.nat? : Json → Option Nat
  | .num n => if 0 ≤ n then some n.toNat else none
  | _ => none

def _root_.LeanExport.Spec.Json.bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def _root_.LeanExport.Spec.Json.str? : Json → Option String
  | .str s => some s
  | _ => none

/-- A list of natural numbers. -/
def _root_.LeanExport.Spec.Json.natList? : Json → Option (List Nat)
  | .arr xs => xs.mapM Json.nat?
  | _ => none

/-- A `natVal` literal: a string of decimal digits. -/
def _root_.LeanExport.Spec.Json.natVal? : Json → Option Nat
  | .str s => decimalValue? s
  | _ => none

def _root_.LeanExport.Spec.Json.binderInfo? : Json → Option BinderInfoRec
  | .str s => BinderInfoRec.ofString? s
  | _ => none

/-- Any JSON object; its contents are not read. -/
def _root_.LeanExport.Spec.Json.object? : Json → Option Unit
  | .obj _ => some ()
  | _ => none

/-- A definition's reducibility hint. -/
def _root_.LeanExport.Spec.Json.hints? : Json → Option HintsRec
  | .str s => HintsRec.ofString? s
  | .obj [(k, v)] => if Key.ofString k == .kRegular then v.nat?.map .regular else none
  | _ => none

/-! ## Objects -/

/-- How one key of an object kind is read: its seen-bit, and its value
into the object's state. -/
structure Field (σ : Type) where
  mask : UInt32
  read : Json → σ → Option σ

/-- The field that reads its value with `get` and stores it with `set`. -/
def Field.of (mask : UInt32) (get : Json → Option α) (set : α → σ → σ) : Field σ :=
  ⟨mask, fun v st => (get v).map (set · st)⟩

/-- A field the reader does not keep: its value is checked, then
dropped. -/
def Field.check (mask : UInt32) (get : Json → Option α) : Field σ :=
  .of mask get fun _ st => st

/-- An object's members, in order, into its state. -/
def decodeMembers (fields : Key → Option (Field σ)) :
    List (String × Json) → UInt32 → σ → Except DecodeErr (UInt32 × σ)
  | [], seen, st => .ok (seen, st)
  | (k, v) :: kvs, seen, st =>
    match fields (Key.ofString k) with
    | none => .error (.unknownKey k)
    | some f =>
      if (seen &&& f.mask) != 0 then .error (.duplicateKey k)
      else
        match f.read v st with
        | none => .error (.badValue k)
        | some st' => decodeMembers fields kvs (seen ||| f.mask) st'

/-- An object of one kind: its fields, the bits its kind requires, the
initial state and the record built from the final one. -/
def decodeObject (fields : Key → Option (Field σ)) (required : UInt32) (init : σ)
    (finish : σ → α) : Json → Except DecodeErr α
  | .obj kvs => do
    let (seen, st) ← decodeMembers fields kvs 0 init
    if (seen &&& required) != required then .error .missingKey
    else .ok (finish st)
  | _ => .error .notObject

/-- A list of objects of one kind. -/
def decodeList (item : Json → Except DecodeErr α) : Json → Option (List α)
  | .arr xs => (xs.mapM item).toOption
  | _ => none

/-! ### The name-table payloads -/

/-- `{"pre":p,"str":s}` — state `(pre, s)`. -/
def strNameFields : Key → Option (Field (Nat × String))
  | .kPre => some (.of 1 Json.nat? fun p (_, s) => (p, s))
  | .kStr => some (.of 2 Json.str? fun s (p, _) => (p, s))
  | _ => none

def decodeStrName : Json → Except DecodeErr NameRec :=
  decodeObject strNameFields 3 (0, "") fun (p, s) => .str p s

/-- `{"i":n,"pre":p}` — state `(n, pre)`. -/
def numNameFields : Key → Option (Field (Nat × Nat))
  | .kI => some (.of 1 Json.nat? fun n (_, p) => (n, p))
  | .kPre => some (.of 2 Json.nat? fun p (n, _) => (n, p))
  | _ => none

def decodeNumName : Json → Except DecodeErr NameRec :=
  decodeObject numNameFields 3 (0, 0) fun (n, p) => .num p n

/-! ### The expression payloads -/

/-- `{"arg":A,"fn":F}` — state `(arg, fn)`. -/
def appFields : Key → Option (Field (Nat × Nat))
  | .kArg => some (.of 1 Json.nat? fun a (_, f) => (a, f))
  | .kFn => some (.of 2 Json.nat? fun f (a, _) => (a, f))
  | _ => none

def decodeApp : Json → Except DecodeErr ExprRec :=
  decodeObject appFields 3 (0, 0) fun (a, f) => .app f a

/-- A binder, `lam` or `forallE`: `binderInfo`, `body`, `name`, `type`
— state `(binderInfo, body, name, type)`. -/
def binderFields : Key → Option (Field (BinderInfoRec × Nat × Nat × Nat))
  | .kBinderInfo => some (.of 1 Json.binderInfo? fun bi (_, b, n, t) => (bi, b, n, t))
  | .kBody => some (.of 2 Json.nat? fun b (bi, _, n, t) => (bi, b, n, t))
  | .kName => some (.of 4 Json.nat? fun n (bi, b, _, t) => (bi, b, n, t))
  | .kType => some (.of 8 Json.nat? fun t (bi, b, n, _) => (bi, b, n, t))
  | _ => none

def decodeLam : Json → Except DecodeErr ExprRec :=
  decodeObject binderFields 15 (.default, 0, 0, 0) fun (bi, b, n, t) => .lam n bi t b

def decodeForall : Json → Except DecodeErr ExprRec :=
  decodeObject binderFields 15 (.default, 0, 0, 0) fun (bi, b, n, t) => .forallE n bi t b

/-- `letE`: `body`, `name`, `nondep`, `type`, `value` — state
`(body, name, nondep, type, value)`. -/
def letFields : Key → Option (Field (Nat × Nat × Bool × Nat × Nat))
  | .kBody => some (.of 1 Json.nat? fun b (_, n, d, t, v) => (b, n, d, t, v))
  | .kName => some (.of 2 Json.nat? fun n (b, _, d, t, v) => (b, n, d, t, v))
  | .kNondep => some (.of 4 Json.bool? fun d (b, n, _, t, v) => (b, n, d, t, v))
  | .kType => some (.of 8 Json.nat? fun t (b, n, d, _, v) => (b, n, d, t, v))
  | .kValue => some (.of 16 Json.nat? fun v (b, n, d, t, _) => (b, n, d, t, v))
  | _ => none

def decodeLet : Json → Except DecodeErr ExprRec :=
  decodeObject letFields 31 (0, 0, false, 0, 0) fun (b, n, d, t, v) => .letE n t v b d

/-- `{"name":N,"us":[…]}` — state `(name, us)`. -/
def constFields : Key → Option (Field (Nat × List Nat))
  | .kName => some (.of 1 Json.nat? fun n (_, us) => (n, us))
  | .kUs => some (.of 2 Json.natList? fun us (n, _) => (n, us))
  | _ => none

def decodeConst : Json → Except DecodeErr ExprRec :=
  decodeObject constFields 3 (0, []) fun (n, us) => .const n us

/-- `{"idx":i,"struct":S,"typeName":T}` — state `(idx, struct, typeName)`. -/
def projFields : Key → Option (Field (Nat × Nat × Nat))
  | .kIdx => some (.of 1 Json.nat? fun i (_, s, t) => (i, s, t))
  | .kStruct => some (.of 2 Json.nat? fun s (i, _, t) => (i, s, t))
  | .kTypeName => some (.of 4 Json.nat? fun t (i, s, _) => (i, s, t))
  | _ => none

def decodeProj : Json → Except DecodeErr ExprRec :=
  decodeObject projFields 7 (0, 0, 0) fun (i, s, t) => .proj t i s

/-- `{"data":{…},"expr":e}` — the data object is any object, and dropped;
state `expr`. -/
def mdataFields : Key → Option (Field Nat)
  | .kData => some (.check 1 Json.object?)
  | .kExpr => some (.of 2 Json.nat? fun e _ => e)
  | _ => none

def decodeMdata : Json → Except DecodeErr ExprRec :=
  decodeObject mdataFields 3 0 .mdata

/-! ### The inductive block's members -/

def ruleFields : Key → Option (Field RuleRec)
  | .kCtor => some (.of 1 Json.nat? fun c r => { r with ctor := c })
  | .kNfields => some (.of 2 Json.nat? fun n r => { r with nfields := n })
  | .kRhs => some (.of 4 Json.nat? fun e r => { r with rhs := e })
  | _ => none

def decodeRule : Json → Except DecodeErr RuleRec :=
  decodeObject ruleFields 7 ⟨0, 0, 0⟩ id

/-- A recursor. -/
def indRecFields : Key → Option (Field IndRecRec)
  | .kAll => some (.of 1 Json.natList? fun a r => { r with all := a })
  | .kIsUnsafe => some (.of 2 Json.bool? fun u r => { r with isUnsafe := u })
  | .kK => some (.of 4 Json.bool? fun k r => { r with k := k })
  | .kLevelParams => some (.of 8 Json.natList? fun ls r => { r with cv.levelParams := ls })
  | .kName => some (.of 16 Json.nat? fun n r => { r with cv.name := n })
  | .kNumIndices => some (.of 32 Json.nat? fun n r => { r with numIndices := n })
  | .kNumMinors => some (.of 64 Json.nat? fun n r => { r with numMinors := n })
  | .kNumMotives => some (.of 128 Json.nat? fun n r => { r with numMotives := n })
  | .kNumParams => some (.of 256 Json.nat? fun n r => { r with numParams := n })
  | .kRules => some (.of 512 (decodeList decodeRule) fun rs r => { r with rules := rs })
  | .kType => some (.of 1024 Json.nat? fun t r => { r with cv.type := t })
  | _ => none

def decodeIndRec : Json → Except DecodeErr IndRecRec :=
  decodeObject indRecFields 2047 ⟨⟨0, [], 0⟩, false, false, 0, 0, 0, 0, [], []⟩ id

/-- An inductive type. -/
def indTypeFields : Key → Option (Field IndTypeRec)
  | .kAll => some (.of 1 Json.natList? fun a r => { r with all := a })
  | .kCtors => some (.of 2 Json.natList? fun cs r => { r with ctors := cs })
  | .kIsRec => some (.of 4 Json.bool? fun b r => { r with isRec := b })
  | .kIsImpredicative => some (.of 8 Json.bool? fun b r => { r with isImpredicative := b })
  | .kIsUnsafe => some (.of 16 Json.bool? fun b r => { r with isUnsafe := b })
  | .kLevelParams => some (.of 32 Json.natList? fun ls r => { r with cv.levelParams := ls })
  | .kName => some (.of 64 Json.nat? fun n r => { r with cv.name := n })
  | .kNumIndices => some (.of 128 Json.nat? fun n r => { r with numIndices := n })
  | .kNumNested => some (.of 256 Json.nat? fun n r => { r with numNested := n })
  | .kNumParams => some (.of 512 Json.nat? fun n r => { r with numParams := n })
  | .kType => some (.of 1024 Json.nat? fun t r => { r with cv.type := t })
  | .kIsK => some (.of 2048 Json.bool? fun b r => { r with isK := b })
  | .kHasProjections => some (.of 4096 Json.bool? fun b r => { r with hasProjections := b })
  | .kHasEta => some (.of 8192 Json.bool? fun b r => { r with hasEta := b })
  | .kHasLargeElim => some (.of 16384 Json.bool? fun b r => { r with hasLargeElim := b })
  | _ => none

def decodeIndType : Json → Except DecodeErr IndTypeRec :=
  decodeObject indTypeFields 32767
    ⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], false, false, false, false, false⟩ id

/-- A constructor. -/
def indCtorFields : Key → Option (Field IndCtorRec)
  | .kCidx => some (.of 1 Json.nat? fun n r => { r with cidx := n })
  | .kInduct => some (.of 2 Json.nat? fun n r => { r with induct := n })
  | .kIsUnsafe => some (.of 4 Json.bool? fun b r => { r with isUnsafe := b })
  | .kLevelParams => some (.of 8 Json.natList? fun ls r => { r with cv.levelParams := ls })
  | .kName => some (.of 16 Json.nat? fun n r => { r with cv.name := n })
  | .kNumFields => some (.of 32 Json.nat? fun n r => { r with numFields := n })
  | .kNumParams => some (.of 64 Json.nat? fun n r => { r with numParams := n })
  | .kType => some (.of 128 Json.nat? fun t r => { r with cv.type := t })
  | _ => none

def decodeIndCtor : Json → Except DecodeErr IndCtorRec :=
  decodeObject indCtorFields 255 ⟨⟨0, [], 0⟩, false, 0, 0, 0, 0⟩ id

/-! ### The declarations -/

/-- The state of every simple declaration object: the common data and
whichever of the kind-specific fields it has. -/
structure DeclFields where
  cv : CVRec := ⟨0, [], 0⟩
  isUnsafe : Bool := false
  value : Nat := 0
  hints : HintsRec := .regular 0
  safety : String := ""
  kind : String := ""
  all : List Nat := []

/-- The common keys of a definition, theorem or opaque declaration. -/
def cvFields (maskAll maskLps maskName maskType : UInt32) : Key → Option (Field DeclFields)
  | .kAll => some (.of maskAll Json.natList? fun a d => { d with all := a })
  | .kLevelParams => some (.of maskLps Json.natList? fun ls d => { d with cv.levelParams := ls })
  | .kName => some (.of maskName Json.nat? fun n d => { d with cv.name := n })
  | .kType => some (.of maskType Json.nat? fun t d => { d with cv.type := t })
  | _ => none

/-- `axiom`: `isUnsafe`, `levelParams`, `name`, `type`. -/
def axiomFields : Key → Option (Field DeclFields)
  | .kIsUnsafe => some (.of 1 Json.bool? fun b d => { d with isUnsafe := b })
  | .kLevelParams => some (.of 2 Json.natList? fun ls d => { d with cv.levelParams := ls })
  | .kName => some (.of 4 Json.nat? fun n d => { d with cv.name := n })
  | .kType => some (.of 8 Json.nat? fun t d => { d with cv.type := t })
  | _ => none

def decodeAxiom : Json → Except DecodeErr DeclRec :=
  decodeObject axiomFields 15 {} fun d => .ax d.cv d.isUnsafe

/-- `def`: `all`, `hints`, `levelParams`, `name`, `safety`, `type`,
`value`. -/
def defFields : Key → Option (Field DeclFields)
  | .kHints => some (.of 2 Json.hints? fun h d => { d with hints := h })
  | .kSafety => some (.of 16 Json.str? fun s d => { d with safety := s })
  | .kValue => some (.of 64 Json.nat? fun v d => { d with value := v })
  | k => cvFields 1 4 8 32 k

def decodeDef : Json → Except DecodeErr DeclRec :=
  decodeObject defFields 127 {} fun d => .defn d.cv d.value d.hints d.safety d.all

/-- `thm`: `all`, `levelParams`, `name`, `type`, `value`. -/
def thmFields : Key → Option (Field DeclFields)
  | .kValue => some (.of 16 Json.nat? fun v d => { d with value := v })
  | k => cvFields 1 2 4 8 k

def decodeThm : Json → Except DecodeErr DeclRec :=
  decodeObject thmFields 31 {} fun d => .thm d.cv d.value d.all

/-- `opaque`: `all`, `isUnsafe`, `levelParams`, `name`, `type`, `value`;
a missing `isUnsafe` is `false`. -/
def opaqueFields : Key → Option (Field DeclFields)
  | .kIsUnsafe => some (.of 2 Json.bool? fun b d => { d with isUnsafe := b })
  | .kValue => some (.of 32 Json.nat? fun v d => { d with value := v })
  | k => cvFields 1 4 8 16 k

def decodeOpaque : Json → Except DecodeErr DeclRec :=
  decodeObject opaqueFields 61 {} fun d => .opaq d.cv d.value d.isUnsafe d.all

/-- `quot`: `kind`, `levelParams`, `name`, `type`. -/
def quotFields : Key → Option (Field DeclFields)
  | .kKind => some (.of 1 Json.str? fun s d => { d with kind := s })
  | .kLevelParams => some (.of 2 Json.natList? fun ls d => { d with cv.levelParams := ls })
  | .kName => some (.of 4 Json.nat? fun n d => { d with cv.name := n })
  | .kType => some (.of 8 Json.nat? fun t d => { d with cv.type := t })
  | _ => none

def decodeQuot : Json → Except DecodeErr DeclRec :=
  decodeObject quotFields 15 {} fun d => .quot d.cv d.kind

/-- `inductive`: state `(ctors, recs, types)`. -/
def indFields : Key → Option (Field (List IndCtorRec × List IndRecRec × List IndTypeRec))
  | .kCtors => some (.of 1 (decodeList decodeIndCtor) fun cs (_, rs, ts) => (cs, rs, ts))
  | .kRecs => some (.of 2 (decodeList decodeIndRec) fun rs (cs, _, ts) => (cs, rs, ts))
  | .kTypes => some (.of 4 (decodeList decodeIndType) fun ts (cs, rs, _) => (cs, rs, ts))
  | _ => none

def decodeInductive : Json → Except DecodeErr DeclRec :=
  decodeObject indFields 7 ([], [], []) fun (cs, rs, ts) => .ind ts cs rs

/-! ## The line -/

/-- The index key a line may carry. -/
inductive IdxKey where
  | «in»
  | il
  | ie

/-- One member of a line: its index key, or its payload. -/
def decodeLineMember (k : String) (v : Json) (idx : Option (IdxKey × Nat)) (pl : LinePayload) :
    Except DecodeErr (Option (IdxKey × Nat) × LinePayload) :=
  let bad := DecodeErr.badValue k
  let payload (p : Except DecodeErr LinePayload) := do
    if !pl.isAbsent then throw (.duplicateKey k)
    return (idx, ← p)
  let nat := (v.nat?.map Except.ok).getD (.error bad)
  match Key.ofString k with
  | .kIn | .kIl | .kIe =>
    if idx.isSome then .error (.duplicateKey k)
    else do
      let n ← nat
      let ik := match Key.ofString k with | .kIn => IdxKey.in | .kIl => .il | _ => .ie
      return (some (ik, n), pl)
  | .kBvar => payload do return .expr (.bvar (← nat))
  | .kSort => payload do return .expr (.sort (← nat))
  | .kSucc => payload do return .level (.succ (← nat))
  | .kParam => payload do return .level (.param (← nat))
  | .kMax | .kImax => payload do
    match v.natList? with
    | some [a, d] => return .level (if Key.ofString k == Key.kMax then .max a d else .imax a d)
    | _ => throw bad
  | .kStr => payload do return .name (← decodeStrName v)
  | .kNum => payload do return .name (← decodeNumName v)
  | .kApp => payload do return .expr (← decodeApp v)
  | .kLam => payload do return .expr (← decodeLam v)
  | .kForallE => payload do return .expr (← decodeForall v)
  | .kLetE => payload do return .expr (← decodeLet v)
  | .kConst => payload do return .expr (← decodeConst v)
  | .kProj => payload do return .expr (← decodeProj v)
  | .kMdata => payload do return .expr (← decodeMdata v)
  | .kNatVal => payload do return .expr (.natVal (← (v.natVal?.map Except.ok).getD (.error bad)))
  | .kStrVal => payload do return .expr (.strVal (← (v.str?.map Except.ok).getD (.error bad)))
  | .kAxiom => payload do return .decl (← decodeAxiom v)
  | .kDef => payload do return .decl (← decodeDef v)
  | .kThm => payload do return .decl (← decodeThm v)
  | .kOpaque => payload do return .decl (← decodeOpaque v)
  | .kQuot => payload do return .decl (← decodeQuot v)
  | .kInductive => payload do return .decl (← decodeInductive v)
  | .kMeta => payload do
    match v with
    | .obj _ => return .header
    | _ => throw bad
  | _ => .error (.unknownKey k)

/-- A line's members, in order. -/
def decodeLineMembers : List (String × Json) → Option (IdxKey × Nat) → LinePayload →
    Except DecodeErr (Option (IdxKey × Nat) × LinePayload)
  | [], idx, pl => .ok (idx, pl)
  | (k, v) :: kvs, idx, pl => do
    let (idx, pl) ← decodeLineMember k v idx pl
    decodeLineMembers kvs idx pl

/-- The payload and the index key, matched. -/
def closeLine : LinePayload → Option (IdxKey × Nat) → Except DecodeErr LineRec
  | .name r, some (.in, i) => .ok (.name i r)
  | .level r, some (.il, i) => .ok (.level i r)
  | .expr r, some (.ie, i) => .ok (.expr i r)
  | .decl d, none => .ok (.decl d)
  | .header, none => .ok .header
  | _, _ => .error .mixedKeys

/-- **The record a JSON value is**, as a line of the format. -/
def decodeLine : Json → Except DecodeErr LineRec
  | .obj kvs => do
    let (idx, pl) ← decodeLineMembers kvs none .absent
    closeLine pl idx
  | _ => .error .notObject

end LeanExport.Scan
