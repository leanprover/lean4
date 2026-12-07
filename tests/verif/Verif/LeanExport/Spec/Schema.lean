module

public import Verif.LeanExport.Spec.Json
public import LeanExport.Scan.Records

/-!
# The lean4export line format, as a schema over JSON values

A line of the stream is a JSON text (`Verif.LeanExport.Spec.JsonText`), and
`decodeLine` says which JSON values are lines of the format and which
record each one is.  This is the format's specification: the line
scanner (`LeanExport.Scan.Scanner`) is proved to accept a
line exactly when it is the JSON text of a value `decodeLine` accepts,
with that record (`scanLineFwd_ok_iff`,
`Verif.LeanExport.Proof.Line`).

**Objects.**  Each object kind is a list of fields, one per key the
kind has: how the key's value is read into the object's state, and
whether the key may be missing.  `decodeObject` says what an object of
the kind is: every key names one of its fields, no key occurs twice,
every field that is not optional occurs, and its record is built from
the members' values read into the state.  The order of a kind's fields
has no meaning.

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
  | duplicateKey
  /-- an object that lacks a key its kind requires -/
  | missingKey
  /-- a line that mixes two kinds' keys, or has no payload -/
  | mixedKeys
  /-- a value of the wrong shape for its key -/
  | badValue (k : String)

/-! ## Values -/

/-- The number a `natVal` string denotes: the string is nonempty and
all ASCII digits, and the number is its decimal value. -/
def _root_.LeanExport.Spec.decimalValue? (s : String) : Option Nat :=
  if s.toList ≠ [] ∧ ∀ c ∈ s.toList, c.isDigit then
    some (s.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- The binder info a `binderInfo` spelling names. -/
def _root_.LeanExport.Spec.binderInfoOfString? : String → Option BinderInfoRec
  | "default" => some .default
  | "implicit" => some .implicit
  | "strictImplicit" => some .strictImplicit
  | "instImplicit" => some .instImplicit
  | _ => none

/-- The reducibility hint a `hints` string names. -/
def _root_.LeanExport.Spec.hintsOfString? : String → Option HintsRec
  | "abbrev" => some .abbrev
  | "opaque" => some .opaque
  | _ => none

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
  | .str s => Spec.decimalValue? s
  | _ => none

def _root_.LeanExport.Spec.Json.binderInfo? : Json → Option BinderInfoRec
  | .str s => Spec.binderInfoOfString? s
  | _ => none

/-- Any JSON object; its contents are not read. -/
def _root_.LeanExport.Spec.Json.object? : Json → Option Unit
  | .obj _ => some ()
  | _ => none

/-- A definition's reducibility hint. -/
def _root_.LeanExport.Spec.Json.hints? : Json → Option HintsRec
  | .str s => Spec.hintsOfString? s
  | .obj [(k, v)] => if Key.ofString k == .kRegular then v.nat?.map .regular else none
  | _ => none

/-! ## Objects -/

/-- One key of an object kind: how its value is read into the object's
state, and whether an object of the kind may lack it. -/
structure Field (σ : Type) where
  key : Key
  read : Json → σ → Option σ
  optional : Bool := false

/-- The field that reads its value with `get` and stores it with `set`. -/
def Field.of (key : Key) (get : Json → Option α) (set : α → σ → σ) : Field σ :=
  { key, read := fun v st => (get v).map (set · st) }

/-- A field the reader does not keep: its value is checked, then
dropped. -/
def Field.check (key : Key) (get : Json → Option α) : Field σ :=
  .of key get fun _ st => st

/-- The field of `fields` that the member key `k` names. -/
def fieldOf (fields : List (Field σ)) (k : String) : Option (Field σ) :=
  fields.find? (·.key == Key.ofString k)

/-- The members' values, in order, read into the state `st`. A key that
names no field, or a value of the wrong shape, is an error. -/
def readMembers (fields : List (Field σ)) (st : σ) : List (String × Json) → Except DecodeErr σ
  | [] => .ok st
  | (k, v) :: kvs =>
    match fieldOf fields k with
    | none => .error (.unknownKey k)
    | some f =>
      match f.read v st with
      | none => .error (.badValue k)
      | some st' => readMembers fields st' kvs

/-- An object of the kind with the given `fields`: no key occurs twice,
every field that is not optional occurs, and the record is `finish` of
the members' values read into `init` (which also requires every key to
name a field). -/
def decodeObject (fields : List (Field σ)) (init : σ) (finish : σ → α) :
    Json → Except DecodeErr α
  | .obj kvs =>
    let keys := kvs.map fun (k, _) => Key.ofString k
    if ¬ keys.Nodup then .error .duplicateKey
    else if ∃ f ∈ fields, f.optional = false ∧ f.key ∉ keys then .error .missingKey
    else finish <$> readMembers fields init kvs
  | _ => .error .notObject

/-- A list of objects of one kind. -/
def decodeList (item : Json → Except DecodeErr α) : Json → Option (List α)
  | .arr xs => (xs.mapM item).toOption
  | _ => none

/-! ### The name-table payloads -/

/-- `{"pre":p,"str":s}` — state `(pre, s)`. -/
def strNameFields : List (Field (Nat × String)) :=
  [.of .kPre Json.nat? fun p (_, s) => (p, s),
   .of .kStr Json.str? fun s (p, _) => (p, s)]

def decodeStrName : Json → Except DecodeErr NameRec :=
  decodeObject strNameFields (0, "") fun (p, s) => .str p s

/-- `{"i":n,"pre":p}` — state `(n, pre)`. -/
def numNameFields : List (Field (Nat × Nat)) :=
  [.of .kI Json.nat? fun n (_, p) => (n, p),
   .of .kPre Json.nat? fun p (n, _) => (n, p)]

def decodeNumName : Json → Except DecodeErr NameRec :=
  decodeObject numNameFields (0, 0) fun (n, p) => .num p n

/-! ### The expression payloads -/

/-- `{"arg":A,"fn":F}` — state `(arg, fn)`. -/
def appFields : List (Field (Nat × Nat)) :=
  [.of .kArg Json.nat? fun a (_, f) => (a, f),
   .of .kFn Json.nat? fun f (a, _) => (a, f)]

def decodeApp : Json → Except DecodeErr ExprRec :=
  decodeObject appFields (0, 0) fun (a, f) => .app f a

/-- A binder, `lam` or `forallE`: `binderInfo`, `body`, `name`, `type`
— state `(binderInfo, body, name, type)`. -/
def binderFields : List (Field (BinderInfoRec × Nat × Nat × Nat)) :=
  [.of .kBinderInfo Json.binderInfo? fun bi (_, b, n, t) => (bi, b, n, t),
   .of .kBody Json.nat? fun b (bi, _, n, t) => (bi, b, n, t),
   .of .kName Json.nat? fun n (bi, b, _, t) => (bi, b, n, t),
   .of .kType Json.nat? fun t (bi, b, n, _) => (bi, b, n, t)]

def decodeLam : Json → Except DecodeErr ExprRec :=
  decodeObject binderFields (.default, 0, 0, 0) fun (bi, b, n, t) => .lam n bi t b

def decodeForall : Json → Except DecodeErr ExprRec :=
  decodeObject binderFields (.default, 0, 0, 0) fun (bi, b, n, t) => .forallE n bi t b

/-- `letE`: `body`, `name`, `nondep`, `type`, `value` — state
`(body, name, nondep, type, value)`. -/
def letFields : List (Field (Nat × Nat × Bool × Nat × Nat)) :=
  [.of .kBody Json.nat? fun b (_, n, d, t, v) => (b, n, d, t, v),
   .of .kName Json.nat? fun n (b, _, d, t, v) => (b, n, d, t, v),
   .of .kNondep Json.bool? fun d (b, n, _, t, v) => (b, n, d, t, v),
   .of .kType Json.nat? fun t (b, n, d, _, v) => (b, n, d, t, v),
   .of .kValue Json.nat? fun v (b, n, d, t, _) => (b, n, d, t, v)]

def decodeLet : Json → Except DecodeErr ExprRec :=
  decodeObject letFields (0, 0, false, 0, 0) fun (b, n, d, t, v) => .letE n t v b d

/-- `{"name":N,"us":[…]}` — state `(name, us)`. -/
def constFields : List (Field (Nat × List Nat)) :=
  [.of .kName Json.nat? fun n (_, us) => (n, us),
   .of .kUs Json.natList? fun us (n, _) => (n, us)]

def decodeConst : Json → Except DecodeErr ExprRec :=
  decodeObject constFields (0, []) fun (n, us) => .const n us

/-- `{"idx":i,"struct":S,"typeName":T}` — state `(idx, struct, typeName)`. -/
def projFields : List (Field (Nat × Nat × Nat)) :=
  [.of .kIdx Json.nat? fun i (_, s, t) => (i, s, t),
   .of .kStruct Json.nat? fun s (i, _, t) => (i, s, t),
   .of .kTypeName Json.nat? fun t (i, s, _) => (i, s, t)]

def decodeProj : Json → Except DecodeErr ExprRec :=
  decodeObject projFields (0, 0, 0) fun (i, s, t) => .proj t i s

/-- `{"data":{…},"expr":e}` — the data object is any object, and dropped;
state `expr`. -/
def mdataFields : List (Field Nat) :=
  [.check .kData Json.object?,
   .of .kExpr Json.nat? fun e _ => e]

def decodeMdata : Json → Except DecodeErr ExprRec :=
  decodeObject mdataFields 0 .mdata

/-! ### The inductive block's members -/

def ruleFields : List (Field RuleRec) :=
  [.of .kCtor Json.nat? fun c r => { r with ctor := c },
   .of .kNfields Json.nat? fun n r => { r with nfields := n },
   .of .kRhs Json.nat? fun e r => { r with rhs := e }]

def decodeRule : Json → Except DecodeErr RuleRec :=
  decodeObject ruleFields ⟨0, 0, 0⟩ id

/-- A recursor. -/
def indRecFields : List (Field IndRecRec) :=
  [.of .kAll Json.natList? fun a r => { r with all := a },
   .of .kIsUnsafe Json.bool? fun u r => { r with isUnsafe := u },
   .of .kK Json.bool? fun k r => { r with k := k },
   .of .kLevelParams Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of .kName Json.nat? fun n r => { r with cv.name := n },
   .of .kNumIndices Json.nat? fun n r => { r with numIndices := n },
   .of .kNumMinors Json.nat? fun n r => { r with numMinors := n },
   .of .kNumMotives Json.nat? fun n r => { r with numMotives := n },
   .of .kNumParams Json.nat? fun n r => { r with numParams := n },
   .of .kRules (decodeList decodeRule) fun rs r => { r with rules := rs },
   .of .kType Json.nat? fun t r => { r with cv.type := t }]

def decodeIndRec : Json → Except DecodeErr IndRecRec :=
  decodeObject indRecFields ⟨⟨0, [], 0⟩, false, false, 0, 0, 0, 0, [], []⟩ id

/-- An inductive type. -/
def indTypeFields : List (Field IndTypeRec) :=
  [.of .kAll Json.natList? fun a r => { r with all := a },
   .of .kCtors Json.natList? fun cs r => { r with ctors := cs },
   .of .kIsRec Json.bool? fun b r => { r with isRec := b },
   .of .kIsImpredicative Json.bool? fun b r => { r with isImpredicative := b },
   .of .kIsUnsafe Json.bool? fun b r => { r with isUnsafe := b },
   .of .kLevelParams Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of .kName Json.nat? fun n r => { r with cv.name := n },
   .of .kNumIndices Json.nat? fun n r => { r with numIndices := n },
   .of .kNumNested Json.nat? fun n r => { r with numNested := n },
   .of .kNumParams Json.nat? fun n r => { r with numParams := n },
   .of .kType Json.nat? fun t r => { r with cv.type := t },
   .of .kIsK Json.bool? fun b r => { r with isK := b },
   .of .kHasProjections Json.bool? fun b r => { r with hasProjections := b },
   .of .kHasEta Json.bool? fun b r => { r with hasEta := b },
   .of .kHasLargeElim Json.bool? fun b r => { r with hasLargeElim := b }]

def decodeIndType : Json → Except DecodeErr IndTypeRec :=
  decodeObject indTypeFields
    ⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], false, false, false, false, false⟩ id

/-- A constructor. -/
def indCtorFields : List (Field IndCtorRec) :=
  [.of .kCidx Json.nat? fun n r => { r with cidx := n },
   .of .kInduct Json.nat? fun n r => { r with induct := n },
   .of .kIsUnsafe Json.bool? fun b r => { r with isUnsafe := b },
   .of .kLevelParams Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of .kName Json.nat? fun n r => { r with cv.name := n },
   .of .kNumFields Json.nat? fun n r => { r with numFields := n },
   .of .kNumParams Json.nat? fun n r => { r with numParams := n },
   .of .kType Json.nat? fun t r => { r with cv.type := t }]

def decodeIndCtor : Json → Except DecodeErr IndCtorRec :=
  decodeObject indCtorFields ⟨⟨0, [], 0⟩, false, 0, 0, 0, 0⟩ id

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

/-- The keys every declaration has: `levelParams`, `name`, `type`. -/
def cvFields : List (Field DeclFields) :=
  [.of .kLevelParams Json.natList? fun ls d => { d with cv.levelParams := ls },
   .of .kName Json.nat? fun n d => { d with cv.name := n },
   .of .kType Json.nat? fun t d => { d with cv.type := t }]

def allField : Field DeclFields := .of .kAll Json.natList? fun a d => { d with all := a }

def valueField : Field DeclFields := .of .kValue Json.nat? fun v d => { d with value := v }

def isUnsafeField : Field DeclFields :=
  .of .kIsUnsafe Json.bool? fun b d => { d with isUnsafe := b }

/-- `axiom`: `isUnsafe` and the common keys. -/
def axiomFields : List (Field DeclFields) := isUnsafeField :: cvFields

def decodeAxiom : Json → Except DecodeErr DeclRec :=
  decodeObject axiomFields {} fun d => .ax d.cv d.isUnsafe

/-- `def`: `all`, `hints`, `safety`, `value` and the common keys. -/
def defFields : List (Field DeclFields) :=
  [allField,
   .of .kHints Json.hints? fun h d => { d with hints := h },
   .of .kSafety Json.str? fun s d => { d with safety := s },
   valueField] ++ cvFields

def decodeDef : Json → Except DecodeErr DeclRec :=
  decodeObject defFields {} fun d => .defn d.cv d.value d.hints d.safety d.all

/-- `thm`: `all`, `value` and the common keys. -/
def thmFields : List (Field DeclFields) := [allField, valueField] ++ cvFields

def decodeThm : Json → Except DecodeErr DeclRec :=
  decodeObject thmFields {} fun d => .thm d.cv d.value d.all

/-- `opaque`: `all`, `isUnsafe`, `value` and the common keys; a missing
`isUnsafe` is `false`. -/
def opaqueFields : List (Field DeclFields) :=
  [allField, { isUnsafeField with optional := true }, valueField] ++ cvFields

def decodeOpaque : Json → Except DecodeErr DeclRec :=
  decodeObject opaqueFields {} fun d => .opaq d.cv d.value d.isUnsafe d.all

/-- `quot`: `kind` and the common keys. -/
def quotFields : List (Field DeclFields) :=
  .of .kKind Json.str? (fun s d => { d with kind := s }) :: cvFields

def decodeQuot : Json → Except DecodeErr DeclRec :=
  decodeObject quotFields {} fun d => .quot d.cv d.kind

/-- `inductive`: state `(ctors, recs, types)`. -/
def indFields : List (Field (List IndCtorRec × List IndRecRec × List IndTypeRec)) :=
  [.of .kCtors (decodeList decodeIndCtor) fun cs (_, rs, ts) => (cs, rs, ts),
   .of .kRecs (decodeList decodeIndRec) fun rs (cs, _, ts) => (cs, rs, ts),
   .of .kTypes (decodeList decodeIndType) fun ts (cs, rs, _) => (cs, rs, ts)]

def decodeInductive : Json → Except DecodeErr DeclRec :=
  decodeObject indFields ([], [], []) fun (cs, rs, ts) => .ind ts cs rs

/-! ## The line -/

/-- The index key a line may carry. -/
inductive IdxKey where
  | «in»
  | il
  | ie

/-- A line's payload, before it is matched with its index key. -/
inductive _root_.LeanExport.Spec.LinePayload where
  | absent
  | name (r : NameRec)
  | level (r : LevelRec)
  | expr (r : ExprRec)
  | decl (d : DeclRec)
  | header

def _root_.LeanExport.Spec.LinePayload.isAbsent : Spec.LinePayload → Bool
  | .absent => true
  | _ => false

/-- One member of a line: its index key, or its payload. -/
def decodeLineMember (k : String) (v : Json) (idx : Option (IdxKey × Nat)) (pl : Spec.LinePayload) :
    Except DecodeErr (Option (IdxKey × Nat) × Spec.LinePayload) :=
  let bad := DecodeErr.badValue k
  let payload (p : Except DecodeErr Spec.LinePayload) := do
    if !pl.isAbsent then throw .duplicateKey
    return (idx, ← p)
  let nat := (v.nat?.map Except.ok).getD (.error bad)
  match Key.ofString k with
  | .kIn | .kIl | .kIe =>
    if idx.isSome then .error .duplicateKey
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
def decodeLineMembers : List (String × Json) → Option (IdxKey × Nat) → Spec.LinePayload →
    Except DecodeErr (Option (IdxKey × Nat) × Spec.LinePayload)
  | [], idx, pl => .ok (idx, pl)
  | (k, v) :: kvs, idx, pl => do
    let (idx, pl) ← decodeLineMember k v idx pl
    decodeLineMembers kvs idx pl

/-- The payload and the index key, matched. -/
def closeLine : Spec.LinePayload → Option (IdxKey × Nat) → Except DecodeErr LineRec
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
