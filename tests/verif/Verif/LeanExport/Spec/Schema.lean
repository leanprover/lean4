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
kind has: how the key's value is read into the object's state.
`decodeObject` says what an object of the kind is: every key names one
of its fields, no key occurs twice, every field occurs, and its record is built from
the members' values read into the state.  The order of a kind's fields
has no meaning.

**Values.**  A field that holds an index is a JSON number that is a
natural number (`-0` is the number `0`, so it is one); a `natVal`
literal is a string of decimal digits; a `byteArrayVal` literal is a
string of pairs of lowercase hexadecimal digits, one pair per byte; booleans, strings, lists of
indices and lists of objects are what they say.  `binderInfo` is one
of four spellings and `hints` is `"abbrev"`, `"opaque"` or
`{"regular": n}`.

**Lines.**  A line is an object of one of the line kinds, each a field
list like any other object: an index key (`in`, `il`, `ie`) with a
natural number and a payload key of the matching kind (a name, a
universe level, an expression), or the one key of a declaration's kind
with the declaration object, or `meta` with any JSON object (the
header, of which nothing is read).  No two kinds have the same keys,
so a line is of at most one kind.
-/

@[expose] public section

namespace LeanExport.Scan

open LeanExport.Spec (Json)

/-! ## Values -/

/-- The number a `natVal` string denotes: the string is nonempty and
all ASCII digits, and the number is its decimal value. -/
def _root_.LeanExport.Spec.decimalValue? (s : String) : Option Nat :=
  if s.toList ≠ [] ∧ ∀ c ∈ s.toList, c.isDigit then
    some (s.toList.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- The value of a lowercase hexadecimal digit. -/
def _root_.LeanExport.Spec.hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The bytes a list of lowercase hexadecimal digits denotes: the list
has even length, and each pair of digits is one byte, the high digit
first. -/
def _root_.LeanExport.Spec.hexBytes? : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: cs => do
    let h ← Spec.hexDigit? hi
    let l ← Spec.hexDigit? lo
    let bs ← Spec.hexBytes? cs
    return UInt8.ofNat (16 * h + l) :: bs

/-- The bytes a `byteArrayVal` string denotes (`Spec.hexBytes?` of its
characters). -/
def _root_.LeanExport.Spec.hexValue? (s : String) : Option ByteArray :=
  (Spec.hexBytes? s.toList).map fun bs => ⟨bs.toArray⟩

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

/-- A list of exactly two natural numbers. -/
def _root_.LeanExport.Spec.Json.natPair? (j : Json) : Option (Nat × Nat) :=
  match j.natList? with
  | some [a, d] => some (a, d)
  | _ => none

/-- A `natVal` literal: a string of decimal digits. -/
def _root_.LeanExport.Spec.Json.natVal? : Json → Option Nat
  | .str s => Spec.decimalValue? s
  | _ => none

/-- A `byteArrayVal` literal: a string of pairs of lowercase hexadecimal
digits. -/
def _root_.LeanExport.Spec.Json.byteArrayVal? : Json → Option ByteArray
  | .str s => Spec.hexValue? s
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
  | .obj [(k, v)] => if k = "regular" then v.nat?.map .regular else none
  | _ => none

/-! ## Objects -/

/-- One key of an object kind: how its value is read into the object's
state. -/
structure Field (σ : Type) where
  key : String
  read : Json → σ → Option σ

/-- The field that reads its value with `get` and stores it with `set`. -/
def Field.of (key : String) (get : Json → Option α) (set : α → σ → σ) : Field σ :=
  { key, read := fun v st => (get v).map (set · st) }

/-- A field the reader does not keep: its value is checked, then
dropped. -/
def Field.check (key : String) (get : Json → Option α) : Field σ :=
  .of key get fun _ st => st

/-- The field of `fields` that the member key `k` names. -/
def fieldOf (fields : List (Field σ)) (k : String) : Option (Field σ) :=
  fields.find? (·.key == k)

/-- The members' values, in order, read into the state `st`: every key
names a field, and every value has the shape its field reads. -/
def readMembers (fields : List (Field σ)) (st : σ) : List (String × Json) → Option σ
  | [] => some st
  | (k, v) :: kvs => do
    let f ← fieldOf fields k
    readMembers fields (← f.read v st) kvs

/-- An object of the kind with the given `fields`: no key occurs twice,
every field occurs, and the record is `finish` of the members' values
read into `init`. -/
def decodeObject (fields : List (Field σ)) (init : σ) (finish : σ → α) : Json → Option α
  | .obj kvs =>
    let keys := kvs.map (·.1)
    if keys.Nodup ∧ ∀ f ∈ fields, f.key ∈ keys then finish <$> readMembers fields init kvs
    else none
  | _ => none

/-- A list of objects of one kind. -/
def decodeList (item : Json → Option α) : Json → Option (List α)
  | .arr xs => xs.mapM item
  | _ => none

/-! ### The name-table payloads -/

/-- `{"pre":p,"str":s}` — state `(pre, s)`. -/
def strNameFields : List (Field (Nat × String)) :=
  [.of "pre" Json.nat? fun p (_, s) => (p, s),
   .of "str" Json.str? fun s (p, _) => (p, s)]

def decodeStrName : Json → Option NameRec :=
  decodeObject strNameFields (0, "") fun (p, s) => .str p s

/-- `{"i":n,"pre":p}` — state `(n, pre)`. -/
def numNameFields : List (Field (Nat × Nat)) :=
  [.of "i" Json.nat? fun n (_, p) => (n, p),
   .of "pre" Json.nat? fun p (n, _) => (n, p)]

def decodeNumName : Json → Option NameRec :=
  decodeObject numNameFields (0, 0) fun (n, p) => .num p n

/-! ### The expression payloads -/

/-- `{"arg":A,"fn":F}` — state `(arg, fn)`. -/
def appFields : List (Field (Nat × Nat)) :=
  [.of "arg" Json.nat? fun a (_, f) => (a, f),
   .of "fn" Json.nat? fun f (a, _) => (a, f)]

def decodeApp : Json → Option ExprRec :=
  decodeObject appFields (0, 0) fun (a, f) => .app f a

/-- A binder, `lam` or `forallE`: `binderInfo`, `body`, `name`, `type`
— state `(binderInfo, body, name, type)`. -/
def binderFields : List (Field (BinderInfoRec × Nat × Nat × Nat)) :=
  [.of "binderInfo" Json.binderInfo? fun bi (_, b, n, t) => (bi, b, n, t),
   .of "body" Json.nat? fun b (bi, _, n, t) => (bi, b, n, t),
   .of "name" Json.nat? fun n (bi, b, _, t) => (bi, b, n, t),
   .of "type" Json.nat? fun t (bi, b, n, _) => (bi, b, n, t)]

def decodeLam : Json → Option ExprRec :=
  decodeObject binderFields (.default, 0, 0, 0) fun (bi, b, n, t) => .lam n bi t b

def decodeForall : Json → Option ExprRec :=
  decodeObject binderFields (.default, 0, 0, 0) fun (bi, b, n, t) => .forallE n bi t b

/-- `letE`: `body`, `name`, `nondep`, `type`, `value` — state
`(body, name, nondep, type, value)`. -/
def letFields : List (Field (Nat × Nat × Bool × Nat × Nat)) :=
  [.of "body" Json.nat? fun b (_, n, d, t, v) => (b, n, d, t, v),
   .of "name" Json.nat? fun n (b, _, d, t, v) => (b, n, d, t, v),
   .of "nondep" Json.bool? fun d (b, n, _, t, v) => (b, n, d, t, v),
   .of "type" Json.nat? fun t (b, n, d, _, v) => (b, n, d, t, v),
   .of "value" Json.nat? fun v (b, n, d, t, _) => (b, n, d, t, v)]

def decodeLet : Json → Option ExprRec :=
  decodeObject letFields (0, 0, false, 0, 0) fun (b, n, d, t, v) => .letE n t v b d

/-- `{"name":N,"us":[…]}` — state `(name, us)`. -/
def constFields : List (Field (Nat × List Nat)) :=
  [.of "name" Json.nat? fun n (_, us) => (n, us),
   .of "us" Json.natList? fun us (n, _) => (n, us)]

def decodeConst : Json → Option ExprRec :=
  decodeObject constFields (0, []) fun (n, us) => .const n us

/-- `{"idx":i,"struct":S,"typeName":T}` — state `(idx, struct, typeName)`. -/
def projFields : List (Field (Nat × Nat × Nat)) :=
  [.of "idx" Json.nat? fun i (_, s, t) => (i, s, t),
   .of "struct" Json.nat? fun s (i, _, t) => (i, s, t),
   .of "typeName" Json.nat? fun t (i, s, _) => (i, s, t)]

def decodeProj : Json → Option ExprRec :=
  decodeObject projFields (0, 0, 0) fun (i, s, t) => .proj t i s

/-- `{"data":{…},"expr":e}` — the data object is any object, and dropped;
state `expr`. -/
def mdataFields : List (Field Nat) :=
  [.check "data" Json.object?,
   .of "expr" Json.nat? fun e _ => e]

def decodeMdata : Json → Option ExprRec :=
  decodeObject mdataFields 0 .mdata

/-! ### The inductive block's members -/

def ruleFields : List (Field RuleRec) :=
  [.of "ctor" Json.nat? fun c r => { r with ctor := c },
   .of "nfields" Json.nat? fun n r => { r with nfields := n },
   .of "rhs" Json.nat? fun e r => { r with rhs := e }]

def decodeRule : Json → Option RuleRec :=
  decodeObject ruleFields ⟨0, 0, 0⟩ id

/-- A recursor. -/
def indRecFields : List (Field IndRecRec) :=
  [.of "all" Json.natList? fun a r => { r with all := a },
   .of "isUnsafe" Json.bool? fun u r => { r with isUnsafe := u },
   .of "k" Json.bool? fun k r => { r with k := k },
   .of "levelParams" Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of "name" Json.nat? fun n r => { r with cv.name := n },
   .of "numIndices" Json.nat? fun n r => { r with numIndices := n },
   .of "numMinors" Json.nat? fun n r => { r with numMinors := n },
   .of "numMotives" Json.nat? fun n r => { r with numMotives := n },
   .of "numParams" Json.nat? fun n r => { r with numParams := n },
   .of "rules" (decodeList decodeRule) fun rs r => { r with rules := rs },
   .of "type" Json.nat? fun t r => { r with cv.type := t }]

def decodeIndRec : Json → Option IndRecRec :=
  decodeObject indRecFields ⟨⟨0, [], 0⟩, false, false, 0, 0, 0, 0, [], []⟩ id

/-- An inductive type. -/
def indTypeFields : List (Field IndTypeRec) :=
  [.of "all" Json.natList? fun a r => { r with all := a },
   .of "ctors" Json.natList? fun cs r => { r with ctors := cs },
   .of "isRec" Json.bool? fun b r => { r with isRec := b },
   .of "isImpredicative" Json.bool? fun b r => { r with isImpredicative := b },
   .of "isUnsafe" Json.bool? fun b r => { r with isUnsafe := b },
   .of "levelParams" Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of "name" Json.nat? fun n r => { r with cv.name := n },
   .of "numIndices" Json.nat? fun n r => { r with numIndices := n },
   .of "numNested" Json.nat? fun n r => { r with numNested := n },
   .of "numParams" Json.nat? fun n r => { r with numParams := n },
   .of "type" Json.nat? fun t r => { r with cv.type := t },
   .of "isK" Json.bool? fun b r => { r with isK := b },
   .of "hasProjections" Json.bool? fun b r => { r with hasProjections := b },
   .of "hasEta" Json.bool? fun b r => { r with hasEta := b },
   .of "hasLargeElim" Json.bool? fun b r => { r with hasLargeElim := b }]

def decodeIndType : Json → Option IndTypeRec :=
  decodeObject indTypeFields
    ⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], false, false, false, false, false⟩ id

/-- A constructor. -/
def indCtorFields : List (Field IndCtorRec) :=
  [.of "cidx" Json.nat? fun n r => { r with cidx := n },
   .of "induct" Json.nat? fun n r => { r with induct := n },
   .of "isUnsafe" Json.bool? fun b r => { r with isUnsafe := b },
   .of "levelParams" Json.natList? fun ls r => { r with cv.levelParams := ls },
   .of "name" Json.nat? fun n r => { r with cv.name := n },
   .of "numFields" Json.nat? fun n r => { r with numFields := n },
   .of "numParams" Json.nat? fun n r => { r with numParams := n },
   .of "type" Json.nat? fun t r => { r with cv.type := t }]

def decodeIndCtor : Json → Option IndCtorRec :=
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
  [.of "levelParams" Json.natList? fun ls d => { d with cv.levelParams := ls },
   .of "name" Json.nat? fun n d => { d with cv.name := n },
   .of "type" Json.nat? fun t d => { d with cv.type := t }]

def allField : Field DeclFields := .of "all" Json.natList? fun a d => { d with all := a }

def valueField : Field DeclFields := .of "value" Json.nat? fun v d => { d with value := v }

def isUnsafeField : Field DeclFields :=
  .of "isUnsafe" Json.bool? fun b d => { d with isUnsafe := b }

/-- `axiom`: `isUnsafe` and the common keys. -/
def axiomFields : List (Field DeclFields) := isUnsafeField :: cvFields

def decodeAxiom : Json → Option DeclRec :=
  decodeObject axiomFields {} fun d => .ax d.cv d.isUnsafe

/-- `def`: `all`, `hints`, `safety`, `value` and the common keys. -/
def defFields : List (Field DeclFields) :=
  [allField,
   .of "hints" Json.hints? fun h d => { d with hints := h },
   .of "safety" Json.str? fun s d => { d with safety := s },
   valueField] ++ cvFields

def decodeDef : Json → Option DeclRec :=
  decodeObject defFields {} fun d => .defn d.cv d.value d.hints d.safety d.all

/-- `thm`: `all`, `value` and the common keys. -/
def thmFields : List (Field DeclFields) := [allField, valueField] ++ cvFields

def decodeThm : Json → Option DeclRec :=
  decodeObject thmFields {} fun d => .thm d.cv d.value d.all

/-- `opaque`: `all`, `isUnsafe`, `value` and the common keys. -/
def opaqueFields : List (Field DeclFields) :=
  [allField, isUnsafeField, valueField] ++ cvFields

def decodeOpaque : Json → Option DeclRec :=
  decodeObject opaqueFields {} fun d => .opaq d.cv d.value d.isUnsafe d.all

/-- `quot`: `kind` and the common keys. -/
def quotFields : List (Field DeclFields) :=
  .of "kind" Json.str? (fun s d => { d with kind := s }) :: cvFields

def decodeQuot : Json → Option DeclRec :=
  decodeObject quotFields {} fun d => .quot d.cv d.kind

/-- `inductive`: state `(ctors, recs, types)`. -/
def indFields : List (Field (List IndCtorRec × List IndRecRec × List IndTypeRec)) :=
  [.of "ctors" (decodeList decodeIndCtor) fun cs (_, rs, ts) => (cs, rs, ts),
   .of "recs" (decodeList decodeIndRec) fun rs (cs, _, ts) => (cs, rs, ts),
   .of "types" (decodeList decodeIndType) fun ts (cs, rs, _) => (cs, rs, ts)]

def decodeInductive : Json → Option DeclRec :=
  decodeObject indFields ([], [], []) fun (cs, rs, ts) => .ind ts cs rs

/-! ## The line -/

deriving instance Inhabited for NameRec, LevelRec, ExprRec, CVRec, DeclRec

/-- A line of an indexed kind: the index key `ik` with a natural
number, and the payload key `key` with what `payload` reads. -/
def indexedLine [Inhabited α] (ik : String) (mk : Nat → α → LineRec) (key : String)
    (payload : Json → Option α) : Json → Option LineRec :=
  decodeObject [.of ik Json.nat? fun i (_, r) => (i, r), .of key payload fun r (i, _) => (i, r)]
    (0, default) fun (i, r) => mk i r

/-- A name-table line: the index key `in` and a name payload key. -/
def nameLine : String → (Json → Option NameRec) → Json → Option LineRec := indexedLine "in" .name

/-- A level-table line: the index key `il` and a level payload key. -/
def levelLine : String → (Json → Option LevelRec) → Json → Option LineRec := indexedLine "il" .level

/-- An expression-table line: the index key `ie` and an expression payload key. -/
def exprLine : String → (Json → Option ExprRec) → Json → Option LineRec := indexedLine "ie" .expr

/-- A declaration line: the one key of the declaration's kind. -/
def declLine (key : String) (payload : Json → Option DeclRec) : Json → Option LineRec :=
  decodeObject [.of key payload fun d _ => d] default .decl

/-- The header `{"meta": {…}}`: its object is not read. -/
def headerLine : Json → Option LineRec :=
  decodeObject [.check "meta" Json.object?] () fun _ => .header

/-- The name-table lines. -/
def nameLines (v : Json) : Option LineRec :=
  nameLine "str" decodeStrName v <|>
  nameLine "num" decodeNumName v

/-- The level-table lines. -/
def levelLines (v : Json) : Option LineRec :=
  levelLine "succ" (·.nat?.map .succ) v <|>
  levelLine "max" (·.natPair?.map fun (a, d) => .max a d) v <|>
  levelLine "imax" (·.natPair?.map fun (a, d) => .imax a d) v <|>
  levelLine "param" (·.nat?.map .param) v

/-- The expression-table lines. -/
def exprLines (v : Json) : Option LineRec :=
  exprLine "bvar" (·.nat?.map .bvar) v <|>
  exprLine "sort" (·.nat?.map .sort) v <|>
  exprLine "const" decodeConst v <|>
  exprLine "app" decodeApp v <|>
  exprLine "lam" decodeLam v <|>
  exprLine "forallE" decodeForall v <|>
  exprLine "letE" decodeLet v <|>
  exprLine "proj" decodeProj v <|>
  exprLine "mdata" decodeMdata v <|>
  exprLine "natVal" (·.natVal?.map .natVal) v <|>
  exprLine "strVal" (·.str?.map .strVal) v <|>
  exprLine "byteArrayVal" (·.byteArrayVal?.map .byteArrayVal) v

/-- The declaration lines. -/
def declLines (v : Json) : Option LineRec :=
  declLine "axiom" decodeAxiom v <|>
  declLine "def" decodeDef v <|>
  declLine "thm" decodeThm v <|>
  declLine "opaque" decodeOpaque v <|>
  declLine "quot" decodeQuot v <|>
  declLine "inductive" decodeInductive v

/-- **The record a JSON value is**, as a line of the format: an object
of one of the line kinds. -/
def decodeLine (v : Json) : Option LineRec :=
  headerLine v <|> nameLines v <|> levelLines v <|> exprLines v <|> declLines v

end LeanExport.Scan
