/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import Init.Data.String.Basic
public import Init.Data.ToString.Basic
import Init.Data.ToString.Macro

public section

/-!
# The export format's line records and its key alphabet

One record per line shape of the NDJSON export format written by `LeanExport.Basic`, in **stream
indices**, with nothing resolved. The line scanner (`LeanExport.Scan.Scanner`) produces these;
`LeanExport.Parse` resolves the indices and builds the `Lean.Name`/`Level`/`Expr`/`ConstantInfo`
values. A record keeps every field of its line that the reader needs; the fields it does not need
(the data of an `mdata` expression) are validated by the scanner and dropped.

Besides the records, this module defines

* `Key`, the format's whole key alphabet as a no-argument enumeration (compiled to a scalar, so
  classifying a key allocates nothing), with its spelling table `keyTable`;
* `ScanErr` and `ScanRes`: a failure is a position and a static tag, so the scanner never formats a
  message, and a success is one object carrying the value and the position after it.

This module and the scanner import nothing but `Init`. Their specification (the format as standard
JSON followed by a schema) and the proof that the scanner implements it live in the test suite,
`tests/verif/Verif/LeanExport`, which imports them.
-/

namespace LeanExport.Scan

/-! ## Errors -/

/-- What went wrong, as a static tag: the recogniser reports a
position and one of these, and the driver renders the sentence.  No
`s!"…"` runs while a stream is being read. -/
inductive ErrTag where
  /-- a line that is not `{`…`}` -/
  | expectedObject
  /-- a key was expected (an opening quote) -/
  | expectedKey
  /-- `:` was expected after a key -/
  | expectedColon
  /-- `,` or `}` was expected after a member -/
  | expectedComma
  /-- `[` or `]` was expected, or a list member -/
  | expectedList
  /-- a key that is not in the format -/
  | unknownKey
  /-- the same key twice in one object -/
  | duplicateKey
  /-- an object that lacks a key its kind requires -/
  | missingKey
  /-- an object that mixes two kinds' keys (e.g. `in` with `app`) -/
  | mixedKeys
  /-- a decimal number was expected -/
  | expectedNat
  /-- a JSON string was expected, or one that does not end -/
  | expectedString
  /-- `true` or `false` was expected -/
  | expectedBool
  /-- a string escape JSON does not have: an unknown `\c`, or `\u`
  without four hexadecimal digits -/
  | badEscape
  /-- a string whose bytes are not UTF-8 -/
  | badUtf8
  /-- a `\u` escape of a surrogate that is not the first half of a pair
  followed by its second: it denotes no character -/
  | badSurrogate
  /-- a `binderInfo` spelling that is not one of the four -/
  | badBinderInfo
  /-- a `hints` field that is neither a spelling nor `{"regular":n}` -/
  | badHints
  /-- a `natVal` literal that is not a quoted decimal -/
  | badNatVal
  /-- bytes after the line's closing brace -/
  | trailing
  /-- a scanner that did not advance (unreachable: every scanner
  consumes at least the byte it dispatched on; the check is what makes
  the loops' termination measure the remaining bytes) -/
  | noProgress
  deriving DecidableEq

/-- Where the recogniser stopped, and why. -/
structure ScanErr where
  /-- byte offset from the start of the line -/
  offset : Nat
  what : ErrTag

/-- The sentence the driver prints for a syntactic failure. -/
def ErrTag.describe : ErrTag → String
  | .expectedObject => "expected a JSON object"
  | .expectedKey => "expected a key"
  | .expectedColon => "expected ':' after a key"
  | .expectedComma => "expected ',' or '}'"
  | .expectedList => "expected a JSON list"
  | .unknownKey => "unknown key"
  | .duplicateKey => "duplicate key"
  | .missingKey => "missing key"
  | .mixedKeys => "keys of two different record kinds in one line"
  | .expectedNat => "expected a decimal number"
  | .expectedString => "expected a JSON string"
  | .expectedBool => "expected true or false"
  | .badEscape => "unknown string escape"
  | .badUtf8 => "string is not valid UTF-8"
  | .badSurrogate => "string escapes a surrogate without its pair"
  | .badBinderInfo => "unknown binderInfo"
  | .badHints => "malformed hints field"
  | .badNatVal => "malformed natVal literal"
  | .trailing => "trailing bytes after the record"
  | .noProgress => "a scanner made no progress"

/-- A scanner's result: the value and the position after it, or a
failure.  ONE constructor, with the position in the constructor's
scalar area: an `Except ScanErr (α × USize)` would be three heap
objects per scan — the `ok`, the pair, and a box for the machine word
— and the recogniser makes tens of millions of them. -/
inductive ScanRes (α : Type) where
  | ok (val : α) (pos : USize)
  | err (e : ScanErr)

/-- The parse-error message, at the byte offset in the line. -/
def ScanErr.render (e : ScanErr) : String :=
  s!"{e.what.describe} (byte {e.offset})"

/-! ## The syntax records -/

/-- A name-table entry: `{"in":i,"str":{"pre":p,"str":s}}` or
`{"in":i,"num":{"i":n,"pre":p}}`. -/
inductive NameRec where
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)

/-- A level-table entry. -/
inductive LevelRec where
  | succ (u : Nat)
  | max (u v : Nat)
  | imax (u v : Nat)
  | param (n : Nat)

/-- A binder's annotation, by its four spellings. -/
inductive BinderInfoRec where
  | «default»
  | implicit
  | strictImplicit
  | instImplicit

/-- An expression-table entry.  An `mdata` entry keeps only the index of
the expression it annotates: its `data` object is validated and
dropped. -/
inductive ExprRec where
  | bvar (k : Nat)
  | sort (u : Nat)
  | const (name : Nat) (us : List Nat)
  | app (fn arg : Nat)
  | lam (name : Nat) (binderInfo : BinderInfoRec) (type body : Nat)
  | forallE (name : Nat) (binderInfo : BinderInfoRec) (type body : Nat)
  | letE (name : Nat) (type value body : Nat) (nondep : Bool)
  | proj (typeName idx struct : Nat)
  | natVal (n : Nat)
  | strVal (s : String)
  | mdata (expr : Nat)

/-- A declaration's common data, in stream indices. -/
structure CVRec where
  name : Nat
  levelParams : List Nat
  type : Nat

/-- A definition's reducibility hint. -/
inductive HintsRec where
  | «abbrev»
  | «opaque»
  | regular (n : Nat)

/-- One recursor rule. -/
structure RuleRec where
  ctor : Nat
  nfields : Nat
  rhs : Nat

/-- One member of an inductive block's `types`. -/
structure IndTypeRec where
  cv : CVRec
  ctors : List Nat
  isRec : Bool
  isUnsafe : Bool
  numIndices : Nat
  numNested : Nat
  numParams : Nat
  all : List Nat
  isImpredicative : Bool
  isK : Bool
  hasProjections : Bool
  hasEta : Bool
  hasLargeElim : Bool

/-- One member of an inductive block's `ctors`. -/
structure IndCtorRec where
  cv : CVRec
  isUnsafe : Bool
  numFields : Nat
  numParams : Nat
  cidx : Nat
  induct : Nat

/-- One member of an inductive block's `recs`. -/
structure IndRecRec where
  cv : CVRec
  isUnsafe : Bool
  k : Bool
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List RuleRec
  all : List Nat

/-- A declaration record.  `safety` and `kind` keep their spelling,
which the reader resolves. -/
inductive DeclRec where
  | ax (cv : CVRec) (isUnsafe : Bool)
  | defn (cv : CVRec) (value : Nat) (hints : HintsRec) (safety : String) (all : List Nat)
  | thm (cv : CVRec) (value : Nat) (all : List Nat)
  | opaq (cv : CVRec) (value : Nat) (isUnsafe : Bool) (all : List Nat)
  | quot (cv : CVRec) (kind : String)
  | ind (types : List IndTypeRec) (ctors : List IndCtorRec)
        (recs : List IndRecRec)

/-- One line of the stream. -/
inductive LineRec where
  | name (i : Nat) (r : NameRec)
  | level (i : Nat) (r : LevelRec)
  | expr (i : Nat) (r : ExprRec)
  | decl (d : DeclRec)
  /-- the `meta` header: its value is a JSON object, and nothing in it
  is read -/
  | header

/-! ## The key alphabet -/

/-- Every key of the format, as a no-argument enumeration: Lean
compiles such a type to a scalar, so classifying a key allocates
nothing.  A key outside this alphabet is an error — the recogniser
knows the whole format, and a key it does not know is a stream it does
not know. -/
inductive Key where
  /-- not a key of the format -/
  | kUnknown
  | kAll
  | kApp
  | kArg
  | kAxiom
  | kBinderInfo
  | kBody
  | kBvar
  | kCidx
  | kConst
  | kCtor
  | kCtors
  | kData
  | kDef
  | kExpr
  | kFn
  | kForallE
  | kHasEta
  | kHasLargeElim
  | kHasProjections
  | kHints
  | kI
  | kIdx
  | kIe
  | kIl
  | kImax
  | kIn
  | kInduct
  | kInductive
  | kIsImpredicative
  | kIsK
  | kIsRec
  | kIsUnsafe
  | kK
  | kKind
  | kLam
  | kLetE
  | kLevelParams
  | kMax
  | kMdata
  | kMeta
  | kName
  | kNatVal
  | kNfields
  | kNondep
  | kNum
  | kNumFields
  | kNumIndices
  | kNumMinors
  | kNumMotives
  | kNumNested
  | kNumParams
  | kOpaque
  | kParam
  | kPre
  | kProj
  | kQuot
  | kRecs
  | kRegular
  | kRhs
  | kRules
  | kSafety
  | kSort
  | kStr
  | kStrVal
  | kStruct
  | kSucc
  | kThm
  | kType
  | kTypeName
  | kTypes
  | kUs
  | kValue
  deriving DecidableEq

/-- The format's keys, by spelling. -/
def keyTable : List (String × Key) :=
  [("all", .kAll), ("app", .kApp), ("arg", .kArg), ("axiom", .kAxiom),
   ("binderInfo", .kBinderInfo), ("body", .kBody), ("bvar", .kBvar),
   ("cidx", .kCidx), ("const", .kConst), ("ctor", .kCtor), ("ctors", .kCtors),
   ("data", .kData), ("def", .kDef), ("expr", .kExpr), ("fn", .kFn), ("forallE", .kForallE),
   ("hasEta", .kHasEta), ("hasLargeElim", .kHasLargeElim), ("hasProjections", .kHasProjections),
   ("hints", .kHints),
   ("i", .kI), ("idx", .kIdx), ("ie", .kIe), ("il", .kIl), ("imax", .kImax),
   ("in", .kIn), ("induct", .kInduct), ("inductive", .kInductive),
   ("isImpredicative", .kIsImpredicative), ("isK", .kIsK), ("isRec", .kIsRec),
   ("isUnsafe", .kIsUnsafe),
   ("k", .kK), ("kind", .kKind), ("lam", .kLam), ("letE", .kLetE),
   ("levelParams", .kLevelParams), ("max", .kMax), ("mdata", .kMdata), ("meta", .kMeta),
   ("name", .kName), ("natVal", .kNatVal), ("nfields", .kNfields),
   ("nondep", .kNondep), ("num", .kNum), ("numFields", .kNumFields),
   ("numIndices", .kNumIndices), ("numMinors", .kNumMinors),
   ("numMotives", .kNumMotives), ("numNested", .kNumNested),
   ("numParams", .kNumParams), ("opaque", .kOpaque), ("param", .kParam),
   ("pre", .kPre), ("proj", .kProj), ("quot", .kQuot),
   ("recs", .kRecs), ("regular", .kRegular), ("rhs", .kRhs), ("rules", .kRules),
   ("safety", .kSafety), ("sort", .kSort), ("str", .kStr), ("strVal", .kStrVal),
   ("struct", .kStruct), ("succ", .kSucc), ("thm", .kThm), ("type", .kType),
   ("typeName", .kTypeName), ("types", .kTypes), ("us", .kUs), ("value", .kValue)]

/-- The key with this spelling; `kUnknown` outside the format. -/
def Key.ofString (s : String) : Key :=
  match keyTable.find? (·.1 == s) with
  | some (_, k) => k
  | none => .kUnknown

end LeanExport.Scan
