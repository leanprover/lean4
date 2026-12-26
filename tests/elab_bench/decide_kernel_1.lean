module

public import Std.Data.ExtTreeMap.Basic
public import Std.Data.ExtTreeSet.Basic
public import Std.Data.DTreeMap.Internal.WF.Defs
public import Std.Data.DTreeMap.Internal.Operations
public import Std.Data.DTreeMap.Internal.Def
public import Std.Data.ExtDTreeMap.Basic
public import Std.Data.ExtTreeSet
public import Std.Data.DTreeMap.Basic

/-! Benchmark `decide +kernel` on the C preprocessor certificate for `br`. -/

-- Finish checking the fixture declarations before the timed theorem.
set_option Elab.async false
set_option warn.sorry false

namespace Q.Examples.Fixtures.Platforms
end Q.Examples.Fixtures.Platforms
namespace Q.Examples.Mk.Br
end Q.Examples.Mk.Br
namespace Q.Examples.Mk.Basic
end Q.Examples.Mk.Basic
namespace Q.Examples.Mk.Transcriptions
end Q.Examples.Mk.Transcriptions
namespace Fe.Lexer
end Fe.Lexer

section
@[expose] public section

namespace Q.Lexical

def isContinuationByte (b : UInt8) : Bool := 128 ≤ b && b < 192

def isUtf8 : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b < 128 then isUtf8 rest
    else if 194 ≤ b && b < 224 then
      match rest with
      | c :: rest' => isContinuationByte c && isUtf8 rest'
      | [] => false
    else if 224 ≤ b && b < 240 then
      match rest with
      | c :: d :: rest' =>
        (if b == 224 then 160 ≤ c && c < 192
         else if b == 237 then 128 ≤ c && c < 160
         else isContinuationByte c) && isContinuationByte d && isUtf8 rest'
      | _ => false
    else if 240 ≤ b && b < 245 then
      match rest with
      | c :: d :: e :: rest' =>
        (if b == 240 then 144 ≤ c && c < 192
         else if b == 244 then 128 ≤ c && c < 144
         else isContinuationByte c) && isContinuationByte d && isContinuationByte e &&
          isUtf8 rest'
      | _ => false
    else false

def decodeUtf8 : List UInt8 → List Char
  | [] => []
  | b :: rest =>
    if b < 128 then Char.ofNat b.toNat :: decodeUtf8 rest
    else if b < 224 then
      match rest with
      | c :: rest' => Char.ofNat ((b.toNat - 192) * 64 + (c.toNat - 128)) :: decodeUtf8 rest'
      | [] => []
    else if b < 240 then
      match rest with
      | c :: d :: rest' =>
        Char.ofNat ((b.toNat - 224) * 4096 + (c.toNat - 128) * 64 + (d.toNat - 128)) ::
          decodeUtf8 rest'
      | _ => []
    else
      match rest with
      | c :: d :: e :: rest' =>
        Char.ofNat ((b.toNat - 240) * 262144 + (c.toNat - 128) * 4096 + (d.toNat - 128) * 64 +
          (e.toNat - 128)) :: decodeUtf8 rest'
      | _ => []

def sourceCharacters? (bytes : List UInt8) : Option (List Char) :=
  if isUtf8 bytes then some (decodeUtf8 bytes) else none

def encodeChar (c : Char) : List UInt8 :=
  if c.toNat < 0x80 then [c.toNat.toUInt8]
  else if c.toNat < 0x800 then
    [(0xC0 + c.toNat / 64).toUInt8, (0x80 + c.toNat % 64).toUInt8]
  else if c.toNat < 0x10000 then
    [(0xE0 + c.toNat / 4096).toUInt8, (0x80 + c.toNat / 64 % 64).toUInt8,
      (0x80 + c.toNat % 64).toUInt8]
  else
    [(0xF0 + c.toNat / 262144).toUInt8, (0x80 + c.toNat / 4096 % 64).toUInt8,
      (0x80 + c.toNat / 64 % 64).toUInt8, (0x80 + c.toNat % 64).toUInt8]

def encodeUtf8 (cs : List Char) : List UInt8 := cs.flatMap encodeChar

def isWhiteSpace (c : Char) : Bool :=
  c.toNat == 32 || (9 ≤ c.toNat && c.toNat ≤ 13)

def isBlank (c : Char) : Bool := isWhiteSpace c && c.toNat != 10

def isNondigit (c : Char) : Bool :=
  (97 ≤ c.toNat && c.toNat ≤ 122) || (65 ≤ c.toNat && c.toNat ≤ 90) || c.toNat == 95

def isDigit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

def isHexDigit (c : Char) : Bool :=
  isDigit c || (97 ≤ c.toNat && c.toNat ≤ 102) || (65 ≤ c.toNat && c.toNat ≤ 70)

def hexValue (c : Char) : Nat :=
  if isDigit c then c.toNat - 48 else if 97 ≤ c.toNat then c.toNat - 87 else c.toNat - 55

def isExtended (c : Char) : Bool := 128 ≤ c.toNat

def hexDigitsValue (ds : List Char) : Nat := ds.foldl (fun v d => 16 * v + hexValue d) 0

end Q.Lexical

end

section
@[expose] public section

namespace Q.Lexical

structure LexicalReading where

  unicodePrefixes : Bool := false

  rawStrings : Bool := false
  deriving DecidableEq, Repr, Inhabited

inductive InputKind where

  | preprocessed

  | source
  deriving DecidableEq, Repr, Inhabited

inductive TokenClass where

  | headerName

  | identifier

  | ppNumber

  | characterConstant

  | stringLiteral

  | punctuator

  | other
  deriving DecidableEq, Repr, Inhabited

inductive Item where

  | space (c : Char)

  | comment (cs : List Char)

  | directive (cs : List Char)

  | token (cls : TokenClass) (cs : List Char)
  deriving DecidableEq, Repr, Inhabited

def Item.chars : Item → List Char
  | .space c => [c]
  | .comment cs | .directive cs | .token _ cs => cs

inductive IsUcn : List Char → Prop

  | short {a b c d : Char} (h : [a, b, c, d].all isHexDigit = true) :
      IsUcn ['\\', 'u', a, b, c, d]

  | long {a b c d e f g h : Char} (hd : [a, b, c, d, e, f, g, h].all isHexDigit = true) :
      IsUcn ['\\', 'U', a, b, c, d, e, f, g, h]

inductive IsIdentifierNondigit : List Char → Prop

  | nondigit {c : Char} (h : isNondigit c = true) : IsIdentifierNondigit [c]

  | ucn {cs : List Char} (h : IsUcn cs) : IsIdentifierNondigit cs

  | other {c : Char} (h : c = '$' ∨ isExtended c = true) : IsIdentifierNondigit [c]

inductive IsIdentifier : List Char → Prop

  | nondigit {u : List Char} (h : IsIdentifierNondigit u) : IsIdentifier u

  | moreNondigit {s u : List Char} (hs : IsIdentifier s) (h : IsIdentifierNondigit u) :
      IsIdentifier (s ++ u)

  | moreDigit {s : List Char} {c : Char} (hs : IsIdentifier s) (h : isDigit c = true) :
      IsIdentifier (s ++ [c])

inductive IsPPNumber : List Char → Prop

  | digit {d : Char} (h : isDigit d = true) : IsPPNumber [d]

  | dotDigit {d : Char} (h : isDigit d = true) : IsPPNumber ['.', d]

  | moreDigit {s : List Char} {d : Char} (hs : IsPPNumber s) (h : isDigit d = true) :
      IsPPNumber (s ++ [d])

  | moreNondigit {s u : List Char} (hs : IsPPNumber s) (h : IsIdentifierNondigit u) :
      IsPPNumber (s ++ u)

  | exponent {s : List Char} {e g : Char} (hs : IsPPNumber s)
      (he : e = 'e' ∨ e = 'E' ∨ e = 'p' ∨ e = 'P') (hg : g = '+' ∨ g = '-') :
      IsPPNumber (s ++ [e, g])

  | dot {s : List Char} (hs : IsPPNumber s) : IsPPNumber (s ++ ['.'])

inductive IsLiteralBody (quote : Char) : List Char → Prop

  | nil : IsLiteralBody quote []

  | char {c : Char} {s : List Char} (h : c ≠ quote ∧ c ≠ '\\' ∧ c ≠ '\n')
      (hs : IsLiteralBody quote s) : IsLiteralBody quote (c :: s)

  | escape {c : Char} {s : List Char} (h : c ≠ '\n') (hs : IsLiteralBody quote s) :
      IsLiteralBody quote ('\\' :: c :: s)

def characterPrefixes (r : LexicalReading) : List (List Char) :=
  [[], ['L']] ++ if r.unicodePrefixes then [['u'], ['U']] else []

def stringPrefixes (r : LexicalReading) : List (List Char) :=
  [[], ['L']] ++ if r.unicodePrefixes then [['u'], ['U'], ['u', '8']] else []

inductive IsCharacterConstant (r : LexicalReading) : List Char → Prop

  | mk {p body : List Char} (hp : p ∈ characterPrefixes r) (hb : IsLiteralBody '\'' body)
      (hne : body ≠ []) : IsCharacterConstant r (p ++ '\'' :: body ++ ['\''])

def isRawDelimiterChar (c : Char) : Bool :=
  33 ≤ c.toNat && c.toNat ≤ 126 && c != '(' && c != ')' && c != '\\' && c != '$' && c != '@' &&
    c != '`'

inductive IsStringLiteral (r : LexicalReading) : List Char → Prop

  | plain {p body : List Char} (hp : p ∈ stringPrefixes r) (hb : IsLiteralBody '"' body) :
      IsStringLiteral r (p ++ '"' :: body ++ ['"'])

  | raw {p d body : List Char} (hr : r.rawStrings = true) (hp : p ∈ stringPrefixes r)
      (hd : d.length ≤ 16 ∧ d.all isRawDelimiterChar = true)
      (hfirst : ¬ (')' :: d ++ ['"']) <:+: body ++ ')' :: d) :
      IsStringLiteral r (p ++ 'R' :: '"' :: d ++ '(' :: body ++ ')' :: d ++ ['"'])

def punctuators : List (List Char) :=
  [['['], [']'], ['('], [')'], ['{'], ['}'], ['.'], ['-', '>'], ['+', '+'], ['-', '-'], ['&'],
    ['*'], ['+'], ['-'], ['~'], ['!'], ['/'], ['%'], ['<', '<'], ['>', '>'], ['<'], ['>'],
    ['<', '='], ['>', '='], ['=', '='], ['!', '='], ['^'], ['|'], ['&', '&'], ['|', '|'], ['?'],
    [':'], [';'], ['.', '.', '.'], ['='], ['*', '='], ['/', '='], ['%', '='], ['+', '='],
    ['-', '='], ['<', '<', '='], ['>', '>', '='], ['&', '='], ['^', '='], ['|', '='], [','],
    ['#'], ['#', '#'], ['<', ':'], [':', '>'], ['<', '%'], ['%', '>'], ['%', ':'],
    ['%', ':', '%', ':']]

inductive IsHeaderName : List Char → Prop

  | angled {body : List Char} (h : ∀ c ∈ body, c ≠ '\n' ∧ c ≠ '>') (hne : body ≠ []) :
      IsHeaderName ('<' :: body ++ ['>'])

  | quoted {body : List Char} (h : ∀ c ∈ body, c ≠ '\n' ∧ c ≠ '"') (hne : body ≠ []) :
      IsHeaderName ('"' :: body ++ ['"'])

def IsPPTokenOf (r : LexicalReading) (headerNames : Bool) : TokenClass → List Char → Prop
  | .headerName, cs => headerNames = true ∧ IsHeaderName cs
  | .identifier, cs => IsIdentifier cs
  | .ppNumber, cs => IsPPNumber cs
  | .characterConstant, cs => IsCharacterConstant r cs
  | .stringLiteral, cs => IsStringLiteral r cs ∧ ¬ (headerNames = true ∧ IsHeaderName cs)
  | .punctuator, cs => cs ∈ punctuators
  | .other, cs => ∃ c, cs = [c] ∧ isWhiteSpace c = false ∧ ¬ IsIdentifier [c] ∧
      ¬ IsPPNumber [c] ∧ [c] ∉ punctuators

def IsLongest (r : LexicalReading) (headerNames : Bool) (rest : List Char) (cls : TokenClass)
    (tok : List Char) : Prop :=
  tok <+: rest ∧ IsPPTokenOf r headerNames cls tok ∧
    ∀ cls' t, IsPPTokenOf r headerNames cls' t → t <+: rest → t.length ≤ tok.length

inductive LineState where

  | lineStart

  | afterHash

  | afterInclude

  | afterToken
  deriving DecidableEq, Repr, Inhabited

def isLineWord : List Char → Bool
  | 'l' :: 'i' :: 'n' :: 'e' :: c :: _ => isWhiteSpace c
  | _ => false

def continuesLineStart : List Char → Bool
  | c :: r => isWhiteSpace c || (c == '#' && isLineWord r)
  | [] => false

def LineState.headerNames (k : InputKind) (s : LineState) : Bool :=
  k == .source && s == .afterInclude

def LineState.afterBlank (k : InputKind) (s : LineState) (rest : List Char) : LineState :=
  match k with
  | .preprocessed => if s == .lineStart && continuesLineStart rest then .lineStart else .afterToken
  | .source => s

def includeWords : List (List Char) :=
  [['i', 'n', 'c', 'l', 'u', 'd', 'e'],
    ['i', 'n', 'c', 'l', 'u', 'd', 'e', '_', 'n', 'e', 'x', 't'], ['i', 'm', 'p', 'o', 'r', 't']]

def LineState.afterTok (k : InputKind) (s : LineState) (cls : TokenClass) (tok : List Char) :
    LineState :=
  match k, s with
  | .source, .lineStart => if tok == ['#'] || tok == ['%', ':'] then .afterHash else .afterToken
  | .source, .afterHash =>
    if cls == .identifier && includeWords.contains tok then .afterInclude else .afterToken
  | _, _ => .afterToken

def beginsComment : List Char → Bool
  | '/' :: '*' :: _ | '/' :: '/' :: _ => true
  | _ => false

inductive Lexes (r : LexicalReading) (k : InputKind) : LineState → List Char → List Item → Prop

  | nil {s : LineState} : Lexes r k s [] []

  | newline {s : LineState} {rest : List Char} {items : List Item}
      (h : Lexes r k .lineStart rest items) : Lexes r k s ('\n' :: rest) (.space '\n' :: items)

  | blank {s : LineState} {c : Char} {rest : List Char} {items : List Item}
      (hc : isBlank c = true) (h : Lexes r k (s.afterBlank k rest) rest items) :
      Lexes r k s (c :: rest) (.space c :: items)

  | directive {line rest : List Char} {items : List Item} (hk : k = .preprocessed)
      (hl : '\n' ∉ line) (hend : rest.head? = none ∨ rest.head? = some '\n')
      (h : Lexes r k .lineStart rest items) :
      Lexes r k .lineStart ('#' :: line ++ rest) (.directive ('#' :: line) :: items)

  | blockComment {s : LineState} {body rest : List Char} {items : List Item} (hk : k = .source)
      (hb : ¬ ['*', '/'] <:+: body) (h : Lexes r k s rest items) :
      Lexes r k s ('/' :: '*' :: body ++ '*' :: '/' :: rest)
        (.comment ('/' :: '*' :: body ++ ['*', '/']) :: items)

  | lineComment {s : LineState} {body rest : List Char} {items : List Item} (hk : k = .source)
      (hl : '\n' ∉ body) (hend : rest.head? = none ∨ rest.head? = some '\n')
      (h : Lexes r k s rest items) :
      Lexes r k s ('/' :: '/' :: body ++ rest) (.comment ('/' :: '/' :: body) :: items)

  | token {s : LineState} {cls : TokenClass} {tok rest : List Char} {items : List Item}
      (hl : IsLongest r (s.headerNames k) (tok ++ rest) cls tok)
      (hd : ¬ (k = .preprocessed ∧ s = .lineStart ∧ tok.head? = some '#'))
      (hc : ¬ (k = .source ∧ beginsComment (tok ++ rest) = true))
      (h : Lexes r k (s.afterTok k cls tok) rest items) :
      Lexes r k s (tok ++ rest) (.token cls tok :: items)

end Q.Lexical

end

section
@[expose] public section

namespace Q.Preprocessing

inductive Violation where

  | directiveWhiteSpace

  | conditionNotAnIntegerConstantExpression

  | conditionTokenForm

  | conditionConstantOutOfRange

  | conditionOutOfRange

  | conditionComma

  | headerNotFound (name : List Char)

  | redefinition (name : List Char)

  | noWhiteSpaceAfterTheName (name : List Char)

  | argumentCount (name : List Char)

  | unterminatedInvocation (name : List Char)

  | variableArgumentsName

  | repeatedParameter (name : List Char)

  | stringisingNoParameter

  | pastingAtAnEnd

  | lineStringLiteral

  | error
  deriving DecidableEq, Repr, Inhabited

inductive Undefinedness where

  | noFinalNewLine

  | finalSplice

  | partialToken

  | strayQuote

  | headerNameCharacters

  | nonDirective

  | unbalancedConditional

  | definedForm

  | includeForm

  | includeDigit

  | directiveInArguments

  | stringisingNoLiteral

  | pastingNoToken

  | lineNumber

  | lineForm

  | standardPragmaForm

  | predefinedName (name : List Char)

  | pragmaOperatorForm

  | divisionByZero

  | shift
  deriving DecidableEq, Repr, Inhabited

inductive Refusal where

  | pastUndefined (cause : Undefinedness)

  | encoding

  | byteOrderMark

  | spliceAfterBlanks

  | identifierCharacters

  | implementationName (name : List Char)

  | lineOfAnInvocation

  | stringisedUniversalCharacterName

  | stringisingAndPasting

  | conditionCharacterConstant

  | conditionImplementationDefined

  | pragmaOperatorInADirective

  | pragmaOperatorCharacters

  | includeDepth

  | fileSystem (path : List Char)

  | lineName

  | commandLine

  | preprocessorPragma

  | pragmaOperatorInAnArgument

  | unparsedResult

  | unfinished
  deriving DecidableEq, Repr, Inhabited

inductive Verdict where

  | rejected (violation : Violation)

  | undefined (cause : Undefinedness)

  | unread (reason : Refusal)
  deriving DecidableEq, Repr, Inhabited

end Q.Preprocessing

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

structure Reading where

  trigraphs : Bool

  lexical : LexicalReading
  deriving DecidableEq, Repr

def Reading.isoQ : Reading := { trigraphs := true, lexical := {} }

def trigraphs : List (Char × Char) :=
  [('=', '#'), ('(', '['), ('/', '\\'), (')', ']'), ('\'', '^'), ('<', '{'), ('!', '|'),
    ('>', '}'), ('-', '~')]

def replaceTrigraphsWithin : Nat → List Char → List Char
  | 0, cs => cs
  | n + 1, '?' :: '?' :: c :: rest =>
    match trigraphs.lookup c with
    | some d => d :: replaceTrigraphsWithin n rest
    | none => '?' :: replaceTrigraphsWithin n ('?' :: c :: rest)
  | n + 1, c :: rest => c :: replaceTrigraphsWithin n rest
  | _ + 1, [] => []

def replaceTrigraphs (cs : List Char) : List Char := replaceTrigraphsWithin cs.length cs

def numberFrom (n : Nat) : List Char → List (Char × Nat)
  | [] => []
  | c :: cs => (c, n) :: numberFrom (if c = '\n' then n + 1 else n) cs

def isGccBlank (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\x0b' || c == '\x0c' || c == '\x00'

def blanksToANewLine : List Char → Bool
  | '\n' :: _ => true
  | c :: rest => isGccBlank c && blanksToANewLine rest
  | [] => false

def holdsASpliceAfterBlanks : List Char → Bool
  | '\\' :: c :: rest =>
    (isGccBlank c && blanksToANewLine rest) || holdsASpliceAfterBlanks (c :: rest)
  | _ :: rest => holdsASpliceAfterBlanks rest
  | [] => false

def byteOrderMark : Char := '\uFEFF'

def spliceNumbered : List (Char × Nat) → List (Char × Nat)
  | ('\\', _) :: ('\n', _) :: rest => spliceNumbered rest
  | c :: rest => c :: spliceNumbered rest
  | [] => []

def numberedCharacters (r : Reading) (bytes : List UInt8) : Except Verdict (List (Char × Nat)) :=
  match sourceCharacters? bytes with
  | none => .error (.unread .encoding)
  | some cs =>
    if cs.contains '\r' then .error (.unread .encoding)
    else if cs.head? == some byteOrderMark then .error (.unread .byteOrderMark)
    else
      let mapped := if r.trigraphs then replaceTrigraphs cs else cs
      if holdsASpliceAfterBlanks mapped then .error (.unread .spliceAfterBlanks)
      else
        match mapped.reverse with
        | [] => .ok []
        | '\n' :: '\\' :: _ => .error (.undefined .finalSplice)
        | '\n' :: _ => .ok (spliceNumbered (numberFrom 1 mapped))
        | _ => .error (.undefined .noFinalNewLine)

end Q.Preprocessing

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

structure PPToken where

  cls : TokenClass

  chars : List Char

  spaced : Bool

  line : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev Line := List PPToken

structure SourceLine where

  tokens : Line

  ends : Nat

  otherWhiteSpace : Bool
  deriving DecidableEq, Repr, Inhabited

def numberItems : List Nat → List Item → List (Item × Nat)
  | _, [] => []
  | ns, i :: is => (i, ns.headD 0) :: numberItems (ns.drop i.chars.length) is

def linesFrom (spaced other : Bool) (last : Nat) (acc : List PPToken) :
    List (Item × Nat) → List SourceLine
  | [] =>
    match acc with
    | [] => []
    | _ => [⟨acc.reverse, last, other⟩]
  | (.space c, n) :: rest =>
    if c = '\n' then ⟨acc.reverse, n, other⟩ :: linesFrom true false n [] rest
    else linesFrom true (other || (!acc.isEmpty && c != ' ' && c != '\t')) n acc rest
  | (.comment _, n) :: rest | (.directive _, n) :: rest => linesFrom true other n acc rest
  | (.token cls cs, n) :: rest => linesFrom false other n (⟨cls, cs, spaced, n⟩ :: acc) rest

def linesOf (ns : List Nat) (items : List Item) : List SourceLine :=
  linesFrom true false 0 [] (numberItems ns items)

def PPToken.isPunctuator (t : PPToken) (cs : List Char) : Bool :=
  t.cls == .punctuator && t.chars == cs

def PPToken.isHash (t : PPToken) : Bool :=
  t.isPunctuator ['#'] || t.isPunctuator ['%', ':']

def PPToken.isHashHash (t : PPToken) : Bool :=
  t.isPunctuator ['#', '#'] || t.isPunctuator ['%', ':', '%', ':']

def PPToken.isWord (t : PPToken) (cs : List Char) : Bool :=
  t.cls == .identifier && t.chars == cs

def designatable (v : Nat) : Bool :=
  (0xA0 ≤ v || v == 0x24 || v == 0x40 || v == 0x60) && !(0xD800 ≤ v && v ≤ 0xDFFF) && v < 0x110000

def designated : List Char → List Char
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    if [a, b, c, d].all isHexDigit && designatable (hexDigitsValue [a, b, c, d]) then
      Char.ofNat (hexDigitsValue [a, b, c, d]) :: designated rest
    else '\\' :: designated ('u' :: a :: b :: c :: d :: rest)
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    if [a, b, c, d, e, f, g, h].all isHexDigit &&
        designatable (hexDigitsValue [a, b, c, d, e, f, g, h]) then
      Char.ofNat (hexDigitsValue [a, b, c, d, e, f, g, h]) :: designated rest
    else '\\' :: designated ('U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest)
  | c :: rest => c :: designated rest
  | [] => []

def PPToken.name (t : PPToken) : List Char := designated t.chars

def PPToken.isName (t : PPToken) (n : List Char) : Bool :=
  t.cls == .identifier && t.name == n

def isDirectiveLine : Line → Bool
  | t :: _ => t.isHash
  | [] => false

def directiveName? : Line → Option (List Char)
  | h :: n :: _ => if h.isHash && n.cls == .identifier then some n.chars else none
  | _ => none

def wordDefine : List Char := ['d', 'e', 'f', 'i', 'n', 'e']

def wordUndef : List Char := ['u', 'n', 'd', 'e', 'f']

def wordInclude : List Char := ['i', 'n', 'c', 'l', 'u', 'd', 'e']

def wordIf : List Char := ['i', 'f']

def wordIfdef : List Char := ['i', 'f', 'd', 'e', 'f']

def wordIfndef : List Char := ['i', 'f', 'n', 'd', 'e', 'f']

def wordElif : List Char := ['e', 'l', 'i', 'f']

def wordElse : List Char := ['e', 'l', 's', 'e']

def wordEndif : List Char := ['e', 'n', 'd', 'i', 'f']

def wordLine : List Char := ['l', 'i', 'n', 'e']

def wordError : List Char := ['e', 'r', 'r', 'o', 'r']

def wordPragma : List Char := ['p', 'r', 'a', 'g', 'm', 'a']

def wordDefined : List Char := ['d', 'e', 'f', 'i', 'n', 'e', 'd']

def wordVaArgs : List Char :=
  ['_', '_', 'V', 'A', '_', 'A', 'R', 'G', 'S', '_', '_']

def wordPragmaOperator : List Char := ['_', 'P', 'r', 'a', 'g', 'm', 'a']

def opensASection (l : Line) : Bool :=
  match directiveName? l with
  | some n => n == wordIf || n == wordIfdef || n == wordIfndef
  | none => false

def isNamed (w : List Char) (l : Line) : Bool := directiveName? l == some w

def isBare (w : List Char) : Line → Bool
  | [h, n] => h.isHash && n.isWord w
  | _ => false

end Q.Preprocessing

end

section
@[expose] public section

namespace Q.Lexical

def isIdentifierChar (c : Char) : Bool :=
  isNondigit c || isDigit c || c == '\\' || c == '$' || isExtended c

end Q.Lexical

end

section
@[expose] public section

namespace Q.Lexical

def isUcn (cs : List Char) : Bool :=
  match cs with
  | ['\\', 'u', a, b, c, d] => [a, b, c, d].all isHexDigit
  | ['\\', 'U', a, b, c, d, e, f, g, h] => [a, b, c, d, e, f, g, h].all isHexDigit
  | _ => false

theorem isUcn_iff {cs : List Char} : isUcn cs = true ↔ IsUcn cs := sorry

instance : DecidablePred IsUcn := fun _ => decidable_of_iff _ isUcn_iff

def isIdentifierNondigit (cs : List Char) : Bool :=
  (match cs with
   | [c] => isNondigit c || c == '$' || isExtended c
   | _ => false) || isUcn cs

theorem isIdentifierNondigit_iff {cs : List Char} :
    isIdentifierNondigit cs = true ↔ IsIdentifierNondigit cs := sorry

instance : DecidablePred IsIdentifierNondigit := fun _ =>
  decidable_of_iff _ isIdentifierNondigit_iff

def splits (p : List Char → Bool) (cs : List Char) : Bool :=
  match cs with
  | [] => true
  | c :: r =>
    (List.range 10).any fun i =>
      decide (i + 1 ≤ (c :: r).length) && p ((c :: r).take (i + 1)) &&
        splits p ((c :: r).drop (i + 1))
termination_by cs.length
decreasing_by simp; omega

def isIdentifierPart (u : List Char) : Bool :=
  isIdentifierNondigit u || (match u with | [d] => isDigit d | _ => false)

def isIdentifier (cs : List Char) : Bool :=
  (List.range 10).any fun i =>
    decide (i + 1 ≤ cs.length) && isIdentifierNondigit (cs.take (i + 1)) &&
      splits isIdentifierPart (cs.drop (i + 1))

theorem isIdentifier_iff (cs : List Char) : isIdentifier cs = true ↔ IsIdentifier cs := sorry

instance : DecidablePred IsIdentifier := fun _ => decidable_of_iff _ (isIdentifier_iff _)

def isPPNumberPart (u : List Char) : Bool :=
  (match u with
   | [d] => isDigit d || d == '.'
   | [e, g] => (e == 'e' || e == 'E' || e == 'p' || e == 'P') && (g == '+' || g == '-')
   | _ => false) || isIdentifierNondigit u

def isPPNumberStart (u : List Char) : Bool :=
  match u with
  | [d] => isDigit d
  | [c, d] => c == '.' && isDigit d
  | _ => false

def isPPNumber (cs : List Char) : Bool :=
  (List.range 10).any fun i =>
    decide (i + 1 ≤ cs.length) && isPPNumberStart (cs.take (i + 1)) &&
      splits isPPNumberPart (cs.drop (i + 1))

theorem isPPNumber_iff (cs : List Char) : isPPNumber cs = true ↔ IsPPNumber cs := sorry

instance : DecidablePred IsPPNumber := fun _ => decidable_of_iff _ (isPPNumber_iff _)

def isLiteralBody (q : Char) : List Char → Bool
  | [] => true
  | c :: s =>
    if c = '\\' then
      match s with
      | d :: s' => d != '\n' && isLiteralBody q s'
      | [] => false
    else c != q && c != '\n' && isLiteralBody q s

theorem isLiteralBody_iff (q : Char) : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    (isLiteralBody q cs = true ↔ IsLiteralBody q cs)
  := sorry

instance (q : Char) : DecidablePred (IsLiteralBody q) := fun cs =>
  decidable_of_iff _ (isLiteralBody_iff q cs.length cs (Nat.le_refl _))

def between? (o c : Char) : List Char → Option (List Char)
  | x :: m =>
    if x = o then
      match m.reverse with
      | y :: rb => if y = c then some rb.reverse else none
      | [] => none
    else none
  | [] => none

instance between?_decidable (o c : Char) (cs : List Char) (P : List Char → Prop)
    [DecidablePred P] : Decidable (∃ body, between? o c cs = some body ∧ P body) :=
  match h : between? o c cs with
  | some body => decidable_of_iff (P body) ⟨fun hp => ⟨body, rfl, hp⟩,
      fun ⟨b, hb, hp⟩ => by cases hb; exact hp⟩
  | none => isFalse (fun ⟨_, hb, _⟩ => by cases hb)

theorem isCharacterConstant_iff (r : LexicalReading) (cs : List Char) :
    IsCharacterConstant r cs ↔ ∃ p ∈ characterPrefixes r, cs.take p.length = p ∧
      ∃ body, between? '\'' '\'' (cs.drop p.length) = some body ∧
        IsLiteralBody '\'' body ∧ body ≠ [] := sorry

instance (r : LexicalReading) : DecidablePred (IsCharacterConstant r) := fun cs =>
  decidable_of_iff _ (isCharacterConstant_iff r cs).symm

def rawCandidate (x : List Char) (k : Nat) : List Char × List Char :=
  ((x.drop 2).take k, (x.drop (3 + k)).take (x.length - 5 - 2 * k))

def RawWith (x d body : List Char) : Prop :=
  x = 'R' :: '"' :: d ++ '(' :: body ++ ')' :: d ++ ['"'] ∧ d.length ≤ 16 ∧
    d.all isRawDelimiterChar = true ∧ ¬ (')' :: d ++ ['"']) <:+: body ++ ')' :: d

instance (x d body : List Char) : Decidable (RawWith x d body) := by
  unfold RawWith; infer_instance

theorem isStringLiteral_iff (r : LexicalReading) (cs : List Char) :
    IsStringLiteral r cs ↔ ∃ p ∈ stringPrefixes r, cs.take p.length = p ∧
      ((∃ body, between? '"' '"' (cs.drop p.length) = some body ∧ IsLiteralBody '"' body) ∨
        (r.rawStrings = true ∧ ∃ k, k < 17 ∧
          RawWith (cs.drop p.length) (rawCandidate (cs.drop p.length) k).1
            (rawCandidate (cs.drop p.length) k).2)) := sorry

instance (r : LexicalReading) : DecidablePred (IsStringLiteral r) := fun cs =>
  decidable_of_iff _ (isStringLiteral_iff r cs).symm

theorem isHeaderName_iff (cs : List Char) : IsHeaderName cs ↔
    (∃ body, between? '<' '>' cs = some body ∧ (∀ c ∈ body, c ≠ '\n' ∧ c ≠ '>') ∧ body ≠ []) ∨
      (∃ body, between? '"' '"' cs = some body ∧ (∀ c ∈ body, c ≠ '\n' ∧ c ≠ '"') ∧
        body ≠ []) := sorry

instance : DecidablePred IsHeaderName := fun cs =>
  decidable_of_iff _ (isHeaderName_iff cs).symm

instance (cs : List Char) : Decidable (∃ c, cs = [c] ∧ isWhiteSpace c = false ∧
    ¬ IsIdentifier [c] ∧ ¬ IsPPNumber [c] ∧ [c] ∉ punctuators) :=
  match cs with
  | [c] => decidable_of_iff (isWhiteSpace c = false ∧ ¬ IsIdentifier [c] ∧ ¬ IsPPNumber [c] ∧
      [c] ∉ punctuators) ⟨fun h => ⟨c, rfl, h⟩, fun ⟨c', h1, h2⟩ => by cases h1; exact h2⟩
  | [] => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | _ :: _ :: _ => isFalse (fun ⟨_, h, _⟩ => by simp at h)

instance (r : LexicalReading) (hn : Bool) (cls : TokenClass) (cs : List Char) :
    Decidable (IsPPTokenOf r hn cls cs) :=
  match cls with
  | .headerName => inferInstanceAs (Decidable (hn = true ∧ IsHeaderName cs))
  | .identifier => inferInstanceAs (Decidable (IsIdentifier cs))
  | .ppNumber => inferInstanceAs (Decidable (IsPPNumber cs))
  | .characterConstant => inferInstanceAs (Decidable (IsCharacterConstant r cs))
  | .stringLiteral =>
    inferInstanceAs (Decidable (IsStringLiteral r cs ∧ ¬ (hn = true ∧ IsHeaderName cs)))
  | .punctuator => inferInstanceAs (Decidable (cs ∈ punctuators))
  | .other => inferInstanceAs (Decidable (∃ c, cs = [c] ∧ isWhiteSpace c = false ∧
      ¬ IsIdentifier [c] ∧ ¬ IsPPNumber [c] ∧ [c] ∉ punctuators))

def tokenClasses : List TokenClass :=
  [.headerName, .identifier, .ppNumber, .characterConstant, .stringLiteral, .punctuator, .other]

def classOf? (r : LexicalReading) (hn : Bool) (t : List Char) : Option TokenClass :=
  tokenClasses.find? fun cls => decide (IsPPTokenOf r hn cls t)

def longestUpTo (r : LexicalReading) (hn : Bool) (cs : List Char) : Nat → Option (TokenClass × Nat)
  | 0 => none
  | n + 1 =>
    match classOf? r hn (cs.take (n + 1)) with
    | some cls => some (cls, n + 1)
    | none => longestUpTo r hn cs n

def lexItems (r : LexicalReading) : Nat → LineState → List Char → Option (List Item)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, s, c :: rest =>
    if c = '\n' then (lexItems r f .lineStart rest).map (.space '\n' :: ·)
    else if isBlank c = true then
      (lexItems r f (s.afterBlank .preprocessed rest) rest).map (.space c :: ·)
    else if s = .lineStart ∧ c = '#' then
      (lexItems r f .lineStart (rest.dropWhile (· != '\n'))).map
        (.directive ('#' :: rest.takeWhile (· != '\n')) :: ·)
    else
      match longestUpTo r false (c :: rest) (c :: rest).length with
      | some (cls, m) =>
        (lexItems r f (s.afterTok .preprocessed cls ((c :: rest).take m))
          ((c :: rest).drop m)).map (.token cls ((c :: rest).take m) :: ·)
      | none => none

def decompose (r : LexicalReading) (s : LineState) (cs : List Char) : Option (List Item) :=
  lexItems r (cs.length + 1) s cs

theorem lexes_iff_decompose {r : LexicalReading} {s : LineState} {cs : List Char}
    {items : List Item} : Lexes r .preprocessed s cs items ↔ decompose r s cs = some items := sorry

instance (r : LexicalReading) (s : LineState) (cs : List Char) (items : List Item) :
    Decidable (Lexes r .preprocessed s cs items) :=
  decidable_of_iff _ lexes_iff_decompose.symm

end Q.Lexical

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

structure Time where

  year : Nat

  month : Nat

  day : Nat

  hour : Nat

  minute : Nat

  second : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Macro where

  | objectLike (replacement : List PPToken)

  | functionLike (parameters : List (List Char)) (variadic : Bool) (replacement : List PPToken)
  deriving DecidableEq, Repr

abbrev Table := List (List Char × Macro)

def Table.erase (t : Table) (n : List Char) : Table := t.filter (fun e => e.1 != n)

def stored : List PPToken → List PPToken
  | t :: rest => { t with spaced := false, line := 0 } :: rest.map ({ · with line := 0 })
  | [] => []

def theParameters? : List PPToken → Option (List (List Char) × Bool × List PPToken)
  | t :: rest =>
    if t.isPunctuator [')'] then some ([], false, rest)
    else if t.isPunctuator ['.', '.', '.'] then
      match rest with
      | r :: rest' => if r.isPunctuator [')'] then some ([], true, rest') else none
      | [] => none
    else theParameterList? (t :: rest)
  | [] => none
where

  theParameterList? : List PPToken → Option (List (List Char) × Bool × List PPToken)
    | p :: s :: rest =>
      if p.cls == .identifier then
        if s.isPunctuator [')'] then some ([p.chars], false, rest)
        else if s.isPunctuator [','] then
          match rest with
          | e :: r :: rest' =>
            if e.isPunctuator ['.', '.', '.'] then
              if r.isPunctuator [')'] then some ([p.chars], true, rest') else none
            else
              (theParameterList? (e :: r :: rest')).map fun (ps, v, after) =>
                (p.chars :: ps, v, after)
          | rest' => (theParameterList? rest').map fun (ps, v, after) => (p.chars :: ps, v, after)
        else none
      else none
    | _ => none

def pastesAtAnEnd (repl : List PPToken) : Bool :=
  (repl.head?.map PPToken.isHashHash).getD false ||
    (repl.getLast?.map PPToken.isHashHash).getD false

def stringisesParameters (ps : List (List Char)) : List PPToken → Bool
  | t :: rest =>
    if t.isHash then
      match rest with
      | p :: _ => p.cls == .identifier && ps.contains p.name && stringisesParameters ps rest
      | [] => false
    else stringisesParameters ps rest
  | [] => true

def holdsVaArgs (ts : List PPToken) : Bool := ts.any (·.isWord wordVaArgs)

def repeatedName? : List (List Char) → Option (List Char)
  | p :: ps => if ps.contains p then some p else repeatedName? ps
  | [] => none

def parameterNames (ps : List (List Char)) (variadic : Bool) : List (List Char) :=
  (if variadic then ps ++ [wordVaArgs] else ps).map designated

def theDefinition : List PPToken → Except Verdict (List Char × Macro)
  | n :: rest =>
    if n.cls != .identifier then .error (.undefined .nonDirective)
    else if n.chars == wordDefined then .error (.undefined (.predefinedName n.chars))
    else if n.chars == wordVaArgs then .error (.rejected .variableArgumentsName)
    else
      match rest with
      | l :: after =>
        if l.isPunctuator ['('] && !l.spaced then
          match theParameters? after with
          | none => .error (.undefined .nonDirective)
          | some (ps, variadic, repl) =>
            match repeatedName? (ps.map designated) with
            | some p => .error (.rejected (.repeatedParameter p))
            | none =>
              if ps.contains wordVaArgs || (!variadic && holdsVaArgs repl) then
                .error (.rejected .variableArgumentsName)
              else if pastesAtAnEnd repl then .error (.rejected .pastingAtAnEnd)
              else if !stringisesParameters (parameterNames ps variadic) repl then
                .error (.rejected .stringisingNoParameter)
              else .ok (n.name, .functionLike ps variadic (stored repl))
        else if !l.spaced then .error (.rejected (.noWhiteSpaceAfterTheName n.chars))
        else if holdsVaArgs rest then .error (.rejected .variableArgumentsName)
        else if pastesAtAnEnd rest then .error (.rejected .pastingAtAnEnd)
        else .ok (n.name, .objectLike (stored rest))
      | [] => .ok (n.name, .objectLike [])
  | [] => .error (.undefined .nonDirective)

def theUndefinition : List PPToken → Except Verdict (List Char)
  | [n] =>
    if n.cls != .identifier then .error (.undefined .nonDirective)
    else if n.chars == wordDefined then .error (.undefined (.predefinedName n.chars))
    else .ok n.name
  | _ => .error (.undefined .nonDirective)

structure Tok where

  token : PPToken

  painted : Bool

  spans : Bool
  deriving DecidableEq, Repr

inductive Elem where

  | tok (t : Tok)

  | leave (name : List Char)
  deriving DecidableEq, Repr

def fresh (t : PPToken) : Tok := ⟨t, false, false⟩

structure MacroContext where

  table : Table

  builtins : List (List Char)

  lexical : LexicalReading

  file : List Char

  delta : Int

  time : Time

def wordFile : List Char := ['_', '_', 'F', 'I', 'L', 'E', '_', '_']

def wordLineMacro : List Char := ['_', '_', 'L', 'I', 'N', 'E', '_', '_']

def wordDate : List Char := ['_', '_', 'D', 'A', 'T', 'E', '_', '_']

def wordTime : List Char := ['_', '_', 'T', 'I', 'M', 'E', '_', '_']

def decimalDigits (n : Nat) : List Char := (Nat.toDigits 10 n)

def twoDigits (n : Nat) : List Char := if n < 10 then '0' :: decimalDigits n else decimalDigits n

def monthNames : List (List Char) :=
  [['J', 'a', 'n'], ['F', 'e', 'b'], ['M', 'a', 'r'], ['A', 'p', 'r'], ['M', 'a', 'y'],
    ['J', 'u', 'n'], ['J', 'u', 'l'], ['A', 'u', 'g'], ['S', 'e', 'p'], ['O', 'c', 't'],
    ['N', 'o', 'v'], ['D', 'e', 'c']]

def quoted (cs : List Char) : List Char :=
  '"' :: cs.flatMap (fun c => if c = '"' || c = '\\' then ['\\', c] else [c]) ++ ['"']

def dateLiteral (t : Time) : List Char :=
  quoted ((monthNames.getD (t.month - 1) []) ++ ' ' ::
    (if t.day < 10 then ' ' :: decimalDigits t.day else decimalDigits t.day) ++
      ' ' :: decimalDigits t.year)

def timeLiteral (t : Time) : List Char :=
  quoted (twoDigits t.hour ++ ':' :: twoDigits t.minute ++ ':' :: twoDigits t.second)

def builtinTokens (ctx : MacroContext) (x : Tok) : Except Verdict (List PPToken) :=
  let make (cls : TokenClass) (cs : List Char) : PPToken :=
    { cls, chars := cs, spaced := x.token.spaced, line := x.token.line }
  if x.token.chars == wordFile then .ok [make .stringLiteral (quoted ctx.file)]
  else if x.token.chars == wordLineMacro then
    .ok [make .ppNumber (decimalDigits ((x.token.line : Int) + ctx.delta).toNat)]
  else if x.token.chars == wordDate then .ok [make .stringLiteral (dateLiteral ctx.time)]
  else if x.token.chars == wordTime then .ok [make .stringLiteral (timeLiteral ctx.time)]
  else .error (.unread (.implementationName x.token.chars))

def nextToken : List Elem → Option (List (List Char) × Tok × List Elem)
  | [] => none
  | .leave n :: rest => (nextToken rest).map fun (ps, t, r) => (n :: ps, t, r)
  | .tok t :: rest => some ([], t, rest)

def Tok.paintedIn (live : List (List Char)) (x : Tok) : Tok :=
  if x.token.cls == .identifier && live.contains x.token.name then { x with painted := true }
  else x

def collectFrom (live : List (List Char)) (depth : Nat) (acc : List Tok)
    (passed : List (List Char)) : List Elem → Option (List Tok × List (List Char) × Tok × List Elem)
  | [] => none
  | .leave n :: rest => collectFrom (live.erase n) depth acc (passed ++ [n]) rest
  | .tok x :: rest =>
    if x.token.isPunctuator [')'] then
      match depth with
      | 0 => some (acc.reverse, passed, x, rest)
      | d + 1 => collectFrom live d (x :: acc) passed rest
    else if x.token.isPunctuator ['('] then collectFrom live (depth + 1) (x :: acc) passed rest
    else collectFrom live depth (x.paintedIn live :: acc) passed rest

def splitArguments (depth : Nat) (cur : List Tok) : List Tok → List (List Tok)
  | [] => [cur.reverse]
  | x :: rest =>
    if x.token.isPunctuator [','] && depth == 0 then cur.reverse :: splitArguments 0 [] rest
    else if x.token.isPunctuator ['('] then splitArguments (depth + 1) (x :: cur) rest
    else if x.token.isPunctuator [')'] then splitArguments (depth - 1) (x :: cur) rest
    else splitArguments depth (x :: cur) rest

def afterCommas (k depth : Nat) : List Tok → List Tok
  | [] => []
  | x :: rest =>
    match k with
    | 0 => x :: rest
    | k' + 1 =>
      if x.token.isPunctuator [','] && depth == 0 then afterCommas k' 0 rest
      else if x.token.isPunctuator ['('] then afterCommas (k' + 1) (depth + 1) rest
      else if x.token.isPunctuator [')'] then afterCommas (k' + 1) (depth - 1) rest
      else afterCommas (k' + 1) depth rest

def theArgumentsFor (ps : List (List Char)) (variadic : Bool) (inner : List Tok) :
    Option (List (List Tok)) :=
  let pieces := splitArguments 0 [] inner
  if variadic then
    if ps.length < pieces.length then some
        (pieces.take ps.length ++ [afterCommas ps.length 0 inner])
    else none
  else
    match ps with
    | [] => if inner.isEmpty then some [] else none
    | _ => if pieces.length == ps.length then some pieces else none

structure Prepared where

  passed : List (List Char)

  arguments : List (List Tok)

  after : List Elem

  spans : Bool

def Tok.within (x : Tok) (sp : Bool) (t : Tok) : Tok :=
  { t with token := { t.token with line := x.token.line }, spans := t.spans || sp }

def setFirstSpace (b : Bool) : List Tok → List Tok
  | t :: ts => { t with token := { t.token with spaced := b } } :: ts
  | [] => []

def prepareInvocation (directiveFollows : Bool) (active : List (List Char)) (x : Tok)
    (ps : List (List Char)) (variadic : Bool) (passed : List (List Char)) (rest : List Elem) :
    Except Verdict Prepared :=
  match collectFrom (passed.foldl List.erase active) 0 [] [] rest with
  | none =>
    .error (if directiveFollows then .undefined .directiveInArguments
      else .rejected (.unterminatedInvocation x.token.chars))
  | some (inner, passed', close, after) =>
    let sp := (close :: inner).any (·.token.line != x.token.line)
    match theArgumentsFor ps variadic (inner.map (Tok.within x sp)) with
    | none => .error (.rejected (.argumentCount x.token.chars))
    | some args => .ok ⟨passed ++ passed', args.map (setFirstSpace false), after, sp⟩

inductive Seg where

  | ops (ts : List Tok)

  | str (t : Tok)

  | paste
  deriving DecidableEq, Repr

def Seg.tokens : Seg → List Tok
  | .ops ts => ts
  | .str t => [t]
  | .paste => []

def spellingInAString (t : PPToken) : List Char :=
  if t.cls == .characterConstant || t.cls == .stringLiteral then
    t.chars.flatMap fun c => if c = '"' || c = '\\' then ['\\', c] else [c]
  else t.chars

def stringisedBody : List Tok → List Char
  | [] => []
  | t :: ts =>
    spellingInAString t.token ++
      ts.flatMap fun u => (if u.token.spaced then [' '] else []) ++ spellingInAString u.token

def writesAUcn : List Char → Bool
  | '\\' :: c :: rest => c == 'u' || c == 'U' || writesAUcn rest
  | _ :: rest => writesAUcn rest
  | [] => false

def simpleEscapes : List Char := ['\'', '"', '?', '\\', 'a', 'b', 'f', 'n', 'r', 't', 'v']

def escapesAreValid : List Char → Bool
  | '\\' :: c :: rest =>
    if simpleEscapes.contains c || (48 ≤ c.toNat && c.toNat ≤ 55) then
      escapesAreValid rest
    else if c == 'x' then
      match rest with
      | d :: rest' => isHexDigit d && escapesAreValid rest'
      | [] => false
    else if c == 'u' || c == 'U' then escapesAreValid rest
    else false
  | ['\\'] => false
  | _ :: rest => escapesAreValid rest
  | [] => true

def stringise (r : LexicalReading) (spaced : Bool) (arg : List Tok) :
    Except Verdict Tok :=
  if arg.any fun t => (t.token.cls == .characterConstant || t.token.cls == .stringLiteral) &&
      writesAUcn t.token.chars then
    .error (.unread .stringisedUniversalCharacterName)
  else
    let body := stringisedBody arg
    let cs := '"' :: body ++ ['"']
    if classOf? r false cs == some .stringLiteral && escapesAreValid body then
      .ok (fresh { cls := .stringLiteral, chars := cs, spaced })
    else .error (.undefined .stringisingNoLiteral)

def expandsParameter (p : List Char) : Bool → List PPToken → Bool
  | prev, t :: rest =>
    (t.isName p && !prev && !((rest.head?.map PPToken.isHashHash).getD false)) ||
      expandsParameter p (t.isHash || t.isHashHash) rest
  | _, [] => false

def endMark (b : Bool) : Tok := ⟨{ cls := .other, chars := [], spaced := b }, false, false⟩

def splitMark (ts : List Tok) : List Tok × Bool :=
  match ts.getLast? with
  | some t => if t.token.chars.isEmpty then (ts.dropLast, t.token.spaced) else (ts, false)
  | none => (ts, false)

def orFirstSpace (b : Bool) : List Tok → List Tok
  | t :: ts => { t with token := { t.token with spaced := t.token.spaced || b } } :: ts
  | [] => []

def theSegmentsFrom (r : LexicalReading) (fn : Bool) (names : List (List Char))
    (args outs : List (List Tok)) : Bool → Bool → List PPToken → Except Verdict (List Seg)
  | _, pend, [] => .ok (if pend then [.ops [endMark true]] else [])
  | prev, pend, t :: rest =>
    let space := if prev then pend else t.spaced || pend
    if t.isHashHash && !prev then
      (theSegmentsFrom r fn names args outs true pend rest).map (.paste :: ·)
    else if fn && t.isHash then
      match rest with
      | p :: rest' =>
        match names.idxOf? p.name with
        | some i =>
          if p.cls == .identifier then
            match stringise r space (args.getD i []) with
            | .ok s => (theSegmentsFrom r fn names args outs false false rest').map (.str s :: ·)
            | .error v => .error v
          else .error (.rejected .stringisingNoParameter)
        | none => .error (.rejected .stringisingNoParameter)
      | [] => .error (.rejected .stringisingNoParameter)
    else
      let next (pend' : Bool) := (theSegmentsFrom r fn names args outs false pend' rest).map
      let substituted (a : List Tok) : Except Verdict (List Seg) :=
        if (splitMark a).1.isEmpty then next (space || (splitMark a).2) (.ops [] :: ·)
        else
          next (splitMark a).2 (.ops (if prev then setFirstSpace pend (splitMark a).1
            else orFirstSpace space (splitMark a).1) :: ·)
      if t.cls == .identifier then
        match names.idxOf? t.name with
        | some i =>
          if prev || (rest.head?.map PPToken.isHashHash).getD false then
            substituted (args.getD i [])
          else substituted (outs.getD i [])
        | none => next false (.ops [fresh { t with spaced := space }] :: ·)
      else next false (.ops [fresh { t with spaced := space }] :: ·)

def theSegments (r : LexicalReading) (fn : Bool) (names : List (List Char))
    (args outs : List (List Tok)) (repl : List PPToken) : Except Verdict (List Seg) :=
  theSegmentsFrom r fn names args outs false false repl

def glue (r : LexicalReading) (a b : List Tok) : Except Verdict (List Tok) :=
  match a.reverse, b with
  | [], _ => .ok b
  | _, [] => .ok a
  | x :: ra, y :: b' =>
    match classOf? r false (x.token.chars ++ y.token.chars) with
    | some cls =>
      .ok (ra.reverse ++
        ⟨{ x.token with cls, chars := x.token.chars ++ y.token.chars }, false, x.spans⟩ :: b')
    | none => .error (.undefined .pastingNoToken)

def Seg.isOperand : Seg → Bool
  | .paste => false
  | _ => true

def stringisesAnOperand : List Seg → Bool
  | .str _ :: .paste :: _ => true
  | .paste :: .str _ :: _ => true
  | _ :: rest => stringisesAnOperand rest
  | [] => false

def retag (x : Tok) (sp : Bool) : List Tok → List Tok
  | [] => []
  | t :: ts =>
    let tag (u : Tok) : Tok :=
      { u with token := { u.token with line := x.token.line }, spans := u.spans || x.spans || sp }
    { tag t with token := { (tag t).token with spaced := x.token.spaced || t.token.spaced } } ::
      ts.map tag

def spaceNext : List Elem → List Elem
  | .tok t :: rest => .tok { t with token := { t.token with spaced := true } } :: rest
  | .leave n :: rest => .leave n :: spaceNext rest
  | [] => []

def replacedBy (x : Tok) (sp : Bool) (ts : List Tok) (rest : List Elem) : List Elem :=
  (retag x sp (splitMark ts).1).map .tok ++ .leave x.token.name ::
    (if ((splitMark ts).1.isEmpty && x.token.spaced) || (splitMark ts).2 then spaceNext rest
      else rest)

def destringise (cs : List Char) : Option (List Char) :=
  let body? : Option (List Char) :=
    match cs with
    | '"' :: rest => some rest
    | 'L' :: '"' :: rest => some rest
    | _ => none
  match body? with
  | none => none
  | some rest =>
    match rest.reverse with
    | '"' :: rbody => some (go rbody.reverse)
    | _ => none
where

  go : List Char → List Char
    | '\\' :: c :: rest => if c = '"' || c = '\\' then c :: go rest else '\\' :: go (c :: rest)
    | c :: rest => c :: go rest
    | [] => []

inductive OutItem where

  | token (t : PPToken)

  | pragma (tokens : List PPToken)
  deriving DecidableEq, Repr

def wordStdc : List Char := ['S', 'T', 'D', 'C']

def standardPragmas : List (List Char) :=
  [['F', 'P', '_', 'C', 'O', 'N', 'T', 'R', 'A', 'C', 'T'],
    ['F', 'E', 'N', 'V', '_', 'A', 'C', 'C', 'E', 'S', 'S'],
    ['C', 'X', '_', 'L', 'I', 'M', 'I', 'T', 'E', 'D', '_', 'R', 'A', 'N', 'G', 'E']]

def onOffSwitches : List (List Char) :=
  [['O', 'N'], ['O', 'F', 'F'], ['D', 'E', 'F', 'A', 'U', 'L', 'T']]

def wordGcc : List Char := ['G', 'C', 'C']

def gccPreprocessorPragmas : List (List Char) :=
  [['o', 'n', 'c', 'e'], ['p', 'u', 's', 'h', '_', 'm', 'a', 'c', 'r', 'o'],
    ['p', 'o', 'p', '_', 'm', 'a', 'c', 'r', 'o'], ['m', 'e', 's', 's', 'a', 'g', 'e'],
    ['r', 'e', 'd', 'e', 'f', 'i', 'n', 'e', '_', 'e', 'x', 't', 'n', 'a', 'm', 'e']]

def gccPreprocessorPragmasOfGcc : List (List Char) :=
  [['p', 'o', 'i', 's', 'o', 'n'],
    ['s', 'y', 's', 't', 'e', 'm', '_', 'h', 'e', 'a', 'd', 'e', 'r'],
    ['d', 'e', 'p', 'e', 'n', 'd', 'e', 'n', 'c', 'y'], ['w', 'a', 'r', 'n', 'i', 'n', 'g'],
    ['e', 'r', 'r', 'o', 'r']]

def gccPreprocessorPragma : List PPToken → Bool
  | s :: rest =>
    s.cls == .identifier &&
      (gccPreprocessorPragmas.contains s.chars ||
        (s.chars == wordGcc &&
          match rest with
          | n :: _ => n.cls == .identifier && gccPreprocessorPragmasOfGcc.contains n.chars
          | [] => false))
  | [] => false

def thePragma (ts : List PPToken) : Except Verdict OutItem :=
  if gccPreprocessorPragma ts then .error (.unread .preprocessorPragma)
  else
    match ts with
    | s :: rest =>
      if s.isWord wordStdc then
        match rest with
        | [n, o] =>
          if n.cls == .identifier && standardPragmas.contains n.chars && o.cls == .identifier &&
              onOffSwitches.contains o.chars then .ok (.pragma ts)
          else .error (.undefined .standardPragmaForm)
        | _ => .error (.undefined .standardPragmaForm)
      else .ok (.pragma ts)
    | [] => .ok (.pragma ts)

def theTokensOfItems : List Item → List PPToken
  | .token cls cs :: rest => { cls, chars := cs, spaced := false } :: theTokensOfItems rest
  | _ :: rest => theTokensOfItems rest
  | [] => []

end Q.Preprocessing

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

def theIfdefName : List PPToken → Except Verdict (List Char)
  | [n] => if n.cls == .identifier then .ok n.name else .error (.undefined .nonDirective)
  | _ => .error (.undefined .nonDirective)

def MacroContext.defines (ctx : MacroContext) (n : List Char) : Bool :=
  (ctx.table.lookup n).isSome || ctx.builtins.contains n

def truthToken (b : Bool) (t : PPToken) : PPToken :=
  { cls := .ppNumber, chars := if b then ['1'] else ['0'], spaced := t.spaced, line := t.line }

def replaceDefined (ctx : MacroContext) : List PPToken → Except Verdict (List PPToken)
  | [] => .ok []
  | t :: rest =>
    if t.isWord wordDefined then
      match rest with
      | n :: rest' =>
        if n.cls == .identifier then
          (replaceDefined ctx rest').map (truthToken (ctx.defines n.name) t :: ·)
        else if n.isPunctuator ['('] then
          match rest' with
          | m :: c :: rest'' =>
            if m.cls == .identifier && c.isPunctuator [')'] then
              (replaceDefined ctx rest'').map (truthToken (ctx.defines m.name) t :: ·)
            else .error (.undefined .definedForm)
          | _ => .error (.undefined .definedForm)
        else .error (.undefined .definedForm)
      | [] => .error (.undefined .definedForm)
    else (replaceDefined ctx rest).map (t :: ·)

def zeroIdentifier (t : PPToken) : PPToken :=
  if t.cls == .identifier then { t with cls := .ppNumber, chars := ['0'] } else t

def digitsIn (base : Nat) : List Char → Option Nat :=
  List.foldl (fun acc d => acc.bind fun v =>
    let k :=
      if isDigit d then d.toNat - 48
      else if 97 ≤ d.toNat && d.toNat ≤ 102 then d.toNat - 87
      else if 65 ≤ d.toNat && d.toNat ≤ 70 then d.toNat - 55
      else 16
    if k < base then some (base * v + k) else none) (some 0)

def integerSuffixes : List (List Char × Bool) :=
  [([], false), (['u'], true), (['U'], true), (['l'], false), (['L'], false),
    (['l', 'l'], false), (['L', 'L'], false), (['u', 'l'], true), (['u', 'L'], true),
    (['U', 'l'], true), (['U', 'L'], true), (['u', 'l', 'l'], true), (['u', 'L', 'L'], true),
    (['U', 'l', 'l'], true), (['U', 'L', 'L'], true), (['l', 'u'], true), (['l', 'U'], true),
    (['L', 'u'], true), (['L', 'U'], true), (['l', 'l', 'u'], true), (['l', 'l', 'U'], true),
    (['L', 'L', 'u'], true), (['L', 'L', 'U'], true)]

def splitSuffix (cs : List Char) : List Char × Option Bool :=
  let n3 := cs.length - 3
  let n2 := cs.length - 2
  let n1 := cs.length - 1
  let tryAt (n : Nat) : Option (List Char × Bool) :=
    if n ≤ cs.length then (integerSuffixes.lookup (cs.drop n)).map (cs.take n, ·) else none
  match (if cs.length ≥ 3 then tryAt n3 else none) with
  | some (d, u) => (d, some u)
  | none =>
    match (if cs.length ≥ 2 then tryAt n2 else none) with
    | some (d, u) => (d, some u)
    | none =>
      match (if cs.length ≥ 1 then tryAt n1 else none) with
      | some (d, u) => (d, some u)
      | none => (cs, some false)

def theIntegerConstant? (cs : List Char) : Option (Nat × Bool × Bool) :=
  match splitSuffix cs with
  | (_, none) => none
  | (ds, some u) =>
    match ds with
    | '0' :: x :: hex =>
      if x == 'x' || x == 'X' then
        if hex.isEmpty then none else (digitsIn 16 hex).map (·, false, u)
      else (digitsIn 8 (x :: hex)).map (·, false, u)
    | ['0'] => some (0, false, u)
    | d :: rest =>
      if 49 ≤ d.toNat && d.toNat ≤ 57 then (digitsIn 10 (d :: rest)).map (·, true, u) else none
    | [] => none

structure Value where

  value : Int

  unsigned : Bool
  deriving DecidableEq, Repr

def inSignedRange (w : Nat) (v : Int) : Bool := -(2 ^ (w - 1) : Int) ≤ v && v < (2 ^ (w - 1) : Int)

def theConstantValue (w : Nat) (cs : List Char) : Except Verdict Value :=
  match theIntegerConstant? cs with
  | none => .error (.rejected .conditionNotAnIntegerConstantExpression)
  | some (v, decimal, u) =>
    if !u && v < 2 ^ (w - 1) then .ok ⟨v, false⟩
    else if (u || !decimal) && v < 2 ^ w then .ok ⟨v, true⟩
    else .error (.rejected .conditionConstantOutOfRange)

def escapeValues : List (Char × Nat) :=
  [('\'', 39), ('"', 34), ('?', 63), ('\\', 92), ('a', 7), ('b', 8), ('f', 12), ('n', 10),
    ('r', 13), ('t', 9), ('v', 11)]

def theCharacterValue? (cs : List Char) : Option Nat :=
  match cs with
  | ['\'', c, '\''] =>
    if 32 ≤ c.toNat && c.toNat ≤ 126 && c != '\'' && c != '\\' then some c.toNat else none
  | '\'' :: '\\' :: rest =>
    match rest.reverse with
    | '\'' :: rbody =>
      let body := rbody.reverse
      match body with
      | [c] =>
        match escapeValues.lookup c with
        | some v => some v
        | none => if 48 ≤ c.toNat && c.toNat ≤ 55 then some (c.toNat - 48) else none
      | 'x' :: hex =>
        match (if hex.isEmpty then none else digitsIn 16 hex) with
        | some v => if v < 128 then some v else none
        | none => none
      | _ =>
        if body.length ≤ 3 && !body.isEmpty then
          match digitsIn 8 body with
          | some v => if v < 128 then some v else none
          | none => none
        else none
    | _ => none
  | _ => none

inductive CondExpr where

  | constant (t : PPToken)

  | unary (op : List Char) (e : CondExpr)

  | binary (op : List Char) (a b : CondExpr)

  | conditional (c a b : CondExpr)

  | comma (a b : CondExpr)
  deriving Repr

def binaryPrecedence (t : PPToken) : Option Nat :=
  if t.cls != .punctuator then none
  else
    match t.chars with
    | ['|', '|'] => some 1
    | ['&', '&'] => some 2
    | ['|'] => some 3
    | ['^'] => some 4
    | ['&'] => some 5
    | ['=', '='] | ['!', '='] => some 6
    | ['<'] | ['>'] | ['<', '='] | ['>', '='] => some 7
    | ['<', '<'] | ['>', '>'] => some 8
    | ['+'] | ['-'] => some 9
    | ['*'] | ['/'] | ['%'] => some 10
    | _ => none

def isUnaryOperator (t : PPToken) : Bool :=
  t.cls == .punctuator && (t.chars == ['+'] || t.chars == ['-'] || t.chars == ['~'] ||
    t.chars == ['!'])

mutual

def parseExpression : Nat → List PPToken → Option (CondExpr × List PPToken)
  | 0, _ => none
  | n + 1, ts =>
    match parseConditional n ts with
    | some (e, c :: rest) =>
      if c.isPunctuator [','] then
        (parseExpression n rest).map fun (e', rest') => (.comma e e', rest')
      else some (e, c :: rest)
    | r => r

def parseConditional : Nat → List PPToken → Option (CondExpr × List PPToken)
  | 0, _ => none
  | n + 1, ts =>
    match parseBinary n 1 ts with
    | some (c, q :: rest) =>
      if q.isPunctuator ['?'] then
        match parseExpression n rest with
        | some (a, k :: rest') =>
          if k.isPunctuator [':'] then
            (parseConditional n rest').map fun (b, rest'') => (.conditional c a b, rest'')
          else none
        | _ => none
      else some (c, q :: rest)
    | r => r

def parseBinary : Nat → Nat → List PPToken → Option (CondExpr × List PPToken)
  | 0, _, _ => none
  | n + 1, p, ts =>
    if p > 10 then parseUnary n ts
    else
      match parseBinary n (p + 1) ts with
      | some (a, rest) => parseBinaryRest n p a rest
      | none => none

def parseBinaryRest : Nat → Nat → CondExpr → List PPToken → Option (CondExpr × List PPToken)
  | 0, _, _, _ => none
  | n + 1, p, a, op :: rest =>
    if binaryPrecedence op == some p then
      match parseBinary n (p + 1) rest with
      | some (b, rest') => parseBinaryRest n p (.binary op.chars a b) rest'
      | none => none
    else some (a, op :: rest)
  | _ + 1, _, a, [] => some (a, [])

def parseUnary : Nat → List PPToken → Option (CondExpr × List PPToken)
  | 0, _ => none
  | n + 1, t :: rest =>
    if isUnaryOperator t then (parseUnary n rest).map fun (e, rest') => (.unary t.chars e, rest')
    else if t.isPunctuator ['('] then
      match parseExpression n rest with
      | some (e, c :: rest') => if c.isPunctuator [')'] then some (e, rest') else none
      | _ => none
    else some (.constant t, rest)
  | _ + 1, [] => none

end

def parseCondition (fuel : Nat) (ts : List PPToken) : Option CondExpr :=
  match parseConditional fuel ts with
  | some (e, []) => some e
  | _ => none

def Value.of (w : Nat) (unsigned : Bool) (v : Int) : Value :=
  if unsigned then ⟨v % (2 ^ w : Int), true⟩ else ⟨v, false⟩

def signedResult (w : Nat) (v : Int) : Except Verdict Value :=
  if inSignedRange w v then .ok ⟨v, false⟩ else .error (.rejected .conditionOutOfRange)

def arithmetic (w : Nat) (f : Int → Int → Int) (a b : Value) : Except Verdict Value :=
  if a.unsigned || b.unsigned then .ok (Value.of w true (f (Value.of w true a.value).value
    (Value.of w true b.value).value))
  else signedResult w (f a.value b.value)

def truth (b : Bool) : Value := ⟨if b then 1 else 0, false⟩

def converted (w : Nat) (a b : Value) : Int × Int :=
  if a.unsigned || b.unsigned then
    ((Value.of w true a.value).value, (Value.of w true b.value).value)
  else (a.value, b.value)

def CondExpr.unsigned (w : Nat) : CondExpr → Bool
  | .constant t =>
    match theConstantValue w t.chars with
    | .ok v => v.unsigned
    | .error _ => false
  | .unary op e => if op == ['!'] then false else e.unsigned w
  | .binary op a b =>
    if op == ['<', '<'] || op == ['>', '>'] then a.unsigned w
    else if op == ['&', '&'] || op == ['|', '|'] || op == ['<'] || op == ['>'] ||
        op == ['<', '='] || op == ['>', '='] || op == ['=', '='] || op == ['!', '='] then false
    else a.unsigned w || b.unsigned w
  | .conditional _ a b => a.unsigned w || b.unsigned w
  | .comma _ b => b.unsigned w

def bitsOf (w : Nat) (v : Int) : Nat := (v % (2 ^ w : Int)).toNat

def ofBits (w : Nat) (unsigned : Bool) (n : Nat) : Value :=
  if unsigned || n < 2 ^ (w - 1) then ⟨n, unsigned⟩ else ⟨(n : Int) - 2 ^ w, false⟩

def bitwise (w : Nat) (f : Nat → Nat → Nat) (a b : Value) : Value :=
  let (x, y) := converted w a b
  ofBits w (a.unsigned || b.unsigned) (f (bitsOf w x) (bitsOf w y) % 2 ^ w)

def binaryValue (w : Nat) (op : List Char) (a b : Value) : Except Verdict Value :=
  let (x, y) := converted w a b
  let unsigned := a.unsigned || b.unsigned
  match op with
  | ['*'] => arithmetic w (· * ·) a b
  | ['+'] => arithmetic w (· + ·) a b
  | ['-'] => arithmetic w (· - ·) a b
  | ['/'] => if y == 0 then .error (.undefined .divisionByZero) else arithmetic w Int.tdiv a b
  | ['%'] =>
    if y == 0 then .error (.undefined .divisionByZero)
    else if !unsigned && x == -(2 ^ (w - 1) : Int) && y == -1 then
      .error (.unread .conditionImplementationDefined)
    else arithmetic w Int.tmod a b
  | ['<', '<'] =>
    if b.value < 0 || b.value ≥ w then .error (.undefined .shift)
    else if a.unsigned then .ok (Value.of w true (a.value * 2 ^ b.value.toNat))
    else if a.value < 0 || !inSignedRange w (a.value * 2 ^ b.value.toNat) then
      .error (.undefined .shift)
    else .ok ⟨a.value * 2 ^ b.value.toNat, false⟩
  | ['>', '>'] =>
    if b.value < 0 || b.value ≥ w then .error (.undefined .shift)
    else if a.value < 0 then .error (.unread .conditionImplementationDefined)
    else .ok ⟨a.value / 2 ^ b.value.toNat, a.unsigned⟩
  | ['<'] => .ok (truth (x < y))
  | ['>'] => .ok (truth (y < x))
  | ['<', '='] => .ok (truth (x ≤ y))
  | ['>', '='] => .ok (truth (y ≤ x))
  | ['=', '='] => .ok (truth (x == y))
  | ['!', '='] => .ok (truth (x != y))
  | ['&'] => .ok (bitwise w (· &&& ·) a b)
  | ['^'] => .ok (bitwise w (· ^^^ ·) a b)
  | ['|'] => .ok (bitwise w (· ||| ·) a b)
  | _ => .error (.rejected .conditionNotAnIntegerConstantExpression)

def evaluate (w : Nat) : CondExpr → Except Verdict Value
  | .constant t =>
    if t.cls == .ppNumber then theConstantValue w t.chars
    else if t.cls == .characterConstant then
      match theCharacterValue? t.chars with
      | some v => .ok ⟨v, false⟩
      | none => .error (.unread .conditionCharacterConstant)
    else if t.cls == .other then .error (.rejected .conditionTokenForm)
    else .error (.rejected .conditionNotAnIntegerConstantExpression)
  | .unary op e =>
    match evaluate w e with
    | .error v => .error v
    | .ok x =>
      match op with
      | ['+'] => .ok x
      | ['-'] => if x.unsigned then .ok (Value.of w true (-x.value)) else signedResult w (-x.value)
      | ['~'] => .ok (ofBits w x.unsigned (2 ^ w - 1 - bitsOf w x.value))
      | _ => .ok (truth (x.value == 0))
  | .binary op a b =>
    match evaluate w a with
    | .error v => .error v
    | .ok x =>
      if op == ['&', '&'] then
        if x.value == 0 then .ok (truth false)
        else (evaluate w b).map fun y => truth (y.value != 0)
      else if op == ['|', '|'] then
        if x.value != 0 then .ok (truth true)
        else (evaluate w b).map fun y => truth (y.value != 0)
      else
        match evaluate w b with
        | .error v => .error v
        | .ok y => binaryValue w op x y
  | .conditional c a b =>
    match evaluate w c with
    | .error v => .error v
    | .ok x =>
      if x.value != 0 then
        (evaluate w a).map fun y => Value.of w (a.unsigned w || b.unsigned w) y.value
      else (evaluate w b).map fun y => Value.of w (a.unsigned w || b.unsigned w) y.value
  | .comma _ _ => .error (.rejected .conditionComma)

def tokenMayStand (t : PPToken) : Option Verdict :=
  if t.cls == .stringLiteral || t.cls == .headerName then
    some (.rejected .conditionNotAnIntegerConstantExpression)
  else if t.cls == .other then some (.rejected .conditionTokenForm)
  else none

def theTruth (w : Nat) (ts : List PPToken) : Except Verdict Bool :=
  if ts.any (·.isWord wordPragmaOperator) then .error (.unread .pragmaOperatorInADirective)
  else
    let zs := ts.map zeroIdentifier
    match zs.findSome? tokenMayStand with
    | some v => .error v
    | none =>
      match parseCondition (16 * (zs.length + 4)) zs with
      | none => .error (.undefined .nonDirective)
      | some e => (evaluate w e).map (·.value != 0)

end Q.Preprocessing

end

section
@[expose] public section

namespace Q.Lexical

set_option maxRecDepth 4096

def annexDRanges : List (Nat × Nat) := List.flatten [
  [(0xAA, 0xAA), (0xB5, 0xB5), (0xB7, 0xB7), (0xBA, 0xBA), (0xC0, 0xD6), (0xD8, 0xF6),
    (0xF8, 0x1F5), (0x1FA, 0x217), (0x250, 0x2A8), (0x2B0, 0x2B8), (0x2BB, 0x2BB), (0x2BD, 0x2C1),
    (0x2D0, 0x2D1), (0x2E0, 0x2E4), (0x37A, 0x37A), (0x386, 0x386), (0x388, 0x38A), (0x38C, 0x38C),
    (0x38E, 0x3A1), (0x3A3, 0x3CE), (0x3D0, 0x3D6), (0x3DA, 0x3DA), (0x3DC, 0x3DC), (0x3DE, 0x3DE)],
  [(0x3E0, 0x3E0), (0x3E2, 0x3F3), (0x401, 0x40C), (0x40E, 0x44F), (0x451, 0x45C), (0x45E, 0x481),
    (0x490, 0x4C4), (0x4C7, 0x4C8), (0x4CB, 0x4CC), (0x4D0, 0x4EB), (0x4EE, 0x4F5), (0x4F8, 0x4F9),
    (0x531, 0x556), (0x559, 0x559), (0x561, 0x587), (0x5B0, 0x5B9), (0x5BB, 0x5BD), (0x5BF, 0x5BF),
    (0x5C1, 0x5C2), (0x5D0, 0x5EA), (0x5F0, 0x5F2), (0x621, 0x63A), (0x640, 0x652), (0x660, 0x669)],
  [(0x670, 0x6B7), (0x6BA, 0x6BE), (0x6C0, 0x6CE), (0x6D0, 0x6DC), (0x6E5, 0x6E8), (0x6EA, 0x6ED),
    (0x6F0, 0x6F9), (0x901, 0x903), (0x905, 0x939), (0x93D, 0x94D), (0x950, 0x952), (0x958, 0x963),
    (0x966, 0x96F), (0x981, 0x983), (0x985, 0x98C), (0x98F, 0x990), (0x993, 0x9A8), (0x9AA, 0x9B0),
    (0x9B2, 0x9B2), (0x9B6, 0x9B9), (0x9BE, 0x9C4), (0x9C7, 0x9C8), (0x9CB, 0x9CD), (0x9DC, 0x9DD)],
  [(0x9DF, 0x9E3), (0x9E6, 0x9F1), (0xA02, 0xA02), (0xA05, 0xA0A), (0xA0F, 0xA10), (0xA13, 0xA28),
    (0xA2A, 0xA30), (0xA32, 0xA33), (0xA35, 0xA36), (0xA38, 0xA39), (0xA3E, 0xA42), (0xA47, 0xA48),
    (0xA4B, 0xA4D), (0xA59, 0xA5C), (0xA5E, 0xA5E), (0xA66, 0xA6F), (0xA74, 0xA74), (0xA81, 0xA83),
    (0xA85, 0xA8B), (0xA8D, 0xA8D), (0xA8F, 0xA91), (0xA93, 0xAA8), (0xAAA, 0xAB0), (0xAB2, 0xAB3)],
  [(0xAB5, 0xAB9), (0xABD, 0xAC5), (0xAC7, 0xAC9), (0xACB, 0xACD), (0xAD0, 0xAD0), (0xAE0, 0xAE0),
    (0xAE6, 0xAEF), (0xB01, 0xB03), (0xB05, 0xB0C), (0xB0F, 0xB10), (0xB13, 0xB28), (0xB2A, 0xB30),
    (0xB32, 0xB33), (0xB36, 0xB39), (0xB3D, 0xB43), (0xB47, 0xB48), (0xB4B, 0xB4D), (0xB5C, 0xB5D),
    (0xB5F, 0xB61), (0xB66, 0xB6F), (0xB82, 0xB83), (0xB85, 0xB8A), (0xB8E, 0xB90), (0xB92, 0xB95)],
  [(0xB99, 0xB9A), (0xB9C, 0xB9C), (0xB9E, 0xB9F), (0xBA3, 0xBA4), (0xBA8, 0xBAA), (0xBAE, 0xBB5),
    (0xBB7, 0xBB9), (0xBBE, 0xBC2), (0xBC6, 0xBC8), (0xBCA, 0xBCD), (0xBE7, 0xBEF), (0xC01, 0xC03),
    (0xC05, 0xC0C), (0xC0E, 0xC10), (0xC12, 0xC28), (0xC2A, 0xC33), (0xC35, 0xC39), (0xC3E, 0xC44),
    (0xC46, 0xC48), (0xC4A, 0xC4D), (0xC60, 0xC61), (0xC66, 0xC6F), (0xC82, 0xC83), (0xC85, 0xC8C)],
  [(0xC8E, 0xC90), (0xC92, 0xCA8), (0xCAA, 0xCB3), (0xCB5, 0xCB9), (0xCBE, 0xCC4), (0xCC6, 0xCC8),
    (0xCCA, 0xCCD), (0xCDE, 0xCDE), (0xCE0, 0xCE1), (0xCE6, 0xCEF), (0xD02, 0xD03), (0xD05, 0xD0C),
    (0xD0E, 0xD10), (0xD12, 0xD28), (0xD2A, 0xD39), (0xD3E, 0xD43), (0xD46, 0xD48), (0xD4A, 0xD4D),
    (0xD60, 0xD61), (0xD66, 0xD6F), (0xE01, 0xE3A), (0xE40, 0xE5B), (0xE81, 0xE82), (0xE84, 0xE84)],
  [(0xE87, 0xE88), (0xE8A, 0xE8A), (0xE8D, 0xE8D), (0xE94, 0xE97), (0xE99, 0xE9F), (0xEA1, 0xEA3),
    (0xEA5, 0xEA5), (0xEA7, 0xEA7), (0xEAA, 0xEAB), (0xEAD, 0xEAE), (0xEB0, 0xEB9), (0xEBB, 0xEBD),
    (0xEC0, 0xEC4), (0xEC6, 0xEC6), (0xEC8, 0xECD), (0xED0, 0xED9), (0xEDC, 0xEDD), (0xF00, 0xF00),
    (0xF18, 0xF19), (0xF20, 0xF33), (0xF35, 0xF35), (0xF37, 0xF37), (0xF39, 0xF39), (0xF3E, 0xF47)],
  [(0xF49, 0xF69), (0xF71, 0xF84), (0xF86, 0xF8B), (0xF90, 0xF95), (0xF97, 0xF97), (0xF99, 0xFAD),
    (0xFB1, 0xFB7), (0xFB9, 0xFB9), (0x10A0, 0x10C5), (0x10D0, 0x10F6), (0x1E00, 0x1E9B),
    (0x1EA0, 0x1EF9), (0x1F00, 0x1F15), (0x1F18, 0x1F1D), (0x1F20, 0x1F45), (0x1F48, 0x1F4D),
    (0x1F50, 0x1F57), (0x1F59, 0x1F59), (0x1F5B, 0x1F5B), (0x1F5D, 0x1F5D), (0x1F5F, 0x1F7D),
    (0x1F80, 0x1FB4), (0x1FB6, 0x1FBC), (0x1FBE, 0x1FBE)],
  [(0x1FC2, 0x1FC4), (0x1FC6, 0x1FCC), (0x1FD0, 0x1FD3), (0x1FD6, 0x1FDB), (0x1FE0, 0x1FEC),
    (0x1FF2, 0x1FF4), (0x1FF6, 0x1FFC), (0x203F, 0x2040), (0x207F, 0x207F), (0x2102, 0x2102),
    (0x2107, 0x2107), (0x210A, 0x2113), (0x2115, 0x2115), (0x2118, 0x211D), (0x2124, 0x2124),
    (0x2126, 0x2126), (0x2128, 0x2128), (0x212A, 0x2131), (0x2133, 0x2138), (0x2160, 0x2182),
    (0x3005, 0x3007), (0x3021, 0x3029), (0x3041, 0x3093), (0x309B, 0x309C)],
  [(0x30A1, 0x30F6), (0x30FB, 0x30FC), (0x3105, 0x312C), (0x4E00, 0x9FA5), (0xAC00, 0xD7A3)]]

def annexDDigitRanges : List (Nat × Nat) := List.flatten [
  [(0x660, 0x669), (0x6F0, 0x6F9), (0x966, 0x96F), (0x9E6, 0x9EF), (0xA66, 0xA6F), (0xAE6, 0xAEF),
    (0xB66, 0xB6F), (0xBE7, 0xBEF), (0xC66, 0xC6F), (0xCE6, 0xCEF), (0xD66, 0xD6F), (0xE50, 0xE59),
    (0xED0, 0xED9), (0xF20, 0xF33)]]

def c11Ranges : List (Nat × Nat) := List.flatten [
  [(0xA8, 0xA8), (0xAA, 0xAA), (0xAD, 0xAD), (0xAF, 0xAF), (0xB2, 0xB5), (0xB7, 0xBA),
    (0xBC, 0xBE), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x167F), (0x1681, 0x180D), (0x180F, 0x1FFF),
    (0x200B, 0x200D), (0x202A, 0x202E), (0x203F, 0x2040), (0x2054, 0x2054), (0x2060, 0x218F),
    (0x2460, 0x24FF), (0x2776, 0x2793), (0x2C00, 0x2DFF), (0x2E80, 0x2FFF), (0x3004, 0x3007),
    (0x3021, 0x302F), (0x3031, 0xD7FF)],
  [(0xF900, 0xFD3D), (0xFD40, 0xFDCF), (0xFDF0, 0xFE44), (0xFE47, 0xFFFD), (0x10000, 0x1FFFD),
    (0x20000, 0x2FFFD), (0x30000, 0x3FFFD), (0x40000, 0x4FFFD), (0x50000, 0x5FFFD),
    (0x60000, 0x6FFFD), (0x70000, 0x7FFFD), (0x80000, 0x8FFFD), (0x90000, 0x9FFFD),
    (0xA0000, 0xAFFFD), (0xB0000, 0xBFFFD), (0xC0000, 0xCFFFD), (0xD0000, 0xDFFFD),
    (0xE0000, 0xEFFFD)]]

def c11NotInitialRanges : List (Nat × Nat) := List.flatten [
  [(0x300, 0x36F), (0x1DC0, 0x1DFF), (0x20D0, 0x20FF), (0xFE20, 0xFE2F)]]

def gccQRanges : List (Nat × Nat) := List.flatten [
  [(0xAA, 0xAA), (0xB5, 0xB5), (0xB7, 0xB7), (0xBA, 0xBA), (0xC0, 0xD6), (0xD8, 0xF6),
    (0xF8, 0x1F5), (0x1FA, 0x217), (0x250, 0x2A8), (0x2B0, 0x2B8), (0x2BB, 0x2BB), (0x2BD, 0x2C1),
    (0x2D0, 0x2D1), (0x2E0, 0x2E4), (0x37A, 0x37A), (0x386, 0x386), (0x388, 0x38A), (0x38C, 0x38C),
    (0x38E, 0x3A1), (0x3A3, 0x3CE), (0x3D0, 0x3D6), (0x3DA, 0x3DA), (0x3DC, 0x3DC), (0x3DE, 0x3DE)],
  [(0x3E0, 0x3E0), (0x3E2, 0x3F3), (0x401, 0x40C), (0x40E, 0x44F), (0x451, 0x45C), (0x45E, 0x481),
    (0x490, 0x4C4), (0x4C7, 0x4C8), (0x4CB, 0x4CC), (0x4D0, 0x4EB), (0x4EE, 0x4F5), (0x4F8, 0x4F9),
    (0x531, 0x556), (0x559, 0x559), (0x561, 0x587), (0x5B0, 0x5B9), (0x5BB, 0x5BD), (0x5BF, 0x5BF),
    (0x5C1, 0x5C2), (0x5D0, 0x5EA), (0x5F0, 0x5F2), (0x621, 0x63A), (0x640, 0x652), (0x660, 0x669)],
  [(0x670, 0x6B7), (0x6BA, 0x6BE), (0x6C0, 0x6CE), (0x6D0, 0x6DC), (0x6E5, 0x6E8), (0x6EA, 0x6ED),
    (0x6F0, 0x6F9), (0x901, 0x903), (0x905, 0x939), (0x93D, 0x94D), (0x950, 0x952), (0x958, 0x963),
    (0x966, 0x96F), (0x981, 0x983), (0x985, 0x98C), (0x98F, 0x990), (0x993, 0x9A8), (0x9AA, 0x9B0),
    (0x9B2, 0x9B2), (0x9B6, 0x9B9), (0x9BE, 0x9C4), (0x9C7, 0x9C8), (0x9CB, 0x9CD), (0x9DC, 0x9DD)],
  [(0x9DF, 0x9E3), (0x9E6, 0x9F1), (0xA02, 0xA02), (0xA05, 0xA0A), (0xA0F, 0xA10), (0xA13, 0xA28),
    (0xA2A, 0xA30), (0xA32, 0xA33), (0xA35, 0xA36), (0xA38, 0xA39), (0xA3E, 0xA42), (0xA47, 0xA48),
    (0xA4B, 0xA4D), (0xA59, 0xA5C), (0xA5E, 0xA5E), (0xA66, 0xA6F), (0xA74, 0xA74), (0xA81, 0xA83),
    (0xA85, 0xA8B), (0xA8D, 0xA8D), (0xA8F, 0xA91), (0xA93, 0xAA8), (0xAAA, 0xAB0), (0xAB2, 0xAB3)],
  [(0xAB5, 0xAB9), (0xABD, 0xAC5), (0xAC7, 0xAC9), (0xACB, 0xACD), (0xAD0, 0xAD0), (0xAE0, 0xAE0),
    (0xAE6, 0xAEF), (0xB01, 0xB03), (0xB05, 0xB0C), (0xB0F, 0xB10), (0xB13, 0xB28), (0xB2A, 0xB30),
    (0xB32, 0xB33), (0xB36, 0xB39), (0xB3D, 0xB43), (0xB47, 0xB48), (0xB4B, 0xB4D), (0xB5C, 0xB5D),
    (0xB5F, 0xB61), (0xB66, 0xB6F), (0xB82, 0xB83), (0xB85, 0xB8A), (0xB8E, 0xB90), (0xB92, 0xB95)],
  [(0xB99, 0xB9A), (0xB9C, 0xB9C), (0xB9E, 0xB9F), (0xBA3, 0xBA4), (0xBA8, 0xBAA), (0xBAE, 0xBB5),
    (0xBB7, 0xBB9), (0xBBE, 0xBC2), (0xBC6, 0xBC8), (0xBCA, 0xBCD), (0xBE7, 0xBEF), (0xC01, 0xC03),
    (0xC05, 0xC0C), (0xC0E, 0xC10), (0xC12, 0xC28), (0xC2A, 0xC33), (0xC35, 0xC39), (0xC3E, 0xC44),
    (0xC46, 0xC48), (0xC4A, 0xC4D), (0xC60, 0xC61), (0xC66, 0xC6F), (0xC82, 0xC83), (0xC85, 0xC8C)],
  [(0xC8E, 0xC90), (0xC92, 0xCA8), (0xCAA, 0xCB3), (0xCB5, 0xCB9), (0xCBE, 0xCC4), (0xCC6, 0xCC8),
    (0xCCA, 0xCCD), (0xCDE, 0xCDE), (0xCE0, 0xCE1), (0xCE6, 0xCEF), (0xD02, 0xD03), (0xD05, 0xD0C),
    (0xD0E, 0xD10), (0xD12, 0xD28), (0xD2A, 0xD39), (0xD3E, 0xD43), (0xD46, 0xD48), (0xD4A, 0xD4D),
    (0xD60, 0xD61), (0xD66, 0xD6F), (0xE01, 0xE3A), (0xE40, 0xE49), (0xE50, 0xE5B), (0xE81, 0xE82)],
  [(0xE84, 0xE84), (0xE87, 0xE88), (0xE8A, 0xE8A), (0xE8D, 0xE8D), (0xE94, 0xE97), (0xE99, 0xE9F),
    (0xEA1, 0xEA3), (0xEA5, 0xEA5), (0xEA7, 0xEA7), (0xEAA, 0xEAB), (0xEAD, 0xEAE), (0xEB0, 0xEB9),
    (0xEBB, 0xEBD), (0xEC0, 0xEC4), (0xEC6, 0xEC6), (0xEC8, 0xECD), (0xED0, 0xED9), (0xEDC, 0xEDD),
    (0xF00, 0xF00), (0xF18, 0xF19), (0xF20, 0xF33), (0xF35, 0xF35), (0xF37, 0xF37), (0xF39, 0xF39)],
  [(0xF3E, 0xF47), (0xF49, 0xF69), (0xF71, 0xF84), (0xF86, 0xF8B), (0xF90, 0xF95), (0xF97, 0xF97),
    (0xF99, 0xFAD), (0xFB1, 0xFB7), (0xFB9, 0xFB9), (0x10A0, 0x10C5), (0x10D0, 0x10F6),
    (0x1E00, 0x1E9B), (0x1EA0, 0x1EF9), (0x1F00, 0x1F15), (0x1F18, 0x1F1D), (0x1F20, 0x1F45),
    (0x1F48, 0x1F4D), (0x1F50, 0x1F57), (0x1F59, 0x1F59), (0x1F5B, 0x1F5B), (0x1F5D, 0x1F5D),
    (0x1F5F, 0x1F7D), (0x1F80, 0x1FB4), (0x1FB6, 0x1FBC)],
  [(0x1FBE, 0x1FBE), (0x1FC2, 0x1FC4), (0x1FC6, 0x1FCC), (0x1FD0, 0x1FD3), (0x1FD6, 0x1FDB),
    (0x1FE0, 0x1FEC), (0x1FF2, 0x1FF4), (0x1FF6, 0x1FFC), (0x203F, 0x2040), (0x207F, 0x207F),
    (0x2102, 0x2102), (0x2107, 0x2107), (0x210A, 0x2113), (0x2115, 0x2115), (0x2118, 0x211D),
    (0x2124, 0x2124), (0x2126, 0x2126), (0x2128, 0x2128), (0x212A, 0x2131), (0x2133, 0x2138),
    (0x2160, 0x2182), (0x3005, 0x3007), (0x3021, 0x3029), (0x3041, 0x3093)],
  [(0x309B, 0x309C), (0x30A1, 0x30F6), (0x30FB, 0x30FC), (0x3105, 0x312C), (0x4E00, 0x9FA5),
    (0xAC00, 0xD7A3)]]

def gccUnionRanges : List (Nat × Nat) := List.flatten [
  [(0xA8, 0xA8), (0xAA, 0xAA), (0xAD, 0xAD), (0xAF, 0xAF), (0xB2, 0xB5), (0xB7, 0xBA),
    (0xBC, 0xBE), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x167F), (0x1681, 0x180D), (0x180F, 0x1FFF),
    (0x200B, 0x200D), (0x202A, 0x202E), (0x203F, 0x2040), (0x2054, 0x2054), (0x2060, 0x218F),
    (0x2460, 0x24FF), (0x2776, 0x2793), (0x2C00, 0x2DFF), (0x2E80, 0x2FFF), (0x3004, 0x3007),
    (0x3021, 0x302F), (0x3031, 0xD7FF)],
  [(0xF900, 0xFDCF), (0xFDF0, 0xFE44), (0xFE47, 0xFFFD), (0x10000, 0x1FFFD), (0x20000, 0x2FFFD),
    (0x30000, 0x3FFFD), (0x40000, 0x4FFFD), (0x50000, 0x5FFFD), (0x60000, 0x6FFFD),
    (0x70000, 0x7FFFD), (0x80000, 0x8FFFD), (0x90000, 0x9FFFD), (0xA0000, 0xAFFFD),
    (0xB0000, 0xBFFFD), (0xC0000, 0xCFFFD), (0xD0000, 0xDFFFD), (0xE0000, 0xEFFFD)]]

end Q.Lexical

end

section
@[expose] public section

namespace Q.Lexical

def inRanges : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (lo, hi) :: rest, v => if v < lo then false else if v ≤ hi then true else inRanges rest v

inductive CharacterTable where

  | annexD

  | gccAnnexD

  | c11

  | gccQ

  | gccC11

  | basic

  | untranscribed
  deriving DecidableEq, Repr, Inhabited

def CharacterTable.allows : CharacterTable → Nat → Bool
  | .annexD, v => inRanges annexDRanges v
  | .gccAnnexD, v => inRanges gccQRanges v
  | .c11, v => inRanges c11Ranges v
  | .gccQ, v | .gccC11, v => inRanges gccUnionRanges v
  | .basic, _ | .untranscribed, _ => false

def CharacterTable.allowsInitially : CharacterTable → Nat → Bool
  | .annexD, v => inRanges annexDRanges v && !inRanges annexDDigitRanges v
  | .gccAnnexD, v => inRanges gccQRanges v && !inRanges annexDDigitRanges v
  | .c11, v => inRanges c11Ranges v && !inRanges c11NotInitialRanges v
  | .gccQ, v => inRanges gccUnionRanges v && !inRanges annexDDigitRanges v
  | .gccC11, v => inRanges gccUnionRanges v && !inRanges c11NotInitialRanges v
  | .basic, _ | .untranscribed, _ => false

structure IdentifierReading where

  dollars : Bool := true

  dollarName : Bool := true

  table : CharacterTable := .annexD
  deriving DecidableEq, Repr, Inhabited

def IdentifierReading.allowsExtended (r : IdentifierReading) (initial : Bool) (v : Nat) : Bool :=
  if initial then r.table.allowsInitially v else r.table.allows v

def IdentifierReading.allowsDesignated (r : IdentifierReading) (initial : Bool) (v : Nat) :
    Bool :=
  if v == 0x24 then r.dollars && r.dollarName
  else 0xA0 ≤ v && !(0xD800 ≤ v && v ≤ 0xDFFF) && v < 0x110000 && r.allowsExtended initial v

def identifierCharactersFrom (r : IdentifierReading) : Bool → List Char → Option (List Char)
  | initial, [] => if initial then none else some []
  | initial, c :: rest =>
    if isNondigit c || (isDigit c && !initial) || (c == '$' && r.dollars) then
      (identifierCharactersFrom r false rest).map (c :: ·)
    else if c == '\\' then
      match rest with
      | 'u' :: a :: b :: d :: e :: rest' =>
        if isHexDigit a && isHexDigit b && isHexDigit d && isHexDigit e &&
            r.allowsDesignated initial (hexDigitsValue [a, b, d, e]) then
          (identifierCharactersFrom r false rest').map
            (Char.ofNat (hexDigitsValue [a, b, d, e]) :: ·)
        else none
      | 'U' :: a :: b :: d :: e :: f :: g :: h :: i :: rest' =>
        if isHexDigit a && isHexDigit b && isHexDigit d && isHexDigit e && isHexDigit f &&
            isHexDigit g && isHexDigit h && isHexDigit i &&
            r.allowsDesignated initial (hexDigitsValue [a, b, d, e, f, g, h, i]) then
          (identifierCharactersFrom r false rest').map
            (Char.ofNat (hexDigitsValue [a, b, d, e, f, g, h, i]) :: ·)
        else none
      | _ => none
    else if isExtended c && r.allowsExtended initial c.toNat then
      (identifierCharactersFrom r false rest).map (c :: ·)
    else none

def identifierCharacters (r : IdentifierReading) (cs : List Char) : Option (List Char) :=
  identifierCharactersFrom r true cs

end Q.Lexical

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

structure FileSystem where

  files : List (List Char × List UInt8)

  absent : List (List Char)
  deriving Repr

structure Installation where

  systemDirectories : List (List Char)

  preInclude : List Char

  predefined : List UInt8

  builtins : List (List Char)

  includeLimit : Nat

  intmaxWidth : Nat
  deriving Repr

structure Inputs where

  fileSystem : FileSystem

  installation : Installation

  arguments : List (List Char)

  time : Time := ⟨2026, 1, 1, 0, 0, 0⟩
  deriving Repr

structure Options where

  reading : Reading

  systemIncludes : List (List Char)

  source : List Char

def argStdQ : List Char := ['-', 's', 't', 'd', '=', 'c', '9', '9']

def argIsystem : List Char := ['-', 'i', 's', 'y', 's', 't', 'e', 'm']

def Options.from (std : Option Reading) (dirs : List (List Char)) (src : Option (List Char)) :
    List (List Char) → Option Options
  | [] =>
    match std, src with
    | some r, some s => some { reading := r, systemIncludes := dirs.reverse, source := s }
    | _, _ => none
  | a :: rest =>
    if a == argStdQ then Options.from (some .isoQ) dirs src rest
    else if a == argIsystem then
      match rest with
      | d :: rest' => Options.from std (d :: dirs) src rest'
      | [] => none
    else
      match a, src with
      | '-' :: _, _ => none
      | _, some _ => none
      | _, none => Options.from std dirs (some a) rest

def Options.of (args : List (List Char)) : Option Options := Options.from none [] none args

def joinPath (dir name : List Char) : List Char :=
  match dir with
  | [] => name
  | _ => dir ++ '/' :: name

def directoryOf (path : List Char) : List Char :=
  match (path.reverse.dropWhile (· != '/')) with
  | [] => []
  | _ :: dir => dir.reverse

def search (fs : FileSystem) (name : List Char) :
    List (List Char × Bool) → Except Verdict (List Char × Bool)
  | [] => .error (.rejected (.headerNotFound name))
  | (d, sys) :: ds =>
    if (fs.files.lookup (joinPath d name)).isSome then .ok (joinPath d name, sys)
    else if fs.absent.contains (joinPath d name) then search fs name ds
    else .error (.unread (.fileSystem (joinPath d name)))

def standardPredefinedNames : List (List Char) :=
  [['_', '_', 'D', 'A', 'T', 'E', '_', '_'], ['_', '_', 'F', 'I', 'L', 'E', '_', '_'],
    ['_', '_', 'L', 'I', 'N', 'E', '_', '_'], ['_', '_', 'S', 'T', 'D', 'C', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'H', 'O', 'S', 'T', 'E', 'D', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'M', 'B', '_', 'M', 'I', 'G', 'H', 'T', '_', 'N', 'E',
      'Q', '_', 'W', 'C', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'V', 'E', 'R', 'S', 'I', 'O', 'N', '_', '_'],
    ['_', '_', 'T', 'I', 'M', 'E', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'I', 'E', 'C', '_', '5', '5', '9', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'I', 'E', 'C', '_', '5', '5', '9', '_', 'C', 'O', 'M',
      'P', 'L', 'E', 'X', '_', '_'],
    ['_', '_', 'S', 'T', 'D', 'C', '_', 'I', 'S', 'O', '_', '1', '0', '6', '4', '6', '_', '_']]

def holdsACommentStart : List Char → Bool
  | '/' :: c :: rest => c == '/' || c == '*' || holdsACommentStart (c :: rest)
  | _ :: rest => holdsACommentStart rest
  | [] => false

def headerNameVerdict? (angled : Bool) (name : List Char) : Option Verdict :=
  if name.contains '\'' || name.contains '\\' || holdsACommentStart name ||
      (angled && name.contains '"') then some (.undefined .headerNameCharacters)
  else
    match name with
    | c :: _ => if isDigit c then some (.undefined .includeDigit) else none
    | [] => none

def theHeaderName (ts : List PPToken) : Except Verdict (Bool × List Char) :=
  if ts.any (·.isWord wordPragmaOperator) then .error (.unread .pragmaOperatorInADirective)
  else (theHeaderNameOf ts).bind fun (angled, name) =>
    if name.isEmpty then .error (.undefined .includeForm) else .ok (angled, name)
where

  theHeaderNameOf (ts : List PPToken) : Except Verdict (Bool × List Char) :=
    match ts with
    | [n] =>
      if n.cls == .headerName || n.cls == .stringLiteral then
        match n.chars with
        | '<' :: body => if n.cls == .headerName then .ok (true, body.dropLast)
          else .error (.undefined .includeForm)
        | '"' :: body => .ok (false, body.dropLast)
        | _ => .error (.undefined .includeForm)
      else .error (.undefined .includeForm)
    | lt :: rest =>
      if lt.isPunctuator ['<'] then
        match rest.reverse with
        | gt :: rbody =>
          let body := rbody.reverse
          if gt.isPunctuator ['>'] && !body.any (·.isPunctuator ['>']) then
            .ok (true, body.flatMap fun t => (if t.spaced then [' '] else []) ++ t.chars)
          else .error (.undefined .includeForm)
        | [] => .error (.undefined .includeForm)
      else .error (.undefined .includeForm)
    | [] => .error (.undefined .includeForm)

def lineLimit : Nat := 2147483647

def theLineOperands (ts : List PPToken) : Except Verdict (Nat × Option (List Char)) :=
  if ts.any (·.isWord wordPragmaOperator) then .error (.unread .pragmaOperatorInADirective)
  else
    let number (d : PPToken) : Except Verdict Nat :=
      if d.cls == .ppNumber && !d.chars.isEmpty && d.chars.all isDigit then
        match digitsIn 10 d.chars with
        | some n => if n == 0 || lineLimit < n then .error (.undefined .lineNumber) else .ok n
        | none => .error (.undefined .lineForm)
      else .error (.undefined .lineForm)
    match ts with
    | [d] => (number d).map (·, none)
    | [d, s] =>
      if s.cls == .stringLiteral then
        match s.chars with
        | '"' :: body =>
          if body.contains '\\' then .error (.unread .lineName)
          else (number d).map (·, some body.dropLast)
        | _ => .error (.rejected .lineStringLiteral)
      else .error (.undefined .lineForm)
    | _ => .error (.undefined .lineForm)

def holdsAStrayQuote (items : List Item) : Bool :=
  items.any fun i => i == .token .other ['\''] || i == .token .other ['"']

def gccQIdentifiers : IdentifierReading :=
  { dollars := true, dollarName := true, table := .gccQ }

def holdsABadIdentifier (items : List Item) : Bool :=
  items.any fun
    | .token .identifier cs => (identifierCharacters gccQIdentifiers cs).isNone
    | _ => false

structure Context where

  reading : Reading

  fileSystem : FileSystem

  bracket : List (List Char × Bool)

  builtins : List (List Char)

  includeLimit : Nat

  intmaxWidth : Nat

  time : Time

structure Place where

  path : List Char

  implementation : Bool

  depth : Nat
  deriving DecidableEq, Repr

inductive Cond where

  | reading (seenElse : Bool)

  | skipping (taken seenElse : Bool)

  | nested
  deriving DecidableEq, Repr

structure Frame where

  place : Place

  lines : List SourceLine

  conds : List Cond

  delta : Int

  name : List Char
  deriving DecidableEq, Repr

inductive Pending where

  | text (place : Place) (bytes : List UInt8)

  | file (place : Place)

  | preInclude (name : List Char)
  deriving DecidableEq, Repr

structure State where

  table : Table

  frames : List Frame

  pending : List Pending

  out : List OutItem

  stopped : Option Verdict
  deriving DecidableEq, Repr

def State.stop (σ : State) (v : Verdict) : State := { σ with stopped := some v }

def State.resolve {α : Type} (σ : State) (r : Except Verdict α) (k : α → State) : State :=
  match r with
  | .ok a => k a
  | .error v => σ.stop v

def Context.macros (ctx : Context) (t : Table) (f : Frame) : MacroContext where
  table := t
  builtins := ctx.builtins
  lexical := ctx.reading.lexical
  file := f.name
  delta := f.delta
  time := ctx.time

def Context.searchList (ctx : Context) (p : Place) (angled : Bool) (name : List Char) :
    List (List Char × Bool) :=
  if name.head? == some '/' then [([], false)]
  else if angled then ctx.bracket else (directoryOf p.path, p.implementation) :: ctx.bracket

def Context.mayDefine (ctx : Context) (p : Place) (n : List Char) : Bool :=
  !ctx.builtins.contains n && (p.implementation || !standardPredefinedNames.contains n)

def Context.includeTarget (ctx : Context) (p : Place) (angled : Bool) (name : List Char) :
    Except Verdict (Place × List UInt8) :=
  match headerNameVerdict? angled name with
  | some v => .error v
  | none =>
    match search ctx.fileSystem name (ctx.searchList p angled name) with
    | .error v => .error v
    | .ok (path, sys) =>
      if p.depth < ctx.includeLimit then
        match ctx.fileSystem.files.lookup path with
        | some bytes => .ok (⟨path, sys, p.depth + 1⟩, bytes)
        | none => .error (.unread (.fileSystem path))
      else .error (.unread .includeDepth)

def Frame.opening (p : Place) (lines : List SourceLine) : Frame := ⟨p, lines, [], 0, p.path⟩

def Frame.skipping (f : Frame) : Bool :=
  match f.conds with
  | .skipping _ _ :: _ | .nested :: _ => true
  | _ => false

inductive SkipAction where

  | conds (cs : List Cond)

  | stop (v : Verdict)

  | elif (cs : List Cond)
  deriving DecidableEq, Repr

def skipAction (conds : List Cond) (l : Line) : SkipAction :=
  if opensASection l then .conds (.nested :: conds)
  else
    match conds with
    | .nested :: cs =>
      if isNamed wordEndif l then .conds cs else .conds conds
    | .skipping taken seenElse :: cs =>
      if isNamed wordElif l then
        if seenElse then .stop (.undefined .unbalancedConditional)
        else if taken then .conds conds
        else .elif cs
      else if isNamed wordElse l then
        if seenElse then .stop (.undefined .unbalancedConditional)
        else if !isBare wordElse l then .stop (.undefined .nonDirective)
        else if taken then .conds (.skipping true true :: cs)
        else .conds (.reading true :: cs)
      else if isNamed wordEndif l then
        if !isBare wordEndif l then .stop (.undefined .nonDirective) else .conds cs
      else .conds conds
    | _ => .conds conds

inductive DirectiveAction where

  | done (σ : State)

  | stop (v : Verdict)

  | condition (name : List Char) (ts : List PPToken)

  | inclusion (ts : List PPToken)

  | line (ts : List PPToken)
  deriving DecidableEq, Repr

def directiveAction (ctx : Context) (σ : State) (f : Frame) (fs : List Frame) (ls : List SourceLine)
    (l : SourceLine) : DirectiveAction :=
  let next (f' : Frame) (σ' : State) : DirectiveAction := .done { σ' with frames := f' :: fs }
  let rest := l.tokens.drop 2
  if l.otherWhiteSpace then .stop (.rejected .directiveWhiteSpace)
  else
    match l.tokens with
    | [_] => next { f with lines := ls } σ
    | _ =>
      match directiveName? l.tokens with
      | none => .stop (.undefined .nonDirective)
      | some name =>
        if name == wordDefine then
          match theDefinition rest with
          | .error v => .stop v
          | .ok (n, m) =>
            if !ctx.mayDefine f.place n then .stop (.undefined (.predefinedName n))
            else if f.place.implementation || σ.table.lookup n == none ||
                σ.table.lookup n == some m then
              next { f with lines := ls } { σ with table := (n, m) :: σ.table }
            else .stop (.rejected (.redefinition n))
        else if name == wordUndef then
          match theUndefinition rest with
          | .error v => .stop v
          | .ok n =>
            if !ctx.mayDefine f.place n then .stop (.undefined (.predefinedName n))
            else next { f with lines := ls } { σ with table := σ.table.erase n }
        else if name == wordInclude then .inclusion rest
        else if name == wordIf || name == wordIfdef || name == wordIfndef then .condition name rest
        else if name == wordElif then
          match f.conds with
          | .reading false :: cs =>
            next { f with lines := ls, conds := .skipping true false :: cs } σ
          | _ => .stop (.undefined .unbalancedConditional)
        else if name == wordElse then
          match f.conds with
          | .reading false :: cs =>
            if isBare wordElse l.tokens then
              next { f with lines := ls, conds := .skipping true true :: cs } σ
            else .stop (.undefined .nonDirective)
          | _ => .stop (.undefined .unbalancedConditional)
        else if name == wordEndif then
          match f.conds with
          | .reading _ :: cs =>
            if isBare wordEndif l.tokens then next { f with lines := ls, conds := cs } σ
            else .stop (.undefined .nonDirective)
          | _ => .stop (.undefined .unbalancedConditional)
        else if name == wordLine then .line rest
        else if name == wordError then .stop (.rejected .error)
        else if name == wordPragma then
          match thePragma rest with
          | .ok item => next { f with lines := ls } { σ with out := item :: σ.out }
          | .error v => .stop v
        else .stop (.undefined .nonDirective)

def Cond.opening (b : Bool) : Cond := if b then .reading false else .skipping false false

inductive Outcome where

  | output (items : List OutItem)

  | stoppedAt (v : Verdict)
  deriving DecidableEq, Repr

def State.outcome (σ : State) : Outcome :=
  match σ.stopped with
  | some v => .stoppedAt v
  | none => .output σ.out.reverse

def Context.of (inputs : Inputs) (opts : Options) (time : Time) : Context where
  reading := opts.reading
  fileSystem := inputs.fileSystem
  bracket := (opts.systemIncludes ++ inputs.installation.systemDirectories).map (·, true)
  builtins := inputs.installation.builtins
  includeLimit := inputs.installation.includeLimit
  intmaxWidth := inputs.installation.intmaxWidth
  time := time

def State.start (inputs : Inputs) (opts : Options) : State :=
  ⟨[], [], [.text ⟨[], true, 0⟩ inputs.installation.predefined,
    .preInclude inputs.installation.preInclude, .file ⟨opts.source, false, 0⟩], [], none⟩

end Q.Preprocessing

end

section
@[expose] public section

universe u v

namespace Q

theorem lawfulEqCmp_compareOn {α : Type u} {β : Type v} [Ord β] [Std.LawfulEqOrd β] (f : α → β)
    (injective : Function.Injective f) : Std.LawfulEqCmp (compareOn f) := sorry

end Q

end

section
@[expose] public section

universe u v

namespace Q

structure FSet (K : Type u) [Ord K] where

  toTreeSet : Std.ExtTreeSet K compare

namespace FSet

variable {K : Type u} [Ord K]

def empty : FSet K := ⟨∅⟩

instance : EmptyCollection (FSet K) := ⟨empty⟩

instance : Inhabited (FSet K) := ⟨empty⟩

@[simp] theorem empty_eq_emptyc : (empty : FSet K) = ∅ := sorry

variable [Std.TransOrd K]

def treeInsertIfNew {V : Type v} (t : Std.DTreeMap K (fun _ => V) compare) (k : K) (v : V) :
    Std.DTreeMap K (fun _ => V) compare :=
  letI : Ord K := ⟨compare⟩
  ⟨t.inner.insertIfNew! k v, t.wf.insertIfNew!⟩

theorem treeInsertIfNew_eq {V : Type v} (t : Std.DTreeMap K (fun _ => V) compare) (k : K)
    (v : V) : treeInsertIfNew t k v = t.insertIfNew k v := sorry

def treeErase {V : Type v} (t : Std.DTreeMap K (fun _ => V) compare) (k : K) :
    Std.DTreeMap K (fun _ => V) compare :=
  letI : Ord K := ⟨compare⟩
  ⟨t.inner.erase! k, t.wf.erase!⟩

theorem treeErase_eq {V : Type v} (t : Std.DTreeMap K (fun _ => V) compare) (k : K) :
    treeErase t k = t.erase k := sorry

def insert (s : FSet K) (k : K) : FSet K :=
  ⟨⟨⟨s.toTreeSet.inner.inner.lift (fun t => .mk (treeInsertIfNew t k ())) fun _ _ h => by
    rw [treeInsertIfNew_eq, treeInsertIfNew_eq]
    exact Std.ExtDTreeMap.sound (h.insertIfNew k ())⟩⟩⟩

def erase (s : FSet K) (k : K) : FSet K :=
  ⟨⟨⟨s.toTreeSet.inner.inner.lift (fun t => .mk (treeErase t k)) fun _ _ h => by
    rw [treeErase_eq, treeErase_eq]
    exact Std.ExtDTreeMap.sound (h.erase k)⟩⟩⟩

def contains (s : FSet K) (k : K) : Bool := s.toTreeSet.contains k

instance : Membership K (FSet K) := ⟨fun s k => k ∈ s.toTreeSet⟩

instance (s : FSet K) (k : K) : Decidable (k ∈ s) :=
  inferInstanceAs (Decidable (k ∈ s.toTreeSet))

instance : Singleton K (FSet K) := ⟨fun k => (∅ : FSet K).insert k⟩

instance : Insert K (FSet K) := ⟨fun k s => s.insert k⟩

def toList (s : FSet K) : List K := s.toTreeSet.toList

def ofList (l : List K) : FSet K :=
  letI : Ord K := ⟨compare⟩
  ⟨⟨⟨.mk ⟨(Std.DTreeMap.Internal.Impl.Const.insertManyIfNewUnit! .empty l).val,
    (Std.DTreeMap.Internal.Impl.Const.insertManyIfNewUnit! .empty l).2 .empty fun _ _ h => by
      simpa [Std.DTreeMap.Internal.Impl.insertIfNew_eq_insertIfNew!] using
        h.insertIfNew (h := h.balanced)⟩⟩⟩⟩

omit [Std.TransOrd K] in

theorem ofList_def (l : List K) : ofList l = ⟨Std.ExtTreeSet.ofList l compare⟩ := by
  apply congrArg FSet.mk
  apply congrArg Std.ExtTreeSet.mk
  apply congrArg Std.ExtTreeMap.mk
  apply congrArg Std.ExtDTreeMap.mk
  unfold Std.DTreeMap.Const.unitOfList
  congr 1
  exact (Std.DTreeMap.Internal.Impl.Const.insertManyIfNewUnit_eq_insertManyIfNewUnit! _).symm

def union (s t : FSet K) : FSet K := t.toList.foldl (fun acc k => acc.insert k) s

def filter (p : K → Bool) (s : FSet K) : FSet K :=
  s.toList.foldl (fun acc k => if p k then acc else acc.erase k) s

def inter (s t : FSet K) : FSet K := s.filter t.contains

def diff (s t : FSet K) : FSet K := t.toList.foldl (fun acc k => acc.erase k) s

instance : Union (FSet K) := ⟨union⟩

instance : Inter (FSet K) := ⟨inter⟩

instance : SDiff (FSet K) := ⟨diff⟩

def All (s : FSet K) (p : K → Prop) : Prop := ∀ k, k ∈ s → p k

instance : HasSubset (FSet K) := ⟨fun s t => ∀ k, k ∈ s → k ∈ t⟩

instance [Repr K] : Repr (FSet K) where
  reprPrec s prec := Repr.addAppParen ("Q.FSet.ofList " ++ repr s.toList) prec

section Laws

variable {s t : FSet K} {k a : K}

@[simp] theorem contains_eq_decide : s.contains k = decide (k ∈ s) := sorry

@[simp] theorem not_mem_empty : k ∉ (∅ : FSet K) := sorry

@[simp] theorem insert_eq_insert : (Insert.insert k s : FSet K) = s.insert k := sorry

@[simp] theorem mem_insert [Std.LawfulEqOrd K] : a ∈ s.insert k ↔ a = k ∨ a ∈ s := sorry

@[simp] theorem mem_singleton [Std.LawfulEqOrd K] : a ∈ ({k} : FSet K) ↔ a = k := sorry

@[simp] theorem mem_erase [Std.LawfulEqOrd K] : a ∈ s.erase k ↔ a ≠ k ∧ a ∈ s := sorry

@[simp] theorem mem_ofList [Std.LawfulEqOrd K] {l : List K} : k ∈ ofList l ↔ k ∈ l := sorry

@[simp] theorem mem_toList [Std.LawfulEqOrd K] : k ∈ s.toList ↔ k ∈ s := sorry

@[simp] theorem mem_union : k ∈ s ∪ t ↔ k ∈ s ∨ k ∈ t := sorry

@[simp] theorem mem_filter [Std.LawfulEqOrd K] {p : K → Bool} :
    k ∈ s.filter p ↔ k ∈ s ∧ p k = true := sorry

@[simp] theorem mem_inter [Std.LawfulEqOrd K] : k ∈ s ∩ t ↔ k ∈ s ∧ k ∈ t := sorry

@[simp] theorem mem_diff [Std.LawfulEqOrd K] : k ∈ s \ t ↔ k ∈ s ∧ k ∉ t := sorry

end Laws

variable [Std.LawfulEqOrd K]

omit [Std.LawfulEqOrd K] in

theorem toList_inj {s t : FSet K} : s.toList = t.toList ↔ s = t := by
  cases s
  cases t
  simp only [toList, mk.injEq]
  exact Std.ExtTreeSet.toList_inj

instance : DecidableEq (FSet K) := fun s t =>
  haveI : DecidableEq K := fun a b => decidable_of_iff (compare a b = .eq) Std.compare_eq_iff_eq
  decidable_of_iff (s.toList = t.toList) toList_inj

instance (s : FSet K) (p : K → Prop) [DecidablePred p] : Decidable (s.All p) :=
  decidable_of_iff (∀ k, k ∈ s.toList → p k) (by simp [All])

instance (s t : FSet K) : Decidable (s ⊆ t) :=
  decidable_of_iff (s.All (· ∈ t)) Iff.rfl

end FSet

end Q

end

section
@[expose] public section

namespace Q

structure Bits where

  count : Nat
  deriving DecidableEq, Repr, Inhabited

structure Bytes where

  count : Nat
  deriving DecidableEq, Repr, Inhabited

structure Align where

  count : Nat
  deriving DecidableEq, Repr, Inhabited

end Q

end

section
@[expose] public section

namespace Q

inductive RealFloatKind where

  | float

  | double

  | longDouble
  deriving DecidableEq, Repr, Inhabited

inductive LeadingSignificandBit where

  | implicit

  | explicit
  deriving DecidableEq, Repr, Inhabited

inductive EvaluationMethod where

  | toTheSemanticType

  | toDoubleAtNarrowerTypes

  | toLongDouble

  | indeterminable

  | implementationDefined (beyond : Nat)

  | unpredictable
  deriving DecidableEq, Repr, Inhabited

structure FloatFormat where

  size : Bytes

  align : Align

  precision : Bits

  exponentBits : Bits

  leadingBit : LeadingSignificandBit
  deriving DecidableEq, Repr, Inhabited

namespace FloatFormat

end FloatFormat

def interchangeFormat (size align precision exponentBits : Nat) : FloatFormat where
  size := ⟨size⟩
  align := ⟨align⟩
  precision := ⟨precision⟩
  exponentBits := ⟨exponentBits⟩
  leadingBit := .implicit

def binary32Aligned (align : Nat) : FloatFormat :=
  interchangeFormat 4 align 24 8

def binary32 : FloatFormat :=
  binary32Aligned 4

def binary64Aligned (align : Nat) : FloatFormat :=
  interchangeFormat 8 align 53 11

def binary64 : FloatFormat :=
  binary64Aligned 8

end Q

end

section
@[expose] public section

namespace Q

inductive CharSignedness where

  | signed

  | unsigned
  deriving DecidableEq, Repr, Inhabited

inductive SignedRepresentation where

  | twosComplement

  | onesComplement

  | signMagnitude
  deriving DecidableEq, Repr, Inhabited

inductive ByteOrder where

  | little

  | big
  deriving DecidableEq, Repr, Inhabited

inductive BitFieldUnits where

  | declaredType

  | undescribed
  deriving DecidableEq, Repr, Inhabited

inductive BitFieldOrder where

  | lowOrderFirst

  | highOrderFirst
  deriving DecidableEq, Repr, Inhabited

structure BitFieldLayout where

  units : BitFieldUnits

  order : BitFieldOrder

  plainIntIsSigned : Bool

  unnamedFieldsAlign : Bool

  admitsOtherIntegerTypes : Bool

  wideBitFieldsKeepTheirType : Bool
  deriving DecidableEq, Repr, Inhabited

inductive IntegerKind where

  | bool

  | char

  | signedChar

  | unsignedChar

  | short

  | unsignedShort

  | int

  | unsignedInt

  | long

  | unsignedLong

  | longLong

  | unsignedLongLong

  | int128

  | unsignedInt128
  deriving DecidableEq, Repr, Inhabited

structure IntegerPair where

  size : Bytes

  align : Align

  signedPrecision : Bits

  unsignedPrecision : Bits
  deriving DecidableEq, Repr, Inhabited

structure StdintRow where

  exact : Option IntegerKind

  least : IntegerKind

  fast : IntegerKind
  deriving DecidableEq, Repr, Inhabited

structure StdintTypes where

  eight : StdintRow

  sixteen : StdintRow

  thirtyTwo : StdintRow

  sixtyFour : StdintRow

  pointer : Option IntegerKind

  greatest : IntegerKind
  deriving DecidableEq, Repr, Inhabited

inductive VaListType where

  | characterPointer

  | systemVArray

  | aapcs64Structure

  | undescribed
  deriving DecidableEq, Repr, Inhabited

structure TimeTypes where

  clock : Option IntegerKind := none

  time : Option IntegerKind := none
  deriving DecidableEq, Repr, Inhabited

inductive ObjectFormat where

  | elf

  | machO

  | coff
  deriving DecidableEq, Repr, Inhabited

structure PriorityOrder where

  byPriority : Bool

  freeWithinAPriority : Bool

  lastSetsThePriority : Bool
  deriving DecidableEq, Repr, Inhabited

def PriorityOrder.unrecorded : PriorityOrder := ⟨false, false, false⟩

inductive CodeAddresses where

  | undescribed

  | shared (alignment : Align)

  | separate (alignment : Align)
  deriving DecidableEq, Repr, Inhabited

inductive VectorAlignment where

  | undescribed

  | toTheSizeAtMost (exponent : Nat)

  | toTheSize
  deriving DecidableEq, Repr, Inhabited

inductive PreferredAlignment where

  | undescribed

  | theRequired

  | stated (integers : List (IntegerKind × Align)) (floatings : List (RealFloatKind × Align))
  deriving DecidableEq, Repr, Inhabited

inductive StaticAlignment where

  | undescribed

  | theTypes

  | raisingAggregates (minimum : Align)
  deriving DecidableEq, Repr, Inhabited

inductive AtomicLayout where

  | unrecorded

  | ofAlignedScalars
  deriving DecidableEq, Repr, Inhabited

structure TargetAbi where

  charBit : Bits

  charSignedness : CharSignedness

  signedRepresentation : SignedRepresentation

  byteOrder : ByteOrder

  bitFields : BitFieldLayout

  booleanSize : Bytes

  booleanAlign : Align

  boolPaddingTraps : Bool := true

  charPair : IntegerPair

  shortPair : IntegerPair

  intPair : IntegerPair

  longPair : IntegerPair

  longLongPair : IntegerPair

  int128Pair : Option IntegerPair := none

  pointerSize : Bytes

  pointerAlign : Align

  wordSize : Option Bytes := none

  allocationAlignment : Align

  sizeType : IntegerKind

  pointerDifferenceType : IntegerKind

  floatFormat : FloatFormat

  doubleFormat : FloatFormat

  longDoubleFormat : FloatFormat

  evaluationMethod : EvaluationMethod

  wideCharType : IntegerKind

  externalNamePrefix : List Char

  ignoresCallingConventions : Bool

  constructorOrder : PriorityOrder

  destructorOrder : PriorityOrder

  multibyteMaximum : Nat

  sigAtomicType : IntegerKind

  wideIntType : IntegerKind

  stdintTypes : StdintTypes

  vaList : VaListType := .undescribed

  timeTypes : TimeTypes := {}

  inlineFunctions : List String := []

  headerOnlyFunctions : List String := []

  objectFormat : ObjectFormat

  codeAddresses : CodeAddresses

  vectorAlignment : VectorAlignment := .undescribed

  neonVectors : Bool := false

  preferredAlignment : PreferredAlignment := .undescribed

  staticAlignment : StaticAlignment := .undescribed

  atomicLayout : AtomicLayout := .unrecorded
  deriving DecidableEq, Repr, Inhabited

namespace IntegerKind

end IntegerKind

namespace TargetAbi

end TargetAbi

namespace TargetAbi

end TargetAbi

end Q

end

section
@[expose] public section

namespace Q

inductive ExecutionEnvironment where

  | hosted

  | freestanding
  deriving DecidableEq, Repr, Inhabited

inductive OutOfRangeSignedConversion where

  | modular

  | saturating
  deriving DecidableEq, Repr, Inhabited

inductive NegativeRightShift where

  | arithmetic

  | logical
  deriving DecidableEq, Repr, Inhabited

inductive EnumerationChoice where

  | alwaysInt

  | unsignedUnlessNegative
  deriving DecidableEq, Repr, Inhabited

inductive RoundingDirection where

  | toNearestTiesToEven

  | towardZero

  | towardPositive

  | towardNegative
  deriving DecidableEq, Repr, Inhabited

inductive FloatingConstantRounding where

  | nearest

  | nearestOrAdjacent
  deriving DecidableEq, Repr, Inhabited

inductive ExecutionCharacterSet where

  | ascii
  deriving DecidableEq, Repr, Inhabited

inductive ExtendedSourceCharacters where

  | undocumented

  | asciiGraphic
  deriving DecidableEq, Repr, Inhabited

inductive ZeroSizeAllocation where

  | null

  | unique
  deriving DecidableEq, Repr, Inhabited

inductive ZeroSizeReallocation where

  | asIfNonzero

  | undescribed
  deriving DecidableEq, Repr, Inhabited

inductive EndOfFile where

  | unrecorded

  | minusOne
  deriving DecidableEq, Repr, Inhabited

inductive CLocaleCharacters where

  | unrecorded

  | ascii

  | asciiOnly
  deriving DecidableEq, Repr, Inhabited

inductive SignedCharacterTests where

  | undefined

  | asUnsigned
  deriving DecidableEq, Repr, Inhabited

inductive CCollation where

  | unrecorded

  | asStrcmp
  deriving DecidableEq, Repr, Inhabited

inductive CTransformation where

  | unrecorded

  | asStrncpy
  deriving DecidableEq, Repr, Inhabited

structure CharacterHandling where

  endOfFile : EndOfFile := .unrecorded

  cLocale : CLocaleCharacters := .unrecorded

  signedCharacterTests : SignedCharacterTests := .undefined

  collation : CCollation := .unrecorded

  transformation : CTransformation := .unrecorded
  deriving DecidableEq, Repr, Inhabited

inductive PointerOutput where

  | unrecorded

  | alternateHexadecimal

  | alternateHexadecimalOrNil
  deriving DecidableEq, Repr, Inhabited

inductive DecimalRounding where

  | unrecorded

  | nearest
  deriving DecidableEq, Repr, Inhabited

inductive NonFiniteOutput where

  | unrecorded

  | infAndNan
  deriving DecidableEq, Repr, Inhabited

inductive FormatExtensions where

  | unrecorded

  | appleLibc

  | glibc

  | ucrt
  deriving DecidableEq, Repr, Inhabited

structure FormattedOutput where

  pointers : PointerOutput := .unrecorded

  decimals : DecimalRounding := .unrecorded

  nonFinite : NonFiniteOutput := .unrecorded

  extensions : FormatExtensions := .unrecorded
  deriving DecidableEq, Repr, Inhabited

inductive PointerIntegers where

  | unrecorded

  | addressBits
  deriving DecidableEq, Repr, Inhabited

inductive PointerRoundTrips where

  | unrecorded

  | sameObject
  deriving DecidableEq, Repr, Inhabited

inductive VolatileValues where

  | anyValue

  | lastStored
  deriving DecidableEq, Repr, Inhabited

inductive VolatileAssignments where

  | undescribed

  | theValueStored
  deriving DecidableEq, Repr, Inhabited

inductive VolatileAggregates where

  | undescribed

  | asAScalar
  deriving DecidableEq, Repr, Inhabited

inductive VolatileAccesses where

  | unrecorded

  | eachLvalueConversion (values : VolatileValues) (assignments : VolatileAssignments)
      (aggregates : VolatileAggregates)
  deriving DecidableEq, Repr, Inhabited

inductive WideCharacterSet where

  | unrecorded

  | utf32

  | utf16
  deriving DecidableEq, Repr, Inhabited

inductive NarrowSegmentsInWideLiterals where

  | basicOnly

  | asWide
  deriving DecidableEq, Repr, Inhabited

inductive MultiCharacterConstants where

  | unrecorded

  | shiftedIn
  deriving DecidableEq, Repr, Inhabited

inductive ComplexProducts where

  | unrecorded

  | annexGTables

  | annexGRecovery
  deriving DecidableEq, Repr, Inhabited

inductive FenvAccessDefault where

  | undescribed

  | off

  | on
  deriving DecidableEq, Repr, Inhabited

inductive LockFreeSizes where

  | toEight

  | unrecorded
  deriving DecidableEq, Repr, Inhabited

inductive TestAndSetValue where

  | one
  deriving DecidableEq, Repr, Inhabited

inductive LockExchange where

  | full

  | onlyOne
  deriving DecidableEq, Repr, Inhabited

structure AtomicChoices where

  lockFreeSizes : LockFreeSizes

  testAndSetValue : TestAndSetValue

  lockExchange : LockExchange
  deriving DecidableEq, Repr, Inhabited

structure ImplementationChoices where

  outOfRangeSignedConversion : OutOfRangeSignedConversion

  negativeRightShift : NegativeRightShift

  enumerations : EnumerationChoice

  roundingDirection : RoundingDirection

  floatingConstants : FloatingConstantRounding

  executionCharacters : ExecutionCharacterSet

  zeroSizeAllocation : ZeroSizeAllocation

  zeroSizeReallocation : ZeroSizeReallocation := .undescribed

  pointerIntegers : PointerIntegers

  volatileAccesses : VolatileAccesses := .unrecorded

  wideCharacters : WideCharacterSet := .unrecorded

  narrowSegmentsInWideLiterals : NarrowSegmentsInWideLiterals := .basicOnly

  multiCharacterConstants : MultiCharacterConstants := .unrecorded

  complexProducts : ComplexProducts := .unrecorded

  fenvAccessDefault : FenvAccessDefault := .undescribed

  atomics : Option AtomicChoices := none

  characterHandling : CharacterHandling := {}

  formattedOutput : FormattedOutput := {}

  extendedCharacters : ExtendedSourceCharacters := .undocumented

  pointerRoundTrips : PointerRoundTrips := .unrecorded

  executionEnvironment : ExecutionEnvironment := .hosted
  deriving DecidableEq, Repr, Inhabited

end Q

end

section
@[expose] public section

universe u

namespace Q

namespace FlatNarrows

variable {α : Type u} {top first second third : α}

end FlatNarrows

inductive OverflowCoverage where

  | gcc

  | clang
  deriving DecidableEq, Repr

inductive SignedOverflow where

  | undefined

  | wrapsTwosComplement (coverage : OverflowCoverage)

  | traps (coverage : OverflowCoverage)
  deriving DecidableEq, Repr, Inhabited

inductive SignedLeftShift where

  | undefined

  | twosComplementPattern
  deriving DecidableEq, Repr, Inhabited

inductive AliasingRules where

  | isoQ

  | clangRelaxations
  deriving DecidableEq, Repr, Inhabited

inductive AccessedObject where

  | isoQ

  | theDesignatedObject
  deriving DecidableEq, Repr, Inhabited

inductive FlexibleExtent where

  | isoQ

  | withinTheStorage
  deriving DecidableEq, Repr, Inhabited

inductive ReservedIdentifiers where

  | isoQ

  | unreserved
  deriving DecidableEq, Repr, Inhabited

inductive IndeterminateReads where

  | anyValue

  | undefined
  deriving DecidableEq, Repr, Inhabited

inductive MemberStores where

  | isoQ

  | ownMember
  deriving DecidableEq, Repr, Inhabited

inductive CharacterMemberSteps where

  | isoQ

  | asAnArray
  deriving DecidableEq, Repr, Inhabited

inductive StorageSteps where

  | isoQ

  | withinTheAllocation
  deriving DecidableEq, Repr, Inhabited

inductive StraddlingReads where

  | isoQ

  | asTheBytes
  deriving DecidableEq, Repr, Inhabited

inductive FlexibleRounding where

  | isoQ

  | unrounded
  deriving DecidableEq, Repr, Inhabited

inductive FloatContraction where

  | permitted

  | forbidden

  | acrossStatements
  deriving DecidableEq, Repr, Inhabited

inductive AnnexFConformance where

  | notClaimed

  | claimed
  deriving DecidableEq, Repr, Inhabited

structure DialectNarrowings where

  signedOverflow : SignedOverflow

  contraction : FloatContraction

  annexF : AnnexFConformance

  signedLeftShift : SignedLeftShift := .undefined

  aliasing : AliasingRules := .isoQ

  accessedObject : AccessedObject := .isoQ

  flexibleExtent : FlexibleExtent := .isoQ

  reservedIdentifiers : ReservedIdentifiers := .isoQ

  indeterminateReads : IndeterminateReads := .anyValue

  memberStores : MemberStores := .isoQ

  characterMemberSteps : CharacterMemberSteps := .isoQ

  storageSteps : StorageSteps := .isoQ

  straddlingReads : StraddlingReads := .isoQ

  flexibleRounding : FlexibleRounding := .isoQ
  deriving DecidableEq, Repr, Inhabited

namespace DialectNarrowings

end DialectNarrowings

inductive LanguageFeature where

  | statementExpressions

  | typeofOperator

  | autoType

  | omittedConditionalOperand

  | labelValues

  | localLabels

  | caseRanges

  | complexExtensions

  | gnuImaginaryConstants

  | anonymousMembers

  | anonymousMemberInitializers

  | taggedAnonymousMembers

  | zeroLengthArrays

  | trailingZeroLengthArrays

  | emptyStructures

  | noNamedMembers

  | objectOperandsAreNoConstants

  | unionCasts

  | designatorRanges

  | voidPointerArithmetic

  | int128

  | extraFloatingTypes

  | halfFloatingTypes

  | binaryConstants

  | alignofOperator

  | gnuAlignof

  | clangAlignof

  | clangGnuInline

  | gnuExtendedAlignments

  | gnuStatementExpressions

  | functionNameIdentifiers

  | prettyFunctionName

  | clangFunctionNames

  | forwardEnumerations

  | incompleteEnumerations

  | fixedUnderlyingEnumerations

  | wideEnumerators

  | gnuWideEnumerators

  | clangWideEnumerators

  | asmLabels

  | globalRegisterVariables

  | voidReturnExpressions

  | voidFunctionPointerConversions

  | threadLocal

  | gnuThreadLocal

  | staticAssertions

  | genericSelections

  | alignmentSpecifiers

  | noreturnSpecifier

  | atomicTypes

  | typedefRedefinitions

  | extraSemicolon

  | extraMemberSemicolons

  | gnuAttributes

  | vectorTypes

  | neonVectorTypes

  | vectorUnaryPlus

  | vectorSizeExpressions

  | vectorSubscriptBounds

  | declspec

  | gnuBuiltins

  | byteSwapBuiltins

  | carryBuiltins

  | narrowCarryBuiltins

  | expectBuiltin

  | unreachableBuiltin

  | trapBuiltin

  | constantPBuiltin

  | typesCompatibleBuiltin

  | chooseExpressionBuiltin

  | returnAddressBuiltin

  | frameAddressBuiltin

  | objectSizeBuiltin

  | hasAttributeBuiltin

  | bitCountBuiltins

  | overflowBuiltins

  | atomicBuiltins

  | c11AtomicBuiltins

  | gnuStdatomic

  | gnuVolatileSync

  | gnuVolatileAtomics

  | objectSizeCheckingBuiltins

  | vaArgPackBuiltin

  | gnuTagRedeclarations

  | linkerDefinedNames

  | shuffleBuiltin

  | msvcIntrinsics

  | basicAsm

  | extendedAsm

  | fileScopeAsm

  | nullabilityQualifiers

  | msvcSizedIntegers

  | callingConventions

  | unalignedQualifier

  | structuredExceptionFinally

  | structuredExceptions

  | emptyInitializerBraces

  | staticCompoundLiteralInitializers

  | aggregateMayAlias

  | packedEnumerations

  | nestedFlexibleStructures

  | trailingFlexibleStructures

  | zeroSizedMembers

  | flexibleArrayInitialization

  | flexibleUnionMembers

  | loneFlexibleMembers

  | imaginaryTypes

  | packPragma

  | escapeCharacter
  deriving DecidableEq, Repr, Inhabited

theorem LanguageFeature.ctorIdx_injective : Function.Injective LanguageFeature.ctorIdx := sorry

instance : Ord LanguageFeature := ⟨compareOn LanguageFeature.ctorIdx⟩

instance : Std.TransOrd LanguageFeature :=
  inferInstanceAs (Std.TransCmp (compareOn LanguageFeature.ctorIdx))

instance : Std.LawfulEqOrd LanguageFeature :=
  lawfulEqCmp_compareOn LanguageFeature.ctorIdx LanguageFeature.ctorIdx_injective

inductive BaseStandard where

  | q

  | c11
  deriving DecidableEq, Repr, Inhabited

structure Dialect extends narrowings : DialectNarrowings where

  standard : BaseStandard

  strictConformance : Bool

  language : FSet LanguageFeature

  unsettled : FSet LanguageFeature := ∅
  deriving Repr, Inhabited

namespace Dialect

theorem ext {self other : Dialect} (hnarrowings : self.narrowings = other.narrowings)
    (hstandard : self.standard = other.standard) (hlanguage : self.language = other.language)
    (hunsettled : self.unsettled = other.unsettled)
    (hstrict : self.strictConformance = other.strictConformance) :
    self = other := sorry

instance : DecidableEq Dialect := fun self other =>
  decidable_of_iff (self.narrowings = other.narrowings ∧ self.standard = other.standard ∧
      self.language = other.language ∧ self.unsettled = other.unsettled ∧
      self.strictConformance = other.strictConformance)
    ⟨fun ⟨hnarrowings, hstandard, hlanguage, hunsettled, hstrict⟩ =>
        ext hnarrowings hstandard hlanguage hunsettled hstrict,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

end Dialect

instance : Coe Dialect DialectNarrowings := ⟨Dialect.narrowings⟩

namespace Dialect

end Dialect

def isoQStrict : Dialect :=
  { signedOverflow := .undefined, contraction := .permitted, annexF := .notClaimed,
    standard := .q, strictConformance := true, language := ∅ }

def theSharedGnuForms : List LanguageFeature :=
  [.statementExpressions, .typeofOperator, .autoType, .omittedConditionalOperand, .labelValues,
    .localLabels, .caseRanges, .complexExtensions, .anonymousMembers,
    .anonymousMemberInitializers, .zeroLengthArrays,
    .emptyStructures, .noNamedMembers, .objectOperandsAreNoConstants, .unionCasts,
    .designatorRanges, .voidPointerArithmetic,
    .int128, .extraFloatingTypes, .halfFloatingTypes, .binaryConstants, .alignofOperator,
    .functionNameIdentifiers, .forwardEnumerations, .asmLabels, .globalRegisterVariables,
    .voidReturnExpressions, .voidFunctionPointerConversions, .threadLocal, .gnuThreadLocal,
    .staticAssertions, .genericSelections, .alignmentSpecifiers, .noreturnSpecifier,
    .atomicTypes, .typedefRedefinitions, .gnuAttributes, .vectorTypes, .gnuBuiltins,
    .byteSwapBuiltins, .carryBuiltins, .expectBuiltin, .unreachableBuiltin, .trapBuiltin,
    .constantPBuiltin, .typesCompatibleBuiltin, .chooseExpressionBuiltin, .returnAddressBuiltin,
    .frameAddressBuiltin, .objectSizeBuiltin, .objectSizeCheckingBuiltins, .bitCountBuiltins,
    .overflowBuiltins, .atomicBuiltins, .basicAsm, .extendedAsm, .fileScopeAsm,
    .emptyInitializerBraces, .extraSemicolon, .extraMemberSemicolons, .nestedFlexibleStructures,
    .flexibleUnionMembers,
    .loneFlexibleMembers, .fixedUnderlyingEnumerations, .wideEnumerators, .packPragma,
    .escapeCharacter, .gnuStatementExpressions, .gnuTagRedeclarations, .gnuVolatileAtomics,
    .linkerDefinedNames]

def clangGnu99 : Dialect :=
  { isoQStrict with
    aliasing := .clangRelaxations
    accessedObject := .theDesignatedObject
    flexibleExtent := .withinTheStorage
    memberStores := .ownMember
    characterMemberSteps := .asAnArray
    storageSteps := .withinTheAllocation
    straddlingReads := .asTheBytes
    flexibleRounding := .unrounded
    strictConformance := false
    language :=
      insert .vectorSizeExpressions (insert .vectorUnaryPlus (insert .c11AtomicBuiltins
        (insert .neonVectorTypes (insert .narrowCarryBuiltins (insert .callingConventions
          (insert .nullabilityQualifiers
            (FSet.ofList (.clangFunctionNames :: .clangWideEnumerators :: .clangGnuInline ::
              .clangAlignof :: theSharedGnuForms))))))))
    unsettled := FSet.ofList [.imaginaryTypes, .flexibleArrayInitialization] }

namespace FlagState

end FlagState

end Q

end

section
@[expose] public section

namespace Q

structure Platform where

  abi : TargetAbi

  choices : ImplementationChoices

  dialect : Dialect
  deriving Repr, Inhabited

namespace Platform

theorem ext {self other : Platform} (habi : self.abi = other.abi)
    (hchoices : self.choices = other.choices) (hdialect : self.dialect = other.dialect) :
    self = other := sorry

instance : DecidableEq Platform := fun self other =>
  decidable_of_iff
    (self.abi = other.abi ∧ self.choices = other.choices ∧ self.dialect = other.dialect)
    ⟨fun ⟨habi, hchoices, hdialect⟩ => ext habi hchoices hdialect, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

end Platform

end Q

end

section
@[expose] public section

namespace Q

def packedPairAligned (size precision align : Nat) : IntegerPair where
  size := ⟨size⟩
  align := ⟨align⟩
  signedPrecision := ⟨precision⟩
  unsignedPrecision := ⟨precision + 1⟩

def packedPair (size precision : Nat) : IntegerPair :=
  packedPairAligned size precision size

def appleStdintTypes (eightBitBytes wideLong : Bool) : StdintTypes where
  eight := ⟨if eightBitBytes then some .signedChar else none, .signedChar, .signedChar⟩
  sixteen := ⟨if eightBitBytes then some .short else none, .short, .short⟩
  thirtyTwo := ⟨if eightBitBytes then some .int else none, .int, .int⟩
  sixtyFour := ⟨if eightBitBytes then some .longLong else none, .longLong, .longLong⟩
  pointer := if eightBitBytes then some (if wideLong then .long else .longLong) else none
  greatest := if wideLong then .long else .longLong

def aarch64AppleDarwinVariant (charBit : Nat) (longPair : IntegerPair) : TargetAbi where
  charBit := ⟨charBit⟩
  charSignedness := .signed
  signedRepresentation := .twosComplement
  byteOrder := .little
  bitFields := ⟨.declaredType, .lowOrderFirst, true, false, true, true⟩
  booleanSize := ⟨1⟩
  booleanAlign := ⟨1⟩
  boolPaddingTraps := true
  charPair := packedPair 1 7
  shortPair := packedPair 2 15
  intPair := packedPair 4 31
  longPair := longPair
  longLongPair := packedPair 8 63
  int128Pair := some (packedPair 16 127)
  pointerSize := ⟨8⟩
  pointerAlign := ⟨8⟩
  allocationAlignment := ⟨16⟩
  sizeType := .unsignedLong
  pointerDifferenceType := .long
  floatFormat := binary32
  doubleFormat := binary64
  longDoubleFormat := binary64
  evaluationMethod := .toTheSemanticType
  wideCharType := .int
  externalNamePrefix := ['_']
  objectFormat := .machO
  codeAddresses := .shared ⟨4⟩
  ignoresCallingConventions := true
  constructorOrder :=
    { byPriority := false, freeWithinAPriority := true, lastSetsThePriority := false }
  destructorOrder := .unrecorded
  multibyteMaximum := 6
  sigAtomicType := .int
  wideIntType := .int
  stdintTypes := appleStdintTypes (charBit == 8) (decide (63 ≤ longPair.signedPrecision.count))
  vaList := .characterPointer
  vectorAlignment := .toTheSizeAtMost 4
  neonVectors := true
  preferredAlignment := .theRequired

def aarch64AppleDarwin : TargetAbi :=
  { aarch64AppleDarwinVariant 8 (packedPair 8 63) with atomicLayout := .ofAlignedScalars }

def appleClangChoices : ImplementationChoices where
  outOfRangeSignedConversion := .modular
  negativeRightShift := .arithmetic
  enumerations := .unsignedUnlessNegative
  roundingDirection := .toNearestTiesToEven
  floatingConstants := .nearest
  executionCharacters := .ascii
  zeroSizeAllocation := .unique
  zeroSizeReallocation := .asIfNonzero
  pointerIntegers := .addressBits
  volatileAccesses := .eachLvalueConversion .anyValue .theValueStored .undescribed
  wideCharacters := .utf32
  narrowSegmentsInWideLiterals := .asWide
  multiCharacterConstants := .shiftedIn
  complexProducts := .annexGRecovery
  fenvAccessDefault := .off
  atomics := some ⟨.toEight, .one, .full⟩
  characterHandling := { cLocale := .ascii }
  formattedOutput :=
    { pointers := .alternateHexadecimal, nonFinite := .infAndNan, extensions := .appleLibc }
  extendedCharacters := .asciiGraphic
  pointerRoundTrips := .sameObject

def aarch64AppleDarwinUnder (dialect : Dialect) : Platform where
  abi := aarch64AppleDarwin
  choices := appleClangChoices
  dialect := dialect

end Q

end

section
@[expose] public section

namespace Q.Preprocessing

open Q.Lexical

def tokensOf : List Item → List (TokenClass × List Char)
  | .token cls cs :: rest => (cls, cs) :: tokensOf rest
  | _ :: rest => tokensOf rest
  | [] => []

def isLineMarker : List Char → Bool
  | '#' :: ' ' :: d :: _ => isDigit d
  | _ => false

def pragmaPrefix : List Char := ['#', 'p', 'r', 'a', 'g', 'm', 'a']

end Q.Preprocessing

end

section
@[expose] public section

namespace Fe.Cpp

open Q.Lexical

def spanWith (ok : Option Char → Char → Bool) : Option Char → List Char → Nat
  | _, [] => 0
  | prev, c :: cs => if ok prev c then spanWith ok (some c) cs + 1 else 0

def lastOr (prev : Option Char) : List Char → Option Char
  | [] => prev
  | c :: cs => lastOr (some c) cs

def startsIdentifier (c : Char) : Bool :=
  isNondigit c || c == '\\' || c == '$' || isExtended c

def identifierOk (_ : Option Char) (c : Char) : Bool := isIdentifierChar c

def identifierBound : List Char → Nat
  | c :: cs => if startsIdentifier c then spanWith identifierOk none (c :: cs) else 0
  | [] => 0

def identifierCandidate (rest : List Char) : Option (List Char) :=
  match rest with
  | c :: _ =>
    if startsIdentifier c && c != '\\' && !(rest.take (identifierBound rest)).contains '\\' then
      some (rest.take (identifierBound rest))
    else none
  | [] => none

def largestUpTo (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then some 0 else none
  | n + 1 => if p (n + 1) then some (n + 1) else largestUpTo p n

def identifierOfLength (rest : List Char) (m : Nat) : Bool := 0 < m && isIdentifier (rest.take m)

def identifierLength (rest : List Char) : Nat :=
  if (rest.take (identifierBound rest)).contains '\\' then
    (largestUpTo (identifierOfLength rest) (identifierBound rest)).getD 0
  else identifierBound rest

def ucnIdentifierCandidate (rest : List Char) : Option (List Char) :=
  match rest with
  | c :: _ =>
    if startsIdentifier c && (rest.take (identifierBound rest)).contains '\\' then
      (largestUpTo (identifierOfLength rest) (identifierBound rest)).map (rest.take ·)
    else none
  | [] => none

def isExponentChar : Option Char → Bool
  | some c => c == 'e' || c == 'E' || c == 'p' || c == 'P'
  | none => false

def numberOk (prev : Option Char) (c : Char) : Bool :=
  isIdentifierChar c || c == '.' || ((c == '+' || c == '-') && isExponentChar prev)

def startsNumber : List Char → Bool
  | c :: d :: _ => isDigit c || (c == '.' && isDigit d)
  | [c] => isDigit c
  | [] => false

def numberBound (rest : List Char) : Nat :=
  if startsNumber rest then spanWith numberOk none rest else 0

def numberCandidate (rest : List Char) : Option (List Char) :=
  if startsNumber rest && !(rest.take (numberBound rest)).contains '\\' then
    some (rest.take (numberBound rest))
  else none

def numberOfLength (rest : List Char) (m : Nat) : Bool := 0 < m && isPPNumber (rest.take m)

def numberLength (rest : List Char) : Nat :=
  if (rest.take (numberBound rest)).contains '\\' then
    (largestUpTo (numberOfLength rest) (numberBound rest)).getD 0
  else numberBound rest

def ucnNumberCandidate (rest : List Char) : Option (List Char) :=
  if startsNumber rest && (rest.take (numberBound rest)).contains '\\' then
    (largestUpTo (numberOfLength rest) (numberBound rest)).map (rest.take ·)
  else none

mutual

def bodyLength (q : Char) : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if c = q then some 0
    else if c = '\n' then none
    else if c = '\\' then escapedLength q cs
    else (bodyLength q cs).map (· + 1)

def escapedLength (q : Char) : List Char → Option Nat
  | [] => none
  | d :: cs => if d = '\n' then none else (bodyLength q cs).map (· + 2)

end

def literalAt (q : Char) (nonempty : Bool) (p rest : List Char) : Nat :=
  if (p ++ [q]).isPrefixOf rest then
    match bodyLength q (rest.drop (p.length + 1)) with
    | some n => if nonempty && n == 0 then 0 else p.length + n + 2
    | none => 0
  else 0

def literalBound (q : Char) (nonempty : Bool) (ps : List (List Char)) (rest : List Char) : Nat :=
  ps.foldl (fun m p => max m (literalAt q nonempty p rest)) 0

def literalCandidateAt (q : Char) (nonempty : Bool) (p rest : List Char) : Option (List Char) :=
  if (p ++ [q]).isPrefixOf rest then
    match bodyLength q (rest.drop (p.length + 1)) with
    | some n => if nonempty && n == 0 then none else some (rest.take (p.length + n + 2))
    | none => none
  else none

def headerBodyLength (d : Char) : List Char → Option Nat
  | [] => none
  | c :: cs => if c = d then some 0 else if c = '\n' then none else
    (headerBodyLength d cs).map (· + 1)

def headerAt (d : Char) (x : List Char) : Nat :=
  match headerBodyLength d x with
  | some n => if n == 0 then 0 else n + 2
  | none => 0

def headerBound (hn : Bool) : List Char → Nat
  | c :: x =>
    if hn then
      if c = '<' then headerAt '>' x else if c = '"' then headerAt '"' x else 0
    else 0
  | [] => 0

def headerCandidateAt (c d : Char) (x : List Char) : Option (List Char) :=
  match headerBodyLength d x with
  | some n => if n == 0 then none else some (c :: x.take (n + 1))
  | none => none

def headerCandidate (hn : Bool) : List Char → Option (List Char)
  | c :: x =>
    if hn then
      if c = '<' then headerCandidateAt '<' '>' x
      else if c = '"' then headerCandidateAt '"' '"' x else none
    else none
  | [] => none

def punctuatorBound (rest : List Char) : Nat :=
  punctuators.foldl (fun m p => max m (if p.isPrefixOf rest then p.length else 0)) 0

def tokenBound (r : LexicalReading) (hn : Bool) (rest : List Char) : Nat :=
  max (identifierLength rest) (max (numberLength rest)
    (max (literalBound '\'' true (characterPrefixes r) rest)
      (max (literalBound '"' false (stringPrefixes r) rest)
        (max (headerBound hn rest) (max (punctuatorBound rest) 1)))))

def otherCandidate (r : LexicalReading) (hn : Bool) : List Char → List (TokenClass × List Char)
  | c :: _ =>
    if !(isNondigit c || isDigit c || c == '.') && decide (IsPPTokenOf r hn .other [c]) then
      [(.other, [c])]
    else []
  | [] => []

def candidates (r : LexicalReading) (hn : Bool) (rest : List Char) :
    List (TokenClass × List Char) :=
  ((identifierCandidate rest).map (.identifier, ·)).toList ++
    ((ucnIdentifierCandidate rest).map (.identifier, ·)).toList ++
    ((numberCandidate rest).map (.ppNumber, ·)).toList ++
    ((ucnNumberCandidate rest).map (.ppNumber, ·)).toList ++
    (characterPrefixes r).filterMap (fun p =>
      (literalCandidateAt '\'' true p rest).map (.characterConstant, ·)) ++
    (stringPrefixes r).filterMap (fun p =>
      (literalCandidateAt '"' false p rest).bind fun t =>
        if hn && decide (IsHeaderName t) then none else some (.stringLiteral, t)) ++
    ((headerCandidate hn rest).map (.headerName, ·)).toList ++
    punctuators.filterMap (fun p => if p.isPrefixOf rest then some (.punctuator, p) else none) ++
    otherCandidate r hn rest

def longestToken (r : LexicalReading) (hn : Bool) (rest : List Char) :
    Option (TokenClass × List Char) :=
  if r.rawStrings then none
  else (candidates r hn rest).find? fun x => x.2.length == tokenBound r hn rest

def closeComment : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c = '*' ∧ rest.head? = some '/' then some ([], rest.drop 1)
    else (closeComment rest).map fun x => (c :: x.1, x.2)

def lexItems (r : LexicalReading) (k : InputKind) :
    Nat → LineState → List Char → Option (List Item)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | n + 1, s, c :: rest =>
    if c = '\n' then (lexItems r k n .lineStart rest).map (.space '\n' :: ·)
    else if isBlank c then (lexItems r k n (s.afterBlank k rest) rest).map (.space c :: ·)
    else if k = .preprocessed ∧ s = .lineStart ∧ c = '#' then
      (lexItems r k n .lineStart (rest.dropWhile (· != '\n'))).map
        (.directive ('#' :: rest.takeWhile (· != '\n')) :: ·)
    else if k = .source ∧ c = '/' ∧ rest.head? = some '*' then
      match closeComment (rest.drop 1) with
      | some (body, after) =>
        (lexItems r k n s after).map (.comment ('/' :: '*' :: body ++ ['*', '/']) :: ·)
      | none => none
    else if k = .source ∧ c = '/' ∧ rest.head? = some '/' then
      (lexItems r k n s ((rest.drop 1).dropWhile (· != '\n'))).map
        (.comment ('/' :: '/' :: (rest.drop 1).takeWhile (· != '\n')) :: ·)
    else
      match longestToken r (s.headerNames k) (c :: rest) with
      | some (cls, tok) =>
        (lexItems r k n (s.afterTok k cls tok) ((c :: rest).drop tok.length)).map
          (.token cls tok :: ·)
      | none => none

end Fe.Cpp

end

section
@[expose] public section

namespace Fe.Cpp

open Q.Lexical Q.Preprocessing

def pastesLeft (r : LexicalReading) : Nat → List Seg → Option (Except Verdict (List Tok))
  | 0, _ => none
  | _ + 1, [] => some (.ok [])
  | n + 1, a :: .paste :: b :: post =>
    if a.isOperand && b.isOperand then
      match glue r a.tokens b.tokens with
      | .ok c => pastesLeft r n (.ops c :: post)
      | .error v => some (.error v)
    else none
  | n + 1, a :: post => if a.isOperand then (pastesLeft r n post).map (·.map (a.tokens ++ ·))
    else none

def pastes (r : LexicalReading) (segs : List Seg) : Option (Except Verdict (List Tok)) :=
  pastesLeft r (segs.length + 1) segs

def countPastes (segs : List Seg) : Nat := (segs.filter (!·.isOperand)).length

def segmentsChoose (segs : List Seg) : Bool := 2 ≤ countPastes segs || stringisesAnOperand segs

def builtinChooses (x : Tok) : Bool :=
  x.token.chars == wordDate || x.token.chars == wordTime ||
    (x.token.chars == wordLineMacro && x.spans)

mutual

def scan (ctx : MacroContext) (strict : Bool) : Nat → Bool → List (List Char) → List Elem →
    Option (Except Verdict (List Tok))
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some (.ok [])
  | n + 1, follows, active, .leave m :: rest => scan ctx strict n follows (active.erase m) rest
  | n + 1, follows, active, .tok x :: rest =>
    if x.token.cls != .identifier || x.painted then
      (scan ctx strict n follows active rest).map (·.map (x :: ·))
    else
      match ctx.table.lookup x.token.name with
      | none =>
        if x.token.chars == wordVaArgs then some (.error (.rejected .variableArgumentsName))
        else if ctx.builtins.contains x.token.chars && x.token.chars != wordPragmaOperator then
          if strict && builtinChooses x then none
          else
            match builtinTokens ctx x with
            | .ok ts =>
              (scan ctx strict n follows active rest).map
                (·.map (ts.map (fun t => ⟨t, false, x.spans⟩) ++ ·))
            | .error v => some (.error v)
        else (scan ctx strict n follows active rest).map (·.map (x :: ·))
      | some m =>
        if active.contains x.token.name then
          (scan ctx strict n follows active rest).map (·.map ({ x with painted := true } :: ·))
        else
          match m with
          | .objectLike repl =>
            match theSegments ctx.lexical false [] [] [] repl with
            | .error _ => none
            | .ok segs =>
              if strict && segmentsChoose segs then none
              else
                match pastes ctx.lexical segs with
                | none => none
                | some (.error v) => some (.error v)
                | some (.ok ts) =>
                  scan ctx strict n follows (x.token.name :: active) (replacedBy x false ts rest)
          | .functionLike ps variadic repl =>
            match nextToken rest with
            | some (passed, y, after) =>
              if y.token.isPunctuator ['('] then
                match invokes ctx strict n follows active x ps variadic repl passed after with
                | none => none
                | some (.error v) => some (.error v)
                | some (.ok (active', es)) => scan ctx strict n follows active' es
              else (scan ctx strict n follows active rest).map (·.map (x :: ·))
            | none => (scan ctx strict n follows active rest).map (·.map (x :: ·))

def invokes (ctx : MacroContext) (strict : Bool) : Nat → Bool → List (List Char) → Tok →
    List (List Char) → Bool → List PPToken → List (List Char) → List Elem →
    Option (Except Verdict (List (List Char) × List Elem))
  | 0, _, _, _, _, _, _, _, _ => none
  | n + 1, follows, active, x, ps, variadic, repl, passed, rest =>
    match prepareInvocation follows active x ps variadic passed rest with
    | .error v => some (.error v)
    | .ok p =>
      if strict && !p.passed.isEmpty then none
      else
        match arguments ctx strict n (p.passed.foldl List.erase active) (parameterNames ps variadic)
            repl p.arguments with
        | none => none
        | some (.error v) => some (.error v)
        | some (.ok outs) =>
          match theSegments ctx.lexical true (parameterNames ps variadic) p.arguments outs repl with
          | .error v => some (.error v)
          | .ok segs =>
            if strict && segmentsChoose segs then none
            else
              (pastes ctx.lexical segs).map (·.map fun ts =>
                (x.token.name :: p.passed.foldl List.erase active,
                  replacedBy x p.spans ts p.after))

def arguments (ctx : MacroContext) (strict : Bool) : Nat → List (List Char) → List (List Char) →
    List PPToken → List (List Tok) → Option (Except Verdict (List (List Tok)))
  | 0, _, _, _, _ => none
  | _ + 1, _, [], _, [] => some (.ok [])
  | n + 1, active, p :: ps, repl, arg :: args =>
    if expandsParameter p false repl then
      match scan ctx strict n false active (arg.map .tok ++ [.tok (endMark false)]) with
      | none => none
      | some (.error v) => some (.error v)
      | some (.ok out) =>
        if out.any (·.token.isWord wordPragmaOperator) then
          some (.error (.unread .pragmaOperatorInAnArgument))
        else (arguments ctx strict n active ps repl args).map (·.map (out :: ·))
    else (arguments ctx strict n active ps repl args).map (·.map ([] :: ·))
  | _ + 1, _, _, _, _ => none

end

def pragmaOperators (r : LexicalReading) : List PPToken → Option (Except Verdict (List OutItem))
  | [] => some (.ok [])
  | t :: rest =>
    if t.isWord wordPragmaOperator then
      match rest with
      | lp :: s :: rp :: rest' =>
        if lp.isPunctuator ['('] && s.cls == .stringLiteral && rp.isPunctuator [')'] then
          match destringise s.chars with
          | some cs =>
            match lexItems r .source (cs.length + 1) .afterToken cs with
            | some items =>
              match thePragma (theTokensOfItems items) with
              | .ok item => (pragmaOperators r rest').map (·.map (item :: ·))
              | .error v => some (.error v)
            | none => none
          | none => some (.error (.undefined .pragmaOperatorForm))
        else some (.error (.undefined .pragmaOperatorForm))
      | _ => some (.error (.undefined .pragmaOperatorForm))
    else (pragmaOperators r rest).map (·.map (.token t :: ·))

def expand (ctx : MacroContext) (strict : Bool) (fuel : Nat) (follows : Bool) (ts : List PPToken) :
    Option (Except Verdict (List OutItem)) :=
  match scan ctx strict fuel follows [] (ts.map (.tok ∘ fresh)) with
  | none => none
  | some (.error v) => some (.error v)
  | some (.ok out) => pragmaOperators ctx.lexical (out.map (·.token))

def condition (ctx : MacroContext) (strict : Bool) (width fuel : Nat) (name : List Char)
    (ts : List PPToken) :
    Option (Except Verdict Bool) :=
  if name == wordIfdef then some ((theIfdefName ts).map ctx.defines)
  else if name == wordIfndef then some ((theIfdefName ts).map (!ctx.defines ·))
  else if name == wordIf || name == wordElif then
    match replaceDefined ctx ts with
    | .error v => some (.error v)
    | .ok ds =>
      match scan ctx strict fuel false [] (ds.map (.tok ∘ fresh)) with
      | none => none
      | some (.error v) => some (.error v)
      | some (.ok out) =>
        some (if out.any (·.token.isWord wordDefined) then .error (.undefined .definedForm)
          else theTruth width (out.map (·.token)))
  else none

end Fe.Cpp

end

section
@[expose] public section

namespace Fe.Cpp

open Q.Lexical Q.Preprocessing

def fileLines (r : Reading) (bytes : List UInt8) : Option (Except Verdict (List SourceLine)) :=
  match numberedCharacters r bytes with
  | .error v => some (.error v)
  | .ok ncs =>
    match lexItems r.lexical .source (ncs.length + 1) .lineStart (ncs.map (·.1)) with
    | none => none
    | some items =>
      some (if holdsABadIdentifier items then .error (.unread .identifierCharacters)
        else if holdsAStrayQuote items then .error (.undefined .strayQuote)
        else .ok (linesOf (ncs.map (·.2)) items))

def includeName (ctx : MacroContext) (strict : Bool) (fuel : Nat) (ts : List PPToken) :
    Option (Except Verdict (Bool × List Char)) :=
  match scan ctx strict fuel false [] (ts.map (.tok ∘ fresh)) with
  | none => none
  | some (.error v) => some (.error v)
  | some (.ok out) => some (theHeaderName (out.map (·.token)))

def lineDirective (ctx : MacroContext) (strict : Bool) (fuel : Nat) (ts : List PPToken) :
    Option (Except Verdict (Nat × Option (List Char))) :=
  match scan ctx strict fuel false [] (ts.map (.tok ∘ fresh)) with
  | none => none
  | some (.error v) => some (.error v)
  | some (.ok out) => some (theLineOperands (out.map (·.token)))

def frameStep (ctx : Context) (strict : Bool) (fuel : Nat) (t : Table) (f : Frame)
    (fs : List Frame) (ps : List Pending) (o : List OutItem) : Option State :=
  match f.lines with
  | [] =>
    if f.conds = [] then some ⟨t, fs, ps, o, none⟩
    else some ⟨t, f :: fs, ps, o, some (.undefined .unbalancedConditional)⟩
  | l :: ls =>
    if f.skipping then
      match skipAction f.conds l.tokens with
      | .conds cs => some ⟨t, { f with lines := ls, conds := cs } :: fs, ps, o, none⟩
      | .stop v => some ⟨t, f :: fs, ps, o, some v⟩
      | .elif cs =>
        (condition (ctx.macros t f) strict ctx.intmaxWidth fuel wordElif (l.tokens.drop 2)).map
          fun res => (State.mk t (f :: fs) ps o none).resolve res fun b =>
            ⟨t, { f with lines := ls, conds := if b then .reading false :: cs else f.conds } :: fs,
              ps, o, none⟩
    else if isDirectiveLine l.tokens then
      match directiveAction ctx ⟨t, f :: fs, ps, o, none⟩ f fs ls l with
      | .done σ' => some σ'
      | .stop v => some ⟨t, f :: fs, ps, o, some v⟩
      | .condition name ts =>
        (condition (ctx.macros t f) strict ctx.intmaxWidth fuel name ts).map fun res =>
          (State.mk t (f :: fs) ps o none).resolve res fun b =>
            ⟨t, { f with lines := ls, conds := Cond.opening b :: f.conds } :: fs, ps, o, none⟩
      | .inclusion ts =>
        match includeName (ctx.macros t f) strict fuel ts with
        | none => none
        | some (.error v) => some ⟨t, f :: fs, ps, o, some v⟩
        | some (.ok (angled, name)) =>
          match ctx.includeTarget f.place angled name with
          | .error v => some ⟨t, f :: fs, ps, o, some v⟩
          | .ok (p, bytes) =>
            (fileLines ctx.reading bytes).map fun res =>
              (State.mk t (f :: fs) ps o none).resolve res fun lines =>
                ⟨t, Frame.opening p lines :: { f with lines := ls } :: fs, ps, o, none⟩
      | .line ts =>
        (lineDirective (ctx.macros t f) strict fuel ts).map fun res =>
          (State.mk t (f :: fs) ps o none).resolve res fun (n, name?) =>
            ⟨t, { f with
                lines := ls
                delta := (n : Int) - (l.ends + 1 : Nat)
                name := name?.getD f.name } :: fs, ps, o, none⟩
    else
      (expand (ctx.macros t f) strict fuel
          (!((l :: ls).dropWhile (!isDirectiveLine ·.tokens)).isEmpty)
          (((l :: ls).takeWhile (!isDirectiveLine ·.tokens)).flatMap (·.tokens))).map fun res =>
        (State.mk t (f :: fs) ps o none).resolve res fun items =>
          ⟨t, { f with lines := (l :: ls).dropWhile (!isDirectiveLine ·.tokens) } :: fs, ps,
            items.reverse ++ o, none⟩

def step (ctx : Context) (strict : Bool) (fuel : Nat) : State → Option State
  | ⟨_, _, _, _, some _⟩ => none
  | ⟨_, [], [], _, none⟩ => none
  | ⟨t, [], .text p bytes :: ps, o, none⟩ =>
    (fileLines ctx.reading bytes).map fun res =>
      (State.mk t [] ps o none).resolve res fun lines => ⟨t, [Frame.opening p lines], ps, o, none⟩
  | ⟨t, [], .file p :: ps, o, none⟩ =>
    match ctx.fileSystem.files.lookup p.path with
    | none => some ⟨t, [], ps, o, some (.unread (.fileSystem p.path))⟩
    | some bytes =>
      (fileLines ctx.reading bytes).map fun res =>
        (State.mk t [] ps o none).resolve res fun lines =>
          ⟨t, [Frame.opening p lines], ps, o, none⟩
  | ⟨t, [], .preInclude name :: ps, o, none⟩ =>
    match search ctx.fileSystem name ctx.bracket with
    | .ok (path, sys) =>
      match ctx.fileSystem.files.lookup path with
      | none => none
      | some bytes =>
        (fileLines ctx.reading bytes).map fun res =>
          (State.mk t [] ps o none).resolve res fun lines =>
            ⟨t, [Frame.opening ⟨path, sys, 1⟩ lines], ps, o, none⟩
    | .error v =>
      if v = .rejected (.headerNotFound name) then some ⟨t, [], ps, o, none⟩
      else some ⟨t, [], ps, o, some v⟩
  | ⟨t, f :: fs, ps, o, none⟩ => frameStep ctx strict fuel t f fs ps o

def isFinal (σ : State) : Bool := σ.stopped.isSome || (σ.frames.isEmpty && σ.pending.isEmpty)

def run (ctx : Context) (strict : Bool) (fuel : Nat) : Nat → State → Option State
  | 0, _ => none
  | n + 1, σ =>
    if isFinal σ then some σ
    else
      match step ctx strict fuel σ with
      | none => none
      | some σ₁ => run ctx strict fuel n σ₁

def preprocess (fuel : Nat) (inputs : Inputs) (strict : Bool := false) : Option Outcome :=
  match Options.of inputs.arguments with
  | none => some (.stoppedAt (.unread .commandLine))
  | some opts =>
    (run (Context.of inputs opts inputs.time) strict fuel fuel (State.start inputs opts)).map
      (·.outcome)

def rendersItems (r : LexicalReading) : List Item → List OutItem → Bool
  | [], [] => true
  | .space _ :: items, out => rendersItems r items out
  | .directive cs :: items, out =>
    if isLineMarker cs then rendersItems r items out
    else
      match out with
      | .pragma ts :: out' =>
        if cs.take 7 == pragmaPrefix && ((cs.drop 7).head?.all isBlank) then
          match lexItems r .preprocessed ((cs.drop 7).length + 1) .afterToken (cs.drop 7) with
          | some pitems =>
            tokensOf pitems == ts.map (fun t => (t.cls, t.chars)) && rendersItems r items out'
          | none => false
        else false
      | _ => false
  | .token cls cs :: items, .token t :: out =>
    t.cls == cls && t.chars == cs && rendersItems r items out
  | _, _ => false

end Fe.Cpp

end

section
@[expose] public section

namespace Fe.Cert

open Q Fe.Lexer

def hexDigitOf (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else none

def hexRun : List UInt8 → List Nat × List UInt8
  | b :: r =>
    match hexDigitOf b with
    | some v =>
      match hexRun r with
      | (vs, r') => (v :: vs, r')
    | none => ([], b :: r)
  | [] => ([], [])

def closesQuotes : Option UInt8 → List UInt8 → Bool
  | quote, [] => quote.isNone
  | quote, c :: r =>
    if c == 10 then quote.isNone
    else
      match quote with
      | none => if c == 34 || c == 39 then closesQuotes (some c) r else closesQuotes none r
      | some q =>
        if c == q then closesQuotes none r
        else if c == 92 then
          match r with
          | d :: r' => d != 10 && closesQuotes (some q) r'
          | [] => false
        else closesQuotes (some q) r

end Fe.Cert

end

section
@[expose] public section

namespace Fe.S1

def bytesOf : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => (n % 256).toUInt8 :: bytesOf k (n / 256)

def unchunk : List (Nat × Nat) → List UInt8
  | [] => []
  | (k, n) :: rest => bytesOf k n ++ unchunk rest

end Fe.S1

end

section
@[expose] public section

namespace Fe.Cert

open Fe.Lexer
open Q.Lexical (encodeUtf8 encodeChar Lexes LexicalReading Item TokenClass IsLongest IsPPTokenOf
  LineState IsIdentifier IsPPNumber IsCharacterConstant IsStringLiteral IsLiteralBody
  IsIdentifierNondigit punctuators characterPrefixes stringPrefixes)

def beginsAtQuote (q : Char) (cs : List Char) : Bool :=
  cs.head? == some q || (cs.head? == some 'L' && cs.tail.head? == some q)

def departs (item : Item) (after : Option Char) : Bool :=
  match item with
  | .token cls cs =>
    (cls == .ppNumber && (cs.head? == some '.' || after == some '\'')) ||
      (cls == .characterConstant && !beginsAtQuote '\'' cs) ||
      (cls == .stringLiteral && !beginsAtQuote '"' cs) ||
      (cls == .other && (cs == ['\''] || cs == ['"']))
  | _ => false

def firstChar? (items : List Item) : Option Char := items.head?.bind fun item => item.chars.head?

def noDepartures : List Item → Bool
  | [] => true
  | item :: items => !departs item (firstChar? items) && noDepartures items

section Classes

variable {r : LexicalReading} {tok rest : List Char}

end Classes

end Fe.Cert

end

section
@[expose] public section

namespace Fe.Cpp

open Q.Lexical Q.Preprocessing

def markersClose (is : List Item) : Bool :=
  is.all fun
    | .directive cs => !isLineMarker cs || Cert.closesQuotes none (encodeUtf8 cs.tail)
    | _ => true

def rendersForTheCertificate (r : LexicalReading) (items : List OutItem) (text : List UInt8) :
    Bool :=
  match sourceCharacters? text with
  | none => false
  | some cs =>
    match lexItems r .preprocessed (cs.length + 1) .lineStart cs with
    | none => false
    | some is => rendersItems r is items && Cert.noDepartures is && markersClose is

def renderedForTheCertificate (r : LexicalReading) (text : List UInt8) : Outcome → Bool
  | .output items => rendersForTheCertificate r items text
  | .stoppedAt _ => false

end Fe.Cpp

end

section
@[expose] public section

namespace Fe.Generated.Cpp.Br

set_option maxRecDepth 100000

def file0_0 : List UInt8 :=
[47, 42, 32, 83, 116, 101, 101, 108, 32, 116, 104, 114, 101, 97, 100, 32, 83, 50, 58, 32, 96, 105,
 110, 116, 32, 109, 97, 105, 110, 40, 118, 111, 105, 100, 41, 32, 123, 32, 114, 101, 116, 117, 114,
 110, 32, 109, 108, 107, 95, 98, 97, 114, 114, 101, 116, 116, 95, 114, 101, 100, 117, 99, 101, 40,
 52, 48, 48, 48, 41, 59, 32, 125, 96, 32, 97, 102, 116, 101, 114, 32, 109, 108, 107, 101, 109, 45,
 110, 97, 116, 105, 118, 101, 39, 115, 10, 32, 32, 32, 96, 109, 108, 107, 95, 98, 97, 114, 114,
 101, 116, 116, 95, 114, 101, 100, 117, 99, 101, 96, 44, 32, 101, 120, 116, 114, 97, 99, 116, 101,
 100, 32, 102, 114, 111, 109, 32, 109, 108, 107, 101, 109, 47, 115, 114, 99, 47, 112, 111, 108,
 121, 46, 99, 32, 98, 121, 32, 101, 120, 116, 114, 97, 99, 116, 46, 115, 104, 44, 32, 119, 105,
 116, 104, 32, 116, 104, 101, 32, 109, 97, 99, 114, 111, 115, 32, 105, 116, 32, 117, 115, 101, 115,
 10, 32, 32, 32, 100, 101, 102, 105, 110, 101, 100, 32, 97, 115, 32, 109, 108, 107, 101, 109, 45,
 110, 97, 116, 105, 118, 101, 32, 100, 101, 102, 105, 110, 101, 115, 32, 116, 104, 101, 109, 32,
 105, 110, 32, 97, 32, 67, 57, 57, 32, 98, 117, 105, 108, 100, 32, 119, 105, 116, 104, 111, 117,
 116, 32, 100, 101, 98, 117, 103, 103, 105, 110, 103, 58, 32, 77, 76, 75, 95, 73, 78, 76, 73, 78,
 69, 32, 97, 115, 32, 96, 105, 110, 108, 105, 110, 101, 96, 10, 32, 32, 32, 40, 115, 121, 115, 46,
 104, 41, 44, 32, 96, 95, 95, 99, 111, 110, 116, 114, 97, 99, 116, 95, 95, 40, 120, 41, 96, 32, 97,
 115, 32, 110, 111, 116, 104, 105, 110, 103, 32, 40, 99, 98, 109, 99, 46, 104, 41, 44, 32, 109,
 108, 107, 95, 97, 115, 115, 101, 114, 116, 95, 97, 98, 115, 95, 98, 111, 117, 110, 100, 32, 97,
 115, 32, 96, 100, 111, 32, 123, 125, 32, 119, 104, 105, 108, 101, 32, 40, 48, 41, 96, 10, 32, 32,
 32, 40, 100, 101, 98, 117, 103, 46, 104, 41, 44, 32, 97, 110, 100, 32, 116, 104, 101, 32, 112, 97,
 114, 97, 109, 101, 116, 101, 114, 115, 32, 111, 102, 32, 112, 97, 114, 97, 109, 115, 46, 104, 46,
 32, 42, 47, 10, 35, 105, 110, 99, 108, 117, 100, 101, 32, 60, 115, 116, 100, 105, 110, 116, 46,
 104, 62, 10, 35, 105, 110, 99, 108, 117, 100, 101, 32, 60, 115, 116, 114, 105, 110, 103, 46, 104,
 62, 10, 35, 100, 101, 102, 105, 110, 101, 32, 77, 76, 75, 95, 73, 78, 76, 73, 78, 69, 32, 105,
 110, 108, 105, 110, 101, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 99, 111, 110, 116, 114,
 97, 99, 116, 95, 95, 40, 120, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 109, 108, 107, 95, 97,
 115, 115, 101, 114, 116, 95, 97, 98, 115, 95, 98, 111, 117, 110, 100, 40, 112, 116, 114, 44, 32,
 108, 101, 110, 44, 32, 118, 97, 108, 117, 101, 95, 97, 98, 115, 95, 98, 100, 41, 32, 92, 10, 32,
 32, 100, 111, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
 32, 32, 32, 32, 92, 10, 32, 32, 123, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 92, 10, 32, 32, 125, 32, 119, 104, 105, 108, 101, 32,
 40, 48, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 77, 76, 75, 69, 77, 95, 81, 32, 51, 51, 50,
 57, 10, 35, 100, 101, 102, 105, 110, 101, 32, 77, 76, 75, 69, 77, 95, 81, 95, 72, 65, 76, 70, 32,
 40, 40, 77, 76, 75, 69, 77, 95, 81, 32, 43, 32, 49, 41, 32, 47, 32, 50, 41, 10, 35, 105, 110, 99,
 108, 117, 100, 101, 32, 34, 98, 97, 114, 114, 101, 116, 116, 95, 114, 101, 100, 117, 99, 101, 46,
 105, 110, 99, 34, 10, 105, 110, 116, 32, 109, 97, 105, 110, 40, 118, 111, 105, 100, 41, 32, 123,
 32, 114, 101, 116, 117, 114, 110, 32, 109, 108, 107, 95, 98, 97, 114, 114, 101, 116, 116, 95, 114,
 101, 100, 117, 99, 101, 40, 52, 48, 48, 48, 41, 59, 32, 125, 10]

def file0 : List UInt8 :=
  List.flatten [file0_0]

def file1_0 : List UInt8 :=
[47, 42, 32, 67, 111, 112, 121, 114, 105, 103, 104, 116, 32, 40, 67, 41, 32, 49, 57, 57, 49, 45,
 50, 48, 50, 49, 32, 70, 114, 101, 101, 32, 83, 111, 102, 116, 119, 97, 114, 101, 32, 70, 111, 117,
 110, 100, 97, 116, 105, 111, 110, 44, 32, 73, 110, 99, 46, 10, 32, 32, 32, 84, 104, 105, 115, 32,
 102, 105, 108, 101, 32, 105, 115, 32, 112, 97, 114, 116, 32, 111, 102, 32, 116, 104, 101, 32, 71,
 78, 85, 32, 67, 32, 76, 105, 98, 114, 97, 114, 121, 46, 10, 10, 32, 32, 32, 84, 104, 101, 32, 71,
 78, 85, 32, 67, 32, 76, 105, 98, 114, 97, 114, 121, 32, 105, 115, 32, 102, 114, 101, 101, 32, 115,
 111, 102, 116, 119, 97, 114, 101, 59, 32, 121, 111, 117, 32, 99, 97, 110, 32, 114, 101, 100, 105,
 115, 116, 114, 105, 98, 117, 116, 101, 32, 105, 116, 32, 97, 110, 100, 47, 111, 114, 10, 32, 32,
 32, 109, 111, 100, 105, 102, 121, 32, 105, 116, 32, 117, 110, 100, 101, 114, 32, 116, 104, 101,
 32, 116, 101, 114, 109, 115, 32, 111, 102, 32, 116, 104, 101, 32, 71, 78, 85, 32, 76, 101, 115,
 115, 101, 114, 32, 71, 101, 110, 101, 114, 97, 108, 32, 80, 117, 98, 108, 105, 99, 10, 32, 32, 32,
 76, 105, 99, 101, 110, 115, 101, 32, 97, 115, 32, 112, 117, 98, 108, 105, 115, 104, 101, 100, 32,
 98, 121, 32, 116, 104, 101, 32, 70, 114, 101, 101, 32, 83, 111, 102, 116, 119, 97, 114, 101, 32,
 70, 111, 117, 110, 100, 97, 116, 105, 111, 110, 59, 32, 101, 105, 116, 104, 101, 114, 10, 32, 32,
 32, 118, 101, 114, 115, 105, 111, 110, 32, 50, 46, 49, 32, 111, 102, 32, 116, 104, 101, 32, 76,
 105, 99, 101, 110, 115, 101, 44, 32, 111, 114, 32, 40, 97, 116, 32, 121, 111, 117, 114, 32, 111,
 112, 116, 105, 111, 110, 41, 32, 97, 110, 121, 32, 108, 97, 116, 101, 114, 32, 118, 101, 114, 115,
 105, 111, 110, 46, 10, 10, 32, 32, 32, 84, 104, 101, 32, 71, 78, 85, 32, 67, 32, 76, 105, 98, 114,
 97, 114, 121, 32, 105, 115, 32, 100, 105, 115, 116, 114, 105, 98, 117, 116, 101, 100, 32, 105,
 110, 32, 116, 104, 101, 32, 104, 111, 112, 101, 32, 116, 104, 97, 116, 32, 105, 116, 32, 119, 105,
 108, 108, 32, 98, 101, 32, 117, 115, 101, 102, 117, 108, 44, 10, 32, 32, 32, 98, 117, 116, 32, 87,
 73, 84, 72, 79, 85, 84, 32, 65, 78, 89, 32, 87, 65, 82, 82, 65, 78, 84, 89, 59, 32, 119, 105, 116,
 104, 111, 117, 116, 32, 101, 118, 101, 110, 32, 116, 104, 101, 32, 105, 109, 112, 108, 105, 101,
 100, 32, 119, 97, 114, 114, 97, 110, 116, 121, 32, 111, 102, 10, 32, 32, 32, 77, 69, 82, 67, 72,
 65, 78, 84, 65, 66, 73, 76, 73, 84, 89, 32, 111, 114, 32, 70, 73, 84, 78, 69, 83, 83, 32, 70, 79,
 82, 32, 65, 32, 80, 65, 82, 84, 73, 67, 85, 76, 65, 82, 32, 80, 85, 82, 80, 79, 83, 69, 46, 32,
 32, 83, 101, 101, 32, 116, 104, 101, 32, 71, 78, 85, 10, 32, 32, 32, 76, 101, 115, 115, 101, 114,
 32, 71, 101, 110, 101, 114, 97, 108, 32, 80, 117, 98, 108, 105, 99, 32, 76, 105, 99, 101, 110,
 115, 101, 32, 102, 111, 114, 32, 109, 111, 114, 101, 32, 100, 101, 116, 97, 105, 108, 115, 46, 10,
 10, 32, 32, 32, 89, 111, 117, 32, 115, 104, 111, 117, 108, 100, 32, 104, 97, 118, 101, 32, 114,
 101, 99, 101, 105, 118, 101, 100, 32, 97, 32, 99, 111, 112, 121, 32, 111, 102, 32, 116, 104, 101,
 32, 71, 78, 85, 32, 76, 101, 115, 115, 101, 114, 32, 71, 101, 110, 101, 114, 97, 108, 32, 80, 117,
 98, 108, 105, 99, 10, 32, 32, 32, 76, 105, 99, 101, 110, 115, 101, 32, 97, 108, 111, 110, 103, 32,
 119, 105, 116, 104, 32, 116, 104, 101, 32, 71, 78, 85, 32, 67, 32, 76, 105, 98, 114, 97, 114, 121,
 59, 32, 105, 102, 32, 110, 111, 116, 44, 32, 115, 101, 101, 10, 32, 32, 32, 60, 104, 116, 116,
 112, 115, 58, 47, 47, 119, 119, 119, 46, 103, 110, 117, 46, 111, 114, 103, 47, 108, 105, 99, 101,
 110, 115, 101, 115, 47, 62, 46, 32, 32, 42, 47, 10, 10, 35, 105, 102, 110, 100, 101, 102, 9, 95,
 83, 84, 68, 67, 95, 80, 82, 69, 68, 69, 70, 95, 72, 10, 35, 100, 101, 102, 105, 110, 101, 9, 95,
 83, 84, 68, 67, 95, 80, 82, 69, 68, 69, 70, 95, 72, 9, 49, 10, 10, 47, 42, 32, 84, 104, 105, 115,
 32, 104, 101, 97, 100, 101, 114, 32, 105, 115, 32, 115, 101, 112, 97, 114, 97, 116, 101, 32, 102,
 114, 111, 109, 32, 102, 101, 97, 116, 117, 114, 101, 115, 46, 104, 32, 115, 111, 32, 116, 104, 97,
 116, 32, 116, 104, 101, 32, 99, 111, 109, 112, 105, 108, 101, 114, 32, 99, 97, 110, 10, 32, 32,
 32, 105, 110, 99, 108, 117, 100, 101, 32, 105, 116, 32, 105, 109, 112, 108, 105, 99, 105, 116,
 108, 121, 32, 97, 116, 32, 116, 104, 101, 32, 115, 116, 97, 114, 116, 32, 111, 102, 32, 101, 118,
 101, 114, 121, 32, 99, 111, 109, 112, 105, 108, 97, 116, 105, 111, 110, 46, 32, 32, 73, 116, 32,
 109, 117, 115, 116, 10, 32, 32, 32, 110, 111, 116, 32, 105, 116, 115, 101, 108, 102, 32, 105, 110,
 99, 108, 117, 100, 101, 32, 60, 102, 101, 97, 116, 117, 114, 101, 115, 46, 104, 62, 32, 111, 114,
 32, 97, 110, 121, 32, 111, 116, 104, 101, 114, 32, 104, 101, 97, 100, 101, 114, 32, 116, 104, 97,
 116, 32, 105, 110, 99, 108, 117, 100, 101, 115, 10, 32, 32, 32, 60, 102, 101, 97, 116, 117, 114,
 101, 115, 46, 104, 62, 32, 98, 101, 99, 97, 117, 115, 101, 32, 116, 104, 101, 32, 105, 109, 112,
 108, 105, 99, 105, 116, 32, 105, 110, 99, 108, 117, 100, 101, 32, 99, 111, 109, 101, 115, 32, 98,
 101, 102, 111, 114, 101, 32, 97, 110, 121, 32, 102, 101, 97, 116, 117, 114, 101, 10, 32, 32, 32,
 116, 101, 115, 116, 32, 109, 97, 99, 114, 111, 115, 32, 116, 104, 97, 116, 32, 109, 97, 121, 32,
 98, 101, 32, 100, 101, 102, 105, 110, 101, 100, 32, 105, 110, 32, 97, 32, 115, 111, 117, 114, 99,
 101, 32, 102, 105, 108, 101, 32, 98, 101, 102, 111, 114, 101, 32, 105, 116, 32, 102, 105, 114,
 115, 116, 10, 32, 32, 32, 101, 120, 112, 108, 105, 99, 105, 116, 108, 121, 32, 105, 110, 99, 108,
 117, 100, 101, 115, 32, 97, 32, 115, 121, 115, 116, 101, 109, 32, 104, 101, 97, 100, 101, 114, 46,
 32, 32, 71, 67, 67, 32, 107, 110, 111, 119, 115, 32, 116, 104, 101, 32, 110, 97, 109, 101, 32,
 111, 102, 32, 116, 104, 105, 115, 10, 32, 32, 32, 104, 101, 97, 100, 101, 114, 32, 105, 110, 32,
 111, 114, 100, 101, 114, 32, 116, 111, 32, 112, 114, 101, 105, 110, 99, 108, 117, 100, 101, 32,
 105, 116, 46, 32, 32, 42, 47, 10, 10, 47, 42, 32, 103, 108, 105, 98, 99, 39, 115, 32, 105, 110,
 116, 101, 110, 116, 32, 105, 115, 32, 116, 111, 32, 115, 117, 112, 112, 111, 114, 116, 32, 116,
 104, 101, 32, 73, 69, 67, 32, 53, 53, 57, 32, 109, 97, 116, 104, 32, 102, 117, 110, 99, 116, 105,
 111, 110, 97, 108, 105, 116, 121, 44, 32, 114, 101, 97, 108, 10, 32, 32, 32, 97, 110, 100, 32, 99,
 111, 109, 112, 108, 101, 120, 46, 32, 32, 73, 102, 32, 116, 104, 101, 32, 71, 67, 67, 32, 40, 52,
 46, 57, 32, 97, 110, 100, 32, 108, 97, 116, 101, 114, 41, 32, 112, 114, 101, 100, 101, 102, 105,
 110, 101, 100, 32, 109, 97, 99, 114, 111, 115, 10, 32, 32, 32, 115, 112, 101, 99, 105, 102, 121,
 105, 110, 103, 32, 99, 111, 109, 112, 105, 108, 101, 114, 32, 105, 110, 116, 101, 110, 116, 32,
 97, 114, 101, 32, 97, 118, 97, 105, 108, 97, 98, 108, 101, 44, 32, 117, 115, 101, 32, 116, 104,
 101, 109, 32, 116, 111, 32, 100, 101, 116, 101, 114, 109, 105, 110, 101, 10, 32, 32, 32, 119, 104,
 101, 116, 104, 101, 114, 32, 116, 104, 101, 32, 111, 118, 101, 114, 97, 108, 108, 32, 105, 110,
 116, 101, 110, 116, 32, 105, 115, 32, 116, 111, 32, 115, 117, 112, 112, 111, 114, 116, 32, 116,
 104, 101, 115, 101, 32, 102, 101, 97, 116, 117, 114, 101, 115, 59, 32, 111, 116, 104, 101, 114,
 119, 105, 115, 101, 44, 10, 32, 32, 32, 112, 114, 101, 115, 117, 109, 101, 32, 97, 110, 32, 111,
 108, 100, 101, 114, 32, 99, 111, 109, 112, 105, 108, 101, 114, 32, 104, 97, 115, 32, 105, 110,
 116, 101, 110, 116, 32, 116, 111, 32, 115, 117, 112, 112, 111, 114, 116, 32, 116, 104, 101, 115,
 101, 32, 102, 101, 97, 116, 117, 114, 101, 115, 32, 97, 110, 100, 10, 32, 32, 32, 100, 101, 102,
 105, 110, 101, 32, 116, 104, 101, 115, 101, 32, 109, 97, 99, 114, 111, 115, 32, 98, 121, 32, 100,
 101, 102, 97, 117, 108, 116, 46, 32, 32, 42, 47, 10, 10, 35, 105, 102, 100, 101, 102, 32, 95, 95,
 71, 67, 67, 95, 73, 69, 67, 95, 53, 53, 57, 10, 35, 32, 105, 102, 32, 95, 95, 71, 67, 67, 95, 73,
 69, 67, 95, 53, 53, 57, 32, 62, 32, 48, 10, 35, 32, 32, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 83, 84, 68, 67, 95, 73, 69, 67, 95, 53, 53, 57, 95, 95, 9, 9, 49, 10, 35, 32, 101, 110, 100, 105,
 102, 10, 35, 101, 108, 115, 101, 10, 35, 32, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 84, 68,
 67, 95, 73, 69, 67, 95, 53, 53, 57, 95, 95, 9, 9, 49, 10, 35, 101, 110, 100, 105, 102, 10, 10, 35,
 105, 102, 100, 101, 102, 32, 95, 95, 71, 67, 67, 95, 73, 69, 67, 95, 53, 53, 57, 95, 67, 79, 77,
 80, 76, 69, 88, 10, 35, 32, 105, 102, 32, 95, 95, 71, 67, 67, 95, 73, 69, 67, 95, 53, 53, 57, 95,
 67, 79, 77, 80, 76, 69, 88, 32, 62, 32, 48, 10, 35, 32, 32, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 83, 84, 68, 67, 95, 73, 69, 67, 95, 53, 53, 57, 95, 67, 79, 77, 80, 76, 69, 88, 95, 95, 9, 49,
 10, 35, 32, 101, 110, 100, 105, 102, 10, 35, 101, 108, 115, 101, 10, 35, 32, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 83, 84, 68, 67, 95, 73, 69, 67, 95, 53, 53, 57, 95, 67, 79, 77, 80, 76, 69,
 88, 95, 95, 9, 49, 10, 35, 101, 110, 100, 105, 102, 10, 10, 47, 42, 32, 119, 99, 104, 97, 114, 95,
 116, 32, 117, 115, 101, 115, 32, 85, 110, 105, 99, 111, 100, 101, 32, 49, 48, 46, 48, 46, 48, 46,
 32, 32, 86, 101, 114, 115, 105, 111, 110, 32, 49, 48, 46, 48, 32, 111, 102, 32, 116, 104, 101, 32,
 85, 110, 105, 99, 111, 100, 101, 32, 83, 116, 97, 110, 100, 97, 114, 100, 32, 105, 115, 10, 32,
 32, 32, 115, 121, 110, 99, 104, 114, 111, 110, 105, 122, 101, 100, 32, 119, 105, 116, 104, 32, 73,
 83, 79, 47, 73, 69, 67, 32, 49, 48, 54, 52, 54, 58, 50, 48, 49, 55, 44, 32, 102, 105, 102, 116,
 104, 32, 101, 100, 105, 116, 105, 111, 110, 44, 32, 112, 108, 117, 115, 10, 32, 32, 32, 116, 104,
 101, 32, 102, 111, 108, 108, 111, 119, 105, 110, 103, 32, 97, 100, 100, 105, 116, 105, 111, 110,
 115, 32, 102, 114, 111, 109, 32, 65, 109, 101, 110, 100, 109, 101, 110, 116, 32, 49, 32, 116, 111,
 32, 116, 104, 101, 32, 102, 105, 102, 116, 104, 32, 101, 100, 105, 116, 105, 111, 110, 58, 10, 32,
 32, 32, 45, 32, 53, 54, 32, 101, 109, 111, 106, 105, 32, 99, 104, 97, 114, 97, 99, 116, 101, 114,
 115, 10, 32, 32, 32, 45, 32, 50, 56, 53, 32, 104, 101, 110, 116, 97, 105, 103, 97, 110, 97, 10,
 32, 32, 32, 45, 32, 51, 32, 97, 100, 100, 105, 116, 105, 111, 110, 97, 108, 32, 90, 97, 110, 97,
 98, 97, 122, 97, 114, 32, 83, 113, 117, 97, 114, 101, 32, 99, 104, 97, 114, 97, 99, 116, 101, 114,
 115, 32, 42, 47, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 84, 68, 67, 95, 73, 83, 79,
 95, 49, 48, 54, 52, 54, 95, 95, 9, 9, 50, 48, 49, 55, 48, 54, 76, 10, 10, 35, 101, 110, 100, 105,
 102, 10]

def file1 : List UInt8 :=
  List.flatten [file1_0]

def file2_0 : List UInt8 :=
[47, 42, 32, 84, 104, 101, 32, 60, 115, 116, 100, 105, 110, 116, 46, 104, 62, 32, 100, 101, 99,
 108, 97, 114, 97, 116, 105, 111, 110, 115, 32, 76, 101, 97, 110, 83, 101, 109, 97, 110, 116, 105,
 99, 115, 67, 57, 57, 69, 120, 97, 109, 112, 108, 101, 115, 46, 77, 108, 107, 101, 109, 46, 66, 97,
 115, 105, 99, 46, 116, 104, 101, 72, 101, 97, 100, 101, 114, 115, 32, 116, 114, 97, 110, 115, 99,
 114, 105, 98, 101, 115, 44, 10, 32, 32, 32, 97, 115, 32, 68, 97, 114, 119, 105, 110, 39, 115, 32,
 104, 101, 97, 100, 101, 114, 115, 32, 119, 114, 105, 116, 101, 32, 116, 104, 101, 109, 46, 32, 42,
 47, 10, 116, 121, 112, 101, 100, 101, 102, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 99,
 104, 97, 114, 32, 117, 105, 110, 116, 56, 95, 116, 59, 10, 116, 121, 112, 101, 100, 101, 102, 32,
 117, 110, 115, 105, 103, 110, 101, 100, 32, 115, 104, 111, 114, 116, 32, 117, 105, 110, 116, 49,
 54, 95, 116, 59, 10, 116, 121, 112, 101, 100, 101, 102, 32, 117, 110, 115, 105, 103, 110, 101,
 100, 32, 105, 110, 116, 32, 117, 105, 110, 116, 51, 50, 95, 116, 59, 10, 116, 121, 112, 101, 100,
 101, 102, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 108, 111, 110, 103, 32, 108, 111, 110,
 103, 32, 117, 105, 110, 116, 54, 52, 95, 116, 59, 10, 116, 121, 112, 101, 100, 101, 102, 32, 115,
 104, 111, 114, 116, 32, 105, 110, 116, 49, 54, 95, 116, 59, 10, 116, 121, 112, 101, 100, 101, 102,
 32, 105, 110, 116, 32, 105, 110, 116, 51, 50, 95, 116, 59, 10]

def file2 : List UInt8 :=
  List.flatten [file2_0]

def file3_0 : List UInt8 :=
[47, 42, 32, 84, 104, 101, 32, 60, 115, 116, 114, 105, 110, 103, 46, 104, 62, 32, 100, 101, 99,
 108, 97, 114, 97, 116, 105, 111, 110, 115, 32, 76, 101, 97, 110, 83, 101, 109, 97, 110, 116, 105,
 99, 115, 67, 57, 57, 69, 120, 97, 109, 112, 108, 101, 115, 46, 77, 108, 107, 101, 109, 46, 66, 97,
 115, 105, 99, 46, 116, 104, 101, 72, 101, 97, 100, 101, 114, 115, 32, 116, 114, 97, 110, 115, 99,
 114, 105, 98, 101, 115, 46, 32, 42, 47, 10, 35, 105, 110, 99, 108, 117, 100, 101, 32, 60, 115,
 116, 100, 100, 101, 102, 46, 104, 62, 10, 118, 111, 105, 100, 32, 42, 109, 101, 109, 99, 112, 121,
 40, 118, 111, 105, 100, 32, 42, 44, 32, 99, 111, 110, 115, 116, 32, 118, 111, 105, 100, 32, 42,
 44, 32, 115, 105, 122, 101, 95, 116, 41, 59, 10, 118, 111, 105, 100, 32, 42, 109, 101, 109, 115,
 101, 116, 40, 118, 111, 105, 100, 32, 42, 44, 32, 105, 110, 116, 44, 32, 115, 105, 122, 101, 95,
 116, 41, 59, 10]

def file3 : List UInt8 :=
  List.flatten [file3_0]

def file4_0 : List UInt8 :=
[47, 42, 32, 84, 104, 101, 32, 60, 115, 116, 100, 100, 101, 102, 46, 104, 62, 32, 100, 101, 99,
 108, 97, 114, 97, 116, 105, 111, 110, 32, 76, 101, 97, 110, 83, 101, 109, 97, 110, 116, 105, 99,
 115, 67, 57, 57, 69, 120, 97, 109, 112, 108, 101, 115, 46, 77, 108, 107, 101, 109, 46, 66, 97,
 115, 105, 99, 46, 116, 104, 101, 72, 101, 97, 100, 101, 114, 115, 32, 116, 114, 97, 110, 115, 99,
 114, 105, 98, 101, 115, 46, 32, 42, 47, 10, 116, 121, 112, 101, 100, 101, 102, 32, 117, 110, 115,
 105, 103, 110, 101, 100, 32, 108, 111, 110, 103, 32, 115, 105, 122, 101, 95, 116, 59, 10]

def file4 : List UInt8 :=
  List.flatten [file4_0]

def file5_0 : List UInt8 :=
[115, 116, 97, 116, 105, 99, 32, 77, 76, 75, 95, 73, 78, 76, 73, 78, 69, 32, 105, 110, 116, 49, 54,
 95, 116, 32, 109, 108, 107, 95, 98, 97, 114, 114, 101, 116, 116, 95, 114, 101, 100, 117, 99, 101,
 40, 105, 110, 116, 49, 54, 95, 116, 32, 97, 41, 10, 95, 95, 99, 111, 110, 116, 114, 97, 99, 116,
 95, 95, 40, 10, 32, 32, 101, 110, 115, 117, 114, 101, 115, 40, 114, 101, 116, 117, 114, 110, 95,
 118, 97, 108, 117, 101, 32, 62, 32, 45, 77, 76, 75, 69, 77, 95, 81, 95, 72, 65, 76, 70, 32, 38,
 38, 32, 114, 101, 116, 117, 114, 110, 95, 118, 97, 108, 117, 101, 32, 60, 32, 77, 76, 75, 69, 77,
 95, 81, 95, 72, 65, 76, 70, 41, 10, 41, 10, 123, 10, 32, 32, 47, 42, 32, 66, 97, 114, 114, 101,
 116, 116, 32, 114, 101, 100, 117, 99, 116, 105, 111, 110, 32, 97, 112, 112, 114, 111, 120, 105,
 109, 97, 116, 101, 115, 10, 32, 32, 32, 42, 32, 96, 96, 96, 10, 32, 32, 32, 42, 32, 32, 32, 32,
 32, 114, 111, 117, 110, 100, 40, 97, 47, 77, 76, 75, 69, 77, 95, 81, 41, 10, 32, 32, 32, 42, 32,
 32, 32, 61, 32, 114, 111, 117, 110, 100, 40, 97, 42, 40, 50, 94, 78, 47, 77, 76, 75, 69, 77, 95,
 81, 41, 41, 47, 50, 94, 78, 41, 10, 32, 32, 32, 42, 32, 32, 126, 61, 32, 114, 111, 117, 110, 100,
 40, 97, 42, 114, 111, 117, 110, 100, 40, 50, 94, 78, 47, 77, 76, 75, 69, 77, 95, 81, 41, 47, 50,
 94, 78, 41, 10, 32, 32, 32, 42, 32, 96, 96, 96, 10, 32, 32, 32, 42, 32, 72, 101, 114, 101, 44, 32,
 119, 101, 32, 112, 105, 99, 107, 32, 78, 61, 50, 54, 46, 10, 32, 32, 32, 42, 47, 10, 32, 32, 99,
 111, 110, 115, 116, 32, 105, 110, 116, 51, 50, 95, 116, 32, 109, 97, 103, 105, 99, 32, 61, 32, 50,
 48, 49, 53, 57, 59, 32, 47, 42, 32, 99, 104, 101, 99, 107, 45, 109, 97, 103, 105, 99, 58, 32, 50,
 48, 49, 53, 57, 32, 61, 61, 32, 114, 111, 117, 110, 100, 40, 50, 94, 50, 54, 32, 47, 32, 77, 76,
 75, 69, 77, 95, 81, 41, 32, 42, 47, 10, 10, 32, 32, 47, 42, 10, 32, 32, 32, 42, 32, 80, 79, 82,
 84, 65, 66, 73, 76, 73, 84, 89, 58, 32, 82, 105, 103, 104, 116, 45, 115, 104, 105, 102, 116, 32,
 111, 110, 32, 97, 32, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 101, 103, 101, 114, 32,
 105, 115, 10, 32, 32, 32, 42, 32, 105, 109, 112, 108, 101, 109, 101, 110, 116, 97, 116, 105, 111,
 110, 45, 100, 101, 102, 105, 110, 101, 100, 32, 102, 111, 114, 32, 110, 101, 103, 97, 116, 105,
 118, 101, 32, 108, 101, 102, 116, 32, 97, 114, 103, 117, 109, 101, 110, 116, 46, 10, 32, 32, 32,
 42, 32, 72, 101, 114, 101, 44, 32, 119, 101, 32, 97, 115, 115, 117, 109, 101, 32, 105, 116, 39,
 115, 32, 115, 105, 103, 110, 45, 112, 114, 101, 115, 101, 114, 118, 105, 110, 103, 32, 34, 97,
 114, 105, 116, 104, 109, 101, 116, 105, 99, 34, 32, 115, 104, 105, 102, 116, 32, 114, 105, 103,
 104, 116, 46, 10, 32, 32, 32, 42, 32, 83, 101, 101, 32, 40, 67, 57, 57, 32, 54, 46, 53, 46, 55,
 32, 40, 53, 41, 41, 10, 32, 32, 32, 42, 47, 10, 32, 32, 99, 111, 110, 115, 116, 32, 105, 110, 116,
 51, 50, 95, 116, 32, 116, 32, 61, 32, 40, 109, 97, 103, 105, 99, 32, 42, 32, 97, 32, 43, 32, 40,
 40, 105, 110, 116, 51, 50, 95, 116, 41, 49, 32, 60, 60, 32, 50, 53, 41, 41, 32, 62, 62, 32, 50,
 54, 59, 10, 10, 32, 32, 47, 42, 10, 32, 32, 32, 42, 32, 116, 32, 105, 115, 32, 105, 110, 32, 45,
 49, 48, 32, 46, 46, 32, 43, 49, 48, 44, 32, 115, 111, 32, 119, 101, 32, 110, 101, 101, 100, 32,
 51, 50, 45, 98, 105, 116, 32, 109, 97, 116, 104, 32, 116, 111, 10, 32, 32, 32, 42, 32, 101, 118,
 97, 108, 117, 97, 116, 101, 32, 116, 32, 42, 32, 77, 76, 75, 69, 77, 95, 81, 32, 97, 110, 100, 32,
 116, 104, 101, 32, 115, 117, 98, 115, 101, 113, 117, 101, 110, 116, 32, 115, 117, 98, 116, 114,
 97, 99, 116, 105, 111, 110, 10, 32, 32, 32, 42, 47, 10, 32, 32, 105, 110, 116, 49, 54, 95, 116,
 32, 114, 101, 115, 32, 61, 32, 40, 105, 110, 116, 49, 54, 95, 116, 41, 40, 97, 32, 45, 32, 116,
 32, 42, 32, 77, 76, 75, 69, 77, 95, 81, 41, 59, 10, 10, 32, 32, 109, 108, 107, 95, 97, 115, 115,
 101, 114, 116, 95, 97, 98, 115, 95, 98, 111, 117, 110, 100, 40, 38, 114, 101, 115, 44, 32, 49, 44,
 32, 77, 76, 75, 69, 77, 95, 81, 95, 72, 65, 76, 70, 41, 59, 10, 32, 32, 114, 101, 116, 117, 114,
 110, 32, 114, 101, 115, 59, 10, 125, 10]

def file5 : List UInt8 :=
  List.flatten [file5_0]

def predefined_0 : List UInt8 :=
[35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 84, 68, 67, 95, 95, 32, 49, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 83, 84, 68, 67, 95, 86, 69, 82, 83, 73, 79, 78, 95, 95, 32, 49,
 57, 57, 57, 48, 49, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 84, 68, 67, 95, 72,
 79, 83, 84, 69, 68, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85,
 67, 95, 95, 32, 49, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85, 67, 95, 77,
 73, 78, 79, 82, 95, 95, 32, 53, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85, 67,
 95, 80, 65, 84, 67, 72, 76, 69, 86, 69, 76, 95, 95, 32, 48, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 86, 69, 82, 83, 73, 79, 78, 95, 95, 32, 34, 49, 49, 46, 53, 46, 48, 32, 50, 48, 50,
 52, 48, 55, 49, 57, 32, 40, 82, 101, 100, 32, 72, 97, 116, 32, 49, 49, 46, 53, 46, 48, 45, 53, 41,
 34, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85, 67, 95, 82, 72, 95, 82, 69, 76,
 69, 65, 83, 69, 95, 95, 32, 53, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 84, 79, 77,
 73, 67, 95, 82, 69, 76, 65, 88, 69, 68, 32, 48, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 65, 84, 79, 77, 73, 67, 95, 83, 69, 81, 95, 67, 83, 84, 32, 53, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 65, 84, 79, 77, 73, 67, 95, 65, 67, 81, 85, 73, 82, 69, 32, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 65, 84, 79, 77, 73, 67, 95, 82, 69, 76, 69, 65, 83, 69, 32, 51,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 84, 79, 77, 73, 67, 95, 65, 67, 81, 95, 82,
 69, 76, 32, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 84, 79, 77, 73, 67, 95, 67,
 79, 78, 83, 85, 77, 69, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 73, 78, 73,
 84, 69, 95, 77, 65, 84, 72, 95, 79, 78, 76, 89, 95, 95, 32, 48, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 76, 80, 54, 52, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 80, 54,
 52, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95,
 73, 78, 84, 95, 95, 32, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79,
 70, 95, 76, 79, 78, 71, 95, 95, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73,
 90, 69, 79, 70, 95, 76, 79, 78, 71, 95, 76, 79, 78, 71, 95, 95, 32, 56, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 83, 72, 79, 82, 84, 95, 95, 32, 50, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 70, 76, 79, 65, 84, 95, 95,
 32, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 68, 79, 85,
 66, 76, 69, 95, 95, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79,
 70, 95, 76, 79, 78, 71, 95, 68, 79, 85, 66, 76, 69, 95, 95, 32, 49, 54, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 83, 73, 90, 69, 95, 84, 95, 95, 32, 56, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 67, 72, 65, 82, 95, 66, 73, 84, 95, 95, 32, 56, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 66, 73, 71, 71, 69, 83, 84, 95, 65, 76, 73, 71, 78,
 77, 69, 78, 84, 95, 95, 32, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 79, 82, 68,
 69, 82, 95, 76, 73, 84, 84, 76, 69, 95, 69, 78, 68, 73, 65, 78, 95, 95, 32, 49, 50, 51, 52, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 79, 82, 68, 69, 82, 95, 66, 73, 71, 95, 69, 78, 68,
 73, 65, 78, 95, 95, 32, 52, 51, 50, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 79, 82,
 68, 69, 82, 95, 80, 68, 80, 95, 69, 78, 68, 73, 65, 78, 95, 95, 32, 51, 52, 49, 50, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 66, 89, 84, 69, 95, 79, 82, 68, 69, 82, 95, 95, 32, 95, 95,
 79, 82, 68, 69, 82, 95, 76, 73, 84, 84, 76, 69, 95, 69, 78, 68, 73, 65, 78, 95, 95, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 79, 65, 84, 95, 87, 79, 82, 68, 95, 79, 82, 68, 69,
 82, 95, 95, 32, 95, 95, 79, 82, 68, 69, 82, 95, 76, 73, 84, 84, 76, 69, 95, 69, 78, 68, 73, 65,
 78, 95, 95, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 80, 79,
 73, 78, 84, 69, 82, 95, 95, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85,
 67, 95, 69, 88, 69, 67, 85, 84, 73, 79, 78, 95, 67, 72, 65, 82, 83, 69, 84, 95, 78, 65, 77, 69,
 32, 34, 85, 84, 70, 45, 56, 34, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85, 67,
 95, 87, 73, 68, 69, 95, 69, 88, 69, 67, 85, 84, 73, 79, 78, 95, 67, 72, 65, 82, 83, 69, 84, 95,
 78, 65, 77, 69, 32, 34, 85, 84, 70, 45, 51, 50, 76, 69, 34, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 83, 73, 90, 69, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103, 32, 117, 110, 115,
 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 80,
 84, 82, 68, 73, 70, 70, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 87, 67, 72, 65, 82, 95, 84, 89, 80, 69, 95, 95, 32,
 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 87, 73, 78, 84, 95, 84, 89, 80, 69, 95, 95, 32, 117, 110, 115, 105, 103, 110, 101,
 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 77, 65, 88,
 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 85, 73, 78, 84, 77, 65, 88, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110,
 103, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 67, 72, 65, 82, 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 115, 104, 111, 114,
 116, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 67, 72, 65, 82, 51, 50, 95, 84, 89, 80, 69, 95, 95, 32, 117, 110, 115, 105,
 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73,
 71, 95, 65, 84, 79, 77, 73, 67, 95, 84, 89, 80, 69, 95, 95, 32, 105, 110, 116, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 56, 95, 84, 89, 80, 69, 95, 95, 32, 115, 105, 103,
 110, 101, 100, 32, 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84,
 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 115, 104, 111, 114, 116, 32, 105, 110, 116, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 51, 50, 95, 84, 89, 80, 69, 95, 95, 32, 105, 110,
 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 54, 52, 95, 84, 89, 80, 69, 95,
 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 85, 73, 78, 84, 56, 95, 84, 89, 80, 69, 95, 95, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32,
 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 49, 54, 95,
 84, 89, 80, 69, 95, 95, 32, 115, 104, 111, 114, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100,
 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 51, 50, 95,
 84, 89, 80, 69, 95, 95, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 54, 52, 95, 84, 89, 80, 69, 95, 95, 32,
 108, 111, 110, 103, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 56, 95, 84, 89, 80, 69,
 95, 95, 32, 115, 105, 103, 110, 101, 100, 32, 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 115,
 104, 111, 114, 116, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78,
 84, 95, 76, 69, 65, 83, 84, 51, 50, 95, 84, 89, 80, 69, 95, 95, 32, 105, 110, 116, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 54, 52, 95, 84, 89, 80,
 69, 95, 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 56, 95, 84, 89, 80, 69, 95, 95, 32, 117, 110, 115,
 105, 103, 110, 101, 100, 32, 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 115, 104, 111,
 114, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 51, 50, 95, 84, 89, 80, 69, 95,
 95, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 54, 52, 95, 84, 89, 80, 69, 95, 95,
 32, 108, 111, 110, 103, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 56, 95, 84, 89, 80, 69,
 95, 95, 32, 115, 105, 103, 110, 101, 100, 32, 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111,
 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70,
 65, 83, 84, 51, 50, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 54, 52, 95, 84, 89, 80,
 69, 95, 95, 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 73, 78, 84, 95, 70, 65, 83, 84, 56, 95, 84, 89, 80, 69, 95, 95, 32, 117, 110, 115,
 105, 103, 110, 101, 100, 32, 99, 104, 97, 114, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 85, 73, 78, 84, 95, 70, 65, 83, 84, 49, 54, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103,
 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 85, 73, 78, 84, 95, 70, 65, 83, 84, 51, 50, 95, 84, 89, 80, 69, 95, 95, 32, 108,
 111, 110, 103, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 70, 65, 83, 84, 54, 52, 95, 84, 89, 80, 69,
 95, 95, 32, 108, 111, 110, 103, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 80, 84, 82, 95, 84, 89, 80, 69, 95, 95,
 32, 108, 111, 110, 103, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85,
 73, 78, 84, 80, 84, 82, 95, 84, 89, 80, 69, 95, 95, 32, 108, 111, 110, 103, 32, 117, 110, 115,
 105, 103, 110, 101, 100, 32, 105, 110, 116, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71,
 88, 88, 95, 65, 66, 73, 95, 86, 69, 82, 83, 73, 79, 78, 32, 49, 48, 49, 54, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 83, 67, 72, 65, 82, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 72, 82, 84, 95, 77, 65, 88, 95, 95, 32, 48, 120,
 55, 102, 102, 102, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 77, 65, 88,
 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 76, 79, 78, 71, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 76, 79, 78, 71, 95, 76, 79, 78, 71, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 76, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 87, 67, 72, 65, 82, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 102,
 102, 102, 102, 85, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 87, 67, 72, 65, 82, 95, 77,
 73, 78, 95, 95, 32, 48, 85, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 87, 73, 78, 84, 95,
 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 85, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 87, 73, 78, 84, 95, 77, 73, 78, 95, 95, 32, 48, 85, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 80, 84, 82, 68, 73, 70, 70, 95, 77, 65, 88, 95, 95, 32, 48,
 120, 55, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 95, 77, 65, 88, 95, 95, 32, 48, 120,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 67, 72, 65, 82, 95, 87, 73, 68, 84, 72, 95, 95, 32,
 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 72, 82, 84, 95, 87, 73, 68, 84, 72, 95,
 95, 32, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 87, 73, 68, 84,
 72, 95, 95, 32, 51, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 79, 78, 71, 95, 87,
 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 79, 78,
 71, 95, 76, 79, 78, 71, 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 87, 67, 72, 65, 82, 95, 87, 73, 68, 84, 72, 95, 95, 32, 51, 50, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 87, 73, 78, 84, 95, 87, 73, 68, 84, 72, 95, 95, 32, 51, 50,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 80, 84, 82, 68, 73, 70, 70, 95, 87, 73, 68, 84,
 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 95, 87,
 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84,
 77, 65, 88, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84,
 77, 65, 88, 95, 67, 40, 99, 41, 32, 99, 32, 35, 35, 32, 76, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 85, 73, 78, 84, 77, 65, 88, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 85, 73, 78, 84, 77, 65, 88, 95, 67, 40, 99, 41, 32, 99, 32, 35, 35, 32, 85,
 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 77, 65, 88, 95, 87, 73, 68, 84,
 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 71, 95, 65, 84,
 79, 77, 73, 67, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 71, 95, 65, 84, 79, 77, 73, 67, 95, 77, 73,
 78, 95, 95, 32, 40, 45, 95, 95, 83, 73, 71, 95, 65, 84, 79, 77, 73, 67, 95, 77, 65, 88, 95, 95,
 32, 45, 32, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 71, 95, 65, 84, 79,
 77, 73, 67, 95, 87, 73, 68, 84, 72, 95, 95, 32, 51, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 73, 78, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 73, 78, 84, 49, 54, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 51, 50, 95, 77, 65, 88, 95, 95, 32,
 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 73, 78, 84, 54, 52, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85,
 73, 78, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 85, 73, 78, 84, 49, 54, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 51, 50, 95, 77, 65, 88, 95, 95,
 32, 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 85, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 73, 78, 84, 54, 52, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 56, 95, 67, 40, 99, 41, 32, 99, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 56, 95, 87, 73,
 68, 84, 72, 95, 95, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76,
 69, 65, 83, 84, 49, 54, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 49, 54, 95, 67, 40, 99, 41, 32, 99, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 49, 54, 95, 87, 73, 68, 84,
 72, 95, 95, 32, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69,
 65, 83, 84, 51, 50, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 51, 50, 95, 67, 40, 99, 41, 32, 99,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83, 84, 51, 50, 95,
 87, 73, 68, 84, 72, 95, 95, 32, 51, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78,
 84, 95, 76, 69, 65, 83, 84, 54, 52, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 73, 78, 84, 54, 52, 95, 67, 40, 99, 41, 32, 99, 32]

def predefined_1 : List UInt8 :=
[35, 35, 32, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 76, 69, 65, 83,
 84, 54, 52, 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 56, 95, 67, 40, 99, 41, 32, 99,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 49, 54,
 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 73, 78, 84, 49, 54, 95, 67, 40, 99, 41, 32, 99, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 51, 50, 95, 77, 65, 88, 95, 95, 32, 48, 120,
 102, 102, 102, 102, 102, 102, 102, 102, 85, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85,
 73, 78, 84, 51, 50, 95, 67, 40, 99, 41, 32, 99, 32, 35, 35, 32, 85, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 76, 69, 65, 83, 84, 54, 52, 95, 77, 65, 88, 95, 95, 32,
 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 54, 52, 95, 67, 40, 99, 41, 32,
 99, 32, 35, 35, 32, 85, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70,
 65, 83, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 56, 95, 87, 73, 68, 84, 72, 95, 95, 32, 56, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 49, 54, 95, 77, 65,
 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
 102, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 49, 54,
 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73,
 78, 84, 95, 70, 65, 83, 84, 51, 50, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 51, 50, 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84, 54, 52, 95, 77,
 65, 88, 95, 95, 32, 48, 120, 55, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
 102, 102, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 73, 78, 84, 95, 70, 65, 83, 84,
 54, 52, 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 85, 73, 78, 84, 95, 70, 65, 83, 84, 56, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 70, 65, 83, 84, 49, 54, 95, 77, 65,
 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
 102, 102, 85, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 95, 70, 65,
 83, 84, 51, 50, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 85, 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 85,
 73, 78, 84, 95, 70, 65, 83, 84, 54, 52, 95, 77, 65, 88, 95, 95, 32, 48, 120, 102, 102, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 73, 78, 84, 80, 84, 82, 95, 77, 65, 88, 95, 95, 32, 48, 120, 55, 102, 102,
 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 76, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 73, 78, 84, 80, 84, 82, 95, 87, 73, 68, 84, 72, 95, 95, 32, 54, 52, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 85, 73, 78, 84, 80, 84, 82, 95, 77, 65, 88, 95, 95, 32,
 48, 120, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 85, 76,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 73, 69, 67, 95, 53, 53, 57, 32,
 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 73, 69, 67, 95, 53, 53, 57,
 95, 67, 79, 77, 80, 76, 69, 88, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76,
 84, 95, 69, 86, 65, 76, 95, 77, 69, 84, 72, 79, 68, 95, 95, 32, 48, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 70, 76, 84, 95, 69, 86, 65, 76, 95, 77, 69, 84, 72, 79, 68, 95, 84, 83, 95,
 49, 56, 54, 54, 49, 95, 51, 95, 95, 32, 48, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68,
 69, 67, 95, 69, 86, 65, 76, 95, 77, 69, 84, 72, 79, 68, 95, 95, 32, 50, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 82, 65, 68, 73, 88, 95, 95, 32, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 50,
 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 68, 73, 71, 95, 95, 32, 54,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 77, 73, 78, 95, 69, 88, 80, 95,
 95, 32, 40, 45, 49, 50, 53, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95,
 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 51, 55, 41, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 77, 65, 88, 95, 69, 88, 80, 95, 95, 32, 49, 50, 56, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 77, 65, 88, 95, 49, 48, 95, 69, 88,
 80, 95, 95, 32, 51, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 68, 69,
 67, 73, 77, 65, 76, 95, 68, 73, 71, 95, 95, 32, 57, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 95, 77, 65, 88, 95, 95, 32, 51, 46, 52, 48, 50, 56, 50, 51, 52, 54, 54, 51, 56,
 53, 50, 56, 56, 53, 57, 56, 49, 49, 55, 48, 52, 49, 56, 51, 52, 56, 52, 53, 49, 54, 57, 50, 53,
 101, 43, 51, 56, 70, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 78, 79, 82,
 77, 95, 77, 65, 88, 95, 95, 32, 51, 46, 52, 48, 50, 56, 50, 51, 52, 54, 54, 51, 56, 53, 50, 56,
 56, 53, 57, 56, 49, 49, 55, 48, 52, 49, 56, 51, 52, 56, 52, 53, 49, 54, 57, 50, 53, 101, 43, 51,
 56, 70, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 77, 73, 78, 95, 95, 32,
 49, 46, 49, 55, 53, 52, 57, 52, 51, 53, 48, 56, 50, 50, 50, 56, 55, 53, 48, 55, 57, 54, 56, 55,
 51, 54, 53, 51, 55, 50, 50, 50, 50, 52, 53, 54, 56, 101, 45, 51, 56, 70, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32, 49, 46, 49, 57,
 50, 48, 57, 50, 56, 57, 53, 53, 48, 55, 56, 49, 50, 53, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 101, 45, 55, 70, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 49, 46, 52, 48, 49, 50,
 57, 56, 52, 54, 52, 51, 50, 52, 56, 49, 55, 48, 55, 48, 57, 50, 51, 55, 50, 57, 53, 56, 51, 50,
 56, 57, 57, 49, 54, 49, 51, 101, 45, 52, 53, 70, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 70, 76, 84, 95, 72, 65, 83, 95, 68, 69, 78, 79, 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95,
 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 72, 65, 83, 95, 81, 85,
 73, 69, 84, 95, 78, 65, 78, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 80, 95, 70, 65, 83, 84, 95, 70, 77, 65, 70, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 95, 73, 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32,
 53, 51, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 68, 73, 71, 95, 95, 32,
 49, 53, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 77, 73, 78, 95, 69, 88,
 80, 95, 95, 32, 40, 45, 49, 48, 50, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68,
 66, 76, 95, 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 51, 48, 55, 41, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 77, 65, 88, 95, 69, 88, 80, 95, 95, 32,
 49, 48, 50, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 77, 65, 88, 95,
 49, 48, 95, 69, 88, 80, 95, 95, 32, 51, 48, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 68, 66, 76, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73, 71, 95, 95, 32, 49, 55, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 77, 65, 88, 95, 95, 32, 40, 40, 100, 111, 117, 98,
 108, 101, 41, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51, 49, 53, 55, 48, 56, 49,
 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51, 53, 55, 101, 43, 51, 48, 56, 76, 41, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 78, 79, 82, 77, 95, 77, 65, 88, 95,
 95, 32, 40, 40, 100, 111, 117, 98, 108, 101, 41, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56,
 54, 50, 51, 49, 53, 55, 48, 56, 49, 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51, 53,
 55, 101, 43, 51, 48, 56, 76, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95,
 77, 73, 78, 95, 95, 32, 40, 40, 100, 111, 117, 98, 108, 101, 41, 50, 46, 50, 50, 53, 48, 55, 51,
 56, 53, 56, 53, 48, 55, 50, 48, 49, 51, 56, 51, 48, 57, 48, 50, 51, 50, 55, 49, 55, 51, 51, 50,
 52, 48, 52, 48, 54, 101, 45, 51, 48, 56, 76, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 68, 66, 76, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32, 40, 40, 100, 111, 117, 98, 108, 101, 41,
 50, 46, 50, 50, 48, 52, 52, 54, 48, 52, 57, 50, 53, 48, 51, 49, 51, 48, 56, 48, 56, 52, 55, 50,
 54, 51, 51, 51, 54, 49, 56, 49, 54, 52, 48, 54, 50, 101, 45, 49, 54, 76, 41, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95,
 32, 40, 40, 100, 111, 117, 98, 108, 101, 41, 52, 46, 57, 52, 48, 54, 53, 54, 52, 53, 56, 52, 49,
 50, 52, 54, 53, 52, 52, 49, 55, 54, 53, 54, 56, 55, 57, 50, 56, 54, 56, 50, 50, 49, 51, 55, 50,
 101, 45, 51, 50, 52, 76, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 72,
 65, 83, 95, 68, 69, 78, 79, 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 68, 66, 76, 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78,
 65, 78, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 80, 95, 70, 65, 83,
 84, 95, 70, 77, 65, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 68, 66, 76, 95, 73,
 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 76, 68, 66, 76, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 49, 49, 51, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 68, 73, 71, 95, 95, 32, 51, 51, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 77, 73, 78, 95, 69, 88, 80, 95,
 95, 32, 40, 45, 49, 54, 51, 56, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68,
 66, 76, 95, 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 52, 57, 51, 49, 41, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 77, 65, 88, 95, 69, 88, 80, 95,
 95, 32, 49, 54, 51, 56, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95,
 77, 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 52, 57, 51, 50, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73, 71, 95, 95, 32, 51, 54, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73,
 71, 95, 95, 32, 51, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 77,
 65, 88, 95, 95, 32, 49, 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50, 51, 49, 55, 54,
 53, 48, 56, 53, 55, 53, 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43, 52, 57, 51, 50,
 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 78, 79, 82, 77, 95, 77,
 65, 88, 95, 95, 32, 49, 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50, 51, 49, 55, 54,
 53, 48, 56, 53, 55, 53, 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43, 52, 57, 51, 50,
 76, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 77, 73, 78, 95, 95, 32,
 51, 46, 51, 54, 50, 49, 48, 51, 49, 52, 51, 49, 49, 50, 48, 57, 51, 53, 48, 54, 50, 54, 50, 54,
 55, 55, 56, 49, 55, 51, 50, 49, 55, 53, 50, 54, 48, 101, 45, 52, 57, 51, 50, 76, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32, 49,
 46, 57, 50, 53, 57, 50, 57, 57, 52, 52, 51, 56, 55, 50, 51, 53, 56, 53, 51, 48, 53, 53, 57, 55,
 55, 57, 52, 50, 53, 56, 52, 57, 50, 55, 51, 50, 101, 45, 51, 52, 76, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 54,
 46, 52, 55, 53, 49, 55, 53, 49, 49, 57, 52, 51, 56, 48, 50, 53, 49, 49, 48, 57, 50, 52, 52, 51,
 56, 57, 53, 56, 50, 50, 55, 54, 52, 54, 53, 53, 101, 45, 52, 57, 54, 54, 76, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 72, 65, 83, 95, 68, 69, 78, 79, 82, 77, 95,
 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 72, 65, 83, 95,
 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 76, 68, 66, 76, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65, 78, 95, 95, 32, 49, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 76, 68, 66, 76, 95, 73, 83, 95, 73, 69, 67, 95, 54, 48,
 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54,
 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 49, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 70, 76, 84, 49, 54, 95, 68, 73, 71, 95, 95, 32, 51, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 70, 76, 84, 49, 54, 95, 77, 73, 78, 95, 69, 88, 80, 95, 95, 32, 40, 45, 49, 51, 41,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 77, 73, 78, 95, 49, 48,
 95, 69, 88, 80, 95, 95, 32, 40, 45, 52, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 76, 84, 49, 54, 95, 77, 65, 88, 95, 69, 88, 80, 95, 95, 32, 49, 54, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 77, 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32,
 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 68, 69, 67, 73, 77,
 65, 76, 95, 68, 73, 71, 95, 95, 32, 53, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76,
 84, 49, 54, 95, 77, 65, 88, 95, 95, 32, 54, 46, 53, 53, 48, 52, 48, 48, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101,
 43, 52, 70, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 78,
 79, 82, 77, 95, 77, 65, 88, 95, 95, 32, 54, 46, 53, 53, 48, 52, 48, 48, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101,
 43, 52, 70, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 77,
 73, 78, 95, 95, 32, 54, 46, 49, 48, 51, 53, 49, 53, 54, 50, 53, 48, 48, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101, 45, 53, 70, 49, 54,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 69, 80, 83, 73, 76, 79,
 78, 95, 95, 32, 57, 46, 55, 54, 53, 54, 50, 53, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101, 45, 52, 70, 49, 54, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 68, 69, 78, 79, 82, 77, 95,
 77, 73, 78, 95, 95, 32, 53, 46, 57, 54, 48, 52, 54, 52, 52, 55, 55, 53, 51, 57, 48, 54, 50, 53,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101, 45, 56, 70, 49,
 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 72, 65, 83, 95, 68,
 69, 78, 79, 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84,
 49, 54, 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65,
 78, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 54, 95, 73,
 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 70, 76, 84, 51, 50, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 50, 52, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 68, 73, 71, 95, 95, 32, 54, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 77, 73, 78, 95, 69, 88, 80,
 95, 95, 32, 40, 45, 49, 50, 53, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32]

def predefined_2 : List UInt8 :=
[95, 95, 70, 76, 84, 51, 50, 95, 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 51,
 55, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 77, 65, 88, 95,
 69, 88, 80, 95, 95, 32, 49, 50, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84,
 51, 50, 95, 77, 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 51, 56, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73, 71, 95,
 95, 32, 57, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 77, 65, 88,
 95, 95, 32, 51, 46, 52, 48, 50, 56, 50, 51, 52, 54, 54, 51, 56, 53, 50, 56, 56, 53, 57, 56, 49,
 49, 55, 48, 52, 49, 56, 51, 52, 56, 52, 53, 49, 54, 57, 50, 53, 101, 43, 51, 56, 70, 51, 50, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 78, 79, 82, 77, 95, 77, 65,
 88, 95, 95, 32, 51, 46, 52, 48, 50, 56, 50, 51, 52, 54, 54, 51, 56, 53, 50, 56, 56, 53, 57, 56,
 49, 49, 55, 48, 52, 49, 56, 51, 52, 56, 52, 53, 49, 54, 57, 50, 53, 101, 43, 51, 56, 70, 51, 50,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 77, 73, 78, 95, 95, 32,
 49, 46, 49, 55, 53, 52, 57, 52, 51, 53, 48, 56, 50, 50, 50, 56, 55, 53, 48, 55, 57, 54, 56, 55,
 51, 54, 53, 51, 55, 50, 50, 50, 50, 52, 53, 54, 56, 101, 45, 51, 56, 70, 51, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32,
 49, 46, 49, 57, 50, 48, 57, 50, 56, 57, 53, 53, 48, 55, 56, 49, 50, 53, 48, 48, 48, 48, 48, 48,
 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 101, 45, 55, 70, 51, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78,
 95, 95, 32, 49, 46, 52, 48, 49, 50, 57, 56, 52, 54, 52, 51, 50, 52, 56, 49, 55, 48, 55, 48, 57,
 50, 51, 55, 50, 57, 53, 56, 51, 50, 56, 57, 57, 49, 54, 49, 51, 101, 45, 52, 53, 70, 51, 50, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 72, 65, 83, 95, 68, 69, 78,
 79, 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50,
 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65, 78,
 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 80, 95, 70, 65, 83, 84, 95,
 70, 77, 65, 70, 51, 50, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51,
 50, 95, 73, 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 53,
 51, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 68, 73, 71, 95, 95,
 32, 49, 53, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 77, 73, 78,
 95, 69, 88, 80, 95, 95, 32, 40, 45, 49, 48, 50, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 70, 76, 84, 54, 52, 95, 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 51,
 48, 55, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 77, 65, 88,
 95, 69, 88, 80, 95, 95, 32, 49, 48, 50, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 76, 84, 54, 52, 95, 77, 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 51, 48, 56, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68,
 73, 71, 95, 95, 32, 49, 55, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52,
 95, 77, 65, 88, 95, 95, 32, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51, 49, 53,
 55, 48, 56, 49, 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51, 53, 55, 101, 43, 51, 48,
 56, 70, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 78, 79,
 82, 77, 95, 77, 65, 88, 95, 95, 32, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51,
 49, 53, 55, 48, 56, 49, 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51, 53, 55, 101, 43,
 51, 48, 56, 70, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95,
 77, 73, 78, 95, 95, 32, 50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56, 53, 48, 55, 50, 48, 49, 51,
 56, 51, 48, 57, 48, 50, 51, 50, 55, 49, 55, 51, 51, 50, 52, 48, 52, 48, 54, 101, 45, 51, 48, 56,
 70, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 69, 80, 83,
 73, 76, 79, 78, 95, 95, 32, 50, 46, 50, 50, 48, 52, 52, 54, 48, 52, 57, 50, 53, 48, 51, 49, 51,
 48, 56, 48, 56, 52, 55, 50, 54, 51, 51, 51, 54, 49, 56, 49, 54, 52, 48, 54, 50, 101, 45, 49, 54,
 70, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 68, 69, 78,
 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 52, 46, 57, 52, 48, 54, 53, 54, 52, 53, 56, 52, 49, 50,
 52, 54, 53, 52, 52, 49, 55, 54, 53, 54, 56, 55, 57, 50, 56, 54, 56, 50, 50, 49, 51, 55, 50, 101,
 45, 51, 50, 52, 70, 54, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52,
 95, 72, 65, 83, 95, 68, 69, 78, 79, 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 70, 76, 84, 54, 52, 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32,
 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 72, 65, 83, 95, 81,
 85, 73, 69, 84, 95, 78, 65, 78, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 70, 80, 95, 70, 65, 83, 84, 95, 70, 77, 65, 70, 54, 52, 32, 49, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 70, 76, 84, 54, 52, 95, 73, 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95,
 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 77, 65, 78,
 84, 95, 68, 73, 71, 95, 95, 32, 49, 49, 51, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 76, 84, 49, 50, 56, 95, 68, 73, 71, 95, 95, 32, 51, 51, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 70, 76, 84, 49, 50, 56, 95, 77, 73, 78, 95, 69, 88, 80, 95, 95, 32, 40, 45, 49, 54, 51,
 56, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 77, 73,
 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 52, 57, 51, 49, 41, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 77, 65, 88, 95, 69, 88, 80, 95, 95, 32, 49,
 54, 51, 56, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 77,
 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 52, 57, 51, 50, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73, 71, 95, 95,
 32, 51, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 77, 65,
 88, 95, 95, 32, 49, 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50, 51, 49, 55, 54, 53,
 48, 56, 53, 55, 53, 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43, 52, 57, 51, 50, 70,
 49, 50, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 78, 79,
 82, 77, 95, 77, 65, 88, 95, 95, 32, 49, 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50,
 51, 49, 55, 54, 53, 48, 56, 53, 55, 53, 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43,
 52, 57, 51, 50, 70, 49, 50, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49,
 50, 56, 95, 77, 73, 78, 95, 95, 32, 51, 46, 51, 54, 50, 49, 48, 51, 49, 52, 51, 49, 49, 50, 48,
 57, 51, 53, 48, 54, 50, 54, 50, 54, 55, 55, 56, 49, 55, 51, 50, 49, 55, 53, 50, 54, 48, 101, 45,
 52, 57, 51, 50, 70, 49, 50, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49,
 50, 56, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32, 49, 46, 57, 50, 53, 57, 50, 57, 57, 52, 52,
 51, 56, 55, 50, 51, 53, 56, 53, 51, 48, 53, 53, 57, 55, 55, 57, 52, 50, 53, 56, 52, 57, 50, 55,
 51, 50, 101, 45, 51, 52, 70, 49, 50, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76,
 84, 49, 50, 56, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 54, 46, 52, 55, 53, 49,
 55, 53, 49, 49, 57, 52, 51, 56, 48, 50, 53, 49, 49, 48, 57, 50, 52, 52, 51, 56, 57, 53, 56, 50,
 50, 55, 54, 52, 54, 53, 53, 101, 45, 52, 57, 54, 54, 70, 49, 50, 56, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 72, 65, 83, 95, 68, 69, 78, 79, 82, 77, 95, 95,
 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 72, 65, 83,
 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 49, 50, 56, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65, 78, 95, 95, 32,
 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 49, 50, 56, 95, 73, 83, 95, 73,
 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 70, 76, 84, 51, 50, 88, 95, 77, 65, 78, 84, 95, 68, 73, 71, 95, 95, 32, 53, 51, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 68, 73, 71, 95, 95, 32, 49, 53, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 77, 73, 78, 95, 69, 88,
 80, 95, 95, 32, 40, 45, 49, 48, 50, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 76, 84, 51, 50, 88, 95, 77, 73, 78, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 40, 45, 51, 48, 55,
 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 77, 65, 88, 95,
 69, 88, 80, 95, 95, 32, 49, 48, 50, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76,
 84, 51, 50, 88, 95, 77, 65, 88, 95, 49, 48, 95, 69, 88, 80, 95, 95, 32, 51, 48, 56, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 68, 69, 67, 73, 77, 65, 76, 95,
 68, 73, 71, 95, 95, 32, 49, 55, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51,
 50, 88, 95, 77, 65, 88, 95, 95, 32, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52, 56, 54, 50, 51,
 49, 53, 55, 48, 56, 49, 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51, 53, 55, 101, 43,
 51, 48, 56, 70, 51, 50, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50,
 88, 95, 78, 79, 82, 77, 95, 77, 65, 88, 95, 95, 32, 49, 46, 55, 57, 55, 54, 57, 51, 49, 51, 52,
 56, 54, 50, 51, 49, 53, 55, 48, 56, 49, 52, 53, 50, 55, 52, 50, 51, 55, 51, 49, 55, 48, 52, 51,
 53, 55, 101, 43, 51, 48, 56, 70, 51, 50, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 70, 76, 84, 51, 50, 88, 95, 77, 73, 78, 95, 95, 32, 50, 46, 50, 50, 53, 48, 55, 51, 56, 53, 56,
 53, 48, 55, 50, 48, 49, 51, 56, 51, 48, 57, 48, 50, 51, 50, 55, 49, 55, 51, 51, 50, 52, 48, 52,
 48, 54, 101, 45, 51, 48, 56, 70, 51, 50, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 70, 76, 84, 51, 50, 88, 95, 69, 80, 83, 73, 76, 79, 78, 95, 95, 32, 50, 46, 50, 50, 48, 52, 52,
 54, 48, 52, 57, 50, 53, 48, 51, 49, 51, 48, 56, 48, 56, 52, 55, 50, 54, 51, 51, 51, 54, 49, 56,
 49, 54, 52, 48, 54, 50, 101, 45, 49, 54, 70, 51, 50, 120, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 52,
 46, 57, 52, 48, 54, 53, 54, 52, 53, 56, 52, 49, 50, 52, 54, 53, 52, 52, 49, 55, 54, 53, 54, 56,
 55, 57, 50, 56, 54, 56, 50, 50, 49, 51, 55, 50, 101, 45, 51, 50, 52, 70, 51, 50, 120, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 72, 65, 83, 95, 68, 69, 78, 79,
 82, 77, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88,
 95, 72, 65, 83, 95, 73, 78, 70, 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 70, 76, 84, 51, 50, 88, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65,
 78, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 80, 95, 70, 65, 83, 84,
 95, 70, 77, 65, 70, 51, 50, 120, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76,
 84, 51, 50, 88, 95, 73, 83, 95, 73, 69, 67, 95, 54, 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 77, 65, 78, 84, 95, 68, 73, 71,
 95, 95, 32, 49, 49, 51, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88,
 95, 68, 73, 71, 95, 95, 32, 51, 51, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84,
 54, 52, 88, 95, 77, 73, 78, 95, 69, 88, 80, 95, 95, 32, 40, 45, 49, 54, 51, 56, 49, 41, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 77, 73, 78, 95, 49, 48, 95,
 69, 88, 80, 95, 95, 32, 40, 45, 52, 57, 51, 49, 41, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 54, 52, 88, 95, 77, 65, 88, 95, 69, 88, 80, 95, 95, 32, 49, 54, 51, 56, 52, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 77, 65, 88, 95, 49, 48,
 95, 69, 88, 80, 95, 95, 32, 52, 57, 51, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70,
 76, 84, 54, 52, 88, 95, 68, 69, 67, 73, 77, 65, 76, 95, 68, 73, 71, 95, 95, 32, 51, 54, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 77, 65, 88, 95, 95, 32, 49,
 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50, 51, 49, 55, 54, 53, 48, 56, 53, 55, 53,
 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43, 52, 57, 51, 50, 70, 54, 52, 120, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 78, 79, 82, 77, 95, 77, 65,
 88, 95, 95, 32, 49, 46, 49, 56, 57, 55, 51, 49, 52, 57, 53, 51, 53, 55, 50, 51, 49, 55, 54, 53,
 48, 56, 53, 55, 53, 57, 51, 50, 54, 54, 50, 56, 48, 48, 55, 48, 50, 101, 43, 52, 57, 51, 50, 70,
 54, 52, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 77, 73,
 78, 95, 95, 32, 51, 46, 51, 54, 50, 49, 48, 51, 49, 52, 51, 49, 49, 50, 48, 57, 51, 53, 48, 54,
 50, 54, 50, 54, 55, 55, 56, 49, 55, 51, 50, 49, 55, 53, 50, 54, 48, 101, 45, 52, 57, 51, 50, 70,
 54, 52, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 69, 80,
 83, 73, 76, 79, 78, 95, 95, 32, 49, 46, 57, 50, 53, 57, 50, 57, 57, 52, 52, 51, 56, 55, 50, 51,
 53, 56, 53, 51, 48, 53, 53, 57, 55, 55, 57, 52, 50, 53, 56, 52, 57, 50, 55, 51, 50, 101, 45, 51,
 52, 70, 54, 52, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95,
 68, 69, 78, 79, 82, 77, 95, 77, 73, 78, 95, 95, 32, 54, 46, 52, 55, 53, 49, 55, 53, 49, 49, 57,
 52, 51, 56, 48, 50, 53, 49, 49, 48, 57, 50, 52, 52, 51, 56, 57, 53, 56, 50, 50, 55, 54, 52, 54,
 53, 53, 101, 45, 52, 57, 54, 54, 70, 54, 52, 120, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 70, 76, 84, 54, 52, 88, 95, 72, 65, 83, 95, 68, 69, 78, 79, 82, 77, 95, 95, 32, 49, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 72, 65, 83, 95, 73, 78, 70,
 73, 78, 73, 84, 89, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84,
 54, 52, 88, 95, 72, 65, 83, 95, 81, 85, 73, 69, 84, 95, 78, 65, 78, 95, 95, 32, 49, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 54, 52, 88, 95, 73, 83, 95, 73, 69, 67, 95, 54,
 48, 53, 53, 57, 95, 95, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 82, 69, 71, 73,
 83, 84, 69, 82, 95, 80, 82, 69, 70, 73, 88, 95, 95, 32, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 85, 83, 69, 82, 95, 76, 65, 66, 69, 76, 95, 80, 82, 69, 70, 73, 88, 95, 95, 32, 10, 35,
 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 78, 85, 67, 95, 83, 84, 68, 67, 95, 73, 78, 76, 73,
 78, 69, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 78, 79, 95, 73, 78, 76,
 73, 78, 69, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 84, 82, 73, 67,
 84, 95, 65, 78, 83, 73, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 67, 72,
 65, 82, 95, 85, 78, 83, 73, 71, 78, 69, 68, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 71, 67, 67, 95, 72, 65, 86, 69, 95, 83, 89, 78, 67, 95, 67, 79, 77, 80, 65, 82, 69,
 95, 65, 78, 68, 95, 83, 87, 65, 80, 95, 49, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 71, 67, 67, 95, 72, 65, 86, 69, 95, 83, 89, 78, 67, 95, 67, 79, 77, 80, 65, 82, 69, 95, 65,
 78, 68, 95, 83, 87, 65, 80, 95, 50, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71,
 67, 67, 95, 72, 65, 86, 69, 95, 83, 89, 78, 67, 95, 67, 79, 77, 80, 65, 82, 69, 95, 65, 78, 68,
 95, 83, 87, 65, 80, 95, 52, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67,
 95, 72, 65, 86, 69, 95, 83, 89, 78, 67, 95, 67, 79, 77, 80, 65, 82, 69, 95, 65, 78, 68, 95, 83,
 87, 65, 80, 95, 56, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 72,
 65, 86, 69, 95, 83, 89, 78, 67, 95, 67, 79, 77, 80, 65, 82, 69, 95, 65, 78, 68, 95, 83, 87, 65,
 80, 95, 49, 54, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32]

def predefined_3 : List UInt8 :=
[95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 66, 79, 79, 76, 95, 76, 79, 67, 75, 95, 70,
 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79,
 77, 73, 67, 95, 67, 72, 65, 82, 95, 76, 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 67, 72, 65, 82, 49,
 54, 95, 84, 95, 76, 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 67, 72, 65, 82, 51, 50, 95, 84, 95, 76,
 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67,
 67, 95, 65, 84, 79, 77, 73, 67, 95, 87, 67, 72, 65, 82, 95, 84, 95, 76, 79, 67, 75, 95, 70, 82,
 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77,
 73, 67, 95, 83, 72, 79, 82, 84, 95, 76, 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 73, 78, 84, 95, 76,
 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67,
 67, 95, 65, 84, 79, 77, 73, 67, 95, 76, 79, 78, 71, 95, 76, 79, 67, 75, 95, 70, 82, 69, 69, 32,
 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95,
 76, 76, 79, 78, 71, 95, 76, 79, 67, 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105,
 110, 101, 32, 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 84, 69, 83, 84, 95, 65, 78, 68,
 95, 83, 69, 84, 95, 84, 82, 85, 69, 86, 65, 76, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 71, 67, 67, 95, 65, 84, 79, 77, 73, 67, 95, 80, 79, 73, 78, 84, 69, 82, 95, 76, 79, 67,
 75, 95, 70, 82, 69, 69, 32, 50, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 72, 65, 86, 69,
 95, 83, 80, 69, 67, 85, 76, 65, 84, 73, 79, 78, 95, 83, 65, 70, 69, 95, 86, 65, 76, 85, 69, 32,
 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 72, 65, 86, 69, 95, 68, 87,
 65, 82, 70, 50, 95, 67, 70, 73, 95, 65, 83, 77, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 80, 82, 65, 71, 77, 65, 95, 82, 69, 68, 69, 70, 73, 78, 69, 95, 69, 88, 84, 78, 65, 77,
 69, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 73, 78,
 84, 49, 50, 56, 95, 95, 32, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 83, 73, 90,
 69, 79, 70, 95, 87, 67, 72, 65, 82, 95, 84, 95, 95, 32, 52, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 87, 73, 78, 84, 95, 84, 95, 95, 32, 52, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 83, 73, 90, 69, 79, 70, 95, 80, 84, 82, 68, 73, 70, 70, 95, 84,
 95, 95, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 97, 97, 114, 99, 104, 54, 52,
 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 54, 52, 66, 73,
 84, 95, 83, 84, 65, 84, 69, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77,
 95, 65, 82, 67, 72, 95, 73, 83, 65, 95, 65, 54, 52, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 65, 82, 77, 95, 65, 76, 73, 71, 78, 95, 77, 65, 88, 95, 80, 87, 82, 32, 50, 56, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 65, 76, 73, 71, 78, 95, 77, 65, 88,
 95, 83, 84, 65, 67, 75, 95, 80, 87, 82, 32, 49, 54, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95,
 95, 65, 82, 77, 95, 65, 82, 67, 72, 95, 56, 65, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 65, 82, 77, 95, 65, 82, 67, 72, 95, 80, 82, 79, 70, 73, 76, 69, 32, 54, 53, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 67, 76, 90,
 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82,
 69, 95, 73, 68, 73, 86, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95,
 70, 69, 65, 84, 85, 82, 69, 95, 85, 78, 65, 76, 73, 71, 78, 69, 68, 32, 49, 10, 35, 100, 101, 102,
 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 80, 67, 83, 95, 65, 65, 80, 67, 83, 54, 52, 32, 49, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 83, 73, 90, 69, 79, 70, 95, 87, 67,
 72, 65, 82, 95, 84, 32, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 71, 67, 67, 95, 65,
 83, 77, 95, 70, 76, 65, 71, 95, 79, 85, 84, 80, 85, 84, 83, 95, 95, 32, 49, 10, 35, 117, 110, 100,
 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 80, 95, 70, 65, 83, 84, 10, 35, 100, 101, 102, 105, 110,
 101, 32, 95, 95, 65, 82, 77, 95, 65, 82, 67, 72, 32, 56, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 65, 82, 77, 95, 83, 73, 90, 69, 79, 70, 95, 77, 73, 78, 73, 77, 65, 76, 95, 69, 78, 85,
 77, 32, 52, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 65, 82, 67, 72, 54, 52, 69, 66, 95,
 95, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 66, 73, 71, 95, 69, 78, 68, 73,
 65, 78, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 65, 82, 67, 72, 54, 52, 69, 76, 95,
 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85,
 82, 69, 95, 70, 77, 65, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95,
 70, 80, 32, 49, 52, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 80, 49,
 54, 95, 70, 79, 82, 77, 65, 84, 95, 73, 69, 69, 69, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101,
 32, 95, 95, 65, 82, 77, 95, 70, 80, 49, 54, 95, 65, 82, 71, 83, 32, 49, 10, 35, 117, 110, 100,
 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 70, 80, 49, 54, 95, 83, 67,
 65, 76, 65, 82, 95, 65, 82, 73, 84, 72, 77, 69, 84, 73, 67, 10, 35, 117, 110, 100, 101, 102, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 70, 80, 49, 54, 95, 86, 69, 67, 84, 79,
 82, 95, 65, 82, 73, 84, 72, 77, 69, 84, 73, 67, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95,
 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 78, 85, 77, 69, 82, 73, 67, 95, 77, 65, 88, 77,
 73, 78, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 78, 69, 79, 78,
 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82,
 69, 95, 67, 82, 67, 51, 50, 32, 49, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95,
 70, 69, 65, 84, 85, 82, 69, 95, 68, 79, 84, 80, 82, 79, 68, 10, 35, 117, 110, 100, 101, 102, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 67, 79, 77, 80, 76, 69, 88, 10, 35, 117,
 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 74, 67, 86, 84,
 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 65, 82, 67, 72, 54, 52, 95, 67, 77, 79, 68, 69,
 76, 95, 84, 73, 78, 89, 95, 95, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 65, 82, 67, 72,
 54, 52, 95, 67, 77, 79, 68, 69, 76, 95, 83, 77, 65, 76, 76, 95, 95, 10, 35, 117, 110, 100, 101,
 102, 32, 95, 95, 65, 65, 82, 67, 72, 54, 52, 95, 67, 77, 79, 68, 69, 76, 95, 76, 65, 82, 71, 69,
 95, 95, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 65, 82, 67, 72, 54, 52, 95, 67, 77,
 79, 68, 69, 76, 95, 83, 77, 65, 76, 76, 95, 95, 32, 49, 10, 35, 117, 110, 100, 101, 102, 32, 95,
 73, 76, 80, 51, 50, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 73, 76, 80, 51, 50, 95, 95, 10,
 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 67,
 82, 89, 80, 84, 79, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70,
 69, 65, 84, 85, 82, 69, 95, 81, 82, 68, 77, 88, 32, 49, 10, 35, 117, 110, 100, 101, 102, 32, 95,
 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 10, 35, 117, 110, 100, 101, 102,
 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 95, 66, 73, 84, 83, 10,
 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86,
 69, 95, 86, 69, 67, 84, 79, 82, 95, 79, 80, 69, 82, 65, 84, 79, 82, 83, 10, 35, 117, 110, 100,
 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 95, 77, 65, 84,
 77, 85, 76, 95, 73, 78, 84, 56, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70,
 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 95, 77, 65, 84, 77, 85, 76, 95, 70, 80, 51, 50, 10, 35,
 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69,
 95, 77, 65, 84, 77, 85, 76, 95, 70, 80, 54, 52, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65,
 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 50, 10, 35, 117, 110, 100, 101, 102, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 50, 95, 65, 69, 83, 10, 35,
 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69,
 50, 95, 66, 73, 84, 80, 69, 82, 77, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95,
 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 50, 95, 83, 72, 65, 51, 10, 35, 117, 110, 100, 101,
 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 50, 95, 83, 77, 52,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95,
 65, 84, 79, 77, 73, 67, 83, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 65, 82, 77,
 95, 70, 69, 65, 84, 85, 82, 69, 95, 65, 69, 83, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 72, 65, 50, 32, 49, 10, 35, 117, 110,
 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 72, 65, 51, 10, 35,
 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 72, 65,
 53, 49, 50, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82,
 69, 95, 83, 77, 51, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84,
 85, 82, 69, 95, 83, 77, 52, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69,
 65, 84, 85, 82, 69, 95, 70, 80, 49, 54, 95, 70, 77, 76, 10, 35, 117, 110, 100, 101, 102, 32, 95,
 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 70, 82, 73, 78, 84, 10, 35, 117, 110, 100,
 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 84, 77, 69, 10, 35, 117,
 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 82, 78, 71, 10,
 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 77, 69,
 77, 79, 82, 89, 95, 84, 65, 71, 71, 73, 78, 71, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65,
 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 66, 84, 73, 95, 68, 69, 70, 65, 85, 76, 84, 10, 35,
 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 80, 65, 67,
 95, 68, 69, 70, 65, 85, 76, 84, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70,
 69, 65, 84, 85, 82, 69, 95, 77, 65, 84, 77, 85, 76, 95, 73, 78, 84, 56, 10, 35, 117, 110, 100,
 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 66, 70, 49, 54, 95, 86, 69,
 67, 84, 79, 82, 95, 65, 82, 73, 84, 72, 77, 69, 84, 73, 67, 10, 35, 117, 110, 100, 101, 102, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 66, 70, 49, 54, 95, 83, 67, 65, 76, 65,
 82, 95, 65, 82, 73, 84, 72, 77, 69, 84, 73, 67, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 65,
 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 66, 70, 49, 54, 10, 35, 117, 110, 100, 101, 102, 32,
 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 83, 86, 69, 95, 66, 70, 49, 54, 10, 35,
 117, 110, 100, 101, 102, 32, 95, 95, 65, 82, 77, 95, 70, 69, 65, 84, 85, 82, 69, 95, 82, 67, 80,
 67, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 70, 76, 84, 95, 69, 86, 65, 76, 95, 77, 69, 84,
 72, 79, 68, 95, 95, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 69, 86, 65,
 76, 95, 77, 69, 84, 72, 79, 68, 95, 95, 32, 48, 10, 35, 117, 110, 100, 101, 102, 32, 95, 95, 70,
 76, 84, 95, 69, 86, 65, 76, 95, 77, 69, 84, 72, 79, 68, 95, 67, 57, 57, 95, 95, 10, 35, 100, 101,
 102, 105, 110, 101, 32, 95, 95, 70, 76, 84, 95, 69, 86, 65, 76, 95, 77, 69, 84, 72, 79, 68, 95,
 67, 57, 57, 95, 95, 32, 48, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 103, 110, 117, 95,
 108, 105, 110, 117, 120, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 108,
 105, 110, 117, 120, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 108, 105, 110, 117,
 120, 95, 95, 32, 49, 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 117, 110, 105, 120, 32, 49,
 10, 35, 100, 101, 102, 105, 110, 101, 32, 95, 95, 117, 110, 105, 120, 95, 95, 32, 49, 10, 35, 100,
 101, 102, 105, 110, 101, 32, 95, 95, 69, 76, 70, 95, 95, 32, 49, 10]

def predefined : List UInt8 :=
  List.flatten [predefined_0, predefined_1, predefined_2, predefined_3]

def fileSystem : Q.Preprocessing.FileSystem where
  files :=
    [(['b', 'a', 'r', 'r', 'e', 't', 't', '.', 'c'], file0),
     (['/', 'u', 's', 'r', '/', 'i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'd', 'c',
       '-', 'p', 'r', 'e', 'd', 'e', 'f', '.', 'h'], file1),
     (['i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'd', 'i', 'n', 't', '.', 'h'], file2),
     (['i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'r', 'i', 'n', 'g', '.', 'h'], file3),
     (['i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'd', 'd', 'e', 'f', '.', 'h'], file4),
     (['b', 'a', 'r', 'r', 'e', 't', 't', '_', 'r', 'e', 'd', 'u', 'c', 'e', '.', 'i', 'n',
       'c'], file5)]
  absent :=
    [['i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'd', 'c', '-', 'p', 'r', 'e', 'd',
      'e', 'f', '.', 'h'],
     ['/', 'u', 's', 'r', '/', 'l', 'i', 'b', '/', 'g', 'c', 'c', '/', 'a', 'a', 'r', 'c',
      'h', '6', '4', '-', 'a', 'm', 'a', 'z', 'o', 'n', '-', 'l', 'i', 'n', 'u', 'x', '/',
      '1', '1', '/', 'i', 'n', 'c', 'l', 'u', 'd', 'e', '/', 's', 't', 'd', 'c', '-', 'p',
      'r', 'e', 'd', 'e', 'f', '.', 'h'],
     ['/', 'u', 's', 'r', '/', 'l', 'o', 'c', 'a', 'l', '/', 'i', 'n', 'c', 'l', 'u', 'd',
      'e', '/', 's', 't', 'd', 'c', '-', 'p', 'r', 'e', 'd', 'e', 'f', '.', 'h']]

def installation : Q.Preprocessing.Installation where
  systemDirectories :=
    [['/', 'u', 's', 'r', '/', 'l', 'i', 'b', '/', 'g', 'c', 'c', '/', 'a', 'a', 'r', 'c',
      'h', '6', '4', '-', 'a', 'm', 'a', 'z', 'o', 'n', '-', 'l', 'i', 'n', 'u', 'x', '/',
      '1', '1', '/', 'i', 'n', 'c', 'l', 'u', 'd', 'e'],
     ['/', 'u', 's', 'r', '/', 'l', 'o', 'c', 'a', 'l', '/', 'i', 'n', 'c', 'l', 'u', 'd',
      'e'],
     ['/', 'u', 's', 'r', '/', 'i', 'n', 'c', 'l', 'u', 'd', 'e']]
  preInclude := ['s', 't', 'd', 'c', '-', 'p', 'r', 'e', 'd', 'e', 'f', '.', 'h']
  predefined := predefined
  builtins :=
    [['_', '_', 'T', 'I', 'M', 'E', 'S', 'T', 'A', 'M', 'P', '_', '_'],
     ['_', '_', 'T', 'I', 'M', 'E', '_', '_'],
     ['_', '_', 'D', 'A', 'T', 'E', '_', '_'],
     ['_', '_', 'F', 'I', 'L', 'E', '_', '_'],
     ['_', '_', 'B', 'A', 'S', 'E', '_', 'F', 'I', 'L', 'E', '_', '_'],
     ['_', '_', 'L', 'I', 'N', 'E', '_', '_'],
     ['_', '_', 'I', 'N', 'C', 'L', 'U', 'D', 'E', '_', 'L', 'E', 'V', 'E', 'L', '_', '_'],
     ['_', '_', 'C', 'O', 'U', 'N', 'T', 'E', 'R', '_', '_'],
     ['_', '_', 'h', 'a', 's', '_', 'a', 't', 't', 'r', 'i', 'b', 'u', 't', 'e'],
     ['_', '_', 'h', 'a', 's', '_', 'c', '_', 'a', 't', 't', 'r', 'i', 'b', 'u', 't', 'e'],
     ['_', '_', 'h', 'a', 's', '_', 'c', 'p', 'p', '_', 'a', 't', 't', 'r', 'i', 'b', 'u',
      't', 'e'],
     ['_', '_', 'h', 'a', 's', '_', 'b', 'u', 'i', 'l', 't', 'i', 'n'],
     ['_', '_', 'h', 'a', 's', '_', 'i', 'n', 'c', 'l', 'u', 'd', 'e'],
     ['_', '_', 'h', 'a', 's', '_', 'i', 'n', 'c', 'l', 'u', 'd', 'e', '_', 'n', 'e', 'x',
      't'],
     ['_', 'P', 'r', 'a', 'g', 'm', 'a']]
  includeLimit := 200
  intmaxWidth := 64

def inputs : Q.Preprocessing.Inputs where
  fileSystem := fileSystem
  installation := installation
  arguments :=
    [['-', 's', 't', 'd', '=', 'c', '9', '9'],
     ['-', 'i', 's', 'y', 's', 't', 'e', 'm'],
     ['i', 'n', 'c', 'l', 'u', 'd', 'e'],
     ['b', 'a', 'r', 'r', 'e', 't', 't', '.', 'c']]

end Fe.Generated.Cpp.Br

end

section
@[expose] public section

namespace Fe.Generated.Certified.BrNumbered

set_option maxRecDepth 100000

def source : List (Nat × Nat) :=
[(7, 27410971449368611),
 (7, 27917100398244466),
 (7, 9605540277848610),
 (7, 12794382926570044),
 (7, 9045725685902953),
 (7, 30803244462776368),
 (7, 29673814768902509),
 (7, 9045725685900654),
 (7, 32215094484148273),
 (7, 28276606056163631),
 (7, 12775657053564773),
 (7, 13060434590790256),
 (7, 9063412610900584),
 (7, 9605540277848628),
 (7, 31069370053518140),
 (7, 17562973445565796),
 (7, 13827608725823522),
 (7, 28554808233435680),
 (7, 2825892576261236),
 (7, 13827608723196426),
 (7, 33051746585092640),
 (7, 29665323866088804),
 (7, 13827606007673966),
 (7, 2825788707582752),
 (7, 29592394246660874),
 (7, 13340806046573422),
 (7, 13075866492105843),
 (7, 2872062668448360),
 (7, 28821929497491828),
 (7, 31075950044017952),
 (7, 32195248312575077),
 (7, 26802195507279136),
 (7, 28552639587957620),
 (7, 32491071655535972),
 (7, 32405237892278121),
 (7, 29683654807678824),
 (7, 16734975905854574),
 (7, 28539359489258506),
 (7, 29107867096522854),
 (7, 32772495092508014),
 (7, 14130323997160736),
 (7, 31658736686429279),
 (7, 31091029455496293),
 (7, 9117586061486451),
 (7, 31362608844926828),
 (7, 32772496514115438),
 (7, 32662347770180662),
 (7, 9119784916840569),
 (7, 29590557062817907),
 (7, 16734975905854574),
 (7, 28539359489258506),
 (7, 29590556995297382),
 (7, 16734975838876782),
 (7, 27622069476795146),
 (7, 13075892195717729),
 (7, 9045725952352867),
 (7, 30508623346147377),
 (7, 32216185410249845),
 (7, 9045030105214569),
 (7, 2825968761905201),
 (7, 31077842728067107),
 (7, 32421734845344867),
 (7, 29324414900528244),
 (7, 14672102744465442),
 (7, 28259031419456010),
 (7, 29681790803273317),
 (7, 31362608794005095),
 (7, 28563565969434478),
 (7, 14390558679856223),
 (7, 33051746585092640),
 (7, 29680717028877668),
 (7, 14109080984381294),
 (7, 31373508611158816),
 (7, 30792291994068073),
 (7, 29677425830490211),
 (7, 31352712245944420),
 (7, 29677425695945582),
 (7, 29681454571724900),
 (7, 2879798999213434),
 (7, 30727091073412982),
 (7, 33258527635238245),
 (7, 9055758698441071),
 (7, 29681454576594537),
 (7, 2879798999213434),
 (7, 27410971449892899),
 (7, 27917100398244466),
 (7, 13827608725823522),
 (7, 32213909928812598),
 (7, 2852559143597157),
 (7, 27410971449434147),
 (7, 32193101118665330),
 (7, 29605885549831269),
 (7, 2825955875906414),
 (7, 27410971449434147),
 (7, 32193101118665330),
 (7, 29605885549831269),
 (7, 27431110181020526),
 (7, 30520695278758260),
 (7, 32772495092575849),
 (7, 30519283643528753),
 (7, 28554808233451371),
 (7, 33042959148479604),
 (7, 13920291418301795),
 (7, 2860246900170550),
 (7, 9045727175641610),
 (7, 32195221452239921),
 (7, 28554726949021042),
 (7, 31077895428601188),
 (7, 31352712042521187),
 (7, 32772495093560174),
 (7, 27423058899710515),
 (7, 14109195744012647),
 (7, 2825999246242096),
 (7, 9018237489121802),
 (7, 9135238377595680),
 (7, 32755766514708073),
 (7, 30724891391063072),
 (7, 9053517849913185),
 (7, 29599025358119009),
 (7, 11668426258084974),
 (7, 14973287796580401),
 (7, 14109200537889065),
 (7, 2825788001499958),
 (7, 13920291417759754),
 (7, 32481163166900022),
 (7, 32772495222258976),
 (7, 27347231252100657),
 (7, 9053518130326816),
 (7, 2879798006395699),
 (7, 34657084928696330),
 (7, 30515194880884000),
 (7, 2879797854740581),
 (7, 32217290123649056),
 (7, 2880116576362606),
 (7, 9067883386833533),
 (7, 32762639518097954),
 (7, 2869863364374132),
 (7, 29661993878449769),
 (7, 11650878049495150),
 (7, 33060551330396960),
 (7, 26858236218994290),
 (7, 32779076359053666),
 (7, 28538328494469727),
 (7, 16652310569563176),
 (3, 687392)]

end Fe.Generated.Certified.BrNumbered

end

section
@[expose] public section

namespace Q.Examples.Fixtures.Platforms

open Q

abbrev referenceClang : Platform := aarch64AppleDarwinUnder clangGnu99

end Q.Examples.Fixtures.Platforms

end

section
@[expose] public section

namespace Fe.Sx

open Q Q.Preprocessing Q.Examples.Mk.Basic Q.Examples.Mk.Transcriptions
  Q.Examples.Mk.Br
open Q.Examples.Fixtures.Platforms (referenceClang)

set_option maxRecDepth 100000

def brText : List UInt8 := S1.unchunk Generated.Certified.BrNumbered.source

set_option maxHeartbeats 0

#time theorem br_preprocessed :
    (Cpp.preprocess 100000 Generated.Cpp.Br.inputs true).any
      (Cpp.renderedForTheCertificate {} brText) = true := by
  decide +kernel

end Fe.Sx

end
