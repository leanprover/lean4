/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

prelude
public import LeanExport.Scan.Records
public import Init.Data.ByteArray.Basic
import Init.Omega

public section

/-!
# The line writer for the export format

`writeLine` appends one line of the NDJSON export format, the record and its newline, to a
`ByteArray`. It is the inverse of the scanner `LeanExport.Scan.scanLineFwd`: the scanner reads back
every line it writes (`scanLineFwd_writeLine`, proved in `tests/verif/Verif/LeanExport`).

The bytes are those `Lean.Json.compress` would print for the line's JSON value: keys in sorted
order, no whitespace, numbers in decimal, and strings escaped like `Lean.Json.escape` does (`"`,
`\`, `\n` and `\r` by their short escapes, other control characters as `\u00xx`, everything else
verbatim).

Two lines carry data the records drop: the `meta` header and the `data` object of an `mdata`
expression. For these `writeLine` writes an empty object; the exporter writes the real data with
`writeHeaderLine` and `writeMdataLine`, which take it as already rendered JSON.
-/

namespace LeanExport.Scan

/-- Appends the bytes of a string literal. -/
@[inline] def pushLit (b : ByteArray) (s : String) : ByteArray :=
  b ++ s.toUTF8

/-- The decimal digits of `n`, most significant first. `fuel` bounds the digit count. -/
def pushDigits64 (b : ByteArray) (n : UInt64) : (fuel : Nat) → ByteArray
  | 0 => b
  | fuel + 1 =>
    if n < 10 then b.push (48 + n.toUInt8)
    else (pushDigits64 b (n / 10) fuel).push (48 + (n % 10).toUInt8)

/-- The decimal digits of `n`, most significant first, for numbers beyond `UInt64`. -/
def pushDigitsNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then b.push (48 + n.toUInt8)
  else (pushDigitsNat b (n / 10)).push (48 + (n % 10).toUInt8)

/-- Appends `n` in decimal. -/
def pushNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 10 then b.push (48 + n.toUInt8)
  else if n < UInt64.size then pushDigits64 b n.toUInt64 20
  else pushDigitsNat b n

@[inline] def pushBool (b : ByteArray) (x : Bool) : ByteArray :=
  if x then pushLit b "true" else pushLit b "false"

/-- A lowercase hexadecimal digit. -/
@[inline] def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

/-- The bytes of `s` from `i` on, escaped. -/
def pushEscaped (b : ByteArray) (s : @& String) (i : Nat) : ByteArray :=
  if h : i < s.utf8ByteSize then
    let c := s.getUTF8Byte ⟨i⟩ h
    let b :=
      if c == 34 then (b.push 92).push 34
      else if c == 92 then (b.push 92).push 92
      else if c < 32 then
        if c == 10 then (b.push 92).push 110
        else if c == 13 then (b.push 92).push 114
        else pushLit b "\\u00" |>.push (hexDigit (c / 16)) |>.push (hexDigit (c % 16))
      else b.push c
    pushEscaped b s (i + 1)
  else b
termination_by s.utf8ByteSize - i

/-- Appends `s` as a JSON string. -/
def pushStr (b : ByteArray) (s : @& String) : ByteArray :=
  (pushEscaped (b.push 34) s 0).push 34

/-- The bytes of `a` from `i` on, two lowercase hexadecimal digits each. -/
def pushHexFrom (b : ByteArray) (a : @& ByteArray) (i : Nat) : ByteArray :=
  if h : i < a.size then
    pushHexFrom ((b.push (hexDigit (a[i] / 16))).push (hexDigit (a[i] % 16))) a (i + 1)
  else b
termination_by a.size - i

/-- Appends `a` as a JSON string of lowercase hexadecimal digits. -/
def pushHex (b : ByteArray) (a : @& ByteArray) : ByteArray :=
  (pushHexFrom (b.push 34) a 0).push 34

def pushNatListRest (b : ByteArray) : List Nat → ByteArray
  | [] => b
  | n :: ns => pushNatListRest (pushNat (b.push 44) n) ns

/-- Appends `[n₁,…,nₖ]`. -/
def pushNatList (b : ByteArray) : List Nat → ByteArray
  | [] => pushLit b "[]"
  | n :: ns => (pushNatListRest (pushNat (b.push 91) n) ns).push 93

def BinderInfoRec.spelling : BinderInfoRec → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

def pushHints (b : ByteArray) : HintsRec → ByteArray
  | .abbrev => pushLit b "\"abbrev\""
  | .opaque => pushLit b "\"opaque\""
  | .regular n => (pushNat (pushLit b "{\"regular\":") n).push 125

def pushRule (b : ByteArray) (r : RuleRec) : ByteArray :=
  let b := pushNat (pushLit b "{\"ctor\":") r.ctor
  let b := pushNat (pushLit b ",\"nfields\":") r.nfields
  (pushNat (pushLit b ",\"rhs\":") r.rhs).push 125

def pushRulesRest (b : ByteArray) : List RuleRec → ByteArray
  | [] => b
  | r :: rs => pushRulesRest (pushRule (b.push 44) r) rs

def pushRules (b : ByteArray) : List RuleRec → ByteArray
  | [] => pushLit b "[]"
  | r :: rs => (pushRulesRest (pushRule (b.push 91) r) rs).push 93

/-- `"levelParams":…,"name":…`, the two `CVRec` fields that sort before the next key. -/
@[inline] def pushLevelParamsName (b : ByteArray) (cv : CVRec) : ByteArray :=
  let b := pushNatList (pushLit b "\"levelParams\":") cv.levelParams
  pushNat (pushLit b ",\"name\":") cv.name

def pushIndType (b : ByteArray) (t : IndTypeRec) : ByteArray :=
  let b := pushNatList (pushLit b "{\"all\":") t.all
  let b := pushNatList (pushLit b ",\"ctors\":") t.ctors
  let b := pushBool (pushLit b ",\"hasEta\":") t.hasEta
  let b := pushBool (pushLit b ",\"hasLargeElim\":") t.hasLargeElim
  let b := pushBool (pushLit b ",\"hasProjections\":") t.hasProjections
  let b := pushBool (pushLit b ",\"isImpredicative\":") t.isImpredicative
  let b := pushBool (pushLit b ",\"isK\":") t.isK
  let b := pushBool (pushLit b ",\"isRec\":") t.isRec
  let b := pushBool (pushLit b ",\"isUnsafe\":") t.isUnsafe
  let b := pushLevelParamsName (b.push 44) t.cv
  let b := pushNat (pushLit b ",\"numIndices\":") t.numIndices
  let b := pushNat (pushLit b ",\"numNested\":") t.numNested
  let b := pushNat (pushLit b ",\"numParams\":") t.numParams
  (pushNat (pushLit b ",\"type\":") t.cv.type).push 125

def pushIndCtor (b : ByteArray) (c : IndCtorRec) : ByteArray :=
  let b := pushNat (pushLit b "{\"cidx\":") c.cidx
  let b := pushNat (pushLit b ",\"induct\":") c.induct
  let b := pushBool (pushLit b ",\"isUnsafe\":") c.isUnsafe
  let b := pushLevelParamsName (b.push 44) c.cv
  let b := pushNat (pushLit b ",\"numFields\":") c.numFields
  let b := pushNat (pushLit b ",\"numParams\":") c.numParams
  (pushNat (pushLit b ",\"type\":") c.cv.type).push 125

def pushIndRec (b : ByteArray) (r : IndRecRec) : ByteArray :=
  let b := pushNatList (pushLit b "{\"all\":") r.all
  let b := pushBool (pushLit b ",\"isUnsafe\":") r.isUnsafe
  let b := pushBool (pushLit b ",\"k\":") r.k
  let b := pushLevelParamsName (b.push 44) r.cv
  let b := pushNat (pushLit b ",\"numIndices\":") r.numIndices
  let b := pushNat (pushLit b ",\"numMinors\":") r.numMinors
  let b := pushNat (pushLit b ",\"numMotives\":") r.numMotives
  let b := pushNat (pushLit b ",\"numParams\":") r.numParams
  let b := pushRules (pushLit b ",\"rules\":") r.rules
  (pushNat (pushLit b ",\"type\":") r.cv.type).push 125

/-- Appends `[x₁,…,xₖ]`, each element by `f`. -/
@[specialize] def pushListWith {α : Type} (f : ByteArray → α → ByteArray) (b : ByteArray) :
    List α → ByteArray
  | [] => pushLit b "[]"
  | x :: xs => (go (f (b.push 91) x) xs).push 93
where
  go (b : ByteArray) : List α → ByteArray
    | [] => b
    | x :: xs => go (f (b.push 44) x) xs

def pushDecl (b : ByteArray) : DeclRec → ByteArray
  | .ax cv isUnsafe =>
    let b := pushBool (pushLit b "{\"axiom\":{\"isUnsafe\":") isUnsafe
    let b := pushLevelParamsName (b.push 44) cv
    (pushNat (pushLit b ",\"type\":") cv.type).push 125
  | .defn cv value hints safety all =>
    let b := pushNatList (pushLit b "{\"def\":{\"all\":") all
    let b := pushHints (pushLit b ",\"hints\":") hints
    let b := pushLevelParamsName (b.push 44) cv
    let b := pushStr (pushLit b ",\"safety\":") safety
    let b := pushNat (pushLit b ",\"type\":") cv.type
    (pushNat (pushLit b ",\"value\":") value).push 125
  | .thm cv value all =>
    let b := pushNatList (pushLit b "{\"thm\":{\"all\":") all
    let b := pushLevelParamsName (b.push 44) cv
    let b := pushNat (pushLit b ",\"type\":") cv.type
    (pushNat (pushLit b ",\"value\":") value).push 125
  | .opaq cv value isUnsafe all =>
    let b := pushNatList (pushLit b "{\"opaque\":{\"all\":") all
    let b := pushBool (pushLit b ",\"isUnsafe\":") isUnsafe
    let b := pushLevelParamsName (b.push 44) cv
    let b := pushNat (pushLit b ",\"type\":") cv.type
    (pushNat (pushLit b ",\"value\":") value).push 125
  | .quot cv kind =>
    let b := pushStr (pushLit b "{\"quot\":{\"kind\":") kind
    let b := pushLevelParamsName (b.push 44) cv
    (pushNat (pushLit b ",\"type\":") cv.type).push 125
  | .ind types ctors recs =>
    let b := pushListWith pushIndCtor (pushLit b "{\"inductive\":{\"ctors\":") ctors
    let b := pushListWith pushIndRec (pushLit b ",\"recs\":") recs
    (pushListWith pushIndType (pushLit b ",\"types\":") types).push 125

/-- `{"ie":i,"mdata":{"data":<data>,"expr":e}}` and a newline, with `data` a rendered JSON object. -/
def writeMdataLine (i : Nat) (data : @& String) (e : Nat) (b : ByteArray) : ByteArray :=
  let b := pushNat (pushLit b "{\"ie\":") i
  let b := (pushLit b ",\"mdata\":{\"data\":") ++ data.toUTF8
  pushLit (pushNat (pushLit b ",\"expr\":") e) "}}\n"

/-- `{"meta":<m>}` and a newline, with `m` a rendered JSON object. -/
def writeHeaderLine (m : @& String) (b : ByteArray) : ByteArray :=
  pushLit ((pushLit b "{\"meta\":") ++ m.toUTF8) "}\n"

def writeNameLine (i : Nat) (r : NameRec) (b : ByteArray) : ByteArray :=
  let b := pushNat (pushLit b "{\"in\":") i
  match r with
  | .str pre s =>
    let b := pushNat (pushLit b ",\"str\":{\"pre\":") pre
    pushLit (pushStr (pushLit b ",\"str\":") s) "}}\n"
  | .num pre n =>
    let b := pushNat (pushLit b ",\"num\":{\"i\":") n
    pushLit (pushNat (pushLit b ",\"pre\":") pre) "}}\n"

def writeLevelLine (i : Nat) (r : LevelRec) (b : ByteArray) : ByteArray :=
  let b := pushNat (pushLit b "{\"il\":") i
  match r with
  | .succ u => pushLit (pushNat (pushLit b ",\"succ\":") u) "}\n"
  | .max u v => pushLit (pushNatList (pushLit b ",\"max\":") [u, v]) "}\n"
  | .imax u v => pushLit (pushNatList (pushLit b ",\"imax\":") [u, v]) "}\n"
  | .param n => pushLit (pushNat (pushLit b ",\"param\":") n) "}\n"

/-- The `binderInfo`, `body`, `name` and `type` fields of a binder, and the closing braces. -/
@[inline] def pushBinder (b : ByteArray) (name : Nat) (bi : BinderInfoRec) (type body : Nat) :
    ByteArray :=
  let b := pushStr (pushLit b "{\"binderInfo\":") bi.spelling
  let b := pushNat (pushLit b ",\"body\":") body
  let b := pushNat (pushLit b ",\"name\":") name
  pushLit (pushNat (pushLit b ",\"type\":") type) "}}\n"

def writeExprLine (i : Nat) (r : ExprRec) (b : ByteArray) : ByteArray :=
  -- `ie` sorts after `app`, `bvar`, `const` and `forallE` and before the other payload keys.
  match r with
  | .byteArrayVal a =>
    let b := pushHex (pushLit b "{\"byteArrayVal\":") a
    pushLit (pushNat (pushLit b ",\"ie\":") i) "}\n"
  | .bvar k =>
    pushLit (pushNat (pushLit (pushNat (pushLit b "{\"bvar\":") k) ",\"ie\":") i) "}\n"
  | .app fn arg =>
    let b := pushNat (pushLit b "{\"app\":{\"arg\":") arg
    let b := pushNat (pushLit b ",\"fn\":") fn
    pushLit (pushNat (pushLit b "},\"ie\":") i) "}\n"
  | .const name us =>
    let b := pushNat (pushLit b "{\"const\":{\"name\":") name
    let b := pushNatList (pushLit b ",\"us\":") us
    pushLit (pushNat (pushLit b "},\"ie\":") i) "}\n"
  | .forallE name bi type body =>
    let b := pushStr (pushLit b "{\"forallE\":{\"binderInfo\":") bi.spelling
    let b := pushNat (pushLit b ",\"body\":") body
    let b := pushNat (pushLit b ",\"name\":") name
    let b := pushNat (pushLit b ",\"type\":") type
    pushLit (pushNat (pushLit b "},\"ie\":") i) "}\n"
  | .lam name bi type body =>
    pushBinder (pushLit (pushNat (pushLit b "{\"ie\":") i) ",\"lam\":") name bi type body
  | .letE name type value body nondep =>
    let b := pushNat (pushLit b "{\"ie\":") i
    let b := pushNat (pushLit b ",\"letE\":{\"body\":") body
    let b := pushNat (pushLit b ",\"name\":") name
    let b := pushBool (pushLit b ",\"nondep\":") nondep
    let b := pushNat (pushLit b ",\"type\":") type
    pushLit (pushNat (pushLit b ",\"value\":") value) "}}\n"
  | .mdata e => writeMdataLine i "{}" e b
  | .natVal n =>
    let b := pushNat (pushLit b "{\"ie\":") i
    pushLit (pushNat (pushLit b ",\"natVal\":\"") n) "\"}\n"
  | .proj typeName idx struct =>
    let b := pushNat (pushLit b "{\"ie\":") i
    let b := pushNat (pushLit b ",\"proj\":{\"idx\":") idx
    let b := pushNat (pushLit b ",\"struct\":") struct
    pushLit (pushNat (pushLit b ",\"typeName\":") typeName) "}}\n"
  | .sort u =>
    pushLit (pushNat (pushLit (pushNat (pushLit b "{\"ie\":") i) ",\"sort\":") u) "}\n"
  | .strVal s =>
    pushLit (pushStr (pushLit (pushNat (pushLit b "{\"ie\":") i) ",\"strVal\":") s) "}\n"

def writeDeclLine (d : DeclRec) (b : ByteArray) : ByteArray :=
  pushLit (pushDecl b d) "}\n"

/-- Appends the line of `r`, with its newline, to `b`. -/
@[inline] def writeLine (r : LineRec) (b : ByteArray) : ByteArray :=
  match r with
  | .name i r => writeNameLine i r b
  | .level i r => writeLevelLine i r b
  | .expr i r => writeExprLine i r b
  | .decl d => writeDeclLine d b
  | .header => pushLit b "{\"meta\":{}}\n"

end LeanExport.Scan
