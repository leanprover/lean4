module

public import Verif.LeanExport.Spec.JsonText
import all Verif.LeanExport.Spec.JsonText

/-!
# A JSON parser

`parseJson` reads a JSON text (`Verif.LeanExport.Spec.JsonText`) into its
value: a plain recursive-descent parser over the byte list, written for
clarity, not speed.  It is the relation's executable reading —
`parseJson_eq_some_iff` (`Verif.LeanExport.Proof.JsonParseCorrect`) says it
returns `v` exactly when `JsonText b v` — and the route by which the
grammar's unambiguity (`jsonText_det`) and the line scanner's
correctness (`Verif.LeanExport.Scan`) are proved.  Nothing in the
reader runs it.

Every reader takes the input from its first byte and returns the value
with the UNREAD REST.  The array and object readers are split at the
points where the reader is between two tokens — after the opening
bracket, at an element (member), after an element (member) — which are
the states a byte-at-a-time scanner passes through.  A reader that
continues after a value it read guards the recursion with
`rest.length < l.length`, which makes termination the input's length;
the guard always holds (`Verif.LeanExport.Proof.JsonParseCorrect`).
-/

@[expose] public section

namespace LeanExport.Spec.Json

/-! ## Character classes -/

/-- JSON whitespace. -/
def isWs (c : UInt8) : Bool := c == 0x20 || c == 0x09 || c == 0x0A || c == 0x0D

/-- A decimal digit. -/
def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- Skip whitespace. -/
def skipWs (l : List UInt8) : List UInt8 := l.dropWhile isWs

/-- The rest after the literal `lit`, when the input starts with it. -/
def literal (lit : List UInt8) (l : List UInt8) : Option (List UInt8) :=
  if lit.isPrefixOf l then some (l.drop lit.length) else none

/-! ## Numbers -/

/-- An `int`: a digit run, `0` alone or not starting with `0`.  The run
is taken whole, so an `int` is never followed by a digit. -/
def parseInt (l : List UInt8) : Option (Nat × List UInt8) :=
  let ds := l.takeWhile isDigit
  if ds.isEmpty || (ds.head? == some 0x30 && ds.length != 1) then none
  else some (digitsValue ds, l.dropWhile isDigit)

/-- A `number`: an optional minus and an `int`. -/
def parseNumber (l : List UInt8) : Option (Int × List UInt8) :=
  match l with
  | 0x2D :: r => (parseInt r).map fun (n, r) => (-(n : Int), r)
  | _ => (parseInt l).map fun (n, r) => ((n : Int), r)

/-! ## Strings -/

/-- The contents of a string whose opening quote has been read, up to
its closing quote, stepping over every `\x` pair, and the rest after
the quote; `none` when the string does not close or holds a byte below
`0x20`. -/
def strBody : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c :: l =>
    if c == 0x22 then some ([], l)
    else if c == 0x5C then
      match l with
      | [] => none
      | d :: l' =>
        if d < 0x20 then none
        else (strBody l').map fun (body, r) => (c :: d :: body, r)
    else if c < 0x20 then none
    else (strBody l).map fun (body, r) => (c :: body, r)

/-- The four hexadecimal digits a list starts with, as a number. -/
def hex4 : List UInt8 → Option Nat
  | a :: b :: c :: d :: _ =>
    match hexValue? a, hexValue? b, hexValue? c, hexValue? d with
    | some a, some b, some c, some d => some (((a * 16 + b) * 16 + c) * 16 + d)
    | _, _, _, _ => none
  | _ => none

/-- The character a two-character escape `\e` stands for. -/
def shortEscape? (e : UInt8) : Option Char :=
  if e == 0x22 then some '"'
  else if e == 0x5C then some '\\'
  else if e == 0x2F then some '/'
  else if e == 0x62 then some (Char.ofNat 0x08)
  else if e == 0x66 then some (Char.ofNat 0x0C)
  else if e == 0x6E then some '\n'
  else if e == 0x72 then some '\r'
  else if e == 0x74 then some '\t'
  else none

/-- The text of a string's contents, read left to right: a run of
unescaped bytes up to the next backslash is UTF-8 text, a short escape
its character, `\uXXXX` the character with that code point, and a high
surrogate escape followed by a low one the character the pair encodes. -/
def unescape (l : List UInt8) : Option String :=
  match l with
  | [] => some ""
  | c :: l' =>
    if c == 0x5C then
      match l' with
      | [] => none
      | d :: l'' =>
        if d == 0x75 then
          match hex4 l'' with
          | none => none
          | some u =>
            if u < 0xD800 || 0xE000 ≤ u then
              (String.singleton (Char.ofNat u) ++ ·) <$> unescape (l''.drop 4)
            else if 0xDC00 ≤ u then none
            else if (l''.drop 4).take 2 == [0x5C, 0x75] then
              match hex4 (l''.drop 6) with
              | none => none
              | some u2 =>
                if 0xDC00 ≤ u2 && u2 < 0xE000 then
                  (String.singleton
                    (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00))) ++ ·) <$>
                    unescape (l''.drop 10)
                else none
            else none
        else
          match shortEscape? d with
          | some e => (String.singleton e ++ ·) <$> unescape l''
          | none => none
    else
      match String.fromUTF8? ⟨⟨(c :: l').takeWhile (· != 0x5C)⟩⟩ with
      | none => none
      | some s => (s ++ ·) <$> unescape ((c :: l').dropWhile (· != 0x5C))
termination_by l.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_drop]
  all_goals try omega
  have hc : (c != 0x5C) = true := by simpa using ‹¬ (c == 0x5C) = true›
  simp only [List.dropWhile_cons, hc, ↓reduceIte]
  have := (List.dropWhile_suffix (l := l') (p := (· != 0x5C))).length_le
  omega

/-- A string whose opening quote has been read: its text and the rest. -/
def parseStringRest (l : List UInt8) : Option (String × List UInt8) :=
  match strBody l with
  | none => none
  | some (body, r) => (unescape body).map (·, r)

theorem strBody_length {l body r : List UInt8} (h : strBody l = some (body, r)) :
    r.length < l.length := by
  revert body r
  fun_induction strBody l with
  | case5 c d l' _ _ _ ih | case7 c l' _ _ _ ih =>
    intro body r h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', r'⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    have := ih hs
    simp only [List.length_cons, ← he.2]; omega
  | _ => intro body r h; simp_all

theorem parseStringRest_length {l r : List UInt8} {s : String}
    (h : parseStringRest l = some (s, r)) : r.length < l.length := by
  unfold parseStringRest at h
  split at h
  · simp at h
  · rename_i body r' hb
    cases hu : unescape body with
    | none => simp [hu] at h
    | some s' =>
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact strBody_length hb

/-! ## Values -/

mutual

/-- A value. -/
def parseValue (l : List UInt8) : Option (Json × List UInt8) :=
  match l with
  | [] => none
  | c :: r =>
    if c == 0x22 then (parseStringRest r).map fun (s, r) => (.str s, r)
    else if c == 0x5B then (parseArrayRest r).map fun (xs, r) => (.arr xs, r)
    else if c == 0x7B then (parseObjectRest r).map fun (kvs, r) => (.obj kvs, r)
    else if c == 0x6E then (literal [0x75, 0x6C, 0x6C] r).map (.null, ·)
    else if c == 0x74 then (literal [0x72, 0x75, 0x65] r).map (.bool true, ·)
    else if c == 0x66 then (literal [0x61, 0x6C, 0x73, 0x65] r).map (.bool false, ·)
    else (parseNumber (c :: r)).map fun (n, r) => (.num n, r)
termination_by (l.length, 2)

/-- An array whose `[` has been read: its elements and the rest after
its `]`. -/
def parseArrayRest (l : List UInt8) : Option (List Json × List UInt8) :=
  match _h : skipWs l with
  | 0x5D :: r => some ([], r)
  | l' => parseElements l'
termination_by (l.length, 4)
decreasing_by
  exact Prod.Lex.right' _ (_h ▸ (List.dropWhile_suffix _).length_le) (by omega)

/-- The elements of an array, from the first byte of one. -/
def parseElements (l : List UInt8) : Option (List Json × List UInt8) :=
  match parseValue l with
  | none => none
  | some (v, r) =>
    if _h : r.length < l.length then (parseAfterElement r).map fun (vs, r) => (v :: vs, r)
    else none
termination_by (l.length, 3)

/-- The rest of an array after an element: `,` and the next element, or
`]`. -/
def parseAfterElement (l : List UInt8) : Option (List Json × List UInt8) :=
  match _h : skipWs l with
  | 0x2C :: r => parseElements (skipWs r)
  | 0x5D :: r => some ([], r)
  | _ => none
termination_by (l.length, 0)
decreasing_by
  apply Prod.Lex.left
  have h1 := (List.dropWhile_suffix (l := r) (p := isWs)).length_le
  have h2 := congrArg List.length _h
  have h3 := (List.dropWhile_suffix (l := l) (p := isWs)).length_le
  simp only [skipWs, List.length_cons] at h1 h2 h3 ⊢
  omega

/-- An object whose `{` has been read: its members and the rest after
its `}`. -/
def parseObjectRest (l : List UInt8) : Option (List (String × Json) × List UInt8) :=
  match _h : skipWs l with
  | 0x7D :: r => some ([], r)
  | l' => parseMembers l'
termination_by (l.length, 4)
decreasing_by
  exact Prod.Lex.right' _ (_h ▸ (List.dropWhile_suffix _).length_le) (by omega)

/-- The members of an object, from the opening quote of a key. -/
def parseMembers (l : List UInt8) : Option (List (String × Json) × List UInt8) :=
  match l with
  | 0x22 :: l₁ =>
    match _hs : parseStringRest l₁ with
    | none => none
    | some (k, r₁) =>
      match _h : skipWs r₁ with
      | 0x3A :: r₂ =>
        match parseValue (skipWs r₂) with
        | none => none
        | some (v, r₃) =>
          if _h : r₃.length < l₁.length then
            (parseAfterMember r₃).map fun (kvs, r) => ((k, v) :: kvs, r)
          else none
      | _ => none
  | _ => none
termination_by (l.length, 3)
decreasing_by
  · apply Prod.Lex.left
    have h1 := parseStringRest_length _hs
    have h2 := congrArg List.length _h
    have h3 := (List.dropWhile_suffix (l := r₁) (p := isWs)).length_le
    have h4 := (List.dropWhile_suffix (l := r₂) (p := isWs)).length_le
    simp only [skipWs, List.length_cons] at h1 h2 h3 h4 ⊢
    omega
  · exact Prod.Lex.left _ _ (by simp only [List.length_cons]; omega)

/-- The rest of an object after a member: `,` and the next member, or
`}`. -/
def parseAfterMember (l : List UInt8) : Option (List (String × Json) × List UInt8) :=
  match _h : skipWs l with
  | 0x2C :: r => parseMembers (skipWs r)
  | 0x7D :: r => some ([], r)
  | _ => none
termination_by (l.length, 0)
decreasing_by
  apply Prod.Lex.left
  have h1 := (List.dropWhile_suffix (l := r) (p := isWs)).length_le
  have h2 := congrArg List.length _h
  have h3 := (List.dropWhile_suffix (l := l) (p := isWs)).length_le
  simp only [skipWs, List.length_cons] at h1 h2 h3 ⊢
  omega

end

/-! ## Texts -/

/-- A JSON text over a byte list: whitespace, a value, whitespace. -/
def parseText (l : List UInt8) : Option Json :=
  match parseValue (skipWs l) with
  | none => none
  | some (v, r) => if skipWs r = [] then some v else none

/-- **The value of a JSON text**, or `none` when the bytes are not one. -/
def parseJson (b : ByteArray) : Option Json := parseText b.data.toList

end LeanExport.Spec.Json
