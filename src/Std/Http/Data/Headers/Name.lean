/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.Data.ToString
public import Init.Data.LawfulHashable
public import Std.Http.Internal
public import Std.Http.Data.Headers.Bytes
import Init.Data.String.Search
import Init.Data.String.Iter
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

public section

/-!
# Header Names

This module defines the `Name` type, which represents validated HTTP header names that conform to
HTTP standards.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#section-5
-/

namespace Std.Http.Header

set_option linter.all true

open Std.Http.Internal

/--
Proposition asserting that a string is a valid HTTP header name: all characters are valid token
characters and the string is non-empty.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-field-names
-/
abbrev IsValidHeaderName (s : String) : Prop :=
  isToken s

/--
A validated HTTP header name that ensures all characters conform to HTTP standards. Header names are
case-insensitive according to HTTP specifications.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-field-names
-/
@[ext]
structure Name where
  /--
  The lowercased normalized header name string.
  -/
  value : String

  /--
  The proof that it's a valid header name.
  -/
  isValidHeaderValue : IsValidHeaderName value := by decide

  /--
  The proof that we stored the header name in stored as a lower case string.
  -/
  isLowerCase : IsLowerCase value := by decide
deriving Repr, DecidableEq

namespace Name

instance : BEq Name where
  beq a b := a.value = b.value

instance : Hashable Name where
  hash x := Hashable.hash x.value

theorem beq_eq {x y : Name} : (x == y) = (x.value == y.value) :=
  rfl

set_option linter.extra.dupNamespace false in
@[deprecated Header.Name.beq_eq (since := "2026-06-04")]
theorem Name.beq_eq {x y : Name} : (x == y) = (x.value == y.value) :=
  Header.Name.beq_eq

instance : LawfulBEq Name where
  rfl {x} := by simp [beq_eq]
  eq_of_beq {x y} := by grind [beq_eq, Name.ext]

instance : LawfulHashable Name := inferInstance

instance : Inhabited Name where
  default := ⟨"_", by decide, by decide⟩

/--
Attempts to create a `Name` from a `String`, returning `none` if the string contains invalid
characters for HTTP header names or is empty.
-/
def ofString? (s : String) : Option Name :=
  let val :=
    if s.front?.all (!·.isWhitespace) && s.back?.all (!·.isWhitespace) then s
    else s.trimAscii.toString
  let lower : { v : String // IsLowerCase v } :=
    if h : val.all (fun c => !c.isUpper) then
      ⟨val, IsLowerCase.of_all_not_isUpper (by rwa [String.all_bool_eq] at h)⟩
    else
      ⟨val.toLower, IsLowerCase.isLowerCase_toLower⟩
  if h : isToken lower.val then some ⟨lower.val, h, lower.property⟩ else none

/--
Creates a `Name` from the bytes of a token: `none` unless there is at least one byte and every byte is
a `tchar`. The uppercase letters are lowered in place, so for such bytes this gives `ofString?` of the
string they encode without decoding or scanning a `String`.
-/
def ofAsciiBytes? (b : ByteArray) : Option Name :=
  let b := lower b 0 b.size
  if h : b.size ≠ 0 ∧ b.data.all fun x => x < 128 && Char.tchar (Char.ofUInt8 x) &&
      !(Char.ofUInt8 x).isUpper then
    have hl : ∀ x ∈ b.data.toList, (x < 128 ∧ Char.tchar (Char.ofUInt8 x)) ∧
        (Char.ofUInt8 x).isUpper = false := by
      intro x hx
      have := (Array.all_eq_true_iff_forall_mem.mp h.2) x (by simpa using hx)
      simpa [Bool.and_eq_true] using this
    have ha : b.data.all (· < 128) :=
      Array.all_eq_true_iff_forall_mem.mpr fun x hx => by simpa using (hl x (by simpa using hx)).1.1
    some ⟨ofAsciiBytes b ha,
      by
        have hne : b.data.toList ≠ [] := by
          intro e; apply h.1; simp [ByteArray.size, ← Array.length_toList, e]
        unfold IsValidHeaderName isToken
        rw [toList_ofAsciiBytes]
        exact decide_eq_true ⟨by simpa [List.isEmpty_iff] using hne,
          List.all_eq_true.mpr fun c hc => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
            exact (hl x hx).1.2⟩,
      IsLowerCase.of_all_not_isUpper (by
        rw [toList_ofAsciiBytes]
        exact List.all_eq_true.mpr fun c hc => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
          simpa using (hl x hx).2)⟩
  else
    none
where
  lower (b : ByteArray) (i n : Nat) : ByteArray :=
    if i < n then
      let c := b[i]!
      lower (if 'A'.toUInt8 ≤ c && c ≤ 'Z'.toUInt8 then b.set! i (c + 32) else b) (i + 1) n
    else
      b
  termination_by n - i

/--
Creates a `Name` from a string, panicking with an error message if the string contains invalid
characters for HTTP header names or is empty.
-/
def ofString! (s : String) : Name :=
  match ofString? s with
  | some res => res
  | none => panic! s!"invalid header name: {s.quote}"

/--
Converts the header name to title case (e.g., "Content-Type").

Note: some well-known headers have unconventional casing (e.g., "WWW-Authenticate"),
but since HTTP header names are case-insensitive, this always uses simple capitalization.
-/
@[inline]
def toCanonical (name : Name) : String :=
  let it := name.value.split '-'
    |>.map (·.copy.capitalize)

  it.intercalateString "-"

/--
Performs a case-insensitive comparison between a `Name` and a `String`. Returns `true` if they match.
-/
@[expose]
def is (name : Name) (s : String) : Bool :=
  name.value == s.toLower

instance : ToString Name where
  toString name := name.toCanonical

/--
Appends the canonical spelling, the same bytes as `toCanonical`.
-/
instance : Encode .v11 Name where
  encode out name :=
    let rec go (i : Nat) (upper : Bool) (out : ByteArray) : ByteArray :=
      if h : i < name.value.utf8ByteSize then
        let b := name.value.getUTF8Byte ⟨i⟩ h
        go (i + 1) (b == '-'.toUInt8) (out.push (if upper then b.toAsciiUpper else b))
      else
        out
      termination_by name.value.utf8ByteSize - i
    go 0 true out

/--
Standard Content-Type header name
-/
def contentType : Header.Name := .mk "content-type"

/--
Standard Content-Length header name
-/
def contentLength : Header.Name := .mk "content-length"

/--
Standard Host header name
-/
def host : Header.Name := .mk "host"

/--
Standard Authorization header name
-/
def authorization : Header.Name := .mk "authorization"

/--
Standard User-Agent header name
-/
def userAgent : Header.Name := .mk "user-agent"

/--
Standard Accept header name
-/
def accept : Header.Name := .mk "accept"

/--
Standard Connection header name
-/
def connection : Header.Name := .mk "connection"

/--
Standard Transfer-Encoding header name
-/
def transferEncoding : Header.Name := .mk "transfer-encoding"

/--
Standard Server header name
-/
def server : Header.Name := .mk "server"

/--
Standard Date header name
-/
def date : Header.Name := .mk "date"

/--
Standard Expect header name
-/
def expect : Header.Name := .mk "expect"

/--
Standard Cookie header name (client → server)
-/
def cookie : Header.Name := .mk "cookie"

/--
Standard Set-Cookie header name (server → client)
-/
def setCookie : Header.Name := .mk "set-cookie"

/--
Standard Location header name
-/
def location : Header.Name := .mk "location"

/--
Standard Proxy-Authorization header name
-/
def proxyAuthorization : Header.Name := .mk "proxy-authorization"

/--
Standard WWW-Authenticate header name
-/
def wwwAuthenticate : Header.Name := .mk "www-authenticate"

/--
Standard Proxy-Authenticate header name
-/
def proxyAuthenticate : Header.Name := .mk "proxy-authenticate"

/--
Standard Content-Encoding header name
-/
def contentEncoding : Header.Name := .mk "content-encoding"

/--
Standard Content-Language header name
-/
def contentLanguage : Header.Name := .mk "content-language"

/--
Standard Content-Location header name
-/
def contentLocation : Header.Name := .mk "content-location"

/--
Standard Last-Modified header name
-/
def lastModified : Header.Name := .mk "last-modified"

/--
Standard Digest header name
-/
def digest : Header.Name := .mk "digest"

/--
Standard Referer header name
-/
def referer : Header.Name := .mk "referer"

/--
Standard Origin header name
-/
def origin : Header.Name := .mk "origin"

/--
Standard Keep-Alive header name
-/
def keepAlive : Header.Name := .mk "keep-alive"

/--
Standard If-None-Match header name
-/
def ifNoneMatch : Header.Name := .mk "if-none-match"

/--
Standard If-Modified-Since header name
-/
def ifModifiedSince : Header.Name := .mk "if-modified-since"

end Std.Http.Header.Name
