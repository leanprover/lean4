/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Std.Http.Data.URI
public import Std.Http.Data.Headers.Name
public import Std.Http.Data.Headers.Value
public import Std.Internal.Parsec.Basic
import Init.Data.String.Search

public section

/-!
# Header Typeclass and Common Headers

This module defines the `Header` typeclass for typed HTTP headers and some common header parsers.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-representation-data-and-met
-/

namespace Std.Http

set_option linter.all true

open Std.Http.Internal

/--
Typeclass for typed HTTP headers that can be parsed from and serialized to header values.
-/
class Header (α : Type) where

  /--
  Parses a header value into the typed representation.
  -/
  parse : Header.Value → Option α

  /--
  Serializes the typed representation back to a name-value pair.
  -/
  serialize : α → Header.Name × Header.Value

/--
Appends the field line `Name: value\r\n`.
-/
def Internal.appendFieldLine (out : ByteArray) (name : Header.Name) (value : Header.Value) : ByteArray :=
  let out := (out ++ name).push ':'.toUInt8 |>.push ' '.toUInt8
  (out ++ value).push '\r'.toUInt8 |>.push '\n'.toUInt8

instance [h : Header α] : Encode .v11 α where
  encode out a :=
    let (name, value) := h.serialize a
    appendFieldLine out name value

namespace Header

/--
Splits a comma-separated list into its lowercased elements. Empty elements (`a, , b`) are skipped, as
a recipient must accept them (RFC 9110 §5.6.1.2), so an empty value is an empty list.
-/
private def parseTokenList (v : Value) : Option (Array String) :=
  some (go v.value 0 #[])
where
  -- `,` and whitespace are ASCII, so the bounds found on bytes are character boundaries.
  go (s : String) (start : Nat) (acc : Array String) : Array String :=
    let stop := Bytes.findByte s ','.toUInt8 start
    let a := Bytes.skipWhitespace s start stop
    let b := Bytes.skipWhitespaceBack s a stop
    let acc := if a < b then acc.push (String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩).toLower else acc
    if h : stop < s.utf8ByteSize then go s (stop + 1) acc else acc
  termination_by s.utf8ByteSize - start
  decreasing_by
    have : start ≤ stop := Bytes.le_findByte h
    omega

/--
The `Content-Length` header, representing the size of the message body in bytes.
Parses only valid natural number values.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6-2
-/
structure ContentLength where

  /--
  The content length in bytes.
  -/
  length : Nat
deriving BEq, Repr

namespace ContentLength

/--
Parses a content length header value.
-/
def parse (v : Value) : Option ContentLength :=
  let s := v.value
  if s.isEmpty || !Bytes.all (fun b => '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) s then none
  else some ⟨digits s 0 0⟩
where
  digits (s : String) (i acc : Nat) : Nat :=
    if i < s.utf8ByteSize then digits s (i + 1) (acc * 10 + (Bytes.get s i - '0'.toUInt8).toNat)
    else acc
  termination_by s.utf8ByteSize - i

/--
Serializes a content length header back to a name-value pair.
-/
def serialize (h : ContentLength) : Name × Value :=
  (Header.Name.contentLength, Value.ofString! (toString h.length))

instance : Header ContentLength := ⟨parse, serialize⟩

end ContentLength

/--
Validates the chunked placement rules for the Transfer Encoding header. Returns `false` if the
encoding list violates the constraints.

Reference: https://www.rfc-editor.org/rfc/rfc9112#section-6.1
-/
@[expose]
def TransferEncoding.Validate (codings : Array String) : Bool :=
  if codings.isEmpty || codings.any (fun coding => !isToken coding) then
    false
  else
    let chunkedCount := codings.filter (· == "chunked") |>.size

    -- the sender MUST either apply chunked as the final transfer coding
    let lastIsChunked := codings.back? == some "chunked"

    if chunkedCount > 1 then
      false
    else if chunkedCount == 1 && !lastIsChunked then
      false
    else
      true

/--
The `Transfer-Encoding` header, representing the list of transfer codings applied to the message body.

Validation rules (RFC 9112 Section 6.1):
- "chunked" may appear at most once.
- If "chunked" is present, it must be the last encoding in the list.

Reference: https://www.rfc-editor.org/rfc/rfc9112#section-6.1
-/
structure TransferEncoding where

  /--
  The ordered list of transfer coding names, lowercased and without their parameters.
  -/
  codings : Array String

  /--
  Proof that the transfer codings satisfy the chunked placement rules.
  -/
  isValid : TransferEncoding.Validate codings = true

deriving Repr

namespace TransferEncoding

/--
Returns `true` if the transfer encoding ends with chunked.
-/
def isChunked (te : TransferEncoding) : Bool :=
  te.codings.back? == some "chunked"

/--
Splits `s` at each `sep` outside a quoted-string (RFC 9110 §5.6.4), so a quoted parameter value may
contain `sep`. An unterminated quoted-string runs to the end of `s`, and its part then fails to parse.
-/
private def splitOutsideQuotes (s : String) (sep : Char) : List String :=
  let (parts, part, _, _) := s.foldl (init := (#[], "", false, false))
    fun (parts, part, quoted, escaped) c =>
      if escaped then (parts, part.push c, quoted, false)
      else if quoted && c == '\\' then (parts, part.push c, quoted, true)
      else if c == '"' then (parts, part.push c, !quoted, false)
      else if c == sep && !quoted then (parts.push part, "", quoted, false)
      else (parts, part.push c, quoted, false)
  (parts.push part).toList

/--
Joins the elements of comma-separated field values into one list, each as written, without the empty
ones (`gzip, , chunked`): a recipient accepts those, but a sender must not write them (RFC 9110 §5.6.1).
-/
def joinElements (values : Array Value) : String :=
  let elements := values.flatMap fun value =>
    (splitOutsideQuotes value.value ',').toArray.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  ", ".intercalate elements.toList

/--
Checks a transfer parameter: `token BWS "=" BWS ( token / quoted-string )` (RFC 9112 §7).
-/
private def isTransferParameter (param : String) : Bool :=
  match param.split '=' |>.toStringList with
  | name :: value@(_ :: _) =>
    let value := ("=".intercalate value).trimAscii.toString
    isToken name.trimAscii.toString && !value.isEmpty && (unquoteHttpString? value).isSome
  | _ => false

/--
Parses a comma-separated list of transfer codings into their lowercased names, without the chunked
placement rules of `parse`.

Empty list elements (`gzip, , chunked`) are skipped (RFC 9110 §5.6.1.2). Transfer parameters
(`gzip;level=1`) are checked and dropped; a quoted value may contain `,` and `;`. `chunked` defines
none, so a list in which `chunked` has one is rejected.
-/
def parseCodings? (v : Value) : Option (Array String) :=
  -- Without quotes, `;` or `=`, every element is a coding name with no parameters.
  if Bytes.all (fun b => Bytes.isTchar b || b == ' '.toUInt8 || b == '\t'.toUInt8 ||
      b == ','.toUInt8) v.value then
    names v.value 0 #[]
  else
    (splitOutsideQuotes v.value ',').toArray.filterMapM fun element => do
      if element.trimAscii.isEmpty then
        return none
      let name :: params := splitOutsideQuotes element ';' | none
      let name := name.trimAscii.toString.toLower
      guard (isToken name && params.all isTransferParameter)
      guard (params.isEmpty || name != "chunked")
      return some name
where
  names (s : String) (start : Nat) (acc : Array String) : Option (Array String) :=
    let stop := Bytes.findByte s ','.toUInt8 start
    let a := Bytes.skipWhitespace s start stop
    let b := Bytes.skipWhitespaceBack s a stop
    if a < b && !Bytes.allBetween Bytes.isTchar s a b then
      none
    else
      let acc := if a < b then acc.push (String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩).toLower else acc
      if h : stop < s.utf8ByteSize then names s (stop + 1) acc else some acc
  termination_by s.utf8ByteSize - start
  decreasing_by
    have : start ≤ stop := Bytes.le_findByte h
    omega

/--
Parses the transfer codings of all of a message's `Transfer-Encoding` field lines, in order, with
`parseCodings?`. The field lines of a list-based field form one list (RFC 9110 §5.3), so
`Transfer-Encoding: gzip` followed by `Transfer-Encoding: chunked` is `gzip, chunked`.
-/
def parseFieldLines? (values : Array Value) : Option (Array String) :=
  values.foldlM (init := #[]) fun codings value => (codings ++ ·) <$> parseCodings? value

/--
Parses a comma-separated list of transfer codings from a header value (`parseCodings?`), validating
chunked placement. Transfer parameters are accepted and dropped.
-/
def parse (v : Value) : Option TransferEncoding := do
  let codings ← parseCodings? v
  if h : TransferEncoding.Validate codings then
    some ⟨codings, h⟩
  else
    none

/--
Classifies a message's `Transfer-Encoding` field lines by their final coding, which decides how the
message is framed (RFC 9112 §6.3): `some true` when they end in `chunked` applied once, `some false`
when they end in another coding or list none, and `none` when they are not lists of transfer
codings (`parseFieldLines?`) or end in a `chunked` applied more than once.
-/
def finalCodingIsChunked? (values : Array Value) : Option Bool := do
  let codings ← parseFieldLines? values
  if codings.back? != some "chunked" then
    return false
  guard (codings.count "chunked" == 1)
  return true

/--
Serializes a transfer encoding back to a comma-separated header value.
-/
def serialize (te : TransferEncoding) : Header.Name × Header.Value :=
  let value := ",".intercalate (te.codings.toList)
  (Header.Name.transferEncoding, Value.ofString! value)

instance : Header TransferEncoding := ⟨parse, serialize⟩

end TransferEncoding

/--
The `Connection` header, represented as a list of connection option tokens.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-connection
-/
structure Connection where
  /--
  The normalized connection-option tokens.
  -/
  tokens : Array String

  /--
  Proof that all tokens satisfy `isToken`.
  -/
  valid : tokens.all isToken = true
deriving Repr

namespace Connection

/--
Checks whether a specific token is present in the `Connection` header value.
-/
def containsToken (connection : Connection) (token : String) : Bool :=
  let token := token.trimAscii.toString.toLower
  connection.tokens.any (· == token)

/--
Checks whether the `Connection` header requests connection close semantics.
-/
def shouldClose (connection : Connection) : Bool :=
  connection.containsToken "close"

/--
Parses a `Connection` header value into normalized tokens.
-/
def parse (v : Value) : Option Connection := do
  let tokens ← parseTokenList v
  if h : tokens.all isToken = true then
    some ⟨tokens, h⟩
  else
    none

/--
Serializes a `Connection` header back to a comma-separated value.
-/
def serialize (connection : Connection) : Header.Name × Header.Value :=
  let value := ",".intercalate connection.tokens.toList
  (Header.Name.connection, Value.ofString! value)

instance : Header Connection := ⟨parse, serialize⟩

end Connection

/--
The `Host` header.

Represents the authority component of a URI:
  host [ ":" port ]

`parse` reads an RFC 3986 `host`: it decodes percent-encoding and lowercases a name, so
`Ex%61mple.com` and `example.com` parse to the same `Host`. A trailing `.` is kept, so
`example.com.` and `example.com` stay distinct, as do an omitted port and an explicit default one.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-host-and-authority
-/
structure Host where
  /--
  Host name (reg-name, IPv4, or IPv6 literal).
  -/
  host : URI.Host

  /--
  Optional port.
  -/
  port : URI.Port
deriving Repr, BEq

namespace Host

/--
Parses a `Host` header value.
-/
def parse (v : Value) : Option Host :=
  let parsed := (Std.Http.URI.Parser.parseHostHeader <* Std.Internal.Parsec.eof).run v.value.toUTF8
  match parsed with
  | .ok ⟨host, port⟩ => some ⟨host, port⟩
  | .error _ => none

/--
Serializes a `Host` header back to a name and a value.
-/
def serialize (host : Host) : Header.Name × Header.Value :=
  let value := match host.port with
    | .value port => Header.Value.ofString! s!"{host.host}:{port}"
    | .empty => Header.Value.ofString! s!"{host.host}:"
    | .omitted => Header.Value.ofString! <| toString host.host

  (.mk "host", value)

instance : Header Host := ⟨parse, serialize⟩

end Host

/--
The `Expect` header.

Represents an expectation token.
The only standardized expectation is `100-continue`.

Reference: https://www.rfc-editor.org/rfc/rfc9110.html#name-expect
-/
structure Expect where
deriving Repr, BEq

namespace Expect

/--
Parses an `Expect` header.

Succeeds only if the value is exactly `100-continue`
(case-insensitive, trimmed).
-/
def parse (v : Value) : Option Expect :=
  let normalized := v.value.trimAscii.toString.toLower

  if normalized == "100-continue" then
    some ⟨⟩
  else
    none

/--
Serializes an `Expect` header.
-/
def serialize (_ : Expect) : Header.Name × Header.Value :=
  (Header.Name.expect, Value.ofString! "100-continue")

instance : Header Expect := ⟨parse, serialize⟩

end Expect

end Std.Http.Header
