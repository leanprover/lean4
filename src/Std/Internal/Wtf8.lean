/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sofia Rodrigues
-/
module

prelude
public import Init.Data.ByteArray
public import Init.Data.String.Decode
import Init.Omega

public section

/-!
# WTF-8

WTF-8 is UTF-8 extended so that an unpaired surrogate, which UTF-16 text may hold and a `Char` may
not, has a 3 byte encoding of its own.
-/

namespace Std.Internal.Wtf8

set_option linter.all true

open ByteArray.Internal in
/--
The surrogate whose three-byte encoding starts at `i` in `b`, if one does: `ED A0..BF 80..BF`,
the sequence UTF-8 refuses and WTF-8 keeps for a code unit that has no partner.
-/
@[inline]
private def surrogateAt? (b : ByteArray) (i : Nat) : Option UInt32 :=
  if h : i + 2 < b.size then
    let w := b[i]
    let x := b[i + 1]
    let y := b[i + 2]
    match parseFirstByte w with
    | .twoMore =>
      if x.isUTF8ContinuationByte && y.isUTF8ContinuationByte then
        let r := assemble₃Unchecked w x y
        if 0xD800 ≤ r && r ≤ 0xDFFF then some r else none
      else
        none
    | _ => none
  else
    none

/--
Whether `b` is well-formed WTF-8: UTF-8 that may also encode an unpaired surrogate.

Rejected are the byte strings no Windows name converts to: overlong encodings (`C0 80` would read
as NUL), code points past `U+10FFFF`, stray continuation bytes, truncated sequences, and a lead
surrogate followed directly by a trail surrogate, which WTF-8 spells as one four-byte sequence.
-/
def isWellFormed (b : ByteArray) : Bool :=
  go 0 false
where
  /--
  Whether `b` is well-formed from `i` on, where `afterLead` says the code unit before `i` was a lead
  surrogate.
  -/
  @[semireducible]
  go (i : Nat) (afterLead : Bool) : Bool :=
    if hi : i < b.size then
      match h : b.validateUTF8At i with
      | true => go (i + b[i].utf8ByteSize (ByteArray.isUTF8FirstByte_of_validateUTF8At h)) false
      | false =>
        match surrogateAt? b i with
        | some r => !(afterLead && 0xDC00 ≤ r) && go (i + 3) (r < 0xDC00)
        | none => false
    else
      true
  termination_by b.size - i
  decreasing_by
    · have := b[i].utf8ByteSize_pos (ByteArray.isUTF8FirstByte_of_validateUTF8At h); omega
    · omega

end Std.Internal.Wtf8
