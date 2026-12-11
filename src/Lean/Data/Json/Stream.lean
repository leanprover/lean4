/-
Copyright (c) 2020 Marc Huisinga. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
import Init.While

public section

open IO

namespace Lean.IO.FS.Stream

open Lean

/--
Reads exactly `nBytes` bytes from the stream. Fails if the stream ends before that.

`FS.Stream.read` returns fewer bytes than requested when the stream ends, for example when the
process at the other end of a pipe exits in the middle of a message.
-/
private def readExactly (h : FS.Stream) (nBytes : Nat) : IO ByteArray := do
  let mut bytes ← h.read (USize.ofNat nBytes)
  while bytes.size < nBytes do
    let chunk ← h.read (USize.ofNat (nBytes - bytes.size))
    if chunk.isEmpty then
      throw (IO.userError s!"Stream was closed after {bytes.size} of {nBytes} bytes")
    bytes := bytes ++ chunk
  return bytes

/-- Consumes `nBytes` bytes from the stream and interprets the bytes as a utf-8 string. -/
def readUTF8 (h : FS.Stream) (nBytes : Nat) : IO String := do
  let bytes ← readExactly h nBytes
  let some s := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  return s

/-- Consumes `nBytes` bytes from the stream, interprets the bytes as a utf-8 string and the string as a valid JSON object. -/
def readJson (h : FS.Stream) (nBytes : Nat) : IO Json := do
  let bytes ← readExactly h nBytes
  let some s := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8")
  ofExcept (Json.parse s)

def writeJson (h : FS.Stream) (j : Json) : IO Unit := do
  h.putStr j.compress
  h.flush

end Lean.IO.FS.Stream
