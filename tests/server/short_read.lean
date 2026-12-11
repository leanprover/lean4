import Lean.Data.Lsp
open IO Lean

/-!
Tests that reading an LSP message fails when the stream ends in the middle of the body, and that it
succeeds when the stream delivers the body in several parts.
-/

def body : String := "{\"jsonrpc\":\"2.0\",\"method\":\"test\"}"

def message : String := s!"Content-Length: {body.utf8ByteSize}\r\n\r\n{body}"

def streamOfBytes (bytes : ByteArray) : IO FS.Stream := do
  return FS.Stream.ofBuffer (← IO.mkRef { data := bytes })

/-- A stream that returns at most `chunkSize` bytes for each `read`. -/
def chunked (h : FS.Stream) (chunkSize : USize) : FS.Stream :=
  { h with read := fun nBytes => h.read (min nBytes chunkSize) }

def expectStreamClosed (name : String) (act : IO α) : IO Unit := do
  let error? ← try discard act; pure none catch e => pure (some e.toString)
  let some error := error?
    | throw <| IO.userError s!"{name}: expected an error"
  if !error.contains "Stream was closed" then
    throw <| IO.userError s!"{name}: unexpected error: {error}"

def check (name : String) (isOk : Bool) : IO Unit := do
  if !isOk then
    throw <| IO.userError s!"{name}: unexpected result"

def main : IO Unit := do
  let complete ← streamOfBytes message.toUTF8
  check "complete message" ((← complete.readLspMessageAsString) == body)

  let parts ← streamOfBytes message.toUTF8
  check "readLspMessageAsString in parts" ((← (chunked parts 3).readLspMessageAsString) == body)
  let parts ← streamOfBytes message.toUTF8
  check "readLspMessage in parts" ((← (chunked parts 3).readLspMessage) matches .notification "test" none)

  let cutMessage := message.toUTF8.extract 0 (message.utf8ByteSize - 5)
  expectStreamClosed "cut message, readLspMessageAsString" do
    (← streamOfBytes cutMessage).readLspMessageAsString
  expectStreamClosed "cut message, readLspMessage" do
    (← streamOfBytes cutMessage).readLspMessage
  expectStreamClosed "cut message, readLspMessageAsString in parts" do
    (chunked (← streamOfBytes cutMessage) 3).readLspMessageAsString
