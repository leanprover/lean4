import Std.Http

open Std Http
open Std.Http.Protocol.H1

/-!
Tests that a server machine answers each request with one valid final response whatever its caller does:
a status code above 599, a 1xx status where a final one is due, a 101 without `Upgrade`, a
`Transfer-Encoding` with empty list elements, `100 Continue` after the final response, body data given
before the head, and an answer abandoned before its head.
-/

/-- Steps `machine` until it halts, at most 8 times, and returns it with what it wrote. -/
def run (machine : Machine .receiving) : Machine .receiving × String := Id.run do
  let mut machine := machine
  let mut out := ByteArray.empty
  for _ in [0:8] do
    if machine.halted then break
    let (next, res) := machine.step
    machine := next
    out := out ++ res.output.toByteArray
  return (machine, String.fromUTF8! out)

/-- A server machine that has read `request`. -/
def server (request : String) : Machine .receiving :=
  (({ config := {} } : Machine .receiving).feed request.toUTF8).step.1

def get : String := "GET / HTTP/1.1\r\nHost: a\r\n\r\n"

def expectContinue : String :=
  "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nExpect: 100-continue\r\n\r\n"

def hi : Array Chunk := #[Chunk.ofByteArray "hi".toUTF8]

/-- The response to `head` with an empty body. -/
def answer (request : String) (head : Response.Head) : Machine .receiving × String :=
  run <| (server request).sendResponse head none |>.userClosedBody

/-- One 500 with its explanation, and the connection is over. -/
def is500 : Machine .receiving × String → Bool
  | (machine, out) => out.startsWith "HTTP/1.1 500 Internal Server Error\r\n" &&
    out.endsWith "Connection: close\r\nContent-Length: 22\r\n\r\nInternal Server Error\n" &&
    (out.splitOn "HTTP/1.1 ").length == 2 && machine.halted

/-! ## Status codes (RFC 9110 §15) -/

-- "Values outside the range 100..599 are invalid."
#guard is500 <| answer get { status := .other { code := 999, phrase := "Odd" } }
#guard is500 <| answer get { status := .other { code := 600, phrase := "Odd" } }
#guard is500 <| run <| (server get).send { status := .other { code := 999, phrase := "Odd" } } |>.userClosedBody
#guard is500 <| run <| (server get).closeWithError (.other { code := 999, phrase := "Odd" })
#guard (answer get { status := .other { code := 599, phrase := "Odd" } }).2 ==
  "HTTP/1.1 599 Odd\r\nContent-Length: 0\r\n\r\n"

-- A 1xx is not a final response (§15.2), whoever gives it.
#guard is500 <| run <| (server get).closeWithError .processing
#guard is500 <| run <| (server expectContinue).canContinue .processing

-- §15.2.2: a 101 names the protocol it switches to.
#guard is500 <| run <| (server get).send { status := .switchingProtocols }
#guard
  let headers := Headers.empty.insert .connection (.mk "upgrade") |>.insert (.mk "upgrade") (.mk "h2c")
  ((server get).send { status := .switchingProtocols, headers }).step.2.output.toByteArray ==
    "HTTP/1.1 101 Switching Protocols\r\nConnection: upgrade\r\nUpgrade: h2c\r\n\r\n".toUTF8

-- RFC 9110 §7.8: it does so in a non-empty `Upgrade`, with the `upgrade` connection option.
#guard [[("upgrade", "h2c")], [("upgrade", ""), ("connection", "upgrade")],
    [("upgrade", ", ,"), ("connection", "upgrade")],
    [("upgrade", "h2c"), ("connection", "x-hop")]].all fun fields =>
  let headers := fields.foldl (init := Headers.empty) fun hs (n, v) =>
    hs.insert (.ofString! n) (.ofString! v)
  is500 <| run <| (server get).send { status := .switchingProtocols, headers }
#guard
  let headers := Headers.empty.insert .connection (.mk "x-hop, Upgrade") |>.insert (.mk "upgrade") (.mk "h2c")
  !(is500 <| run <| (server get).send { status := .switchingProtocols, headers })

/-! ## `Transfer-Encoding` lists (RFC 9110 §5.6.1.1) -/

/-- The `Transfer-Encoding` value written for the field lines `values`. -/
def written (values : List String) : Option String :=
  let headers := values.foldl (fun hs v => hs.insert .transferEncoding (.ofString! v)) Headers.empty
  let (_, out) := answer get { headers }
  out.splitOn "\r\n" |>.findSome? fun line =>
    if line.startsWith "Transfer-Encoding: " then some (line.drop 19).toString else none

#guard written [",chunked"] == some "chunked"
#guard written ["gzip,, chunked"] == some "gzip, chunked"
#guard written ["gzip , ,\t,chunked,"] == some "gzip, chunked"
#guard written ["gzip", "", "chunked"] == some "gzip, chunked"
#guard written ["gzip;a=\",,\" ,, chunked"] == some "gzip;a=\",,\", chunked"
#guard written ["gzip;level=1, chunked"] == some "gzip;level=1, chunked"

/-! ## `100 Continue` comes before the final response (RFC 9110 §15.2) -/

#guard
  let (machine, _) := ((server expectContinue).sendResponse {} (some (.fixed 2))).step
  let (machine, out) := run <| (machine.canContinue .continue).sendData hi |>.userClosedBody
  out == "hi" && machine.halted

-- Given but not written yet: the body is not read either, so the connection ends.
#guard
  let machine := (server expectContinue).sendResponse {} (some (.fixed 2)) |>.canContinue .continue
  let (machine, out) := run <| machine.sendData hi |>.userClosedBody
  out == "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nhi" && machine.halted

-- RFC 9112 §9.6: nothing is written once the writer is closed.
#guard (run <| (server expectContinue).closeWriter.canContinue .continue).2 == ""
#guard (run <| (server expectContinue).shutdown.canContinue .continue).2 == ""

#guard ((server expectContinue).canContinue .continue).step.2.output.toByteArray ==
  "HTTP/1.1 100 Continue\r\n\r\n".toUTF8

/-! ## Error responses of the machine's own -/

-- Body data given before the head does not end up in the error response.
#guard
  let machine := (server "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n").sendData hi
  let (machine, out) := run <| machine.feed "zz\r\n".toUTF8 |>.drainBody
  out == "HTTP/1.1 400 Bad Request\r\nContent-Type: text/plain; charset=utf-8\r\n" ++
    "Connection: close\r\nContent-Length: 12\r\n\r\nBad Request\n" && machine.halted
#guard
  let (machine, out) := run <| ((server get).sendData hi).closeWithError .requestTimeout
  out.startsWith "HTTP/1.1 408 " && out.endsWith "\r\n\r\nRequest Timeout\n" && machine.halted

/-! ## `abandonOutgoingBody` before the head is written (RFC 9112 §9.3.2) -/

-- No response was given: it is still due.
#guard (server get).abandonOutgoingBody.isWaitingMessage
#guard (answer get {}).2 ==
  (run <| (server get).abandonOutgoingBody.sendResponse {} none |>.userClosedBody).2

-- The response is lost: the next request is not answered in its place.
#guard
  let machine := (server (get ++ get)).sendResponse {} none |>.abandonOutgoingBody
  let (machine, out) := run machine
  out == "" && machine.halted
