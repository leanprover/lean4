import Lean.Data.Lsp

/-!
The client of the `completion` benchmark, see `README.md`. It measures the latency of
`textDocument/completion` requests as an LSP client sees it.

The client starts `lean --server`, opens a document and replays completion scenarios against it.
A latency sample starts when the client writes the request and ends when the last byte of the
response arrives. Thus it covers the watchdog, the file worker, the serialization of the response
and the transport between the processes. The client decodes a response only after it took the time.

The document is a `.lean` file with two kinds of annotations:
- A marker `/-@site-/` names a position. The client removes all markers before it opens the
  document.
- A line `-- scenario: <name> <site> "<text>"` defines a scenario that types `<text>` at `<site>`,
  waits for the elaboration and requests completions behind the text.

For each scenario, the client reports these metrics:
- `<name>/request`: the latency of a completion request.
- `<name>/items` and `<name>/bytes`: the size of the response.

`cold` is the latency of the first request in a new file worker, which must still fill its caches.
`resolve` is the latency of a `completionItem/resolve` request.

usage: `lean --run Client.lean <document> [<request samples> [<cold samples>]]`

The optional arguments are the number of `request` samples per scenario and the number of `cold`
samples.
-/

open IO Lean Lsp JsonRpc

structure Scenario where
  name : String
  site : String
  text : String

structure Document where
  text : String
  sites : Std.HashMap String Lsp.Position
  scenarios : Array Scenario

structure Config where
  requestCount : Nat
  resolveCount : Nat
  coldCount : Nat

def utf16Length (s : String) : Nat := Id.run do
  let mut length := 0
  for c in s.toList do
    length := length + c.utf16Size.toNat
  return length

def parseScenario (line : String) : Except String Scenario := do
  let fields := (line.takeWhile (· != '"')).toString.splitOn " " |>.filter (· != "")
  let [name, site] := fields
    | throw s!"invalid scenario: {line}"
  let quotedText := (line.dropWhile (· != '"')).toString.trimAscii.toString
  let some text := Syntax.decodeStrLit quotedText
    | throw s!"invalid text in scenario: {line}"
  return { name, site, text }

def parseDocument (annotated : String) : Except String Document := do
  let mut lines := #[]
  let mut sites : Std.HashMap String Lsp.Position := {}
  let mut scenarios := #[]
  for line in annotated.splitOn "\n" do
    let mut line := line
    if let [before, rest] := line.splitOn "/-@" then
      if let [site, after] := rest.splitOn "-/" then
        sites := sites.insert site { line := lines.size, character := utf16Length before }
        line := before ++ after
    if line.startsWith "-- scenario: " then
      scenarios := scenarios.push (← parseScenario (line.drop "-- scenario: ".length).toString)
    lines := lines.push line
  for scenario in scenarios do
    if ! sites.contains scenario.site then
      throw s!"unknown site in scenario {scenario.name}: {scenario.site}"
  return { text := "\n".intercalate lines.toList, sites, scenarios }

structure ClientState where
  uri : DocumentUri
  version : Nat
  nextRequestId : Nat

abbrev ClientM := StateT ClientState Ipc.IpcM

def nowSeconds : BaseIO Float := do return (← IO.monoNanosNow).toFloat / 1000000000.0

def freshRequestId : ClientM Nat :=
  modifyGet fun s => (s.nextRequestId, { s with nextRequestId := s.nextRequestId + 1 })

structure RawResponse where
  message : String
  arrivalTime : Float

/-- Reads messages without decoding them until the response to the request `id` arrives. -/
partial def readRawResponse (id : Nat) : ClientM RawResponse := do
  let message ← (← Ipc.stdout).readLspMessageAsString
  let arrivalTime ← nowSeconds
  match parseMessageMetaData message with
  | .ok (.response responseId) =>
    if responseId == (id : RequestID) then
      return { message, arrivalTime }
    readRawResponse id
  | .ok (.responseError responseId _ errorMessage _) =>
    if responseId == (id : RequestID) then
      throw <| IO.userError s!"request {id} failed: {errorMessage}"
    readRawResponse id
  | .ok _ =>
    readRawResponse id
  | .error error =>
    throw <| IO.userError s!"cannot read the kind of a message from the server: {error}"

/-- Waits until the server elaborated the current version of the document. -/
def waitForElaboration : ClientM Unit := do
  let id ← freshRequestId
  let s ← get
  discard <| Ipc.collectDiagnostics id s.uri s.version

def openDocument (text : String) : ClientM Unit := do
  modify fun s => { s with version := 1 }
  let params : DidOpenTextDocumentParams := {
    textDocument := { uri := (← get).uri, languageId := "lean", version := 1, text }
  }
  Ipc.writeNotification ⟨"textDocument/didOpen", params⟩
  waitForElaboration

def closeDocument : ClientM Unit := do
  let params : DidCloseTextDocumentParams := { textDocument := { uri := (← get).uri } }
  Ipc.writeNotification ⟨"textDocument/didClose", params⟩

def changeDocument (range : Lsp.Range) (text : String) : ClientM Unit := do
  modify fun s => { s with version := s.version + 1 }
  let s ← get
  let params : DidChangeTextDocumentParams := {
    textDocument := { uri := s.uri, version? := s.version }
    contentChanges := #[.rangeChange range text]
  }
  Ipc.writeNotification ⟨"textDocument/didChange", params⟩

def requestCompletion (position : Lsp.Position) : ClientM Nat := do
  let id ← freshRequestId
  let params : CompletionParams := { textDocument := { uri := (← get).uri }, position }
  Ipc.writeRequest ⟨id, "textDocument/completion", params⟩
  return id

structure ScenarioSample where
  requestSeconds : Array Float
  resolveSeconds : Array Float
  itemCount : Nat
  byteCount : Nat

def responseItems (message : String) : Except String (Array Json) := do
  let response ← Json.parse message
  let result ← response.getObjVal? "result"
  let items ← result.getObjVal? "items"
  items.getArr?

/-- Types the text of the scenario, takes the samples and removes the text again. -/
def runScenario (document : Document) (scenario : Scenario) (requestCount resolveCount : Nat)
    : ClientM ScenarioSample := do
  let start := document.sites[scenario.site]!
  let stop := { start with character := start.character + utf16Length scenario.text }
  changeDocument ⟨start, start⟩ scenario.text
  waitForElaboration
  let mut requestSeconds := #[]
  let mut lastMessage := ""
  for _ in 0...requestCount do
    let startTime ← nowSeconds
    let id ← requestCompletion stop
    let response ← readRawResponse id
    requestSeconds := requestSeconds.push (response.arrivalTime - startTime)
    lastMessage := response.message
  let items ← IO.ofExcept <| responseItems lastMessage
  -- A scenario without items measures nothing. This also finds an environment that is not correct.
  let some firstItem := items[0]?
    | throw <| IO.userError s!"scenario {scenario.name}: the response has no items"
  let mut resolveSeconds := #[]
  for _ in 0...resolveCount do
    let id ← freshRequestId
    let startTime ← nowSeconds
    Ipc.writeRequest ⟨id, "completionItem/resolve", firstItem⟩
    let response ← readRawResponse id
    resolveSeconds := resolveSeconds.push (response.arrivalTime - startTime)
  changeDocument ⟨start, stop⟩ ""
  waitForElaboration
  return {
    requestSeconds
    resolveSeconds
    itemCount := items.size
    byteCount := lastMessage.utf8ByteSize
  }

def median (samples : Array Float) : Float :=
  let sorted := samples.qsort (· < ·)
  sorted[sorted.size / 2]!

def printSeconds (name : String) (samples : Array Float) : IO Unit := do
  if samples.isEmpty then
    return
  IO.println s!"measurement: {name} {median samples} s"

def runBenchmark (document : Document) (config : Config) : ClientM Unit := do
  let some firstScenario := document.scenarios[0]?
    | throw <| IO.userError "the document has no scenarios"
  let mut coldSeconds := #[]
  for _ in 0...config.coldCount do
    openDocument document.text
    let sample ← runScenario document firstScenario 1 0
    coldSeconds := coldSeconds ++ sample.requestSeconds
    closeDocument
  printSeconds "cold" coldSeconds
  openDocument document.text
  -- Fill the caches of the file worker.
  discard <| runScenario document firstScenario 1 0
  let mut resolveSeconds := #[]
  for scenario in document.scenarios do
    let sample ← runScenario document scenario config.requestCount config.resolveCount
    resolveSeconds := resolveSeconds ++ sample.resolveSeconds
    printSeconds s!"{scenario.name}/request" sample.requestSeconds
    IO.println s!"measurement: {scenario.name}/items {sample.itemCount}"
    IO.println s!"measurement: {scenario.name}/bytes {sample.byteCount} B"
  printSeconds "resolve" resolveSeconds

def main (args : List String) : IO Unit := do
  let isBench := (← IO.getEnv "TEST_BENCH") == some "1"
  let pathArg : String := args[0]?.getD "Synthetic.lean"
  let path : System.FilePath := pathArg
  let count (index default : Nat) : Nat := (args[index]?.bind (·.toNat?)).getD default
  let config : Config :=
    if isBench then {
      requestCount := count 1 5
      resolveCount := 2
      coldCount := count 2 3
    }
    else {
      requestCount := count 1 1
      resolveCount := 1
      coldCount := count 2 1
    }
  let document ← IO.ofExcept <| parseDocument (← FS.readFile path)
  -- Each completion item contains the URI. A fixed URI keeps the response sizes reproducible.
  let uri := s!"file:///completion/{path.fileName.getD "Document.lean"}"
  -- The server reports diagnostics after a delay, and the client waits for them after each edit.
  -- The samples do not contain this delay, but it makes the run long.
  Ipc.runWith (← IO.appPath).toString #["--server", "-Dserver.reportDelayMs=0"] do
    let capabilities : ClientCapabilities := {
      textDocument? :=
        some { completion? := some { completionItem? := some { insertReplaceSupport? := true } } }
      lean? :=
        some {
          incrementalDiagnosticSupport? := some true
          silentDiagnosticSupport? := some true
          rpcWireFormat? := some .v1
        }
    }
    Ipc.writeRequest ⟨0, "initialize", { capabilities : InitializeParams }⟩
    discard <| Ipc.readResponseAs 0 InitializeResult
    Ipc.writeNotification ⟨"initialized", InitializedParams.mk⟩
    -- The watchdog loads the reference index in the background. Keep this work out of the samples.
    Ipc.waitForWatchdogILeans 1
    let run : ClientM Unit := do
      runBenchmark document config
      Ipc.shutdown (← freshRequestId)
    discard <| run.run { uri, version := 1, nextRequestId := 2 }
    discard <| Ipc.waitForExit
