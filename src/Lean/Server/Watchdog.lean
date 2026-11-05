/-
Copyright (c) 2020 Marc Huisinga. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga, Wojciech Nawrocki
-/
module

prelude

public import Lean.Data.FuzzyMatching
public import Lean.Server.Requests
public import Lean.Server.References
public import Lean.Server.Completion.CompletionUtils
public import Init.Data.List.Sort
public import Std.Sync.Channel
public import Lean.Server.Logging
import Lean.Elab.ErrorUtils
import Init.Data.List.Impl

public section

/-!
For general server architecture, see `README.md`. This module implements the watchdog process.

## Watchdog state

Most LSP clients only send us file diffs, so to facilitate sending entire file contents to freshly
restarted workers, the watchdog needs to maintain the current state of each file. It can also use
this state to detect changes to the header and thus restart the corresponding worker, freeing its
imports.

TODO(WN):
We may eventually want to keep track of approximately (since this isn't knowable exactly) where in
the file a worker crashed. Then on restart, we tell said worker to only parse up to that point and
query the user about how to proceed (continue OR allow the user to fix the bug and then continue OR
..). Without this, if the crash is deterministic, users may be confused about why the server
seemingly stopped working for a single file.

## Watchdog <-> worker communication

The watchdog process and its file worker processes communicate via LSP. If the necessity arises, we
might add non-standard commands similarly based on JSON-RPC. Most requests and notifications are
forwarded to the corresponding file worker process, with the exception of these notifications:

- textDocument/didOpen: Launch the file worker, create the associated watchdog state and launch a
                        task to asynchronously receive LSP packets from the worker (e.g. request
                        responses).
- textDocument/didChange: Update the local file state so that it can be resent to restarted workers.
                          Then forward the `didChange` notification.
- textDocument/didClose: Signal a shutdown to the file worker and remove the associated watchdog
  state.

Moreover, we don't implement the full protocol at this level:

- Upon starting, the `initialize` request is forwarded to the worker, but it must not respond with
  its server capabilities. Consequently, the watchdog will not send an `initialized` notification to
  the worker.
- After `initialize`, the watchdog sends the corresponding `didOpen` notification with the full
  current state of the file. No additional `didOpen` notifications will be forwarded to the worker
  process.
- File workers are always terminated with an `exit` notification, without previously receiving a
  `shutdown` request. Similarly, they never receive a `didClose` notification.

## Watchdog <-> client communication

The watchdog itself should implement the LSP standard as closely as possible. However we reserve the
right to add non-standard extensions in case they're needed, for example to communicate tactic
state.
-/

open IO

namespace Lean.Server.Watchdog

open Lean Lean.IO Internal.ErrorUtils
open Lsp
open JsonRpc
open System.Uri

section Utils
  def workerCfg : Process.StdioConfig := {
    stdin  := Process.Stdio.piped
    stdout := Process.Stdio.piped
    -- We pass workers' stderr through to the editor.
    stderr := Process.Stdio.inherit
  }

  /-- Events that worker-specific tasks signal to the main thread. -/
  inductive WorkerEvent where
    | terminated
    | importsChanged
    | crashed (exitCode : UInt32)
    | ioError (e : IO.Error)

  inductive WorkerState where
    | crashed (exitCode : UInt32)
    /--
    The watchdog could not start the process of the file worker. `message` is the error message for
    requests to this worker.
    -/
    | startFailed (message : String)
    | cannotWrite
    | terminating
    | running

  /-- Error message for requests to the worker for `uri` that crashed with `exitCode`. -/
  def workerCrashedMessage (uri : DocumentUri) (exitCode : UInt32) : String :=
    match exitCode with
    | 0 => s!"Server process for {uri} exited unexpectedly."
    | 1 => s!"Server process for {uri} crashed, see stderr for exception."
    | _ => s!"Server process for {uri} crashed, likely due to a stack overflow or a bug."

  /--
  The error message for requests to the worker for `uri` in `state`, if the worker crashed or its
  process could not be started. Such a worker answers no request until the next `didChange`
  notification starts a new worker.
  -/
  def WorkerState.crashMessage? (state : WorkerState) (uri : DocumentUri) : Option String :=
    match state with
    | .crashed exitCode => some (workerCrashedMessage uri exitCode)
    | .startFailed message => some message
    | .cannotWrite | .terminating | .running => none

  def parseParams (paramType : Type) [FromJson paramType] (params : Json) : IO paramType :=
    match fromJson? params with
    | Except.ok parsed =>
      pure parsed
    | Except.error inner =>
      throwServerError s!"Got param with wrong structure: {params.compress}\n{inner}"

  structure RequestQueueMap where
    i     : Nat
    reqs  : Std.TreeMap RequestID (Nat × JsonRpc.Request Json)
    queue : Std.TreeMap Nat (RequestID × JsonRpc.Request Json)
    deriving Inhabited

  namespace RequestQueueMap
    def empty : RequestQueueMap where
      i     := 0
      reqs  := ∅
      queue := ∅

    instance : EmptyCollection RequestQueueMap where
      emptyCollection := .empty

    def enqueue (m : RequestQueueMap) (req : JsonRpc.Request Json) : RequestQueueMap := {
      i     := m.i + 1
      reqs  := m.reqs.insert req.id (m.i, req)
      queue := m.queue.insert m.i (req.id, req)
    }

    def erase (m : RequestQueueMap) (id : RequestID) : RequestQueueMap := Id.run do
      let some (i, _) := m.reqs.get? id
        | return m
      return { m with
        reqs  := m.reqs.erase id
        queue := m.queue.erase i
      }

    def get? (m : RequestQueueMap) (id : RequestID) : Option (JsonRpc.Request Json) := do
      let (_, msg) ← m.reqs.get? id
      return msg

    def contains (m : RequestQueueMap) (id : RequestID) : Bool :=
      m.reqs.contains id

    instance [Monad m] : ForIn m RequestQueueMap (RequestID × JsonRpc.Request Json) where
      forIn map init f := map.queue.forIn (fun _ a b => f a b) init
  end RequestQueueMap

  structure RequestData where
    requestQueues : Std.TreeMap DocumentUri RequestQueueMap
    uriByRequest  : Std.TreeMap RequestID DocumentUri
    deriving Inhabited

  namespace RequestData

    def empty : RequestData := {
      requestQueues := ∅
      uriByRequest := ∅
    }

    def clearWorkerRequestData (d : RequestData) (uri : DocumentUri) : RequestData := Id.run do
      let some requestQueue := d.requestQueues.get? uri
        | return d
      let mut uriByRequest := d.uriByRequest
      for (id, _) in requestQueue do
        uriByRequest := uriByRequest.erase id
      let requestQueues := d.requestQueues.erase uri
      return {
        requestQueues,
        uriByRequest
        : RequestData
      }

    def enqueue (d : RequestData) (uri : DocumentUri) (req : JsonRpc.Request Json) : RequestData := {
      requestQueues := d.requestQueues.insertIfNew uri ∅ |>.modify uri (·.enqueue req)
      uriByRequest := d.uriByRequest.insert req.id uri
    }

    def erase (d : RequestData) (uri : DocumentUri) (id : RequestID) : RequestData where
      requestQueues := d.requestQueues.modify uri (·.erase id)
      uriByRequest := d.uriByRequest.erase id

    def contains (d : RequestData) (uri : DocumentUri) (id : RequestID) : Bool := Id.run do
      let some uri' := d.uriByRequest.get? id
        | return false
      return uri == uri'

    def getUri? (d : RequestData) (id : RequestID) : Option DocumentUri :=
      d.uriByRequest.get? id

    def getRequest? (d : RequestData) (uri : DocumentUri) (id : RequestID) : Option (JsonRpc.Request Json) := do
      let q ← d.requestQueues.get? uri
      q.get? id

    def getRequestQueue (d : RequestData) (uri : DocumentUri) : RequestQueueMap :=
      d.requestQueues.get? uri |>.getD ∅

  end RequestData

  abbrev RequestDataMutex := Std.Mutex RequestData

  namespace RequestDataMutex

    def new : BaseIO RequestDataMutex :=
      Std.Mutex.new .empty

    def clearWorkerRequestData (m : RequestDataMutex) (uri : DocumentUri) : BaseIO Unit :=
      m.atomically do modify (·.clearWorkerRequestData uri)

    def enqueue (m : RequestDataMutex) (uri : DocumentUri) (req : JsonRpc.Request Json) : BaseIO Unit :=
      m.atomically do modify (·.enqueue uri req)

    def erase (m : RequestDataMutex) (uri : DocumentUri) (id : RequestID) : BaseIO Unit :=
      m.atomically do modify (·.erase uri id)

    def contains (m : RequestDataMutex) (uri : DocumentUri) (id : RequestID) : BaseIO Bool :=
      m.atomically do return (← get).contains uri id

    def getUri? (m : RequestDataMutex) (id : RequestID) : BaseIO (Option DocumentUri) :=
      m.atomically do return (← get).getUri? id

    def getRequestQueue (m : RequestDataMutex) (uri : DocumentUri) : BaseIO RequestQueueMap :=
      m.atomically do return (← get).getRequestQueue uri

  end RequestDataMutex

end Utils

section FileWorker

  structure FileWorker where
    /-- Unique among all file worker processes that the watchdog starts. -/
    id        : Nat
    doc       : DocumentMeta
    /-- The process of the file worker. `none` if the watchdog could not start it. -/
    proc?     : Option (Process.Child workerCfg)
    exitCode  : Std.Mutex (Option UInt32)
    commTask? : Option (ServerTask WorkerEvent)
    state     : Std.Mutex WorkerState

  namespace FileWorker

  /--
  Sends `msg` to the process of the worker. Throws if the worker has no process, or if the process
  does not take the message, for example because it has exited.
  -/
  def send (fw : FileWorker) (msg : JsonRpc.Message) : IO Unit := do
    let some proc := fw.proc?
      | throw <| IO.userError s!"The file worker for {fw.doc.uri} has no process."
    (FS.Stream.ofHandle proc.stdin).writeLspMessage msg

  /-- Waits until `proc`, the process of the worker `fw`, has exited, and returns its exit code. -/
  def waitForProc (fw : FileWorker) (proc : Process.Child workerCfg) : IO UInt32 :=
    fw.exitCode.atomically do
      match ← get with
      | none =>
        let exitCode ← proc.wait
        set <| some exitCode
        return exitCode
      | some exitCode =>
        return exitCode

  /--
  Kills the process of the worker if it has not exited yet, and waits until it has exited. Does
  nothing if the worker has no process.
  -/
  def killProcAndWait (fw : FileWorker) : IO Unit := do
    let some proc := fw.proc?
      | return
    fw.exitCode.atomically do
      if (← get).isNone then
        proc.kill
        let exitCode ← proc.wait
        set <| some exitCode

  end FileWorker
end FileWorker

section ServerM
  abbrev ImportMap := Std.TreeMap DocumentUri (Std.TreeSet DocumentUri)

  /-- Global import data for all open files managed by this watchdog. -/
  structure ImportData where
    /-- For every open file, the files that it imports (transitively). -/
    imports    : ImportMap
    /-- For every open file, the open files that it is imported by (transitively). -/
    importedBy : ImportMap

  /-- Updates `d` with the new set of `imports` for the file `uri`. -/
  def ImportData.update (d : ImportData) (uri : DocumentUri) (imports : Std.TreeSet DocumentUri)
      : ImportData := Id.run do
    let oldImports     := d.imports.getD uri ∅
    let removedImports := oldImports.eraseMany imports
    let addedImports   := imports.eraseMany oldImports
    let mut importedBy := d.importedBy

    for removedImport in removedImports do
      let importedByRemovedImport' := importedBy.get! removedImport |>.erase uri
      if importedByRemovedImport'.isEmpty then
        importedBy := importedBy.erase removedImport
      else
        importedBy := importedBy.insert removedImport importedByRemovedImport'

    for addedImport in addedImports do
      importedBy :=
        importedBy.getD addedImport ∅
          |>.insert uri
          |> importedBy.insert addedImport

    let imports :=
      if imports.isEmpty then
        d.imports.erase uri
      else
        d.imports.insert uri imports

    return { imports, importedBy }

  /--
  Sets the imports of `uri` in `d` to the empty set.
  -/
  def ImportData.eraseImportsOf (d : ImportData) (uri : DocumentUri) : ImportData :=
    d.update uri ∅

  structure RequestIDTranslation where
    sourceUri : DocumentUri
    /-- `FileWorker.id` of the worker that sent the request. -/
    workerID  : Nat
    localID   : RequestID

  abbrev PendingServerRequestMap := Std.TreeMap RequestID RequestIDTranslation

  structure ServerRequestData where
    pendingServerRequests : PendingServerRequestMap
    freshServerRequestID  : Nat

  def ServerRequestData.trackOutboundRequest
      (data      : ServerRequestData)
      (sourceUri : DocumentUri)
      (workerID  : Nat)
      (localID   : RequestID)
      : RequestID × ServerRequestData :=
    let globalID := data.freshServerRequestID
    let data := {
      pendingServerRequests := data.pendingServerRequests.insert globalID ⟨sourceUri, workerID, localID⟩
      freshServerRequestID  := globalID + 1
    }
    (globalID, data)

  /-- Erases the translations for the requests of the file worker with the ID `workerID`. -/
  def ServerRequestData.eraseWorkerRequests (data : ServerRequestData) (workerID : Nat)
      : ServerRequestData :=
    { data with
      pendingServerRequests := data.pendingServerRequests.filter fun _ t => t.workerID != workerID }

  def ServerRequestData.translateInboundResponse
      (data     : ServerRequestData)
      (globalID : RequestID)
      : Option RequestIDTranslation × ServerRequestData :=
    let translation? := data.pendingServerRequests.get? globalID
    let data := { data with pendingServerRequests := data.pendingServerRequests.erase globalID }
    (translation?, data)

  structure WaitForILeanRequest where
    uri     : DocumentUri
    id      : RequestID
    version : Nat

  structure ReferenceData where
    loadingTask : ServerTask Unit
    references : References
    finalizedWorkerILeanVersions : Std.TreeMap DocumentUri Nat
    pendingWaitForILeanRequests : Array WaitForILeanRequest

  def ReferenceData.modifyReferences (rd : ReferenceData) (f : References → References)
      : ReferenceData :=
    let refs := rd.references
    let rd := { rd with references := .empty }
    { rd with references := f refs }

    def ReferenceData.modifyReferencesM [Monad m] (rd : ReferenceData) (f : References → m References)
      : m ReferenceData := do
    let refs := rd.references
    let rd := { rd with references := .empty }
    return { rd with references := ← f refs }

  def ReferenceData.modifyPendingWaitForILeanRequests (rd : ReferenceData)
      (f : Array WaitForILeanRequest → Array WaitForILeanRequest) : ReferenceData :=
    let pending := rd.pendingWaitForILeanRequests
    let rd := { rd with pendingWaitForILeanRequests := #[] }
    { rd with pendingWaitForILeanRequests := f pending }

  def ReferenceData.modifyFinalizedWorkerILeanVersions (rd : ReferenceData)
      (f : Std.TreeMap DocumentUri Nat → Std.TreeMap DocumentUri Nat) : ReferenceData :=
    let finalized := rd.finalizedWorkerILeanVersions
    let rd := { rd with finalizedWorkerILeanVersions := ∅ }
    { rd with finalizedWorkerILeanVersions := f finalized }

  inductive LogMsg where
    | deserialized (direction : MessageDirection) (msg : JsonRpc.Message)
    | serialized (direction : MessageDirection) (msg : String)
    deriving Inhabited

  structure LogData where
    cfg : Logging.LogConfig
    chan? : Option (Std.Channel LogMsg)

  structure ServerContext where
    hIn               : FS.Stream
    hOut              : FS.Stream
    logData           : LogData
    /-- Command line arguments. -/
    args              : List String
    fileWorkersRef    : IO.Ref (Std.TreeMap DocumentUri FileWorker)
    /-- `FileWorker.id` for the next file worker. -/
    freshWorkerID     : IO.Ref Nat
    /-- We store these to pass them to workers. -/
    initParams        : InitializeParams
    workerPath        : System.FilePath
    referenceData     : Std.Mutex ReferenceData
    serverRequestData : IO.Ref ServerRequestData
    importData        : IO.Ref ImportData
    requestData       : RequestDataMutex

  structure ReferenceRequestContext where
    fileWorkerMods : Std.TreeMap DocumentUri Name
    references     : References

  abbrev ServerM := ReaderT ServerContext IO

  def readMessage : ServerM JsonRpc.Message := do
    let ctx ← read
    let msg ← ctx.hIn.readLspMessage
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .deserialized .clientToServer msg
    return msg

  def writeMessage (msg : JsonRpc.Message) : ServerM Unit := do
    let ctx ← read
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .deserialized .serverToClient msg
    (← read).hOut.writeLspMessage msg

  def writeSerializedMessage (msg : String) : ServerM Unit := do
    let ctx ← read
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .serialized .serverToClient msg
    (← read).hOut.writeSerializedLspMessage msg

  def updateFileWorkers (val : FileWorker) : ServerM Unit := do
    (←read).fileWorkersRef.modify (fun fileWorkers => fileWorkers.insert val.doc.uri val)

  def getReferences : ServerM References := do
    let rd ← (← read).referenceData.atomically get
    return rd.references

  def modifyReferences (f : References → References) : ServerM Unit := do
    (← read).referenceData.atomically <| modify (·.modifyReferences f)

  def modifyReferencesIO (f : References → IO References) : ServerM Unit := do
    (← read).referenceData.atomically do
      let rd ← get
      let rd ← rd.modifyReferencesM (m := IO) f
      set rd

  def getFileWorker? (uri : DocumentUri) : ServerM (Option FileWorker) :=
    return (← (←read).fileWorkersRef.get).get? uri

  def fileWorkerExists (uri : DocumentUri) : ServerM Bool := do
    return (← getFileWorker? uri).isSome

  def eraseFileWorker (uri : DocumentUri) : ServerM Unit := do
    let s ← read
    s.importData.modify (·.eraseImportsOf uri)
    let mod? ← s.fileWorkersRef.modifyGet fun fileWorkers =>
      let mod? := fileWorkers.get? uri |>.map (·.doc.mod)
      (mod?, fileWorkers.erase uri)
    let some mod := mod?
      | return
    s.referenceData.atomically do
      modify fun rd =>
        let rd := rd.modifyReferences (·.removeWorkerRefs mod)
        rd.modifyFinalizedWorkerILeanVersions (·.erase uri)


  def setWorkerState (fw : FileWorker) (s : WorkerState) : ServerM Unit := do
    fw.state.atomically <| set s

  def getWorkerState (fw : FileWorker) : ServerM WorkerState := do
    fw.state.atomically get

  /--
  Answers all pending requests for `uri` with an error, including `$/lean/waitForILeans` requests.
  -/
  def errorPendingRequests (uri : DocumentUri) (code : ErrorCode) (msg : String)
      : ServerM Unit := do
    let ctx ← read
    let pendingRequests ← ctx.requestData.atomically do
      let d ← get
      let pendingRequests := d.getRequestQueue uri
      set <| d.clearWorkerRequestData uri
      return pendingRequests
    let pendingWaitForILeanRequests ← ctx.referenceData.atomically <| modifyGet fun rd =>
      let (pending, rest) := rd.pendingWaitForILeanRequests.partition (·.uri == uri)
      (pending, { rd with pendingWaitForILeanRequests := rest })
    for (id, _) in pendingRequests do
      writeMessage { id := id, code := code, message := msg : ResponseError Unit }
    for pendingWaitForILeanRequest in pendingWaitForILeanRequests do
      writeMessage { id := pendingWaitForILeanRequest.id, code, message := msg : ResponseError Unit }

  def eraseGetPendingRequest (uri : DocumentUri) (id : RequestID) : ServerM (Option (JsonRpc.Request Json)) := do
    let ctx ← read
    ctx.requestData.atomically do
      let d ← get
      let r := d.getRequest? uri id
      set <| d.erase uri id
      return r

  def erasePendingRequest (uri : DocumentUri) (id : RequestID) : ServerM Bool := do
    let r? ← eraseGetPendingRequest uri id
    return r?.isSome

  def handleILeanHeaderSetupInfo (fw : FileWorker) (params : LeanILeanHeaderSetupInfoParams) : ServerM Unit := do
    let module := fw.doc.mod
    let uri := fw.doc.uri
    modifyReferencesIO (·.updateWorkerSetupInfo module uri params.version params.directImports params.isSetupFailure)

  def handleIleanInfoUpdate (fw : FileWorker) (params : LeanIleanInfoParams) : ServerM Unit := do
    let module := fw.doc.mod
    let uri := fw.doc.uri
    modifyReferencesIO (·.updateWorkerRefs module uri params.version params.references params.decls)

  def handleIleanInfoFinal (fw : FileWorker) (params : LeanIleanInfoParams) : ServerM Unit := do
    let s ← read
    let module := fw.doc.mod
    let uri := fw.doc.uri
    s.referenceData.atomically do
      let rd ← get
      let rd ← rd.modifyReferencesM (·.finalizeWorkerRefs module uri params.version params.references params.decls)
      -- Like `finalizeWorkerRefs`, ignore late final notifications for older versions.
      let finalizedVersion := max params.version (rd.finalizedWorkerILeanVersions[uri]?.getD 0)
      let (satisfied, rest) := rd.pendingWaitForILeanRequests.partition fun r =>
        r.uri == uri && r.version ≤ finalizedVersion
      let rd := { rd with pendingWaitForILeanRequests := rest }
      let rd := rd.modifyFinalizedWorkerILeanVersions (·.insert uri finalizedVersion)
      set rd
      for pendingWaitForILeanRequest in satisfied do
        writeMessage {
          id := pendingWaitForILeanRequest.id
          result := ⟨⟩
          : Response WaitForILeans
        }

  def emitServerRequestResponse [ToJson α] (fw : FileWorker) (r : Response α) : IO Unit := do
    if ! ((← fw.state.atomically get) matches .running) then
      return
    try
      fw.send r
    catch _ =>
      pure ()

  def emitServerRequestResponseError (fw : FileWorker) (r : ResponseError Unit) : IO Unit := do
    if ! ((← fw.state.atomically get) matches .running) then
      return
    try
      fw.send (Message.responseError r.id r.code r.message none)
    catch _ =>
      pure ()

  structure ModuleQueryMatchScore where
    isExactMatch : Bool
    score        : Float

  def ModuleQueryMatchScore.compare (ms1 ms2 : ModuleQueryMatchScore) : Ordering :=
    let ⟨e1, s1⟩ := ms1
    let ⟨e2, s2⟩ := ms2
    if e1 && !e2 then
      .gt
    else if !e1 && e2 then
      .lt
    else
      let d := s1 - s2
      if d >= 0.0001 then
        .gt
      else if d <= -0.0001 then
        .lt
      else
        .eq

  structure ModuleQueryMatch extends ModuleQueryMatchScore where
    decl : Name
    declAsString : String

  def ModuleQueryMatch.fastCompare (m1 m2 : ModuleQueryMatch) : Ordering :=
    let ⟨ms1, _, s1⟩ := m1
    let ⟨ms2, _, s2⟩ := m2
    let r := ms1.compare ms2
    if r != .eq then
      r
    else
      Ord.compare s2.length s1.length

  def ModuleQueryMatch.compare (m1 m2 : ModuleQueryMatch) : Ordering :=
    let d1 := m1.decl
    let d2 := m2.decl
    if d2.isSuffixOf d1 then
      .lt
    else if d1.isSuffixOf d2 then
      .gt
    else
      m1.fastCompare m2

  def matchAgainstQuery? (query : LeanModuleQuery) (decl : Name) : Option ModuleQueryMatch := do
    if isPrivateName decl then
      none
    let mut bestMatch? : Option ModuleQueryMatch := matchDecl? decl decl.toString
    for openNamespace in query.openNamespaces do
      match openNamespace with
      | .allExcept «namespace» exceptions =>
        if exceptions.contains decl then
          continue
        if ! «namespace».isPrefixOf decl then
          continue
        let namespacedDecl : Name := decl.replacePrefix «namespace» .anonymous
        let match? := matchDecl? decl namespacedDecl.toString
        bestMatch? := chooseBestMatch? bestMatch? match?
      | .renamed «from» to =>
        if decl != «from» then
          continue
        let match? := matchDecl? decl to.toString
        bestMatch? := chooseBestMatch? bestMatch? match?
    bestMatch?
  where
    matchDecl? (decl : Name) (identifier : String) : Option ModuleQueryMatch := do
      if identifier == query.identifier then
        return { decl, declAsString := decl.toString, isExactMatch := true, score := 1.0 }
      let score ← FuzzyMatching.fuzzyMatchScoreWithThreshold? query.identifier identifier
      return { decl, declAsString := decl.toString, isExactMatch := false, score }
    chooseBestMatch? : Option ModuleQueryMatch → Option ModuleQueryMatch → Option ModuleQueryMatch
      | none, none => none
      | none, some m => some m
      | some m, none => some m
      | some m1, some m2 =>
        if m1.compare m2 == .lt then
          m2
        else
          m1

  def handleQueryModule (fw : FileWorker) (id : RequestID) (params : LeanQueryModuleParams)
      : ServerM (ServerTask Unit × CancelToken) := do
    let cancelTk ← CancelToken.new
    let refs ← getReferences
    let task ← ServerTask.IO.asTask do
      let mut queryResults : Array LeanQueriedModule := #[]
      for query in params.queries do
        let filterMapIdent decl := matchAgainstQuery? query decl
        let symbols ← refs.definitionsMatching filterMapIdent cancelTk
        let sorted := symbols.toList.mergeSort fun { ident := m1, .. } { ident := m2, .. } =>
          m1.fastCompare m2 == .gt
        let result : LeanQueriedModule := sorted.take 10 |>.toArray.map fun m => {
          module := m.mod
          decl := m.ident.decl
          isExactMatch := m.ident.isExactMatch
        }
        queryResults := queryResults.push result
      if ← cancelTk.isSet then
        emitServerRequestResponseError fw {
          id, code := ErrorCode.requestCancelled, message := ""
        }
        return
      emitServerRequestResponse fw {
        id, result := { queryResults }
        : Response LeanQueryModuleResponse
      }
    return (task.mapCheap (fun _ => ()), cancelTk)

  /--
  Updates the global import data with the import closure provided by the file worker after it
  successfully processed its header.
  -/
  def handleImportClosure (fw : FileWorker) (params : LeanImportClosureParams) : ServerM Unit := do
    let s ← read
    s.importData.modify fun importData =>
      importData.update fw.doc.uri (.ofList params.importClosure.toList)

  def findDefinitions (fw : FileWorker) (p : TextDocumentPositionParams) :
      ServerM (Array Location) := do
    let module := fw.doc.mod
    let references ← getReferences
    let mut definitions := #[]
    for ident in references.findAt module p.position (includeStop := true) do
      if let some ⟨definitionLocation, _, _⟩ := references.definitionOf? ident then
        definitions := definitions.push definitionLocation
    return definitions

  def parseRequestParams? (α : Type) [FromJson α] (request : String) : Except String α := do
    let j ← Json.parse request
    let msg : JsonRpc.Message ← fromJson? j
    match msg with
    | .request _ _ params =>
      fromJson? (toJson params)
    | _ =>
      Except.error "Got message that isn't a request in `parseRequestParams?`."

  def parseNotificationParams? (α : Type) [FromJson α] (notification : String) : Except String α := do
    let j ← Json.parse notification
    let msg : JsonRpc.Message ← fromJson? j
    match msg with
    | .notification _ params =>
      fromJson? (toJson params)
    | _ =>
      Except.error "Got message that isn't a notification in `parseNotificationParams?`."

  def parseResponseResult? (α : Type) [FromJson α] (response : String) : Except String α := do
    let j ← Json.parse response
    let msg : JsonRpc.Message ← fromJson? j
    match msg with
    | .response _ result =>
      fromJson? result
    | _ =>
      Except.error "Got message that isn't a response in `parseResponseResult?`."

  def bendLocationLinks (fw : FileWorker) (req : JsonRpc.Request Json) (r : Array LeanLocationLink) :
      ServerM Json := do
    let refs ← getReferences
    let r : Array LeanLocationLink := r.filterMap fun ll => Id.run do
      let some ident := ll.ident?
        | return ll
      let ident : RefIdent := .const ident.module.toString ident.decl.toString
      let some definitionInfo := refs.definitionOf? ident
        | return ll
      let newTargetRange := definitionInfo.location.range
      return some {
        ll with toLocationLink := {
          originSelectionRange? := ll.originSelectionRange?
          targetUri := definitionInfo.location.uri
          targetRange := newTargetRange
          targetSelectionRange := newTargetRange
        }
      }
    if r.all (·.isDefault) then
      -- The file worker produced fallback location links.
      -- Let's see if we can obtain better ones using the .ileans, just to be safe.
      let params' ← parseParams TextDocumentPositionParams req.param
      let definitions ← findDefinitions fw params'
      if ! definitions.isEmpty then
        return toJson definitions
    return toJson <| r.map (·.toLocationLink)

  def handleResponseSpecialCases (fw : FileWorker) (req : JsonRpc.Request Json) (resp : String) :
      ServerM String := do
    match req.method with
    | "textDocument/definition"
    | "textDocument/declaration"
    | "textDocument/typeDefinition" =>
      match parseResponseResult? (Array LeanLocationLink) resp with
      | .ok r =>
        let result ← bendLocationLinks fw req r
        return JsonRpc.Message.response req.id result |> toJson |>.compress
      | .error _ =>
        return resp
    | _ =>
      return resp

  /-- Creates a Task which forwards a worker's messages into the output stream until an event
  which must be handled in the main watchdog thread (e.g. an I/O error) happens. -/
  private partial def forwardMessages (fw : FileWorker) (proc : Process.Child workerCfg)
      : ServerM (ServerTask WorkerEvent) := do
    let task ← ServerTask.IO.asTask (loop $ ←read)
    return task.mapCheap fun
      | Except.ok ev   => ev
      | Except.error e => WorkerEvent.ioError e
  where
    loop : ServerM WorkerEvent := do
      let mut pendingWorkerToWatchdogRequests : Std.TreeMap RequestID (ServerTask Unit × CancelToken) := ∅
      while true do
        let msg ←
          try
            (FS.Stream.ofHandle proc.stdout).readLspMessageAsString
          catch _ =>
            -- The worker sends no further requests, and replies to its earlier requests are obsolete.
            (← read).serverRequestData.modify (·.eraseWorkerRequests fw.id)
            let exitCode ← fw.waitForProc proc
            -- Remove surviving descendant processes, if any, such as from nested builds.
            -- On Windows, we instead rely on elan doing this.
            try proc.kill catch _ => pure ()
            -- TODO: Wait for process group to finish
            -- Exit code 0 also counts as a crash: the watchdog stops listening to a worker before it
            -- sends `exit`, so a worker that exits with code 0 here did so on its own.
            match exitCode with
              | 2 => return .importsChanged
              | _ => return .crashed exitCode
        let .ok metaData := parseMessageMetaData msg
          | continue

        let (_, pendingWorkerToWatchdogRequests') ←
          StateT.run (s := pendingWorkerToWatchdogRequests) <| handleMessage msg metaData

        pendingWorkerToWatchdogRequests := ∅
        for (id, task, cancelTk) in pendingWorkerToWatchdogRequests' do
          if ← task.hasFinished then
            continue
          pendingWorkerToWatchdogRequests := pendingWorkerToWatchdogRequests.insert id (task, cancelTk)

      return .terminated

    handleMessage (msg : String) (metaData : MessageMetaData)
        : StateT (Std.TreeMap RequestID (ServerTask Unit × CancelToken)) ServerM Unit :=
      -- When the file worker is terminated by the main thread, the client can immediately launch
      -- another file worker using `didOpen`. In this case, even when this task and the old file
      -- worker process haven't terminated yet, we want to avoid emitting diagnostics and responses
      -- from the old process, so that they can't race with one another in the client.
      fw.state.atomically (m := StateT (Std.TreeMap RequestID (ServerTask Unit × CancelToken)) ServerM) do
        let s ← get
        let uri := fw.doc.uri
        if s matches .terminating then
          return
        -- Re. `o.writeLspMessage msg`:
        -- Writes to Lean I/O channels are atomic, so these won't trample on each other.
        match metaData with
        | .response id => do
          let req? ← eraseGetPendingRequest uri id
          -- In the rare scenario that we detect a file worker crash on the main thread and this task
          -- still has a response to process, it could theoretically happen that we restart the file
          -- worker, discharge all queued requests to it and then get a duplicate response.
          -- This ensures that this scenario can't occur, and we only emit responses for requests
          -- that were still pending.
          if let some req := req? then
            let resp ← handleResponseSpecialCases fw req msg
            writeSerializedMessage resp
        | .responseError id code _ _ => do
          let wasPending ← erasePendingRequest uri id
          if code matches .requestCancelled then
            let pendingWorkerToWatchdogRequests ← getThe (Std.TreeMap RequestID (ServerTask Unit × CancelToken))
            if let some (_, cancelTk) := pendingWorkerToWatchdogRequests.get? id then
              cancelTk.set
          if wasPending then
            writeSerializedMessage msg
        | .request id method =>
          if method == "$/lean/queryModule" then
            if let .ok params := parseRequestParams? LeanQueryModuleParams msg then
              let (task, cancelTk) ← handleQueryModule fw id params
              modifyThe (Std.TreeMap RequestID (ServerTask Unit × CancelToken)) (·.insert params.sourceRequestID (task, cancelTk))
          else
            if let .ok params? := parseRequestParams? (Option Json.Structured) msg then
              let globalID ← (← read).serverRequestData.modifyGet
                (·.trackOutboundRequest fw.doc.uri fw.id id)
              writeMessage (Message.request globalID method params?)
        | .notification "$/lean/ileanHeaderSetupInfo" =>
          if let .ok params := parseNotificationParams? LeanILeanHeaderSetupInfoParams msg then
            handleILeanHeaderSetupInfo fw params
        | .notification "$/lean/ileanInfoUpdate" =>
          if let .ok params := parseNotificationParams? LeanIleanInfoParams msg then
            handleIleanInfoUpdate fw params
        | .notification "$/lean/ileanInfoFinal" =>
          if let .ok params := parseNotificationParams? LeanIleanInfoParams msg then
            handleIleanInfoFinal fw params
        | .notification "$/lean/importClosure" =>
          if let .ok params := parseNotificationParams? LeanImportClosureParams msg then
            handleImportClosure fw params
        | _ =>
          writeSerializedMessage msg

  def startFileWorker (m : DocumentMeta) : ServerM Unit := do
    let st ← read
    writeMessage <| mkFileProgressAtPosNotification m 0
    let workerID ← st.freshWorkerID.modifyGet fun id => (id, id + 1)
    let exitCode ← Std.Mutex.new none
    let spawned ←
      (Process.spawn {
        toStdioConfig := workerCfg
        cmd           := st.workerPath.toString
        args          := #["--worker"] ++ st.args.toArray ++ #[m.uri]
        -- open session for `kill` above
        setsid        := true
      }).toBaseIO
    let workerProc ←
      match spawned with
      | .ok workerProc => pure workerProc
      | .error err =>
        -- The file stays open without a process, like a file whose worker crashed: the next
        -- `didChange` notification tries the start again.
        let message := s!"Server process for {m.uri} could not be started: {err}"
        updateFileWorkers {
          id := workerID
          doc := m
          proc? := none
          exitCode
          commTask? := none
          state := ← Std.Mutex.new (WorkerState.startFailed message)
        }
        errorPendingRequests m.uri ErrorCode.workerCrashed message
        writeMessage <|
          mkFileProgressAtPosNotification m 0 (kind := LeanFileProgressKind.fatalError)
        return
    let initialDependencyBuildMode := m.dependencyBuildMode
    let updatedDependencyBuildMode :=
      if initialDependencyBuildMode matches .once then
        -- By sending the first `didOpen` notification, we build the dependencies once
        -- => no future builds
        .never
      else
        initialDependencyBuildMode
    -- The task will never access itself, so this is fine
    let fw : FileWorker := {
      id := workerID
      doc := { m with dependencyBuildMode := updatedDependencyBuildMode}
      proc? := some workerProc
      exitCode
      commTask? := none
      state := ← Std.Mutex.new WorkerState.running
    }
    -- Adds `fw` without `commTask` so that `forwardMessages` can find it in `fileWorkersRef`.
    -- At the time of writing this comment, this isn't necessary since `forwardMessages` never uses
    -- `fileWorkersRef`, but it's still good to prevent potential future race conditions.
    updateFileWorkers fw
    let commTask ← forwardMessages fw workerProc
    let fw : FileWorker := { fw with commTask? := some commTask }
    -- The main loop only notices that the worker exits if `commTask?` is set.
    updateFileWorkers fw
    let stdin := FS.Stream.ofHandle workerProc.stdin
    try
      stdin.writeLspRequest ⟨0, "initialize", st.initParams⟩
      stdin.writeLspNotification {
        method := "textDocument/didOpen"
        param  := {
          textDocument := {
            uri        := m.uri
            languageId := "lean"
            version    := m.version
            text       := m.text.source
          }
          dependencyBuildMode? := initialDependencyBuildMode
          : LeanDidOpenTextDocumentParams
        }
      }
    catch _ =>
      -- Writing fails when the worker has exited. `commTask` then reports the exit to the main loop.
      setWorkerState fw .cannotWrite
      return
    let reqQueue ← st.requestData.getRequestQueue m.uri
    for (_, msg) in reqQueue do
      try
        stdin.writeLspMessage msg
      catch _ =>
        setWorkerState fw .cannotWrite
        break

  def terminateFileWorker (uri : DocumentUri) : ServerM Unit := do
    let some fw ← getFileWorker? uri
      | return
    setWorkerState fw .terminating
    eraseFileWorker uri
    try
      errorPendingRequests uri ErrorCode.contentModified
        s!"The file worker for {uri} has been terminated."
      -- Clear the diagnostics for this file so that stale errors
      -- do not remain in the editor forever.
      writeMessage <| mkPublishDiagnosticsNotification fw.doc #[]
    catch _ =>
      -- Client closed stdout => Still ensure that file worker is terminated
      pure ()
    try
      fw.send (Message.notification "exit" none)
    catch _ =>
      -- File worker crashed during termination => Treat it as terminated
      pure ()

  def tryWriteMessage
      (uri : DocumentUri)
      (msg : JsonRpc.Message)
      : ServerM Unit := do
    let some fw ← getFileWorker? uri
      | return
    let state ← getWorkerState fw
    -- If we cannot write a notification to the file worker, it is nonetheless safe to discard
    -- the notification here because all non-discardable notifications are handled by the watchdog
    -- itself.
    if let some req := JsonRpc.Request.ofMessage? msg then
      if let some message := state.crashMessage? uri then
        -- Nothing answers the request until the next `didChange` restarts the worker.
        writeMessage {
          id      := req.id
          code    := ErrorCode.workerCrashed
          message
          : ResponseError Unit
        }
        return
      (← read).requestData.enqueue uri req
    match state with
    | WorkerState.cannotWrite | WorkerState.terminating =>
      return
    | WorkerState.crashed _ | WorkerState.startFailed _ =>
      if ! (msg matches .notification "textDocument/didChange" ..) then
        -- Only restart crashed FileWorkers on `didChange`.
        return
      eraseFileWorker uri
      startFileWorker fw.doc
    | WorkerState.running =>
      try
        fw.send msg
      catch _ =>
        setWorkerState fw .cannotWrite

  /--
  Sends a notification to the file worker identified by `uri` that its dependency `staleDependency`
  is out-of-date.
  -/
  def notifyAboutStaleDependency (uri : DocumentUri) (staleDependency : DocumentUri)
      : ServerM Unit :=
    let notification := Notification.mk "$/lean/staleDependency" {
      staleDependency := staleDependency
      : LeanStaleDependencyParams
    }
    tryWriteMessage uri notification
end ServerM

section RequestHandling

open FuzzyMatching

def handleReference (p : ReferenceParams) : ReaderT ReferenceRequestContext IO (Array Location) := do
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return #[]
  let references := (← read).references
  let mut result := #[]
  for ident in references.findAt module p.position (includeStop := true) do
    let identRefs := references.referringTo ident
      p.context.includeDeclaration
    result := result.append <| identRefs.map (·.location)
  return result

/--
Used in `CallHierarchyItem.data?` to retain all the data needed to quickly re-identify the
call hierarchy item.
-/
structure CallHierarchyItemData where
  module : Name
  name   : Name
  deriving FromJson, ToJson

/--
Extracts the CallHierarchyItemData from `item.data?` and returns `none` if this is not possible.
-/
def CallHierarchyItemData.fromItem? (item : CallHierarchyItem) : Option CallHierarchyItemData := do
  fromJson? (← item.data?) |>.toOption

private def callHierarchyItemOf?
    (refs  : References)
    (ident : RefIdent)
    : Option CallHierarchyItem := do
  let some ⟨definitionLocation, definitionModule, parentDecl?⟩ := refs.definitionOf? ident
    | none

  match ident with
  | .const definitionModule definitionNameString =>
    let definitionName := definitionNameString.toName
    -- If we have a constant with a proper name, use it.
    -- If `callHierarchyItemOf?` is used either on the name of a definition itself or e.g. an
    -- `inductive` constructor, this is the right thing to do and using the parent decl is
    -- the wrong thing to do.

    -- Remove private header from name
    let label := Lean.privateToUserName? definitionName |>.getD definitionName
    return {
      name           := label.toString
      kind           := SymbolKind.constant
      uri            := definitionLocation.uri
      range          := definitionLocation.range,
      selectionRange := definitionLocation.range
      data?          := toJson {
        module := definitionModule.toName
        name   := definitionName
        : CallHierarchyItemData
      }
    }
  | _ =>
    let some ⟨parentDeclNameString, parentDeclRange, parentDeclSelectionRange⟩ := parentDecl?
      | none
    let parentDeclName := parentDeclNameString.toName

    -- Remove private header from name
    let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

    some {
      name           := label.toString
      kind           := SymbolKind.constant
      uri            := definitionLocation.uri
      range          := parentDeclRange,
      selectionRange := parentDeclSelectionRange
      data?          := toJson {
        -- Assumption: The parent declaration of a reference lives in the same module
        -- as the reference.
        module := definitionModule
        name   := parentDeclName
        : CallHierarchyItemData
      }
    }

def handlePrepareCallHierarchy (p : CallHierarchyPrepareParams)
    : ReaderT ReferenceRequestContext IO (Array CallHierarchyItem) := do
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return #[]

  let references := (← read).references
  let idents := references.findAt module p.position (includeStop := true)

  let items := idents.filterMap fun ident =>
    callHierarchyItemOf? references ident
  return items.qsort (·.name < ·.name)

def handleCallHierarchyIncomingCalls (p : CallHierarchyIncomingCallsParams)
    : ReaderT ReferenceRequestContext IO (Array CallHierarchyIncomingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]

  let references := (← read).references
  let identRefs := references.referringTo (.const itemData.module.toString itemData.name.toString) false

  let incomingCalls ← identRefs.mapM fun ⟨location, refModule, parentDecl?⟩ => do

    let ⟨parentDeclNameString, parentDeclRange, parentDeclSelectionRange⟩ :=
      match parentDecl? with
      | some parentDecl => parentDecl
      | none => ⟨"[anonymous]", location.range, location.range⟩

    let parentDeclName := parentDeclNameString.toName

    -- Remove private header from name
    let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

    return {
      «from» := {
        name           := label.toString
        kind           := SymbolKind.constant
        uri            := location.uri
        range          := parentDeclRange
        selectionRange := parentDeclSelectionRange
        data?          := toJson {
          module := refModule
          name   := parentDeclName
          : CallHierarchyItemData
        }
      }
      fromRanges := #[location.range]
    }

  return collapseSameIncomingCalls incomingCalls |>.qsort (·.«from».name < ·.«from».name)

where

  collapseSameIncomingCalls (incomingCalls : Array CallHierarchyIncomingCall)
      : Array CallHierarchyIncomingCall :=
    let grouped := incomingCalls.groupByKey (·.«from»)
    let collapsed := grouped.toArray.map fun ⟨_, group⟩ => {
      «from» := group[0]!.«from»
      fromRanges := group.flatMap (·.fromRanges)
    }
    collapsed

def handleCallHierarchyOutgoingCalls (p : CallHierarchyOutgoingCallsParams)
    : ReaderT ReferenceRequestContext IO (Array CallHierarchyOutgoingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]

  let references := (← read).references

  let some (_, refs, _) := references.getModuleRefs? itemData.module
    | return #[]

  let items ← refs.toArray.filterMapM fun ⟨ident, info⟩ => do
    let outgoingUsages := info.usages.filter fun usage => Id.run do
      let some parentDecl := usage.parentDecl?
        | return false
      return itemData.name == parentDecl.toName

    let outgoingUsages := outgoingUsages.map (·.range)
    if outgoingUsages.isEmpty then
      return none

    let some item := callHierarchyItemOf? references ident
      | return none

    -- filter local defs from outgoing calls
    if item.name == p.item.name then
      return none

    return some ⟨item, outgoingUsages⟩

  return collapseSameOutgoingCalls items |>.qsort (·.to.name < ·.to.name)

where

  collapseSameOutgoingCalls (outgoingCalls : Array CallHierarchyOutgoingCall)
      : Array CallHierarchyOutgoingCall :=
    let grouped := outgoingCalls.groupByKey (·.to)
    let collapsed := grouped.toArray.map fun ⟨_, group⟩ => {
      to := group[0]!.to
      fromRanges := group.flatMap (·.fromRanges)
    }
    collapsed

def handlePrepareModuleHierarchy (p : LeanPrepareModuleHierarchyParams) : ReaderT ReferenceRequestContext IO (Option LeanModule) := do
  let uri := p.textDocument.uri
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? uri
    | return none
  return some { name := module.toString, uri, data? := none }

def sortModuleImports (imports : Array ModuleImport) : Array ModuleImport :=
  imports.toList.mergeSort (compare ·.module.toString ·.module.toString == .lt) |>.toArray

def handleModuleHierarchyImports (p : LeanModuleHierarchyImportsParams) : ReaderT ReferenceRequestContext IO (Array LeanImport) := do
  let module := p.module.name.toName
  let references := (← read).references
  let directImports := references.getDirectImports? module |>.getD ∅ |>.ordered
  let directImports := directImports.groupByKey (·.module)
    |>.valuesArray.map ModuleImport.collapseIdenticalImports?
    |>.map (·.get!)
  let directImports := sortModuleImports directImports
  return directImports.map fun i => {
    module := { name := i.module.toString, uri := i.uri, data? := none }
    kind := { isPrivate := i.isPrivate, isAll := i.isAll, metaKind := i.metaKind }
  }

def handleModuleHierarchyImportedBy (p : LeanModuleHierarchyImportedByParams) : ReaderT ReferenceRequestContext IO (Array LeanImport) := do
  let module := p.module.name.toName
  let references := (← read).references
  let importedBy := references.importedBy module
  let importedBy := sortModuleImports importedBy
  return importedBy.map fun i => {
    module := { name := i.module.toString, uri := i.uri, data? := none }
    kind := { isPrivate := i.isPrivate, isAll := i.isAll, metaKind := i.metaKind }
  }

def handleWorkspaceSymbol (p : WorkspaceSymbolParams) : ReaderT ReferenceRequestContext IO (Array SymbolInformation) := do
  if p.query.isEmpty then
    return #[]
  let references := (← read).references
  let filterMapIdent ident := do
    let ident := privateToUserName? ident |>.getD ident |>.toString
    let score ← FuzzyMatching.fuzzyMatchScoreWithThreshold? p.query ident
    return (ident, score)
  let symbols ← references.definitionsMatching filterMapIdent
  let ltSymbol symbol1 symbol2 :=
    let (ident1, score1) := symbol1.ident
    let (ident2, score2) := symbol2.ident
    if score1 == score2 then
      ident1.length < ident2.length
    else
      score1 > score2
  let symbols := symbols.toList.mergeSort ltSymbol
    |>.extract 0 1000
    |>.map fun m => {
      name := m.ident.1
      kind := SymbolKind.constant
      location := { uri := m.modUri, range := m.range }
    }
  return symbols.toArray

def handlePrepareRename (p : PrepareRenameParams) : ReaderT ReferenceRequestContext IO (Option Range) := do
  -- This just checks that the cursor is over a renameable identifier
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return none
  let references := (← read).references
  return references.findRange? module p.position (includeStop := true)

def handleRename (p : RenameParams) : ReaderT ReferenceRequestContext IO Lsp.WorkspaceEdit := do
  if (String.toName p.newName).isAnonymous then
    throwServerError s!"Can't rename: `{p.newName}` is not an identifier"
  let mut refs : Std.HashMap DocumentUri (Std.TreeMap Lsp.Position Lsp.Position) := ∅
  for { uri, range } in (← handleReference { p with context.includeDeclaration := true }) do
    refs := refs.insert uri <| (refs.getD uri ∅).insert range.start range.end
  -- We have to filter the list of changes to put the ranges in order and
  -- remove any duplicates or overlapping ranges, or else the rename will not apply
  let changes := refs.fold (init := ∅) fun changes uri map => Id.run do
    let mut last := ⟨0, 0⟩
    let mut arr := #[]
    for (start, stop) in map do
      if last ≤ start then
        arr := arr.push { range := ⟨start, stop⟩, newText := p.newName }
        last := stop
    return changes.insert uri arr
  return { changes? := some changes }

end RequestHandling

section NotificationHandling
  def handleDidOpen (p : LeanDidOpenTextDocumentParams) : ServerM Unit := do
    let doc := p.textDocument
    startFileWorker {
      uri := doc.uri
      mod := ← moduleFromDocumentUri doc.uri
      version := doc.version
      /-
      Note (kmill): LSP always refers to characters by (line, column),
      so converting CRLF to LF preserves line and column numbers.
      -/
      text := doc.text.crlfToLf.toFileMap
      dependencyBuildMode := p.dependencyBuildMode?.getD .always
    }

  def handleDidChange (p : DidChangeTextDocumentParams) : ServerM Unit := do
    let doc := p.textDocument
    let changes := p.contentChanges
    let some fw ← getFileWorker? p.textDocument.uri
      -- Global search and replace in VS Code will send `didChange` to files that were never opened.
      | return
    let oldDoc := fw.doc
    let newVersion := doc.version.getD 0
    if changes.isEmpty then
      return
    let newDocText := foldDocumentChanges changes oldDoc.text
    let newDoc : DocumentMeta := { oldDoc with
      version := newVersion
      text    := newDocText
    }
    updateFileWorkers { fw with doc := newDoc }
    let notification := Notification.mk "textDocument/didChange" p
    tryWriteMessage doc.uri notification

  /--
  When a file is saved, notifies all file workers for files that depend on this file that this
  specific import is now stale so that the file worker can issue a diagnostic asking users to
  restart the file.
  -/
  def handleDidSave (p : DidSaveTextDocumentParams) : ServerM Unit := do
    let s ← read
    let fws ← s.fileWorkersRef.get
    let importData  ← s.importData.get
    let dependents := importData.importedBy.getD p.textDocument.uri ∅

    for ⟨uri, _⟩ in fws do
      if ! dependents.contains uri then
        continue
      notifyAboutStaleDependency uri p.textDocument.uri

  def handleDidClose (p : DidCloseTextDocumentParams) : ServerM Unit :=
    terminateFileWorker p.textDocument.uri

  def handleDidChangeWatchedFiles (p : DidChangeWatchedFilesParams) : ServerM Unit := do
    let changes := p.changes.filterMap fun c => do return (c, ← fileUriToPath? c.uri)
    let leanChanges := changes.filter fun (_, path) => path.extension == "lean"
    let ileanChanges := changes.filter fun (_, path) => path.extension == "ilean"
    if ! leanChanges.isEmpty then
      let importData ← (← read).importData.get
      for (c, _) in leanChanges do
        let dependents := importData.importedBy.getD c.uri ∅
        for dependent in dependents do
          notifyAboutStaleDependency dependent c.uri
    if ! ileanChanges.isEmpty then
      let oleanSearchPath ← Lean.searchPathRef.get
      for (c, path) in ileanChanges do
        if let FileChangeType.Deleted := c.type then
          modifyReferences (·.removeIlean path)
          continue
        let isIleanInSearchPath := (← searchModuleNameOfFileName path oleanSearchPath).isSome
        if ! isIleanInSearchPath then
          continue
        try
          let ilean ← Ilean.load path
          if let FileChangeType.Changed := c.type then
            modifyReferencesIO (·.removeIlean path |>.addIlean path ilean)
          else
            modifyReferencesIO (·.addIlean path ilean)
        catch
          -- ilean vanished, ignore error
          | .noFileOrDirectory .. => modifyReferences (·.removeIlean path)
          | e => throw e

  def handleCancelRequest (p : CancelParams) : ServerM Unit := do
    let ctx ← read
    let some uri ← ctx.requestData.getUri? p.id
      | return
    tryWriteMessage uri (Notification.mk "$/cancelRequest" p)

  def forwardNotification {α : Type} [ToJson α] [FileSource α] (method : String) (params : α)
      : ServerM Unit :=
    tryWriteMessage (fileSource params) (Notification.mk method params)
end NotificationHandling

section MessageHandling
  def forwardRequestToWorker (id : RequestID) (method : String) (params : Json) : ServerM Unit := do
    let fileId : DocumentUri ←
      if method == "$/lean/rpc/connect" then
        let ps ← parseParams Lsp.RpcConnectParams params
        pure <| fileSource ps
      else
        match (← routeLspRequest method params) with
        | Except.error e =>
          writeMessage <| e.toLspResponseError id
          return
        | Except.ok uri => pure uri
    if ! (← fileWorkerExists fileId) then
      /- Clients may send requests to closed files, which we respond to with an error.
      For example, VSCode sometimes sends requests just after closing a file,
      and RPC clients may also do so, e.g. due to remaining timers. -/
      writeMessage {
        id      := id
        /- Some clients (VSCode) also send requests *before* opening a file. We reply
        with `contentModified` as that does not display a "request failed" popup. -/
        code    := ErrorCode.contentModified
        message := s!"Cannot process request to closed file '{toString fileId}'"
        : ResponseError Unit
      }
      return
    let r := Request.mk id method params
    tryWriteMessage fileId r

  def handleReferenceRequest α β [FromJson α] [ToJson β] (id : RequestID) (params : Json)
      (handler : α → ReaderT ReferenceRequestContext IO β) : ServerM Unit := do
    let ctx ← read
    let fileWorkerMods := (← ctx.fileWorkersRef.get).map fun _ fw => fw.doc.mod
    let references ← getReferences
    let _ ← ServerTask.IO.asTask <| ReaderT.run (ρ := ServerContext) (r := ctx) do
      try
        let params ← parseParams α params
        let result ← ReaderT.run (m := IO)
          (r := { fileWorkerMods, references : ReferenceRequestContext })
          <| handler params
        writeMessage { id, result : Response β }
      catch
        -- TODO Do fancier error handling, like in file worker?
        | e =>
          writeMessage {
            id := id
            code := ErrorCode.internalError
            message := s!"Failed to process request {id}: {e}"
            : ResponseError Unit
          }

  def handleRequest (id : RequestID) (method : String) (params : Json) : ServerM Unit := do
    let ctx ← read
    let handle α β [FromJson α] [ToJson β] := handleReferenceRequest α β id params
    match method with
    | "textDocument/references" =>
      handle ReferenceParams (Array Location) handleReference
    | "workspace/symbol" =>
      handle WorkspaceSymbolParams (Array SymbolInformation) handleWorkspaceSymbol
    | "textDocument/prepareCallHierarchy" =>
      handle CallHierarchyPrepareParams (Array CallHierarchyItem) handlePrepareCallHierarchy
    | "callHierarchy/incomingCalls" =>
      handle CallHierarchyIncomingCallsParams (Array CallHierarchyIncomingCall)
        handleCallHierarchyIncomingCalls
    | "callHierarchy/outgoingCalls" =>
      handle CallHierarchyOutgoingCallsParams (Array CallHierarchyOutgoingCall)
        handleCallHierarchyOutgoingCalls
    | "$/lean/prepareModuleHierarchy" =>
      handle LeanPrepareModuleHierarchyParams (Option LeanModule) handlePrepareModuleHierarchy
    | "$/lean/moduleHierarchy/imports" =>
      handle LeanModuleHierarchyImportsParams (Array LeanImport) handleModuleHierarchyImports
    | "$/lean/moduleHierarchy/importedBy" =>
      handle LeanModuleHierarchyImportedByParams (Array LeanImport) handleModuleHierarchyImportedBy
    | "textDocument/prepareRename" =>
      handle PrepareRenameParams (Option Range) handlePrepareRename
    | "textDocument/rename" =>
      handle RenameParams WorkspaceEdit handleRename
    | "$/lean/waitForILeans" =>
      let rd ← ctx.referenceData.atomically get
      IO.wait rd.loadingTask.task
      let ⟨some uri, some version⟩ ← parseParams WaitForILeansParams params
        | writeMessage {
            id
            result := ⟨⟩
            : Response WaitForILeans
          }
          return
      let some fw ← getFileWorker? uri
        | writeMessage {
            id
            code    := ErrorCode.contentModified
            message := s!"Cannot process '$/lean/waitForILeans' request to closed file '{uri}'"
            : ResponseError Unit
          }
          return
      let state ← getWorkerState fw
      ctx.referenceData.atomically do
        if (← get).finalizedWorkerILeanVersions[uri]?.any (version ≤ ·) then
          writeMessage {
            id
            result := ⟨⟩
            : Response WaitForILeans
          }
          return
        if let some message := state.crashMessage? uri then
          -- A worker that crashed or did not start never finalizes `version`.
          writeMessage {
            id
            code    := ErrorCode.workerCrashed
            message
            : ResponseError Unit
          }
          return
        modify fun rd =>
          rd.modifyPendingWaitForILeanRequests (·.push { id, uri, version })
    | _ =>
      forwardRequestToWorker id method params

  def handleNotification (method : String) (params : Json) : ServerM Unit := do
    let handle α [FromJson α] (handler : α → ServerM Unit) : ServerM Unit :=
      parseParams α params >>= handler
    match method with
    | "textDocument/didOpen" =>
      handle _ handleDidOpen
    | "textDocument/didChange" =>
      handle DidChangeTextDocumentParams handleDidChange
    | "textDocument/didClose" =>
      handle DidCloseTextDocumentParams handleDidClose
    | "textDocument/didSave" =>
      handle DidSaveTextDocumentParams handleDidSave
    | "workspace/didChangeWatchedFiles" =>
      handle DidChangeWatchedFilesParams handleDidChangeWatchedFiles
    | "$/cancelRequest" =>
      handle CancelParams handleCancelRequest
    | "$/lean/rpc/release" =>
      handle RpcReleaseParams (forwardNotification method)
    | "$/lean/rpc/keepAlive"  =>
      handle RpcKeepAliveParams (forwardNotification method)
    | _ =>
      pure ()

  /-- Forwards a client reply to the file worker that sent the request, if it is still current. -/
  def forwardReplyToWorker (globalID : RequestID) (mkReply : RequestID → JsonRpc.Message)
      : ServerM Unit := do
    let some translation ← (← read).serverRequestData.modifyGet (·.translateInboundResponse globalID)
      | return
    let some fw ← getFileWorker? translation.sourceUri
      | return
    -- A new worker for the same file reuses the request IDs of the old worker.
    if fw.id != translation.workerID then
      return
    tryWriteMessage translation.sourceUri (mkReply translation.localID)

  def handleResponse (id : RequestID) (result : Json) : ServerM Unit :=
    forwardReplyToWorker id fun localID => Response.mk localID result

  def handleResponseError
      (id      : RequestID)
      (code    : ErrorCode)
      (message : String)
      (data?   : Option Json)
      : ServerM Unit :=
    forwardReplyToWorker id fun localID => ResponseError.mk localID code message data?
end MessageHandling

section MainLoop
  def shutdown : ServerM Unit := do
    let fileWorkers ← (←read).fileWorkersRef.get
    for ⟨uri, _⟩ in fileWorkers do
      try terminateFileWorker uri catch _ => pure ()
    for ⟨_, fw⟩ in fileWorkers do
      -- TODO: Wait for process group to finish instead
      try let _ ← fw.killProcAndWait catch _ => pure ()

  inductive ServerEvent where
    | workerEvent (fw : FileWorker) (ev : WorkerEvent)
    | clientMsg (msg : JsonRpc.Message)
    | clientError (e : IO.Error)

  def runClientTask : ServerM (ServerTask ServerEvent) := do
    let st ← read
    let readMsgAction : IO ServerEvent := ReaderT.run (r := st) do
      /- Runs asynchronously. -/
      let msg ← readMessage
      pure <| ServerEvent.clientMsg msg
    let clientTask := (← ServerTask.IO.asTask readMsgAction).mapCheap fun
      | Except.ok ev   => ev
      | Except.error e => ServerEvent.clientError e
    return clientTask

  partial def mainLoop (clientTask : ServerTask ServerEvent) : ServerM Unit := do
    let st ← read
    let workers ← st.fileWorkersRef.get
    let mut workerTasks := #[]
    for (_, fw) in workers do
      let some commTask := fw.commTask?
        | continue
      if (← getWorkerState fw) matches WorkerState.crashed _ then
        continue
      workerTasks := workerTasks.push <| commTask.mapCheap (ServerEvent.workerEvent fw)

    let ev ← ServerTask.waitAny (workerTasks.toList ++ [clientTask]) (by simp)
    match ev with
    | ServerEvent.clientMsg msg =>
      match msg with
      | Message.request id "shutdown" _ =>
        shutdown
        writeMessage { id, result := Json.null : Response Json }
      | Message.request id method (some params) =>
        handleRequest id method (toJson params)
        mainLoop (←runClientTask)
      | Message.response id result =>
        handleResponse id result
        mainLoop (←runClientTask)
      | Message.responseError id code message data? =>
        handleResponseError id code message data?
        mainLoop (←runClientTask)
      | Message.notification method (some params) =>
        handleNotification method (toJson params)
        mainLoop (←runClientTask)
      | _ => throwServerError "Got invalid JSON-RPC message"
    | ServerEvent.clientError e => throw e
    | ServerEvent.workerEvent fw ev =>
      let doc := fw.doc
      let uri := doc.uri
      match ev with
      | WorkerEvent.ioError e =>
        throwServerError s!"IO error while processing events for {uri}: {e}"
      | WorkerEvent.crashed exitCode =>
        errorPendingRequests uri ErrorCode.workerCrashed (workerCrashedMessage uri exitCode)
        writeMessage <| mkFileProgressAtPosNotification doc 0 (kind := LeanFileProgressKind.fatalError)
        setWorkerState fw (.crashed exitCode)
        mainLoop clientTask
      | WorkerEvent.terminated =>
        throwServerError
          "Internal server error: Got termination event for worker that should have been removed"
      | .importsChanged =>
        startFileWorker doc
        mainLoop clientTask
end MainLoop

def mkLeanServerCapabilities : ServerCapabilities := {
  textDocumentSync? := some {
    openClose         := true
    change            := TextDocumentSyncKind.incremental
    willSave          := false
    willSaveWaitUntil := false
    save?             := some { includeText := true }
  }
  -- refine
  completionProvider? := some {
    triggerCharacters? := some #["."]
    resolveProvider := true
  }
  hoverProvider := true
  declarationProvider := true
  definitionProvider := true
  typeDefinitionProvider := true
  referencesProvider := true
  callHierarchyProvider := true
  renameProvider? := some {
    prepareProvider := true
  }
  workspaceSymbolProvider := true
  documentHighlightProvider := true
  documentSymbolProvider := true
  foldingRangeProvider := true
  semanticTokensProvider? := some {
    legend := {
      tokenTypes     := SemanticTokenType.names
      tokenModifiers := SemanticTokenModifier.names
    }
    full  := true
    range := true
  }
  codeActionProvider? := some {
    resolveProvider? := true,
    codeActionKinds? := some #["quickfix", "refactor", "source.organizeImports"]
  }
  inlayHintProvider? := some {
    resolveProvider? := false
  }
  signatureHelpProvider? := some {
    triggerCharacters? := some #[" "]
  }
  colorProvider? := some {}
  documentFormattingProvider? := some {}
  experimental? := some {
    moduleHierarchyProvider? := some {}
    rpcProvider? := some {
      highlightMatchesProvider? := some {}
      rpcWireFormat? := some .v1
    }
  }
}

def initAndRunWatchdogAux : ServerM Unit := do
  let st ← read
  try
    discard $ st.hIn.readLspNotificationAs "initialized" InitializedParams
    writeMessage {
      id := RequestID.str "register_lean_watcher"
      method := "client/registerCapability"
      param := some {
        registrations := #[{
          id := "lean_watcher"
          method := "workspace/didChangeWatchedFiles"
          registerOptions := some <| toJson {
            watchers := #[ { globPattern := "**/*.lean" }, { globPattern := "**/*.ilean" } ]
            : DidChangeWatchedFilesRegistrationOptions
            }
        }]
        : RegistrationParams
      }
      : Request (Option RegistrationParams)
    }
    let clientTask ← runClientTask
    mainLoop clientTask
  catch err =>
    shutdown
    throw err

  while true do
    let msg: JsonRpc.Message ←
      try
        st.hIn.readLspMessage
      catch _ =>
        /-
        NOTE(WN): It looks like instead of sending the `exit` notification,
        VS Code sometimes just closes the stream. In that case, pretend we got an `exit`.
        -/
        pure (Message.notification "exit" none)
    match msg with
    | .notification "exit" none =>
      break
    | .request id _ _ =>
      -- The LSP spec suggests that requests after 'shutdown' should be errored in this manner.
      writeMessage {
        id,
        code := .invalidRequest,
        message := "Request received after 'shutdown' request."
        : ResponseError Unit
      }
    | _ =>
      -- Ignore all other message types.
      continue

def findWorkerPath : IO System.FilePath := do
  let mut workerPath ← IO.appPath
  if let some path := (←IO.getEnv "LEAN_SYSROOT") then
    workerPath := System.FilePath.mk path / "bin" / "lean"
      |>.addExtension System.FilePath.exeExtension
  if let some path := (←IO.getEnv "LEAN_WORKER_PATH") then
    workerPath := System.FilePath.mk path
  return workerPath

/--
Starts loading .ileans present in the search path asynchronously in an IO task.
This ensures that server startup is not blocked by loading the .ileans.
In return, while the .ileans are being loaded, users will only get incomplete
results in requests that need references.
-/
def startLoadingReferences (referenceData : Std.Mutex ReferenceData) : IO Unit := do
  let checkForCompactedIlean := .some "true" == (←IO.getEnv "LEAN_EXPERIMENTAL_CHECK_FOR_MEMORY_BACKED_ILEANS")
  let task ← ServerTask.IO.asTask do
    let oleanSearchPath ← Lean.searchPathRef.get
    let mut compactedIleanCount := 0
    let mut compactedIleanErrors := 0
    let mut visitedPaths : Std.HashSet System.FilePath := {}
    for path in ← oleanSearchPath.findAllWithExt "ilean" do
      try
        -- Avoid loading an ilean twice
        let realPath ← FS.realPath path
        if visitedPaths.contains realPath then continue
        visitedPaths := visitedPaths.insert realPath

        let compactedIlean? : Option Ilean ← if checkForCompactedIlean then
          try
            let .some compactedIlean ← Ilean.loadCompacted? path | pure .none
            compactedIleanCount := compactedIleanCount + 1
            pure compactedIlean
          catch _ =>
            -- compacted ilean load errors should not be fatal, but we *should* log them
            -- individually to help debug the global error message we give on error
            compactedIleanErrors := compactedIleanErrors + 1
            compactedIleanCount := compactedIleanCount + 1 -- errors mean there *was* a `.ilean.mmap` file, but something went wrong
            pure .none
        else
          pure .none

        let ilean ← match compactedIlean? with
          | .none => Ilean.load path
          | .some il => pure il
        referenceData.atomically do
          let rd ← get
          let rd ← rd.modifyReferencesM (·.addIlean path ilean)
          set rd
      catch _ =>
        -- could be a race with the build system, for example
        -- ilean load errors should not be fatal, but we *should* log them
        -- when we add logging to the server
        pure ()

    -- This warning message only makes sense if we're only building .ilean.mmap files for read-only toolchain and library files.
    -- For other use cases, this will be too noisy.
    if compactedIleanErrors > 0 then
      (← getStderr).putStrLn s!"Attempted to load {compactedIleanCount} .{Ilean.compactedExt} {compactedIleanCount.plural "file"}, but failed to load {compactedIleanErrors} of them"
  referenceData.atomically <| modify fun rd =>
    { rd with loadingTask := task.mapCheap fun _ => () }

def runMessageLoggingTask (logData : LogData) : IO Unit := do
  let some ch := logData.chan?
    | return
  let _ ← ServerTask.IO.asTask do
    let logFile ← IO.FS.Handle.mk logData.cfg.logFile FS.Mode.append
    let mut pending : Std.HashMap RequestID Logging.MessageMethod := ∅
    repeat
      let msg := (← ch.recv).get
      let (direction, msg) :=
        match msg with
        | .deserialized direction msg =>
          (direction, msg)
        | .serialized direction msg =>
          let msg := Json.parse msg >>= fromJson? |>.toOption.get!
          (direction, msg)
      Logging.writeLogEntry logData.cfg pending logFile direction msg
      match msg with
      | .request id .. =>
        let msgMethod := Logging.messageMethod? msg |>.get!
        pending := pending.insert id msgMethod
      | .response id ..
      | .responseError id .. =>
        pending := pending.erase id
      | _ =>
        pure ()

def initAndRunWatchdog (args : List String) (i o : FS.Stream) : IO Unit := do
  let workerPath ← findWorkerPath
  let referenceData : Std.Mutex ReferenceData ← Std.Mutex.new {
    loadingTask := ServerTask.pure ()
    references := .empty
    finalizedWorkerILeanVersions := ∅
    pendingWaitForILeanRequests := #[]
  }
  startLoadingReferences referenceData
  let fileWorkersRef ← IO.mkRef ({} : Std.TreeMap DocumentUri FileWorker)
  let serverRequestData ← IO.mkRef {
    pendingServerRequests := Std.TreeMap.empty
    freshServerRequestID  := 0
  }
  let importData ← IO.mkRef ⟨Std.TreeMap.empty, Std.TreeMap.empty⟩
  let requestData ← RequestDataMutex.new
  let initRequest ← i.readLspRequestAs "initialize" InitializeParams
  o.writeLspResponse {
    id     := initRequest.id
    result := {
      capabilities := mkLeanServerCapabilities
      serverInfo?  := some {
        name     := "Lean 4 Server"
        version? := "0.3.0"
      }
      : InitializeResult
    }
  }
  let logCfg ← Logging.LogConfig.ofLspLogConfig <| initRequest.param.initializationOptions?.bind (·.logCfg?)
  let logChan? ←
    if logCfg.isEnabled then
      pure <| some <| ← Std.Channel.new (capacity := some 1024)
    else
      pure none
  let logData : LogData := {
    cfg := logCfg
    chan? := logChan?
  }
  runMessageLoggingTask logData
  ReaderT.run initAndRunWatchdogAux {
    hIn            := i
    hOut           := o
    logData
    args           := args
    fileWorkersRef := fileWorkersRef
    freshWorkerID  := ← IO.mkRef 0
    initParams     := initRequest.param
    referenceData
    workerPath
    serverRequestData
    importData
    requestData
    : ServerContext
  }

def watchdogMain (args : List String) : IO UInt32 := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  let e ← IO.getStderr
  try
    initAndRunWatchdog args i o
    IO.Process.forceExit 0 -- Terminate all tasks of this process
  catch err =>
    e.putStrLn s!"Watchdog error: {err}"
    IO.Process.forceExit 1 -- Terminate all tasks of this process
  finally
    IO.Process.forceExit (α := UInt32) 1

end Lean.Server.Watchdog
