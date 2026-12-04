/-
Copyright (c) 2020 Marc Huisinga. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga, Wojciech Nawrocki
-/
module

prelude

public import Lean.Server.Requests
public import Lean.Server.ReferenceIndex
public import Lean.Server.LookupCache
public import Lean.Server.Completion.CompletionUtils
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

## Reference index

The watchdog answers the requests for references, rename, call hierarchy, workspace symbols and the
module hierarchy from the reference index (`Lean.Server.ReferenceIndex`). It runs the maintainer of
the delta, and in the `initialize` request of each file worker it passes the layers of the index
(`referenceIndex?`). File workers write the data of their open files into the live layer directly,
and they read the index for definitions and auto-import.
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
    id        : WorkerId
    doc       : DocumentMeta
    /-- The process of the file worker. `none` if the watchdog could not start it. -/
    proc?     : Option (Process.Child workerCfg)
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

  /--
  Waits until the process of the worker has exited, if the worker has one. Several threads can wait
  at once, and `killProcAndWait` can kill the process meanwhile.
  -/
  def waitForProc (fw : FileWorker) : IO Unit := do
    let some proc := fw.proc?
      | return
    discard <| proc.wait

  /--
  Kills the process of the worker if it has not exited yet, and waits until it has exited. Does
  nothing if the worker has no process.
  -/
  def killProcAndWait (fw : FileWorker) : IO Unit := do
    let some proc := fw.proc?
      | return
    -- `kill` signals the process group of the worker, also after the worker has exited. The system
    -- can give the id of a group without members to a new group, so a worker that has exited is
    -- left alone.
    if (← proc.tryWait).isNone then
      proc.kill
    discard <| proc.wait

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
    /--
    For every open file, the modules that it imports (transitively), also those without a source
    file. The maintainer of the delta brings the reference index up to date with these modules
    before the other modules in its work queue.
    -/
    importedModules : Std.TreeMap DocumentUri (Array Name)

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

    return { d with imports, importedBy }

  /--
  Sets the imports of `uri` in `d` to the empty set.
  -/
  def ImportData.eraseImportsOf (d : ImportData) (uri : DocumentUri) : ImportData :=
    { d.update uri ∅ with importedModules := d.importedModules.erase uri }

  structure RequestIDTranslation where
    sourceUri : DocumentUri
    /-- `FileWorker.id` of the worker that sent the request. -/
    workerID  : WorkerId
    localID   : RequestID

  abbrev PendingServerRequestMap := Std.TreeMap RequestID RequestIDTranslation

  structure ServerRequestData where
    pendingServerRequests : PendingServerRequestMap
    freshServerRequestID  : Nat

  def ServerRequestData.trackOutboundRequest
      (data      : ServerRequestData)
      (sourceUri : DocumentUri)
      (workerID  : WorkerId)
      (localID   : RequestID)
      : RequestID × ServerRequestData :=
    let globalID := data.freshServerRequestID
    let data := {
      pendingServerRequests := data.pendingServerRequests.insert globalID ⟨sourceUri, workerID, localID⟩
      freshServerRequestID  := globalID + 1
    }
    (globalID, data)

  /-- Erases the translations for the requests of the file worker with the ID `workerID`. -/
  def ServerRequestData.eraseWorkerRequests (data : ServerRequestData) (workerID : WorkerId)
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

  /-- The reference index of this watchdog. -/
  structure IndexContext where
    /-- The files and locks of the reference index of the watchdog. -/
    files      : ReferenceIndex.IndexFiles
    /-- The maintainer of the delta that the watchdog started. -/
    maintainer : ReferenceIndex.Maintainer
    /--
    The reader with which the watchdog answers requests from the layers of the reference index.
    -/
    reader     : ReferenceIndex.Reader
    /--
    The cancellation tokens of the running requests that the watchdog answers from the reference
    index, by request id. With the token of such a request, the watchdog cancels this request when
    the client sends `$/cancelRequest` for it.
    -/
    cancelTokens : Std.Mutex (Std.TreeMap RequestID RequestCancellationToken)
    /-- URIs of modules, for `findUri?`. A module without a source file has no URI. -/
    uris       : LookupCache Name (Option DocumentUri) Name.quickCmp
    /--
    Whether the client refused the progress token of the first build of the reference index
    (`indexProgressToken`). The watchdog then sends no progress with this token.
    -/
    isProgressRefused : Std.Mutex Bool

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
    freshWorkerID     : IO.Ref WorkerId
    /-- We store these to pass them to workers. -/
    initParams        : InitializeParams
    workerPath        : System.FilePath
    /-- The reference index of the watchdog: its files, its maintainer and its reader. -/
    index             : IndexContext
    serverRequestData : IO.Ref ServerRequestData
    importData        : IO.Ref ImportData
    requestData       : RequestDataMutex

  structure ReferenceRequestContext where
    /--
    The module of each open document that gets results from the reference index, by its URI
    (`findIndexedDocuments`).
    -/
    fileWorkerMods : Std.TreeMap DocumentUri Name
    /--
    The URI of the open document of each module in `fileWorkerMods`, as the client opened it.
    -/
    openFileUris   : Std.HashMap Name DocumentUri
    /--
    The reference index of the watchdog, from which a request with this context gets its answer.
    -/
    index          : IndexContext

  abbrev ServerM := ReaderT ServerContext IO

  def readMessage : ServerM JsonRpc.Message := do
    let ctx ← read
    let msg ← ctx.hIn.readLspMessage
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .deserialized .clientToServer msg
    return msg

  /-- Writes `msg` to the client at `hOut` and to the message log of `logData`. -/
  def writeLoggedMessage (hOut : FS.Stream) (logData : LogData) (msg : JsonRpc.Message)
      : IO Unit := do
    if let some logChan := logData.chan? then
      logChan.sync.send <| .deserialized .serverToClient msg
    hOut.writeLspMessage msg

  def writeMessage (msg : JsonRpc.Message) : ServerM Unit := do
    let ctx ← read
    writeLoggedMessage ctx.hOut ctx.logData msg

  def writeSerializedMessage (msg : String) : ServerM Unit := do
    let ctx ← read
    if let some logChan := ctx.logData.chan? then
      logChan.sync.send <| .serialized .serverToClient msg
    (← read).hOut.writeSerializedLspMessage msg

  def updateFileWorkers (val : FileWorker) : ServerM Unit := do
    (←read).fileWorkersRef.modify (fun fileWorkers => fileWorkers.insert val.doc.uri val)

  def getFileWorker? (uri : DocumentUri) : ServerM (Option FileWorker) :=
    return (← (←read).fileWorkersRef.get).get? uri

  def fileWorkerExists (uri : DocumentUri) : ServerM Bool := do
    return (← getFileWorker? uri).isSome

  def eraseFileWorker (uri : DocumentUri) : ServerM Unit := do
    let s ← read
    s.importData.modify (·.eraseImportsOf uri)
    s.fileWorkersRef.modify fun fileWorkers => fileWorkers.erase uri

  def setWorkerState (fw : FileWorker) (s : WorkerState) : ServerM Unit := do
    fw.state.atomically <| set s

  def getWorkerState (fw : FileWorker) : ServerM WorkerState := do
    fw.state.atomically get

  /-- Answers all pending requests for `uri` with an error. -/
  def errorPendingRequests (uri : DocumentUri) (code : ErrorCode) (msg : String)
      : ServerM Unit := do
    let ctx ← read
    let pendingRequests ← ctx.requestData.atomically do
      let d ← get
      let pendingRequests := d.getRequestQueue uri
      set <| d.clearWorkerRequestData uri
      return pendingRequests
    for (id, _) in pendingRequests do
      writeMessage { id := id, code := code, message := msg : ResponseError Unit }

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

  /--
  Updates the global import data with the import closure provided by the file worker after it
  successfully processed its header.
  -/
  def handleImportClosure (fw : FileWorker) (params : LeanImportClosureParams) : ServerM Unit := do
    let s ← read
    let modules := params.modules.map (·.toName)
    s.importData.modify fun importData => {
      importData.update fw.doc.uri (.ofList params.importClosure.toList) with
      importedModules := importData.importedModules.insert fw.doc.uri modules
    }
    -- The indexer copies the modules that open files import first.
    s.index.maintainer.send (.prioritize modules)

  /--
  Deletes the rows of stopped file workers from the live layer once the process of `fw` has exited,
  so that no late write of `fw` can follow. With `isFileOpen`, the file of `fw` stays open after a
  crash or for a restart, and `fw` keeps its rows and final records: requests in this file and
  `$/lean/waitForILeans` use them until the first batch of the next file worker of this file
  replaces them, or until this file closes.
  -/
  def deleteLiveRowsAfterExit (fw : FileWorker) (isFileOpen : Bool) : ServerM Unit := do
    let ctx ← read
    let live := ctx.index.files.liveFile
    -- The workers of this moment, so that a worker that starts later, with a larger id, keeps its
    -- rows.
    let nextWorkerId ← ctx.freshWorkerID.get
    -- The other workers of the file map run or crashed, so they keep their rows.
    let mut kept : Std.HashSet WorkerId := {}
    if isFileOpen then
      kept := kept.insert fw.id
    for (_, other) in ← ctx.fileWorkersRef.get do
      if other.id != fw.id then
        kept := kept.insert other.id
    discard <| ServerTask.IO.asTask do
      fw.waitForProc
      try
        ReferenceIndex.deleteRowsOfStoppedWorkers live nextWorkerId kept
      catch e =>
        -- At the end of the session, the live layer goes away while this task runs.
        if ← live.pathExists then
          IO.eprintln s!"reference index: cannot delete the rows of stopped file workers: {e}"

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
      while true do
        let msg ←
          try
            (FS.Stream.ofHandle proc.stdout).readLspMessageAsString
          catch _ =>
            -- The worker sends no further requests, and replies to its earlier requests are obsolete.
            (← read).serverRequestData.modify (·.eraseWorkerRequests fw.id)
            let exitCode ← proc.wait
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
        handleMessage msg metaData
      return .terminated

    handleMessage (msg : String) (metaData : MessageMetaData) : ServerM Unit :=
      -- When the file worker is terminated by the main thread, the client can immediately launch
      -- another file worker using `didOpen`. In this case, even when this task and the old file
      -- worker process haven't terminated yet, we want to avoid emitting diagnostics and responses
      -- from the old process, so that they can't race with one another in the client.
      fw.state.atomically (m := ServerM) do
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
          if req?.isSome then
            writeSerializedMessage msg
        | .responseError id _ _ _ => do
          let wasPending ← erasePendingRequest uri id
          if wasPending then
            writeSerializedMessage msg
        | .request id method =>
          if let .ok params? := parseRequestParams? (Option Json.Structured) msg then
            let globalID ← (← read).serverRequestData.modifyGet
              (·.trackOutboundRequest fw.doc.uri fw.id id)
            writeMessage (Message.request globalID method params?)
        | .notification "$/lean/importClosure" =>
          if let .ok params := parseNotificationParams? LeanImportClosureParams msg then
            handleImportClosure fw params
        | _ =>
          writeSerializedMessage msg

  def startFileWorker (m : DocumentMeta) : ServerM Unit := do
    let st ← read
    writeMessage <| mkFileProgressAtPosNotification m 0
    let workerID ← st.freshWorkerID.modifyGet fun id => (id, { value := id.value + 1 })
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
      let opts := st.initParams.initializationOptions?.getD { hasWidgets? := none, logCfg? := none }
      -- The layers of the worker are those of the watchdog (`Maintainer.layers`).
      let referenceIndex? := some {
        livePath := st.index.files.liveFile
        deltaPath := st.index.files.deltaFile
        basePaths := st.index.maintainer.libDirs.map ReferenceIndex.baseFileOf
        workerId := workerID
      }
      let initParams := {
        st.initParams with initializationOptions? := some { opts with referenceIndex? }
      }
      stdin.writeLspRequest ⟨0, "initialize", initParams⟩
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
    deleteLiveRowsAfterExit fw (isFileOpen := false)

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
      deleteLiveRowsAfterExit fw (isFileOpen := true)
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

/-- The limit for the locations in the results of references, rename and incoming calls. -/
def referenceLimit : Nat := 100000

/-- The monad of the requests that the watchdog answers from the reference index. -/
-- A `def`: instances for it apply only to it.
@[expose, implicit_reducible]
def ReferenceM : Type → Type := ReaderT ReferenceRequestContext CancellableM
deriving Monad, MonadReaderOf ReferenceRequestContext, MonadExceptOf IO.Error,
  MonadLift CancellableM

/--
The URI of `module`, or `none` if `module` has no source file. A module with a file worker gets the
URI of its document. Cached.
-/
def findUri? (ctx : ReferenceRequestContext) (module : Name) : IO (Option DocumentUri) := do
  -- The document as the client opened it, also if it is not on the source search path.
  if let some uri := ctx.openFileUris[module]? then
    return some uri
  ctx.index.uris.find module documentUriFromModule?

/--
Whether a request that the watchdog answers from the reference index keeps its results in `module`.
Such a request drops its results in modules without a source file. This rule also drops the modules
of library directories that only other watchdogs of the delta have on their search paths. A request
always keeps the module of an open file: the source search path can resolve this module to another
root than that of its file.
-/
def keepModule (ctx : ReferenceRequestContext) (module : Name) : IO Bool := do
  if ctx.openFileUris.contains module then
    return true
  return (← ctx.index.uris.find module documentUriFromModule?).isSome

/-- Runs `act` in a request session of the reference index. -/
def withRequestSession
    {Result : Type} (act : ReferenceIndex.RequestSession → ReferenceM Result)
    : ReferenceM Result := do
  let ctx ← read
  let idx := ctx.index
  idx.reader.withRequestSession fun s => ReaderT.run (act s) ctx

/--
The locations of the references that `collectReferences` found, whether `referenceLimit` cut them,
and whether the request session of `collectReferences` left out a layer that can hold some of them
(`ReferenceIndex.FoundReferences`).
-/
structure ReferenceLocations where
  /-- The locations of the references that `collectReferences` found. -/
  locations : Array Location
  /--
  Whether `referenceLimit` cut the references that `collectReferences` found.
  `ReferenceLocations.locations` then lacks the references after this limit, so `handleRename`
  fails.
  -/
  isTruncated : Bool
  /--
  Whether the request session of `collectReferences` left out a layer of the reference index that
  can hold some of the references (`ReferenceIndex.FoundReferences.isPartial`).
  `ReferenceLocations.locations` then can lack references, so `handleRename` fails.
  -/
  isPartial : Bool

/-- The references to the identifiers at the position of `p`. -/
def collectReferences (p : ReferenceParams) : ReferenceM ReferenceLocations := do
  let ctx ← read
  let some module := ctx.fileWorkerMods.get? p.textDocument.uri
    | return { locations := #[], isTruncated := false, isPartial := false }
  withRequestSession fun s => do
    let mut result := #[]
    let mut isTruncated := false
    let mut isPartial := false
    for { ident, .. } in ← s.findAt module p.position do
      let found ← s.findReferences ident p.context.includeDeclaration
        (limit := referenceLimit - result.size) (keep := keepModule ctx)
      isTruncated := isTruncated || found.isTruncated
      isPartial := isPartial || found.isPartial
      for l in found.locations do
        let some uri ← findUri? ctx l.module | continue
        result := result.push { uri, range := l.range }
    return { locations := result, isTruncated, isPartial }

def handleReference (p : ReferenceParams) : ReferenceM (Array Location) := do
  return (← collectReferences p).locations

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

private def callHierarchyItemOf? (s : ReferenceIndex.RequestSession) (ident : RefIdent) :
    ReferenceM (Option CallHierarchyItem) := do
  let some d ← s.findDefinition? ident
    | return none
  let some uri ← findUri? (← read) d.module
    | return none
  match ident with
  | .const definitionModule definitionNameString =>
    let definitionName := definitionNameString.toName
    -- If we have a constant with a proper name, use it.
    -- If `callHierarchyItemOf?` is used either on the name of a definition itself or e.g. an
    -- `inductive` constructor, this is the right thing to do and using the parent decl is
    -- the wrong thing to do.

    -- Remove private header from name
    let label := Lean.privateToUserName? definitionName |>.getD definitionName
    return some {
      name           := label.toString
      kind           := SymbolKind.constant
      uri
      range          := d.range
      selectionRange := d.range
      data?          := toJson {
        module := definitionModule.toName
        name   := definitionName
        : CallHierarchyItemData
      }
    }
  | _ =>
    let some parent := d.parent?
      | return none
    let parentDeclName := parent.name.toName

    -- Remove private header from name
    let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

    return some {
      name           := label.toString
      kind           := SymbolKind.constant
      uri
      range          := parent.range
      selectionRange := parent.selectionRange
      data?          := toJson {
        -- Assumption: The parent declaration of a reference lives in the same module
        -- as the reference.
        module := d.module
        name   := parentDeclName
        : CallHierarchyItemData
      }
    }

def handlePrepareCallHierarchy (p : CallHierarchyPrepareParams)
    : ReferenceM (Array CallHierarchyItem) := do
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return #[]
  withRequestSession fun s => do
    let idents ← s.findAt module p.position
    let items ← idents.filterMapM fun hit => callHierarchyItemOf? s hit.ident
    return items.qsort (·.name < ·.name)

def handleCallHierarchyIncomingCalls (p : CallHierarchyIncomingCallsParams)
    : ReferenceM (Array CallHierarchyIncomingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]
  let ctx ← read
  withRequestSession fun s => do
    let refs ← s.findReferences (.const itemData.module.toString itemData.name.toString)
      (isDefinitionIncluded := false) (limit := referenceLimit) (keep := keepModule ctx)
    let incomingCalls ← refs.locations.filterMapM fun r => do
      let some uri ← findUri? ctx r.module
        | return none
      let { name := parentDeclNameString, range := parentDeclRange,
            selectionRange := parentDeclSelectionRange } :=
        r.parent?.getD { name := "[anonymous]", range := r.range, selectionRange := r.range }

      let parentDeclName := parentDeclNameString.toName

      -- Remove private header from name
      let label := Lean.privateToUserName? parentDeclName |>.getD parentDeclName

      return some {
        «from» := {
          name           := label.toString
          kind           := SymbolKind.constant
          uri
          range          := parentDeclRange
          selectionRange := parentDeclSelectionRange
          data?          := toJson {
            module := r.module
            name   := parentDeclName
            : CallHierarchyItemData
          }
        }
        fromRanges := #[r.range]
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
    : ReferenceM (Array CallHierarchyOutgoingCall) := do
  let some itemData := CallHierarchyItemData.fromItem? p.item
    | return #[]
  withRequestSession fun s => do
    let rows ← s.findOutgoing itemData.module itemData.name.toString
    let mut order : Array RefIdent := #[]
    let mut byIdent : Std.HashMap RefIdent (Array Range) := {}
    for { ident, range } in rows do
      if !byIdent.contains ident then
        order := order.push ident
      byIdent := byIdent.alter ident fun ranges? => some ((ranges?.getD #[]).push range)
    let mut items := #[]
    for ident in order do
      let some item ← callHierarchyItemOf? s ident
        | continue
      -- filter local defs from outgoing calls
      if item.name == p.item.name then
        continue
      items := items.push ⟨item, byIdent.getD ident #[]⟩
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

def handlePrepareModuleHierarchy (p : LeanPrepareModuleHierarchyParams) : ReferenceM (Option LeanModule) := do
  let uri := p.textDocument.uri
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? uri
    | return none
  return some { name := module.toString, uri, data? := none }

/--
Pairs each import in `imports` with the URI of its module and sorts these imports by module name.
Drops the imports of modules without URI.
-/
private def resolveImports (imports : Array ReferenceIndex.ImportRow) : ReferenceM (Array LeanImport) := do
  let ctx ← read
  let imports := imports.qsort (·.module.toString < ·.module.toString)
  imports.filterMapM fun i => do
    let some uri ← findUri? ctx i.module
      | return none
    return some {
      module := { name := i.module.toString, uri, data? := none }
      kind := { isPrivate := i.isPrivate, isAll := i.isAll, metaKind := i.metaKind }
    }

def handleModuleHierarchyImports (p : LeanModuleHierarchyImportsParams) : ReferenceM (Array LeanImport) := do
  let module := p.module.name.toName
  withRequestSession fun s => do resolveImports (← s.findImports module)

def handleModuleHierarchyImportedBy (p : LeanModuleHierarchyImportedByParams) : ReferenceM (Array LeanImport) := do
  let module := p.module.name.toName
  withRequestSession fun s => do resolveImports (← s.findImporters module)

def handleWorkspaceSymbol (p : WorkspaceSymbolParams) : ReferenceM (Array SymbolInformation) := do
  if p.query.isEmpty then
    return #[]
  let ctx ← read
  withRequestSession fun s => do
    let symbols ← s.findSymbols p.query (k := 1000) (isPrivateIncluded := true)
      (keep := keepModule ctx)
    symbols.filterMapM fun m => do
      let some uri ← findUri? ctx m.module
        | return none
      return some {
        name := m.userName
        kind := SymbolKind.constant
        location := { uri, range := m.range }
      }

def handlePrepareRename (p : PrepareRenameParams) : ReferenceM (Option Range) := do
  -- This just checks that the cursor is over a renameable identifier
  let fileWorkerMods := (← read).fileWorkerMods
  let some module := fileWorkerMods.get? p.textDocument.uri
    | return none
  withRequestSession fun s => do
    return (← s.findAt module p.position)[0]?.map (·.range)

/--
Waits until the maintainer of the delta is idle, or until the client cancels the request that waits.
While another watchdog writes the delta, `waitForMaintainer` does not wait: the watchdog cannot see
the work queue of the other watchdog.
-/
def waitForMaintainer : ReferenceM Unit := do
  let idle ← (← read).index.maintainer.whenIdle
  let cancelled := (← readThe RequestCancellationToken).requestCancellationTask
  ServerTask.waitAny [idle, cancelled]
  liftM (m := CancellableM) CancellableM.checkCancelled

def handleRename (p : RenameParams) : ReferenceM Lsp.WorkspaceEdit := do
  if (String.toName p.newName).isAnonymous then
    throwServerError s!"Can't rename: `{p.newName}` is not an identifier"
  -- The maintainer can still have artifacts in its queue, for example after a build. Their old rows
  -- would give edits at stale positions.
  waitForMaintainer
  let { locations, isTruncated, isPartial } ←
    collectReferences { p with context.includeDeclaration := true }
  -- A partial rename makes wrong edits.
  if isTruncated then
    throwServerError s!"Can't rename: there are more than {referenceLimit} references"
  if isPartial then
    throwServerError "Can't rename: the reference index is not complete, for example during its \
      first build or because of a base file that it cannot read"
  let mut refs : Std.HashMap DocumentUri (Std.TreeMap Lsp.Position Lsp.Position) := ∅
  for { uri, range } in locations do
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
    let ileanPaths := changes.filterMap fun (_, path) =>
      if path.extension == "ilean" then some path else none
    let basePaths := changes.filterMap fun (_, path) =>
      if ReferenceIndex.isBaseFile path then some path else none
    if ! leanChanges.isEmpty then
      -- Source files that appear or disappear change the URIs of modules.
      if leanChanges.any fun (c, _) => !(c.type matches .Changed) then
        (← read).index.uris.clear
      let importData ← (← read).importData.get
      for (c, _) in leanChanges do
        let dependents := importData.importedBy.getD c.uri ∅
        for dependent in dependents do
          notifyAboutStaleDependency dependent c.uri
    let maintainer := (← read).index.maintainer
    if ! ileanPaths.isEmpty then
      maintainer.send (.artifactsChanged ileanPaths)
    if ! basePaths.isEmpty then
      maintainer.send (.baseFilesChanged basePaths)

  def handleCancelRequest (p : CancelParams) : ServerM Unit := do
    let ctx ← read
    let tk? ← ctx.index.cancelTokens.atomically do return (← get)[p.id]?
    if let some tk := tk? then
      tk.cancelByCancelRequest
      return
    let some uri ← ctx.requestData.getUri? p.id
      | return
    tryWriteMessage uri (Notification.mk "$/cancelRequest" p)

  def forwardNotification {α : Type} [ToJson α] [FileSource α] (method : String) (params : α)
      : ServerM Unit :=
    tryWriteMessage (fileSource params) (Notification.mk method params)
end NotificationHandling

section MessageHandling
  /-- The id of the request that registers the file watchers of the watchdog with the client. -/
  def watcherRegistrationId : RequestID := .str "register_lean_watcher"

  /--
  The token of the progress of the first build of the reference index. It is also the id of the
  `window/workDoneProgress/create` request that offers this token to the client.
  -/
  def indexProgressToken : String := "lean/referenceIndex"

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

  /--
  The module of each open document that gets results from the reference index, by its URI. Several
  open documents can have one module name, for example files at the same module path in two source
  roots. The live layer has the rows of the newest file worker of a module only
  (`ReferenceIndex.Fence`), so of these documents only the one of this file worker is in the result.
  -/
  def findIndexedDocuments (fileWorkers : Std.TreeMap DocumentUri FileWorker)
      : Std.TreeMap DocumentUri Name := Id.run do
    let mut newestWorkers : Std.HashMap Name FileWorker := {}
    for (_, fw) in fileWorkers do
      let isNewest : Bool :=
        match newestWorkers[fw.doc.mod]? with
        | some newest => newest.id.value < fw.id.value
        | none => true
      if isNewest then
        newestWorkers := newestWorkers.insert fw.doc.mod fw
    let mut documents := {}
    for (module, fw) in newestWorkers do
      documents := documents.insert fw.doc.uri module
    return documents

  def handleReferenceRequest α β [FromJson α] [ToJson β] (id : RequestID) (params : Json)
      (handler : α → ReferenceM β) : ServerM Unit := do
    let ctx ← read
    let fileWorkerMods := findIndexedDocuments (← ctx.fileWorkersRef.get)
    let mut openFileUris : Std.HashMap Name DocumentUri := {}
    for (uri, module) in fileWorkerMods do
      openFileUris := openFileUris.insert module uri
    let cancelTk ← RequestCancellationToken.new
    ctx.index.cancelTokens.atomically (modify (·.insert id cancelTk))
    let _ ← ServerTask.IO.asTask <| ReaderT.run (ρ := ServerContext) (r := ctx) do
      try
        let params ← parseParams α params
        let result? ← CancellableM.run cancelTk <|
          ReaderT.run (r := { fileWorkerMods, openFileUris, index := ctx.index : ReferenceRequestContext })
            (handler params)
        -- A result that a cancel request overtook still goes out: clients handle it.
        match result? with
        | .ok result =>
          writeMessage { id, result : Response β }
        | .error _ =>
          writeMessage { id, code := .requestCancelled, message := "" : ResponseError Unit }
      catch e =>
        writeMessage {
          id := id
          code := ErrorCode.internalError
          message := s!"Failed to process request {id}: {e}"
          : ResponseError Unit
        }
      ctx.index.cancelTokens.atomically (modify (·.erase id))

  /--
  Answers the `$/lean/waitForILeans` request `id` for `version` of `uri` if it can: with a result if
  the current worker of `uri` finalized `version`, and with an error if `uri` has no worker, its
  worker crashed, or the live layer of the reference index is gone. It also answers with a result if another open document has the module of `uri`
  and a newer file worker: the reference index then never gets `version` of `uri`
  (`findIndexedDocuments`). Returns whether it answered the request.
  -/
  def tryAnswerWaitForILeans (id : RequestID) (uri : DocumentUri) (version : Nat)
      : ServerM Bool := do
    let some fw ← getFileWorker? uri
      | writeMessage {
          id
          code    := ErrorCode.contentModified
          message := s!"The file worker for {uri} has been terminated."
          : ResponseError Unit
        }
        return true
    if !(findIndexedDocuments (← (← read).fileWorkersRef.get)).contains uri then
      writeMessage { id, result := ⟨⟩ : Response WaitForILeans }
      return true
    -- The state comes first: a worker that crashes after this read keeps its final records.
    let state ← getWorkerState fw
    let finalized? ←
      try
        ReferenceIndex.readFinalizedVersion? (← read).index.files.liveFile fw.doc.mod fw.id
      catch _ =>
        -- Other errors of the read can pass, for example a busy live layer.
        pure none
    if finalized?.isNone then
      -- The live layer goes away at the end of the session, while requests still run, or when its
      -- directory is deleted. No final record comes then.
      let liveFile := (← read).index.files.liveFile
      if !(← liveFile.pathExists) then
        writeMessage {
          id
          code    := ErrorCode.contentModified
          message := s!"The live layer of the reference index is gone: {liveFile}"
          : ResponseError Unit
        }
        return true
    if let some finalized := finalized? then
      if version ≤ finalized then
        writeMessage { id, result := ⟨⟩ : Response WaitForILeans }
        return true
    if let some message := state.crashMessage? uri then
      -- A worker that crashed or did not start never finalizes `version`.
      writeMessage {
        id
        code    := ErrorCode.workerCrashed
        message
        : ResponseError Unit
      }
      return true
    return false

  /--
  Handles the `$/lean/waitForILeans` request `id` once the maintainer of the delta is idle: checks
  the live layer every 20 milliseconds until the current worker of `uri?` finalized `version?`,
  crashed or is gone. Without `uri?` or `version?`, it answers the request at once. Only tests send
  this request.
  -/
  def handleWaitForILeans (id : RequestID) (uri? : Option DocumentUri) (version? : Option Nat) :
      ServerM Unit := do
    let (some uri, some version) := (uri?, version?)
      | writeMessage { id, result := ⟨⟩ : Response WaitForILeans }
    repeat
      if ← tryAnswerWaitForILeans id uri version then
        return
      IO.sleep 20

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
      let ⟨uri?, version?⟩ ← parseParams WaitForILeansParams params
      -- In the main loop, so that a file that closes after this request makes the answer
      -- "terminated".
      if let (some uri, some _) := (uri?, version?) then
        if !(← fileWorkerExists uri) then
          writeMessage {
            id
            code    := ErrorCode.contentModified
            message := s!"Cannot process '$/lean/waitForILeans' request to closed file '{uri}'"
            : ResponseError Unit
          }
          return
      -- `whenIdle` finishes after the commands that the maintainer got before this request, and
      -- after its full scan once this watchdog indexes. Before that, it finishes at once.
      let idle ← ctx.index.maintainer.whenIdle
      discard <| ServerTask.IO.mapTaskCostly (t := idle) fun _ =>
        ReaderT.run (r := ctx) do
          try
            handleWaitForILeans id uri? version?
          catch e =>
            writeMessage {
              id
              code    := ErrorCode.internalError
              message := s!"Failed to process request {id}: {e}"
              : ResponseError Unit
            }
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

  def handleResponse (id : RequestID) (result : Json) : ServerM Unit := do
    if id == watcherRegistrationId then
      (← read).index.maintainer.send (.fullScan (hasRemovalDelay := true))
      return
    if id == .str indexProgressToken then
      return
    forwardReplyToWorker id fun localID => Response.mk localID result

  def handleResponseError
      (id      : RequestID)
      (code    : ErrorCode)
      (message : String)
      (data?   : Option Json)
      : ServerM Unit := do
    if id == watcherRegistrationId then
      -- Without file watchers, the client reports no changes of artifacts and source files.
      let index := (← read).index
      index.maintainer.scanPeriodically index.uris.clear
      return
    if id == .str indexProgressToken then
      -- LSP forbids the use of a token that the client refused.
      (← read).index.isProgressRefused.atomically (set true)
      return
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
        setWorkerState fw (.crashed exitCode)
        errorPendingRequests uri ErrorCode.workerCrashed (workerCrashedMessage uri exitCode)
        writeMessage <| mkFileProgressAtPosNotification doc 0 (kind := LeanFileProgressKind.fatalError)
        deleteLiveRowsAfterExit fw (isFileOpen := true)
        mainLoop clientTask
      | WorkerEvent.terminated =>
        throwServerError
          "Internal server error: Got termination event for worker that should have been removed"
      | .importsChanged =>
        deleteLiveRowsAfterExit fw (isFileOpen := true)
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
    extraFoldingRangeProvider? := some {}
  }
}

def initAndRunWatchdogAux : ServerM Unit := do
  let st ← read
  -- The maintainer drops the commands that it gets before this watchdog indexes. Once it indexes,
  -- the import closures of the files that are open at that point go first.
  let maintainer := st.index.maintainer
  discard <| ServerTask.IO.mapTaskCostly (t := .mk maintainer.indexerLockTaken.result?) fun _ => do
    let mut modules : Std.HashSet Name := {}
    for (_, closure) in (← st.importData.get).importedModules do
      modules := modules.insertMany closure
    if !modules.isEmpty then
      maintainer.send (.prioritize modules.toArray)
  try
    writeMessage {
      id := watcherRegistrationId
      method := "client/registerCapability"
      param := some {
        registrations := #[{
          id := "lean_watcher"
          method := "workspace/didChangeWatchedFiles"
          registerOptions := some <| toJson {
            watchers := #[
              { globPattern := "**/*.lean" }, { globPattern := "**/*.ilean" },
              { globPattern := ReferenceIndex.baseFileGlob }
            ]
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
Reports the progress of the first build of the delta with `$/progress`, if the client supports it.
The reports stop once `isRefused` holds `true`: the client refused the progress token
(`indexProgressToken`).
-/
def mkIndexProgressReporter
    (write : JsonRpc.Message → IO Unit) (initParams : InitializeParams) (isRefused : Std.Mutex Bool)
    : IO (Option ReferenceIndex.Maintainer.FirstBuildProgress → IO Unit) := do
  let isSupported := initParams.capabilities.window?.bind (·.workDoneProgress?) |>.getD false
  if !isSupported then
    return fun _ => pure ()
  let token : ProgressToken := indexProgressToken
  let isStarted ← Std.Mutex.new false
  return fun p? => do
    -- The lock is held during the writes, so no report follows once `isRefused` holds `true`.
    isRefused.atomically do
      if ← get then
        return
      match p? with
      | some p =>
        -- A first build without modules, for example the rest of a build that a kill stopped at
        -- its end, has nothing to show.
        if p.total == 0 then
          return
        let percentage := p.done * 100 / p.total
        let message := s!"{p.done}/{p.total} modules"
        if !(← isStarted.atomically (getModify fun _ => true)) then
          write (⟨RequestID.str token, "window/workDoneProgress/create",
            { token : WorkDoneProgressCreateParams }⟩ : Request WorkDoneProgressCreateParams)
          let value : WorkDoneProgressBegin := {
            title := "Indexing references"
            message? := message
            percentage? := percentage
          }
          write {
            method := "$/progress"
            param := { token, value : ProgressParams WorkDoneProgressBegin }
            : Notification (ProgressParams WorkDoneProgressBegin)
          }
        else
          let value : WorkDoneProgressReport := { message? := message, percentage? := percentage }
          write {
            method := "$/progress"
            param := { token, value : ProgressParams WorkDoneProgressReport }
            : Notification (ProgressParams WorkDoneProgressReport)
          }
      | none =>
        if ← isStarted.atomically get then
          write {
            method := "$/progress"
            param := { token, value := {} : ProgressParams WorkDoneProgressEnd }
            : Notification (ProgressParams WorkDoneProgressEnd)
          }

/--
Starts the reference index of this watchdog in the workspace `cwd`: its files, its maintainer and
its reader. `sessionsRoot?` overrides the local root of the reference index, in which a session
lives that cannot be in its workspace (`ReferenceIndex.IndexFiles.start`).
-/
def startReferenceIndex
    (write : JsonRpc.Message → IO Unit) (initParams : InitializeParams) (cwd : System.FilePath)
    (sessionsRoot? : Option System.FilePath)
    : IO IndexContext := do
  let files ← ReferenceIndex.IndexFiles.start cwd (← getBuildDir) sessionsRoot?
  let isProgressRefused ← Std.Mutex.new false
  let maintainer ← ReferenceIndex.Maintainer.start (← Lean.searchPathRef.get).toArray {
    indexFiles := files
    log := IO.eprintln
    onFirstBuildProgress := ← mkIndexProgressReporter write initParams isProgressRefused
  }
  let uris ← LookupCache.new (maxSize := 100000)
  -- A client that cannot register file watchers reports no changes of artifacts and source files.
  let hasFileWatchers := initParams.capabilities.workspace?.bind (·.didChangeWatchedFiles?)
    |>.bind (·.dynamicRegistration?) |>.getD false
  if !hasFileWatchers then
    maintainer.scanPeriodically uris.clear
  let isDeletionReported ← Std.Mutex.new false
  let reader ← ReferenceIndex.Reader.new maintainer.layers fun spec e => do
    ReferenceIndex.Reader.logBaseFileError spec e
    -- The maintainer can miss damage that only readers find, because it reads other pages.
    if spec.kind == .delta && Storage.isDamageError e then
      maintainer.send .checkDelta
    -- The live layer exists for the whole session, so it is missing only if its directory was
    -- deleted. The index then lacks the data of the workspace until a restart.
    if spec.kind == .live then
      if !(← spec.path.pathExists) then
        if !(← isDeletionReported.atomically (modifyGet fun isReported => (isReported, true))) then
          IO.eprintln s!"reference index: {spec.path} was deleted, for example with its `.lake` \
            directory; restart the server to create the index again"
  return {
    files, maintainer, reader
    uris, isProgressRefused
    cancelTokens := ← Std.Mutex.new {}
  }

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
  let fileWorkersRef ← IO.mkRef ({} : Std.TreeMap DocumentUri FileWorker)
  let serverRequestData ← IO.mkRef {
    pendingServerRequests := Std.TreeMap.empty
    freshServerRequestID  := 0
  }
  let importData ← IO.mkRef ⟨Std.TreeMap.empty, Std.TreeMap.empty, Std.TreeMap.empty⟩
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
  -- The index starts after `initialized`, so that no reply to a request of the index, such as
  -- `window/workDoneProgress/create`, can arrive in its place.
  discard <| i.readLspNotificationAs "initialized" InitializedParams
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
  let temporaryIndexDir ← IO.mkRef (none : Option System.FilePath)
  let index ←
    try
      startReferenceIndex (writeLoggedMessage o logData) initRequest.param (← IO.currentDir) none
    catch e =>
      -- A temporary index in a new directory, which only this server uses. Parts of the failed
      -- start, for example its locks, stay until the server exits.
      IO.eprintln s!"cannot start the reference index, using a temporary one: {e}"
      let dir ←
        try
          IO.FS.createTempDir
        catch e =>
          throw <| .userError s!"cannot create a temporary directory for the reference index: {e}"
      temporaryIndexDir.set (some dir)
      try
        startReferenceIndex (writeLoggedMessage o logData) initRequest.param dir (some dir)
      catch e =>
        -- The server ends with this error, so nothing else removes the directory.
        discard <| (IO.FS.removeDirAll dir).toBaseIO
        throw <| .userError s!"cannot start the reference index in {dir}: {e}"
  try ReaderT.run initAndRunWatchdogAux {
    hIn            := i
    hOut           := o
    logData
    args           := args
    fileWorkersRef := fileWorkersRef
    freshWorkerID  := ← IO.mkRef { value := 0 }
    initParams     := initRequest.param
    index
    workerPath
    serverRequestData
    importData
    requestData
    : ServerContext
  } finally
    discard <| index.maintainer.stop
    index.files.stop
    if let some dir ← temporaryIndexDir.get then
      discard <| (IO.FS.removeDirAll dir).toBaseIO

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
