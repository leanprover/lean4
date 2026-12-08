/-
Copyright (c) 2025 Mac Malone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mac Malone
-/
module

prelude
import Init.Control.Do
public import Lake.Util.Git
public import Lake.Util.Log
public import Lake.Util.Version
public import Lake.Config.Artifact
import Lake.Config.InstallPath
import Lake.Build.Actions
import Lake.Util.Url
import Lake.Util.Proc
import Lake.Util.Reservoir
import Lake.Util.JsonObject
import Lake.Util.IO
import Std.Data.HashSet.Basic
import Std.Sync.Channel
import Init.Data.Range.Polymorphic.Iterators
import Init.System.Platform
import Init.Data.String.Lemmas

open Lean System

namespace Lake

/-! ## Cache Map -/

public structure CacheMap.Entry where
  private mk ::
    out : Json
    platformIndependent : Bool

/--
Maps an input hash to a structure of output artifact content hashes.

These mappings are stored in a per-package JSON Lines file in the Lake cache.
-/
public abbrev CacheMap := Std.HashMap Hash CacheMap.Entry

namespace CacheMap

/-- The current version of the input-to-output mappings file format. -/
public def schemaVersion : Date := {year := 2026, month := 3, day := 17}

def checkSchemaVersion (inputName : String) (line : String) : LogIO Unit := do
  if line.isEmpty then
    error s!"{inputName}: expected schema version on line 1"
  match Json.parse line >>= fromJson? with
  | .ok (ver : Date) =>
    if ver < schemaVersion then
      logWarning s!"{inputName}: unknown schema version '{ver}'; may not parse correctly"
  | .error e =>
    logWarning s!"{inputName}: invalid header on line 1: {e}"

def parseCacheEntry [Monad m] [MonadLog m]
  (inputName : String) (lineNo : Nat) (cache : CacheMap) (line : String)
  (platformIndependent : Bool)
: m CacheMap := do
  match go with
  | .ok cache =>
    return cache
  | .error e =>
    logWarning s!"{inputName}: invalid JSON on line {lineNo}: {e}"
    return cache
where go : Except String CacheMap := do
  let json ← Json.parse line
  let a : Array Json ← fromJson? json
  let inputHash ← a[0]?.elim (throw "expected array of size > 0") (fromJson? ·)
  let out ← a[1]?.elim (throw "expected array of size > 1") (fromJson? ·)
  return cache.insert inputHash {out, platformIndependent}

/--
Parse a `Cache` from a JSON Lines string.

If `platformIndependent := true`, all mappings within the file are considered
platform-independent. Otherwise, they are considered platform-dependent.
-/
public partial def parse
  (inputName : String) (contents : String) (platformIndependent := false)
: LoggerIO CacheMap := do
  let rec loop (i : Nat) (cache : CacheMap) {contents : String} (pos : contents.Pos) := do
    let lfPos := pos.find '\n'
    let line := contents.slice pos lfPos (by simp [lfPos])
    if line.trimAscii.isEmpty then
      return cache
    let cache ← parseCacheEntry inputName i cache line.copy platformIndependent
    if h : lfPos.IsAtEnd then
      return cache
    else
      loop (i+1) cache (lfPos.next h)
  let lfPos := contents.find '\n'
  let line := contents.sliceTo lfPos
  checkSchemaVersion inputName line.trimAscii.copy
  if h : lfPos.IsAtEnd then
    return {}
  else
    loop 2 {} (lfPos.next h)

@[inline] partial def loadCore
  (h : IO.FS.Handle) (fileName : String) (platformIndependent : Bool)
: LogIO CacheMap := do
  let rec loop (i : Nat) (cache : CacheMap) := do
    let line ← h.getLine
    if line.isEmpty then
      return cache
    let cache ← parseCacheEntry fileName i cache line platformIndependent
    loop (i+1) cache
  let line ← h.getLine
  checkSchemaVersion fileName line
  loop 2 {}

/--
Loads a `CacheMap` from a JSON Lines file.
Errors if the file is ill-formatted or the read fails for other reasons.

If `platformIndependent := true`, all mappings within the file are considered
platform-independent. Otherwise, they are considered platform-dependent.
-/
public def load (file : FilePath) (platformIndependent := false) : LogIO CacheMap := do
  match (← IO.FS.Handle.mk file .read |>.toBaseIO) with
  | .ok h =>
    h.lock (exclusive := false)
    loadCore h file.toString platformIndependent
  | .error e =>
    error s!"{file}: failed to open file: {e}"

/--
Loads a `CacheMap` from a JSON Lines file. Returns `none` if the file does not exist.
Errors if the manifest is ill-formatted or the read fails for other reasons.

If `platformIndependent := true`, all mappings within the file are considered
platform-independent. Otherwise, they are considered platform-dependent.
-/
public def load? (file : FilePath) (platformIndependent := false) : LogIO (Option CacheMap) := do
  match (← IO.FS.Handle.mk file .read |>.toBaseIO) with
  | .ok h =>
    h.lock (exclusive := false)
    loadCore h file.toString platformIndependent
  | .error (.noFileOrDirectory ..) =>
    return none
  | .error e =>
    error s!"{file}: failed to open file: {e}"

def writeCacheEntries
  (h : IO.FS.Handle) (cache : CacheMap) (platformIndependent : Bool)
: LogIO Unit :=
  if platformIndependent then
    cache.forM fun k ⟨v, platformIndependentMapping⟩ => do
      -- skip platform-dependent outputs in platform-independent maps
      if platformIndependentMapping then
        h.putStrLn (Json.arr #[toJson k, toJson v]).compress
  else
    cache.forM fun k ⟨v, _⟩ => do
      h.putStrLn (Json.arr #[toJson k, toJson v]).compress

/--
Save a `CacheMap` to a JSON Lines file.
Entries already in the file but not in the map will not be removed.
-/
public def updateFile
  (file : FilePath) (cache : CacheMap)
: LogIO Unit := do
  createParentDirs file
  discard <| IO.FS.Handle.mk file .append -- ensure file exists
  match (← IO.FS.Handle.mk file .readWrite |>.toBaseIO) with
  | .ok h =>
    h.lock (exclusive := true)
    let currEntries ← loadCore h file.toString false
    let cache := cache.fold (fun m k v => m.insert k v) currEntries
    h.rewind
    writeCacheEntries h cache false
  | .error e =>
    error s!"{file}: failed to open file: {e}"

/--
Write a `CacheMap` to a JSON Lines file.

If `platformIndependent := true`, platform-dependent mappings within the map
will not be written to the file.
-/
public def writeFile
  (file : FilePath) (cache : CacheMap) (platformIndependent := false)
: LogIO Unit := do
  createParentDirs file
  -- Open the handle as `append` to avoid truncating outside the lock.
  match (← IO.FS.Handle.mk file .append |>.toBaseIO) with
  | .ok h =>
    h.lock (exclusive := true)
    h.rewind
    h.truncate
    h.putStrLn (toJson schemaVersion).compress
    writeCacheEntries h cache platformIndependent
  | .error e =>
    error s!"{file}: failed to open file: {e}"

/-- Returns the output data associated with the input hash in the cache. -/
public nonrec def get? (inputHash : Hash) (cache : CacheMap) : Option Json :=
  cache.get? inputHash >>= (·.out) -- specializes `get?`

/-- Associate output data (as JSON) with the given the input hash. -/
def insertCore
  (inputHash : Hash) (out : Json) (cache : CacheMap)
  (platformIndependent : Bool)
: CacheMap := cache.insert inputHash {out, platformIndependent}

/-- Associate output data with the given the input hash. -/
@[inline] public def insert
  [ToJson α] (inputHash : Hash) (val : α) (cache : CacheMap)
  (platformIndependent := false)
: CacheMap := cache.insertCore inputHash (toJson val) platformIndependent

/-- Extract each output from their structured data into a flat array of artifact descriptions. -/
public partial def collectOutputDescrs (map : CacheMap) : LogIO (Array ArtifactDescr) := do
  throwIfLogs <| map.foldM (init := #[]) fun as _ e => go as e.out
where go as o := do
  match o with
  | .null =>
    return as
  | .bool _ => -- boolean metadata is allowed (as of 2025-03-13)
    return as
  | .num o =>
    match Hash.ofJsonNumber? o with
    | .ok hash =>
      return as.push {hash}
    | .error reason =>
      logError s!"unsupported output; {reason}: {o}"
      return as
  | .str o =>
    match ArtifactDescr.ofFilePath? o with
    | .ok a => return as.push a
    | .error e =>
      logError s!"unsupported output: {e}"
      return as
  | .arr os => os.foldlM (init := as) go
  | .obj os => os.foldlM (init := as) fun as _ o => go as o

end CacheMap

/-! ## Cache Ref -/

/-- A mutable reference to a `CacheMap`. -/
public abbrev CacheRef := IO.Ref CacheMap

namespace CacheRef

@[inline] public def mk (init : CacheMap := {}) : BaseIO CacheRef :=
  IO.mkRef init

@[inline, inherit_doc CacheMap.get?]
public def get? (inputHash : Hash) (cache : CacheRef) : BaseIO (Option Json) :=
  cache.modifyGet fun m => (m.get? inputHash, m)

@[inline, inherit_doc CacheMap.insert]
public def insert
  [ToJson α] (inputHash : Hash) (val : α) (cache : CacheRef)
  (platformIndependent := false)
: BaseIO Unit := cache.modify (·.insert inputHash (toJson val) platformIndependent)

end CacheRef

/-! ## Cache Service Name -/

/-- The type of service identifiers used by the Lake ache. -/
public structure CacheServiceName where
  private mk ::
    private raw : String

namespace CacheServiceName

/-- The identifier used for the default Reservoir service (i.e., `reservoir`). -/
public def reservoir : CacheServiceName := ⟨"reservoir"⟩

/-- Constructs a service identifier from a user-provided name. -/
@[inline] public def ofString (s : String) : CacheServiceName := ⟨s⟩

/-- Returns the string representation of the service identifier. -/
@[inline] public protected def toString (self : CacheServiceName) : String :=
  self.raw

public instance : ToString CacheServiceName := ⟨CacheServiceName.toString⟩

@[inline] protected def fromJson? (j : Json) : Except String CacheServiceName :=
  .mk <$> fromJson? j

instance : FromJson CacheServiceName := ⟨CacheServiceName.fromJson?⟩

@[inline] protected def toJson (self : CacheServiceName) : Json :=
  toJson self.raw

instance : ToJson CacheServiceName := ⟨CacheServiceName.toJson⟩

end CacheServiceName

/-! ## Cache Service Scope -/

inductive CacheServiceScopeImpl
| none
| str (s : String)
| repo (s : String)

/-- The type of artifact prefixes in a Lake cache service. -/
public structure CacheServiceScope where
  private mk ::
    private impl : CacheServiceScopeImpl

namespace CacheServiceScope

/-- An indicator that the cache service does not scope artifacts. -/
@[inline] public def none : CacheServiceScope := ⟨.none⟩

/-- Constructs a generic service scope from a user-provided string. -/
@[inline] public def ofString (s : String) : CacheServiceScope := ⟨.str s⟩

/-- Constructs a service scope from a GitHub repository name. -/
@[inline] public def ofRepo (fullName : String) : CacheServiceScope := ⟨.repo fullName⟩

/-- Returns whether this is the `none` indicator. -/
public protected def isNone (self : CacheServiceScope) : Bool :=
  match self.impl with
  | .none .. => true
  | _ => false

/-- Returns whether this is a repository scope. -/
public protected def isRepo (self : CacheServiceScope) : Bool :=
  match self.impl with
  | .repo .. => true
  | _ => false

/-- Returns a string representation of the scope. -/
public protected def toString (self : CacheServiceScope) : String :=
  match self.impl with
  | .none => ""
  | .str s => s
  | .repo s => s

public instance : ToString CacheServiceScope := ⟨CacheServiceScope.toString⟩

/-- Returns a JSON representation of the scope. -/
protected def toJson (self : CacheServiceScope) : Json :=
  match self.impl with
  | .none => false
  | .str s => s
  | .repo s => s

instance : ToJson CacheServiceScope := ⟨CacheServiceScope.toJson⟩

end CacheServiceScope

/-! ## Cache Output -/

/-- The current version of the output file format. -/
public def CacheOutput.schemaVersion : String := "2026-02-25"

public structure CacheOutput where
  private mk ::
    data : Json
    service? : Option CacheServiceName := none
    scope? : Option CacheServiceScope := none
    deriving Inhabited

namespace CacheOutput

/-- **For internal use only.** -/
@[inline] public def ofData (data : Json) : CacheOutput := {data}

public protected def toJson (out : CacheOutput) : Json := Id.run do
  let mut obj :=
    JsonObject.empty
    |>.insert "schemaVersion" schemaVersion
    |>.insert "service" out.service?
  if let some scope := out.scope? then
    obj := obj.insert (if scope.isRepo then "repo" else "scope") scope.toJson
  return obj.insert "data" out.data

public instance : ToJson CacheOutput := ⟨CacheOutput.toJson⟩

public protected def fromJson? (json : Json) : Except String CacheOutput := do
  if let .obj obj := json then
    let obj := JsonObject.mk obj
    if obj.contains "schemaVersion" then
      -- presumably the new format
      -- (the edge case of a custom output with a `schemaVersion` is not worth covering)
      let data ← obj.get "data"
      let service? ← obj.get? "service"
      let repo? : Option String ← obj.get? "repo"
      let scope? ← id do
        if let some repo := repo? then
          return some (.ofRepo repo)
        else if let some scope := obj.getJson? "scope" then
          match scope with
          | false => return some .none
          | .str s => return some (.ofString s)
          | _ => .error "scope: expected string or false"
        else
          return none
      return {data, service?, scope?}
  -- old format: just the data
  return .ofData json

public instance : FromJson CacheOutput := ⟨CacheOutput.fromJson?⟩

end CacheOutput

/-! ## Local Cache -/

/-- The Lake cache directory. -/
public structure Cache where
  dir : FilePath
  deriving Inhabited

namespace Cache

/-- Returns the artifact directory for the Lake cache. -/
@[inline] public def artifactDir (cache : Cache) : FilePath :=
  cache.dir / "artifacts"

/-- Returns the path to artifact in the Lake cache with extension `ext`. -/
@[inline] public protected def artifactPath (cache : Cache) (contentHash : Hash) (ext := "art")  : FilePath :=
  cache.artifactDir / artifactPath contentHash ext

/-- Returns the artifact in the Lake cache corresponding the given artifact description. -/
@[deprecated "Deprecated without replacement." (since := "2025-03-04")]
public def getArtifact? (cache : Cache) (descr : ArtifactDescr) : BaseIO (Option Artifact) := do
  let path := cache.artifactDir / descr.relPath
  let .ok mtime ← getMTime path |>.toBaseIO
    | return none
  return some {descr, path, mtime}

/-- Returns the artifact in the Lake cache corresponding the given artifact description. Errors if missing. -/
@[deprecated "Deprecated without replacement." (since := "2025-03-04")]
public def getArtifact (cache : Cache) (descr : ArtifactDescr) : EIO String Artifact := do
  let path := cache.artifactDir / descr.relPath
  match (← getMTime path |>.toBaseIO) with
  | .ok mtime =>
    return {descr, path, mtime}
  | .error (.noFileOrDirectory ..) =>
    error s!"artifact not found in cache: {path}"
  | .error e =>
    error s!"failed to retrieve artifact from cache: {e}"

/-- The directory where input-to-output mappings are stored in the Lake cache. -/
@[inline] public def outputsDir (cache : Cache) : FilePath :=
  cache.dir / "outputs"

/-- The file containing the outputs of the given input for the package. -/
@[inline] public def outputsFile (cache : Cache) (scope : String) (inputHash : Hash) : FilePath  :=
  cache.outputsDir / scope / s!"{inputHash}.json"

/-- Cache the outputs corresponding to the given input for the package.  -/
def writeOutputsCore
  (cache : Cache) (scope : String) (inputHash : Hash) (out : Json)
  (service? : Option CacheServiceName) (remoteScope? : Option CacheServiceScope)
  (overwrite : Bool)
: IO Unit := do
  let file := cache.outputsFile scope inputHash
  createParentDirs file
  let out := {service?, scope? := remoteScope?, data := out : CacheOutput}
  let contents := (toJson out).pretty
  if overwrite then
    IO.FS.writeFile file contents
  else
    writeFileIfNew file contents

/-- Cache the outputs corresponding to the given input for the package.  -/
@[inline] public def writeOutputs
  [ToJson α] (cache : Cache) (scope : String) (inputHash : Hash) (outputs : α)
  (service? : Option CacheServiceName := none) (remoteScope? : Option CacheServiceScope := none)
  (overwrite := true)
: IO Unit := cache.writeOutputsCore scope inputHash (toJson outputs) service? remoteScope? overwrite

/-- Cache the input-to-outputs mappings from a `CacheMap`.  -/
public def writeMap
  (cache : Cache) (scope : String) (map : CacheMap)
  (service? : Option CacheServiceName := none) (remoteScope? : Option CacheServiceScope := none)
  (overwrite := true)
: IO Unit := map.forM fun i e => cache.writeOutputsCore scope i e.out service? remoteScope? overwrite

/-- Retrieve the cached outputs corresponding to the given input for the package (if any). -/
public def readOutputs? (cache : Cache) (scope : String) (inputHash : Hash) : LogIO (Option CacheOutput) := do
  let path := cache.outputsFile scope inputHash
  match (← IO.FS.readFile path |>.toBaseIO) with
  | .ok contents =>
    match Json.parse contents >>= fromJson? with
    | .ok out =>
      return some out
    | .error e =>
      error s!"{path}: invalid JSON: {e}"
  | .error (.noFileOrDirectory ..) => return none
  | .error e => error s!"{path}: read failed: {e}"

/-- The directory where input-to-output mappings of downloaded package revisions are cached. -/
@[inline] public def revisionDir (cache : Cache) : FilePath :=
  cache.dir / "revisions"

/-- Returns path to the input-to-output mappings of a downloaded package revision. -/
@[inline] public def revisionPath (cache : Cache) (scope : String) (rev : GitRev) : FilePath :=
  cache.revisionDir / scope / s!"{rev}.jsonl"

end Cache

/-! ## Cache Platform -/

/-- The type of platform identifiers used by the Lake ache. -/
public structure CachePlatform where
  private mk ::
    private raw : String

namespace CachePlatform

/-- An indicator that no platform should be included in a cache scope. -/
public def none : CachePlatform := ⟨""⟩

/-- Returns `true` if this platform identifier is the `none` indicator. -/
@[inline] public def isNone (self : CachePlatform) : Bool := self.raw.isEmpty

/-- The identifier of the host platform (e.g., `System.Platform.target`). -/
public def system : CachePlatform := ⟨System.Platform.target⟩

/-- Constructs a platform identifier from a user-provided string. -/
@[inline] public def ofString (s : String) : CachePlatform := ⟨s⟩

/-- Returns the length of the platform identifier in Unicode code points. -/
public def length (self : CachePlatform) : Nat := self.raw.chars.length

/-- Returns a string representation of the platform identifier. -/
public protected def toString (self : CachePlatform) : String :=
  if self.isNone then "none" else self.raw

instance : ToString CachePlatform := ⟨CachePlatform.toString⟩

end CachePlatform

/-! ## Cache Toolchain -/

/-- The type of toolchain identifiers used by the Lake ache. -/
public structure CacheToolchain where
  private mk ::
    private raw : String

namespace CacheToolchain

/-- An indicator that no toolchain should be included in a cache scope. -/
public def none : CacheToolchain := ⟨""⟩

/-- Returns `true` if this toolchain identifier is the `none` indicator. -/
@[inline] public def isNone (self : CacheToolchain) : Bool := self.raw.isEmpty

/-- Constructs a toolchain identifier from a user-provided string. -/
public def ofString (s : String) : CacheToolchain := ⟨normalizeToolchain s⟩

/-- **For internal use only.** See `Lake.Env.cacheToolchain`. -/
@[inline] public def ofElanToolchain (s : String) : CacheToolchain := ⟨s⟩

/-- Returns the length of the toolchain identifier in Unicode code points. -/
public def length (self : CacheToolchain) : Nat := self.raw.chars.length

/-- Returns a string representation of the toolchain identifier. -/
public protected def toString (self : CacheToolchain) : String :=
  if self.isNone then "none" else self.raw

instance : ToString CacheToolchain := ⟨CacheToolchain.toString⟩

end CacheToolchain

/-! ## Cache Service Kind -/

public inductive CacheServiceKind
| reservoir
| s3
deriving Inhabited, DecidableEq

namespace CacheServiceKind

@[inline_if_reduce]
public def ofString? (s : String) : Option CacheServiceKind :=
  match s with
  | "reservoir" => some .reservoir
  | "s3" => some .s3
  | _ => none

@[inline_if_reduce]
public protected def toString (self : CacheServiceKind) : String :=
  match self with
  | .reservoir => "reservoir"
  | .s3 => "s3"

public instance : ToString CacheServiceKind := ⟨CacheServiceKind.toString⟩

end CacheServiceKind

/-! ## Remote Cache Service -/

@[inline] def downloadTmpPath (path : FilePath) : FilePath :=
  path.addExtension "tmp"

def artifactHashMismatch (badPath : FilePath) (actualHash : Hash) : String :=
  s!"{badPath}: downloaded artifact hash mismatch, got {actualHash}"

def artifactWriteFailed (artPath : FilePath) (err : IO.Error) : String :=
  s!"{artPath}: failed to write artifact: {err}"

def artifactReadFailed (path : FilePath) (err : IO.Error) : String :=
  s!"{path}: failed to read downloaded artifact: {err}"

/-- **For internal use only.** -/
public def downloadArtifactCore
  (hash : Hash) (url : String) (path : FilePath) (curlArgs : Array String := #[])
: LogIO Unit := do
  let tmpPath := downloadTmpPath path
  download url tmpPath (curlArgs := curlArgs)
  match (← IO.FS.readBinFile tmpPath |>.toBaseIO) with
  | .ok contents =>
    let actualHash := Hash.ofByteArray contents
    if actualHash == hash then
      if let .error e ← writeBinFileAtomicIfNew path contents |>.toBaseIO then
        error (artifactWriteFailed path e)
      else
        try IO.FS.removeFile tmpPath catch _ => pure ()
    else
      let errPos ← getLogPos
      logError (artifactHashMismatch tmpPath actualHash)
      -- Do not remove file to avoid deleting a racing download
      throw errPos
  | .error e =>
    -- A racing download may have created it already.
    unless e matches .noFileOrDirectory .. && (← path.pathExists) do
      error (artifactReadFailed tmpPath e)

/--
The `curl` arguments that make the bucket reject an upload of an object that already exists in
the bucket.
The bucket answers such an upload with status 412 (Precondition Failed) or 409 (Conflict).
-/
def noOverwriteArgs : Array String :=
  #["-H", "If-None-Match: *"]

/--
Whether the status of an upload with `noOverwriteArgs` shows that the object already exists in
the bucket.
-/
def isAlreadyStored (code : Nat) : Bool :=
  code == 412 || code == 409

/--
The `curl` arguments that sign a request with AWS Signature Version 4.

With a session token (for temporary credentials), the arguments add the `x-amz-security-token`
header, which `curl` includes in the signature.
-/
def sigV4Args (key : String) (sessionToken? : Option String) : Array String :=
  let args := #["--aws-sigv4", "aws:amz:auto:s3", "--user", key]
  if let some token := sessionToken? then
    args ++ #["-H", s!"x-amz-security-token: {token}"]
  else
    args

/--
Uploads a file to an online bucket using the Amazon S3 protocol.

With `overwrite := false`, the function does not overwrite a file that already exists in the bucket.
-/
def uploadS3
  (file : FilePath) (contentType : String) (url : String)
  (key : String) (sessionToken? : Option String) (overwrite := true)
: LoggerIO Unit := do
  let out ← captureProc' {
    cmd := ← Internal.getCurl
    args := #["-s", "-w", "%{stderr}%{json}\n"] ++ sigV4Args key sessionToken? ++ #[
      "-X", "PUT", "-T", file.toString, url,
      "-H",  s!"Content-Type: {contentType}"
    ] ++ (if overwrite then #[] else noOverwriteArgs)
  }
  match Json.parse out.stderr >>= JsonObject.fromJson? with
  | .ok data =>
    let code ← id do
      match (data.get? "response_code" <|> data.get? "http_code") with
      | .ok (some code) => return code
      | .ok none => error s!"curl's JSON output did not contain a response code; JSON received:\n{out.stderr}"
      | .error e => error s!"curl's JSON output contained an invalid JSON response code: {e}; JSON received:\n{out.stderr}"
    if !overwrite && isAlreadyStored code then
      logInfo s!"remote file already exists; upload skipped (status code: {code})"
    else unless code == 200 do
      error s!"failed to upload artifact, error {code}; received:\n{out.stdout}"
  | .error e =>
    error s!"curl produced invalid JSON output: {e}; received:\n{out.stderr}"

structure CacheServiceImpl where
  name? : Option CacheServiceName := none
  /- S3 Bucket -/
  key : String := ""
  sessionToken? : Option String := none
  artifactEndpoint : String := ""
  revisionEndpoint : String := ""
  hasPackageScopes : Bool := true
  /- Reservoir -/
  isReservoir : Bool := false
  apiEndpoint : String := ""
  deriving Nonempty

/--
Configuration of a remote cache service (e.g., Reservoir or an S3 bucket).

A given configuration is not required to support all cache service functions, and no validation
of the configuration is performed by its operations. Users should construct a service that supports
the desired functions by using `CacheService`'s smart constructors
(e.g., `reservoir`, `uploadService`).
-/
public structure CacheService where
  private mk ::
    private impl : CacheServiceImpl
    deriving Nonempty, TypeName

namespace CacheService

/-- Returns the name (if any) used to identify the service. -/
@[inline] public def name? (service : CacheService) : Option CacheServiceName :=
  service.impl.name?

/-- Returns what kind of cache service this is. -/
@[inline] public def kind (service : CacheService) : CacheServiceKind :=
  if service.impl.isReservoir then .reservoir else .s3

/-- Returns whether this is a Reservoir cache service configuration. -/
@[inline] public def isReservoir (service : CacheService) : Bool :=
  service.impl.isReservoir

public theorem kind_eq_iff_isReservoir : kind s = .reservoir ↔ isReservoir s := by
  simp only [isReservoir, kind]
  split <;> simp_all

/-- Returns whether this is a Amazon S3-style cache service configuration. -/
@[inline] public def isS3 (service : CacheService) : Bool :=
  ¬ service.impl.isReservoir

public theorem kind_eq_iff_isS3 : kind s = .s3 ↔ isS3 s :=  by
  simp only [isS3, kind]
  split <;> simp_all

set_option linter.unusedVariables.funArgs false in
/-- Returns the API endpoint of a Reservoir cache service. -/
@[inline] public def apiEndpoint (service : CacheService) (h : service.isReservoir) : String :=
  service.impl.apiEndpoint

set_option linter.unusedVariables.funArgs false in
/-- Returns the artifact endpoint of a S3-style cache service. -/
@[inline] public def artifactEndpoint (service : CacheService) (h : service.isS3) : String :=
  service.impl.artifactEndpoint

set_option linter.unusedVariables.funArgs false in
/-- Returns the revision endpoint of a S3-style  cache service. -/
@[inline] public def revisionEndpoint (service : CacheService) (h : service.isS3) : String :=
  service.impl.revisionEndpoint

/-- Returns whether the service scopes artifacts and revisions under different per-package scopes. -/
@[inline] public def hasPackageScopes (service : CacheService) : Bool :=
  service.impl.hasPackageScopes

/-! ### Constructors -/

/-- Constructs a `CacheService` for a Reservoir endpoint. -/
@[inline] public def reservoirService
  (apiEndpoint : String) (name? : Option CacheServiceName := none)
: CacheService := .mk {name?, isReservoir := true, apiEndpoint}

/--
Constructs a `CacheService` to upload artifacts and/or outputs to an S3 endpoint.

Lake signs uploads with `key`. For temporary credentials, `sessionToken?` holds their session token.
-/
@[inline] public def uploadService
  (key artifactEndpoint revisionEndpoint : String) (hasPackageScopes : Bool := true)
  (sessionToken? : Option String := none)
: CacheService := .mk {key, sessionToken?, artifactEndpoint, revisionEndpoint, hasPackageScopes}

/-- Constructs a `CacheService` to download artifacts and/or outputs from an S3 endpoint. -/
@[inline] public def downloadService
  (artifactEndpoint revisionEndpoint : String)
  (name? : Option CacheServiceName := none) (hasPackageScopes : Bool := true)
: CacheService := .mk {name?, artifactEndpoint, revisionEndpoint, hasPackageScopes}

/-- Constructs a `CacheService` to download just artifacts from an S3 endpoint. -/
@[inline] public def downloadArtsService
  (artifactEndpoint : String) (name? : Option CacheServiceName := none) (hasPackageScopes : Bool := true)
: CacheService := .mk {name?, artifactEndpoint, hasPackageScopes}

/--
Reconfigures the cache service to use the provided key (for uploads).
For temporary credentials, `sessionToken?` holds their session token.
The call replaces both the key and any previous session token.
-/
@[inline] public def withKey
  (service : CacheService) (key : String) (sessionToken? : Option String := none)
: CacheService := .mk {service.impl with key, sessionToken?}

/-- Returns the cache service under a new name. -/
@[inline] public def withName (service : CacheService) (name : CacheServiceName) : CacheService :=
  .mk {service.impl with name? := some name}

/-- Names the cache service if it does not already have one.-/
@[inline] public def withNameD (service : CacheService) (name : CacheServiceName) : CacheService :=
  .mk {service.impl with name? := service.impl.name?.getD name}

/-! ### Artifact Transfer -/

/-- The MIME type of a Lake/Reservoir artifact. -/
public def artifactContentType : String := "application/vnd.reservoir.artifact"

def appendScope (endpoint : String) (scope : String) : String :=
  scope.split '/' |>.fold (init := endpoint) fun s component =>
    uriEncode component.copy (s.push '/')

def s3ArtifactUrl
  (contentHash : Hash) (service : CacheService) (scope : CacheServiceScope)
: String :=
  let endpoint := service.impl.artifactEndpoint
  let endpoint :=
    match scope.impl with
    | .none => endpoint
    | .repo scope => appendScope endpoint scope
    | .str scope => appendScope endpoint scope
  s!"{endpoint}/{contentHash.hex}.art"

public def artifactUrl
  (contentHash : Hash) (service : CacheService) (scope : CacheServiceScope)
: String :=
  if service.isReservoir then
    let endpoint := service.impl.apiEndpoint
    let endpoint :=
      match scope.impl with
      | .none => endpoint
      | .repo scope => appendScope s!"{endpoint}/repositories" scope
      | .str scope => appendScope s!"{endpoint}/packages" scope
    s!"{endpoint}/artifacts/{contentHash.hex}.art"
  else
    service.s3ArtifactUrl contentHash scope

/-! ## Single-Artifact Transfer -/

/-- **For internal use only.** -/
def _root_.Lake.Internal.remoteCaption
  (service : CacheService) (scope : CacheServiceScope)
: String :=
  if scope.isNone then
    if let some name := service.name? then
      s!"{name.toString}: "
    else
      ""
  else
    s!"{scope.toString}: "

public def downloadArtifact
  (descr : ArtifactDescr) (cache : Cache)
  (service : CacheService) (scope : CacheServiceScope) (force := false)
: LoggerIO Unit := do
  let url := service.artifactUrl descr.hash scope
  let path := cache.artifactDir / descr.relPath
  if force then
    removeFileIfExists path
  else if (← path.pathExists) then
    return
  let caption := Internal.remoteCaption service scope
  logInfo s!"{caption}downloading artifact {descr.hash}\
    \n  local path: {path}\
    \n  remote URL: {url}"
  downloadArtifactCore descr.hash url path

/--
Uploads an artifact to the cache service.

With `overwrite := false`, the function does not overwrite an artifact that already exists in the
bucket.
-/
public def uploadArtifact
  (contentHash : Hash) (art : FilePath) (service : CacheService) (scope : CacheServiceScope)
  (overwrite := false)
: LoggerIO Unit := do
  let url := service.s3ArtifactUrl contentHash scope
  let caption := Internal.remoteCaption service scope
  logInfo s!"{caption}uploading artifact {contentHash}\
    \n  local path: {art}\
    \n  remote URL: {url}"
  uploadS3 art artifactContentType url service.impl.key service.impl.sessionToken? overwrite

/-! ## Multi-Artifact Transfer -/

inductive TransferKind
  | get
  | put
  deriving DecidableEq

structure TransferInfo where
  url : String
  hash : Hash
  path : FilePath
  /-- Additional paths for a downloaded artifact. -/
  extraPaths : Array FilePath := #[]

@[inline] def TransferInfo.addPath (self : TransferInfo) (path : FilePath) (extra := true) : TransferInfo :=
  if extra then
    {self with extraPaths := self.extraPaths.push path}
  else
    {self with path, extraPaths := self.extraPaths.push self.path}

structure TransferDict where
  infos : Array TransferInfo
  indices : Std.HashMap Hash Nat

@[inline] def TransferDict.empty : TransferDict :=
  ⟨#[], ∅⟩

@[inline] def TransferDict.push
  (self : TransferDict) (url : String) (hash : Hash) (path : FilePath)
: TransferDict := ⟨self.infos.push {url, hash, path}, self.indices.insert hash self.infos.size⟩

@[inline] def TransferDict.addIfNew
  (self : TransferDict) (url : String) (hash : Hash) (path : FilePath)
: TransferDict := if self.indices.contains hash then self else self.push url hash path

@[inline] def TransferDict.add
  (self : TransferDict) (url : String) (hash : Hash) (path : FilePath) (extra := true)
: TransferDict :=
  if let some j := self.indices.get? hash then
    {self with infos := self.infos.modify j (·.addPath path extra)}
  else
    self.push url hash path

structure TransferConfig where
  kind : TransferKind
  remoteCaption : String
  infos : Array TransferInfo
  key : String := ""
  /-- Whether an upload overwrites an artifact that already exists in the bucket. -/
  overwrite : Bool := true
  sessionToken? : Option String := none
  /-- Whether this is the batch's last attempt, after which failures are not retried. -/
  finalAttempt : Bool := true
  curlArgs : Array String := #[]
  /-- Runs when the download with this index in `infos` is complete and its artifact is in place. -/
  onDownload : Nat → BaseIO Unit := fun _ => pure ()

structure TransferState where
  didError : Bool := false
  numSuccesses : Nat := 0
  /--
  Transfers with a settled outcome: a success or a failure that a retry cannot
  fix. A batch retries its unsettled transfers on its next attempt.
  -/
  settled : Std.HashSet Nat := {}

/--
The number of times a batch transfer is attempted: one initial attempt plus
retries of the transfers that failed in ways a retry may fix (e.g., a dropped
connection or a corrupted download).
-/
def transferAttempts : Nat := 3

/--
Whether a transfer that failed with this HTTP status may succeed if retried.
Covers the response codes `curl --retry` deems transient (408, 429, 500, 502,
503, 504) plus status 0, which `curl` reports when no response arrived (e.g.,
a dropped connection) rather than a server rejection. An unreadable status is
also retried.
-/
def retryableStatus : Except String Nat → Bool
  | .ok 0 | .ok 408 | .ok 429 | .ok 500 | .ok 502 | .ok 503 | .ok 504 => true
  | .ok _ => false
  | .error _ => true

partial def monitorTransfer
  (cfg : TransferConfig) (h hOut : IO.FS.Handle) (s : TransferState)
: LoggerIO TransferState := do
  let line ← h.getLine
  if line.trimAscii.isEmpty then
    return s
  else
    let s ← (·.2) <$> StateT.run (s := s) do
      match Json.parse line >>= fromJson? with
      | .ok (out : JsonObject) =>
        let some (i, info) := getInfo? out
          | logStray s!"{cfg.remoteCaption}\
              unidentifiable transfer completed: {line.trimAscii}"
            return
        if (← get).settled.contains i then
          logWarning s!"{cfg.remoteCaption}\
            duplicate report for a transfer: {line.trimAscii}"
          return
        match out.get? "exitcode" with
        | .ok none
        | .ok (some 0) =>
          match out.get "http_code" with
          | .ok code@200
          | .ok code@201 =>
            handleTransfer i info code out line
          | .ok code =>
            if cfg.kind == .put && !cfg.overwrite && isAlreadyStored code then
              handleAlreadyStored i info code
            else
              handleFailure i info (retryableStatus (.ok code)) (.ok code) out line
          | code? =>
            handleFailure i info (retryableStatus code?) code? out line
        | _ =>
          -- curl failed the transfer itself (e.g., a dropped connection),
          -- whatever the HTTP status; such failures are usually transient
          handleFailure i info true (out.get "http_code") out line
      | .error e =>
        logStray s!"curl produced invalid JSON: {e}; received: {line.trimAscii}"
    monitorTransfer cfg h hOut s
where
  getInfo? out :=
    match out.getAs Nat "urlnum" with
    | .ok i => cfg.infos[i]?.map ((i, ·))
    | _ => none
  /--
  Logs a report tied to no transfer. The transfer it stands for stays
  unsettled, so the batch's next attempt retries it; on the final attempt,
  the report is an error.
  -/
  logStray (msg : String) : StateT TransferState LoggerIO Unit := do
    if cfg.finalAttempt then
      logError msg
      modify ({· with didError := true})
    else
      logWarning msg
  /-- Marks a transfer's outcome as settled and successful. -/
  recordSuccess (i : Nat) : StateT TransferState LoggerIO Unit :=
    modify fun s => {s with
      settled := s.settled.insert i, numSuccesses := s.numSuccesses + 1}
  /--
  Records a failed transfer. A retryable failure on a non-final attempt is a
  warning and leaves the transfer unsettled, so the next attempt retries it.
  Any other failure is an error and settles the transfer.
  -/
  recordFailure (i : Nat) (retryable : Bool) (msg : String) : StateT TransferState LoggerIO Unit := do
    if retryable && !cfg.finalAttempt then
      logWarning msg
    else
      logError msg
      modify fun s => {s with settled := s.settled.insert i, didError := true}
  handleTransfer i info code out line : StateT TransferState LoggerIO Unit := do
    let {url, hash, path, extraPaths} := info
    match cfg.kind with
    | .get =>
      let logDownload :=
        logInfo s!"{cfg.remoteCaption}downloaded artifact {hash}\
          \n  local path: {path}\
          \n  remote URL: {url}"
      let tmpPath := downloadTmpPath path
      match (← IO.FS.readBinFile tmpPath |>.toBaseIO) with
      | .ok contents =>
        logDownload
        let actualHash := Hash.ofByteArray contents
        if actualHash != hash then
          recordFailure i true (artifactHashMismatch tmpPath actualHash)
        else if let .error e ← writeBinFileAtomicIfNew path contents |>.toBaseIO then
          recordFailure i false (artifactWriteFailed path e)
        else
          try IO.FS.removeFile tmpPath catch _ => pure ()
          unless extraPaths.isEmpty do
            -- Note: No intra-cache hard links (breaks permissions/pruning), so we copy
            for extraPath in extraPaths do
              if let .error e ← writeBinFileAtomicIfNew extraPath contents |>.toBaseIO then
                logError (artifactWriteFailed extraPath e)
                modify ({· with didError := true})
          recordSuccess i
          cfg.onDownload i
      | .error (.noFileOrDirectory ..) =>
        handleFailure i info true (.ok code) out line
      | .error e =>
        logDownload
        recordFailure i false (artifactReadFailed tmpPath e)
    | .put =>
      logInfo s!"{cfg.remoteCaption}uploaded artifact {hash}\
        \n  local path: {path}\
        \n  remote URL: {url}"
      recordSuccess i
  handleAlreadyStored i info code : StateT TransferState LoggerIO Unit := do
    logInfo s!"{cfg.remoteCaption}remote artifact {info.hash} already exists; \
      upload skipped (status code: {code})\
      \n  local path: {info.path}\
      \n  remote URL: {info.url}"
    recordSuccess i
  handleFailure i info retryable code? out line : StateT TransferState LoggerIO Unit := do
    let action := match cfg.kind with | .get => "download" | .put => "upload"
    let mut msg := s!"{cfg.remoteCaption}failed to {action} artifact {info.hash}"
    if let .ok code := code? then
      msg := s!"{msg} (status code: {code})"
    if let .ok errMsg := out.getAs String "errormsg" then
      msg := s!"{msg}\n  curl error: {errMsg}"
    msg := s!"{msg}\
      \n  local path: {info.path}\
      \n  remote URL: {info.url}"
    match cfg.kind with
    | .get =>
      let tmpPath := downloadTmpPath info.path
      unless code? matches .ok 404 do -- ignore response bodies on 404s
        if let .ok size := out.getAs Nat "size_download" then
          if size > 0 then
            if let .ok contentType := out.getAs String "content_type" then
              if contentType != artifactContentType then
                if let .ok resp ← IO.FS.readFile tmpPath |>.toBaseIO then
                  msg := s!"{msg}\nunexpected response:\n{resp}"
    | .put =>
      if let .ok size := out.getAs Nat "size_download" then
        if size > 0 then
          if let some resp := String.fromUTF8? (← hOut.read size.toUSize) then
            msg := s!"{msg}\nunexpected response:\n{resp}"
    recordFailure i retryable msg
    logVerbose s!"curl JSON: {line.trimAsciiEnd}"

/-- Performs one attempt of a batch transfer: spawns `curl` and monitors its transfers. -/
def runTransferAttempt
  (cfg : TransferConfig)
: LoggerIO TransferState := IO.FS.withTempFile fun h path => do
  let args ← id do
    match cfg.kind with
    | .get =>
      cfg.infos.forM fun info => do
        let tmpPath := downloadTmpPath info.path
        removeFileIfExists tmpPath
        h.putStrLn s!"url = {info.url.quote}"
        h.putStrLn s!"-o {tmpPath.toString.quote}"
      h.flush
      return #[
        "-Z", "-X", "GET", "-L",
        "-s", "-w", "%{stderr}%{json}\n", "--config", path.toString
      ]
    | .put =>
      cfg.infos.forM fun info => do
        h.putStrLn s!"-T {info.path.toString.quote}"
        h.putStrLn s!"url = {info.url.quote}"
      h.flush
      return #[
        "-Z", "-X", "PUT", "-L",
        "-H", s!"Content-Type: {artifactContentType}"
      ] ++ (if cfg.overwrite then #[] else noOverwriteArgs)
        ++ sigV4Args cfg.key cfg.sessionToken? ++ #[
        "-s", "-w", "%{stderr}%{json}\n", "--config", path.toString
      ]
  let child ← IO.Process.spawn {
    cmd := ← Internal.getCurl, args := args ++ cfg.curlArgs
    stdout := .piped, stderr := .piped
  }
  let s ← try
    monitorTransfer cfg child.stderr child.stdout {}
  catch e =>
    discard child.kill.toBaseIO
    discard child.wait.toBaseIO
    throw e
  let rc ← child.wait
  let stdout ← child.stdout.readToEnd
  unless stdout.isEmpty do
    logWarning s!"{cfg.remoteCaption}curl produced unexpected output:\n{stdout.trimAsciiEnd}"
  if rc != 0 then
    -- Per-transfer failures are reported above; curl's own exit code matters
    -- only when no attempt remains (e.g., curl failed before reporting any)
    let msg := s!"{cfg.remoteCaption}curl exited with code {rc}"
    if cfg.finalAttempt then
      logError msg
      return {s with didError := true}
    logVerbose msg
  return s

def transferArtifacts (cfg : TransferConfig) : LoggerIO Unit := do
  let action := match cfg.kind with | .get => "download" | .put => "upload"
  let mut didError := false
  let mut numSuccesses := 0
  let mut infos := cfg.infos
  for attempt in [1:transferAttempts+1] do
    let finalAttempt := attempt == transferAttempts
    let s ← runTransferAttempt {cfg with infos, finalAttempt}
    didError := didError || s.didError
    numSuccesses := numSuccesses + s.numSuccesses
    let retry := infos.zipIdx.filterMap fun (info, i) =>
      if s.settled.contains i then none else some info
    if retry.isEmpty then
      break
    infos := retry
    unless finalAttempt do
      logWarning s!"{cfg.remoteCaption}\
        retrying {retry.size} failed {action}(s) (attempt {attempt+1} of {transferAttempts})"
      -- Back off before retrying, as `curl --retry` did
      IO.sleep (1000 * attempt).toUInt32
  if numSuccesses < cfg.infos.size then
    logError s!"{cfg.remoteCaption}failed to {action} some artifacts"
    didError := true
  if didError then
    failure

def reservoirArtifactsUrl (service : CacheService) (scope : CacheServiceScope) : String :=
  let endpoint := service.impl.apiEndpoint
  let endpoint :=
    match scope.impl with
    | .none => endpoint
    | .repo scope => appendScope s!"{endpoint}/repositories" scope
    | .str scope => appendScope s!"{endpoint}/packages" scope
  s!"{endpoint}/artifacts"

public def downloadArtifacts
   (descrs : Array ArtifactDescr) (cache : Cache)
   (service : CacheService) (scope : CacheServiceScope) (force := false)
: LoggerIO Unit := do
  if descrs.isEmpty then
    logWarning "no artifacts to download"
    return
  let {infos, ..} ← descrs.foldlM (init := TransferDict.empty) fun s {descr} => do
    let hash := descr.hash
    let url := service.artifactUrl hash scope
    let path := cache.artifactDir / descr.relPath
    if force then
      removeFileIfExists path
      return s.add url hash path
    else if (← path.pathExists) then
      return s.add url hash path (extra := false)
    else
      return s.add url hash path
  let infos ← infos.filterM fun info => do
    if info.extraPaths.isEmpty then
      not <$> info.path.pathExists
    else
      match (← createExtraPaths info.path info.extraPaths |>.toBaseIO) with
      | .ok _ => return false
      | .error (.noFileOrDirectory ..) => return true
      | .error e => error s!"failed to copy artifact: {e}"
  if infos.isEmpty then
    return
  let infos ← id do
    if service.isReservoir then
      -- Artifact cloud storage URLs are fetched in a single request
      -- to avoid hammering the Reservoir web host
      fetchUrls (service.reservoirArtifactsUrl scope) infos
    else return infos
  IO.FS.createDirAll cache.artifactDir
  let remoteCaption := Internal.remoteCaption service scope
  transferArtifacts {remoteCaption, infos, kind := .get}
where
  createExtraPaths path extraPaths := do
    -- Note: No intra-cache hard links (breaks permissions/pruning), so we copy
    let contents ← IO.FS.readBinFile path
    for extraPath in extraPaths do
      IO.FS.writeBinFile extraPath contents
  fetchUrls url infos := IO.FS.withTempFile fun h path => do
    let body := Json.arr <| infos.map (toJson ·.hash)
    h.putStr body.compress
    h.flush
    let args := #[
        "-X", "POST", "-L", "-d", s!"@{path}",
        "--retry", "3", -- intermittent network errors can occur
        "-s", "-w", "%{stderr}%{json}\n",
        "-H", "Content-Type: application/json",
      ]
    let args := Reservoir.lakeHeaders.foldl (· ++ #["-H", ·]) args
    let spawnArgs := {
      cmd := ← Internal.getCurl, args := args.push url
      stdout := .piped, stderr := .piped
    }
    logVerbose (mkCmdLog spawnArgs)
    let {stdout, stderr, exitCode} ← IO.Process.output spawnArgs
    match Json.parse stdout >>= fromJson? with
    | .ok (resp :  ReservoirResp (Array String)) =>
      match resp with
      | .data urls =>
        if h : infos.size = urls.size then
          let s := infos.size.fold (init := infos.toVector) fun i hi s =>
            s.set i {s[i] with url := urls[i]'(h ▸ hi)}
          return s.toArray
        else
          error s!"failed to fetch artifact URLs\
          \n  POST {url}\
          \nIncorrect number of results: expected {infos.size}, got {urls.size}"
      | .error status message =>
        error s!"failed to fetch artifact URLs (status code: {status})\
          \n  POST {url}\
          \nReservoir error: {message}"
    | .error _ =>
      match Json.parse stderr >>= fromJson? with
      | .ok (out : JsonObject) =>
        let mut msg := "failed to fetch artifact URLs"
        if let .ok code := out.getAs Nat "http_code" then
          msg := s!"{msg} (status code: {code})"
        msg := s!"{msg}\n  POST {url}"
        if let .ok errMsg := out.getAs String "errormsg" then
          msg := s!"{msg}\n  Transfer error: {errMsg}"
        unless stdout.isEmpty do
          msg := s!"{msg}\nstdout:\n{stdout.trimAsciiEnd}"
        logError msg
        logVerbose s!"curl JSON:\n{stderr.trimAsciiEnd}"
      | .error e =>
        logError s!"failed to fetch artifact URLs\
          \n  POST {url}
          \nInvalid curl JSON: {e}; received: {stderr.trimAscii}"
        unless stdout.isEmpty do
          logWarning s!"curl produced unexpected output:\n{stdout.trimAsciiEnd}"
      error s!"curl exited with code {exitCode}"

@[deprecated "Deprecated without replacement." (since := "2026-02-27")]
public def downloadOutputArtifacts
  (map : CacheMap) (cache : Cache) (service : CacheService)
  (localScope : String) (remoteScope : CacheServiceScope) (force := false)
: LoggerIO Unit := do
  cache.writeMap localScope map service.name? remoteScope
  let descrs ← map.collectOutputDescrs
  service.downloadArtifacts descrs cache remoteScope force

/--
Uploads artifacts to the cache service in one batch.

With `overwrite := false`, the function does not overwrite any artifact that already exists in the
bucket.
-/
public def uploadArtifacts
  (descrs : Vector ArtifactDescr n) (paths : Vector FilePath n)
  (service : CacheService) (scope : CacheServiceScope) (overwrite := false)
: LoggerIO Unit := do
  if n = 0 then
    logWarning "no artifacts to upload"
    return
  let {infos, ..} ← n.foldM (init := TransferDict.empty) fun i _ s => do
    let hash := descrs[i].hash
    let url := service.artifactUrl hash scope
    return s.addIfNew url hash paths[i]
  let remoteCaption := Internal.remoteCaption service scope
  transferArtifacts {
    remoteCaption, infos, kind := .put, overwrite
    key := service.impl.key, sessionToken? := service.impl.sessionToken?
  }

/-! ### Output Transfer -/

/-- The MIME type of a Lake/Reservoir input-to-output mappings for a Git revision. -/
public def mapContentType : String := "application/vnd.reservoir.outputs+json-lines"

def s3RevisionUrl
  (rev : GitRev) (service : CacheService) (scope : CacheServiceScope)
  (platform := CachePlatform.none) (toolchain := CacheToolchain.none)
: String :=
  let endpoint := service.impl.revisionEndpoint
  let endpoint :=
    match scope.impl with
    | .none => appendBuildScopes endpoint platform toolchain
    | .str s => appendScope endpoint s
    | .repo s => appendBuildScopes (appendScope endpoint s) platform toolchain
  s!"{endpoint}/{rev}.jsonl"
where
  appendBuildScopes url platform toolchain := Id.run do
    let mut url := url
    unless platform.isNone do
      url := uriEncode platform.raw s!"{url}/pt/"
    unless toolchain.isNone do
      url := uriEncode (toolchain2Dir toolchain.raw).toString s!"{url}/tc/"
    return url

public def revisionUrl
  (rev : GitRev) (service : CacheService) (scope : CacheServiceScope)
  (platform := CachePlatform.none) (toolchain := CacheToolchain.none)
: String :=
  if service.isReservoir then Id.run do
    let endpoint := service.impl.apiEndpoint
    let endpoint :=
      match scope.impl with
      | .none => endpoint
      | .str s => appendScope s!"{endpoint}/packages" s
      | .repo s => appendScope s!"{endpoint}/repositories" s
    let mut url := s!"{endpoint}/build-outputs?rev={rev}"
    unless platform.isNone do
      url := uriEncode platform.raw s!"{url}&platform="
    unless toolchain.isNone do
      url := uriEncode toolchain.raw s!"{url}&toolchain="
    return url
  else
    service.s3RevisionUrl rev scope platform toolchain

public def downloadRevisionOutputs?
  (rev : GitRev) (cache : Cache) (service : CacheService)
  (localScope : String) (remoteScope : CacheServiceScope)
  (platform := CachePlatform.none) (toolchain := CacheToolchain.none) (force := false)
: LoggerIO (Option CacheMap) := do
  -- TODO: toolchain-scoped revision paths for system cache?
  let path := cache.revisionPath localScope rev
  if (← path.pathExists) && !force then
    return ← CacheMap.load path platform.isNone
  let url := service.revisionUrl rev remoteScope platform toolchain
  logInfo s!"\
    {localScope}: downloading build outputs for revision {rev}\
    \n  local path: {path}\
    \n  remote URL: {url}"
  let headers := if service.isReservoir then Reservoir.lakeHeaders else {}
  let contents? ← try getUrl? url headers catch e =>
    let caption := Internal.remoteCaption service remoteScope
    logError s!"{caption}output lookup failed"
    throw e
  let some contents := contents?
    | return none
  createParentDirs path
  IO.FS.writeFile path contents
  CacheMap.load path platform.isNone

public def uploadRevisionOutputs
  (rev : GitRev) (outputs : FilePath) (service : CacheService) (scope : CacheServiceScope)
  (platform := CachePlatform.none) (toolchain := CacheToolchain.none)
: LoggerIO Unit := do
  let url := service.s3RevisionUrl rev scope platform toolchain
  let caption := Internal.remoteCaption service scope
  logInfo s!"{caption}uploading build outputs for revision {rev}\
    \n  local path: {outputs}\
    \n  remote URL: {url}"
  uploadS3 outputs mapContentType url service.impl.key service.impl.sessionToken?

end CacheService

/-! ## Cache Diagnostics -/

/-- **For internal use only.** -/
public def Internal.packageHasChanges (pkg : String) : String :=
  s!"{pkg}: package has changes; \
    only artifacts for committed code will be downloaded"

/-- **For internal use only.** -/
public def Internal.packageServiceRequiresScope (pkg : String) (service : CacheServiceName) : String :=
  s!"{pkg}: package's configured download service `{service}` requires a scope; \
  only unscoped services are supported for `downloadCacheService`; \
  ensure the service is configured with `hasPackageScopes = false`"

/-- **For internal use only.** -/
public def Internal.packageNotReservoir (pkg : String) : String :=
  s!"{pkg}: a Reservoir service is configured, \
    but the package is not a Reservoir dependency"

/-- **For internal use only.** -/
public def Internal.noOutputsForRev
  (service : CacheService) (remoteScope : CacheServiceScope) (rev : GitRev)
: String :=
  let remoteCaption := Internal.remoteCaption service remoteScope
  s!"{remoteCaption}outputs not found for revision {rev}"

/-- **For internal use only.** -/
public def Internal.noOutputs
  (service : CacheService) (remoteScope : CacheServiceScope)
  (maxRevs : Nat) (revs : Array GitRev)
: String :=
  let revisions :=
    if maxRevs = 0 || revs.size < maxRevs then
      "for any revision"
    else s!"in {maxRevs} revisions from HEAD"
  let remoteCaption := Internal.remoteCaption service remoteScope
  s!"{remoteCaption}no outputs found {revisions}"

/-! ## On-Demand Artifact Fetcher -/

/-- An on-demand download and the promise of its outcome. -/
structure FetchRequest where
  info : CacheService.TransferInfo
  done : IO.Promise Bool

/--
Downloads the artifacts that the jobs of one build request on demand.

Requests go through a channel to a fixed set of workers. A worker waits for a request, takes the
other queued requests up to `maxBatchSize`, downloads them with one `curl` process, and waits
again. Thus, requests that arrive while all workers are busy share the next batch. A worker holds
a thread only while it downloads.

**For internal use only.**
-/
public structure ArtifactFetcher where
  private mk ::
    private requests : Std.CloseableChannel FetchRequest
    /-- The outcome of each request that is not complete, by artifact path. -/
    private active : IO.Ref (Std.HashMap FilePath (Task Bool))
    private workers : Array (Task Unit) := #[]

namespace ArtifactFetcher

/-- Limits each on-demand artifact transfer, including its single-download retry. -/
public def curlArgs := #["--max-time", "600"]

/-- The number of workers. Each worker runs one `curl` process at a time. -/
def maxWorkers : Nat := 8

/-- The maximum number of downloads in one batch. This is the default of `curl --parallel-max`. -/
def maxBatchSize : Nat := 50

partial def work (self : ArtifactFetcher) (cancelTk? : Option IO.CancelToken) : BaseIO (Task Unit) := do
  BaseIO.bindTask (prio := .dedicated) (← self.requests.recv) fun
    | none => return .pure ()
    | some first => do
      let mut batch := #[first]
      while batch.size < maxBatchSize do
        let some req ← self.requests.tryRecv | break
        batch := batch.push req
      let resolve (req : FetchRequest) (ok : Bool) : BaseIO Unit := do
        unless (← req.done.isResolved) do
          self.active.modify (·.erase req.info.path)
          req.done.resolve ok
      let cfg : CacheService.TransferConfig := {
        kind := .get, remoteCaption := "", infos := batch.map (·.info)
        -- A download that fails is left to the requester, which reports the error
        finalAttempt := false, curlArgs := ArtifactFetcher.curlArgs
        onDownload i := if let some req := batch[i]? then resolve req true else pure ()
      }
      unless ← cancelTk?.elim (pure false) IO.CancelToken.isSet do
        discard <| (CacheService.runTransferAttempt cfg).run?'
      batch.forM (resolve · false)
      self.work cancelTk?

/-- Starts the download workers when the runtime can run them. -/
public def new? (cancelTk? : Option IO.CancelToken := none) : BaseIO (Option ArtifactFetcher) := do
  unless ← IO.hasTaskManager do return none
  let self : ArtifactFetcher := {
    requests := ← Std.CloseableChannel.new
    active := ← IO.mkRef {}
  }
  let workers ← (Array.range maxWorkers).mapM fun _ => self.work cancelTk?
  return some {self with workers}

/--
Requests the download of an artifact to `path`. The task returns whether the artifact is in place.
A request for a path with a download in progress shares its outcome.
-/
public def fetch
  (self : ArtifactFetcher) (hash : Hash) (url : String) (path : FilePath)
: BaseIO (Task Bool) := do
  let done ← IO.Promise.new
  let (task, isNew) ← self.active.modifyGet fun active =>
    if let some task := active[path]? then
      ((task, false), active)
    else
      let task := done.resultD false
      ((task, true), active.insert path task)
  if isNew then
    unless (← self.requests.trySend {info := {url, hash, path}, done}) do
      -- The fetcher is closed
      self.active.modify (·.erase path)
      done.resolve false
  return task

/-- Drains accepted requests and waits for the workers to exit. -/
public def close (self : ArtifactFetcher) : BaseIO Unit := do
  discard self.requests.close.toBaseIO
  self.workers.forM IO.wait

end ArtifactFetcher
