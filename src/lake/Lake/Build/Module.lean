/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Mac Malone, Siddharth Bhat
-/
module

prelude
public import Lake.Config.FacetConfig
public import Lake.Build.Job.Monad
public import Lake.Build.Infos
import Lean.Elab.ParseImportsFast
import Lake.Util.Proc
import Lake.Build.Job.Register
import Lake.Build.Common
import Lake.Build.Target
import Init.Omega

/-! # Module Build Definitions -/

open System Lean

namespace Lake

/--
Whether the module's code generation is deferred to a separate `leanir` step (the `irArts` facet)
rather than performed by `lean` during elaboration.

It is opt-in via `compiler.postponeCompile` and only meaningful under the module system.
-/
@[inline] def ModulePreSetup.postponeCompile (self : ModulePreSetup) : Bool :=
  Compiler.compiler.postponeCompile.get self.leanOptions.toOptions

/--
Whether elaborating a module with these options needs at most the `.ir.sig` of its plain imports
rather than their full IR: it is a `module` that is not elaborated at the `.server` level
(`Elab.inServer`), where every import's IR is loaded.

Such an importer uses the `exportInfo` of a plain import if it postpones its own code generation, as
it then needs no IR and must not wait on the import's `irArts`, and the `irSigExportInfo` otherwise.
-/
def elabOnlyImports (isModule : Bool) (opts : LeanOptions) : Bool :=
  isModule && !opts.toOptions.getBool `Elab.inServer

/-- `elabOnlyImports` for the module being set up. -/
@[inline] def ModulePreSetup.elabOnly (self : ModulePreSetup) : Bool :=
  elabOnlyImports self.isModule self.leanOptions

/-! ## Facet Builds
Build function definitions for a module's builtin facets.
-/

/-- Parse the header of a Lean file from its source. -/
def Module.recFetchInput (mod : Module) : FetchM (Job ModuleInput) := Job.async do
  let path := mod.leanFile
  -- Modification must be read before the file. Otherwise, a modifcation between the file read
  -- and the modification time read would not be caught by the check in `buildLean`.
  let mtime ← getMTime path
  let contents ← IO.FS.readFile path
  let trace := {caption := path.toString, mtime, hash := .ofText contents}
  setTrace trace
  let header ← Lean.parseImports' contents path.toString
  let imports ← header.imports.mapM fun imp => do
    return ⟨imp, (← findModule? imp.module)⟩
  return {path, header, imports, trace}

/-- The `ModuleFacetConfig` for the builtin `inputFacet`. -/
public def Module.inputFacetConfig : ModuleFacetConfig inputFacet :=
  mkFacetJobConfig recFetchInput (buildable := false)

/-- The `ModuleFacetConfig` for the builtin `leanFacet`. -/
public def Module.leanFacetConfig : ModuleFacetConfig leanFacet :=
  mkFacetJobConfig fun mod =>
    return (← mod.input.fetch).map (sync := true) (·.path)

/-- The `ModuleFacetConfig` for the builtin `headerFacet`. -/
public def Module.headerFacetConfig : ModuleFacetConfig headerFacet :=
   mkFacetJobConfig (buildable := false) fun mod =>
    return (← mod.input.fetch).map (sync := true) (·.header)

/-- Compute an `Array` of a module's direct local imports from its header. -/
def Module.recParseImports (mod : Module) : FetchM (Job (Array Module)) := do
  (← mod.input.fetch).mapM (sync := true) fun input => do
    let mods := input.imports.foldl (init := OrdModuleSet.empty) fun set imp =>
      match imp.module? with | some mod => set.insert mod | none => set
    return mods.toArray

/-- The `ModuleFacetConfig` for the builtin `importsFacet`. -/
public def Module.importsFacetConfig : ModuleFacetConfig importsFacet :=
  mkFacetJobConfig recParseImports (buildable := false)

structure ModuleImportData where
  module : Module
  transImports : Job (Array Module)
  includeSelf : Bool

@[inline] def collectImportsAux
  (fileName : String) (imports : Array Module)
  (f : Module → FetchM (Bool × Job (Array Module)))
: FetchM (Job (Array Module)) := do
  let imps ← imports.mapM fun imp => do
    let (includeSelf, transImports) ← f imp
    return {module := imp, transImports, includeSelf : ModuleImportData}
  let task : JobTask OrdModuleSet := imps.foldl (init := .pure (.ok .empty {})) fun r imp =>
    r.bind (sync := true) fun r =>
    imp.transImports.task.map (sync := true) fun
    | .ok transImps _ =>
      match r with
      | .ok impSet s =>
        let impSet := impSet.appendArray transImps
        let impSet := if imp.includeSelf then impSet.insert imp.module else impSet
        .ok impSet s
      | .error e s => .error e s
    | .error _ _ =>
      let entry := LogEntry.error s!"{fileName}: bad import '{imp.module.name}'"
      match r with
      | .ok _ s => .error 0 (s.logEntry entry)
      | .error e s => .error e (s.logEntry entry)
  return Job.ofTask <| task.map (sync := true) fun
    | .ok impSet s => .ok impSet.toArray s
    | .error e s => .error e s

def computeTransImportsAux
  (fileName : String) (imports : Array Module)
: FetchM (Job (Array Module)) := do
  collectImportsAux fileName imports fun imp =>
    (true, ·) <$> imp.transImports.fetch

/-- Recursively compute a module's transitive imports. -/
def Module.recComputeTransImports (mod : Module) : FetchM (Job (Array Module)) := ensureJob do
  inline <| computeTransImportsAux mod.relLeanFile.toString (← (← mod.imports.fetch).await)

/-- The `ModuleFacetConfig` for the builtin `transImportsFacet`. -/
public def Module.transImportsFacetConfig : ModuleFacetConfig transImportsFacet :=
  mkFacetJobConfig recComputeTransImports (buildable := false)

def computePrecompileImportsAux
  (fileName : String) (imports : Array Module)
: FetchM (Job (Array Module)) := do
  let root? := (← getBuildConfig).precompileModule?
  collectImportsAux fileName imports fun imp =>
    (imp.lib.shouldPrecompile || root? == some imp.name, ·) <$> imp.precompileImports.fetch

/-- Recursively compute a module's precompiled imports. -/
def Module.recComputePrecompileImports (mod : Module) : FetchM (Job (Array Module)) := ensureJob do
  inline <| computePrecompileImportsAux mod.relLeanFile.toString (← (← mod.imports.fetch).await)

/-- The `ModuleFacetConfig` for the builtin `precompileImportsFacet`. -/
public def Module.precompileImportsFacetConfig : ModuleFacetConfig precompileImportsFacet :=
  mkFacetJobConfig recComputePrecompileImports (buildable := false)

/--
Computes the transitive dynamic libraries of a module's imports.
Modules from the same library are loaded individually, while modules
from other libraries are loaded as part of the whole library.
-/
def Module.fetchImportLibs
  (self : Module) (imps : Array Module)
  (precompileModules : Bool) (precompileImports : Bool)
: FetchM (Array (Job Dynlib)) := do
  let root? := (← getBuildConfig).precompileModule?
  let (_, jobs) ← imps.foldlM (init := (({} : NameSet), #[])) fun (libs, jobs) imp => do
    if root? == some imp.name && !precompileImports && !imp.lib.shouldPrecompile then
      return (libs, jobs.push (← imp.bundle.fetch))
    else if libs.contains imp.lib.name then
      return (libs, jobs)
    else if self.lib.name = imp.lib.name then
      -- The library as a whole cannot be loaded here, as it includes the module itself.
      if precompileModules then
        let job ← imp.dynlib.fetch
        return (libs, jobs.push job)
      else
        return (libs, jobs)
    else if precompileImports || imp.lib.shouldPrecompile then
      let jobs ← jobs.push <$> imp.lib.shared.fetch
      return (libs.insert imp.lib.name, jobs)
    else
      return (libs, jobs)
  return jobs

/--
Fetches the library dynlibs of a list of non-local imports.
Modules are loaded as part of their whole library.
-/
def fetchImportLibs
  (mods : Array Module) : FetchM (Job (Array Dynlib))
:= do
  let root? := (← getBuildConfig).precompileModule?
  let (_, jobs) ← mods.foldlM (init := (({} : NameSet), #[])) fun (libs, jobs) imp => do
    if root? == some imp.name && !imp.lib.shouldPrecompile then
      return (libs, jobs.push (← imp.bundle.fetch))
    else if libs.contains imp.lib.name then
      return (libs, jobs)
    else if imp.lib.shouldPrecompile then
      let jobs ← jobs.push <$> imp.lib.shared.fetch
      return (libs.insert imp.lib.name, jobs)
    else
      return (libs, jobs)
  return Job.collectArray jobs "import dynlibs"

/--
Topologically sorts the library dependency tree by name.
Libraries come *after* their dependencies.
-/
partial def mkLoadOrder (libs : Array Dynlib) : FetchM (Array Dynlib) := do
  let r := libs.foldlM (m := Except (Cycle String)) (init := ({}, #[])) fun (v, o) lib =>
    go lib [] v o
  match r with
  | .ok (_, order) => pure order
  | .error cycle => error s!"library dependency cycle:\n{formatCycle cycle}"
where
  go lib (ps : List String) (v : Std.TreeSet String compare) (o : Array Dynlib) := do
    if v.contains lib.name then
      return (v, o)
    if ps.contains lib.name then
      throw (lib.name :: ps)
    let ps := lib.name :: ps
    let v := v.insert lib.name
    let step := fun (v, o) lib =>
      go lib ps v o
    let (v, o) ← lib.deps.foldlM step (v, o)
    let (v, o) ← lib.runtimeOnlyDeps.foldlM step (v, o)
    let o := o.push lib
    return (v, o)

structure ModuleDeps where
  dynlibs : Array Dynlib := #[]
  plugins : Array Dynlib := #[]
  deriving Inhabited, Repr

def computeModuleDeps
  (impLibs : Array Dynlib) (externLibs : Array Dynlib)
  (dynlibs : Array Dynlib) (plugins : Array Dynlib)
: FetchM ModuleDeps := do
  /-
  Requirements:
  * Lean wants the external library symbols before module symbols.
  * Unix requires the file extension of the dynlib.
  * For some reason, building from the Lean server requires full paths.
    Everything else loads fine with just the augmented library path.
  * Linux needs the augmented path to resolve nested dependencies in dynlibs.
  -/
  let impLibs ← mkLoadOrder impLibs
  let mut dynlibs := externLibs ++ dynlibs
  let mut plugins := plugins
  for impLib in impLibs do
    if impLib.plugin then
      plugins := plugins.push impLib
    else
      dynlibs := dynlibs.push impLib
  /-
  On Linux, dynlibs that use Lake symbols are linked against `libLake_shared.so` (`--as-needed`).
  The runtime linker is not able to find `lib/lean/libLake_shared.so` on disk
  because we do not set `LD_LIBRARY_PATH`,
  and the `DT_RUNPATH` entry on `bin/lean` pointing to `lib/lean`
  is ignored when resolving transitive dependencies.
  So we load `libLake_shared.so` eagerly *in case it might be needed*
  (we don't know whether it is needed because an imported `Lake.*` module
  will not be present in `Module.transImports`).
  TODO: load as dynlib instead of as plugin,
  see https://github.com/leanprover/lean4/pull/14326

  MacOS *can* resolve the dylib but needs a plugin to run initializers,
  see https://github.com/leanprover/lean4/issues/7388
  TODO: remove macOS case once initializers are compiled correctly,
  see https://github.com/leanprover/lean4/issues/14359
  -/
  if (Platform.isLinux || Platform.isOSX) && !(plugins.isEmpty && dynlibs.isEmpty) then
    plugins := plugins.insertIdx 0 (← getLakeInstall).sharedDynlib
  return {dynlibs, plugins}

structure TransImportEntry where
  mod : Module
  /--
  Whether to include all module artifacts and treat every direct import of the module as reachable.
  -/
  importAll : Bool
  /-- Whether this module has been transitively imported by a `meta import`. -/
  needsMeta : Bool

/-- Returns a snapshot of the Lake build store. -/
@[inline] def getBuildStore : FetchM BuildStore :=
  .ofFn fun _ _ _ store _ log => return .ok (← store.get) log

/--
Returns the the target job from the build store snapshot `self` if present.
Otherwise, fetches it through the main build store.
-/
@[inline] def BuildStore.fetch
  (self : BuildStore) (info : BuildInfo) [FamilyOut BuildData info.key α]
: FetchM (Job α) := do
  if let some job := self.get? info.key then
    return cast (by simp) job
  else info.fetch

/--
Returns the level at which Lean loads the imports of a file, as chosen by
`Lean.Elab.processHeaderCore`.
-/
def importLevel (isModule inServer : Bool) : OLeanLevel :=
  if isModule then
    if inServer then .server else .exported
  else
    .private

/--
Computes the artifacts of the transitive imports that Lean loads at `level` when elaborating a
module with the given direct imports.

Lean loads the IR of every transitive import at every level above `.exported`. The result then also
covers modules that are reachable only through private imports. The language server needs this
because it loads IR from private imports.
-/
partial def fetchTransImportArts
  (directImports : Array ModuleImport) (directArts : NameMap ImportArtifacts) (level : OLeanLevel)
  (elabOnly := false) (withIRSig := false)
: FetchM (NameMap ImportArtifacts) := do
  let snap ← getBuildStore
  let q ← directImports.foldrM (init := #[]) fun imp q => do
    let some mod := imp.module? | return q
    let input ← (← snap.fetch mod.input).await
    let importAll := strictOr (level == .private) imp.importAll
    return enqueue importAll imp.isMeta input q
  walk snap directArts {} {} q
where
  walk (snap : BuildStore)  s (allVisited metaVisited : NameSet) (q : Array TransImportEntry) := do
    if h : 0 < q.size then
      let {mod, importAll, needsMeta} := q.back
      let q := q.pop
      /-
      A module system `import` may need to be promoted to a
      wider import (`meta import`, `import all`) on another branch.

      Track the two import dimensions separately: `allVisited` = raised to `.private` by
      `import all`; `metaVisited` = made meta-reachable by a `meta import`. An `import all` visit
      must not mark a module meta-visited, otherwise a later `meta` visit is skipped and the
      module's children never inherit the meta requirement.
      -/
      let doAll := importAll && !allVisited.contains mod.name
      let doMeta := needsMeta && !metaVisited.contains mod.name
      let existing? := s.find? mod.name
      -- Re-process an existing entry only to widen a module-system entry (`.server` present) with a
      -- newly-required dimension. Otherwise, leave it untouched (nothing new, or a non-module entry).
      let input ← (← snap.fetch mod.input).await
      if existing?.isSome then
        unless input.header.isModule && (doAll || doMeta) do
          return ← walk snap s allVisited metaVisited q
      let allVisited := if importAll then allVisited.insert mod.name else allVisited
      let metaVisited := if needsMeta then metaVisited.insert mod.name else metaVisited
      -- Widest level seen so far, never below an existing entry's (no demotion).
      let wantAll := allVisited.contains mod.name || existing?.any (·.oleanPrivate?.isSome)
      let arts ←
        if elabOnly && !wantAll && !metaVisited.contains mod.name then
          let job ← if withIRSig then snap.fetch mod.irSigExportInfo else snap.fetch mod.exportInfo
          pure (← job.await).arts
        else
          let info ← (← snap.fetch mod.metaExportInfo).await
          pure (if wantAll then info.allArts else info.arts)
      let s := s.insert mod.name arts
      -- `import all`/`meta import` are transitive. Propagate both flags to children.
      let q := enqueue importAll needsMeta input q
      walk snap s allVisited metaVisited q
    else
      return s
  enqueue importAll needsMeta input q :=
    input.imports.foldr (init := q) fun imp q =>
      if let some mod := imp.module? then
        let reachable := importAll || imp.isExported
        let importAll := level == .private || (importAll && imp.importAll)
        let needsMeta := needsMeta || (reachable && imp.isMeta)
        if reachable || needsMeta || level > .exported then
          q.push {mod, importAll, needsMeta}
        else q
      else q

def ModuleImportInfo.nil (modName : Name) : ModuleImportInfo where
  directArts := {}
  trace := .nil s!"imports"
  transTrace := .nil s!"{modName} transitive imports (public)"
  metaTransTrace := .nil s!"{modName} transitive imports (meta)"
  allTransTrace := .nil s!"{modName} transitive imports (all)"
  legacyTransTrace := .nil s!"{modName} transitive imports (legacy)"
  irSigTrace := .nil s!"imports (leanir)"
  irSigTransTrace := .nil s!"{modName} transitive imports (leanir)"

def ModuleMetaExportInfo.disambiguationHash
  (self : ModuleMetaExportInfo) (nonModule : Bool) (imp : Import)
: Hash :=
  if nonModule then
    self.legacyTransTrace.hash.mix self.allArtsTrace.hash
  else if imp.importAll then
    self.allTransTrace.hash.mix self.allArtsTrace.hash
  else if imp.isMeta then
    self.metaTransTrace.hash.mix self.metaArtsTrace.hash
  else
    self.transTrace.hash.mix self.artsTrace.hash

def ModuleImportInfo.addImport
  (info : ModuleImportInfo) (nonModule : Bool)
  (imp : Import) (expInfo : ModuleMetaExportInfo)
: ModuleImportInfo :=
  let info :=
    if nonModule then
      {info with
        directArts := info.directArts.insert imp.module expInfo.allArts
        trace := info.trace.mix expInfo.legacyTransTrace |>.mix expInfo.allArtsTrace.withoutInputs
      }
    else if imp.importAll then
      {info with
        directArts := info.directArts.insert imp.module expInfo.allArts
        trace := info.trace.mix expInfo.allTransTrace |>.mix expInfo.allArtsTrace.withoutInputs
      }
    else
      let info :=
        if !info.directArts.contains imp.module  then -- do not demote `import all`
          {info with directArts := info.directArts.insert imp.module expInfo.arts}
        else
          info
      {info with trace :=
        if imp.isMeta then
          info.trace.mix expInfo.metaTransTrace |>.mix expInfo.metaArtsTrace.withoutInputs
        else
          info.trace.mix expInfo.transTrace |>.mix expInfo.artsTrace.withoutInputs
      }
  let info := {info with
    legacyTransTrace := info.legacyTransTrace
    |>.mix expInfo.legacyTransTrace
    |>.mix expInfo.allArtsTrace.withoutInputs
    |>.withoutInputs
  }
  let info := {info with
    allTransTrace :=
      if imp.importAll then
        info.allTransTrace
        |>.mix expInfo.allTransTrace
        |>.mix expInfo.allArtsTrace.withoutInputs
        |>.withoutInputs
      else if imp.isMeta then
        info.allTransTrace
        |>.mix expInfo.metaTransTrace
        |>.mix expInfo.metaArtsTrace.withoutInputs
        |>.withoutInputs
      else
        info.allTransTrace
        |>.mix expInfo.transTrace
        |>.mix expInfo.artsTrace.withoutInputs
        |>.withoutInputs
  }
  let info := {info with
    metaTransTrace := info.metaTransTrace
    |>.mix expInfo.metaTransTrace
    |>.mix expInfo.metaArtsTrace.withoutInputs
    |>.withoutInputs
  }
  let info := {info with
    irSigTrace :=
      if nonModule || imp.importAll then
        info.irSigTrace
        |>.mix expInfo.allTransTrace
        |>.mix expInfo.allArtsTrace.withoutInputs
      else
        info.irSigTrace
        |>.mix expInfo.irSigTransTrace
        |>.mix expInfo.irSigArtsTrace.withoutInputs
  }
  if imp.isExported then
    {info with
      transTrace :=
        if imp.isMeta then
          info.transTrace
          |>.mix expInfo.metaTransTrace
          |>.mix expInfo.metaArtsTrace.withoutInputs
          |>.withoutInputs
        else
          info.transTrace
          |>.mix expInfo.transTrace
          |>.mix expInfo.artsTrace.withoutInputs
          |>.withoutInputs
      irSigTransTrace := info.irSigTransTrace
      |>.mix expInfo.irSigTransTrace
      |>.mix expInfo.irSigArtsTrace.withoutInputs
      |>.withoutInputs
    }
  else
    info

def Package.discriminant (self : Package) :=
  if self.version == {} then
    self.prettyName
  else
    s!"{self.prettyName}@{self.version}"

/--
Adds a plain `import` whose IR is not needed.
Only `directArts`, `trace`, and `transTrace` are maintained, as in `addImport`.
-/
def ModuleImportInfo.addElabImport
  (info : ModuleImportInfo) (imp : Import) (expInfo : ModuleExportInfo)
: ModuleImportInfo :=
  let info :=
    if !info.directArts.contains imp.module then -- do not demote `import all`
      {info with directArts := info.directArts.insert imp.module expInfo.arts}
    else
      info
  let info := {info with
    trace := info.trace.mix expInfo.transTrace |>.mix expInfo.artsTrace.withoutInputs
  }
  if imp.isExported then
    {info with
      transTrace := info.transTrace
      |>.mix expInfo.transTrace
      |>.mix expInfo.artsTrace.withoutInputs
      |>.withoutInputs
    }
  else
    info

set_option linter.unusedVariables.funArgs false in
/--
Computes the import information of a module from its header.

With `elabOnly`, plain imports use `exportInfo`, or `irSigExportInfo` with `withIRSig`; see
`elabOnlyImports`.
-/
def fetchImportInfo
  (fileName : String) (pkgName modName : Name) (header : ModuleHeader)
  (allowNonModules : Bool := false) (elabOnly := false) (withIRSig := false)
: FetchM (Job ModuleImportInfo) := do
  let nonModule := !header.isModule
  let info := ModuleImportInfo.nil modName
  let impArtsJob : Job ModuleImportInfo := .pure info
  header.imports.foldlM (init := impArtsJob) fun s imp => do
    if modName = imp.module then
      logError s!"{fileName}: module imports itself"
      return .error
    let mods ← findModules imp.module
    if nonModule && !allowNonModules then
      if let some mod := mods.find? (·.requiresModuleSystem) then
        if pkgName == mod.pkg.keyName then
          logWarning s!"{fileName}: missing `module` header as required \
            by the `requiresModuleSystem` option"
        else
          logWarning s!"{fileName}: imports `{imp.module}` from package \
            `{mod.pkg.prettyName}`, which is designed for use with the module \
            system; consider adding `module` to the start of this file"
    let n := mods.size
    if h : n = 0 then
      return s
    else if n = 1 then -- common fast path
      let mod := mods[0]
      -- Remark: We've decided to disable this check for now
      -- if imp.importAll && !mod.allowImportAll && pkgName != mod.pkg.keyName then
      --   logError s!"{fileName}: cannot `import all` \
      --     the module `{imp.module}` from the package `{mod.pkg.discriminant}`"
      --   return .error
      -- the same module may also be imported as `meta` or `all`, which does need its IR
      let needsIR := header.imports.any fun i => i.module == imp.module && (i.isMeta || i.importAll)
      if elabOnly && !nonModule && !needsIR then
        let importJob ← if withIRSig then mod.irSigExportInfo.fetch else mod.exportInfo.fetch
        return s.zipWith (sync := true) (·.addElabImport imp ·) importJob
      let importJob ← mod.metaExportInfo.fetch
      return s.zipWith (sync := true) (·.addImport nonModule imp ·) importJob
    else
      -- Remark: We've decided to disable this check for now
      -- let isImportable (mod) :=
      --   mod.allowImportAll || pkgName == mod.pkg.keyName
      -- let allImportable :=
      --   if imp.importAll then
      --     mods.all isImportable
      --   else true
      -- unless allImportable do
      --   let msg := s!"{fileName}: cannot `import all` the module `{imp.module}` \
      --     from the following packages:"
      --   let msg := mods.foldl (init := msg) fun msg mod =>
      --     if isImportable mod then
      --       msg
      --     else
      --       s!"{msg}\n  {mod.pkg.discriminant}"
      --   logError msg
      --   return .error
      let mods : Vector Module n := .mk mods rfl
      let expInfosJob ← Job.collectVector <$> mods.mapM (·.metaExportInfo.fetch)
      s.bindM (sync := true) fun impInfo => do
      expInfosJob.mapM (sync := true) fun expInfos => do
        let expInfo := expInfos[0]
        let impHash := expInfo.disambiguationHash nonModule imp
        let allEquiv := expInfos.toArray.all (start := 1) fun expInfo =>
          impHash == expInfo.disambiguationHash nonModule imp
        unless allEquiv do
          let msg := s!"{fileName}: could not disambiguate the module `{imp.module}`; \
            multiple packages provide distinct definitions:"
          let msg := n.fold (init := msg) fun i h s =>
            let hash := expInfos[i].disambiguationHash nonModule imp
            s!"{s}\n  {mods[i].pkg.discriminant} (hash: {hash})"
          error msg
        return impInfo.addImport nonModule imp expInfo

/-- The `ModuleFacetConfig` for the builtin `importInfoFacet`. -/
public def Module.importInfoFacetConfig : ModuleFacetConfig importInfoFacet :=
  mkFacetJobConfig fun mod => ensureJob do
    let header ← (← mod.header.fetch).await
    fetchImportInfo mod.relLeanFile.toString mod.pkg.keyName mod.name header
      (allowNonModules := mod.allowNonModules)

/-- The `ModuleFacetConfig` for the builtin `elabImportInfoFacet`. -/
public def Module.elabImportInfoFacetConfig : ModuleFacetConfig elabImportInfoFacet :=
  mkFacetJobConfig fun mod => do
    let header ← (← mod.header.fetch).await
    let extra := (← getLeanOptOverrides).find? mod.pkg.baseName |>.getD {}
    -- A module that postpones its code generation does not need the IR of its plain imports for
    -- elaboration, so it must not wait on their `irArts`.
    let opts := mod.leanOptions ++ extra
    if elabOnlyImports header.isModule opts then
      let postpones := Compiler.compiler.postponeCompile.get opts.toOptions
      fetchImportInfo mod.relLeanFile.toString mod.pkg.keyName mod.name header
        (allowNonModules := mod.allowNonModules) (elabOnly := true) (withIRSig := !postpones)
    else
      mod.importInfo.fetch

def noServerOLeanError :=
  "No server olean generated. Ensure the module system is enabled."

def noPrivateOLeanError :=
  "No private olean generated. Ensure the module system is enabled."

def noIRError :=
  "No `.ir` generated. Ensure the module system is enabled."

def noIRSigError :=
  "No `.ir.sig` generated. Ensure the module system is enabled."

def noCError :=
  "No `.c` generated. This may be a bug in Lean or Lake."

/-- Computes the import artifacts and transitive import trace of a module's imports. -/
def Module.computeExportInfo (mod : Module) : FetchM (Job ModuleExportInfo) := do
  (← mod.elabArts.fetch).mapM (sync := true) fun arts => do
    let input ← (← mod.input.fetch).await
    -- Already complete because `elabArts` waits on it, which also reports its log
    let importInfo ← (← mod.elabImportInfo.fetch).awaitNoLog
    let artsTrace := BuildTrace.nil s!"{mod.name}:importArts"
    return {
      srcTrace := input.trace
      arts := ⟨#[#[arts.olean.path]]⟩
      artsTrace := artsTrace.mix arts.olean.trace
      transTrace := importInfo.transTrace
    }

/-- The `ModuleFacetConfig` for the builtin `exportInfoFacet`. -/
public def Module.exportInfoFacetConfig : ModuleFacetConfig exportInfoFacet :=
  mkFacetJobConfig computeExportInfo (buildable := false)

/-- Like `computeExportInfo`, but includes the `.ir.sig` if code generation is postponed. -/
def Module.computeIRSigExportInfo (mod : Module) : FetchM (Job ModuleExportInfo) := do
  if !mod.postponeCompile then
    return ← mod.exportInfo.fetch
  let irJob ← mod.irArts.fetch
  let expInfoJob ← mod.exportInfo.fetch
  irJob.bindM (sync := true) fun arts =>
  expInfoJob.mapM (sync := true) fun info => do
    let some irSig := arts.irSig?
      | return info
    return {info with
      arts := .ofArrays #[#[arts.olean.path], #[irSig.path]]
      artsTrace := info.artsTrace.mix irSig.trace
    }

/-- The `ModuleFacetConfig` for the builtin `irSigExportInfoFacet`. -/
public def Module.irSigExportInfoFacetConfig : ModuleFacetConfig irSigExportInfoFacet :=
  mkFacetJobConfig computeIRSigExportInfo (buildable := false)

/-- Like `computeExportInfo`, but includes IR produced by a postponed code generation. -/
def Module.computeMetaExportInfo (mod : Module) : FetchM (Job ModuleMetaExportInfo) := do
  let irJob ← mod.irArts.fetch
  let expInfoJob ← mod.exportInfo.fetch
  irJob.bindM (sync := true) fun arts =>
  expInfoJob.mapM (sync := true) fun info => do
    -- Already complete because `irArts` waits on it
    let importInfo ← (← mod.importInfo.fetch).awaitNoLog
    let metaArtsTrace := BuildTrace.nil s!"{mod.name}:importArts (meta)"
    let irSigArtsTrace := BuildTrace.nil s!"{mod.name}:importArts (leanir)"
    let allArtsTrace := BuildTrace.nil s!"{mod.name}:importAllArts"
    if arts.isModule then
      let some oleanServer := arts.oleanServer?
        | error noServerOLeanError
      let some oleanPrivate := arts.oleanPrivate?
        | error noPrivateOLeanError
      let some irSig := arts.irSig?
        | error noIRSigError
      let some ir := arts.ir?
        | error noIRError
      return {info with
        -- NOTE: always includes `.server` and full `.ir` as this data is used by the server and we
        -- do not distinguish between it and cmdline build here (TODO: this is too dangerous!)
        arts := .ofArrays #[#[arts.olean.path, oleanServer.path], #[irSig.path, ir.path]]
        metaArtsTrace := metaArtsTrace.mix arts.olean.trace |>.mix irSig.trace |>.mix ir.trace
        irSigArtsTrace := irSigArtsTrace.mix arts.olean.trace |>.mix irSig.trace
        allArts := .ofArrays #[#[arts.olean.path, oleanServer.path, oleanPrivate.path], #[irSig.path, ir.path]]
        allArtsTrace := allArtsTrace.mix
          arts.olean.trace |>.mix oleanServer.trace |>.mix oleanPrivate.trace
          |>.mix irSig.trace |>.mix ir.trace
        transTrace := importInfo.transTrace
        metaTransTrace := importInfo.metaTransTrace
        allTransTrace := importInfo.allTransTrace
        legacyTransTrace := importInfo.legacyTransTrace
        irSigTransTrace := importInfo.irSigTransTrace
      }
    else
      return {info with
        metaArtsTrace := metaArtsTrace.mix arts.olean.trace
        irSigArtsTrace := irSigArtsTrace.mix arts.olean.trace
        allArts := ⟨#[#[arts.olean.path]]⟩
        allArtsTrace:= allArtsTrace.mix arts.olean.trace
        transTrace := importInfo.transTrace
        metaTransTrace := importInfo.metaTransTrace
        allTransTrace := importInfo.allTransTrace
        legacyTransTrace := importInfo.legacyTransTrace
        irSigTransTrace := importInfo.irSigTransTrace
      }

/-- The `ModuleFacetConfig` for the builtin `metaExportInfoFacet`. -/
public def Module.metaExportInfoFacetConfig : ModuleFacetConfig metaExportInfoFacet :=
  mkFacetJobConfig computeMetaExportInfo (buildable := false)

/-- The `ModuleFacetConfig` for the builtin `importArtsFacet`. -/
public def Module.importArtsFacetConfig : ModuleFacetConfig importArtsFacet :=
  mkFacetJobConfig fun mod =>
    return (← mod.exportInfo.fetch).mapOk (sync := true) fun i s =>
      .ok i.arts {s with trace := i.artsTrace}

/-- The `ModuleFacetConfig` for the builtin `importAllArtsFacet`. -/
public def Module.importAllArtsFacetConfig : ModuleFacetConfig importAllArtsFacet :=
  mkFacetJobConfig fun mod =>
    return (← mod.metaExportInfo.fetch).mapOk (sync := true) fun i s =>
      .ok i.allArts {s with trace := i.allArtsTrace}

/--
Recursively build a module's dependencies, including:
* Transitive local imports
* Shared libraries (e.g., `extern_lib` targets or precompiled modules)
* `extraDepTargets` of its library
-/
def Module.recFetchPreSetup (mod : Module) : FetchM (Job ModulePreSetup) := ensureJob do
  /-
  Remark: Await extra target dependencies (e.g., cloud releases, `needs`) before any
  other module processing. This both enables the dependencies to effect these elements
  and prevents them from racing with the processing here ([1]).

  An `await` is used here rather than `bindM` because keeping import graph processing on
  a single thread is simpler and the build would need to block on this regardless.

  [1]: https://github.com/leanprover/lean4/issues/13598
  -/
  let extraDepJob ← mod.lib.extraDep.fetch
  discard extraDepJob.await

  let inputJob ← mod.input.fetch
  /-
  Remark: We must build direct imports before we fetch the transitive
  precompiled imports so that errors in the import block of transitive imports
  will not kill this job before the direct imports are built.
  -/
  let extra := (← getLeanOptOverrides).find? mod.pkg.baseName |>.getD {}
  let leanOptions := mod.leanOptions ++ extra
  let leanOptions := if (← getBuildConfig).noAsyncElab && !leanOptions.values.contains `Elab.async then
    leanOptions ++ #[{name := `Elab.async, value := false : LeanOption}]
  else leanOptions
  let impInfoJob ← mod.elabImportInfo.fetch
  let postpones := Compiler.compiler.postponeCompile.get leanOptions.toOptions
  -- A module that generates code during its own elaboration reads the `.ir.sig` of its imports,
  -- whose traces only the full import information has.
  -- The log is dropped because it repeats that of `impInfoJob`.
  let irSigTraceJob ← if postpones then pure (.pure (.nil "imports (leanir)")) else
    (·.mapOk (sync := true) fun i s => .ok i.irSigTrace {s with log := {}}) <$> mod.importInfo.fetch

  /-
  Remark: It should be possible to avoid transitive imports here when the module
  itself is precompiled, but they are currently kept to preserve the "bad import" errors.
  -/
  let precompileImports ← if mod.shouldPrecompileImports then
    mod.transImports.fetch else mod.precompileImports.fetch
  -- Both import info and precompiled imports depend on input and repeat its errors.
  -- Waiting on it first prints its errors once and skips the erroring dependents.
  discard inputJob.await
  let precompileImports ←
    try
      precompileImports.await
    catch e =>
      let log ← takeLogFrom e
      let e ←
        try
          -- Ensure any errors from the import info appear in the log
          discard impInfoJob.await
          getLogPos
        catch e =>
          pure e
      log.replay
      throw e

  let impLibsJob ← Job.collectArray (traceCaption := "import dynlibs") <$>
    mod.fetchImportLibs precompileImports mod.shouldPrecompile mod.shouldPrecompileImports
  let externLibsJob ← Job.collectArray (traceCaption := "package external libraries") <$>
    if mod.shouldPrecompileImports then mod.pkg.externLibs.mapM (·.dynlib.fetch) else pure #[]
  let dynlibsJob ← mod.dynlibs.fetchIn mod.pkg "module dynlibs"
  let pluginsJob ← mod.plugins.fetchIn mod.pkg "module plugins"

  inputJob.bindM (sync := true) fun input => do
  impInfoJob.bindM (sync := true) fun info => do
  irSigTraceJob.bindM (sync := true) fun irSigTrace => do
  newTrace
  impLibsJob.bindM (sync := true) fun impLibs => do
  externLibsJob.bindM (sync := true) fun externLibs => do
  dynlibsJob.bindM (sync := true) fun dynlibs => do
  pluginsJob.mapM fun plugins => do
    let libTrace ← takeTrace
    let trace := BuildTrace.nil "deps"
    let depTrace := trace.mix extraDepJob.getTrace |>.mix info.trace
    let depTrace :=
      if input.header.isModule && !postpones then depTrace.mix irSigTrace else depTrace
    setTraceCaption s!"{mod.name.toString}"
    let libTrace := libTrace.withCaption "libs"
    let nilLibTrace :=
      BuildTrace.nil "libs"
      |>.mix (.nil "import dynlibs")
      |>.mix (.nil "package external libraries")
      |>.mix (.nil "module dynlibs")
      |>.mix (.nil "module plugins")
    match mod.platformIndependent with
    | none => addTrace depTrace; addTrace libTrace
    | some false => addTrace depTrace; addTrace libTrace; addPlatformTrace
    | some true => addTrace depTrace; addTrace nilLibTrace
    let {dynlibs, plugins} ← computeModuleDeps impLibs externLibs dynlibs plugins
    addLeanTrace
    addTrace input.trace
    addTrace <| traceOptions leanOptions "options"
    addPureTrace input.header.isModule "isModule"
    addPureTrace mod.name "Module.name"
    addPureTrace mod.pkg.id? "Package.id?"
    addPureTrace mod.leanArgs "Module.leanArgs"
    return {
      trace := ← getTrace
      srcFile := input.path
      srcMTime := input.trace.mtime
      isModule := input.header.isModule
      directImports := input.imports
      directImportArts := info.directArts
      dynlibs, plugins, leanOptions
    }
where
  traceOptions (opts : LeanOptions) (caption := "opts") : BuildTrace :=
    opts.values.foldl (init := .nil caption) fun t n v =>
      let opt := s!"-D{n}={v.asCliFlagValue}"
      t.mix <| .ofHash (pureHash opt) opt

/-- The `ModuleFacetConfig` for the builtin `presetupFacet`. -/
public def Module.presetupFacetConfig : ModuleFacetConfig presetupFacet :=
  mkFacetJobConfig (buildable := false) recFetchPreSetup

/-- The `ModuleFacetConfig` for the builtin `depTraceFacet`. -/
public def Module.depTraceFacetConfig : ModuleFacetConfig depTraceFacet :=
  mkFacetJobConfig (buildable := false) fun mod =>
    return (← mod.presetup.fetch).map (·.trace)

/-- The `ModuleFacetConfig` for the builtin `depHashFacet`. -/
public def Module.depHashFacetConfig : ModuleFacetConfig depHashFacet :=
  mkFacetJobConfig (buildable := false) fun mod =>
    return (← mod.presetup.fetch).map (·.trace.hash)

/-- The `ModuleFacetConfig` for the builtin `depsFacet`. -/
public def Module.depsFacetConfig : ModuleFacetConfig depsFacet :=
  mkFacetJobConfig fun mod => (·.toOpaque) <$> mod.presetup.fetch

def mkModuleSetup
  (mod : Module) (presetup : ModulePreSetup)
  (elabOnly := presetup.elabOnly)
: FetchM ModuleSetup := do
  let importArts ← fetchTransImportArts presetup.directImports presetup.directImportArts
    (importLevel presetup.isModule (inServer := false)) elabOnly
    (withIRSig := !presetup.postponeCompile)
  return {
    name := mod.name
    isModule := presetup.isModule
    package? := mod.pkg.id?
    imports? := none
    importArts
    dynlibs := presetup.dynlibs.map (·.path)
    plugins := presetup.plugins.map (·.path)
    options := presetup.leanOptions
  }

/-- Recursively compute the contents of a `setup.json` for the module. -/
def Module.recFetchSetup (mod : Module) : FetchM (Job ModuleSetup) := ensureJob do
  withRegisterJob s!"{mod.name}:setup" do
  (← mod.presetup.fetch).mapM fun presetup => do
    mkModuleSetup mod presetup

/-- The `ModuleFacetConfig` for the builtin `setupFacet`. -/
public def Module.setupFacetConfig : ModuleFacetConfig setupFacet :=
  mkFacetJobConfig (buildable := false) recFetchSetup

/--
Remove cached file hashes of the module build outputs (in `.hash` files).
Does not include the `ltar` hash.
-/
public def Module.clearOutputHashesCore (mod : Module) : IO PUnit := do
  try
    clearFileHash mod.oleanFile
    clearFileHash mod.oleanServerFile
    clearFileHash mod.oleanPrivateFile
    clearFileHash mod.ileanFile
    clearFileHash mod.irSigFile
    clearFileHash mod.irFile
    clearFileHash mod.cFile
    clearFileHash mod.bcFile
  catch e =>
    error s!"failed to remove output hashes: {e}"

/-- Remove any cached file hashes of the module build outputs (in `.hash` files). -/
public def Module.clearOutputHashes (mod : Module) : IO PUnit := do
  try
    clearFileHash mod.ltarFile
  catch e =>
    error s!"failed to remove ltar hash: {e}"
  mod.clearOutputHashesCore

/-- Remove all existing artifacts produced by a Lean build of the module. -/
public def Module.clearOutputArtifacts (mod : Module) : IO PUnit := do
  try
    removeFileIfExists mod.ltarFile
    removeFileIfExists mod.oleanFile
    removeFileIfExists mod.oleanServerFile
    removeFileIfExists mod.oleanPrivateFile
    removeFileIfExists mod.ileanFile
    removeFileIfExists mod.irSigFile
    removeFileIfExists mod.irFile
    removeFileIfExists mod.cFile
    removeFileIfExists mod.bcFile
  catch e =>
    error s!"failed to remove output artifacts: {e}"
  finally
    -- Done after deleting the corresponding artifacts,
    -- so that a racing process does not recreate them in-between.
    mod.clearOutputHashes

/-- Remove any cached file hashes of the module IR build outputs (in `.hash` files). -/
public def Module.clearIROutputHashes (mod : Module) : IO PUnit := do
  try
    clearFileHash mod.ltarFile
    clearFileHash mod.irSigFile
    clearFileHash mod.irFile
    clearFileHash mod.cFile
  catch e =>
    error s!"failed to remove IR output hashes: {e}"

/-- Remove all existing artifacts produced by a `leanir` build of the module. -/
public def Module.clearIROutputArtifacts (mod : Module) : IO PUnit := do
  try
    removeFileIfExists mod.ltarFile
    removeFileIfExists mod.irSigFile
    removeFileIfExists mod.irFile
    removeFileIfExists mod.cFile
  catch e =>
    error s!"failed to remove IR output artifacts: {e}"
  finally
    -- Ordered as in `clearOutputArtifacts`
    mod.clearIROutputHashes

/-- Cache the file hashes of the module build outputs in `.hash` files. -/
public def Module.cacheOutputHashes (mod : Module) : IO PUnit := do
  try
    cacheFileHashIfExists mod.ltarFile
    cacheFileHashIfExists mod.oleanFile
    cacheFileHashIfExists mod.oleanServerFile
    cacheFileHashIfExists mod.oleanPrivateFile
    cacheFileHashIfExists mod.ileanFile
    cacheFileHashIfExists mod.irSigFile
    cacheFileHashIfExists mod.irFile
    cacheFileHashIfExists mod.cFile
    cacheFileHashIfExists mod.bcFile
  catch e =>
    error s!"failed to save output hashes: {e}"

def ModuleOutputDescrs.resolve
  (descrs : ModuleOutputDescrs) (service? : Option CacheServiceName) (scope? : Option CacheServiceScope)
: JobM ModuleOutputArtifacts := do
  let arts : ModuleOutputArtifacts := {
    isModule := descrs.isModule
    olean := ← resolve descrs.olean
    oleanServer? := ← descrs.oleanServer?.mapM resolve
    oleanPrivate? := ← descrs.oleanPrivate?.mapM resolve
    irSig? := ← descrs.irSig?.mapM resolve
    ir? := ← descrs.ir?.mapM resolve
    ilean := ← resolve descrs.ilean
    c? := ← descrs.c?.mapM resolve
    ltar? := ← descrs.ltar?.mapM resolve
  }
  if Lean.Internal.hasLLVMBackend () then
    let some descr := descrs.bc?
      | error "LLVM backend enabled but module outputs lack bitcode"
    return {arts with bc? := some (← resolve descr)}
  else
    return arts
where @[inline] resolve descr := resolveArtifact descr service? scope?

def resolveModuleOutputArtifacts (out : CacheOutput) : JobM ModuleOutputArtifacts := do
  match fromJson? out.data with
  | .ok (descrs : ModuleOutputDescrs) => descrs.resolve out.service? out.scope?
  | .error e => error s!"ill-formed module outputs:\n{out.data.render.pretty 80 2}\n{e}"

instance : ResolveOutputs ModuleOutputArtifacts := ⟨resolveModuleOutputArtifacts⟩

inductive ModuleOutputs
| ltar (art : Artifact)
| arts (arts : ModuleOutputArtifacts)

instance : Coe ModuleOutputArtifacts ModuleOutputs := ⟨.arts⟩

def resolveModuleOutputs (out : CacheOutput) : JobM ModuleOutputs := do
  if let .str descr := out.data then
    match ArtifactDescr.ofFilePath? descr with
    | .ok descr =>
      return .ltar (← resolveArtifact descr out.service? out.scope?)
    | .error e =>
      error s!"ill-formed module archive output:\n{out.data.render.pretty 80 2}\n{e}"
  else
    match fromJson? out.data with
    | .ok (descrs : ModuleOutputDescrs) =>
      if let some descr := descrs.ltar? then
        try
          descrs.resolve out.service? out.scope?
        catch e =>
          dropLogFrom e
          return .ltar (← resolveArtifact descr out.service? out.scope?)
      else
        descrs.resolve out.service? out.scope?
    | .error e => error s!"ill-formed module outputs:\n{out.data.render.pretty 80 2}\n{e}"

instance : ResolveOutputs ModuleOutputs := ⟨resolveModuleOutputs⟩

/-- Save module build artifacts to the local Lake cache. -/
def Module.cacheOutputArtifacts
  (mod : Module)  (isModule : Bool) (useLocalFile : Bool) (postponesCompile : Bool)
: JobM ModuleOutputArtifacts := do
  return {
    isModule
    olean := ← cache mod.oleanFile "olean"
    oleanServer? := ← cacheIf? isModule mod.oleanServerFile "olean.server"
    oleanPrivate? := ← cacheIf? isModule mod.oleanPrivateFile "olean.private"
    irSig? := ← cacheIf? (isModule && !postponesCompile) mod.irSigFile "ir.sig"
    ir? := ← cacheIf? (isModule && !postponesCompile) mod.irFile "ir"
    ilean := ← cache mod.ileanFile "ilean"
    c? := ← cacheIf? (!(isModule && postponesCompile)) mod.cFile "c"
    bc? := ← cacheIf? (Lean.Internal.hasLLVMBackend ()) mod.bcFile "bc"
    ltar? := ← cacheIf? (← mod.ltarFile.pathExists) mod.ltarFile "ltar"
  }
where
  @[inline] cache file ext := do
    -- `text` is always `false` because Lean produces LF-only `.ir` and `.c`
    cacheArtifact file ext (useLocalFile := useLocalFile)
  @[inline] cacheIf? c art ext := do
    if c then return some (← cache art ext) else return none

/--
Some module build artifacts must be located in the build directory (e.g., ILeans).
This copies the required artifacts from the local Lake cache to the build directory and
updates the data structure with the new paths.
-/
def Module.restoreNeededArtifacts (mod : Module) (cached : ModuleOutputArtifacts) : JobM ModuleOutputArtifacts := do
  return {cached with
    ilean := ← restoreArtifact mod.ileanFile cached.ilean
  }

def Module.restoreAllArtifacts (mod : Module) (cached : ModuleOutputArtifacts) : JobM ModuleOutputArtifacts := do
  return {cached with
    olean := ← restoreArtifact mod.oleanFile cached.olean
    oleanServer? := ← restoreSome mod.oleanServerFile cached.oleanServer?
    oleanPrivate? := ← restoreSome mod.oleanPrivateFile cached.oleanPrivate?
    ilean := ← restoreArtifact mod.ileanFile cached.ilean
    irSig? := ← restoreSome mod.irSigFile cached.irSig?
    ir? := ← restoreSome mod.irFile cached.ir?
    c? := ← restoreSome mod.cFile cached.c?
    bc? := ← restoreSome mod.bcFile cached.bc?
    ltar? := ← restoreSome mod.ltarFile cached.ltar?
  }
where
  @[inline] restoreSome file art? := art?.mapM (restoreArtifact file ·)

public def Module.checkArtifactsExist
  (self : Module) (isModule : Bool) (skipIR := isModule && self.postponeCompile)
: BaseIO Bool := do
  unless (← self.oleanFile.pathExists) do return false
  unless (← self.ileanFile.pathExists) do return false
  if Lean.Internal.hasLLVMBackend () then
    unless (← self.bcFile.pathExists) do return false
  if isModule then
    unless (← self.oleanServerFile.pathExists) do return false
    unless (← self.oleanPrivateFile.pathExists) do return false
  -- When code generation is postponed, `irArts` produces the IR and `.c` on its own schedule.
  unless skipIR do
    unless (← self.cFile.pathExists) do return false
    if isModule then
      unless (← self.irSigFile.pathExists) do return false
      unless (← self.irFile.pathExists) do return false
  return true

public protected def Module.checkExists
  (self : Module) (isModule : Bool) (skipIR := isModule && self.postponeCompile)
: BaseIO Bool := do
  self.ltarFile.pathExists <||> self.checkArtifactsExist isModule skipIR

@[deprecated Module.checkExists +typeChanged (since := "2025-03-04")]
public instance : CheckExists Module := ⟨Module.checkExists (isModule := false)⟩

public protected def Module.getMTime
  (self : Module) (isModule : Bool) (skipIR := isModule && self.postponeCompile)
: IO MTime := do
  try
    let mut mtime :=
      (← getMTime self.oleanFile)
      |> max (← getMTime self.ileanFile)
    if Lean.Internal.hasLLVMBackend () then
      mtime := max mtime (← getMTime self.bcFile)
    if isModule then
      mtime := mtime
      |> max (← getMTime self.oleanServerFile)
      |> max (← getMTime self.oleanPrivateFile)
    -- When code generation is postponed, `irArts` produces the IR and `.c` on its own schedule.
    unless skipIR do
      mtime := max mtime (← getMTime self.cFile)
      if isModule then
        mtime := mtime
        |> max (← getMTime self.irSigFile)
        |> max (← getMTime self.irFile)
    return mtime
  catch e =>
    try getMTime self.ltarFile catch
    | .noFileOrDirectory .. => throw e
    | e => throw e

@[deprecated Module.getMTime +typeChanged (since := "2025-03-04")]
public instance : GetMTime Module := ⟨Module.getMTime (isModule := false)⟩

def ModuleOutputArtifacts.setMTime (self : ModuleOutputArtifacts) (mtime : MTime) : ModuleOutputArtifacts :=
  {self with
    olean := {self.olean with mtime}
    oleanServer? := self.oleanServer?.map ({· with mtime})
    oleanPrivate? := self.oleanPrivate?.map ({· with mtime})
    ilean := {self.ilean with mtime}
    irSig? := self.irSig?.map ({· with mtime})
    ir? := self.ir?.map ({· with mtime})
    c? := self.c?.map ({· with mtime})
    bc? := self.bc?.map ({· with mtime})
  }

def Module.mkArtifacts (mod : Module) (srcFile : FilePath) (isModule : Bool) : ModuleArtifacts where
  lean? := srcFile
  olean? := mod.oleanFile
  oleanServer? := if isModule then some mod.oleanServerFile else none
  oleanPrivate? := if isModule then some mod.oleanPrivateFile else none
  ilean? := mod.ileanFile
  irSig? := if isModule then some mod.irSigFile else none
  ir? := if isModule then some mod.irFile else none
  c? := mod.cFile
  bc? := if Lean.Internal.hasLLVMBackend () then some mod.bcFile else none

def Module.computeIRArtifacts
  (mod : Module) (elabArts : ModuleOutputArtifacts) (reuse : Bool)
: FetchM ModuleOutputArtifacts :=
  return {elabArts with
    irSig? := some <| ← compute mod.irSigFile "ir.sig"
    ir? := some <| ← compute mod.irFile "ir"
    c? := some <| ← compute mod.cFile "c"
    ltar? := if reuse then elabArts.ltar? else none
  }
where
  @[inline] compute file ext := do
    -- Note: Lean produces LF-only line endings for `.c` and `.ilean`, so no normalization.
    computeArtifact file ext (text := false)

def Module.computeArtifacts
  (mod : Module) (isModule : Bool) (skipIR : Bool)
: FetchM ModuleOutputArtifacts :=
  return {
    isModule
    olean := ← compute mod.oleanFile "olean"
    oleanServer? := ← computeIf isModule mod.oleanServerFile "olean.server"
    oleanPrivate? := ← computeIf isModule mod.oleanPrivateFile "olean.private"
    ilean := ← compute mod.ileanFile "ilean"
    irSig? := ← computeIf (isModule && !skipIR) mod.irSigFile "ir.sig"
    ir? := ← computeIf (isModule && !skipIR) mod.irFile "ir"
    c? := ← computeIf (!(isModule && skipIR)) mod.cFile "c"
    bc? := ← computeIf (Lean.Internal.hasLLVMBackend ()) mod.bcFile "bc"
    ltar? :=  ← computeIf (← mod.ltarFile.pathExists) mod.ltarFile "ltar"
  }
where
  @[inline] compute file ext := do
    -- Note: Lean produces LF-only line endings for `.c` and `.ilean`, so no normalization.
    computeArtifact file ext (text := false)
  computeIf c file ext := do
     if c then return some (← compute file ext) else return none

instance : ToOutputJson ModuleOutputArtifacts := ⟨(toJson ·.descrs)⟩

def Module.packLtar
  (self : Module) (arts : ModuleOutputArtifacts)
: JobM Artifact := do
  let arts ← id do
    if (← self.checkArtifactsExist arts.isModule arts.c?.isNone) then
      return arts
    else self.restoreAllArtifacts arts
  let args ← id do
    -- `-s` strips the `depHash` so archive bytes depend only on outputs.
    -- Consumers reinject the hash on unpack (see `Module.unpackLtar`).
    let mut args := #[
      "-s",
      "-C", self.leanLibDir.toString,
      "-C", self.irDir.toString,
      self.ltarFile.toString,
      self.fileName "trace"
    ]
    let addArt args idx art :=
      args.push "-i" |>.push idx |>.push (self.fileName art.ext)
    -- Note: oleans parts must be in the order of `.olean`, `.olean.server`, `.olean.private`
    args := addArt args "0" arts.olean
    if let some art := arts.oleanServer? then
      args := addArt args "0" art
    if let some art := arts.oleanPrivate? then
      args := addArt args "0" art
    args := addArt args "0" arts.ilean
    if let some art := arts.irSig? then
      args := addArt args "0" art
    if let some art := arts.ir? then
      args := addArt args "0" art
    if let some art := arts.c? then
      args := addArt args "1" art
    if Lean.Internal.hasLLVMBackend () then
      let some art := arts.bc?
        | error "LLVM backend enabled but module outputs lack bitcode"
      args := addArt args "1" art
    return args
  -- Remove any existing `ltar` first. It may be read-only if
  -- restored from the cache and `leantar` cannot overwrite it on Windows.
  removeFileIfExists self.ltarFile.toString
  proc (quiet := true) {cmd := (← getLeantar).toString, args}
  if (← self.pkg.isArtifactCacheWritable) then
    cacheArtifact self.ltarFile "ltar" (useLocalFile := ← self.pkg.restoreAllArtifacts)
  else
    computeArtifact self.ltarFile "ltar"

def Module.unpackLtar (self : Module) (ltar : FilePath) (inputHash : Hash) : JobM Unit := do
  -- Archive has no `depHash` (packed with `-s`); supply it via `-j -` JSON stdin.
  let input := Json.arr #[Json.mkObj [
    ("file", toJson ltar.toString),
    ("hash", toJson inputHash.hex)
  ]]
  let args := #[
    "-C", self.leanLibDir.toString,
    "-C", self.irDir.toString,
    "-x", "-j", "-"
  ]
  proc (quiet := true) (input? := input.compress) {cmd := (← getLeantar).toString, args}

def Module.recBuildLtar (self : Module) : FetchM (Job FilePath) := do
  withRegisterJob s!"{self.name}:ltar" <| withCurrPackage self.pkg do
  (← self.irArts.fetch).mapM fun arts => do
    let art ← arts.ltar?.getDM do
      if (← getNoBuild) then
        modify ({· with wantsRebuild := true})
        error "archive does not exist and needs to be built"
      else
        updateAction .build
        self.packLtar arts
    newTrace s!"{self.name.toString}:ltar"
    addTrace art.trace
    return art.path

/-- The `ModuleFacetConfig` for the builtin `ltarFacet`. -/
public def Module.ltarFacetConfig : ModuleFacetConfig ltarFacet :=
  mkFacetJobConfig recBuildLtar

def Module.buildLean
  (mod : Module) (presetup : ModulePreSetup)
: JobM ModuleOutputArtifacts := do buildAction (← getTrace) mod.traceFile do
  let args := mod.weakLeanArgs ++ mod.leanArgs
  let relSrcFile := relPathFrom mod.pkg.dir presetup.srcFile
  let setup ← mkModuleSetup mod presetup
  let arts := mod.mkArtifacts presetup.srcFile presetup.isModule
  mod.clearOutputArtifacts
  compileLeanModule presetup.srcFile relSrcFile setup mod.setupFile arts args
    (← getLeanPath) (← getLean)
  unless presetup.srcMTime == (← getMTime presetup.srcFile) do
    error s!"module source file:\
      \n   {presetup.srcFile}\
      \nchanged since build began; rerun the build"
  mod.computeArtifacts setup.isModule presetup.postponeCompile

def  adjustMTime (arts : ModuleOutputArtifacts) (traceFile : FilePath) : JobM ModuleOutputArtifacts := do
  match (← getMTime traceFile |>.toBaseIO) with
  | .ok mtime =>
    return arts.setMTime mtime
  | .error (.noFileOrDirectory ..) => -- trace file may not exist
    return arts
  | .error e =>
    error s!"failed to retrieve module artifact modification time: {e}"

inductive ModuleFetchState
| complete (arts : ModuleOutputArtifacts)
| incomplete (savedTrace : SavedTrace) (ltar? : Option Artifact)

/--
Recursively build a Lean module.
Fetch its dependencies and then elaborate the Lean source file, producing
all possible artifacts (e.g., `.olean`, `.ilean`, `.c`, `.bc`).
-/
def Module.recBuildElabArts (mod : Module) : FetchM (Job ModuleOutputArtifacts) := do
  /-
  Remark: `withRegisterJob` must register `presetupJob` to display module builds
  in the job monitor. However, it must also include the fetching of the job to
  ensure all logs end up under its caption in the job monitor.
  -/
  withRegisterJob mod.name.toString do
  let presetupJob ← mod.presetup.fetch
  presetupJob.mapM fun presetup => do
    setTrace presetup.trace
    let arts ← fetchCore presetup
    let arts ← adjustMTime arts mod.traceFile
    return arts
where
  fetchFromCache? presetup savedTrace restoreAll : JobM ModuleFetchState := do
    let inputHash := (← getTrace).hash
    let some ltarOrArts ← getArtifacts? inputHash savedTrace mod.pkg
      | return .incomplete savedTrace none
    match (ltarOrArts : ModuleOutputs) with
    | .ltar ltar =>
      updateAction .unpack
      mod.clearOutputArtifacts
      mod.unpackLtar ltar.path inputHash
      -- Note: This branch implies that only the ltar output is (validly) cached.
      -- Thus, we use only the new trace unpacked from the ltar to resolve further artifacts.
      let savedTrace ← readTraceFile mod.traceFile
      let arts? ← getArtifactsUsingTrace? inputHash savedTrace mod.pkg
      if let some (arts : ModuleOutputArtifacts) := arts? then
        -- On initial unpack from cache ensure all artifacts uniformly
        -- end up in the build directory and, if writable, the cache
        let arts ← mod.restoreAllArtifacts {arts with ltar? := some ltar}
        if (← mod.pkg.isArtifactCacheWritable) then
          let arts ← mod.cacheOutputArtifacts presetup.isModule restoreAll presetup.postponeCompile
          -- Note: Cache service metadata is not preserved on an output update because it would
          -- result in downloading module outputs that are not available on the remote.
          (← getLakeCache).writeOutputs mod.pkg.cacheScope inputHash arts.descrs (overwrite := true)
          return .complete arts
        else
          return .complete arts
      else
        let ltar ← if restoreAll then restoreArtifact mod.ltarFile ltar else pure ltar
        return .incomplete savedTrace (some ltar)
    | .arts arts =>
      unless (← savedTrace.replayCachedIfUpToDate inputHash) do
        mod.clearOutputArtifacts
        writeFetchTrace mod.traceFile inputHash (toJson arts.descrs)
      let arts ←
        if restoreAll then
          mod.restoreAllArtifacts arts
        else
          mod.restoreNeededArtifacts arts
      -- Reuse a previously packed ltar if one exists
      if arts.ltar?.isNone then
        if (← mod.ltarFile.pathExists) then
          let ltar ← computeArtifact mod.ltarFile "ltar"
          return .complete {arts with ltar? := some ltar}
      return .complete arts
  fetchCore (presetup : ModulePreSetup) : JobM ModuleOutputArtifacts := do
    let depTrace ← getTrace
    have : GetMTime Module := ⟨(·.getMTime presetup.isModule presetup.postponeCompile)⟩
    have : CheckExists Module := ⟨(·.checkExists presetup.isModule presetup.postponeCompile)⟩
    let savedTrace ← readTraceFile mod.traceFile
    if (← mod.pkg.isArtifactCacheWritable) then
      let restore ← mod.pkg.restoreAllArtifacts
      match (← fetchFromCache? presetup savedTrace restore) with
      | .complete arts =>
        return arts
      | .incomplete savedTrace ltar? =>
        let status ← savedTrace.replayIfUpToDate' (oldTrace := presetup.srcMTime) mod depTrace
        if status.isUpToDate then
          unless (← mod.checkArtifactsExist presetup.isModule presetup.postponeCompile) do
            -- Restoring from the archive stamps the trace with the current input
            -- hash, so only do it on a verified hash match. An mtime-only match
            -- leaves the hash unconfirmed, so rebuild instead.
            if status == .hashUpToDate then
              mod.clearOutputHashesCore
              mod.unpackLtar mod.ltarFile depTrace.hash
            else
              discard <| mod.buildLean presetup
        else
          discard <| mod.buildLean presetup
        if status.isCacheable then
          let arts ← mod.cacheOutputArtifacts presetup.isModule restore presetup.postponeCompile
          let arts := {arts with ltar? := arts.ltar? <|> ltar?}
          (← getLakeCache).writeOutputs mod.pkg.cacheScope depTrace.hash arts.descrs
          return arts
        else
          let arts ← mod.computeArtifacts presetup.isModule presetup.postponeCompile
          return {arts with ltar? := arts.ltar? <|> ltar?}
    else
      let status ← savedTrace.replayIfUpToDate' (oldTrace := presetup.srcMTime) mod depTrace
      if status.isUpToDate then
        unless (← mod.checkArtifactsExist presetup.isModule presetup.postponeCompile) do
          -- As above: restore on a hash match and rebuild on a mtime match.
          if status == .hashUpToDate then
            mod.clearOutputHashesCore
            mod.unpackLtar mod.ltarFile depTrace.hash
          else
            discard <| mod.buildLean presetup
        mod.computeArtifacts presetup.isModule presetup.postponeCompile
      else
        if (← mod.pkg.isArtifactCacheReadable) then
          match (← fetchFromCache? presetup savedTrace true) with
          | .complete arts =>
              return arts
          | .incomplete savedTrace ltar? =>
            if (← savedTrace.replayIfUpToDate (oldTrace := presetup.srcMTime) mod depTrace) then
              let arts ← mod.computeArtifacts presetup.isModule presetup.postponeCompile
              return {arts with ltar? := arts.ltar? <|> ltar?}
            else
              mod.buildLean presetup
        else
          mod.buildLean presetup

/-- The `ModuleFacetConfig` for the builtin `elabArtsFacet`. -/
public def Module.elabArtsFacetConfig : ModuleFacetConfig elabArtsFacet :=
  mkFacetJobConfig recBuildElabArts

@[inline] def Module.fetchOLeanCore
  (facet : String) (f : ModuleOutputArtifacts → Option Artifact) (errMsg : String) (mod : Module)
: FetchM (Job FilePath) := do
  (← mod.elabArts.fetch).mapM (sync := true) fun arts => do
      let some art := f arts
        | error errMsg
      /-
      Avoid recompiling unchanged OLean files.
      OLean files transitively include their imports.
      However, imports are pre-resolved by Lake, so they are not included in their trace.
      -/
      newTrace s!"{mod.name.toString}:{facet}"
      addTrace art.trace
      return art.path

/-- The `ModuleFacetConfig` for the builtin `oleanFacet`. -/
public def Module.oleanFacetConfig : ModuleFacetConfig oleanFacet :=
  mkFacetJobConfig <| fetchOLeanCore "olean" (·.olean)
    "No olean generated. This is likely an error in Lean or Lake."

/-- The `ModuleFacetConfig` for the builtin `oleanServerFacet`. -/
public def Module.oleanServerFacetConfig : ModuleFacetConfig oleanServerFacet :=
  mkFacetJobConfig <| fetchOLeanCore "olean.server" (·.oleanServer?) noServerOLeanError

/-- The `ModuleFacetConfig` for the builtin `oleanPrivateFacet`. -/
public def Module.oleanPrivateFacetConfig : ModuleFacetConfig oleanPrivateFacet :=
  mkFacetJobConfig <| fetchOLeanCore "olean.private" (·.oleanPrivate?) noPrivateOLeanError

/-- The `ModuleFacetConfig` for the builtin `ileanFacet`. -/
public def Module.ileanFacetConfig : ModuleFacetConfig ileanFacet :=
  mkFacetJobConfig fun mod => do
    (← mod.elabArts.fetch).mapM (sync := true) fun arts => do
      let art := arts.ilean
      /-
      Avoid recompiling unchanged Ilean files.
      Ilean files are assumed to only incorporate their own content
      and not transitively include their inputs (e.g., imports).
      Lean also produces LF-only Ilean files, so no line ending normalization.
      -/
      newTrace s!"{mod.name.toString}:ilean"
      addTrace art.trace
      return art.path

/--
Recursively fetch the module's code generation artifacts.

Unless code generation was postponed, elaboration already produced them.
Otherwise, `leanir` runs once elaboration (`elabArts`) has produced the `.olean`.
-/
def Module.recBuildIRArts (mod : Module) : FetchM (Job ModuleOutputArtifacts) := do
  withRegisterJob s!"{mod.name}:irArts" do
  let elabJob ← mod.elabArts.fetch
  -- Unlike elaboration, `leanir` needs the IR of all imports
  let impInfoJob ← mod.importInfo.fetch
  elabJob.bindM (sync := true) fun elabArts =>
  impInfoJob.mapM fun impInfo => do
    -- Drop the log of `impInfoJob` because it repeats that of `elabArts`
    discard takeLog
    -- Already complete because `elabArts` waits on it, which also reports its log
    let presetup ← (← mod.presetup.fetch).awaitNoLog
    -- Use the same trace as `elabArts` to maintain compatibility
    setTrace presetup.trace
    unless elabArts.c?.isNone do
      let elabArts ← trackOutputsIfEnabled elabArts
      return elabArts
    let depTrace := BuildTrace.nil s!"{mod.name} (leanir)"
      |>.mix (← importAllTrace elabArts) |>.mix impInfo.irSigTrace
    let upToDate ← buildUnlessUpToDate? (oldTrace := presetup.srcMTime) mod.irFile depTrace mod.irTraceFile do
      createParentDirs mod.irSetupFile
      let irSetup ← mkModuleSetup mod {presetup with directImportArts := impInfo.directArts}
        (elabOnly := false)
      IO.FS.writeFile mod.irSetupFile (toJson irSetup).pretty
      mod.clearIROutputArtifacts
      compileLeanIR mod.irSetupFile mod.irFile mod.cFile (← getLeanPath) (← getLeanir)
    let arts ← mod.computeIRArtifacts elabArts upToDate
    let arts ← adjustMTime arts mod.irTraceFile
    let arts ← trackOutputsIfEnabled arts
    return arts
where
  importAllTrace arts := do
    let allArtsTrace := BuildTrace.nil s!"{mod.name}:importAllArts"
    if arts.isModule then
      let some oleanServer := arts.oleanServer?
        | error noServerOLeanError
      let some oleanPrivate := arts.oleanPrivate?
        | error noPrivateOLeanError
      return allArtsTrace.mix
          arts.olean.trace |>.mix oleanServer.trace |>.mix oleanPrivate.trace
    else
      return allArtsTrace.mix arts.olean.trace
  trackOutputsIfEnabled arts : JobM ModuleOutputArtifacts := do
    if let some ref ← Internal.getOutputsRef? mod.pkg then
      let inputHash := (← getTrace).hash
      if let some ltar := arts.ltar? then
        ref.insert inputHash ltar.descr (mod.platformIndependent.getD false)
        return arts
      else
        let ltar ← mod.packLtar arts
        ref.insert inputHash ltar.descr (mod.platformIndependent.getD false)
        return {arts with ltar? := some ltar}
    return arts

/-- The `ModuleFacetConfig` for the builtin `irArtsFacet`. -/
public def Module.irArtsFacetConfig : ModuleFacetConfig irArtsFacet :=
  mkFacetJobConfig recBuildIRArts

/-- The `ModuleFacetConfig` for the builtin `leanArtsFacet`. -/
public def Module.leanArtsFacetConfig : ModuleFacetConfig leanArtsFacet :=
  mkFacetJobConfig (memoize := false) (·.irArts.fetch)

@[inline] def Module.fetchIRArtCore
  (facet : String) (f : ModuleOutputArtifacts → Option Artifact) (errMsg : String) (mod : Module)
: FetchM (Job FilePath) := do
  (← mod.irArts.fetch).mapM (sync := true) fun arts => do
    let some art := f arts
      | error errMsg
    newTrace s!"{mod.name.toString}:{facet}"
    addTrace art.trace
    return art.path

/-- The `ModuleFacetConfig` for the builtin `irSigFacet`. -/
public def Module.irSigFacetConfig : ModuleFacetConfig irSigFacet :=
  mkFacetJobConfig <| fetchIRArtCore "ir.sig" (·.irSig?) noIRSigError

/-- The `ModuleFacetConfig` for the builtin `irFacet`. -/
public def Module.irFacetConfig : ModuleFacetConfig irFacet :=
  mkFacetJobConfig <| fetchIRArtCore "ir" (·.ir?) noIRError

/-- The `ModuleFacetConfig` for the builtin `cFacet`. -/
public def Module.cFacetConfig : ModuleFacetConfig cFacet :=
  mkFacetJobConfig fun mod => do
    (← mod.irArts.fetch).mapM (sync := true) fun arts => do
      let some art := arts.c?
        | error noCError
      /-
      Avoid recompiling unchanged C files.
      C files are assumed to only incorporate their own content
      and not transitively include their inputs (e.g., imports).
      They do, however, include `lean/lean.h`.
      Lean also produces LF-only C files, so no line ending normalization.
      -/
      newTrace s!"{mod.name.toString}:c"
      addTrace art.trace
      addLeanTrace
      return art.path

/-- The `ModuleFacetConfig` for the builtin `bcFacet`. -/
public def Module.bcFacetConfig : ModuleFacetConfig bcFacet :=
  mkFacetJobConfig fun mod => do
    (← mod.irArts.fetch).mapM (sync := true) fun arts => do
      let some art := arts.bc?
        | error "No LLVM bitcode generated. Ensure your Lean version supports the LLVM backend."
      /-
      Avoid recompiling unchanged bitcode files.
      Bitcode files are assumed to only depend on their content
      and not transitively on their inputs (e.g., imports).
      -/
      newTrace s!"{mod.name.toString}:bc"
      addTrace art.trace
      return art.path

@[inline] def Package.getLeanIncludeDir? (pkg : Package) : JobM (Option (FilePath × BuildTrace)) := do
  if pkg.bootstrap then
    (← getBuildContext).leanIncludeDirs[pkg.wsIdx]?.join.getDM do
        error "failed to fetch trace of the Lean include directory"
  else return none

/--
Recursively build the module's object file from its C file produced by `lean`
with `-DLEAN_EXPORTING` set, which exports Lean symbols defined within the C files.
-/
def Module.recBuildLeanCToOExport (self : Module) : FetchM (Job FilePath) := do
  let suffix := if (← getIsVerbose) then " (with exports)" else ""
  withRegisterJob s!"{self.name}:c.o{suffix}" <| withCurrPackage self.pkg do
  -- TODO: add option to pass a target triplet for cross compilation
  let leancArgs := self.leancArgs ++ #["-DLEAN_EXPORTING"]
  let leanIncludeDir? ← self.pkg.getLeanIncludeDir?
  Internal.buildLeanO self.coExportFile (← self.c.fetch) self.weakLeancArgs leancArgs leanIncludeDir?

/-- The `ModuleFacetConfig` for the builtin `coExportFacet`. -/
public def Module.coExportFacetConfig : ModuleFacetConfig coExportFacet :=
  mkFacetJobConfig Module.recBuildLeanCToOExport

/--
Recursively build the module's object file from its C file produced by `lean`.
This version does not export any Lean symbols.
-/
def Module.recBuildLeanCToONoExport (self : Module) : FetchM (Job FilePath) := do
  let suffix := if (← getIsVerbose) then " (without exports)" else ""
  withRegisterJob s!"{self.name}:c.o{suffix}" <| withCurrPackage self.pkg do
  -- TODO: add option to pass a target triplet for cross compilation
  let leanIncludeDir? ← self.pkg.getLeanIncludeDir?
  Internal.buildLeanO self.coNoExportFile (← self.c.fetch) self.weakLeancArgs self.leancArgs leanIncludeDir?

/-- The `ModuleFacetConfig` for the builtin `coNoExportFacet`. -/
public def Module.coNoExportFacetConfig : ModuleFacetConfig coNoExportFacet :=
  mkFacetJobConfig recBuildLeanCToONoExport

/-- The `ModuleFacetConfig` for the builtin `coFacet`. -/
public def Module.coFacetConfig : ModuleFacetConfig coFacet :=
  mkFacetJobConfig (memoize := false) fun mod =>
    if Platform.isWindows then mod.coNoExport.fetch else mod.coExport.fetch

/-- Recursively build the module's object file from its bitcode file produced by `lean`. -/
def Module.recBuildLeanBcToO (self : Module) : FetchM (Job FilePath) := do
  withRegisterJob s!"{self.name}:bc.o" <| withCurrPackage self.pkg do
  -- TODO: add option to pass a target triplet for cross compilation
  buildLeanO self.bcoFile (← self.bc.fetch) self.weakLeancArgs self.leancArgs

/-- The `ModuleFacetConfig` for the builtin `bcoFacet`. -/
public def Module.bcoFacetConfig : ModuleFacetConfig bcoFacet :=
  mkFacetJobConfig recBuildLeanBcToO

/-- The `ModuleFacetConfig` for the builtin `oExportFacet`. -/
public def Module.oExportFacetConfig : ModuleFacetConfig oExportFacet :=
  mkFacetJobConfig (memoize := false) fun mod =>
    match mod.backend with
    | .default | .c => mod.coExport.fetch
    | .llvm => mod.bco.fetch

/-- The `ModuleFacetConfig` for the builtin `oNoExportFacet`. -/
public def Module.oNoExportFacetConfig : ModuleFacetConfig oNoExportFacet :=
  mkFacetJobConfig (memoize := false) fun mod =>
    match mod.backend with
    | .default | .c => mod.coNoExport.fetch
    | .llvm => error "the LLVM backend only supports exporting Lean symbols"

/-- The `ModuleFacetConfig` for the builtin `oFacet`. -/
public def Module.oFacetConfig : ModuleFacetConfig oFacet :=
  mkFacetJobConfig (memoize := false) fun mod =>
    match mod.backend with
    | .default | .c => mod.co.fetch
    | .llvm => mod.bco.fetch

def recComputeModuleLinkInfo
  (root : Module) (shouldExport : Bool)
: FetchM (Job ModuleLinkInfo) := ensureJob do
  /-
  Remark: We must build the root before we fetch the transitive imports
  so that errors in the import block of transitive imports will not kill this
  job before the root is built.
  -/
  let mut objJobs := #[]
  let mut libJobs := #[]
  for facet in root.nativeFacets shouldExport do
    objJobs := objJobs.push <| ← facet.fetch root
  let some imports ← (← root.transImports.fetch).waitUnlessCanceled?
    | error s!"bad imports (see the '{root.name.toString}' job for details)"
  for mod in imports do
    for facet in mod.nativeFacets shouldExport do
      objJobs := objJobs.push <| ← facet.fetch mod
  for link in root.lib.moreLinkObjs do
    objJobs := objJobs.push <| ← link.fetchIn root.pkg
  let libs := imports.foldl (·.insert ·.lib) OrdHashSet.empty |>.toArray
  for lib in libs do
    for link in lib.moreLinkObjs do
      objJobs := objJobs.push <| ← link.fetchIn lib.pkg
    for link in lib.moreLinkLibs do
      libJobs := libJobs.push <| ← link.fetchIn lib.pkg
  for link in root.lib.moreLinkLibs do
    libJobs := libJobs.push <| ← link.fetchIn root.pkg
  let deps := (← (← root.pkg.transDeps.fetch).await).push root.pkg
  for dep in deps do
    for lib in dep.externLibs do
      objJobs := objJobs.push <| ← lib.static.fetch
  let objsJob := Job.collectArray objJobs "Module.moreLinkObjs"
  let libsJob := Job.collectArray libJobs "Module.moreLinkLibs"
  objsJob.bindM (sync := true) fun objs =>
  libsJob.mapM (sync := true) fun libs => do
    addPureTrace root.lib.linkArgs "Module.moreLinkArgs"
    setTraceCaption s!"{root.name.toString}:linkInfo"
    let args := root.lib.weakLinkArgs ++ root.lib.linkArgs
    return {args, objs, libs}

/-- The `ModuleFacetConfig` for the builtin `linkInfoExportFacet`. -/
public def Module.linkInfoExportFacetConfig : ModuleFacetConfig linkInfoExportFacet :=
  mkFacetJobConfig (buildable := false) <| recComputeModuleLinkInfo (shouldExport := true)

/-- The `ModuleFacetConfig` for the builtin `linkInfoNoExportFacet`. -/
public def Module.linkInfoNoExportFacetConfig : ModuleFacetConfig linkInfoNoExportFacet :=
  mkFacetJobConfig (buildable := false) <| recComputeModuleLinkInfo (shouldExport := false)

/--
Recursively build the shared library of a module
(e.g., for `--load-dynlib` or `--plugin`).
-/
def Module.recBuildDynlib (mod : Module) : FetchM (Job Dynlib) :=
  withRegisterJob s!"{mod.name}:dynlib" <| withCurrPackage mod.pkg do
  /-
  Fetch the module's object files.

  NOTE: The `moreLinkObjs` of the module's library are not included
  here because they would then be linked to the dynlib of each module of the library.
  On Windows, were module dynlibs must be linked with those of their imports, this would
  result in duplicate symbols when one library module imports another of the same library.
  -/
  let objJobs ← (mod.nativeFacets true).mapM (·.fetch mod)
  -- Fetch dependencies' dynlibs
  let libJobs ← id do
    let imps ← (← mod.imports.fetch).await
    let libJobs ← mod.fetchImportLibs imps true true
    let libJobs ← mod.lib.moreLinkLibs.foldlM
      (·.push <$> ·.fetchIn mod.pkg) libJobs
    let libJobs ← mod.pkg.externLibs.foldlM
      (·.push <$> ·.dynlib.fetch) libJobs
    return libJobs
  buildLeanSharedLib mod.dynlibName mod.dynlibFile objJobs libJobs
    mod.weakLinkArgs mod.linkArgs (plugin := true)

/--
Link just the selected module and its imports. In contrast to a module plugin, the
bundle is loaded as a dynlib so that Lean runs initializers in the usual import order.
-/
def Module.recBuildBundle (mod : Module) : FetchM (Job Dynlib) :=
  withRegisterJob s!"{mod.name}:bundle" <| withCurrPackage mod.pkg do
  let mods := (← (← mod.transImports.fetch).await).push mod
  let mut objJobs := #[]
  let mut libJobs := #[]
  let mut libs := NameSet.empty
  let mut pkgs := NameSet.empty
  for imp in mods do
    if imp.lib.shouldPrecompile then
      unless libs.contains imp.lib.name do
        libs := libs.insert imp.lib.name
        libJobs := libJobs.push (← imp.lib.shared.fetch)
      continue
    for facet in imp.nativeFacets true do
      objJobs := objJobs.push (← facet.fetch imp)
    unless libs.contains imp.lib.name do
      libs := libs.insert imp.lib.name
      for obj in imp.lib.moreLinkObjs do
        objJobs := objJobs.push (← obj.fetchIn imp.pkg)
      for lib in imp.lib.moreLinkLibs do
        libJobs := libJobs.push (← lib.fetchIn imp.pkg)
    unless pkgs.contains imp.pkg.keyName do
      pkgs := pkgs.insert imp.pkg.keyName
      for lib in imp.pkg.externLibs do
        libJobs := libJobs.push (← lib.dynlib.fetch)
  let name := mod.dynlibName ++ "_bundle"
  buildLeanSharedLib name (mod.pkg.leanLibDir / s!"{name}.{sharedLibExt}") objJobs libJobs
    mod.weakLinkArgs mod.linkArgs

/-- The `ModuleFacetConfig` for the builtin `bundleFacet`. -/
public def Module.bundleFacetConfig : ModuleFacetConfig bundleFacet :=
  mkFacetJobConfig recBuildBundle

/-- The `ModuleFacetConfig` for the builtin `dynlibFacet`. -/
public def Module.dynlibFacetConfig : ModuleFacetConfig dynlibFacet :=
  mkFacetJobConfig recBuildDynlib

/--
A name-configuration map for the initial set of
Lake module facets (e.g., `imports`, `c`, `o`, `dynlib`).
-/
public def Module.initFacetConfigs : DNameMap ModuleFacetConfig :=
  DNameMap.empty
  |>.insert inputFacet inputFacetConfig
  |>.insert leanFacet leanFacetConfig
  |>.insert headerFacet headerFacetConfig
  |>.insert importsFacet importsFacetConfig
  |>.insert transImportsFacet transImportsFacetConfig
  |>.insert precompileImportsFacet precompileImportsFacetConfig
  |>.insert importInfoFacet importInfoFacetConfig
  |>.insert elabImportInfoFacet elabImportInfoFacetConfig
  |>.insert presetupFacet presetupFacetConfig
  |>.insert setupFacet setupFacetConfig
  |>.insert depTraceFacet depTraceFacetConfig
  |>.insert depHashFacet depHashFacetConfig
  |>.insert depsFacet depsFacetConfig
  |>.insert leanArtsFacet leanArtsFacetConfig
  |>.insert elabArtsFacet elabArtsFacetConfig
  |>.insert irArtsFacet irArtsFacetConfig
  |>.insert importArtsFacet importArtsFacetConfig
  |>.insert importAllArtsFacet importAllArtsFacetConfig
  |>.insert exportInfoFacet exportInfoFacetConfig
  |>.insert irSigExportInfoFacet irSigExportInfoFacetConfig
  |>.insert metaExportInfoFacet metaExportInfoFacetConfig
  |>.insert ltarFacet ltarFacetConfig
  |>.insert oleanFacet oleanFacetConfig
  |>.insert oleanServerFacet oleanServerFacetConfig
  |>.insert oleanPrivateFacet oleanPrivateFacetConfig
  |>.insert ileanFacet ileanFacetConfig
  |>.insert irSigFacet irSigFacetConfig
  |>.insert irFacet irFacetConfig
  |>.insert cFacet cFacetConfig
  |>.insert bcFacet bcFacetConfig
  |>.insert coFacet coFacetConfig
  |>.insert coExportFacet coExportFacetConfig
  |>.insert coNoExportFacet coNoExportFacetConfig
  |>.insert bcoFacet bcoFacetConfig
  |>.insert oFacet oFacetConfig
  |>.insert oExportFacet oExportFacetConfig
  |>.insert oNoExportFacet oNoExportFacetConfig
  |>.insert linkInfoExportFacet linkInfoExportFacetConfig
  |>.insert linkInfoNoExportFacet linkInfoNoExportFacetConfig
  |>.insert dynlibFacet dynlibFacetConfig
  |>.insert bundleFacet bundleFacetConfig

@[inherit_doc Module.initFacetConfigs]
public abbrev initModuleFacetConfigs := Module.initFacetConfigs

/-! ## Top-Level Builds
Definitions to support `lake setup-file` and `lake lean` builds.
-/

/--
Computes the module setup of a workspace module being edited by the Lean language server,
building its imports and other dependencies. Used by `lake setup-file`.

The import artifacts also cover modules that are reachable only through private imports.

Due to its exclusive use as a top-level build, it does not construct a proper trace state.
-/
def setupEditedModule
  (mod : Module) (header : ModuleHeader)
: FetchM (Job ModuleSetup) := do
  let extraDepJob ← mod.lib.extraDep.fetch
  let directImports ← header.imports.mapM fun imp => do
    return ⟨imp, ← findModule? imp.module⟩
  let fileName := mod.relLeanFile.toString
  let localImports := directImports.filterMap (·.module?)
  let impInfoJob ← fetchImportInfo fileName mod.pkg.keyName mod.name header
    (allowNonModules := mod.allowNonModules)
  let precompileImports ←
    if mod.shouldPrecompileImports then
      (← computeTransImportsAux fileName localImports).await
    else
      (← computePrecompileImportsAux fileName localImports).await
  let impLibsJob ← Job.collectArray (traceCaption := "import dynlibs") <$>
    mod.fetchImportLibs precompileImports mod.shouldPrecompile mod.shouldPrecompileImports
  let externLibsJob ← Job.collectArray (traceCaption := "package external libraries") <$>
    if mod.shouldPrecompileImports then mod.pkg.externLibs.mapM (·.dynlib.fetch) else pure #[]
  let dynlibsJob ← mod.dynlibs.fetchIn mod.pkg "module dynlibs"
  let pluginsJob ← mod.plugins.fetchIn mod.pkg "module plugins"
  extraDepJob.bindM (sync := true) fun _ => do
  impInfoJob.bindM (sync := true) fun info => do
  impLibsJob.bindM (sync := true) fun impLibs => do
  externLibsJob.bindM (sync := true) fun externLibs => do
  dynlibsJob.bindM (sync := true) fun dynlibs => do
  pluginsJob.mapM fun plugins => do
    let {dynlibs, plugins} ← computeModuleDeps impLibs externLibs dynlibs plugins
    let transImpArts ←
      fetchTransImportArts directImports info.directArts
        (importLevel header.isModule (inServer := true))
    return {
      name := mod.name
      package? := mod.pkg.id?
      isModule := header.isModule
      imports? := none
      importArts := transImpArts
      dynlibs := dynlibs.map (·.path)
      plugins := plugins.map (·.path)
      options := mod.serverOptions
    }

/--
Computes the module setup of Lean code external to the workspace,
building its imports and other dependencies.

This is used by `lake setup-file` to configure modules for the Lean server and by `lake lean`
to build the dependencies of the file and generate the data for `lean --setup`.

When `inServer` is true, the import artifacts also cover modules that are reachable only through
private imports. This is because the language server needs their IR.

Due to its exclusive use as a top-level build, it does not construct a proper trace state.
-/
def setupExternalModule
  (fileName : String) (header : ModuleHeader) (leanOpts : LeanOptions) (inServer : Bool)
: FetchM (Job ModuleSetup) := do
  let root ← getRootPackage
  let extraDepJob ← root.extraDep.fetch
  let imports ← header.imports.mapM fun imp => do
    return ⟨imp, ← findModule? imp.module⟩
  let localImports := imports.filterMap (·.module?)
  let impInfoJob ← fetchImportInfo fileName .anonymous .anonymous header
  let precompileImports ← (← computePrecompileImportsAux fileName localImports).await
  let impLibsJob ← fetchImportLibs precompileImports
  let externLibsJob ← Job.collectArray <$>
    if root.precompileModules then root.externLibs.mapM (·.dynlib.fetch) else pure #[]
  let dynlibsJob ← root.dynlibs.fetchIn root
  let pluginsJob ← root.plugins.fetchIn root
  extraDepJob.bindM (sync := true) fun _ =>
  impInfoJob.bindM (sync := true) fun info =>
  impLibsJob.bindM (sync := true) fun impLibs =>
  dynlibsJob.bindM (sync := true) fun dynlibs =>
  pluginsJob.bindM (sync := true) fun plugins =>
  externLibsJob.mapM fun externLibs => do
    let {dynlibs, plugins} ← computeModuleDeps impLibs externLibs dynlibs plugins
    let transImpArts ←
      fetchTransImportArts imports info.directArts (importLevel header.isModule inServer)
    return {
      name := `_unknown
      isModule := header.isModule
      imports? := none
      importArts := transImpArts
      dynlibs := dynlibs.map (·.path)
      plugins := plugins.map (·.path)
      options := leanOpts
    }

/--
Computes the module setup of edited Lean code for the Lean language server,
building its imports and other dependencies. Used by `lake setup-file`.

Due to its exclusive use as a top-level build, it does not construct a proper trace state.
-/
public def setupServerModule
  (fileName : String) (path : FilePath) (header? : Option ModuleHeader)
: FetchM (Job ModuleSetup) :=
  withRegisterJob s!"setup-file {fileName}" do
  let header ← header?.getDM do
    Lean.parseImports' (← IO.FS.readFile path) fileName
  if let some mod ← findModuleBySrc? path then
    logVerbose s!"file identified as module: {mod.name}"
    setupEditedModule mod header
  else
    setupExternalModule fileName header (← getServerOptions) (inServer := true)

/--
Computes the arguments required to evaluate the Lean file with `lean`,
building its imports and other dependencies. Used by `lake lean`.

Due to its exclusive use as a top-level build, it does not construct a proper trace state.
-/
public def prepareLeanCommand
  (leanFile : FilePath) (moreArgs : Array String := #[])
: FetchM (Job IO.Process.SpawnArgs) :=
  withRegisterJob s!"prepare lean {leanFile}" do
  let some path ← resolvePath? leanFile
    | error s!"file not found: {leanFile}"
  if let some mod ← findModuleBySrc? path then
    logVerbose s!"file identified as module: {mod.name}"
    let setupJob ← mod.setup.fetch
    setupJob.mapM (sync := true) fun setup => do
      mkSpawnArgs path setup mod.leanArgs
  else
    let header ← Lean.parseImports' (← IO.FS.readFile path) leanFile.toString
    let setupJob ←
      setupExternalModule leanFile.toString header (← getLeanOptions) (inServer := false)
    setupJob.mapM (sync := true) fun setup => do
      mkSpawnArgs path setup (← getLeanArgs)
where
  mkArgs leanFile setup cfgArgs := do
    let args := cfgArgs.push leanFile.toString
    let (h, setupFile) ← IO.FS.createTempFile
    let contents := (toJson setup).compress
    logVerbose s!"module setup: {contents}"
    h.putStr contents
    let args := args ++ #["--setup", setupFile.toString]
    return args
  mkSpawnArgs leanFile setup cfgArgs := do
    let args ← mkArgs leanFile setup cfgArgs
    let spawnArgs : IO.Process.SpawnArgs := {
      args := args ++ moreArgs
      cmd := (← getLean).toString
      env := (← getAugmentedEnv)
    }
    logVerbose (mkCmdLog spawnArgs)
    return spawnArgs
