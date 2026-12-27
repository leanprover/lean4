/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Attributes

public section

namespace Lean

namespace ScopedEnvExtension

inductive Entry (α : Type) where
  | global : α → Entry α
  | scoped : Name → α → Entry α

structure State (σ : Type) where
  /--
  The state in effect. The imported state of a simple extension is computed on first access; see
  `SimpleScopedEnvExtension.Descr.importGlobals?`.
  -/
  state        : Thunk σ
  activeScopes : NameSet := {}
  delimitsLocal : Bool := true -- used for implementing `end_local_scope`.
  /--
  Whether this state may differ from the enclosing scope's state because of changes made since this
  scope was pushed: local entries, entries of namespaces activated in this scope, and
  `ScopedEnvExtension.modifyState`. Popping a scope with this flag set bumps the generation to a
  fresh value (see `PersistentEnvExtensionDescrCore.trackGen`) and, for an extension with
  `logWrites`, logs `scopeChangedDecls`. Only tracked for extensions with
  `Descr.tracksScopes`.
  -/
  scopeChanged : Bool := false
  /--
  The declarations of the entries added since this scope was pushed, which popping it removes again;
  collected only for extensions with `Descr.entryDecl?`.
  -/
  scopeChangedDecls : Array Name := #[]

/-- Applies `f` to the state in effect. -/
def State.modify (s : State σ) (f : σ → σ) : State σ :=
  { s with state := .pure (f s.state.get) }

structure ScopedEntries (β : Type) where
  map : SMap Name (PArray β) := {}
  deriving Inhabited
structure StateStack (α : Type) (β : Type) (σ : Type) where
  stateStack    : List (State σ) := {}
  scopedEntries : ScopedEntries β := {}
  newEntries    : List (Entry α) := []
  deriving Inhabited

/--
Adds the global entries of the imported modules, given in module order, one by one to `mkInitial`;
the default of `Descr.importGlobals`.
-/
def addImportedGlobals (mkInitial : IO σ) (ofOLeanEntry : σ → α → ImportM β)
    (addImportedEntry : σ → β → σ) (as : Array (Array (Entry α))) : ImportM σ := do
  let mut s ← mkInitial
  for a in as do
    if a.isEmpty then continue
    for e in a do
      if let .global a := e then
        s := addImportedEntry s (← ofOLeanEntry s a)
  return s

structure Descr (α : Type) (β : Type) (σ : Type) where
  name           : Name := by exact decl_name%
  mkInitial      : IO σ
  ofOLeanEntry   : σ → α → ImportM β
  toOLeanEntry   : β → α
  addEntry       : σ → β → σ
  /-- Adds a global entry of an imported module. -/
  addImportedEntry : σ → β → σ := addEntry
  finalizeImport : σ → σ := id
  exportEntry?   : Environment → α → OLeanEntries (Option α) := fun _ a => .uniform (some a)
  /-- See `PersistentEnvExtensionDescrCore.trackGen`. -/
  trackGen : Bool := false
  /-- See `EnvExtension.logWrites`. -/
  logWrites : Bool := false
  /--
  The declaration an entry is about. Required with `logWrites`: adding an entry and scope
  operations adding or removing entries log their declarations (`Environment.logDeclChange`).
  -/
  entryDecl? : Option (β → Name) := none
  /--
  Creates the initial state at import from the global entries of all imported modules, which are
  given in module order. The default adds them one by one to `mkInitial` using `ofOLeanEntry` and
  `addImportedEntry`. Environments without imports start from `mkInitial`.
  -/
  importGlobals : Array (Array (Entry α)) → ImportM σ :=
    addImportedGlobals mkInitial ofOLeanEntry addImportedEntry

/--
Whether scope operations that change the effective state must be recorded like content changes;
see `State.scopeChanged`.
-/
def Descr.tracksScopes (descr : Descr α β σ) : Bool :=
  descr.trackGen || descr.logWrites

/-- Notes on `s` that the entry `b` was added to it; see `State.scopeChanged`. -/
def Descr.noteScopeChange (descr : Descr α β σ) (s : State σ) (b : β) : State σ :=
  if descr.tracksScopes then
    { s with
      scopeChanged := true
      scopeChangedDecls := match descr.entryDecl? with
        | some decl => s.scopeChangedDecls.push (decl b)
        | none      => s.scopeChangedDecls }
  else
    s

instance [Inhabited α] : Inhabited (Descr α β σ) where
  default := {
    name         := default
    mkInitial    := default
    ofOLeanEntry := default
    toOLeanEntry := default
    addEntry     := fun s _ => s
  }

def mkInitial (descr : Descr α β σ) : IO (StateStack α β σ) :=
  return { stateStack := [ { state := .pure (← descr.mkInitial ) } ] }

def ScopedEntries.insert (scopedEntries : ScopedEntries β) (ns : Name) (b : β) : ScopedEntries β :=
  match scopedEntries.map.find? ns with
  | none    => { map := scopedEntries.map.insert ns <| ({} : PArray β).push b }
  | some bs => { map := scopedEntries.map.insert ns <| bs.push b }

def addImportedFn (descr : Descr α β σ) (as : Array (Array (Entry α))) : ImportM (StateStack α β σ) := do
  let mut s ← descr.importGlobals as
  let mut scopedEntries : ScopedEntries β := {}
  for a in as do
    if a.isEmpty then continue
    for e in a do
      if let Entry.scoped ns a := e then
        let b ← descr.ofOLeanEntry s a
        scopedEntries := scopedEntries.insert ns b
  s := descr.finalizeImport s
  return { stateStack := [ { state := .pure s } ], scopedEntries := scopedEntries }

/--
Variant of `addImportedFn` for simple extensions without `SimpleScopedEnvExtension.Descr.importGlobals?`
that adds the global entries only when the state is first accessed.
-/
private def addImportedFnLazy (initial : σ) (addImportedEntry : σ → α → σ) (finalizeImport : σ → σ)
    (as : Array (Array (Entry α))) : ImportM (StateStack α α σ) := do
  let state := Thunk.mk fun _ =>
    finalizeImport <| as.foldl (init := initial) fun s a =>
      a.foldl (init := s) fun
        | s, .global a => addImportedEntry s a
        | s, .scoped .. => s
  let mut scopedEntries : ScopedEntries α := {}
  for a in as do
    if a.isEmpty then continue
    for e in a do
      if let Entry.scoped ns a := e then
        scopedEntries := scopedEntries.insert ns a
  return { stateStack := [ { state } ], scopedEntries := scopedEntries }

def addEntryFn (descr : Descr α β σ) (s : StateStack α β σ) (e : Entry β) : StateStack α β σ :=
  match s with
  | { stateStack := stateStack, scopedEntries := scopedEntries, newEntries := newEntries } =>
    match e with
    | Entry.global b => {
        scopedEntries := scopedEntries
        newEntries    := (Entry.global (descr.toOLeanEntry b)) :: newEntries
        stateStack    := stateStack.map (·.modify (descr.addEntry · b))
      }
    | Entry.«scoped» ns b =>
      {
        scopedEntries := scopedEntries.insert ns b
        newEntries    := (Entry.«scoped» ns (descr.toOLeanEntry b)) :: newEntries
        stateStack    := stateStack.map fun s =>
          if s.activeScopes.contains ns then
            descr.noteScopeChange (s.modify (descr.addEntry · b)) b
          else
            s
      }

def exportEntriesFn (descr : Descr α β σ) (env : Environment) (s : StateStack α β σ) : OLeanEntries (Array (Entry α)) := Id.run do
  let mut exported : Array (Entry α) := #[]
  let mut server   : Array (Entry α) := #[]
  let mut priv     : Array (Entry α) := #[]
  for entry in s.newEntries.toArray.reverse do
    match entry with
    | .global e =>
      let r := descr.exportEntry? env e
      if let some e := r.exported then exported := exported.push (.global e)
      if let some e := r.server   then server   := server.push   (.global e)
      if let some e := r.private  then priv     := priv.push     (.global e)
    | .scoped ns e =>
      let r := descr.exportEntry? env e
      if let some e := r.exported then exported := exported.push (.scoped ns e)
      if let some e := r.server   then server   := server.push   (.scoped ns e)
      if let some e := r.private  then priv     := priv.push     (.scoped ns e)
  return { exported, server, «private» := priv }

end ScopedEnvExtension

open ScopedEnvExtension

structure ScopedEnvExtension (α : Type) (β : Type) (σ : Type) where
  descr : Descr α β σ
  ext   : PersistentEnvExtension (Entry α) (Entry β) (StateStack α β σ)
  deriving Inhabited

builtin_initialize scopedEnvExtensionsRef : IO.Ref (Array (ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) ← IO.mkRef #[]

private unsafe def registerScopedEnvExtensionCoreUnsafe (descr : Descr α β σ)
    (addImported : Array (Array (Entry α)) → ImportM (StateStack α β σ)) :
    IO (ScopedEnvExtension α β σ) := do
  if descr.logWrites && descr.entryDecl?.isNone then
    throw <| IO.userError s!"scoped environment extension `{descr.name}` with `logWrites` \
      must set `entryDecl?`"
  let ext ← registerPersistentEnvExtension {
    name            := descr.name
    mkInitial       := mkInitial descr
    addImportedFn   := addImported
    addEntryFn      := addEntryFn descr
    exportEntriesFnEx := exportEntriesFn descr
    statsFn         := fun s => format "number of local entries: " ++ format s.newEntries.length
    -- We restrict addition of global and `scoped` entries to the main thread but allow addition of
    -- scopes and local entries in any thread, which are visible only in that thread (see uses of
    -- `AsyncMode.local` below). Allowing the latter is important for tactics such as -- `classical`
    -- or `open in`.
    asyncMode       := .mainOnly
    trackGen        := descr.trackGen
    logWrites       := descr.logWrites
  }
  let ext := { descr := descr, ext := ext : ScopedEnvExtension α β σ }
  scopedEnvExtensionsRef.modify fun exts => exts.push (unsafeCast ext)
  return ext

/-- Registers a scoped environment extension that creates its imported state using `addImported`. -/
@[implemented_by registerScopedEnvExtensionCoreUnsafe]
private opaque registerScopedEnvExtensionCore (descr : Descr α β σ)
    (addImported : Array (Array (Entry α)) → ImportM (StateStack α β σ)) :
    IO (ScopedEnvExtension α β σ)

def registerScopedEnvExtension (descr : Descr α β σ) : IO (ScopedEnvExtension α β σ) :=
  registerScopedEnvExtensionCore descr (addImportedFn descr)

/--
Applies a scope-stack operation `f`. `changed` must be set exactly when `f` changes the state in
effect (see `State.scopeChanged`), with `changedDecls` the declarations of the entries it adds or
removes. For extensions with `Descr.tracksScopes` this is recorded like a content change: the
generation of a generation-tracked extension is bumped, and one with `logWrites` logs
`changedDecls`.
-/
private def ScopedEnvExtension.modifyScopes (ext : ScopedEnvExtension α β σ) (env : Environment)
    (changed : Bool) (f : StateStack α β σ → StateStack α β σ) (changedDecls : Array Name := #[]) :
    Environment :=
  let record := changed && ext.descr.tracksScopes
  let env := if record && ext.descr.logWrites then
    changedDecls.foldl Environment.logDeclChange env
  else env
  -- unlogged: logged above if the state in effect changes
  ext.ext.modifyState (asyncMode := .local) (bumpGen := record) (log := .unlogged) env f

def ScopedEnvExtension.pushScope (ext : ScopedEnvExtension α β σ) (env : Environment) : Environment :=
  -- the new scope starts as a copy of the current state
  ext.modifyScopes env (changed := false) fun s =>
    match s.stateStack with
    | [] => s
    | state :: stack => { s with stateStack :=
      { state with delimitsLocal := true, scopeChanged := false, scopeChangedDecls := #[] } ::
        state :: stack }

def ScopedEnvExtension.popScope (ext : ScopedEnvExtension α β σ) (env : Environment) :
    Environment := Id.run do
  let top :: state₂ :: stack := (ext.ext.getState (asyncMode := .local) env).stateStack | return env
  ext.modifyScopes env (changed := top.scopeChanged) (changedDecls := top.scopeChangedDecls)
    fun s => { s with stateStack := state₂ :: stack }

/-- Modifies `delimitsLocal` flag to `false` on the top `depth` entries of the state stack,
to turn off delimiting of local entries across multiple implicit scope levels
(e.g. those introduced by compound `namespace A.B.C` expansions).
-/
def ScopedEnvExtension.setDelimitsLocal (ext : ScopedEnvExtension α β σ) (env : Environment) (depth : Nat) : Environment :=
  -- only affects where later local entries go
  ext.modifyScopes env (changed := false) fun s =>
    {s with stateStack := go depth s.stateStack}
where
  go : Nat → List (State σ) → List (State σ)
    | 0, stack => stack
    | _, [] => []
    | n + 1, state :: stack => {state with delimitsLocal := false} :: go n stack

/-- How to log a write of `b`. -/
@[inline] private def ScopedEnvExtension.writeLog (ext : ScopedEnvExtension α β σ) (b : β) :
    EnvExtension.WriteLog :=
  -- NOTE: `Descr.entryDecl?` is set whenever `logWrites` is, and without
  -- `logWrites` the named declaration is ignored.
  .decl (if let some decl := ext.descr.entryDecl? then decl b else .anonymous)

def ScopedEnvExtension.addEntry (ext : ScopedEnvExtension α β σ) (env : Environment) (b : β) : Environment :=
  ext.ext.addEntry (log := ext.writeLog b) env (Entry.global b)

def ScopedEnvExtension.addScopedEntry (ext : ScopedEnvExtension α β σ) (env : Environment) (namespaceName : Name) (b : β) : Environment :=
  ext.ext.addEntry (log := ext.writeLog b) env (Entry.«scoped» namespaceName b)

/-- The following function is used to implement `end_local_scope` command.

By default, all states have `delimitsLocal` set to `true`, and the following code modifies only the top element of the stack.
If the top element’s `delimitsLocal` is `false`, the function instead traverses down the stack until it reaches the first state where `delimitsLocal` is `true`.
Intuitively, `delimitsLocal` of each `State` determines whether local entries are delimited. When set to false, it allows traversal through implicit scopes where local entries are not delimited.
-/
def stateStackModify (ext : ScopedEnvExtension α β σ) (states : List (State σ)) (b : β) : List (State σ) :=
  match states with
  | [] => states
  | top :: states =>
    let top := ext.descr.noteScopeChange (top.modify (ext.descr.addEntry · b)) b
    let bot := if top.delimitsLocal then states else stateStackModify ext states b
    top :: bot

def ScopedEnvExtension.addLocalEntry (ext : ScopedEnvExtension α β σ) (env : Environment) (b : β) : Environment :=
  ext.ext.modifyState (asyncMode := .local) (log := ext.writeLog b) env fun s =>
    {s with stateStack := stateStackModify ext s.stateStack b}

def ScopedEnvExtension.addCore (env : Environment) (ext : ScopedEnvExtension α β σ) (b : β) (kind : AttributeKind) (namespaceName : Name) : Environment :=
  match kind with
  | AttributeKind.global => ext.addEntry env b
  | AttributeKind.local  => ext.addLocalEntry env b
  | AttributeKind.scoped => ext.addScopedEntry env namespaceName b

def ScopedEnvExtension.add [Monad m] [MonadResolveName m] [MonadEnv m] (ext : ScopedEnvExtension α β σ) (b : β) (kind := AttributeKind.global) : m Unit := do
  let ns ← getCurrNamespace
  modifyEnv (ext.addCore · b kind ns)

/-- Returns the state in effect. For `genRecorded`, see `EnvExtension.getState`. -/
def ScopedEnvExtension.getState [Inhabited σ] (ext : ScopedEnvExtension α β σ)
    (env : Environment) (asyncMode := ext.ext.toEnvExtension.asyncMode)
    (genRecorded := false) : σ :=
  match ext.ext.getState (asyncMode := asyncMode) (genRecorded := genRecorded) env |>.stateStack with
  | top :: _ => top.state.get
  | _        => unreachable!

def ScopedEnvExtension.activateScoped (ext : ScopedEnvExtension α β σ) (env : Environment)
    (namespaceName : Name) : Environment := Id.run do
  let s := ext.ext.getState (asyncMode := .local) env
  let top :: stack := s.stateStack | return env
  if top.activeScopes.contains namespaceName then
    return env
  let activeScopes := top.activeScopes.insert namespaceName
  let bs? := s.scopedEntries.map.find? namespaceName
  let top := if let some bs := bs? then
    bs.foldl (init := { top with activeScopes, delimitsLocal := true }) fun top b =>
      ext.descr.noteScopeChange (top.modify (ext.descr.addEntry · b)) b
  else
    { top with activeScopes }
  let decls := match bs?, ext.descr.entryDecl? with
    | some bs, some decl => bs.foldl (init := #[]) fun ds b => ds.push (decl b)
    | _, _ => #[]
  ext.modifyScopes env (changed := bs?.isSome) (changedDecls := decls) fun s =>
    { s with stateStack := top :: stack }

def ScopedEnvExtension.modifyState (ext : ScopedEnvExtension α β σ) (env : Environment) (f : σ → σ) : Environment :=
  ext.ext.modifyState env fun s =>
    match s.stateStack with
    | top :: stack =>
      let scopeChanged := top.scopeChanged || ext.descr.tracksScopes
      { s with stateStack := { top.modify f with scopeChanged } :: stack }
    | _ => s

def pushScope [Monad m] [MonadEnv m] [MonadLiftT (ST IO.RealWorld) m] : m Unit := do
  for ext in (← scopedEnvExtensionsRef.get) do
    modifyEnv fun env => if ext.ext.toEnvExtension.hasState env then ext.pushScope env else env

def popScope [Monad m] [MonadEnv m] [MonadLiftT (ST IO.RealWorld) m] : m Unit := do
  for ext in (← scopedEnvExtensionsRef.get) do
    modifyEnv fun env => if ext.ext.toEnvExtension.hasState env then ext.popScope env else env

/-- Used to implement `end_local_scope` command, that disables delimiting local entries of ScopedEnvExtension
across `depth` scope levels.
-/
def setDelimitsLocal [Monad m] [MonadEnv m] [MonadLiftT (ST IO.RealWorld) m] (depth : Nat) : m Unit := do
  for ext in (← scopedEnvExtensionsRef.get) do
    modifyEnv fun env => if ext.ext.toEnvExtension.hasState env then ext.setDelimitsLocal env depth else env

def activateScoped [Monad m] [MonadEnv m] [MonadLiftT (ST IO.RealWorld) m] (namespaceName : Name) : m Unit := do
  for ext in (← scopedEnvExtensionsRef.get) do
    modifyEnv fun env => if ext.ext.toEnvExtension.hasState env then ext.activateScoped env namespaceName else env

abbrev SimpleScopedEnvExtension (α : Type) (σ : Type) := ScopedEnvExtension α α σ

structure SimpleScopedEnvExtension.Descr (α : Type) (σ : Type) where
  name           : Name := by exact decl_name%
  addEntry       : σ → α → σ
  /-- See `ScopedEnvExtension.Descr.addImportedEntry`. -/
  addImportedEntry : σ → α → σ := addEntry
  initial        : σ
  finalizeImport : σ → σ := id
  exportEntry?   : Environment → α → OLeanEntries (Option α) := fun _ a => .uniform (some a)
  /-- See `PersistentEnvExtensionDescrCore.trackGen`. -/
  trackGen : Bool := false
  /-- See `EnvExtension.logWrites`. -/
  logWrites : Bool := false
  /-- See `ScopedEnvExtension.Descr.entryDecl?`. -/
  entryDecl? : Option (α → Name) := none
  /--
  Creates the initial state at import from the global entries of all imported modules, which are
  given in module order; `finalizeImport` is applied to the result. If `none`, the entries are added
  one by one to `initial` using `addImportedEntry`, and only when the state is first read or
  modified in the importing module.
  -/
  importGlobals? : Option (Array (Array (Entry α)) → ImportM σ) := none

def registerSimpleScopedEnvExtension (descr : SimpleScopedEnvExtension.Descr α σ) : IO (SimpleScopedEnvExtension α σ) := do
  let coreDescr : ScopedEnvExtension.Descr α α σ := {
    name           := descr.name
    mkInitial      := return descr.initial
    addEntry       := descr.addEntry
    addImportedEntry := descr.addImportedEntry
    toOLeanEntry   := id
    ofOLeanEntry   := fun _ a => return a
    finalizeImport := descr.finalizeImport
    exportEntry?   := descr.exportEntry?
    trackGen       := descr.trackGen
    logWrites      := descr.logWrites
    entryDecl?     := descr.entryDecl?
  }
  match descr.importGlobals? with
  | some importGlobals => registerScopedEnvExtension { coreDescr with importGlobals }
  | none =>
    registerScopedEnvExtensionCore coreDescr
      (addImportedFnLazy descr.initial descr.addImportedEntry descr.finalizeImport)

/--
Registers a simple scoped environment extension (see `registerSimpleScopedEnvExtension`) whose
imported global entries are added using per-module summaries instead of one by one.

When a module is exported, `build` summarizes the global entries it exports at each olean level, if
any; the summaries are stored by a separate persistent extension. On import, `addImported` adds the
global entries of all imported modules to the initial state, given in module order, each with its
entries and its summary (`none` for modules without global entries).
-/
def registerSimpleScopedEnvExtensionWithSummaries {ι : Type}
    (descr : SimpleScopedEnvExtension.Descr α σ) (build : Environment → Array α → ι)
    (addImported : σ → Array (Option ι × Array (Entry α)) → ImportM σ) :
    IO (SimpleScopedEnvExtension α σ) := do
  let summaryName := descr.name ++ `moduleSummary
  let ext ← registerSimpleScopedEnvExtension { descr with
    importGlobals? := some fun as => do
      -- Looked up by name, as referencing the summary extension from here would create a cycle
      -- through the export function below, which the compactor cannot save (e.g. in
      -- `--incr-header-save` snapshots).
      let some summaryExt := (← persistentEnvExtensionsRef.get).find? (·.name == summaryName)
        | throw <| .userError s!"summary extension '{summaryName}' is not registered"
      let env := (← read).env
      /- Read the summary table once to avoid looking up the extension state for each module.
         During import there is only one environment branch, so `asyncMode := .local` reads
         the same entries as `getModuleEntries` at level `.exported`. -/
      let summaries := (summaryExt.toEnvExtension.getState env (asyncMode := .local)).importedEntries
      addImported descr.initial <| as.mapIdx fun i a =>
        let summary? : Option EnvExtensionEntry := summaries[i]![0]?
        if summary?.isNone && a.isEmpty then
          (none, #[])
        else
          ((unsafe unsafeCast summary? : Option ι), a) }
  let _ : PersistentEnvExtension ι Unit Unit ← registerPersistentEnvExtension {
    name := summaryName
    mkInitial := pure ()
    addImportedFn := fun _ => pure ()
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun env _ =>
      let es := exportEntriesFn ext.descr env (ext.ext.getState env)
      let summarize (es : Array (Entry α)) :=
        let globals := es.filterMap fun | .global e => some e | _ => none
        if globals.isEmpty then #[] else #[build env globals]
      { exported := summarize es.exported, server := summarize es.server
        «private» := summarize es.private }
  }
  return ext

end Lean
