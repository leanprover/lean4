/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Compiler.IR.Format
public import Lean.Compiler.ExportAttr
public import Lean.Compiler.LCNF.PublicDeclsExt
import Lean.Compiler.InitAttr
import all Lean.Compiler.ModPkgExt
import Init.Data.Format.Macro
import Lean.Compiler.LCNF.Basic

public section

namespace Lean.IR

inductive LogEntry where
  | step (cls : Name) (decls : Array Decl)
  | message (msg : Format)

namespace LogEntry
protected def fmt : LogEntry → Format
  | step cls decls => Format.bracket "[" (format cls) "]" ++ decls.foldl (fun fmt decl => fmt ++ Format.line ++ format decl) Format.nil
  | message msg    => msg

instance : ToFormat LogEntry := ⟨LogEntry.fmt⟩
end LogEntry

abbrev Log := Array LogEntry

def Log.format (log : Log) : Format :=
  log.foldl (init := Format.nil) fun fmt entry =>
    f!"{fmt}{Format.line}{entry}"

def Log.toString (log : Log) : String :=
  log.format.pretty

abbrev CompilerM := CoreM

def log (entry : LogEntry) : CompilerM Unit :=
  addTrace `Compiler.IR m!"{entry}"

def tracePrefixOptionName := `trace.compiler.ir

private def isLogEnabledFor (opts : Options) (optName : Name) : Bool :=
  match opts.get? optName with
  | some (DataValue.ofBool v) => v
  | _     => opts.getBool tracePrefixOptionName

private def logDeclsAux (optName : Name) (cls : Name) (decls : Array Decl) : CompilerM Unit := do
  if isLogEnabledFor (← getOptions) optName then
    log (LogEntry.step cls decls)

@[inline] def logDecls (cls : Name) (decl : Array Decl) : CompilerM Unit :=
  logDeclsAux (tracePrefixOptionName ++ cls) cls decl

private def logMessageIfAux {α : Type} [ToFormat α] (optName : Name) (a : α) : CompilerM Unit := do
  if isLogEnabledFor (← getOptions) optName then
    log (LogEntry.message (format a))

@[inline] def logMessageIf {α : Type} [ToFormat α] (cls : Name) (a : α) : CompilerM Unit :=
  logMessageIfAux (tracePrefixOptionName ++ cls) a

@[inline] def logMessage {α : Type} [ToFormat α] (a : α) : CompilerM Unit :=
  logMessageIfAux tracePrefixOptionName a

abbrev DeclMap := PHashMap Name Decl

private abbrev declLt (a b : Decl) :=
  Name.quickLt a.name b.name

private abbrev sortDecls (decls : Array Decl) : Array Decl :=
  decls.qsort declLt

private abbrev findAtSorted? (decls : Array Decl) (declName : Name) : Option Decl :=
  let tmpDecl := Decl.extern declName #[] default default
  decls.binSearch tmpDecl declLt

builtin_initialize declMapExt : SimplePersistentEnvExtension Decl DeclMap ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun _ => {}
    addEntryFn    := fun s d => s.insert d.name d
    -- Store `meta` closure only in `.olean`, turn all other decls into opaque externs.
    -- Leave storing the remainder for `meta import` and server `#eval` to `exportIREntries` below.
    exportEntriesFnEx? := some fun env s entries =>
      let decls := entries.foldl (init := #[]) fun decls decl => decls.push decl
      let entries := sortDecls decls
      -- Do not save all IR even in .olean.private as it will be in .ir anyway
      .uniform <| if env.header.isModule then
        entries.filterMap fun d => do
          if isDeclMeta env d.name then
            return d
          guard <| Compiler.LCNF.isDeclPublic env d.name
          -- TODO: boxed `[extern]`s are created eagerly by lean but we need to see their IR in
          -- leanir. It would be nicer to make them part of standard `compileDecls` so they can be
          -- postponed like anyone else.
          if Compiler.LCNF.isBoxedName d.name && isExtern env d.name.getPrefix then
            return d
          -- Bodies of imported IR decls are not relevant for codegen, only interpretation
          match d with
          | .fdecl f xs ty b info =>
            if let some (.str _ s) := getExportNameFor? env f then
              return .extern f xs ty { entries := [.standard `all s] }
            else
              return .extern f xs ty { entries := [.opaque] }
          | d => some d
      else entries
    -- Written to on codegen environment branch but accessed from other elaboration branches when
    -- calling into the interpreter. We cannot use `async` as the IR declarations added may not
    -- share a name prefix with the top-level Lean declaration being compiled, e.g. from
    -- specialization.
    asyncMode     := .sync
    replay?       := some <| SimplePersistentEnvExtension.replayOfFilter (!·.contains ·.name) (fun s d => s.insert d.name d)
  }

/--
`DeclInfo.sorryDep?` of the public declarations of a module, whose IR is not exported with their
body and info (see `declMapExt`). This lets importing modules propagate `sorry` dependencies of
compiled code without loading the full IR.
-/
builtin_initialize sorryDepExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun _ => {}
    addEntryFn    := fun s (f, g) => s.insert f g
    exportEntriesFnEx? := some fun env _ entries =>
      -- Non-module files export the full IR.
      .uniform <| if env.header.isModule then
        entries.toArray.filter (Compiler.LCNF.isDeclPublic env ·.1)
          |>.qsort (fun a b => Name.quickLt a.1 b.1)
      else #[]
    asyncMode     := .sync
    replay?       := some <| SimplePersistentEnvExtension.replayOfFilter (!·.contains ·.1) (fun s (f, g) => s.insert f g)
  }

/-- Looks up the `sorryDep?` recorded for a declaration whose IR info may not be loaded. -/
def findRecordedSorryDep? (env : Environment) (declName : Name) : Option Name :=
  let findAtSorted? (entries : Array (Name × Name)) :=
    entries.binSearch (declName, declName) (fun a b => Name.quickLt a.1 b.1) |>.map (·.2)
  match env.getModuleIdxFor? declName with
  | some modIdx =>
    findAtSorted? (sorryDepExt.getModuleIREntries env modIdx) <|>
    findAtSorted? (sorryDepExt.getModuleEntries env modIdx) <|>
    -- Accessing the state blocks on all prior environment branches, so do so for imported
    -- declarations only in `leanir`, where the current module has a module index.
    if env.getModuleIdx? env.mainModule == some modIdx then
      (sorryDepExt.getState env).find? declName
    else none
  | none => (sorryDepExt.getState env).find? declName

@[export lean_ir_export_entries]
private def exportIREntries (env : Environment) : Array (Name × Array EnvExtensionEntry) :=
  let irDecls := declMapExt.getEntries env |>.foldl (init := #[]) fun decls decl => decls.push decl
  -- safety: cast to erased type
  let irEntries : Array EnvExtensionEntry := unsafe unsafeCast <| sortDecls irDecls

  -- save all initializers independent of meta/private. Non-meta initializers will only be used when
  -- .ir is actually loaded, and private ones iff visible.
  let initDecls : Array (Name × Name) :=
    (regularInitAttr.ext.exportEntriesFn env (regularInitAttr.ext.getState env)).private
  -- safety: cast to erased type
  let initDecls : Array EnvExtensionEntry := unsafe unsafeCast initDecls

  -- needed during initialization via interpreter
  let modPkg : Array (Option PkgId) := (modPkgExt.exportEntriesFn env (modPkgExt.getState env)).private
  -- safety: cast to erased type
  let modPkg : Array EnvExtensionEntry := unsafe unsafeCast modPkg

  #[(declMapExt.name, irEntries),
    (Lean.regularInitAttr.ext.name, initDecls),
    (modPkgExt.name, modPkg)]

def findEnvDecl (env : Environment) (declName : Name) : Option Decl :=
  Compiler.LCNF.findExtEntry? env declMapExt declName findAtSorted? (·.2.find?)

/-!
The interpreter passes the module of a declaration it has resolved as the module index plus one, or
zero for the current module.
-/

private def decodeModIdx (m : Nat) : Option ModuleIdx :=
  if m == 0 then none else some (m - 1 : Nat)

private def findInterpDeclAt (env : Environment) (modIdx? : Option ModuleIdx) (declName : Name) :
    Option Decl :=
  -- This function is never used in `leanir`, so no need for `findExtEntry?`
  match modIdx? with
  | some modIdx =>
    -- `meta import/import all` and additional server-mode IR
    findAtSorted? (declMapExt.getModuleIREntries env modIdx) declName <|>
    -- (closure of) `meta def`; will report `.extern`s for other `def`s so needs to come second
    findAtSorted? (declMapExt.getModuleEntries env modIdx) declName
  | none => declMapExt.getState env |>.find? declName

set_option compiler.exportBorrowAnnotation true in
/-- Finds a declaration by name alone; returns it with its encoded module. -/
@[export lean_ir_find_env_decl]
private def findInterpDecl (env : @& Environment) (declName : @& Name) : Option (Decl × Nat) :=
  let modIdx? := env.getModuleIdxFor? declName
  (findInterpDeclAt env modIdx? declName).map (·, modIdx?.elim 0 (·.toNat + 1))

set_option compiler.exportBorrowAnnotation true in
/--
Finds a declaration of the module named `mod`, as recorded at a call site. A module that is not
imported is the current one; its name may have changed since the call site was compiled
(`Environment.setMainModule`).
-/
@[export lean_ir_find_env_decl_in]
private def findInterpDeclIn (env : @& Environment) (mod : @& Name) (declName : @& Name) : Option (Decl × Nat) :=
  match env.getModuleIdx? mod with
  | some modIdx => (findInterpDeclAt env (some modIdx) declName).map (·, modIdx.toNat + 1)
  | none => (findInterpDeclAt env none declName).map (·, 0)

/--
The JIT bytecode of an IR function. `code` refers to `names` and `lits` by index; its format is
private to the JIT and tied to the Lean build that wrote it.
-/
structure JitBytecode where
  name : Name
  code : ByteArray := .empty
  names : Array Name := #[]
  lits : Array NonScalar := #[]
deriving Inhabited

/-- The JIT bytecode of the IR functions of the module, sorted by `Name.quickLt` on their names. -/
@[extern "lean_jit_export_bytecode"]
private opaque exportJitBytecode (env : @& Environment) (decls : @& Array Decl) : Array JitBytecode

builtin_initialize jitBytecodeExt : SimplePersistentEnvExtension JitBytecode Unit ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun _ => ()
    addEntryFn    := fun s _ => s
    exportEntriesFnEx? := some fun env _ _ =>
      .uniform <| exportJitBytecode env <| sortDecls <|
        declMapExt.getEntries env |>.foldl (init := #[]) fun decls decl => decls.push decl
    asyncMode     := .sync
  }

set_option compiler.exportBorrowAnnotation true in
/--
Finds the JIT bytecode of a declaration of the module named `mod`, or of the module declaring
`declName` if `mod` is anonymous.
-/
@[export lean_jit_find_bytecode]
private def findJitBytecode (env : @& Environment) (mod : @& Name) (declName : @& Name) : Option JitBytecode :=
  let modIdx? := if mod.isAnonymous then env.getModuleIdxFor? declName else env.getModuleIdx? mod
  modIdx?.bind fun modIdx =>
    (jitBytecodeExt.getModuleEntries env modIdx).binSearch { name := declName }
      (fun a b => Name.quickLt a.name b.name)

set_option compiler.exportBorrowAnnotation true in
/-- Finds the boxed version of a declaration of the given module, if any. -/
@[export lean_ir_find_env_decl_boxed_at]
private def findInterpDeclBoxedAt (env : @& Environment) (m : @& Nat) (declName : @& Name) : Option Decl :=
  findInterpDeclAt env (decodeModIdx m) (Compiler.LCNF.mkBoxedName declName)

set_option compiler.exportBorrowAnnotation true in
@[export lean_ir_get_symbol_stem_at]
private def getInterpSymbolStemAt (env : @& Environment) (m : @& Nat) (declName : @& Name) : String :=
  getSymbolStem env declName (decodeModIdx m)

set_option compiler.exportBorrowAnnotation true in
@[export lean_ir_get_module_name_at]
private def getModuleNameAt (env : @& Environment) (m : @& Nat) : Name :=
  (decodeModIdx m).bind (env.header.moduleNames[·]?) |>.getD .anonymous

set_option compiler.exportBorrowAnnotation true in
@[export lean_ir_get_regular_init_fn_name_at]
private def getInterpRegularInitFnNameAt (env : @& Environment) (m : @& Nat) (declName : @& Name) : Option Name :=
  getInitFnNameForCore? env regularInitAttr declName (decodeModIdx m)

set_option compiler.exportBorrowAnnotation true in
@[export lean_ir_get_init_fn_name_at]
private def getInterpInitFnNameAt (env : @& Environment) (m : @& Nat) (declName : @& Name) : Option Name :=
  let modIdx? := decodeModIdx m
  getInitFnNameForCore? env builtinInitAttr declName modIdx? <|>
    getInitFnNameForCore? env regularInitAttr declName modIdx?

set_option compiler.exportBorrowAnnotation true in
@[export lean_ir_get_export_name_at]
private def getInterpExportNameAt (env : @& Environment) (m : @& Nat) (declName : @& Name) : Option Name :=
  exportAttr.getParam? env declName (decodeModIdx m)

set_option compiler.exportBorrowAnnotation true in
@[export lean_has_compile_error]
private def hasCompileError (env : @& Environment) (constName : @& Name) : Bool :=
  match env.getModuleIdxFor? constName with
  | some _ => false  -- Compile errors in imports would have stopped the build before this point
  -- TODO: do we need to store failures as a separate state? Not if we make sure to only ever
  -- evaluate constants previously called `compileDecl` on.
  | none => !(declMapExt.getState env |>.contains constName)

def findDecl (n : Name) : CompilerM (Option Decl) :=
  return findEnvDecl (← getEnv) n

def containsDecl (n : Name) : CompilerM Bool :=
  return (← findDecl n).isSome

def getDecl (n : Name) : CompilerM Decl := do
  let (some decl) ← findDecl n | throwError s!"unknown declaration `{n}`"
  return decl

def findLocalDecl (n : Name) : CompilerM (Option Decl) :=
  return declMapExt.getState (← getEnv) |>.find? n

/-- Returns the list of IR declarations in reverse declaration order. -/
def getDecls (env : Environment) : List Decl :=
  declMapExt.getEntries env

def addDecl (decl : Decl) : CompilerM Unit := do
  modifyEnv (declMapExt.addEntry · decl)
  if let .fdecl (f := f) (info := { sorryDep? := some g, .. }) .. := decl then
    modifyEnv (sorryDepExt.addEntry · (f, g))

def addDecls (decls : Array Decl) : CompilerM Unit :=
  decls.forM addDecl

def findEnvDecl' (env : Environment) (n : Name) (decls : Array Decl) : Option Decl :=
  match decls.find? (fun decl => decl.name == n) with
  | some decl => some decl
  | none      => findEnvDecl env n

def findDecl' (n : Name) (decls : Array Decl) : CompilerM (Option Decl) :=
  return findEnvDecl' (← getEnv) n decls

def containsDecl' (n : Name) (decls : Array Decl) : CompilerM Bool := do
  if decls.any fun decl => decl.name == n then
    return true
  else
    containsDecl n

def getDecl' (n : Name) (decls : Array Decl) : CompilerM Decl := do
  let (some decl) ← findDecl' n decls | throwError s!"unknown declaration `{n}`"
  return decl

set_option compiler.exportBorrowAnnotation true in
@[export lean_decl_get_sorry_dep]
def getSorryDep (env : @& Environment) (declName : @& Name) : Option Name :=
  match findEnvDecl env declName with
  | some (.fdecl (info := { sorryDep? := some dep, .. }) ..) => some dep
  | _ => findRecordedSorryDep? env declName

/-- Returns additional names that compiler env exts may want to call `getModuleIdxFor?` on. -/
@[export lean_get_ir_extra_const_names]
private def getIRExtraConstNames (env : Environment) (level : OLeanLevel) (includeDecls := false) : Array Name :=
  let env := env.setExporting (level == .exported)
  declMapExt.getEntries env |>.toArray.map (·.name)
    |>.filter fun n => (includeDecls || !env.contains n) &&
      (level == .private || Compiler.LCNF.isDeclPublic env n || isDeclMeta env n)

end IR
end Lean
