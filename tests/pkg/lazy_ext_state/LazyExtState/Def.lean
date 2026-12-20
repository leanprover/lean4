import Lean
import LazyExtState.Counter

/-!
Registers a simple persistent and a simple scoped extension that count how often their imported
state is computed, and commands for adding entries to them.
-/

open Lean Elab Command

initialize persExt : SimplePersistentEnvExtension Nat (Array Nat) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as =>
      -- Registration calls this function once without any modules for the initial state.
      if as.isEmpty then #[] else
      let n := unsafe unsafeBaseIO (persImports.modifyGet fun n => (n + 1, n + 1))
      if n > 0 then as.flatten else #[]
  }

initialize scopedExt : SimpleScopedEnvExtension Nat (Array Nat) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[]
    finalizeImport := fun s =>
      let n := unsafe unsafeBaseIO (scopedImports.modifyGet fun n => (n + 1, n + 1))
      if n > 0 then s else #[]
  }

elab "add_pers " n:num : command =>
  modifyEnv (persExt.addEntry · n.getNat)

elab kind:Parser.Term.attrKind "add_scoped " n:num : command => do
  scopedExt.add n.getNat (← liftMacroM <| toAttributeKind kind)

/-- Shows how often the imported states have been computed, then the current states. -/
elab "#ext_states" : command => do
  let env ← getEnv
  let states := s!"pers {persExt.getState env}, scoped {scopedExt.getState env}"
  logInfo m!"imports {(← persImports.get, ← scopedImports.get)}, {states}"

/-- Shows how often the imported states have been computed. -/
elab "#ext_imports" : command => do
  logInfo m!"imports {(← persImports.get, ← scopedImports.get)}"
