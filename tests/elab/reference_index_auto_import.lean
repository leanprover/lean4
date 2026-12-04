import Lean.Server.Test.ReferenceIndex

/-!
Tests that auto-import (`queryModule`) suggests only modules with a source file on the search path,
and the current module of the worker. The delta also holds the modules of library directories that
only other watchdogs of the delta have on their search paths. A name that several modules define
gives one suggestion for each module.
-/

open Lean Server Lsp ReferenceIndex Test

/--
The suggestions in the module `Current` for a delta with `Init.Prelude`, which has a source file in
the toolchain, and with `Elsewhere` and `Current`, which have none.
-/
def suggestions : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "delta.db"
    let ix ← createLayer path .delta
    writeModules ix <| #[`Init.Prelude, `Elsewhere, `Current].map fun module =>
      definitionsIlean module #[s!"{module}.sum_comm"]
    ix.finishFirstBuild
    ix.db.close
    let r ← d.openReader #[{ kind := .delta, path }] failOnLayerError
    IO.println "symbol search:"
    printSuggestions r "sum_comm" #[]
    IO.println "exact lookups:"
    printSuggestions r "sum_comm"
      #[.allExcept `Init.Prelude #[], .allExcept `Elsewhere #[], .allExcept `Current #[]]
where
  /-- Prints the suggestions of `queryModule` in `Current` for `identifier`. -/
  printSuggestions (r : Reader) (identifier : String) (openNamespaces : Array OpenNamespace)
      : IO Unit := do
    let found ← withSession r fun s => queryModule s `Current { identifier, openNamespaces }
    for i in found do
      IO.println s!"  {i.decl} in {i.module}, exact: {i.isExactMatch}"

in_test_run
/--
info: symbol search:
  Current.sum_comm in Current, exact: false
  Init.Prelude.sum_comm in Init.Prelude, exact: false
exact lookups:
  Init.Prelude.sum_comm in Init.Prelude, exact: true
  Current.sum_comm in Current, exact: true
-/
#guard_msgs in
#eval suggestions

/--
Two modules that define the same name, for example the exercises and the solutions of a course,
give one suggestion each.
-/
def sameNameInTwoModules : IO Unit :=
  withTestDir fun d => do
    let path := d.path / "delta.db"
    let ix ← createLayer path .delta
    writeModules ix <|
      #[`Init.Prelude, `Init.Core].map fun module => definitionsIlean module #["Compat.sum_comm"]
    ix.finishFirstBuild
    ix.db.close
    let r ← d.openReader #[{ kind := .delta, path }] failOnLayerError
    for openNamespaces in #[#[], #[OpenNamespace.allExcept `Compat #[]]] do
      let found ←
        withSession r fun s => queryModule s `Current { identifier := "sum_comm", openNamespaces }
      IO.println (found.map fun i => s!"{i.decl} in {i.module}, exact: {i.isExactMatch}")

in_test_run
/--
info: #[Compat.sum_comm in Init.Core, exact: false, Compat.sum_comm in Init.Prelude, exact: false]
#[Compat.sum_comm in Init.Prelude, exact: true, Compat.sum_comm in Init.Core, exact: true]
-/
#guard_msgs in
#eval sameNameInTwoModules
