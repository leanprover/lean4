/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authors: Marc Huisinga
-/
module

prelude
public import Lean.Server.Storage.Basic
public import Lean.Server.Storage.Pool
public import Lean.Server.Storage.InternTable
public import Lean.Server.Storage.LayeredStore
public import Lean.Server.Storage.WorkLoop
public import Lean.Server.Storage.WorkspaceState

/-!
# Storage of the language server

Generic layers for state that server processes keep on disk, each with its own test:

- `Basic`: file stats, damage codes, file deletion and helpers for statements.
- `Pool`: idle resources by key, which close after a while.
- `InternTable`: strings stored once with integer ids, with a mark-and-sweep cleanup.
- `LayeredStore`: SQLite files in order of precedence; the first layer that holds a key owns it.
- `WorkLoop`: a dedicated task that handles commands and works off a queue of items by key.
- `WorkspaceState`: the shared and private directories of the server processes of a workspace.
-/
