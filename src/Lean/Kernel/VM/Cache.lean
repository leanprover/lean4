/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Data.PersistentHashMap
public import Lean.Kernel.VM.Basic

/-!
# Persistent compiled-declaration cache

`Cache` stores compiled VM declarations and negative `.unknown` markers using persistent
containers (`PArray` and `PersistentHashMap`) so snapshotted `Kernel.Environment` values
share and extend the cache without copying.
-/

namespace Lean.Kernel.VM

@[expose] public section

inductive CacheEntry where
  | compiled (declIdx : Nat)
  | unknown
  deriving DecidableEq, Repr, Inhabited

structure Cache where
  decls     : PArray Decl := .empty
  byName    : PersistentHashMap Name CacheEntry := {}
  stdInit   : Bool := false
  stdScalar : Bool := false
  stdArray  : Bool := false
  deriving Inhabited

namespace Cache

def empty : Cache := {}

def markStdInit (c : Cache) : Cache :=
  { c with stdInit := true }

def markStdScalar (c : Cache) : Cache :=
  { c with stdScalar := true }

def markStdArray (c : Cache) : Cache :=
  { c with stdArray := true }

@[inline] def findEntry? (c : Cache) (n : Name) : Option CacheEntry :=
  c.byName.find? n

@[inline] def getDecl? (c : Cache) (idx : Nat) : Option Decl :=
  c.decls.get? idx

def addDecl (c : Cache) (n : Name) (d : Decl) : Nat × Cache :=
  let idx := c.decls.size
  (idx, { c with decls := c.decls.push d, byName := c.byName.insert n (.compiled idx) })

def addDecls (c : Cache) : List (Name × Decl) → Cache
  | [] => c
  | (n, d) :: ds => addDecls (c.addDecl n d).2 ds

def addUnknown (c : Cache) (n : Name) : Cache :=
  { c with byName := c.byName.insert n .unknown }

end Cache

end

end Lean.Kernel.VM
