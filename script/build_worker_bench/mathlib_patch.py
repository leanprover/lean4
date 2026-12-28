#!/usr/bin/env python3
"""Rewrites the raw-reference hooks of Mathlib onto `Lean.InitRegistry`.

usage: mathlib_patch.py <mathlib4 directory>
"""
import os, sys

root = sys.argv[1]

def edit(rel, pairs):
    p = os.path.join(root, rel)
    s = open(p).read()
    for a, b in pairs:
        assert s.count(a) == 1, (rel, a[:70], s.count(a))
        s = s.replace(a, b)
    open(p, 'w').write(s)

# --- `ring`: cleanup of the goal of a failed `ring1`
edit('Mathlib/Tactic/Ring/Basic.lean', [
    ('''initialize ringCleanupRef : IO.Ref (Expr → MetaM Expr) ← IO.mkRef pure
''', '''initialize ringCleanupRef : InitRegistry (Expr → MetaM Expr) ← InitRegistry.new

/-- Applies the cleanup routine that was registered last by an imported module, if any. -/
def ringCleanup (e : Expr) : MetaM Expr := do
  match (← ringCleanupRef.get (← getEnv)).back? with
  | some f => f e
  | none => pure e
'''),
    ('''(← (← ringCleanupRef.get) q($a = $b))''', '''(← ringCleanup q($a = $b))'''),
])
edit('Mathlib/Tactic/Ring/Compare.lean', [
    ('''(← (← ringCleanupRef.get) q($a ≤ $b))''', '''(← ringCleanup q($a ≤ $b))'''),
    ('''(← (← ringCleanupRef.get) q($a < $b))''', '''(← ringCleanup q($a < $b))'''),
])
edit('Mathlib/Tactic/Algebra/Basic.lean', [
    ('''(← (← Ring.ringCleanupRef.get) q($a = $b))''', '''(← Ring.ringCleanup q($a = $b))'''),
])
edit('Mathlib/Tactic/Ring/RingNF.lean', [
    ('''initialize ringCleanupRef.set fun e => do''', '''initialize ringCleanupRef.add fun e => do'''),
])

# --- `linarith`: the preprocessor for `NNReal`
edit('Mathlib/Tactic/Linarith/Preprocessing.lean', [
    ('''initialize nnrealToRealTransform : IO.Ref (List TaggedProof → MetaM (List TaggedProof)) ←
  IO.mkRef pure
''', '''initialize nnrealToRealTransform : InitRegistry (List TaggedProof → MetaM (List TaggedProof)) ←
  InitRegistry.new
'''),
    ('''  transform l := do (← nnrealToRealTransform.get) l
''', '''  transform l := do
    match (← nnrealToRealTransform.get (← getEnv)).back? with
    | some f => f l
    | none => pure l
'''),
])
edit('Mathlib/Tactic/Linarith/NNRealPreprocessor.lean', [
    ('''initialize nnrealToRealTransform.set fun l => do''', '''initialize nnrealToRealTransform.add fun l => do'''),
])

# --- `reassoc`: handlers
edit('Mathlib/Tactic/CategoryTheory/Reassoc.lean', [
    ('''private initialize reassocImplRef : IO.Ref (Array (Expr → MetaM (Expr × Array MVarId))) ←
  IO.mkRef #[reassocExprHom]
''', '''private initialize reassocImplRef : InitRegistry (Expr → MetaM (Expr × Array MVarId)) ←
  InitRegistry.new
'''),
    ('''def registerReassocExpr (f : Expr → MetaM (Expr × Array MVarId)) : BaseIO Unit := do
  reassocImplRef.modify (·.push f)
''', '''def registerReassocExpr (f : Expr → MetaM (Expr × Array MVarId)) : IO Unit := do
  reassocImplRef.add f
'''),
    ('''    let handlers ← reassocImplRef.get
''', '''    let handlers := #[reassocExprHom] ++ (← reassocImplRef.get (← getEnv))
'''),
])

# --- attributes that generate declarations
edit('Mathlib/Tactic/Translate/Attributes.lean', [
    ('''initialize generatingAttrs : IO.Ref (NameMap (Name → Syntax → AttributeKind → AttrM (Array Name))) ←
  IO.mkRef {}
''', '''initialize generatingAttrs :
    InitRegistry (Name × (Name → Syntax → AttributeKind → AttrM (Array Name))) ←
  InitRegistry.new
'''),
    ('''    (impl : Name → Syntax → AttributeKind → AttrM (Array Name)) : BaseIO Unit :=
  generatingAttrs.modify (·.insert attr impl)
''', '''    (impl : Name → Syntax → AttributeKind → AttrM (Array Name)) : IO Unit :=
  generatingAttrs.add (attr, impl)
'''),
])
edit('Mathlib/Tactic/Translate/Core.lean', [
    ('''    if let some impl := (← generatingAttrs.get).find? attr.name then
''', '''    if let some (_, impl) :=
        (← generatingAttrs.get (← getEnv)).findRev? (·.1 == attr.name) then
'''),
])

# --- header linter: the cache is about one file, not about the process
edit('Mathlib/Tactic/Linter/Header.lean', [
    ('''initialize inLibraryRootMutex : Std.Mutex (Option Bool) ← Std.Mutex.new none
''', '''initialize inLibraryRootMutex : Std.Mutex (Option (Name × Bool)) ← Std.Mutex.new none
'''),
    ('''    match ← get with
    | some d => return d
    | none =>
      let val ← isInLibraryRoot rootPath mainModule
''', '''    match ← get with
    | some (mod, d) => if mod == mainModule then return d
    | none => pure ()
    do
      let val ← isInLibraryRoot rootPath mainModule
'''),
    ('''      set (some val)
      return val
''', '''      set (some (mainModule, val))
      return val
'''),
])
print("mathlib patched")
