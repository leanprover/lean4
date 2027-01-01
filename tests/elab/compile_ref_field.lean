module
meta import Lean.Compiler.LCNF.EmitUtil

/-! Fuse the read of a single object field, preserving snapshots used twice or after a write. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public structure RefState where
  xs : Array Nat
  n : Nat

public def readXs (r : IO.Ref RefState) : BaseIO (Array Nat) := do return (← r.get).xs
public def readN (r : IO.Ref RefState) : BaseIO Nat := do return (← r.get).n
public def readBoth (r : IO.Ref RefState) : BaseIO Nat := do
  let s ← r.get
  return s.n + s.xs.size

public def readPrevious (r : IO.Ref RefState) (next : RefState) : BaseIO Nat := do
  let s ← r.get
  r.set next
  return s.n

run_meta do
  for (name, fused) in [(``readXs, true), (``readN, true), (``readBoth, false), (``readPrevious, false)] do
    let (_, sigs) ← collectUsedDecls #[name]
    let calls := sigs.map (·.name)
    unless calls.contains ``ST.Prim.Ref.getField == fused && calls.contains ``ST.Prim.Ref.get != fused do
      logError m!"unexpected reference operations in {name}: {calls}"

#eval show IO Unit from do
  let r ← IO.mkRef (RefState.mk #[2^90] (2^80))
  let xs ← readXs r
  let n ← readN r
  let old ← readPrevious r ⟨#[], 3⟩
  unless xs == #[2^90] && n == 2^80 && old == n && (← readBoth r) == 3 do
    throw <| IO.userError "lost reference field"
