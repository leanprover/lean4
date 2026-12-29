module
meta import Lean.Compiler.LCNF.EmitUtil

/-! An allocation and a push return exclusive arrays. Sharing or retaining defeats the proof. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

@[noinline] public def remember (a : @& Array Nat) := (a, a.size)

public def fresh (n v : Nat) := (Array.emptyWithCapacity n).push v
public def twice (a : Array Nat) (x y : Nat) := (a.push x).push y
public def shared (a : Array Nat) (x y : Nat) :=
  let b := a.push x
  (b, b.push y)
public def captured (a : Array Nat) (x y : Nat) :=
  let b := a.push x
  (remember b, b.push y)

run_meta do
  for (name, checked, exclusive) in [(``fresh, 0, 1), (``twice, 1, 1), (``shared, 2, 0), (``captured, 2, 0)] do
    let (decls, _) ← collectUsedDecls #[name]
    let count : StateM (Nat × Nat) Unit := do
      for d in decls do
        if d.name != name then continue
        d.value.forCodeM fun k => k.forM fun code => do
          let .let d _ := code | return
          let .fap fn .. := d.value | return
          if fn == ``Array.push then modify fun (n, m) => (n+1, m)
          if fn == ``Array.pushExclusive then modify fun (n, m) => (n, m+1)
    let (c, e) := (count.run (0, 0)).2
    unless (c, e) == (checked, exclusive) do
      logError m!"{name} has {c} checked and {e} exclusive pushes, expected {checked} and {exclusive}"
