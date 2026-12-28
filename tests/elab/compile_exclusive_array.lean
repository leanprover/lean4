module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check when a previous array update permits an unchecked write in the C backend. -/

set_option compiler.postponeCompile false

public def twice (xs : Array Nat) (i j v : Nat) (hi : i < xs.size) (hj : j < xs.size) :=
  (xs.set i v hi).set j v (by simpa)

public def machine (xs : Array Nat) (i : USize) (v : Nat) (h : i.toNat < xs.size) :=
  (xs.push v).uset i v (by simp; omega)

public def fresh (n : Nat) : Array Nat := (Array.emptyWithCapacity n).push n

public def branches (xs : Array Nat) (v : Nat) (b : Bool) :=
  let ys := xs.push v
  if b then ys.push v else ys.push (v + 1)

public def keep (xs : Array Nat) (v : Nat) :=
  let ys := xs.push v
  (ys, ys.push (v + 1))

@[noinline] public def alias (xs : Array Nat) : Array Nat := xs

public def escaped (xs : Array Nat) (v : Nat) :=
  let ys := xs.push v
  (alias ys, ys.push v)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``twice
  unless c.contains " = lean_array_fset(" && c.contains " = lean_array_fset_exclusive(" do
    throwError "expected the second write to reuse an exclusive array"
  unless (← emit ``machine).contains " = lean_array_uset_exclusive(" do
    throwError "expected an exclusive USize update after push"
  for n in [``fresh, ``branches] do
    unless (← emit n).contains " = lean_array_push_exclusive(" do
      throwError "missing exclusive push in {n}"
  for n in [``keep, ``escaped] do
    unless (← emit n).contains "lean_array_push_inline(" do
      throwError "missing checked push in {n}"
    if (← emit n).contains "lean_array_push_exclusive(" then
      throwError "array may have another owner in {n}"
