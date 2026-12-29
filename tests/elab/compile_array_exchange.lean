module
meta import Lean.Compiler.LCNF.EmitUtil

/-! Check ownership transfer only for reads and writes of the same array slot. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

@[noinline] public def change (xs : Array (Array Nat)) (i : Nat) (y : Nat) :=
  xs.modify i (fun v => v.push y)

@[noinline] public def natural (xs : Array Nat) (i x : Nat) (h : i < xs.size) :=
  let v := xs[i]
  let ys := xs.set i x
  (v, ys)

@[noinline] public def machine (xs : Array Nat) (i : USize) (x : Nat) (h : i.toNat < xs.size) :=
  let v := xs.uget i h
  let ys := xs.uset i x h
  (v, ys)

@[noinline] public def otherSlot (xs : Array Nat) (i j x : Nat) (hi : i < xs.size) (hj : j < xs.size) :=
  let v := xs[i]
  let ys := xs.set j x
  (v, ys)

@[noinline] public def otherArray (xs ys : Array Nat) (i x : Nat) (hx : i < xs.size) (hy : i < ys.size) :=
  let v := xs[i]
  let zs := ys.set i x
  (v, zs)

@[noinline] public def reuseValue (xs : Array Nat) (i : Nat) (h : i < xs.size) :=
  let v := xs[i]
  (v, xs.set i v)

@[noinline] public def clear (xs : Array Nat) (i : USize) (h : i.toNat < xs.size) :=
  let v := xs.uget i h
  (v, xs.uset i 0 h)

@[noinline] public def otherZero (xs : Array Nat) (i j : USize) (hi : i.toNat < xs.size) (hj : j.toNat < xs.size) :=
  let v := xs.uget i hi
  (v, xs.uset j 0 hj)

run_meta do
  for name in [``change, ``natural, ``machine, ``otherSlot, ``otherArray, ``reuseValue, ``clear, ``otherZero] do
    let (_, sigs) ← collectUsedDecls #[name]
    let calls := sigs.map (·.name)
    let natIndex := name == ``change || name == ``natural
    let usizeIndex := name == ``machine || name == ``clear
    unless !calls.contains ``Array.ensureExclusive &&
           calls.contains ``Array.setNoDec == natIndex &&
           calls.contains ``Array.usetNoDec == usizeIndex &&
           calls.contains ``Array.setExclusiveNoDec == (name == ``change) do
      throwError "unexpected array operations in {name}: {calls}"
    if natIndex || usizeIndex then
      let get := if natIndex then ``Array.getInternalBorrowed else ``Array.ugetBorrowed
      unless calls.contains get do
        throwError "expected a borrowed read in {name}"
