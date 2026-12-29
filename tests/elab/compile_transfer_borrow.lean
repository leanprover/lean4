module
meta import Lean.Compiler.LCNF.EmitUtil

/-! Transfer a retained array element into a fresh bucket only on a matching write. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public def prepend (xs : Array (List Nat)) (i : USize) (v : Nat) (h : i.toNat < xs.size) :=
  let bucket := xs.uget i h
  if bucket.isEmpty then xs else xs.uset i (v :: bucket) h

public def other (xs : Array (List Nat)) (i j : USize) (v : Nat) (h : i.toNat < xs.size) (k : j.toNat < xs.size) :=
  let bucket := xs.uget i h
  if bucket.isEmpty then xs else xs.uset j (v :: bucket) k

public def modifyBucket (xs : Array (List Nat)) (i v : Nat) (h : i < xs.size) :=
  let b := xs[i]
  if b.isEmpty then xs else
    let ys := xs.set i []
    ys.set i (v :: b) (by simpa [ys])

@[noinline] public def move (xs : Array (List Nat)) (vs : List Nat) (i : USize) (h : i.toNat < xs.size) : Array (List Nat) :=
  match vs with
  | [] => xs
  | v :: tail =>
    let b := xs.uget i h
    let ys := xs.uset i (v :: b) h
    move ys tail i (by simpa [ys])

run_meta do
  for (name, put) in [(``prepend, ``Array.usetNoDec), (``other, ``Array.uset),
      (``modifyBucket, ``Array.setNoDec), (``move, ``Array.usetNoDec)] do
    let (_, sigs) ← collectUsedDecls #[name]
    unless sigs.any (·.name == put) do logError m!"{name} does not use {put}"
