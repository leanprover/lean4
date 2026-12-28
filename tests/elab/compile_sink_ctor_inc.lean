module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! Sink field increments past fresh constructors when only one branch needs another reference. -/

set_option compiler.postponeCompile false

public structure Packet where
  left : Array Nat
  right : Array Nat
  index : USize
  mark : UInt8

@[noinline] public def conditional (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  if save then (p, a, b) else (p, #[], #[])

@[noinline] public def keepLeft (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  if save then (p, a, b) else (p, a, #[])

public structure Wrap where
  p : Packet
  right : Array Nat

@[noinline] public def fallback (a : Packet) (b : Array Nat) (save : Bool) :=
  let c := a.left
  let d := a.right
  let p := Wrap.mk a b
  if save then (p, a, b) else (p, Packet.mk c d 0 0, c)

@[noinline] public def change (a : Array Nat) := a.push 22

@[noinline] public def intervening (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  let c := change a
  if save then (p, c, b) else (p, c, #[])

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for n in [``conditional, ``keepLeft, ``fallback] do
    let c ← emit n
    if c.contains "lean_dec_ref(v_b_" || c.contains "lean_dec_ref(v_a_" then
      throwError "found redundant field decrement in {n}"
    unless c.contains "lean_inc_ref(v_b_" && c.contains "lean_inc_ref(v_a_" do
      throwError "lost a required field increment in {n}"
  let c ← emit ``intervening
  unless c.contains "lean_dec_ref(v_b_" do
    throwError "moved an increment across a call"
