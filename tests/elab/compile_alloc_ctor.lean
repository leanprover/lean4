module
meta import Lean.Compiler.LCNF.EmitC

/-! Check allocation calls for common constructor layouts and for layouts with scalar fields. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public inductive Layout where
  | a (x : Nat)
  | b (x : Nat)
  | c (x y : Nat)
  | d
  | e
  | f (x y : Nat) (z : UInt64)

public def mkA (x : Nat) := Layout.a x
public def mkB (x : Nat) := Layout.b x
public def mkPair (x y : Nat) := (x, y)
public def mkCons (x : Nat) (xs : List Nat) := x :: xs
public def mkF (x y : Nat) (z : UInt64) := Layout.f x y z
public def mkC (x y : Nat) := Layout.c x y

public structure WithWord where
  x : Nat
  y : Nat
  z : USize

public def mkWord (x y : Nat) (z : USize) : WithWord := ⟨x, y, z⟩

public inductive Split where
  | a | b | c | d | e
  | f (x y : Nat) (u v : UInt32)

public def mkSplit (x y : Nat) (u v : UInt32) := Split.f x y u v

public inductive Double where
  | a | b | c | d | e
  | f (x y : Nat) (u : Float)

public def mkDouble (x y : Nat) (u : Float) := Double.f x y u

run_meta do
  for (decl, call) in [(``mkA, "lean_alloc_ctor_0_1_0()"), (``mkB, "lean_alloc_ctor_1_1_0()"),
      (``mkPair, "lean_alloc_ctor_0_2_0()"), (``mkCons, "lean_alloc_ctor_1_2_0()"),
      (``mkF, "lean_mk_ctor_5_2_8("), (``mkC, "lean_alloc_ctor(2, 2, 0)"),
      (``mkSplit, "lean_alloc_ctor_5_2_8()"),
      (``mkDouble, "lean_alloc_ctor_5_2_8()"),
      (``mkWord, "lean_alloc_ctor(0, 2, sizeof(size_t)*1)")] do
    let c ← emitCForDecls (← getMainModule) #[decl]
    unless c.contains call do throwError "expected {call} for {decl}"
    if decl == ``mkF && c.contains "lean_ctor_set" then
      throwError "unexpected separate field initialization for {decl}"
