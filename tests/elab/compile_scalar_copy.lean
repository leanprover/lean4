module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil
public import Init

/-! Copy adjacent unmodified scalar fields from a borrowed constructor without copying gaps. -/

open Lean Compiler LCNF
set_option compiler.postponeCompile false

public structure Flags where
  data : Array Nat
  depth : Nat
  mode : UInt16
  a : UInt8
  b : UInt8
  c : UInt8
  deriving BEq

public def deeper (x : @& Flags) : Flags := { x with depth := x.depth + 1 }
public def changed (x : @& Flags) : Flags := { x with depth := 0, b := 42 }
public def shuffled (x : @& Flags) : Flags := { x with a := x.c, c := x.a }

public def nested (x : @& Option (Nat × Flags)) : Option Flags :=
  x.map fun p => { p.2 with depth := p.1 }

public def consumed (x : Option (Nat × Flags)) : Option Flags :=
  x.map fun p => { p.2 with depth := p.1, data := #[] }

run_meta do
  for i in [:255] do
    let x : Flags := ⟨#[5], i, (i * 129).toUInt16, i.toUInt8, (i+1).toUInt8, (i+2).toUInt8⟩
    unless deeper x == ⟨#[5], i+1, x.mode, x.a, x.b, x.c⟩ &&
        changed x == ⟨#[5], 0, x.mode, x.a, 42, x.c⟩ &&
        shuffled x == ⟨#[5], i, x.mode, x.c, x.b, x.a⟩ do
      throwError "scalar mismatch at {i}"
  for (n, expected) in [(``deeper, true), (``changed, false), (``shuffled, false),
                        (``nested, true), (``consumed, false)] do
    let (decls, _) ← collectUsedDecls #[n]
    let c ← emitCForDecls (← getMainModule) (decls.map (·.name))
    unless c.contains "lean_ctor_copy_scalars(" == expected do
      throwError "unexpected scalar copy in {n}"

public structure Updated where
  data : Array Nat
  mode : UInt16
  a : UInt8
  b : UInt8
  c : UInt8

@[export test_copy_owned_flags] public def updateOwned (x : Flags) : Updated :=
  ⟨x.data.push x.depth, x.mode, x.a, x.b, x.c⟩

@[export test_copy_changed_flags] public def changeOwned (x : Flags) : Updated :=
  ⟨x.data.push x.depth, x.mode, x.c, 7, x.a⟩

run_meta do
  for (n, expected) in [(``updateOwned, true), (``changeOwned, false)] do
    let c ← emitCForDecls (← getMainModule) #[n]
    unless c.contains "lean_copy_scalar_bytes((uint8_t *)lean_ctor_obj_cptr(" == expected do
      throwError "unexpected snapshot copy in {n}"
