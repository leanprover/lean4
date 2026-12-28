module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-!
Delay acquiring fields of a borrowed parent while a temporary is live. An owned
argument or a temporary returned directly to the caller must keep normal RC.
-/

set_option compiler.postponeCompile false

public structure Packet where
  left : Array Nat
  depth : Nat
  right : String
  active : Bool

@[noinline] public def retain (c : @& Packet) (keep : Bool) : Option Packet :=
  if keep then some c else none

@[noinline] public def inspect (c : @& Packet) : Option Packet :=
  if c.depth == 0 then some c else none

public def readPacket (p : @& Packet) (keep : Bool) :=
  retain {p with depth := p.depth + 1} keep

public def branchPacket (p : @& Packet) (b : Bool) :=
  let t := {p with depth := p.depth + 1}
  if b then retain t b else inspect t

public def transferPacket (p : @& Packet) (b : Bool) :=
  let t := {p with depth := p.depth + 1}
  if b then some t else inspect t

public def consumePacket (p : Packet) (keep : Bool) :=
  retain {p with depth := p.depth + 1} keep

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  for n in [``readPacket, ``branchPacket] do
    let c ← emit n
    unless c.contains "lean_dec_ref_borrowed_fields(" && !c.contains "lean_inc_ref(v_left_" do
      throwError "expected unretained fields in {n}"
  for n in [``transferPacket, ``consumePacket] do
    if (← emit n).contains "lean_dec_ref_borrowed_fields(" then
      throwError "unsafe field borrowing in {n}"
