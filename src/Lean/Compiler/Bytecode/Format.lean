/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.IR.Basic
public import Lean.CoreM
public import Lean.Compiler.Bytecode.Loop
import all Lean.Compiler.Bytecode.Lower
import Lean.Compiler.IR.EmitUtil
import Init.Data.Range.Polymorphic.Iterators
import Init.Data.Range.Polymorphic.Nat
import Init.Data.String.TakeDrop
import Init.While

/-!
# Printing bytecode

The option `trace.compiler.bytecode` prints the bytecode of each function that Lean compiles. For
the function `h` from the introduction of `Lean.Compiler.Bytecode.Lower`, the output is
```
[compiler.bytecode] h
       0: br_eq 14 0 0
       6: inc 1
      10: ret 1
      14: inc 2
      18: ret 2
```
The text comes from the two byte arrays that the interpreter executes. `Op.operands` says for each
opcode which operands follow it, and `decode` uses this to split the bytecode into instructions.

The notation is the one of `Loop.Op`, with these differences:
* A jump target is the position of the target.
* A function, a Lean constant or a site appears as a name, for example `1 := pcall2 f 0 0`. The site
  of a `site_call` also contains the stack slots of the arguments, which follow the name. The word
  `pap` marks a partial application, for example `3 := site_call pap f 0`.
* The function for a closure of a bytecode function appears in `set_ctx`. The instruction
  `alloc_closure` contains only the index of an address in the constant pool.
* `ldconst` appears without its operand `i`.
-/

namespace Lean.Compiler.Bytecode.Format

open IR
open Bytecode.Loop (Op)
open Bytecode.Lower (Bytecode opNum halfAt wordAt)

set_option autoImplicit false

/-! ## Operand formats -/

/-- The meaning of an operand. -/
inductive Kind where
  /-- the stack slot for the result, in front of `:=` -/
  | result
  /-- a stack slot, a number or the index of a constant -/
  | plain
  /-- a jump target -/
  | target
  /-- the index of the address of a native function in the constant pool -/
  | native
  /-- the index of the address of a site in the constant pool -/
  | site
  /-- an index into the function table -/
  | fn
  /-- an index into the function table as a tagged scalar -/
  | taggedFn
  /-- an index into the table of evaluated constants -/
  | constIndex
  deriving BEq

structure Operand where
  kind : Kind := .plain
  /-- The size in bytes: 1, 2 or 4. -/
  size : Nat := 1

/-- If `op` belongs to the family `first`, …, with `size` opcodes, its number in the family. -/
def Op.numberIn? (op first : Op) (size : Nat) : Option Nat :=
  let n := (opNum op).toNat + 1 - (opNum first).toNat
  if 1 ≤ n && n ≤ size then some n else none

def Op.isFar (op : Op) : Bool :=
  opNum .far_jmp ≤ opNum op && opNum op ≤ opNum .far_jmp_mov8

/-- The operands of `op`, in the order of the list in the documentation of `Op`. -/
def Op.operands (op : Op) : List Operand :=
  let d := { kind := .result }
  let x := {}
  let half := { size := 2 }
  let word := { size := 4 }
  let fn := { kind := .fn, size := 4 }
  let native := { kind := .native, size := 2 }
  let site := { kind := .site, size := 2 }
  let target := { kind := .target, size := 2 }
  let xs (m : Nat) := List.replicate m x
  let family (first : Op) (size : Nat) (operands : Nat → List Operand) :=
    operands <$> Op.numberIn? op first size
  let families :=
    family .pcall1 8 (d :: fn :: xs ·) <|>
    family .ncall1 12 (d :: native :: xs ·) <|>
    family .papply_1 4 (d :: x :: xs ·) <|>
    family .tailcall_mov1 8 (fun m => fn :: xs (2 * m)) <|>
    family .jmp_mov1 8 (fun m => target :: xs (2 * m)) <|>
    family .far_jmp_mov1 8 (fun m => target :: xs (2 * m)) <|>
    family .ctor1 8 (d :: x :: x :: xs ·) <|>
    family .reuse1 8 (d :: x :: x :: x :: xs ·)
  families.getD <| match op with
    | .link | .unreachable | .check_memory => []
    | .wide_mov | .wide_movi => [{ d with size := 4 }, word]
    | .mov | .movi | .is_shared | .box | .unbox | .unbox8 | .unbox16
    | .box_float | .unbox_float | .box_float32 | .unbox_float32 => [d, x]
    | .movk => [d, half]
    | .load64 | .load32 | .load16 | .load8 | .proj_inc => [d, x, half]
    | .store64 | .store32 | .store16 | .store8 => [x, x, half]
    | .alloc_ctor => [d, x, x, half]
    | .reuse_n => [d, x, x, x, half]
    | .reset => [d, x, x]
    | .set_tag | .inc_n | .inc_ref_n => [x, x]
    | .inc | .inc_ref | .dec | .dec_ref | .del | .ret | .reti => [x]
    | .jmp | .far_jmp => [target]
    | .br_eq | .br_tag_eq | .far_br_eq | .far_br_tag_eq => [target, x, x]
    | .tailcall => [fn]
    | .pcall_n => [d, fn, word, word]
    | .apply_n => [d, x, word, word]
    | .alloc_closure => [d, half, half, native]
    | .set_ctx => [x, { kind := .taggedFn, size := 4 }]
    | .ldconst => [d, site, { kind := .constIndex, size := 4 }]
    | .site_call => [d, site]
    | op => d :: xs op.primArity

/-! ## Decoding -/

structure Instr where
  /-- The position of the opcode in bytes. -/
  pos : Nat
  op : Op
  /-- The operands in the order of `Op.operands`. A jump target is a position in bytes. -/
  operands : List (Kind × Nat)

/-- The last opcode. -/
def lastOp : Op := .arrayUSetExclusiveNoDec

/-- The position of the target of the jump at position `pos`. -/
def targetPos (code : Bytecode) (pos : Nat) (far : Bool) : Int :=
  let v := halfAt code.code (pos + 2).toUInt32
  let distance :=
    if far then (wordAt code.pool (8 * v.toUInt32)).toInt32.toInt else v.toInt16.toInt
  pos + 2 * distance

/-- Decodes the instruction at position `pos`. Also returns the position of the next instruction. -/
def decodeInstr (code : Bytecode) (pos : Nat) : Except String (Instr × Nat) := do
  let opcode := halfAt code.code pos.toUInt32
  if opcode > opNum lastOp then throw s!"invalid opcode {opcode} at position {pos}"
  let op := Op.ofCode opcode
  let operands := Op.operands op
  let isJump := operands.any (·.kind == .target)
  let small := operands.countP (·.size == 1)
  let mut smallPos := if isJump then pos + 4 else pos + 2
  let mut largePos := smallPos + (small + 1) / 2 * 2
  let mut values := []
  for { kind, size } in operands do
    if kind == .target then
      let target := targetPos code pos (Op.isFar op)
      if target < 0 then throw s!"invalid jump target {target} at position {pos}"
      values := (kind, target.toNat) :: values
    else if size == 1 then
      values := (kind, (code.code[smallPos]?.getD 0).toNat) :: values
      smallPos := smallPos + 1
    else
      let v := if size == 2 then (halfAt code.code largePos.toUInt32).toNat
        else (wordAt code.code largePos.toUInt32).toNat
      values := (kind, v) :: values
      largePos := largePos + size
  if largePos > code.code.size then throw s!"incomplete instruction at position {pos}"
  return ({ pos, op, operands := values.reverse }, largePos)

/--
Splits the bytecode into instructions. It is an error if a jump target is not the position of an
instruction.
-/
def decode (code : Bytecode) : Except String (Array Instr) := do
  let mut instrs := #[]
  let mut starts := Array.replicate code.code.size false
  let mut pos := 0
  while pos < code.code.size do
    let (instr, next) ← decodeInstr code pos
    instrs := instrs.push instr
    starts := starts.setIfInBounds pos true
    pos := next
  for instr in instrs do
    for (kind, v) in instr.operands do
      if kind == .target && !starts[v]?.getD false then
        throw s!"invalid jump target {v} at position {instr.pos}"
  return instrs

/-! ## Printing -/

/-- The name of the function with index `i` in the function table. -/
@[extern "lean_bc_fn_name"] opaque fnName (i : UInt32) : BaseIO Name
/--
The name of the declaration in a site, whether the site applies it partially, and the stack slots of
the arguments.
-/
@[extern "lean_bc_site_info"] opaque siteInfo (site : UInt64) : BaseIO (Name × Bool × Array UInt32)

deriving instance Repr for Op

/-- The name of an opcode without its namespace. -/
def Op.name (op : Op) : String :=
  (toString (repr op)).drop "Lean.Compiler.Bytecode.Loop.Op.".length |>.toString

def poolEntry (code : Bytecode) (i : Nat) : UInt64 :=
  let i := 8 * i.toUInt32
  (wordAt code.pool i).toUInt64 ||| (wordAt code.pool (i + 4)).toUInt64 <<< 32

/--
The names in the λRC code of `d` that belong to native functions, with the addresses of these
functions.
-/
def nativeNames (env : Environment) (d : Decl) : BaseIO (Array (UInt64 × Name)) :=
  (collectUsedDecls env [d]).filterMapM fun n => do
    let some sym ← Lower.getSymbol n .anonymous | return none
    return if sym.nativeAddr == 0 then none else some (sym.nativeAddr.toUInt64, n)

/-- The text of an operand. It is empty for an operand that is not printed. -/
def formatOperand (natives : Array (UInt64 × Name)) (code : Bytecode) (kind : Kind)
    (v : Nat) : BaseIO String := do
  match kind with
  | .result | .plain | .target => return s!" {v}"
  | .fn => return s!" {← fnName v.toUInt32}"
  | .taggedFn => return s!" {← fnName (v / 2).toUInt32}"
  | .native =>
    match natives.find? (·.1 == poolEntry code v) with
    | some (_, n) => return s!" {n}"
    | none => return s!" {v}"
  | .site =>
    let (name, pap, args) ← siteInfo (poolEntry code v)
    return args.foldl (init := s!"{if pap then " pap" else ""} {name}") fun s x => s!"{s} {x}"
  | .constIndex => return ""

def formatInstr (natives : Array (UInt64 × Name)) (code : Bytecode) (instr : Instr) :
    BaseIO String := do
  let pos := toString instr.pos
  let mut s := "".pushn ' ' (4 - pos.length) ++ pos ++ ": "
  for (kind, v) in instr.operands do
    if kind == .result then s := s!"{s}{v} := "
  s := s ++ Op.name instr.op
  for (kind, v) in instr.operands do
    unless kind == .result do s := s ++ (← formatOperand natives code kind v)
  return s

/--
The instructions of the bytecode `code` of `d`, one per line. If several names in the λRC code of
`d` belong to the same native function, the first one appears in the text. The calling
thread holds the lock of the function table.
-/
@[export lean_bc_format]
def format (env : Environment) (d : Decl) (code : Bytecode) : BaseIO (Except String String) := do
  match decode code with
  | .error e => return .error e
  | .ok instrs =>
    let natives ← nativeNames env d
    return .ok ("\n".intercalate (← instrs.mapM (formatInstr natives code)).toList)

/--
The bytecode of the declaration `d` in readable form. The interpreter lowers `d` first, unless it
did so before. The environment `env` declares the functions that `d` calls.
-/
@[extern "lean_bc_format_decl"]
public opaque formatDecl (env : @& Environment) (opts : @& Options) (d : @& Decl) :
    BaseIO (Except String String)

builtin_initialize registerTraceClass `compiler.bytecode

/-- Traces the bytecode of `decls`, which are declarations of the environment. -/
public def traceDecls (decls : Array Decl) : CoreM Unit := do
  if ← isTracingEnabledFor `compiler.bytecode then
    for d in decls do
      if d matches .fdecl .. then
        let text := match ← formatDecl (← getEnv) (← getOptions) d with
          | .ok s | .error s => s
        addTrace `compiler.bytecode m!"{d.name}\n{text}"

end Lean.Compiler.Bytecode.Format
