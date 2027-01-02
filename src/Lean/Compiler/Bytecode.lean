/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Compiler.Bytecode.Op
public import Lean.Compiler.Bytecode.Runtime
public import Lean.Compiler.Bytecode.Loop
public import Lean.Compiler.Bytecode.Lower
public import Lean.Compiler.Bytecode.Format

/-!
# The bytecode interpreter

Tactics, macros and `#eval` commands run as soon as Lean has elaborated them, before there is a
native version of their code. The interpreter runs such code from λRC, the last intermediate
representation of the compiler. We explain it with two functions:
```
def f (x y : Nat) : Nat := x * y + x
def g (x : Nat) : Nat := f x x + 1
```
The compiler translates them to λRC as follows:
```
def f (x_1 : @& tobj) (x_2 : @& tobj) : tobj :=
  let x_3 : tobj := Nat.mul x_1 x_2;
  let x_4 : tobj := Nat.add x_3 x_1;
  dec x_3;
  ret x_4
def g (x_1 : @& tobj) : tobj :=
  let x_2 : tobj := f x_1 x_1;
  let x_3 : tagged := 1;
  let x_4 : tobj := Nat.add x_2 x_3;
  dec x_2;
  ret x_4
```

## Bytecode

To execute `let x_3 := Nat.mul x_1 x_2`, the interpreter must know which C function implements
`Nat.mul` and where in memory it finds `x_1` and `x_2`. The answers are the same in every call of
`f`. The interpreter therefore computes them once, when `f` is called for the first time, and writes
them down as the *bytecode* of `f`:
```
2 := nat_mul 0 1
3 := nat_add 2 0
dec 2
ret 3
```
This translation is called *lowering*. Each line is an *instruction*. It has an *opcode*, such as
`nat_mul`, which selects the operation. The numbers are the *operands*. They say where the inputs are
and where the result goes. If an instruction has a result, we write its operand for the result in
front of `:=`. In this example, 0 stands for `x_1`, 1 for `x_2`, 2 for `x_3` and 3 for `x_4`. Thus
`2 := nat_mul 0 1` means `x_3 := Nat.mul x_1 x_2`.

## Stack frames

Every call of `f` needs its own memory for the four variables. This memory is part of the *stack
frame* of the call. A stack frame is an array of 64-bit words, which we call *stack slots*. The
operands 0 to 3 above are the indices of the stack slots that contain the variables. The parameters
are always in the first stack slots, so a caller knows where to put the arguments.

The bytecode of `g` contains such a call:
```
1 := call2 f 0 0
2 := movi 3
3 := nat_add 1 2
dec 1
ret 3
```
(`2 := movi 3` stores the number 3 in stack slot 2. The runtime represents a small natural number
`v` by `2 * v + 1`, so this is the literal `1`.)

The instruction `1 := call2 f 0 0` calls `f` with two arguments. Both come from stack slot 0 of
`g`, and the result goes to stack slot 1 of `g`. The interpreter performs the call in three steps:

1. It places the stack frame of `f` directly after the stack frame of `g` and copies the two
   arguments to stack slots 0 and 1 of the new frame.
2. It saves the four words that it needs in order to continue with `g` later: the address of the
   stack frame of `g`, the address of the constant pool of `g` (explained below), the position of
   `2 := movi 3`, and the index 1 of the stack slot for the result. Every stack frame ends with
   space for these four words.
3. It continues with the first instruction of `f`.

When the interpreter arrives at `ret 3` in `f`, it reads the saved information, copies the result to
stack slot 1 of `g` and continues with `2 := movi 3`.

All stack frames of a thread are in one block of memory, the *value stack*. It is separate from the
C stack, which does not grow during a call from bytecode to bytecode.

## The function table

When the interpreter lowers `g`, there is possibly no bytecode for `f` yet. The operand `f` of
`call2` is therefore the index of `f` in the *function table*. It has an entry for every bytecode
function that was called or that other bytecode calls. At first, the entry of `f` refers to bytecode
with the single instruction `link`.

The first call of `f` executes `link`. This instruction is a part of the entry of `f`. From its own
position in memory, it finds the rest of the entry, which also contains the λRC declaration of `f`.
It lowers this declaration, enters the new bytecode into the function table and continues with it.
All later calls find the new bytecode immediately.

## The constant pool

An operand has at most 32 bits. This is not enough for the address of a C function or for the
literal `0x123456789abc`. Every function has a *constant pool* for such values. It is an array of
64-bit words, and an operand can be an index into it. For example, `1 := movk 1` copies entry 1 of
the constant pool to stack slot 1. Entry 0 is always the size of the stack frame. A call needs this
size to place the next stack frame.

## The contract with C++

Lowering and the loop that executes bytecode are written in Lean. C++ allocates the value stack, and
it owns the functions and the values of constants such as `def c : List Nat := [1, 2]`. The Lean
code accesses this memory directly by address. The addresses are valid because both sides follow
four rules.

The first rule is about the *stack top*. This is an address that C++ stores at the start of the
value stack. When C++ calls a bytecode function, it places the new stack frame at the stack top.

1. *Before the loop calls a C function that can run bytecode, it sets the stack top to the end of
   the current stack frame.* Assume that `g` passes `f` to a C function, and that this function
   calls `f`. If the stack top were inside the stack frame of `g`, then `f` would overwrite the
   variables of `g`.

2. *C++ allocates a value stack of fixed size. The loop checks for each new stack frame that there
   is space for two stack frames of the maximum size.* The first one is for the called function. The
   second one is for the arguments of its next call, because the loop writes them before the next
   check. Lowering rejects a function that needs a larger stack frame. A recursion that is too deep
   therefore ends with an error and never writes beyond the value stack.

3. *C++ keeps the declaration, the bytecode, the constant pool and the function table entry of every
   function that is in use.* A function is in use if an environment or a closure refers to it, or if
   another function in use calls it. While `f` runs, the stack frame of `g` contains the address of
   the constant pool of `g`, and `ret` continues in the bytecode of `g`. Both would be invalid if C++
   released `g` during the call. The declaration must stay too, because the bytecode uses the
   addresses of its literals.

4. *C++ frees the value of a constant when its reference count becomes 0. Lowering therefore
   translates every `inc` and `dec`, also those that are marked as `persistent`.* The interpreter
   evaluates `c` once and keeps the value. In native code, such a value is never freed. λRC
   therefore marks `inc` and `dec` for `c` as `persistent`, and native code can skip them. In the
   interpreter, a function that consumes `c` can free the value if the `inc` is missing. The next
   use of `c` would then read freed memory.

## Where to read on

1. `Lean.Compiler.Bytecode.Op` lists all instructions.
2. `Lean.Compiler.IR.Machine` defines stack frames and the representation of values.
3. `Lean.Compiler.Bytecode.Loop` executes bytecode. Its access to memory and to C functions is in
   `Lean.Compiler.Bytecode.Runtime`.
4. `Lean.Compiler.Bytecode.Lower` translates λRC to bytecode.
5. `Lean.Compiler.Bytecode.Format` prints bytecode. `set_option trace.compiler.bytecode true` prints
   the bytecode of each function that Lean compiles.
6. `Lean.Compiler.IR.EvalConst` evaluates simple constants, which run only once, without bytecode.
7. `src/library/ir_bytecode.h` manages the value stacks and the function table.
-/
