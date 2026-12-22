/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

prelude
public import Lean.Attributes

public section

namespace Lean

/--
Instructs the C backend to compile each `match` on an inductive type in the tagged function to a
jump through a table of label addresses. In a loop such as `exec`, each case then jumps directly to the
case of the next instruction:
```
inductive Instr where
  | inc | dbl | halt

@[computed_goto]
partial def exec (code : Array Instr) (pc acc : Nat) : Nat :=
  match code[pc]?.getD .halt with
  | .inc => exec code (pc + 1) (acc + 1)
  | .dbl => exec code (pc + 1) (acc * 2)
  | .halt => acc
```
The table needs the labels-as-values extension of GCC and clang. Other C compilers get the
ordinary `switch`. A `match` with two different alternatives becomes an `if`. The body of a `for` or
`while` loop and a local function of a `where` clause are C functions of their own, which keep the
`switch`.
-/
@[builtin_doc]
builtin_initialize computedGotoAttr : TagAttribute ←
  registerTagAttribute `computed_goto "instruct the C backend to compile each `match` on an inductive type in the function to a jump through a table of label addresses"

partial def hasComputedGotoAttribute (env : Environment) (n : Name) : Bool :=
  computedGotoAttr.hasTag env n || (n.isInternal && hasComputedGotoAttribute env n.getPrefix)

end Lean
