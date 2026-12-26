module
meta import Lean.Compiler.LCNF.EmitC

/-! Check tag tests on heap objects, mixed inductives, scalar fields and unboxed enumerations. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

public inductive Tree where
  | leaf (n : Nat)
  | node (left right : Tree)

public def first : Tree → Nat
  | .leaf n => n
  | .node l _ => first l

public def sizeList : List Nat → Nat
  | [] => 0
  | _ :: xs => sizeList xs + 1

public inductive Token where
  | word (s : String)
  | missing
  | code (n : UInt8)
  | done

public def isMissing : Token → Bool
  | .missing => true
  | _ => false

public def isCode : Token → Bool
  | .code _ => true
  | _ => false

public def isEnd : Token → Bool
  | .done => true
  | _ => false

public def tag : Token → Nat
  | .word _ => 7
  | .missing => 3
  | .code _ => 6
  | .done => 9

public inductive EndFirst where
  | word (n : Nat)
  | done

public def clean : EndFirst → Nat
  | .word n => n
  | .done => 0

public def readSome : Option Nat → Nat
  | some n => n
  | _ => 0

public def readCons : List Nat → Nat
  | x :: _ => x
  | _ => 0

public def readWord : EndFirst → Nat
  | .word n => n
  | _ => 0

public def readLeaf : Tree → Nat
  | .leaf n => n
  | _ => 0

public def less : Ordering → Bool
  | .lt => true
  | _ => false

public inductive Three where
  | left (n : Nat)
  | middle (n : UInt32)
  | right (s : String)

public def fromPair (p : Nat × Tree) : Nat :=
  match p.2 with
  | .leaf n => n
  | .node .. => 0

public def fromPairThree (p : Nat × Three) : Nat :=
  match p.2 with
  | .left n => n
  | .middle n => n.toNat
  | .right s => s.length

public def fromPairToken (p : Nat × Token) : Nat :=
  match p.2 with
  | .word s => s.length
  | _ => 0

run_meta do
  let emit := fun n => do emitCForDecls (← getMainModule) #[n]
  let heap ← emit ``first
  let mixed ← emit ``sizeList
  let missing ← emit ``isMissing
  let code ← emit ``isCode
  let ending ← emit ``isEnd
  let cases ← emit ``tag
  let other ← emit ``clean
  let scalar ← emit ``less
  unless heap.contains "lean_ptr_tag(" do throwError "expected a heap tag"
  unless code.contains "if (!lean_is_scalar(" && code.contains " && lean_ptr_tag(" do
    throwError "expected a guarded heap tag for a constructor with a scalar field"
  unless cases.contains "switch(lean_obj_tag(" do throwError "expected a mixed switch"
  if scalar.contains " == lean_box(" then throwError "unexpected boxed enum"
  unless mixed.contains " == lean_box(0))" do throwError "expected a direct test for nil"
  unless missing.contains " == lean_box(1))" do throwError "expected a direct test for missing"
  unless ending.contains " == lean_box(3))" do throwError "expected a direct test for done"
  unless other.contains " != lean_box(1))" do throwError "expected a direct test for a second alternative"
  unless (← emit ``fromPair).contains "if (lean_ptr_tag(" do throwError "expected a projected heap tag"
  unless (← emit ``fromPairThree).contains "switch(lean_ptr_tag(" do throwError "expected a projected heap switch"
  for n in [``readSome, ``readCons] do
    unless (← emit n).contains " != lean_box(0))" do
      throwError "expected a direct test for the scalar default of {n}"
  unless (← emit ``readWord).contains " != lean_box(1))" do
    throwError "expected a direct test for the second constructor as a default"
  unless (← emit ``readLeaf).contains "if (lean_ptr_tag(" do
    throwError "expected a tag test when both constructors are heap allocated"
  let projected ← emit ``fromPairToken
  unless projected.contains "if (!lean_is_scalar(" && projected.contains " && lean_ptr_tag(" do
    throwError "expected a guarded heap tag for a mixed inductive projected from a pair"
