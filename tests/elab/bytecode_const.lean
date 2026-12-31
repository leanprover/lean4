module
meta import all Lean.Compiler.IR.EvalConst
meta import Lean

/-!
Interpreted constants: the interpreter evaluates their bodies without bytecode, except for bodies
with an instruction such as a branch.
-/

structure Scalars where
  name : String
  a : UInt8
  b : UInt16
  c : UInt32
  d : UInt64
  e : Float32
  f : Float
  g : USize
  h : Char
  i : Bool

@[noinline] def twice (n : Nat) : Nat := n + n
@[noinline] def half (x : Float) : Float := x / 2
@[noinline] def sum3 (a : UInt8) (b : UInt64) (c : Nat) : Nat := a.toNat + b.toNat + c

def small : Nat := 5
def big : Nat := 0x1_0000_0000_0000_0000_0000
def str : String := "abc"
def u64 : UInt64 := 0xffff_ffff_ffff_fff0
def flt : Float := 3
def flt32 : Float32 := 7
def scalars : Scalars :=
  { name := str, a := 200, b := 60000, c := 4000000000, d := u64, e := flt32, f := half flt, g := 17
    h := 'x', i := true }
def boxed : List UInt64 := [1, u64, u64]
def boxedF : List Float := [flt, half flt]
def boxedF32 : List Float32 := [flt32]
def boxedU8 : List UInt8 := [scalars.a, 3]
def shared : (Nat × Nat) × (Nat × Nat) := let p := (big, twice big); (p, p)
def paps : List (Nat → Nat) := [sum3 200 u64, Nat.add small]
def erased : { n : Nat // n = n } × Option (Fin 3) := (⟨twice small, rfl⟩, some 2)
def many : Array Nat := #[small, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, big]
def branch : Nat := match scalars.name.length with
  | 0 => 1 | 1 => twice 7 | 2 => 9 | n + 3 => twice (n + 21)

#guard small == 5
#guard big == 2 ^ 80
#guard twice big == 2 ^ 81
#guard str ++ str == "abcabc"
#guard flt == 3.0
#guard flt32 == 7.0
#guard scalars.name == "abc" && scalars.a == 200 && scalars.b == 60000 && scalars.c == 4000000000
#guard scalars.d == u64 && scalars.e == 7.0 && scalars.f == 1.5 && scalars.g == 17
#guard scalars.h == 'x' && scalars.i
#guard boxed == [1, 0xffff_ffff_ffff_fff0, 0xffff_ffff_ffff_fff0]
#guard boxedF == [3.0, 1.5]
#guard boxedF32 == [7.0]
#guard boxedU8 == [200, 3]
#guard shared == ((2 ^ 80, 2 ^ 81), (2 ^ 80, 2 ^ 81))
#guard paps.map (· 6) == [200 + 0xffff_ffff_ffff_fff0 + 6, 11]
#guard erased.1.val == 10 && erased.2 == some 2
#guard many.size == 14 && many.back! == 2 ^ 80
#guard branch == 42

/-! The constants above that need bytecode, because they contain a branch or `proj` -/

open Lean IR in
/-- info: [boxedU8, branch] -/
#guard_msgs in
run_meta
  let ds := (getDecls (← getEnv)).filter fun d => d.params.isEmpty && EvalConst.canEval d == 0
  let names := ds.reverse.map (privateToUserName ·.name) |>.filter (!·.isInternal)
  logInfo m!"{names}"
