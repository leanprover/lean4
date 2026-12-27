module
import Lean

/-! Exercise repeated and reversed comparisons in the kernel's definitional equality caches. -/

open Lean

opaque combine : Nat → Nat → Nat → Nat

def ignoreArg (_ : Nat) : Nat := 0

run_meta do
  let env ← getEnv
  let check (a b : Expr) (expected : Bool) := do
    let actual ← ofExceptKernelException (Kernel.isDefEq env {} a b)
    unless actual == expected do
      throwError "unexpected kernel comparison result for {a} and {b}"
  let f := mkApp3 (mkConst ``combine)
  -- These distinct literals have the same expression hash. Metadata also leaves
  -- the hash independent of the tag, so all three keys below collide.
  let x := mkRawNatLit 54795
  let y := mkRawNatLit 229944
  let tag (i : Nat) := mkMData (({} : MData).setNat `tag i)
  let a := tag 1 x
  let b := tag 2 x
  check (f a b a) (f b a b) true
  check (f a b a) (f b a (tag 2 y)) false
  -- The first comparison caches success for the tagged pair and failure to match
  -- the untagged arguments. The reversed comparison must still unfold ignoreArg.
  let g := mkApp (mkConst ``ignoreArg)
  check (f (tag 1 (g x)) (g y) x) (f (g y) (g x) x) true
