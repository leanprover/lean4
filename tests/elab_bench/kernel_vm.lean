module
import Std.Data.ExtTreeSet
import Std.Data.ExtTreeMap
import Lean
meta import Lean.Kernel.VM.Core

/-!
Compare the closed Boolean evaluator with kernel WHNF on bounded quantification, lists,
large naturals, words, ordered collections, repeated constructor tests, and an unused argument.
Time only reduction, excluding elaboration and construction of the decision procedure.
-/

open Lean Meta

def boundedSquares (n : Nat) : Bool := decide (∀ x < n, x * x ≤ n * n)
def sumRange (n : Nat) : Bool := decide ((List.range n).sum = n * (n - 1) / 2)
def foldList (n : Nat) : Bool := decide ((List.replicate n 1).foldl (· + ·) 0 = n)
def log2Pow (n : Nat) : Bool := decide ((2 ^ n : Nat).log2 = n)
def offsets (n : Nat) : Bool :=
  let x := 2 ^ (6*n)
  n.rec (fun y => y) (fun _ f y => f ((y + 3) - 2)) x == x + n

def divShift (n : Nat) : Bool :=
  n.rec (fun y => y) (fun _ f y => f ((y >>> 1) / 3)) (6^n) == 1

def buildDigits (n : Nat) : Bool :=
  n.rec (fun y => y) (fun _ f y => f (y*10 + 3)) 0 == (10^n-1)/3

def rotateWord (n : Nat) : Bool :=
  let v : UInt32 := n.rec (motive := fun _ => UInt32) 17 fun _ x => ((x <<< 4) ^^^ (x >>> 28)) + 211
  Nat.ble v.toNat 0xffffffff

def ignoreNat (_ : Nat) := true

def setMem (n : Nat) : Bool := decide (0 ∈ Std.ExtTreeSet.ofList (List.range n) compare)
def mapLookup (n : Nat) : Bool :=
  let pairs := (List.range n).map fun i => (i, i)
  decide ((Std.ExtTreeMap.ofList pairs compare).get? 1 = some 1)

inductive Tag where
  | a | b | c | d | e | f | g | h | i | j | k | l | m
  | n | o | p | q | r | s | t | u | v | w | x | y | z

def tagSum (n : Nat) : Bool :=
  let tags := List.replicate n Tag.z
  decide (tags.foldl (fun sum tag => sum + tag.ctorIdx) 0 = n * 25)

run_meta do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  for f in [``boundedSquares, ``sumRange, ``foldList, ``log2Pow, ``offsets, ``divShift,
      ``buildDigits, ``rotateWord, ``ignoreNat, ``setMem, ``mapLookup, ``tagSum] do
    let label := privateToUserName f
    let sizes := if !bench then [5, 10]
      else if f == ``log2Pow then [8000, 16000, 32000]
      else if f == ``rotateWord then [64, 128, 256]
      else if f == ``offsets || f == ``divShift || f == ``buildDigits then [500, 2000, 4000]
      else if f == ``ignoreNat then [1000, 5000, 20000]
      else if f == ``setMem || f == ``mapLookup then [45, 90, 180]
      else [100, 400, 1000]
    for n in sizes do
      let mut arg := mkNatLit n
      if f == ``ignoreNat then
        for i in [:n] do arg := mkApp2 (mkConst ``Nat.add) arg (mkRawNatLit i)
      let e := mkApp (mkConst f) arg
      let t₀ ← IO.monoNanosNow
      let v ← IO.lazyPure fun _ => Kernel.VM.Core.evaluate kenv e
      let t₁ ← IO.monoNanosNow
      let r ← IO.lazyPure fun _ => Kernel.whnf env {} e
      let t₂ ← IO.monoNanosNow
      unless v == .true && (← ofExceptKernelException r).isConstOf ``Bool.true do
        throwError "failed to evaluate {f} {n}"
      IO.println s!"measurement: vm_{label}_{n} {(t₁ - t₀).toFloat / 1e9} s"
      IO.println s!"measurement: whnf_{label}_{n} {(t₂ - t₁).toFloat / 1e9} s"
