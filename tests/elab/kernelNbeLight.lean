module
import Lean
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Light
import all Lean.Kernel.Nbe.Compiler

/-!
Test routing and the cache-free evaluator for ordinary and kernel decisions.
Small expressions can hide expensive definitions or use nonstandard instances.
-/

open Lean Lean.Kernel.Nbe

structure Dimension where
  len : Nat

def projected := decide ((Dimension.mk (1 + 1)).len ≤ 2)
def trivialLt := decide (1 < 3)
def trivialNe := decide (3 ≠ 0)
def trivialFalse := decide (3 ≤ 2)
def medium := decide (Nat.mul 7 6 = 42)
def negated := decide (Nat.mul 7 6 ≠ 42)
def costly := (List.range 400).sum
def concealed := decide (costly = 79800)
def implication := decide (1 ≤ 2 → costly = 79800)
def nested := decide ((Dimension.mk costly).len ≤ 79800)
def decisionInstance : Decidable (1 ≤ 2) := isTrue (by decide)
def custom := @decide (1 ≤ 2) decisionInstance
def unusual := decide (@OfNat.ofNat Nat 1 ⟨(7 : Nat)⟩ = 7)
def power := decide (2 ^ 100 = (1267650600228229401496703205376 : Nat))
def byte := decide ((UInt8.ofNat 300).toNat = 44)
def byteNe := decide ((UInt8.ofNat 300).toNat = 300)
def byteRange := decide (48 ≤ (UInt8.ofNat 51).toNat ∧ (UInt8.ofNat 51).toNat ≤ 57 →
  ((4294967248 + (UInt8.ofNat 51).toUInt32) &&& 255) < 10)
def bounded := decide (∀ n < 20, n + 1 ≤ 20)
opaque token : Nat := 7
def blocked := decide (token = 7)
def shared (x : Nat) := let y := x + 1; y + y == 16

run_meta do
  let env ← getEnv
  let k := env.toKernelEnv
  let body := fun n => do
    let some (.defnInfo d) := env.find? n | throwError "expected definition {n}"
    pure d.value
  for n in [``trivialLt, ``trivialNe, ``trivialFalse] do
    let e ← body n
    unless Light.route e == .whnf do throwError "missed simple decision {e}"
  for n in [``concealed, ``nested, ``custom, ``blocked, ``medium, ``negated, ``unusual] do
    let e ← body n
    if Light.route e == .whnf then throwError "classified arbitrary computation as trivial: {e}"
  for n in [``projected, ``medium] do
    let e ← body n
    unless Light.route e == .light && evalBoolLight k e Light.fuel == .true do
      throwError "expected a light reduction of {e}"
  for n in [``bounded, ``power] do
    unless Light.route (← body n) == .full do throwError "expected the full evaluator for {n}"
  let check := fun e expected => do
    let r := evalBoolLight k e 512
    unless r == expected do throwError "light evaluator returned {r} for {e}"
    unless Spec.evalBool k e 1500 == r do throwError "specification disagreed for {e}"
    let v ← ofExceptKernelException (Kernel.whnf env {} e)
    unless v == toExpr (r == .true) do throwError "kernel disagreed for {e}"
  for n in [``projected, ``trivialLt, ``trivialNe, ``medium, ``custom, ``unusual, ``byte] do
    check (← body n) .true
  for n in [``trivialFalse, ``negated, ``byteNe] do check (← body n) .false
  check (mkApp (mkConst ``shared) (mkRawNatLit 7)) .true
  let e ← body ``medium
  unless evalBoolLight k e 0 == .undef && evalBoolLight k e 512 0 == .undef do
    throwError "ignored a resource bound"
  for x in [← body ``blocked, ← body ``concealed, mkBVar 0, mkFVar ⟨`x⟩, mkMVar ⟨`m⟩] do
    unless evalBoolLight k x 64 == .undef do throwError "expected no answer for {x}"
  let limit : USize := 134217728
  let cache : CodeCache k limit ← IO.mkRef #[]
  for (n, expected) in [(``trivialLt, LBool.undef), (``projected, .true), (``negated, .false),
      (``byteRange, .true)] do
    let r ← evalDecisionCached k (← body n) limit cache
    unless r == expected && (← cache.get).isEmpty do throwError "unexpected dispatch for {n}"
  for n in [``concealed, ``implication] do
    let hidden ← body n
    unless Light.route hidden == .light && evalBoolLight k hidden (Light.budget hidden) == .undef do
      throwError "expected the lightweight attempt to run out of fuel on {n}"
    cache.set #[]
    unless (← evalDecisionCached k hidden limit cache) == .true && !(← cache.get).isEmpty do
      throwError "failed to restart with sharing on {n}"
  let lookup := fun n => if n == ``Nat.decLe then none else k.find? n
  unless evalBoolLight (.custom lookup 64 64) (← body ``projected) 512 == .undef do
    throwError "ignored a hidden declaration"
  let noByte := fun n => if n == ``UInt8.ofNat then none else k.find? n
  unless evalBoolLight (.custom noByte 64 64) (← body ``byte) 512 == .undef do
    throwError "ignored a hidden byte conversion"

example : (Dimension.mk (1 + 1)).len ≤ 2 := by decide
example : (Dimension.mk (1 + 1)).len ≤ 2 := by decide +kernel
example : Nat.mul 7 6 = 42 := by decide
example : Nat.mul 7 6 = 42 := by decide +kernel
set_option maxRecDepth 8192 in
example : costly = 79800 := by decide
example : costly = 79800 := by decide +kernel
example : True := by
  fail_if_success have : Nat.mul 7 6 ≠ 42 := by decide
  fail_if_success have : Nat.mul 7 6 ≠ 42 := by decide +kernel
  trivial
