module

import Lean
public meta import Lean.Compiler.LCNF.PhaseExt

/-! Regression tests for fixed-array loop splitting (#14673). -/

public section

set_option compiler.check true
set_option compiler.loopSplit true
set_option compiler.postponeCompile false

-- No imports, tactics, termination obligations, or dependencies outside Lean.
@[noinline] def cost (xs : Array Nat) : Nat := xs.foldl Nat.add 0
@[noinline] def useSum (s : Nat) (_ : s = s) (i : Nat) : Nat :=
  if i < s then 1 else 0

def fast (xs : Array Nat) : Nat :=
  let s := cost xs
  let rec go (n acc : Nat) : Nat :=
    match n with
    | 0 => acc
    | i+1 => go i (acc + useSum s (Eq.refl s) i)
  go xs.size 0

def slow (xs : Array Nat) : Nat :=
  let s := cost xs
  let rec go (n acc : Nat) : Nat :=
    match n with
    | 0 => acc
    | i+1 => go i (acc + useSum s (Eq.refl (cost xs)) i)
  go xs.size 0


-- A second input slot and a different loop body exercise a real match.
@[noinline] def score (xs : Array Nat) : Nat := xs.foldl Nat.add 1

def positive (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  let s := score xs
  match n with
  | 0 => a
  | i+1 => positive (a+s) xs i

-- The array is still needed after removing its recursive pass-through.
def residual (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  let s := score xs
  match n with
  | 0 => a
  | i+1 => residual (a+s+xs.size) xs i

-- Changing the array makes the hoist incorrect.
def changing (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  let s := score xs
  match n with
  | 0 => a
  | i+1 => changing (a+s) (xs.push 1) i

-- The recursive call has a continuation.
def afterCall (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  let s := score xs
  match n with
  | 0 => a
  | i+1 => afterCall a xs i + s

-- This scan is already control-dependent. Keep it that way.
def guarded (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  match n with
  | 0 => a
  | i+1 => guarded (a + score xs) xs i

-- An additional exit lies inside the continuing branch.
def earlyExit (a : Nat) (xs : Array Nat) (n : Nat) : Nat :=
  let s := score xs
  match n with
  | 0 => a
  | i+1 => if i == 0 then a else earlyExit (a+s) xs i

run_meta do
  for name in [``slow.go, ``positive] do
    let worker := name ++ `_loopWorker
    unless (← Lean.Compiler.LCNF.getBaseDecl? worker).isSome do
      throwError "missing scalar loop worker {worker}"
  for name in [`residual, `changing, `afterCall, `guarded, `earlyExit] do
    if (← Lean.Compiler.LCNF.getBaseDecl? (name ++ `_loopWorker)).isSome then
      throwError "unexpected scalar loop worker for {name}"

def main : IO Unit := do
  for xs in [#[], #[0], #[1, 2, 3], #[0, 2^80, 3], #[2^128]] do
    let sum := xs.toList.sum
    let expected := min xs.size sum
    unless fast xs == expected && slow xs == expected do
      throw <| IO.userError "incorrect loop result"
    for n in [0, 1, 5, 17] do
      let a := 7
      let b := sum + 1
      let total := a + n*b
      let results := [positive a xs n, residual a xs n, changing a xs n,
                      afterCall a xs n, guarded a xs n, earlyExit a xs n]
      let expected := [total, total + n*xs.size, total + n*(n-1)/2, total, total, a+(n-1)*b]
      unless results == expected do
        throw <| IO.userError "incorrect loop rejection behavior"
