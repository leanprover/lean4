module

import Lean
public meta import Lean.Compiler.LCNF.PhaseExt

/-! Bounded mutual tail-call fusion and rejected cases related to #11795. -/

public section

set_option compiler.check true
set_option compiler.tailLoop true
set_option compiler.postponeCompile false

-- Direct mutual calls. The next state reads both old slots even when they alias.
mutual
  def swapA (n x y : Nat) : Nat :=
    match n with
    | 0 => x + 2*y
    | k+1 => swapB k y (x+1)
  def swapB (n x y : Nat) : Nat :=
    match n with
    | 0 => 5*x + y
    | k+1 => swapA k y (x+1)
end

-- The worker receives two aliases of a projection plus its owner. A push
-- through one alias must preserve the other alias and the original pair.
mutual
  def carry (n : Nat) (p : Nat × Array Nat) : Nat :=
    match n with
    | 0 => p.1 + p.2.size
    | k+1 => pushStep k p.2 p p.2
  def pushStep (n : Nat) (a : Array Nat) (p : Nat × Array Nat) (b : Array Nat) : Nat :=
    match n with
    | 0 => p.1 + a.size + 2*p.2.size + 3*b.size
    | k+1 =>
      let a' := a.push p.1
      carry k (p.1 + p.2.size + b.size, a')
end

-- Negative control. A real addition remains after the call on one edge.
mutual
  def postA (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | k+1 => postB k + 3
  def postB (n : Nat) : Nat :=
    match n with
    | 0 => 7
    | k+1 => postA k
end

private def check (label : String) (n got expected : Nat) : IO Unit := do
  unless got == expected do
    throw <| IO.userError s!"{label} n={n} got {got}, expected {expected}"

def checkControls : IO Unit := do
  let x := 2^160 + 5
  for n in *...129 do
    let q := n / 2
    let even := n % 2 == 0
    for y in [x, x+17, 0] do
      let a := if even then x+q else y+q
      let b := if even then y+q else x+q+1
      check "swapA" n (swapA n x y) (if even then a + 2*b else 5*a + b)
      check "swapB" n (swapB n x y) (if even then 5*a + b else a + 2*b)
    let xs := #[x, x+1, x+2]
    let mark := x + 2*q*xs.size + q*(q-1)
    check "carry" n (carry n (x, xs)) (mark + (if even then 1 else 6) * (xs.size+q))
    check "postA" n (postA n) ((if even then 1 else 10) + 3*q)
    check "postB" n (postB n) ((if even then 7 else 1) + 3*q)
  pure ()

-- The call is followed by an observable addition.
mutual
  def finishA : Nat → Nat
    | 0 => 2
    | k+1 => finishB k + 5
  def finishB : Nat → Nat
    | 0 => 3
    | k+1 => finishA k
end

-- One peer explicitly rules out inlining.
mutual
  def keepA : Nat → Nat
    | 0 => 7
    | k+1 => keepB k
  @[noinline] def keepB : Nat → Nat
    | 0 => 9
    | k+1 => keepA k
end

-- Removing any one vertex still leaves a two-cycle.
mutual
  def left3 : Nat → Nat
    | 0 => 0
    | k+1 => if k % 2 == 0 then middle3 k else right3 k
  def middle3 : Nat → Nat
    | 0 => 1
    | k+1 => if k % 2 == 0 then right3 k else left3 k
  def right3 : Nat → Nat
    | 0 => 2
    | k+1 => if k % 2 == 0 then left3 k else middle3 k
end

def checkRejections : IO Unit := do
  for n in *...129 do
    let r := n % 2
    let a := 5 * (n / 2)
    let got := [finishA n, finishB n, keepA n, keepB n, left3 n, middle3 n, right3 n]
    let expected := [a + 2 + 6*r, a + 3 - r, 7 + 2*r, 9 - 2*r, r, r+1, (r+2)%3]
    unless got == expected do throw <| IO.userError s!"n={n} got {got}, expected {expected}"
  pure ()

run_meta do
  for (header, peer) in [(`swapA, `swapB), (`carry, `pushStep)] do
    let some decl ← Lean.Compiler.LCNF.getMonoDecl? header
      | throwError "missing loop header {header}"
    let .code body := decl.value | throwError "missing loop body {header}"
    body.forM fun code => do
      if let .let decl _ := code then
        if let .const name .. := decl.value then
          if name == peer then
            throwError "unfused mutual tail call from {header} to {peer}"

def main : IO Unit := do
  checkControls
  checkRejections
