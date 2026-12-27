module
import Lean
meta import Lean.Kernel.Nbe
meta import all Lean.Kernel.Nbe.Spec

/-!
Compare the endpoint check for `Eq.rec` with kernel conversion on supported data.
For convertible endpoints, test both Boolean results using an opaque equality proof.
-/

open Lean Meta Kernel.Nbe

theorem same {α : Sort u} (x : α) : x = x := rfl

noncomputable def transport {α : Sort u} (x y : α) (h : x = y) (b : Bool) : Bool :=
  Eq.rec (motive := fun _ _ => Bool → Bool) Bool.not h b

-- Only trailing proofs can be skipped. The field after `before` still matters.
structure Row (p : Nat → Prop) where
  n : Nat
  before : n = n
  value : Fin (n+1)
  after : p n
  last : after = after

def row (n : Nat) (b : Bool) : Row (fun i => i = i) :=
  ⟨n, rfl, if b then Fin.last n else ⟨0, Nat.zero_lt_succ n⟩, same n, rfl⟩

def quotRow (n : Nat) (b : Bool) := Quot.mk (fun _ _ => True) (row n b)
def arrows (n : Nat) (b : Bool) : Type :=
  if b then (Fin n → Bool) → Nat else (Bool → Fin n) → Nat

def rebuildString (s : String) := String.ofByteArray s.toByteArray s.isValidUTF8
def rebuildBytes (a : ByteArray) := ByteArray.mk (Array.mk a.data.toList)

meta def checkPair (x y : Expr) : MetaM Unit := do
  let env ← getEnv
  let k := env.toKernelEnv
  let α ← ofExceptKernelException (Kernel.check env {} x)
  let β ← ofExceptKernelException (Kernel.check env {} y)
  unless ← ofExceptKernelException (Kernel.isDefEq env {} α β) do
    throwError "expected {x} and {y} to have the same type"
  let eq ← ofExceptKernelException (Kernel.isDefEq env {} x y)
  let result := Spec.sameData k (Spec.eval k 134217728 3000) Spec.maxDataChecks
    [Spec.term x] [Spec.term y]
  unless result == eq do
    throwError "sameData returned {result} for {x} and {y}, kernel returned {eq}"
  unless eq do return
  let u ← getLevel α
  let h := mkApp2 (mkConst ``same [u]) α x
  for b in [true, false] do
    let e := mkApp5 (mkConst ``transport [u]) α x y h (toExpr b)
    let _ ← ofExceptKernelException (Kernel.check env {} e)
    let w ← ofExceptKernelException (Kernel.whnf env {} e)
    let expected := if b then LBool.false else .true
    let spec := Spec.evalBool k e 3000
    let fast := evalBool k e
    unless w == toExpr (!b) && spec == expected && fast == expected do
      throwError "expected {expected} for {e}, got kernel {w}, Spec {spec}, NbE {fast}"

meta def checkPairs (xs : Array Expr) : MetaM Unit := do
  for x in xs do
    for y in xs do
      checkPair x y

run_meta do
  -- The two arrows are propositions. Their domains differ only in the erased universe.
  checkPair (← mkArrow (mkConst ``PUnit [0]) (mkConst ``True))
            (← mkArrow (mkConst ``PUnit [1]) (mkConst ``True))
  let one := mkRawNatLit 1
  for f in [``row, ``quotRow, ``arrows] do
    let mut xs := #[]
    for n in [one, mkRawNatLit 2, mkApp2 (mkConst ``Nat.add) one one] do
      for b in [true, false] do
        xs := xs.push (mkApp2 (mkConst f) n (toExpr b))
    checkPairs xs
  let mut strings := #[]
  let mut bytes := #[]
  for s in ["", "α\x00b", "α\x00c"] do
    let x := mkStrLit s
    let y := Expr.lit (.byteArrayVal s.toUTF8)
    strings := strings.push x |>.push (mkApp (mkConst ``rebuildString) x)
    bytes := bytes.push y |>.push (mkApp (mkConst ``rebuildBytes) y)
  checkPairs strings
  checkPairs bytes
