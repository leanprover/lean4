module
public meta import Lean.Elab.Command

/-!
Check the CZX associator and the two Z₃ fusion trees with `decide +kernel`.
TNLean's `decide_sparse` rewrites matrix products to use `sparseDot` before
calling the tactic. Use that form directly and compare entries pointwise.
Tests check one entry of each identity. Benchmarks check every entry.

Adapted from TNLean's MPS/Examples/CZX/CZXDecoratedTensor and CZXDecoratedFusion,
MPS/Examples/Z3/Z3AnomalyTreeData and Z3AnomalyTreeUUU, and
MPS/FundamentalTheorem/Compression/SparseEvaluation.
Copyright (c) 2026 Sirui Lu and TNLean contributors. Apache-2.0.
https://github.com/LionSR/TNLean/tree/06238bbb0eb7381acc66709c5dd648b8936c9dd3/TNLean
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
local elab "#bench " name:ident " : " p:term " small " sample:term : command => do
  let full := (← IO.getEnv "TEST_BENCH") == some "1"
  let goal := if full then p else sample
  let start ← IO.monoNanosNow
  elabCommand (← `(theorem $name : $goal := by decide +kernel))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: {name.getId} {elapsed.toFloat / 1e9} s"

abbrev Matrix (R : Type) (m n : Nat) := Fin m → Fin n → R

section
variable {R : Type} [DecidableEq R] [OfNat R 0] [OfNat R 1] [Mul R] [Add R]

def sparseMulEntry (a b : R) : R :=
  if a = 0 then 0 else if b = 0 then 0 else if a = 1 then b else if b = 1 then a else a * b

def sparseDot : (n : Nat) → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => 0
  | n + 1, f, g =>
    if f 0 = 0 then sparseDot n (fun i => f i.succ) (fun i => g i.succ)
    else if g 0 = 0 then sparseDot n (fun i => f i.succ) (fun i => g i.succ)
    else sparseMulEntry (f 0) (g 0) + sparseDot n (fun i => f i.succ) (fun i => g i.succ)

def mul {l m n : Nat} (a : Matrix R l m) (b : Matrix R m n) : Matrix R l n :=
  fun i j => sparseDot m (a i) (fun k => b k j)

end

local infixl:70 " ⬝ " => mul

namespace CZX

abbrev Tensor (n : Nat) := Fin 2 → Fin 2 → Matrix Int n n

def tensor : Tensor 2
  | 0, 1 => fun _ j => if j = 0 then 1 else 0
  | 1, 0 => fun i j => if j = 0 then 0 else if i = 0 then -1 else 1
  | _, _ => fun _ _ => 0

-- Stack another copy of the tensor, using the low bit for its bond index.
def stack {n : Nat} [NeZero n] (a : Tensor n) : Tensor (n * 2) := fun i j x y =>
  let term (k : Fin 2) :=
    a i k (Fin.ofNat n (x.val / 2)) (Fin.ofNat n (y.val / 2)) *
    tensor k j (Fin.ofNat 2 x.val) (Fin.ofNat 2 y.val)
  term 0 + term 1

def cube := stack (stack tensor)

def left : Matrix Int 2 8 := fun i j => if j.val = 4 + i.val then 1 else 0

def right : Matrix Int 8 2 := fun i j =>
  if i.val / 4 = j.val then (if i.val % 4 < 2 then -1 else 1) else 0

abbrev associator (i₀ j₀ i₁ j₁ i₂ j₂ a b : Fin 2) : Prop :=
  (left ⬝ cube i₀ j₀ ⬝ cube i₁ j₁ ⬝ cube i₂ j₂ ⬝ right) a b =
    -((tensor i₀ j₀ ⬝ tensor i₁ j₁ ⬝ tensor i₂ j₂) a b)

#bench czxAssoc : ∀ i j k l m n a b, associator i j k l m n a b
  small associator 0 1 1 0 0 1 0 0

end CZX

namespace Z3

-- a + bω, where ω² = -1 - ω.
structure EisensteinInt where
  a : Int
  b : Int
  deriving DecidableEq

instance : OfNat EisensteinInt 0 := ⟨⟨0, 0⟩⟩
instance : OfNat EisensteinInt 1 := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

def fusion : Matrix EisensteinInt 2 4
  | 0, 3 => ⟨-1, 0⟩
  | 1, 2 => ⟨0, -1⟩
  | _, _ => 0

def scalar : Matrix EisensteinInt 1 4 := fun _ j => if j = 3 then 1 else 0

-- Multiply the scalar row by fusion ⊗ I and I ⊗ fusion, respectively.
def left : Matrix EisensteinInt 1 8 :=
  scalar ⬝ fun i j =>
    if i.val % 2 = j.val % 2 then
      fusion (Fin.ofNat 2 (i.val / 2)) (Fin.ofNat 4 (j.val / 2))
    else 0

def right : Matrix EisensteinInt 1 8 :=
  scalar ⬝ fun i j =>
    if i.val / 2 = j.val / 4 then fusion (Fin.ofNat 2 i.val) (Fin.ofNat 4 j.val) else 0

-- Each nonzero letter has a single nonzero column.
def triple : Fin 3 → Fin 3 → Matrix EisensteinInt 8 8
  | 0, 0 => fun i j =>
    if j = 6 then (#v[1, 1, ⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, -1⟩, ⟨-1, -1⟩, 1, 1] :
      Vector EisensteinInt 8).get i else 0
  | 1, 1 => fun i j =>
    if j = 3 then (#v[1, ⟨0, 1⟩, ⟨-1, -1⟩, 1, 1, ⟨0, 1⟩, ⟨-1, -1⟩, 1] :
      Vector EisensteinInt 8).get i else 0
  | 2, 2 => fun i j =>
    if j = 5 then (#v[1, ⟨-1, -1⟩, 1, ⟨-1, -1⟩, ⟨0, 1⟩, 1, ⟨0, 1⟩, 1] :
      Vector EisensteinInt 8).get i else 0
  | _, _ => fun _ _ => 0

def identity (i j : Fin 3) : Matrix EisensteinInt 1 1 := fun _ _ => if i = j then 1 else 0

abbrev pair (tree : Matrix EisensteinInt 1 8) (i j k l : Fin 3) (col : Fin 8) : Prop :=
  (tree ⬝ triple i j ⬝ triple k l) 0 col = (identity i j ⬝ tree ⬝ triple k l) 0 col

#bench z3Left : ∀ i j k l col, pair left i j k l col
  small pair left 0 0 0 0 6

#bench z3Right : ∀ i j k l col, pair right i j k l col
  small pair right 0 0 0 0 6

end Z3
