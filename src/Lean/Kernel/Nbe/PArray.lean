/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.Data.Array.Lemmas
import Init.Omega

/-!
Persistent arrays for shared NbE values. Each node stores its first 32 elements
directly. Distribute the rest over 32 children by the low digit of the index.
Growing the array never changes the path to an existing element.
-/

namespace Lean.Kernel.Nbe

inductive PArray.Node (α : Type) where
  | mk (data : Array α) (children : Array (Node α))

structure PArray (α : Type) where
  root : PArray.Node α
  size : Nat

namespace PArray
variable {α : Type}

def empty : PArray α := ⟨.mk #[] #[], 0⟩

namespace Node

-- All children share one subtree. The size check in PArray.get? hides
-- unused slots in the last level.
def replicate (n : Nat) (x : α) : Node α :=
  let xs := Array.replicate (min n 32) x
  if n ≤ 32 then .mk xs #[]
  else .mk xs (Array.replicate 32 (replicate (n / 32) x))
termination_by n
decreasing_by omega

def get? (t : Node α) (i : Nat) : Option α :=
  let .mk xs cs := t
  if i < 32 then xs[i]? else
    cs[i % 32]?.bind fun c => c.get? (i / 32 - 1)
termination_by i
decreasing_by omega

-- In a dense array a new slot is always the next one.
@[inline] def put (xs : Array α) (i : Nat) (x : α) : Array α :=
  if h : i < xs.size then xs.set i x
  else if i == xs.size then xs.push x
  else xs ++ Array.replicate (i + 1 - xs.size) x

-- Extract the child before recursing so an unshared path can be updated in place.
@[inline] def modifyChild (cs : Array (Node α)) (i : Nat) (f : Node α → Node α) :=
  if i < cs.size then cs.modify i f else put cs i (f (.mk #[] #[]))

def write (t : Node α) (i : Nat) (x : α) : Node α :=
  let .mk xs cs := t
  if i < 32 then .mk (put xs i x) cs else
    .mk xs (modifyChild cs (i % 32) fun c => c.write (i / 32 - 1) x)
termination_by i
decreasing_by omega

def trim (t : Node α) (i : Nat) : Node α :=
  let .mk xs cs := t
  if i < 32 then .mk (if xs.size == i+1 then xs.pop else xs) cs else
    .mk xs (cs.modify (i % 32) fun c => c.trim (i / 32 - 1))
termination_by i
decreasing_by omega
end Node

def replicate (n : Nat) (x : α) : PArray α := ⟨Node.replicate n x, n⟩

def get? (a : PArray α) (i : Nat) : Option α :=
  if i < a.size then a.root.get? i else none

def set (a : PArray α) (i : Nat) (x : α) : PArray α :=
  if i < a.size then ⟨a.root.write i x, a.size⟩ else a

def push (a : PArray α) (x : α) : PArray α :=
  ⟨a.root.write a.size x, a.size+1⟩

def pop (a : PArray α) : PArray α :=
  if a.size ≤ 1 then empty else ⟨a.root.trim (a.size-1), a.size-1⟩

end PArray
end Lean.Kernel.Nbe
