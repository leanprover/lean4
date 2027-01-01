/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run

/-! A binary primitive receives two compiled arguments and the proof of its table entry. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

/-- Recognize the operation before compiling its operands. Failure of an operand
must not restart compilation of the same expression by unfolding the operation. -/
abbrev Emitter (env : Decls) (e : Expr) :=
  (Γ : List Slot) → (ds : DeclBuffer env) → Option (Output env Γ e ds)

structure BinaryRule (env : Decls) (name : Name) where
  key : Name
  op : Prim
  prim : builtin? key = some op
  first : ScalarType
  second : ScalarType
  result : ScalarType
  sound : ∀ {p : Program} {Γ : List Slot} {i : Nat} {x y : Code} {a b : Expr},
    BuiltinAt p i key op → NatCode (contextAt env p) p Γ x a first → NatCode (contextAt env p) p Γ y b second →
    NatCode (contextAt env p) p Γ (.call i #[x,y]) (.app (.app (.const name []) a) b) result

def BinaryRule.emit {env : Decls} {Γ : List Slot} {name : Name}
    (op : BinaryRule env name) (recur : Lower env) (a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const name []) a) b) ds) := do
  let x ← recur.expect op.first Γ a ds
  let x := if name.getPrefix == ``BitVec then x.guardNat? env.maxExponent? else x
  let y ← recur.expect op.second Γ b x.decls
  let y := if name == ``Int.pow then y.guardNat? env.maxExponent? else y
  if h : x.data? = some op.first ∧ y.data? = some op.second then
    return .call op.key op.op op.prim #[x.code,y.code] op.result y.decls (x.grows.trans y.grows)
      fun p view keep link => op.sound link
        (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
  else none

end Lean.Kernel.VM.Core
