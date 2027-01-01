/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run

import all Lean.Kernel.VM.Refinement.Strict

/-! Primitive calls with a live width and two payloads. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

structure WidthRule (env : Decls) (key : Name) where
  op : Value → Value → Value → Value
  prim : builtin? key = some (.ternary 7 op)
  first : ScalarType
  second : ScalarType
  result : ScalarType
  sound : ∀ {p : Program} {Γ : List Slot} {i : Nat} {x y z : Code} {w a b : Expr},
    StrictLink p i op → NatCode (contextAt env p) p Γ x w .nat →
    NatCode (contextAt env p) p Γ y a first → NatCode (contextAt env p) p Γ z b second →
    NatCode (contextAt env p) p Γ (.call i #[x,y,z]) (.app (.app (.app (.const key []) w) a) b) result

def WidthRule.emit {env : Decls} {Γ : List Slot} {key : Name}
    (op : WidthRule env key) (next : Lower env) (w a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.const key []) w) a) b) ds) := do
  let isBV := key.getPrefix == ``BitVec
  let n ← next Γ w ds
  let n := if isBV then n.guardNat? env.maxExponent? else n
  let n := if key == ``BitVec.cons then n.guardNat? env.maxShift? else n
  let x ← next Γ a n.decls
  let x := if isBV then x.guardNat? env.maxExponent? else x
  let y ← next Γ b x.decls
  let y := if key == ``BitVec.shiftLeft then y.guardNat? env.maxShift? else y
  if h : n.data? = some .nat ∧ x.data? = some op.first ∧ y.data? = some op.second then
    return .call key _ op.prim #[n.code,x.code,y.code] op.result y.decls
      (n.grows.trans (x.grows.trans y.grows)) fun p view keep link =>
        op.sound ⟨link.bound,implements link⟩
          (n.data h.1 p view (x.grows.trans (y.grows.trans keep)))
          (x.data h.2.1 p view (y.grows.trans keep)) (y.data h.2.2 p view keep)
  else none

end Lean.Kernel.VM.Core
