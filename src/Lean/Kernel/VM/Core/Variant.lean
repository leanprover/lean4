/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Run

/-! A dependent result can use several disjoint value representations. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

namespace Variant

def select (y : ScalarType) (v : Value) : Value :=
  if Widen.tag v = some y then v else .stuck .anonymous

theorem valid {x y : ScalarType} {c : Refinement.Context} {v s t}
    (ok : Widen.Tagged x) (h : (x.rep c).holds (v,s) t) :
    (y.rep c).holds (unaryResult (select y) v,s) t := by
  unfold unaryResult
  split
  · exact ScalarType.stuck ..
  unfold select
  split
  · exact ok c _ t h _ (by assumption)
  · exact ScalarType.stuck ..

end Variant

def Output.select {env : Decls} {Γ ds e} (x : Output env Γ e ds)
    (y a b : ScalarType) (choice : x.result = .data (.choice a b)) : Output env Γ e ds := Id.run do
  let some ⟨ok,some _⟩ := Widen.scalarChoice y (.choice a b) | return x
  let f := Variant.select y
  let decl : Decl := ⟨.anonymous,1,1,0,.prim (.unary f) .anonymous .opaqueFn,false⟩
  return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) y (x.grows.trans (.push decl))
    fun p fields keep => by
      obtain ⟨lt,atIndex⟩ := keep.last
      have read := x.raw choice p fields ((Extends.push decl).trans keep)
      apply NatCode.ofSucc
      intro vs ρ limit slots d s live
      refine Realizes.unaryPrim (f := f) live lt ⟨_,_,by rw [atIndex]⟩
        (read.demand.sound limit slots d) ?_
      exact fun _ _ h => Variant.valid ok h

@[inline] def Lower.expect {env : Decls} (next : Lower env)
    (ty : ScalarType) : Lower env := fun Γ e ds => do
  let x ← next Γ e ds
  match h : x.result with
  | .data (.choice a b) => return x.select ty a b h
  | _ => return x

-- Ordinary definitions use recursors to consume the same scalar values.
def Output.forMajor {env : Decls} {Γ ds e} (x : Output env Γ e ds)
    (ind : Name) : Output env Γ e ds :=
  match h : x.result with
  | .data (.choice a b) =>
    if ind == ``String then x.select .utf8 a b h
    else if ind == ``ByteArray then x.select .bytes a b h
    else match signature? (.const ind []) with
    | some (.data ty) => x.select ty a b h
    | _ => x
  | _ => x

end Lean.Kernel.VM.Core
