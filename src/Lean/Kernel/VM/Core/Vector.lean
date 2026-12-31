/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Vector
import all Lean.Kernel.VM.Refinement.Link

/-! Represent a vector by its array. Both indexing operations use the same read instruction. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def lowerVector {env : Decls} (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``Vector.size [_]) _) b) _ => do
    if ok : Vec.checkSize (context env) then
      let ⟨ds,x,.data .nat,g,h⟩ ← next Γ b ds | none
      return .scalar ds x .nat g fun p view keep => .vectorSize ok ⟨(h p view keep).sound⟩
    else none
  | .app (.app (.app (.app (.const ``Vector.mk [_]) _) _) t) _ => do
    if ok : Wrapper.construct (context env) Vec.layer Vec.mk then
      let ⟨ds,x,.data (.array ty),g,h⟩ ← next Γ t ds | none
      return .scalar ds x (Vec.rep ty) g fun p view keep => .vectorMk ok ⟨(h p view keep).sound⟩
    else none
  | .app (.app (.const ``Array.toVector [_]) _) t => do
    if ok : Wrapper.construct (context env) Vec.layer Vec.cast then
      let ⟨ds,x,.data (.array ty),g,h⟩ ← next Γ t ds | none
      return .scalar ds x (Vec.rep ty) g fun p view keep => .toVector ok ⟨(h p view keep).sound⟩
    else none
  | .app (.app (.app (.const ``Vector.toArray [_]) _) _) t => do
    if ok : Wrapper.check (context env) [Vec.layer] Vec.view then
      let ⟨ds,x,.data (.wrap ⟨``Vector,``Vector.mk⟩ (.array ty)),g,h⟩ ← next Γ t ds | none
      return .scalar ds x (.array ty) g fun p view keep => .vectorArray ok ⟨(h p view keep).sound⟩
    else none
  | .app (.app (.app (.const ``Vector.replicate [_]) _) b) z => do
    if ok : Vec.checkReplicate (context env) then
      let ⟨ds,x,.data .nat,g,h⟩ ← next Γ b ds | none
      let ⟨ds,y,.data ty,g',h'⟩ ← next Γ z ds | none
      match op : builtin? ``Vector.replicate with
      | some prim =>
        return .call ``Vector.replicate prim op #[.erased,x,y] (Vec.rep ty) ds (g.trans g')
          fun p view keep link => .vectorReplicate (link.general (by intro h; cases h) (by decide) rfl)
            ok ⟨(h p view (g'.trans keep)).sound⟩ ⟨(h' p view keep).sound⟩
      | none => none
    else none
  | .app (.app (.app (.const ``Vector.get [u]) α) n) t => do
    let x ← next Γ t ds
    let some (.wrap ⟨``Vector,``Vector.mk⟩ (.array _)) := x.data? | none
    captureAfter next (← Inline.lift (.app (.app (.const ``Vector.get [u]) α) n) 2) x Vec.idx
  | .app (.app (.app (.app (.const ``Vector.get [_]) _) _) t) z => do
    if ok : ArrayAccess.vector (context env) ``Vector.get then
      let ⟨ds,x,.data (.wrap ⟨``Vector,``Vector.mk⟩ (.array ty)),g,h⟩ ← next Γ t ds | none
      let y ← next Γ z ds
      if idx : y.data? = some Vec.idx then
        return .call ``Vector.get _ Vec.builtin #[.erased,.erased,x,y.code] ty y.decls (g.trans y.grows)
          fun p view keep link => .vectorGet ⟨link.bound,implements link⟩ ok
            ⟨(h p view (y.grows.trans keep)).sound⟩ (y.data idx p view keep)
      else none
    else none
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem [_,_,_]) _)
      _) _) _) (.app (.app (.const ``Vector.instGetElemNatLt [_]) _) _)) t) z) _ => do
    if ok : ArrayAccess.vectorAccess (context env) ``Vector.instGetElemNatLt then
      let ⟨ds,x,.data (.wrap ⟨``Vector,``Vector.mk⟩ (.array ty)),g,h⟩ ← next Γ t ds | none
      let ⟨ds,y,.data .nat,g',h'⟩ ← next Γ z ds | none
      return .call ``Vector.get _ Vec.builtin #[.erased,.erased,x,y] ty ds (g.trans g')
        fun p view keep link => .vectorElem ⟨link.bound,implements link⟩ ok
          ⟨(h p view (g'.trans keep)).sound⟩ ⟨(h' p view keep).sound⟩
    else none
  | _ => none

end Lean.Kernel.VM.Core
