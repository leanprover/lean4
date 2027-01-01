/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Generic.Scalar
public import Lean.Compiler.LCNF.Semantics.Base
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! Basic infrastructure around signature stores provided to the semantics. -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

structure Sig where
  signature : Signature .impure
  resultLayout : Option ResultLayout

/-- The signature of each callable function. For functions that do not exist this is `none`. -/
abbrev Sigs := Name → Option Sig

/-- The parameters of `f`. -/
def Sigs.params (sigs : Sigs) (f : Name) : Option (Array (Param .impure)) :=
  (sigs f).map (·.signature.params)

/-- The result type of `f`. -/
def Sigs.ret (sigs : Sigs) (f : Name) : Option Expr := (sigs f).map (·.signature.type)

/-- The result layout of `f` if available. -/
def Sigs.resultLayout (sigs : Sigs) (f : Name) : Option ResultLayout :=
  (sigs f).bind (·.resultLayout)

/-- The signatures of the impure declaration store of `s`. -/
abbrev _root_.Lean.Compiler.LCNF.CompilerM.StateModel.sigs (s : CompilerM.StateModel)
    : Sigs := fun f =>
  match s.impureSigs[f]? with
  | some signature => some { signature, resultLayout := s.resultLayouts[f]? }
  | none => none

theorem _root_.Lean.Compiler.LCNF.CompilerM.StateModel.sigs_eq
    {s s' : CompilerM.StateModel}
    (h1 : s'.impureSigs = s.impureSigs) (h2 : s'.resultLayouts = s.resultLayouts)
    : s'.sigs = s.sigs := by
  funext f
  simp [CompilerM.StateModel.sigs, h1, h2]

def IsIgnoredTy (ty : Expr) : Prop := ty = ImpureType.erased ∨ ty = ImpureType.void

/-- Whether values of type `ty` are `lean_object *`s, as opposed to unboxed scalars. -/
def IsObjTy (ty : Expr) : Prop := ty = object ∨ ty = tobject ∨ ty = tagged ∨ ty = erased ∨ ty = void

def _root_.Lean.Compiler.LCNF.LitValue.scalarTy? : LitValue → Option ScalarTy
  | .uint8 _ => some .uint8
  | .uint16 _ => some .uint16
  | .uint32 _ => some .uint32
  | .uint64 _ => some .uint64
  | .usize _ => some .usize
  | .float _ => some .float
  | .float32 _ => some .float32
  | _ => none

theorem tobject_isPossibleRef : ImpureType.tobject.isPossibleRef = true := by
  simp [Lean.Expr.isPossibleRef, ImpureType.tobject]

/--
`f` takes objects and returns an object. This is required for `f` to be used as part of a closure
in the later passes.
-/
def Sigs.ObjConv (sigs : Sigs) (f : Name) : Prop :=
  (∃ ps, sigs.params f = some ps ∧ ∀ p ∈ ps.toList, IsObjTy p.type)
    ∧ ∃ rt, sigs.ret f = some rt ∧ IsObjTy rt ∧ sigs.resultLayout f = none

end Lean.Compiler.LCNF.Sem
