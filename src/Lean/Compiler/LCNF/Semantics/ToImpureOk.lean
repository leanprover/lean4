/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Heap.Contracts
public import Lean.Compiler.LCNF.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The assumption on the input of the impure passes:
- the `decls` output of `toImpure`
- the state of the compiler after `toImpure`
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- `sig'` corresponds to `sig` after applying the boxing pass. -/
structure _root_.Lean.Compiler.LCNF.Signature.IsBoxedOf (sig' sig : Signature .impure) : Prop where
  /-- The return type needs to be boxed. -/
  type : sig'.type = sig.type.boxed
  /-- Arity remains the same -/
  arity : sig'.params.size = sig.params.size
  /-- Params agree up to boxing and `sig'` has no borrows. -/
  params
    : ∀ (i : Nat) (h : i < sig'.params.size) (h' : i < sig.params.size),
      sig'.params[i].type = sig.params[i].type.boxed ∧ sig'.params[i].borrow = false

/-- No boxed versions of `decls` have been registered in `sigs` yet. -/
def BoxingNamesUnsaved (decls : Array (Decl .impure)) (sigs : Std.HashMap Name (Signature .impure))
    : Prop :=
  ∀ decl ∈ decls,
    sigs[mkBoxedName decl.name]? = none
      ∧ ∀ i, sigs[decl.name ++ (`_boxed_const).appendIndexAfter i]? = none

/-- The auxCache contains only entries consistent with `sigs`. -/
def AuxCacheSound
    (sigs : Std.HashMap Name (Signature .impure)) (cache : List (AuxDeclCacheKeyModel × Name))
    : Prop :=
  ∀ (d : Decl .impure) (a : Name),
    (⟨.impure, d⟩, a) ∈ cache
      → (∀ f fB, (f, fB) ∈ borrowedVariants → a ≠ f ∧ a ≠ fB)
        ∧ ∃ sig,
          sigs[a]? = some sig ∧ sig.params.size = d.params.size
            ∧ ScalarTy.ofExpr? sig.type = ScalarTy.ofExpr? d.type
            ∧ (IsIgnoredTy sig.type → IsIgnoredTy d.type)

/--
Every constructor `info` constructed by a `let` or matched by a `cases` alternative in the first
instruction has a `CtorInfo` consistent with any recorded result layout that lists it.
-/
def Head.ResultLayoutsCtorOk (rls : Std.HashMap Name ResultLayout) : Head → Prop
  | .let decl =>
    ∀ info as h,
      decl.value = .ctor info as h
        → ∀ (f : Name) (rl : ResultLayout),
          rls[f]? = some rl → rl.ctors[info.cidx]? = some info.name
            → info.size = rl.numObjs ∧ info.usize = 0 ∧ info.ssize = 0
  | .cases _ _ _ ctors =>
    ∀ info,
      some info ∈ ctors
        → ∀ (f : Name) (rl : ResultLayout),
          rls[f]? = some rl → rl.ctors[info.cidx]? = some info.name
            → info.size = rl.numObjs ∧ info.usize = 0 ∧ info.ssize = 0
  | _ => True

/--
Every constructor in `decl` has a `CtorInfo` consistent with any recorded result layout that lists
it.
-/
abbrev Decl.ResultLayoutsCtorOk (rls : Std.HashMap Name ResultLayout) : Decl .impure → Prop :=
  Decl.AllH (Head.ResultLayoutsCtorOk rls)

/-- The assumptions that are purely about the state or context after `toImpure`. -/
structure ToImpureStateOk (s : CompilerM.StateModel) (ctx : CompilerM.ContextModel) : Prop where
  /-- The phase has been switched to `.impure`. -/
  phase : ctx.phase = .impure
  /-- names in `impureSigs` are consistent. -/
  sigNames : ∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f
  /-- Nullary functions have no result layout. -/
  nullaryResultLayout
    : ∀ (f : Name) (sig : Signature .impure),
      s.impureSigs[f]? = some sig → sig.params.isEmpty → s.resultLayouts[f]? = none
  /--
  Every recorded result layout has:
  - a positive number of object fields
  - belongs to a non-extern, non-builtin, non-boxed declaration
  - any registered signature for it has object return type
  -/
  resultLayoutsOk
    : ∀ (f : Name) (rl : ResultLayout),
      s.resultLayouts[f]? = some rl
        → 0 < rl.numObjs ∧ f ∉ builtinNames ∧ ¬ IsBoxedName f ∧ isExtern s.env f = false
          ∧ ∀ (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.type = ImpureType.object
  /-- The cache is free of the boxed declaration names we will generate later on. -/
  cacheNames : ∀ e ∈ s.auxDeclCache, ¬ IsBoxedName e.2
  cacheSound : AuxCacheSound s.impureSigs s.auxDeclCache
  /-- All types used in the local context are proper LCNF impure types. -/
  lctxTypes : LCtxModel.ImpureTypesKnown s.lctx
  /--
  The variable name generator will not generate names that already occur in the local context.
  -/
  lctxFresh
    : ∀ i,
      s.ngen.idx ≤ i
        → let id := FVarId.mk (.num s.ngen.namePrefix i)
          (s.lctx.letDecls .impure)[id]? = none ∧ (s.lctx.params .impure)[id]? = none
            ∧ (s.lctx.funDecls .impure)[id]? = none
  /-- All types used in the signatures are proper LCNF impure types. -/
  sigImpureTypesKnown : SigImpureTypesKnown s.impureSigs
  /-- The signatures of built-ins look like they should. -/
  builtinSigs : BuiltinSigsAgree s.impureSigs
  /-- All runtime built-ins are extern. -/
  builtinsExtern : BuiltinsExtern s.env

/-- The assumption on the output `decls` of `toImpure`. -/
structure ToImpureDeclsOk (decls : Array (Decl .impure)) (s : CompilerM.StateModel) : Prop where
  /-- The declarations must be syntactically well-formed, e.g. not bind variables twice. -/
  wf : Decls.WF decls
  /--
  The declarations are typed correctly up to boxing. This is a fundamental assumption we rely on to
  be able to do certain transformations.
  -/
  typed : ∀ decl ∈ decls, Decl.ImpureTyped s.sigs decl
  /-- The declarations do not make use of any names reserved for later use. -/
  names : BoxingNamesFree decls
  /-- Variable names are not reused across declarations. -/
  vars : (decls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys
  /-- Declarations and their content are properly recorded in the local context. -/
  lctx : ∀ decl ∈ decls, Decl.InLCtx s.lctx decl
  /-- All declarations have a registered signature. -/
  saved : ∀ decl ∈ decls, s.impureSigs[decl.name]? = some decl.toSignature
  /-- We are not redefining any builtins. -/
  builtinNames : ∀ decl ∈ decls, decl.name ∉ builtinNames
  /--
  The declarations do not call the borrowing variants of `builtins`, which the impure passes
  introduce.
  -/
  noBorrowedCalls : ∀ decl ∈ decls, Decl.NoBorrowedCalls decl
  /-- Every freshly allocated `ctor` is fully initialized with sset/uset before being accessed. -/
  ctorsCovered : ∀ decl ∈ decls, Decl.CtorsCovered decl
  /-- Imported declarations that need boxed versions have them. -/
  imported
    : ∀ f sig,
      NeedsBoxed s.env s.sigs f → s.impureSigs[f]? = some sig → (∀ d ∈ decls, d.name ≠ f)
        → ∃ sig', s.impureSigs[mkBoxedName f]? = some sig' ∧ sig'.IsBoxedOf sig
  unsaved : BoxingNamesUnsaved decls s.impureSigs
  /--
  The store has no result layouts for the `_boxed_const` declarations that `explicitBoxing` creates
  for `decls`.
  -/
  unsavedResultLayouts
    : ∀ decl ∈ decls, ∀ i, s.resultLayouts[decl.name ++ (`_boxed_const).appendIndexAfter i]? = none
  /--
  Every constructor in `decls` has a `CtorInfo` consistent with any recorded result layout that
  lists it.
  -/
  resultLayoutsCtorOk : ∀ decl ∈ decls, Decl.ResultLayoutsCtorOk s.resultLayouts decl
  cacheFresh
    : ∀ d ∈ decls, ∀ i, ∀ e ∈ s.auxDeclCache, e.2 ≠ d.name ++ (`_boxed_const).appendIndexAfter i

/-- The assumptions on the input of the impure passes. -/
structure ToImpureOk
  (decls : Array (Decl .impure)) (s : CompilerM.StateModel) (ctx : CompilerM.ContextModel)
  : Prop
  extends ToImpureStateOk s ctx, ToImpureDeclsOk decls s

end Lean.Compiler.LCNF.Sem
