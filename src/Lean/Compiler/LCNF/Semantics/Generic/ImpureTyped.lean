/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Generic.Invariants
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
import all Lean.Compiler.LCNF.Basic

/-!
This module contains the definition of the very loose type system that we expect to hold at the
beginning of the Impure phase. Its main job is to force a very loose notion of ABI compatibility at
call barriers. The invariants initially provided here get strengthened throughout the compilation
pipeline towards a more and more strict version of this type system.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- The valid LCNF impure types. -/
def KnownImpureTy (ty : Expr) : Prop :=
  ty = object ∨ ty = tobject ∨ ty = tagged ∨ ty = void ∨ ty = erased ∨ (ScalarTy.ofExpr? ty).isSome

/-- `v` projects a field out of `y`. -/
def LetValue.ProjFrom (v : LetValue .impure) (y : FVarId) : Prop :=
  (∃ i h, v = .oproj i y h) ∨ (∃ i h, v = .uproj i y h) ∨ (∃ n off h, v = .sproj n off y h)

/--
`TyStrictlyCompatible source sink` says that a value arriving at type `source` is strictly compatible
with `sink`. This means we do not have to insert further casts to force compatibility.
-/
inductive TyStrictlyCompatible : Expr → Expr → Prop where
  /-- Equal types are always compatible. -/
  | equal : TyStrictlyCompatible e e
  /--
  The semantics enforce this downcast to be sound during execution time so if this is not compatible
  it already is UB.
  -/
  | tobjectObject : TyStrictlyCompatible ImpureType.tobject ImpureType.object
  /--
  The semantics enforce this downcast to be sound during execution time so if this is not compatible
  it already is UB.
  -/
  | tobjectTagged : TyStrictlyCompatible ImpureType.tobject ImpureType.tagged
  /--
  The semantics enforce this downcast to be sound during execution time so if this is not compatible
  it already is UB.
  -/
  | tobjectVoid : TyStrictlyCompatible ImpureType.tobject ImpureType.void
  /--
  The semantics enforce this downcast to be sound during execution time so if this is not compatible
  it already is UB.
  -/
  | tobjectErased : TyStrictlyCompatible ImpureType.tobject ImpureType.erased
  /-- tobject can take object. -/
  | objectTobject : TyStrictlyCompatible ImpureType.object ImpureType.tobject
  /-- tobject can take tagged. -/
  | taggedTobject : TyStrictlyCompatible ImpureType.tagged ImpureType.tobject
  /-- tobject can take void. -/
  | voidTobject : TyStrictlyCompatible ImpureType.void ImpureType.tobject
  /-- tobject can take erased. -/
  | erasedTobject : TyStrictlyCompatible ImpureType.erased ImpureType.tobject
  /-- They are basically the same up to argument erasure behavior. -/
  | erasedVoid : TyStrictlyCompatible ImpureType.erased ImpureType.void
  /-- They are basically the same up to argument erasure behavior. -/
  | voidErased : TyStrictlyCompatible ImpureType.void ImpureType.erased

/--
`TyBoxingCompatible source sink` says that a value arriving at type `source` is compatible up to
boxing with `sink`. This means it is equivalent or can be made equivalent through boxing/unboxing
-/
inductive TyBoxingCompatible : Expr → Expr → Prop where
  /-- If the types are strictly compatible they are also compatible up to boxing. -/
  | strict (h : TyStrictlyCompatible source sink) : TyBoxingCompatible source sink
  /--
  If the boxed version of a scalar source is strictly compatible with the sink we can make the two
  strictly compatible by inserting a boxing instruction.
  -/
  | boxed (h1 : ScalarTy.ofExpr? source = some sty) (h2 : TyStrictlyCompatible source.boxed sink)
    : TyBoxingCompatible source sink
  /-- tobjects can potentially unbox to anything. -/
  | unboxTobject (h1 : ScalarTy.ofExpr? sink = some sty)
    : TyBoxingCompatible ImpureType.tobject sink
  /-- tagged can only unbox to "small" scalars. -/
  | unboxTagged (h1 : ScalarTy.ofExpr? sink = some sty) (h2 : sink.boxed = ImpureType.tagged)
    : TyBoxingCompatible ImpureType.tagged sink
  /-- object can only unbox to "big" scalars. -/
  | unboxObject (h1 : ScalarTy.ofExpr? sink = some sty) (h2 : sink.boxed = ImpureType.object)
    : TyBoxingCompatible ImpureType.object sink

/-- The typing context. -/
abbrev TCtx := FVarId → Option Expr

namespace TCtx

def bind (K : TCtx) (x : FVarId) (ty : Expr) : TCtx := fun y => if y = x then some ty else K y

def bindParams (K : TCtx) : List (Param .impure) → TCtx
  | [] => K
  | p :: ps => (K.bind p.fvarId p.type).bindParams ps

/-- `x` is marked as potentially being a pointer in `K`. -/
def IsPossibleRef (K : TCtx) (x : FVarId) : Prop := ∃ ty, K x = some ty ∧ ty.isPossibleRef

/-- `a` may be passed at type `ty`, possibly after boxing or unboxing. -/
def ArgFits (K : TCtx) (a : Arg .impure) (ty : Expr) : Prop :=
  match a with
  | .fvar x =>
    ∃ xty, K x = some xty ∧ TyBoxingCompatible xty ty ∧ (ty = ImpureType.object → xty.isPossibleRef)
  | .erased => TyStrictlyCompatible ImpureType.erased ty

def ArgsFit (K : TCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as => K.ArgFits a p.type ∧ K.ArgsFit ps as
  | [], [] => True
  | _, _ => False

/--
In the alternative of the constructor `info` of a `cases` on `x`, `x` is a pointer if `info` has
fields, and not a pointer otherwise.
-/
def refine (K : TCtx) (x : FVarId) (info : CtorInfo) : TCtx :=
  if info.isRef then
    K.bind x ImpureType.object
  else
    match K x with
    | some ty => if ty.isPossibleRef then K.bind x ImpureType.tagged else K
    | none => K

/--
`a` may be stored in an object or passed to a closure: it fits `tobject` and is not a variable of
type `erased`.
-/
def ArgStorable (K : TCtx) (a : Arg .impure) : Prop :=
  K.ArgFits a ImpureType.tobject ∧ ∀ x, a = .fvar x → K x ≠ some ImpureType.erased

end TCtx

/-- The local context of join-points, associating them with their parameters. -/
abbrev JCtx := FVarId → Option (Array (Param .impure))

def JCtx.set (JK : JCtx) (j : FVarId) (ps : Array (Param .impure)) : JCtx := fun j' =>
  if j' = j then some ps else JK j'

/--
The type at which `let _ : ty := v` binds its variable: a call binds it at the result type of the
callee, which `explicitBoxing` casts to `ty` at the uses.
-/
def LetValue.boundTy (sigs : Sigs) (ty : Expr) : LetValue .impure → Expr
  | .fap f _ _ => (sigs.ret f).getD ty
  | _ => ty

/-- The object that `let x := v` allocates, which `sset` and `uset` may fill in. -/
def LetValue.allocated (x : FVarId) (v : LetValue .impure) : FVarId → Prop := fun y =>
  y = x ∧ ∃ info as h, v = .ctor info as h

/-- A let value has type `ty` in `sigs`, `K` up to boxing. -/
inductive LetValue.ImpureTyped (sigs : Sigs) (K : TCtx) : LetValue .impure → Expr → Prop where
  | litUInt8 : ImpureTyped sigs K (.lit (.uint8 x)) ImpureType.uint8
  | litUInt16 : ImpureTyped sigs K (.lit (.uint16 x)) ImpureType.uint16
  | litUInt32 : ImpureTyped sigs K (.lit (.uint32 x)) ImpureType.uint32
  | litUInt64 : ImpureTyped sigs K (.lit (.uint64 x)) ImpureType.uint64
  | litUSize : ImpureTyped sigs K (.lit (.usize x)) ImpureType.usize
  | litFloat : ImpureTyped sigs K (.lit (.float x)) ImpureType.float
  | litFloat32 : ImpureTyped sigs K (.lit (.float32 x)) ImpureType.float32
  | litNatSmall (h : ¬ Nat.isPossibleRef n) : ImpureTyped sigs K (.lit (.nat n)) ImpureType.tagged
  | litNatBig (h : Nat.isPossibleRef n) : ImpureTyped sigs K (.lit (.nat n)) ImpureType.tobject
  | litByteArray : ImpureTyped sigs K (.lit (.byteArray arr)) ImpureType.object
  | litString : ImpureTyped sigs K (.lit (.str str)) ImpureType.object
  | erased (h : IsIgnoredTy ty) : ImpureTyped sigs K .erased ty
  | ctor
    (h1 : as.size = info.size) (h2 : ∀ a ∈ as, K.ArgStorable a)
    (h3 : info.isRef → info.cidx ≤ maxCtorTag) (h4 : info.size ≤ maxCtorNumObjs)
    : ImpureTyped sigs K (.ctor info as h) info.type
  | oproj
    (h1 : ty = ImpureType.object ∨ ty = ImpureType.tobject ∨ ty = ImpureType.tagged)
    (h2 : K.IsPossibleRef y) (h3 : i < UInt32.size)
    : ImpureTyped sigs K (.oproj i y h) ty
  | uproj (h1 : K.IsPossibleRef y) (h2 : i < UInt32.size)
    : ImpureTyped sigs K (.uproj i y h) ImpureType.usize
  | sproj
    (h1 : ScalarTy.ofExpr? ty = some sty) (h2 : K.IsPossibleRef y) (h3 : n < UInt32.size)
    (h4 : offset < UInt32.size)
    : ImpureTyped sigs K (.sproj n offset y h) ty
  | fap
    (h1 : sigs.ret f = some rt) (h2 : sigs.params f = some ps) (h3 : TyBoxingCompatible rt ty)
    (h4 : K.ArgsFit ps.toList as.toList)
    : ImpureTyped sigs K (.fap f as h) ty
  | pap (h1 : sigs.params f = some ps) (h2 : as.size < ps.size) (h3 : ∀ a ∈ as, K.ArgStorable a)
    : ImpureTyped sigs K (.pap f as h) ImpureType.object
  | fvar (h1 : K f = some fty) (h2 : fty.isPossibleRef) (h3 : ∀ a ∈ as, K.ArgStorable a)
    : ImpureTyped sigs K (.fvar f as) ty

mutual

/--
`c` is typed in a function with:
- return type `retTy`,
- join points `JK`
- typing context `K`
- the most recent fresh object `E` that `sset`/`uset` may fill
-/
inductive Code.ImpureTyped (sigs : Sigs) (retTy : Expr)
    : JCtx → TCtx → (FVarId → Prop) → Code .impure → Prop where
  | let
    (h1 : K decl.fvarId = none) (h2 : KnownImpureTy decl.type)
    (h3 : LetValue.ImpureTyped sigs K decl.value decl.type)
    (h4 : Code.ImpureTyped sigs retTy JK
      (K.bind decl.fvarId (LetValue.boundTy sigs decl.type decl.value))
      (LetValue.allocated decl.fvarId decl.value) k)
    : Code.ImpureTyped sigs retTy JK K E (.let decl k)
  -- TODO: h5 currently blocks recjp
  | jp
    (h1 : JK decl.fvarId = none) (h2 : ∀ p ∈ decl.params, K p.fvarId = none ∧ KnownImpureTy p.type)
    (h3 : (decl.params.toList.map (·.fvarId)).Nodup) (h4 : KnownImpureTy decl.type)
    (h5 : Code.ImpureTyped sigs retTy JK (K.bindParams decl.params.toList)
      (fun _ => False)
      decl.value)
    (h6 : Code.ImpureTyped sigs retTy (JK.set decl.fvarId decl.params) K (fun _ => False) k)
    : Code.ImpureTyped sigs retTy JK K E (.jp decl k)
  | jmp (h1 : JK j = some ps) (h2 : K.ArgsFit ps.toList as.toList)
    : Code.ImpureTyped sigs retTy JK K E (.jmp j as)
  | return (h1 : K.ArgFits (.fvar x) retTy) : Code.ImpureTyped sigs retTy JK K E (.return x)
  | unreach (h1 : KnownImpureTy ty) : Code.ImpureTyped sigs retTy JK K E (.unreach ty)
  | cases
    (h1 : KnownImpureTy cs.resultType)
    (h2 : KnownImpureTy (mkConst cs.typeName) ∧ ¬ IsIgnoredTy (mkConst cs.typeName))
    (h3 : K cs.discr = some dty) (h4 : ¬ IsIgnoredTy dty)
    (h5 : TyBoxingCompatible dty (mkConst cs.typeName))
    (h6 : ∀ sty, ScalarTy.ofExpr? dty = some sty → dty = mkConst cs.typeName)
    (h7 : Alts.ImpureTyped sigs retTy JK K cs.typeName cs.discr cs.alts.toList)
    : Code.ImpureTyped sigs retTy JK K E (.cases cs)
  | sset
    (h1 : E x) (h2 : y ≠ x) (h3 : K.IsPossibleRef x) (h4 : ScalarTy.ofExpr? ty = some sty)
    (h5 : K y = some yty) (h6 : TyBoxingCompatible yty ty) (h7 : idx < UInt32.size)
    (h8 : offset < UInt32.size) (h9 : Code.ImpureTyped sigs retTy JK K E k)
    : Code.ImpureTyped sigs retTy JK K E (.sset x idx offset y ty k)
  | uset
    (h1 : E x) (h2 : y ≠ x) (h3 : K.IsPossibleRef x) (h4 : K y = some yty)
    (h5 : TyBoxingCompatible yty ImpureType.usize) (h6 : idx < UInt32.size)
    (h7 : Code.ImpureTyped sigs retTy JK K E k)
    : Code.ImpureTyped sigs retTy JK K E (.uset x idx y k)

inductive Alts.ImpureTyped (sigs : Sigs) (retTy : Expr)
    : JCtx → TCtx → Name → FVarId → List (Alt .impure) → Prop where
  | empty : Alts.ImpureTyped sigs retTy JK K tn discr []
  | default
    (h1 : Code.ImpureTyped sigs retTy JK K (fun _ => False) k)
    (h2 : Alts.ImpureTyped sigs retTy JK K tn discr alts)
    : Alts.ImpureTyped sigs retTy JK K tn discr (.default k :: alts)
  | ctorAlt
    (h1 : info.isRef → mkConst tn = ImpureType.object ∨ mkConst tn = ImpureType.tobject)
    (h2 : Code.ImpureTyped sigs retTy JK (K.refine discr info) (fun _ => False) k)
    (h3 : Alts.ImpureTyped sigs retTy JK K tn discr alts) (h4 : info.size ≤ maxCtorNumObjs)
    : Alts.ImpureTyped sigs retTy JK K tn discr (.ctorAlt info k h :: alts)

end

/-- `decl` is well-typed up to boxing in `sigs`. -/
def Decl.ImpureTyped (sigs : Sigs) (decl : Decl .impure) : Prop :=
  KnownImpureTy decl.type ∧ (∀ p ∈ decl.params.toList, KnownImpureTy p.type)
    ∧ match decl.value with
      | .code c =>
        Code.ImpureTyped sigs decl.type
          (fun _ => none)
          (TCtx.bindParams (fun _ => none) decl.params.toList)
          (fun _ => False)
          c
      | .extern .. => True

/--
Every constructor `info` of an alternative of a `cases` on the type `tn` satisfies `Q tn info`.
-/
def Head.CasesOk (Q : Name → CtorInfo → Prop) : Head → Prop
  | .cases tn _ _ ctors => ∀ info, some info ∈ ctors → Q tn info
  | _ => True

abbrev Decl.CasesOk (Q : Name → CtorInfo → Prop) : Decl .impure → Prop := Decl.AllH (Head.CasesOk Q)

/-- The first instruction does not call a borrowing variant of `builtins`. -/
def Head.NoBorrowedCall : Head → Prop
  | .let decl => ∀ f as h, decl.value = .fap f as h → borrowedDerived f = none
  | .letValues _ f _ => borrowedDerived f = none
  | _ => True

/-- `decl` does not call the borrowing variants of `builtins`, which the impure passes introduce. -/
abbrev Decl.NoBorrowedCalls : Decl .impure → Prop := Decl.AllH Head.NoBorrowedCall

/-- The parameter and result types of the signatures are LCNF impure types. -/
def SigImpureTypesKnown (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ (f : Name) (sig : Signature .impure),
    sigs[f]? = some sig → KnownImpureTy sig.type ∧ ∀ p ∈ sig.params.toList, KnownImpureTy p.type

/--
The types of the local context, including the parameters of its join points, are LCNF impure types.
-/
def LCtxModel.ImpureTypesKnown (lctx : LCtxModel) : Prop :=
  (∀ (x : FVarId) (d : LetDecl .impure),
      (lctx.letDecls .impure)[x]? = some d → KnownImpureTy d.type)
    ∧ (∀ (x : FVarId) (p : Param .impure),
      (lctx.params .impure)[x]? = some p → KnownImpureTy p.type)
    ∧ (∀ (x : FVarId) (d : FunDecl .impure),
      (lctx.funDecls .impure)[x]? = some d → ∀ p ∈ d.params.toList, KnownImpureTy p.type)

/-- The local variables in the first instruction of `c` are recorded properly in `lctx`. -/
def Code.HeadInLCtx (lctx : LCtxModel) : Code .impure → Prop
  | .let decl _ => (lctx.letDecls .impure)[decl.fvarId]? = some decl
  | .letValues ps _ _ _ _ =>
    ∀ p ∈ ps.toList,
      (lctx.params .impure)[p.fvarId]? = some p ∧ (lctx.letDecls .impure)[p.fvarId]? = none
  | .jp decl _ =>
    (lctx.funDecls .impure)[decl.fvarId]? = some decl
      ∧ ∀ p ∈ decl.params.toList,
        (lctx.params .impure)[p.fvarId]? = some p ∧ (lctx.letDecls .impure)[p.fvarId]? = none
  | _ => True

/-- The local variables in `decl` are recorded properly in `lctx`. -/
def Decl.InLCtx (lctx : LCtxModel) (decl : Decl .impure) : Prop :=
  (∀ p ∈ decl.params.toList,
      (lctx.params .impure)[p.fvarId]? = some p ∧ (lctx.letDecls .impure)[p.fvarId]? = none)
    ∧ Decl.All (Code.HeadInLCtx lctx) decl

end Lean.Compiler.LCNF.Sem
