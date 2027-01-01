module

public import Lean.Compiler.LCNF.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The typing invariant of the impure passes before `explicitBoxing` (`Code.ImpureTypedInv`), which
the typing `Decl.ImpureTyped` of the output of `toImpure` implies (`Decl.ImpureTyped.impureTypedInv`) and
which the passes up to `explicitBoxing` preserve.

`Code.ImpureTypedInv` is `Code.RcPre` (`Proofs/Infra/RcTyped/RcPre.lean`) without the conditions that
`explicitBoxing` establishes itself: the representations of arguments, results, and binders
(`box`/`unbox` casts and corrected binder types). The kinds of the typing context are computed from
the binder types that `explicitBoxing` assigns (`LetValue.effTy`), so they are the kinds of the
context of `Code.RcPre` after boxing. Values of an ignored type are only passed on at an ignored
type or at `tobject`, since boxing does not cast them. The conditions that only later passes
establish are guarded by an `ImpureStage`, and the conditions that the `elimDeadVars` run of
`explicitBoxing` establishes (join points are jumped to, in-place updates are read afterwards) are
left out. Projections and `reset` may also take a variable that is never a pointer
(`KCtx.Projectable`, `KCtx.NonPtr`): such code fails at runtime, but `pushProj` and dead
alternatives produce it.

A typing context `KCtx` assigns each variable in scope a kind instead of the ownership mode of
`RcTyped`, and records whether its value is kept alive from outside of the function (`unowned`):
borrowed parameters, constants, and values derived from such values by projections and array
accesses, which the pass never takes ownership of. Only such values (or values that are never
pointers) may be passed to borrowed parameters of join points, since a join point cannot release a
value after a jump.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-! ## Types -/

/-- The constructor that `v` allocates, the known constructor of the variable bound to it. -/
def LetValue.ctor? : LetValue .impure → Option CtorInfo
  | .ctor info _ _ => some info
  | _ => none

/-- The type at which the invariant binds `let _ : ty := v`, the one `explicitBoxing` gives it. -/
def LetValue.effTy (sigs : Sigs) (ty : Expr) : LetValue .impure → Expr
  | .fap f _ _ => (sigs.ret f).getD ty
  | .pap .. => object
  | .uproj .. => usize
  | .erased => tagged
  | .lit (.nat n) => if Nat.isPossibleRef n then ty else tagged
  | .lit (.str ..) | .lit (.byteArray ..) => object
  | .ctor info .. => info.type
  | _ => ty

/-- `a` and `b` are not two different scalar types. -/
def ScalarsAgree (a b : Expr) : Prop :=
  ∀ t₁ t₂, ScalarTy.ofExpr? a = some t₁ → ScalarTy.ofExpr? b = some t₂ → t₁ = t₂

/--
The type `dty` of the discriminant of a `cases` on the type `tn` agrees with `tn` on scalars, and is
an object type if `tn` is.
-/
def CasesTyAgree (dty tn : Expr) : Prop := ScalarsAgree dty tn ∧ (IsObjTy tn → IsObjTy dty)

/--
`explicitBoxing` unboxes the discriminant of type `ty` of a `cases` on the scalar type `tn`, so that
the alternatives do not refine it.
-/
def CastsDiscr (ty : Expr) (tn : Name) : Bool :=
  (ScalarTy.ofExpr? ty).isNone && (ScalarTy.ofExpr? (mkConst tn)).isSome

/--
An alternative of a `cases` on `tn` has fields only if `tn` is an object type, not ignored, and has
at most `maxCtorNumObjs` object fields.
-/
def CasesObjTy (tn : Name) (info : CtorInfo) : Prop :=
  (info.isRef → IsObjTy (mkConst tn) ∧ ¬ IsIgnoredTy (mkConst tn)) ∧ info.size ≤ maxCtorNumObjs

/-! ## The derived values of `explicitRc` -/

/-- The functions whose results `explicitRc` treats as derived from some of their arguments. -/
def DerivableName (f : Name) : Prop := ∃ b ∈ builtins, b.name = f ∧ b.borrowed?.isSome

/-- The variable of an argument, if it is one. -/
def argFVar? : Arg .impure → Option FVarId
  | .fvar y => some y
  | _ => none

/-- The arguments that the result of `f as` is derived from, as `explicitRc` records them. -/
def fapDerivedArgs? (f : Name) (as : Array (Arg .impure)) : Option (List FVarId) :=
  (builtins.findSome? fun b => if b.name == f then b.borrowed?.map (·.derived) else none).map
    fun derived => derived.filterMap fun k => argFVar? as[k]!

/-- The variables that the result of `v` is derived from, as `explicitRc` records them. -/
def LetValue.derivedArgs? : LetValue .impure → Option (List FVarId)
  | .oproj _ y _ => some [y]
  | .fap f as _ => fapDerivedArgs? f as
  | _ => none

/-! ## The typing context -/

inductive RcKind where
  | nonref
  | obj
  | persistent
  | token
deriving DecidableEq

structure KInfo where
  kind : RcKind
  ty : Expr
  ctor? : Option CtorInfo := none
  /-- The value is kept alive from outside of the function. -/
  unowned : Prop

abbrev KCtx := FVarId → Option KInfo

namespace KCtx

def set (K : KCtx) (x : FVarId) (i : Option KInfo) : KCtx := fun y => if y = x then i else K y

/-- Bind `x`, like `RcCtx.bind`. -/
def bind
    (K : KCtx) (x : FVarId) (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (unowned : Prop)
    : KCtx :=
  K.set x (some { kind := if ty.isPossibleRef then kind else .nonref, ty, ctor?, unowned })

def bindParams (K : KCtx) : List (Param .impure) → KCtx
  | [] => K
  | p :: ps => (K.bind p.fvarId p.type .obj none p.borrow).bindParams ps

/--
In the alternative for `info`, the discriminant `x` has the shape of `info`, like `RcCtx.refine`.
-/
def refine (K : KCtx) (x : FVarId) (info : CtorInfo) : KCtx :=
  match K x with
  | some i =>
    match i.kind with
    | .nonref => K
    | k =>
      K.set x
        (some { i with kind := if info.isRef then k else .nonref, ctor? := i.ctor?.or (some info) })
  | none => K

/-- `x` may be projected from. -/
def IsRef (K : KCtx) (x : FVarId) : Prop :=
  ∃ i, K x = some i ∧ (i.kind = .obj ∨ i.kind = .persistent)

/--
`x` is never a pointer, but of a type whose values may be stored in objects. Projections, `reset`
and array accesses on such a variable fail at runtime.
-/
def NonPtr (K : KCtx) (x : FVarId) : Prop :=
  ∃ i, K x = some i ∧ i.kind = .nonref ∧ IsObjTy i.ty ∧ ¬ IsIgnoredTy i.ty

/--
`x` holds a value of an object type that is not ignored, which may be projected from. A projection
from such a value that is not a pointer fails at runtime.
-/
def Projectable (K : KCtx) (x : FVarId) : Prop :=
  ∃ i, K x = some i ∧ i.kind ≠ .token ∧ IsObjTy i.ty ∧ ¬ IsIgnoredTy i.ty

/--
The variables of `ys` that may be pointers, which the pass records as parents of a derived value.
-/
def refParents (K : KCtx) (ys : List FVarId) : List FVarId :=
  ys.filter fun y =>
    match K y with
    | some i => decide (i.kind ≠ .nonref)
    | none => false

end KCtx

/--
The value bound to `x` by `v` is kept alive from outside of the function: a constant, or a value
derived from such values. The targets `R` of `reset` instructions are never treated as derived.
A value derived from no possible pointer comes from an instruction that fails at runtime.
-/
def LetValue.Unowned (R : FVarId → Prop) (K : KCtx) (x : FVarId) (v : LetValue .impure) : Prop :=
  (∃ f h, v = .fap f #[] h)
    ∨ (¬ R x
      ∧ ∃ ys,
        LetValue.derivedArgs? v = some ys ∧ ∀ y ∈ K.refParents ys, ∃ i, K y = some i ∧ i.unowned)

def LetValue.rcKind : LetValue .impure → RcKind
  | .reset .. => .token
  | .fap _ ⟨[]⟩ _ => .persistent
  | _ => .obj

/-! ## Liveness -/

mutual

/--
The variables that `c` may read before releasing them, given the variables `JL j` that the body of
each join point `j` in scope reads. The values stored by `sset` and `uset` are not included, since
they are never pointers.
-/
def Code.LiveIn (JL : FVarId → FVarId → Prop) : Code .impure → FVarId → Prop
  | .let decl k, x => LetValue.fv decl.value x ∨ (x ≠ decl.fvarId ∧ Code.LiveIn JL k x)
  | .letValues ps _ args k _, x =>
    .fvar x ∈ args ∨ (x ∉ ps.toList.map (·.fvarId) ∧ Code.LiveIn JL k x)
  | .jp ⟨j, _, ps, _, b⟩ k, x =>
    Code.LiveIn
      (fun j' y =>
        if j' = j then
          Code.LiveIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      k x
  | .jmp j as, x =>
    JL j x ∨ .fvar x ∈ as
  | .cases ⟨_, _, d, ⟨alts⟩⟩, x =>
    x = d ∨ Alts.LiveIn JL alts x
  | .return y, x =>
    x = y
  | .returnValues args _, x =>
    .fvar x ∈ args
  | .sset y _ _ _ _ k _, x
  | .uset y _ _ k _, x =>
    x = y ∨ Code.LiveIn JL k x
  | .unreach _, _
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .fun .., _ =>
    False

def Alts.LiveIn (JL : FVarId → FVarId → Prop) : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.LiveIn JL k x ∨ Alts.LiveIn JL alts x

end

mutual

/-- `x` is the target of a `reset` in `c`. -/
def Code.ResetTarget : Code .impure → FVarId → Prop
  | .let decl k, x => (∃ n h, decl.value = .reset n x h) ∨ Code.ResetTarget k x
  | .jp ⟨_, _, _, _, b⟩ k, x => Code.ResetTarget b x ∨ Code.ResetTarget k x
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => Alts.ResetTarget alts x
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x
  | .letValues _ _ _ k _, x =>
    Code.ResetTarget k x
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    False

def Alts.ResetTarget : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.ResetTarget k x ∨ Alts.ResetTarget alts x

end

/-! ## The precondition -/

/--
What the precondition knows about a join point: its parameters and the variables its body reads.
-/
structure JPre where
  params : Array (Param .impure)
  live : FVarId → Prop

abbrev JPreCtx := FVarId → Option JPre

def JPreCtx.live (JK : JPreCtx) (j x : FVarId) : Prop := ∃ jp, JK j = some jp ∧ jp.live x

def JPreCtx.set (JK : JPreCtx) (j : FVarId) (jp : JPre) : JPreCtx := fun j' =>
  if j' = j then some jp else JK j'

/--
The arguments in borrowed positions are kept alive from outside of the function, or not pointers.
-/
def BorrowArgsUnowned (K : KCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as =>
    (p.borrow → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ (i.kind = .nonref ∨ i.unowned))
      ∧ BorrowArgsUnowned K ps as
  | _, _ => True

/-- The passes that the code has gone through, which establish further conditions. -/
structure ImpureStage where
  /-- `simpCase` removes `cases` without alternatives. -/
  casesNonempty : Bool
  /-- `inferBorrow` owns reset targets and parameters of join points that receive owned values. -/
  borrows : Bool

namespace KCtx

/-- `a` is in scope, not a token, and not of type `erased`. -/
def ArgOk (K : KCtx) : Arg .impure → Prop
  | .fvar x => ∃ i, K x = some i ∧ i.kind ≠ .token ∧ i.ty ≠ erased
  | _ => True

/--
`a` may be passed at type `ty`, possibly after boxing or unboxing. A value of an ignored type is
`lean_box(0)`, which may also be passed at `tobject`.
-/
def ArgFits (K : KCtx) (a : Arg .impure) (ty : Expr) : Prop :=
  match a with
  | .fvar x =>
    ∃ i,
      K x = some i ∧ i.kind ≠ .token ∧ (IsIgnoredTy i.ty → IsIgnoredTy ty ∨ ty = tobject)
        ∧ ScalarsAgree i.ty ty ∧ (ty = object → IsObjTy i.ty)
  | _ => IsObjTy ty

def ArgsFit (K : KCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as => K.ArgFits a p.type ∧ K.ArgsFit ps as
  | _, _ => True

end KCtx

/-- The borrowed parameters of a join point receive values that boxing does not allocate. -/
def BorrowArgsNoBox (K : KCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as =>
    (p.borrow → ∀ x, a = .fvar x → ∃ i, K x = some i ∧ i.ty.isScalar = p.type.isScalar)
      ∧ BorrowArgsNoBox K ps as
  | _, _ => True

/-- The typing conditions of `let _ : ty := v` that boxing does not establish. -/
def LetValue.ImpureTypedInv (st : ImpureStage) (sigs : Sigs) (K : KCtx) (ty : Expr)
    : LetValue .impure → Prop
  | .lit l => ScalarTy.ofExpr? ty = l.scalarTy?
  | .erased => True
  | .ctor info as _ =>
    ty = info.type ∧ (∀ a ∈ as.toList, K.ArgOk a) ∧ (info.isRef → info.cidx ≤ maxCtorTag)
      ∧ info.size ≤ maxCtorNumObjs
  | .oproj i y _ => (ty.isPossibleRef ∨ ty = tagged ∨ ty = void) ∧ K.Projectable y ∧ i < UInt32.size
  | .uproj i y _ => ty = usize ∧ K.Projectable y ∧ i < UInt32.size
  | .sproj n off y _ => ¬ IsObjTy ty ∧ K.Projectable y ∧ n < UInt32.size ∧ off < UInt32.size
  | .fap f as _ =>
    borrowedDerived f = none
      ∧ (∃ rt, sigs.ret f = some rt ∧ KnownImpureTy rt)
      ∧ (as = #[] → ¬ DerivableName f) ∧ (DerivableName f → (fapDerivedArgs? f as).isSome)
      ∧ ∃ ps, sigs.params f = some ps ∧ ps.size = as.size ∧ K.ArgsFit ps.toList as.toList
  | .pap _ as _ =>
    ∀ a ∈ as.toList, K.ArgOk a
  | .fvar f as =>
    K.ArgOk (.fvar f) ∧ (∃ i, K f = some i ∧ IsObjTy i.ty) ∧ ∀ a ∈ as.toList, K.ArgOk a
  | .reset _ y _ =>
    ty = tobject ∧ ((∃ i, K y = some i ∧ i.kind = .obj ∧ (st.borrows → ¬i.unowned)) ∨ K.NonPtr y)
  | .reuse w info _ as _ =>
    ty = object ∧ (∃ i, K w = some i ∧ i.kind = .token) ∧ info.isRef ∧ info.cidx ≤ maxCtorTag
      ∧ info.size ≤ maxCtorNumObjs ∧ ∀ a ∈ as.toList, K.ArgOk a
  | .box .. | .unbox .. | .isShared .. | .proj .. | .const .. => False

/--
`LetValue.Unowned` after `explicitBoxing`: a value derived from a scalar, which boxing boxes into a
fresh object (the default of `Array.get!Internal`), is not kept alive from outside of the function.
-/
def LetValue.UnownedImpure (R : FVarId → Prop) (K : KCtx) (x : FVarId) (v : LetValue .impure) : Prop :=
  LetValue.Unowned R K x v
    ∧ ∀ ys, LetValue.derivedArgs? v = some ys → ∀ y ∈ ys, ∀ i, K y = some i → i.ty.isScalar = false

/--
The exclusively referenced fresh objects after `let x := v`: the object that `v` allocates, and,
if `v` is a `reset`, the objects `E` before it other than its target.
-/
def LetValue.nextExclImpure (E : FVarId → Prop) (x : FVarId) (v : LetValue .impure)
    : FVarId → Prop := fun y =>
  (y = x ∧ ((∃ info as h, v = .ctor info as h) ∨ ∃ w info u as h, v = .reuse w info u as h))
    ∨ ∃ n z h, v = .reset n z h ∧ E y ∧ y ≠ z

mutual

/--
`c` is typed before `explicitBoxing` in a function with return type `retTy` whose `reset` targets
are `R`, with join points `JK`, typing context `K`, and exclusively referenced fresh objects `E`
(until the next instruction other than `sset`, `uset`, and `reset`). Constants are never reset, so
that a `reset` stays typed when `simpCase` forgets the refinement of a constant discriminant.
-/
def Code.ImpureTypedInv (st : ImpureStage) (sigs : Sigs) (R : FVarId → Prop) (retTy : Expr)
    (rl? : Option ResultLayout)
    : JPreCtx → KCtx → (FVarId → Prop) → Code .impure → Prop
  | JK, K, E, .let decl k =>
    K decl.fvarId = none ∧ KnownImpureTy decl.type
      ∧ LetValue.ImpureTypedInv st sigs K decl.type decl.value
      ∧ (∀ n y h, decl.value = .reset n y h → ¬ Code.LiveIn JK.live k y)
      ∧ (∀ w info u as h, decl.value = .reuse w info u as h → ¬ Code.LiveIn JK.live k w)
      ∧ (LetValue.rcKind decl.value = .persistent → ¬ Code.ResetTarget k decl.fvarId)
      ∧ Code.ImpureTypedInv st sigs R retTy rl? JK
        (K.bind decl.fvarId (LetValue.effTy sigs decl.type decl.value) (LetValue.rcKind decl.value)
          (LetValue.ctor? decl.value) (LetValue.UnownedImpure R K decl.fvarId decl.value))
        (LetValue.nextExclImpure E decl.fvarId decl.value) k
  | JK, K, _, .letValues ps f as k _ =>
    (∀ p ∈ ps.toList, K p.fvarId = none ∧ p.borrow = false ∧ KnownImpureTy p.type)
      ∧ (ps.toList.map (·.fvarId)).Nodup
      ∧ (∃ rl, sigs.resultLayout f = some rl ∧ 0 < rl.numObjs
          ∧ ps.toList.map (·.type) = rl.types.toList)
      ∧ borrowedDerived f = none ∧ as ≠ #[]
      ∧ (∃ fps, sigs.params f = some fps ∧ fps.size = as.size ∧ K.ArgsFit fps.toList as.toList)
      ∧ Code.ImpureTypedInv st sigs R retTy rl? JK (K.bindParams ps.toList) (fun _ => False) k
  | JK, K, _, .jp ⟨j, _, ps, _, b⟩ k =>
    JK j = none ∧ (∀ p ∈ ps.toList, K p.fvarId = none ∧ KnownImpureTy p.type)
      ∧ (ps.toList.map (·.fvarId)).Nodup
      ∧ Code.ImpureTypedInv st sigs R retTy rl? JK (K.bindParams ps.toList) (fun _ => False) b
      ∧ Code.ImpureTypedInv st sigs R retTy rl?
        (JK.set j ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩) K
        (fun _ => False)
        k
  | JK, K, _, .jmp j as =>
    ∃ jp,
      JK j = some jp ∧ jp.params.size = as.size ∧ K.ArgsFit jp.params.toList as.toList
        ∧ (st.borrows
          → BorrowArgsUnowned K jp.params.toList as.toList
            ∧ BorrowArgsNoBox K jp.params.toList as.toList)
  | JK, K, _, .cases ⟨tn, _, d, ⟨alts⟩⟩ =>
    (st.casesNonempty → alts ≠ [])
      ∧ ∃ i,
        K d = some i ∧ i.kind ≠ .token ∧ ¬ IsIgnoredTy i.ty ∧ CasesTyAgree i.ty (mkConst tn)
          ∧ ¬ IsIgnoredTy (mkConst tn)
          ∧ Alts.ImpureTypedInv st sigs R retTy rl? JK K (fun _ => False) d (! CastsDiscr i.ty tn)
            alts
  | _, K, _, .return x =>
    ∃ i,
      K x = some i ∧ i.kind ≠ .token ∧ (IsIgnoredTy i.ty → IsIgnoredTy retTy ∨ retTy = tobject)
        ∧ ScalarsAgree i.ty retTy
  | _, K, _, .returnValues as _ =>
    ∃ rl objs t,
      rl? = some rl ∧ 0 < rl.numObjs ∧ as.toList = objs ++ [.fvar t] ∧ objs.length = rl.numObjs
        ∧ (∀ a ∈ objs, K.ArgOk a)
        ∧ ∃ it, K t = some it ∧ it.kind ≠ .token ∧ it.ty = uint8
  | _, _, _, .unreach _ =>
    True
  | JK, K, E, .sset x idx off y ty k _ =>
    E x ∧ y ≠ x ∧ (∃ i, K x = some i ∧ i.kind = .obj) ∧ K.ArgOk (.fvar y)
      ∧ (∃ i, K y = some i ∧ ScalarsAgree i.ty ty) ∧ ¬ IsObjTy ty
      ∧ idx < UInt32.size ∧ off < UInt32.size
      ∧ Code.ImpureTypedInv st sigs R retTy rl? JK K E k
  | JK, K, E, .uset x idx y k _ =>
    E x ∧ y ≠ x ∧ (∃ i, K x = some i ∧ i.kind = .obj) ∧ K.ArgOk (.fvar y)
      ∧ (∃ i, K y = some i ∧ ScalarsAgree i.ty usize) ∧ idx < UInt32.size
      ∧ Code.ImpureTypedInv st sigs R retTy rl? JK K E k
  | _, _, _, .oset ..
  | _, _, _, .setTag ..
  | _, _, _, .inc ..
  | _, _, _, .dec ..
  | _, _, _, .del ..
  | _, _, _, .fun .. =>
    False

def Alts.ImpureTypedInv
    (st : ImpureStage) (sigs : Sigs) (R : FVarId → Prop) (retTy : Expr)
    (rl? : Option ResultLayout) (JK : JPreCtx) (K : KCtx)
    (E : FVarId → Prop) (d : FVarId) (rf : Bool)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt info k _ :: alts =>
    Code.ImpureTypedInv st sigs R retTy rl? JK (if rf then K.refine d info else K) E k
      ∧ Alts.ImpureTypedInv st sigs R retTy rl? JK K E d rf alts
  | .default k :: alts =>
    Code.ImpureTypedInv st sigs R retTy rl? JK K E k
      ∧ Alts.ImpureTypedInv st sigs R retTy rl? JK K E d rf alts
  | .alt .. :: _ => False

end

def Decl.ImpureTypedInv (st : ImpureStage) (sigs : Sigs) (decl : Decl .impure) : Prop :=
  (∀ p ∈ decl.params.toList, KnownImpureTy p.type) ∧ match decl.value with
    | .code c =>
      Code.ImpureTypedInv st sigs (Code.ResetTarget c) decl.type (sigs.resultLayout decl.name)
        (fun _ => none)
        (KCtx.bindParams (fun _ => none) decl.params.toList)
        (fun _ => False)
        c
    | .extern .. => True

end Lean.Compiler.LCNF.Sem
