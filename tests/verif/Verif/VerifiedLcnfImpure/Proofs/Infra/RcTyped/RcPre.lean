module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
The precondition of `explicitRc` (`Decl.RcPre`): the input is typed in the sense of `RcTyped`
without reference counts, and the instructions that introduce, consume, or update objects in place
are used in the way that the pass expects. It is stated with the same signatures `Sigs` that the
output is typed against, and with the typing contexts `KCtx` of
`Proofs/Infra/Util/ImpureTypedInv.lean`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

namespace KCtx

/-- The context with one reference to each object, to state typing conditions with `RcTyped`. -/
def toRc (K : KCtx) : RcCtx := fun x =>
  (K x).map fun i => {
    mode :=
      match i.kind with
      | .nonref => .nonref
      | .obj => .obj 1 false none
      | .persistent => .persistent
      | .token => .token
    ty := i.ty
    ctor? := i.ctor?
  }

theorem bind_ne
    (K : KCtx)
    {x z : FVarId}
    (ty : Expr) (kind : RcKind) (c : Option CtorInfo) (u : Prop) (h : z ≠ x)
    : K.bind x ty kind c u z = K z := by
  simp [KCtx.bind, KCtx.set, h]

theorem bind_self
    (K : KCtx) (x : FVarId) (ty : Expr) (kind : RcKind) (c : Option CtorInfo) (u : Prop)
    : K.bind x ty kind c u x
      = some {
        kind := if ty.isPossibleRef then kind else .nonref
        ty
        ctor? := c
        unowned := u
      } := by
  simp [KCtx.bind, KCtx.set]

theorem refine_ne {K : KCtx} {d z : FVarId} (info : CtorInfo) (h : z ≠ d)
    : K.refine d info z = K z := by
  unfold KCtx.refine
  cases K d with
  | none => rfl
  | some i =>
    simp only
    cases i.kind <;> simp [KCtx.set, h]

theorem refine_none {K : KCtx} {d z : FVarId} {info : CtorInfo}
    : K.refine d info z = none ↔ K z = none := by
  unfold KCtx.refine
  cases hd : K d with
  | none => rfl
  | some i =>
    rcases i with ⟨k, ty, c, u⟩
    cases k <;> by_cases hz : z = d <;> simp_all [KCtx.set]

theorem toRc_nonPtr {K : KCtx} {x : FVarId} : K.toRc.NonPtr x ↔ K.NonPtr x := by
  simp only [RcCtx.NonPtr, KCtx.NonPtr, toRc, Option.map_eq_some_iff, VarInfo.NonPtr]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hm, h2, h3⟩
    refine ⟨i, hi, ?_, h2, h3⟩
    revert hm
    cases i.kind <;> simp
  · rintro ⟨i, hi, hk, h2, h3⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by simp [hk], h2, h3⟩

theorem bindParams_not_mem {K : KCtx} {z : FVarId}
    : ∀ {ps : List (Param .impure)}, z ∉ ps.map (·.fvarId) → K.bindParams ps z = K z
  | [], _ => rfl
  | p :: ps, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [KCtx.bindParams, bindParams_not_mem h.2, bind_ne _ _ _ _ _ (Ne.symm h.1 ∘ Eq.symm)]

end KCtx

def LetValue.IsCall : LetValue .impure → Prop
  | .fap .. | .fvar .. => True
  | _ => False

/--
The objects that are known to be referenced only by their variable after `let x := v`: fresh
allocations, until they are passed somewhere or a function is called.
-/
def LetValue.nextExcl (E : FVarId → Prop) (x : FVarId) (v : LetValue .impure)
    : FVarId → Prop := fun y =>
  (¬ LetValue.IsCall v ∧ E y ∧ ¬ LetValue.fv v y)
    ∨ (y = x ∧ ((∃ info as h, v = .ctor info as h) ∨ ∃ w info u as h, v = .reuse w info u as h))

/-- The typing conditions of `let _ : ty := v`, the conditions of `LetTyped` except ownership. -/
def LetValue.RcPre (S : Sigs) (K : KCtx) (ty : Expr) : LetValue .impure → Prop
  | .lit l => ScalarTy.ofExpr? ty = l.scalarTy?
  | .erased => IsObjTy ty
  | .ctor info as _ =>
    IsObjTy ty ∧ (∀ a ∈ as.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
      ∧ (info.isRef → info.cidx ≤ maxCtorTag) ∧ info.size ≤ maxCtorNumObjs
      ∧ (info.isRef = false → ty.isPossibleRef = false)
  | .oproj _ y _ =>
    (ty.isPossibleRef ∨ ty = ImpureType.tagged ∨ ty = ImpureType.void) ∧ (K.IsRef y ∨ K.NonPtr y)
  | .uproj _ y _ =>
    ScalarTy.ofExpr? ty = some .usize ∧ (K.IsRef y ∨ K.NonPtr y)
  | .sproj _ _ y _ =>
    ¬ IsObjTy ty ∧ (K.IsRef y ∨ K.NonPtr y)
  | .unbox y _ =>
    ¬ IsObjTy ty ∧ K.toRc.Live y ∧ K.toRc.ArgObj (.fvar y)
  | .box ty' y _ =>
    IsObjTy ty ∧ ¬ IsObjTy ty' ∧ ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.ty = ty'
  | .fap f as _ =>
    borrowedDerived f = none
      ∧ ∃ rt,
        S.ret f = some rt ∧ (IsObjTy rt ↔ IsObjTy ty) ∧ (IsIgnoredTy rt → IsIgnoredTy ty)
          ∧ (as = #[] → ¬ DerivableName f)
          ∧ (as ≠ #[]
            → ∃ ps,
              S.params f = some ps ∧ ps.size = as.size ∧ ArgsFit K.toRc ps.toList as.toList
                ∧ ∀ a ∈ as.toList, K.toRc.ArgLive a)
  | .pap f as _ =>
    IsObjTy ty ∧ S.BoxedConv f ∧ ∀ a ∈ as.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a
  | .fvar f as =>
    IsObjTy ty ∧ K.toRc.ArgObj (.fvar f) ∧ K.toRc.Live f
      ∧ ∀ a ∈ as.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a
  | .reset _ y _ =>
    ty = ImpureType.tobject ∧ ((∃ i, K y = some i ∧ i.kind = .obj ∧ ¬i.unowned) ∨ K.NonPtr y)
  | .reuse w info _ as _ =>
    IsObjTy ty ∧ (∃ i, K w = some i ∧ i.kind = .token) ∧ info.isRef ∧ info.cidx ≤ maxCtorTag
      ∧ info.size ≤ maxCtorNumObjs ∧ ∀ a ∈ as.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a
  | .isShared .. | .proj .. | .const .. => False

/-! ## The precondition -/

mutual

/--
`c` is a valid input of `explicitRc` in a function with return type `retTy` whose `reset` targets
are `R`, with join points `JK`, typing context `K`, and exclusively referenced fresh objects `E`:

* every instruction is typed as in `RcTyped`, up to ownership,
* the target of a `reset` is an owned object that is not read afterwards, and a token is only
  consumed by a single `reuse`,
* `sset` and `uset` update a fresh object, without a call in between, and when `checkJumps = true`
  the target is read afterwards,
* a `cases` has an alternative, and its discriminant has an object type if an alternative is for a
  constructor with fields,
* when `checkJumps = true`, every join point is jumped to, and arguments in borrowed positions of
  jumps are `unowned`.
-/
def Code.RcPreG (checkJumps : Bool) (S : Sigs) (R : FVarId → Prop) (retTy : Expr)
    (rl? : Option ResultLayout)
    : JPreCtx → KCtx → (FVarId → Prop) → Code .impure → Prop
  | JK, K, E, .let decl k =>
    K decl.fvarId = none ∧ LetValue.RcPre S K decl.type decl.value
      ∧ (∀ n y h, decl.value = .reset n y h → ¬ Code.LiveIn JK.live k y)
      ∧ (∀ w info u as h, decl.value = .reuse w info u as h → ¬ Code.LiveIn JK.live k w)
      ∧ Code.RcPreG checkJumps S R retTy rl? JK
        (K.bind decl.fvarId decl.type (LetValue.rcKind decl.value) (LetValue.ctor? decl.value)
          (LetValue.Unowned R K decl.fvarId decl.value))
        (LetValue.nextExcl E decl.fvarId decl.value) k
  | JK, K, _, .letValues ps f as k _ =>
    (∀ p ∈ ps.toList, K p.fvarId = none ∧ p.borrow = false)
      ∧ (ps.toList.map (·.fvarId)).Nodup
      ∧ (∃ rl, S.resultLayout f = some rl ∧ 0 < rl.numObjs
          ∧ ps.toList.map (·.type) = rl.types.toList)
      ∧ borrowedDerived f = none ∧ as ≠ #[]
      ∧ (∃ fps,
          S.params f = some fps ∧ fps.size = as.size ∧ ArgsFit K.toRc fps.toList as.toList
            ∧ ∀ a ∈ as.toList, K.toRc.ArgLive a)
      ∧ Code.RcPreG checkJumps S R retTy rl? JK (K.bindParams ps.toList) (fun _ => False) k
  | JK, K, _, .jp ⟨j, _, ps, _, b⟩ k =>
    JK j = none ∧ (∀ p ∈ ps.toList, K p.fvarId = none) ∧ (ps.toList.map (·.fvarId)).Nodup
      ∧ (if checkJumps then Code.JumpsTo k j else True)
      ∧ Code.RcPreG checkJumps S R retTy rl? JK (K.bindParams ps.toList) (fun _ => False) b
      ∧ Code.RcPreG checkJumps S R retTy rl?
        (JK.set j ⟨ps, fun x => Code.LiveIn JK.live b x ∧ x ∉ ps.toList.map (·.fvarId)⟩) K
        (fun _ => False)
        k
  | JK, K, _, .jmp j as =>
    ∃ jp,
      JK j = some jp ∧ jp.params.size = as.size ∧ ArgsFit K.toRc jp.params.toList as.toList
        ∧ (∀ a ∈ as.toList, K.toRc.ArgLive a) ∧ BorrowArgsUnowned K jp.params.toList as.toList
  | JK, K, E, .cases ⟨_, _, d, ⟨alts⟩⟩ =>
    alts ≠ []
      ∧ ∃ i,
        K d = some i ∧ i.kind ≠ .token ∧ ¬ IsIgnoredTy i.ty
          ∧ Alts.RcPreG checkJumps S R retTy rl? JK K (if checkJumps then E else fun _ => False) d i
            alts
          ∧ ∀ info, some info ∈ alts.map Alt.info? → info.isRef → IsObjTy i.ty
  | _, K, _, .return x =>
    ∃ i, K x = some i ∧ i.kind ≠ .token ∧ (IsObjTy i.ty ↔ IsObjTy retTy)
  | _, K, _, .returnValues as _ =>
    ∃ rl objs t,
      rl? = some rl ∧ 0 < rl.numObjs ∧ as.toList = objs ++ [.fvar t] ∧ objs.length = rl.numObjs
        ∧ (∀ a ∈ objs, K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
        ∧ ∃ it, K t = some it ∧ it.kind ≠ .token ∧ ScalarTy.ofExpr? it.ty = some .uint8
  | _, _, _, .unreach _ =>
    True
  | JK, K, E, .sset x _ _ y ty k _ =>
    E x ∧ (∃ i, K x = some i ∧ i.kind = .obj) ∧ (∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.ty = ty)
      ∧ ¬ IsObjTy ty ∧ (if checkJumps then Code.LiveIn JK.live k x else True)
      ∧ Code.RcPreG checkJumps S R retTy rl? JK K E k
  | JK, K, E, .uset x _ y k _ =>
    E x ∧ (∃ i, K x = some i ∧ i.kind = .obj)
      ∧ (∃ i, K y = some i ∧ i.kind ≠ .token ∧ ScalarTy.ofExpr? i.ty = some .usize)
      ∧ (if checkJumps then Code.LiveIn JK.live k x else True)
      ∧ Code.RcPreG checkJumps S R retTy rl? JK K E k
  | _, _, _, .oset ..
  | _, _, _, .setTag ..
  | _, _, _, .inc ..
  | _, _, _, .dec ..
  | _, _, _, .del ..
  | _, _, _, .fun .. =>
    False

def Alts.RcPreG
    (checkJumps : Bool) (S : Sigs) (R : FVarId → Prop) (retTy : Expr)
    (rl? : Option ResultLayout) (JK : JPreCtx) (K : KCtx)
    (E : FVarId → Prop) (d : FVarId) (i : KInfo)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt info k _ :: alts =>
    Code.RcPreG checkJumps S R retTy rl? JK (K.refine d info) E k
      ∧ Alts.RcPreG checkJumps S R retTy rl? JK K E d i alts
  | .default k :: alts =>
    Code.RcPreG checkJumps S R retTy rl? JK K E k
      ∧ Alts.RcPreG checkJumps S R retTy rl? JK K E d i alts
  | .alt .. :: _ => False

end

/-- The precondition of `explicitRc`, including that every join point is jumped to. -/
abbrev Code.RcPre := Code.RcPreG true

abbrev Alts.RcPre := Alts.RcPreG true

/-- `Code.RcPre` without the condition that every join point is jumped to. -/
abbrev Code.RcPreW := Code.RcPreG false

abbrev Alts.RcPreW := Alts.RcPreG false

def Decl.RcPre (S : Sigs) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c =>
    Code.RcPre S (Code.ResetTarget c) decl.type (S.resultLayout decl.name)
      (fun _ => none)
      (KCtx.bindParams (fun _ => none) decl.params.toList)
      (fun _ => False)
      c
  | .extern .. => True

/-! ## Signatures -/

/--
The borrowing variants of the array accesses have the signatures of the originals, up to the names
of the parameters.
-/
def BorrowedSigsAgree (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ f fB,
    (f, fB) ∈ borrowedVariants
      → ∃ sig sigB,
        sigs[f]? = some sig ∧ sigs[fB]? = some sigB ∧ sigB.type = sig.type
          ∧ sigB.params.toList.map (fun p => (p.borrow, p.type))
            = sig.params.toList.map (fun p => (p.borrow, p.type))

theorem BorrowedSigsAgree.ret
    {s : CompilerM.State} (h : BorrowedSigsAgree s.impureSigs)
    {f fB : Name} (hm : (f, fB) ∈ borrowedVariants)
    : s.sigs.ret fB = s.sigs.ret f := by
  obtain ⟨sig, sigB, h1, h2, h3, -⟩ := h f fB hm
  simp [Sigs.ret, CompilerM.StateModel.sigs, h1, h2, h3]

/-- The parameters of a join point are recorded in `lctx`. -/
def Head.JpsInLCtx (lctx : LCtx) : Head → Prop
  | .jp j _ ps _ => ∃ d, (lctx.funDecls .impure)[j]? = some d ∧ d.params = ps
  | _ => True

/-- The parameters of every join point of `c` are recorded in `lctx`. -/
abbrev Code.JpsInLCtx (lctx : LCtx) : Code .impure → Prop := Code.AllH (Head.JpsInLCtx lctx)

abbrev Alts.JpsInLCtx (lctx : LCtx) : List (Alt .impure) → Prop := Alts.AllH (Head.JpsInLCtx lctx)

abbrev Decl.JpsInLCtx (lctx : LCtx) : Decl .impure → Prop := Decl.AllH (Head.JpsInLCtx lctx)

theorem Alts.liveIn_iff {JL : FVarId → FVarId → Prop} {alts : List (Alt .impure)} {y : FVarId}
    : Alts.LiveIn JL alts y ↔ ∃ a ∈ alts, Code.LiveIn JL a.getCode y := by
  induction alts with
  | nil => simp [Alts.LiveIn]
  | cons a alts ih => cases a <;> simp [Alts.LiveIn, Alt.getCode, ih]

end Lean.Compiler.LCNF.Sem
