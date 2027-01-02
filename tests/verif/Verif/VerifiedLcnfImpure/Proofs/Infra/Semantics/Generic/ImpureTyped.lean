module

public import Lean.Compiler.LCNF.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Proof-side companions of `Semantics/Generic/ImpureTyped.lean`: the predicates on code and alternatives
that its declaration-level versions are built from, the conditions on the types and constructor
arities of instructions that the typing implies (`ImpureTypesKnown`, `CasesImpureTypesKnown`,
`CtorArity`), and the invariants on resets and reuses (`ResetsRef`, `ResetsDead`, `ReuseSizes`) and
the local context (`Code.InLCtx`) that the passes establish for one another.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- Every alternative `ctorAlt info` of a `cases` of `c` on the type `tn` satisfies `Q tn info`. -/
abbrev Code.CasesOk (Q : Name → CtorInfo → Prop) : Code .impure → Prop := Code.AllH (Head.CasesOk Q)

/-! ## Types -/

def LetValue.ImpureTypesKnown : LetValue .impure → Prop
  | .box ty _ _ => KnownImpureTy ty
  | _ => True

/-- The types of an instruction are types of impure LCNF. -/
def Head.ImpureTypesKnown : Head → Prop
  | .let d => KnownImpureTy d.type ∧ LetValue.ImpureTypesKnown d.value
  | .letValues ps _ _ => ∀ p ∈ ps.toList, KnownImpureTy p.type
  | .jp _ _ ps t => KnownImpureTy t ∧ ∀ p ∈ ps.toList, KnownImpureTy p.type
  | .cases _ rt _ _ => KnownImpureTy rt
  | .unreach t => KnownImpureTy t
  | .sset _ _ _ _ ty => KnownImpureTy ty
  | _ => True

def Decl.ImpureTypesKnown (decl : Decl .impure) : Prop :=
  KnownImpureTy decl.type ∧ (∀ p ∈ decl.params.toList, KnownImpureTy p.type)
    ∧ Decl.AllH Head.ImpureTypesKnown decl

/-- The type name of a `cases` is a type of impure LCNF. -/
def Head.CasesImpureTypesKnown : Head → Prop
  | .cases tn _ _ _ => KnownImpureTy (mkConst tn)
  | _ => True

abbrev Decl.CasesImpureTypesKnown : Decl .impure → Prop := Decl.AllH Head.CasesImpureTypesKnown

/-- Every type of `c` is one of the types of impure LCNF. -/
abbrev Code.ImpureTypesKnown : Code .impure → Prop := Code.AllH Head.ImpureTypesKnown

abbrev Alts.ImpureTypesKnown : List (Alt .impure) → Prop := Alts.AllH Head.ImpureTypesKnown

/-- The type name of every `cases` of `c` is a type of impure LCNF. -/
abbrev Code.CasesImpureTypesKnown : Code .impure → Prop := Code.AllH Head.CasesImpureTypesKnown

abbrev Alts.CasesImpureTypesKnown : List (Alt .impure) → Prop :=
  Alts.AllH Head.CasesImpureTypesKnown

theorem KnownImpureTy.hasFVar {ty : Expr} (h : KnownImpureTy ty) : ty.hasFVar = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  any_goals exact Expr.hasFVar_const _ _
  unfold ScalarTy.ofExpr? at h
  split at h <;> first | exact Expr.hasFVar_const _ _ | simp at h

theorem Head.ImpureTypesKnown.typesClosed {i : Head} (h : Head.ImpureTypesKnown i)
    : Head.TypesClosed i := by
  cases i with
  | «let» => exact h.1.hasFVar
  | letValues => exact fun p hp => (h p hp).hasFVar
  | jp => exact ⟨h.1.hasFVar, fun p hp => (h.2 p hp).hasFVar⟩
  | cases | unreach => exact KnownImpureTy.hasFVar h
  | _ => trivial

theorem Decl.ImpureTypesKnown.typesClosed {decl : Decl .impure} (h : Decl.ImpureTypesKnown decl)
    : Decl.TypesClosed decl :=
  h.2.2.mono fun _ => Head.ImpureTypesKnown.typesClosed

theorem LCtxModel.ImpureTypesKnown.typesClosed {lctx : LCtx} (h : LCtxModel.ImpureTypesKnown lctx)
    : LCtx.TypesClosed lctx := ⟨
  fun x d hd => (h.1 x d hd).hasFVar,
  fun x p hp => (h.2.1 x p hp).hasFVar,
  fun x d hd p hp => (h.2.2 x d hd p hp).hasFVar
⟩

/-! ## Resets and reuses -/

mutual

/--
Every `reset n x` of `c` lies in an alternative `ctorAlt info` of an enclosing `cases x` (recorded
in `A`) of a constructor `info` with fields, and `n = info.size`.
-/
def Code.ResetsRef (A : FVarId → CtorInfo → Prop) : Code .impure → Prop
  | .let decl k =>
    (∀ n x h, decl.value = .reset n x h → ∃ info, A x info ∧ info.isRef ∧ n = info.size)
      ∧ Code.ResetsRef A k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ResetsRef A b ∧ Code.ResetsRef A k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ =>
    Alts.ResetsRef A d alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ResetsRef A k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ResetsRef (A : FVarId → CtorInfo → Prop) (d : FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt info k _ :: alts =>
    Code.ResetsRef (fun y i => (y = d ∧ i = info) ∨ A y i) k ∧ Alts.ResetsRef A d alts
  | .default k :: alts | .alt _ _ k _ :: alts => Code.ResetsRef A k ∧ Alts.ResetsRef A d alts

end

def Decl.ResetsRef (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ResetsRef (fun _ _ => False) c
  | .extern .. => True

mutual

/-- `Code.LiveIn`, where `sset` and `uset` also read the value they store. -/
def Code.ReadIn (JL : FVarId → FVarId → Prop) : Code .impure → FVarId → Prop
  | .let decl k, x => LetValue.fv decl.value x ∨ (x ≠ decl.fvarId ∧ Code.ReadIn JL k x)
  | .letValues ps _ args k _, x =>
    .fvar x ∈ args ∨ (x ∉ ps.toList.map (·.fvarId) ∧ Code.ReadIn JL k x)
  | .jp ⟨j, _, ps, _, b⟩ k, x =>
    Code.ReadIn
      (fun j' y =>
        if j' = j then
          Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      k x
  | .jmp j as, x =>
    JL j x ∨ .fvar x ∈ as
  | .cases ⟨_, _, d, ⟨alts⟩⟩, x =>
    x = d ∨ Alts.ReadIn JL alts x
  | .return y, x =>
    x = y
  | .returnValues args _, x =>
    .fvar x ∈ args
  | .sset y _ _ z _ k _, x
  | .uset y _ z k _, x =>
    x = y ∨ x = z ∨ Code.ReadIn JL k x
  | .unreach _, _
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .fun .., _ =>
    False

def Alts.ReadIn (JL : FVarId → FVarId → Prop) : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.ReadIn JL k x ∨ Alts.ReadIn JL alts x

end

mutual

/-- The target of every `reset` of `c` is not read after the `reset`. -/
def Code.ResetsDead (JL : FVarId → FVarId → Prop) : Code .impure → Prop
  | .let decl k =>
    (∀ n y h, decl.value = .reset n y h → ¬ Code.ReadIn JL k y) ∧ Code.ResetsDead JL k
  | .jp ⟨j, _, ps, _, b⟩ k =>
    Code.ResetsDead JL b ∧ Code.ResetsDead
      (fun j' y =>
        if j' = j then
          Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ResetsDead JL alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ResetsDead JL k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ResetsDead (JL : FVarId → FVarId → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ResetsDead JL k ∧ Alts.ResetsDead JL alts

end

def Decl.ResetsDead (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ResetsDead (fun _ _ => False) c
  | .extern .. => True

/-- The tokens `T` in scope after `let x := v`, with the sizes of their `reset`s. -/
def LetValue.addToken (T : FVarId → Nat → Prop) (x : FVarId)
    : LetValue .impure → FVarId → Nat → Prop
  | .reset n .. => fun y m => (y = x ∧ m = n) ∨ T y m
  | _ => T

mutual

/--
Every `reuse w info _ as` of `c` of a token `w` of a `reset n _` (recorded in `T`) has `n` fields:
`as.size = n` and `info.size = n`.
-/
def Code.ReuseSizes (T : FVarId → Nat → Prop) : Code .impure → Prop
  | .let decl k =>
    (∀ w info u as h, decl.value = .reuse w info u as h → ∀ n, T w n → as.size = n ∧ info.size = n)
      ∧ Code.ReuseSizes (LetValue.addToken T decl.fvarId decl.value) k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ReuseSizes T b ∧ Code.ReuseSizes T k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReuseSizes T alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReuseSizes T k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReuseSizes (T : FVarId → Nat → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReuseSizes T k ∧ Alts.ReuseSizes T alts

end

def Decl.ReuseSizes (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ReuseSizes (fun _ _ => False) c
  | .extern .. => True

/-- All projection/setter field indices and offsets are `< UInt32.size`. -/
def Head.IndicesInBounds : Head → Prop
  | .let decl =>
    match decl.value with
    | .oproj i _ _ | .uproj i _ _ => i < UInt32.size
    | .sproj n off _ _ => n < UInt32.size ∧ off < UInt32.size
    | _ => True
  | .sset _ idx off _ _ => idx < UInt32.size ∧ off < UInt32.size
  | .uset _ idx _ => idx < UInt32.size
  | _ => True

abbrev Code.IndicesInBounds : Code .impure → Prop := Code.AllH Head.IndicesInBounds

abbrev Alts.IndicesInBounds : List (Alt .impure) → Prop := Alts.AllH Head.IndicesInBounds

abbrev Decl.IndicesInBounds : Decl .impure → Prop := Decl.AllH Head.IndicesInBounds

/-- Every `reset n _` has `n ≤ UInt32.size`, so the `oproj`s emitted on the fast path stay in bounds. -/
def Head.ResetsInBounds : Head → Prop
  | .let decl =>
    match decl.value with
    | .reset n _ _ => n ≤ UInt32.size
    | _ => True
  | _ => True

abbrev Code.ResetsInBounds : Code .impure → Prop := Code.AllH Head.ResetsInBounds

abbrev Alts.ResetsInBounds : List (Alt .impure) → Prop := Alts.AllH Head.ResetsInBounds

abbrev Decl.ResetsInBounds : Decl .impure → Prop := Decl.AllH Head.ResetsInBounds

/-- A constructor application `ctor info as` has `info.size` arguments. -/
def Head.CtorArity : Head → Prop
  | .let decl => ∀ info as h, decl.value = .ctor info as h → as.size = info.size
  | _ => True

abbrev Decl.CtorArity : Decl .impure → Prop := Decl.AllH Head.CtorArity

/-- Every constructor application `ctor info as` of `c` has `info.size` arguments. -/
abbrev Code.CtorArity : Code .impure → Prop := Code.AllH Head.CtorArity

abbrev Alts.CtorArity : List (Alt .impure) → Prop := Alts.AllH Head.CtorArity

/-! ## The state of the compiler -/

/--
The `let` declarations, parameters, and join points of `c` are recorded in `lctx`, and no join
point parameter is recorded as a `let` declaration.
-/
abbrev Code.InLCtx (lctx : LCtx) : Code .impure → Prop := Code.All (Code.HeadInLCtx lctx)

abbrev Alts.InLCtx (lctx : LCtx) : List (Alt .impure) → Prop := Alts.All (Code.HeadInLCtx lctx)

theorem KnownImpureTy.tobject : KnownImpureTy ImpureType.tobject := .inr (.inl rfl)

/-- An LCNF impure type is the type of objects iff it is not a scalar type. -/
theorem KnownImpureTy.isObjTy_iff {ty : Expr} (h : KnownImpureTy ty)
    : IsObjTy ty ↔ ScalarTy.ofExpr? ty = none := by
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  rotate_left 5
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
    rw [ht]
    exact ⟨fun h' => absurd h' (not_isObjTy_of_scalar ht), nofun⟩
  all_goals simp [IsObjTy, ScalarTy.ofExpr?]

theorem KnownImpureTy.scalar_of_not_isObjTy {ty : Expr} (h : KnownImpureTy ty) (ho : ¬ IsObjTy ty)
    : ∃ t, ScalarTy.ofExpr? ty = some t :=
  Option.ne_none_iff_exists'.1 fun hn => ho (h.isObjTy_iff.2 hn)

theorem KnownImpureTy.ctorInfo (info : CtorInfo) : KnownImpureTy info.type := by
  unfold CtorInfo.type
  split
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))

end Lean.Compiler.LCNF.Sem
