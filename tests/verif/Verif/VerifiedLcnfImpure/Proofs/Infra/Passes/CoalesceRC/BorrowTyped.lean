module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.BorrowSyntax
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Typed
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
import all Lean.Compiler.LCNF.Basic

/-!
`RcTypedTok` preservation for `Code.borrowProj` (`borrowProjectionChain?`) and
`Code.borrowDiscr` (`borrowDiscr?`), built from seven elementary local rewrites:
commuting projections/scalar reads, `inc`, and `cases` left past `dec` and `inc`, and
cancelling an `inc p 1; dec root 1; dec p 1` triple into `dec root 1`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem

/-! ## Basic predicates and `RcCtx` / `TokCtx` lemmas -/

private def Disj (Γ : RcCtx) (X : TokCtx) : Prop :=
  ∀ x, (Γ x).isSome → X.toks x = none

private def IsReadOf (v : LetValue .impure) (x : FVarId) : Prop :=
  (∃ i h, v = .oproj i x h) ∨ IsScalarRead v x

private def GoodForInc (Γ : RcCtx) (p : FVarId) : Prop :=
  Γ.WF ∨ ∀ ip e b, Γ p = some ip → ip.mode ≠ .obj 0 e b

private def NotFlag (X : TokCtx) (x : FVarId) : Prop :=
  ∀ t ti, X.toks t = some ti → ti.flag ≠ some x

private def NoFldParent (X : TokCtx) (x : FVarId) : Prop :=
  ∀ y j, X.flds y ≠ some (x, j)

private def NotInBinders (Γ : RcCtx) (X : TokCtx) (c : Code .impure) : Prop :=
  (∀ x, (Γ x).isSome → x ∉ Code.binders c) ∧
  (∀ t ti, X.toks t = some ti → t ∉ Code.binders c ∧ ∀ f, ti.flag = some f → f ∉ Code.binders c) ∧
  (∀ y q j, X.flds y = some (q, j) → y ∉ Code.binders c ∧ q ∉ Code.binders c)

private theorem tokDropsTo_trans {X₁ X₂ X₃ : TokCtx}
    (h₁ : X₁.DropsTo X₂) (h₂ : X₂.DropsTo X₃) : X₁.DropsTo X₃ := by
  refine ⟨fun t ti₃ ht₃ => ?_, fun y f hf => h₁.2.1 y f (h₂.2.1 y f hf),
    fun y b hb => h₁.2.2.1 y b (h₂.2.2.1 y b hb), fun y hp => h₁.2.2.2 y (h₂.2.2.2 y hp)⟩
  obtain ⟨ti₂, ht₂, hle₂⟩ := h₂.1 t ti₃ ht₃
  obtain ⟨ti₁, ht₁, hle₁⟩ := h₁.1 t ti₂ ht₂
  exact ⟨ti₁, ht₁, hle₂.1.trans hle₁.1, hle₂.2.1.trans hle₁.2.1, fun j hj => hle₂.2.2 j (hle₁.2.2 j hj)⟩

private theorem dropPt_trans {o₁ o₂ o₃ : Option VarInfo}
    (h₁ : DropPt o₁ o₂) (h₂ : DropPt o₂ o₃) : DropPt o₁ o₃ := by
  have h := dt_trans (Γ₁ := fun _ => o₁) (Γ₂ := fun _ => o₂) (Γ₃ := fun _ => o₃)
    (fun _ => h₁) (fun _ => h₂)
  exact h ⟨.anonymous⟩

private theorem disj_of_set_some {Γ : RcCtx} {X : TokCtx} {x : FVarId} {i : VarInfo}
    (hd : Disj Γ X) (hx : X.toks x = none) : Disj (Γ.set x (some i)) X := by
  intro y hy
  by_cases e : y = x
  · subst e; exact hx
  · exact hd y (by simpa [RcCtx.set, e] using hy)

private theorem disj_of_set_none {Γ : RcCtx} {X : TokCtx} {x : FVarId}
    (hd : Disj Γ X) : Disj (Γ.set x none) X := by
  intro y hy
  by_cases e : y = x
  · subst e; simp [RcCtx.set] at hy
  · exact hd y (by simpa [RcCtx.set, e] using hy)

private theorem disj_of_drops {Γ Γ' : RcCtx} {X X' : TokCtx}
    (hd : Disj Γ X) (hΓ : Γ.DropsTo Γ') (hX : X.DropsTo X') : Disj Γ' X' :=
  disj_of_sub hd (fun _ h => hΓ.weak.dom h) (fun _ h => TokCtx.DropsTo.toks_none hX h)

private theorem disj_of_consumeN {Γ Γ' : RcCtx} {X : TokCtx} {y : FVarId} {n : Nat}
    (hd : Disj Γ X) (hc : Γ.consumeN y n = some Γ') : Disj Γ' X :=
  disj_of_sub hd (fun _ h => (consumeN_weak hc).dom h) (fun _ h => h)

private theorem disj_of_consumeArg {Γ Γ' : RcCtx} {X : TokCtx} {a : Arg .impure}
    (hd : Disj Γ X) (hc : Γ.consumeArg a = some Γ') : Disj Γ' X :=
  disj_of_sub hd (fun _ h => (consumeArg_weak hc).dom h) (fun _ h => h)

private theorem disj_of_refine {Γ : RcCtx} {X : TokCtx} {d : FVarId} {info : CtorInfo}
    (hd : Disj Γ X) : Disj (Γ.refine d info) X := by
  intro y hy
  exact hd y (by rwa [refine_dom] at hy)

private theorem wf_set_same_live {Γ : RcCtx} {x : FVarId} {i i' : VarInfo}
    (hwf : Γ.WF) (hx : Γ x = some i) (hl : i'.IsLive) (hty : i'.ty = i.ty)
    (hbk : ∀ n e ps, i'.mode = .obj n e (some ps) →
      ∀ p ∈ ps, ∃ j, Γ.set x (some i') p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty) :
    (Γ.set x (some i')).WF := by
  intro z iz nz ez ps hz hm p hp
  by_cases ezx : z = x
  · subst ezx
    simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
    subst hz
    exact hbk nz ez ps hm p hp
  · simp only [RcCtx.set, ezx, ↓reduceIte] at hz
    obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
    by_cases epx : p = x
    · subst epx
      rw [hx] at hj; cases hj
      exact ⟨i', by simp [RcCtx.set], hl, hty ▸ hjig⟩
    · exact ⟨j, by simpa [RcCtx.set, epx] using hj, hjl, hjig⟩

private theorem wf_set_inc {Γ : RcCtx} {x : FVarId} {i : VarInfo} {n : Nat} {chk : Bool} {m : Mode}
    (hwf : Γ.WF) (hx : Γ x = some i) (hm : IncMode i n chk m) :
    (Γ.set x (some { i with mode := m })).WF := by
  refine wf_set_same_live hwf hx ?_ rfl fun nz ez ps hpm p hp => ?_
  · rcases i with ⟨mi, ty, c⟩
    cases mi <;> simp only [IncMode] at hm
    · obtain ⟨-, -, rfl⟩ := hm; trivial
    · subst hm; trivial
    · subst hm; trivial
  · rcases i with ⟨mi, ty, c⟩
    cases mi with
    | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; cases hpm
    | persistent => simp only [IncMode] at hm; subst hm; cases hpm
    | token => simp only [IncMode] at hm
    | obj n₀ e₀ b₀ =>
      simp only [IncMode] at hm; subst hm; cases hpm
      obtain ⟨j, hj, hjl, hjig⟩ := hwf x _ n₀ e₀ ps hx rfl p hp
      by_cases epx : p = x
      · subst epx; rw [hx] at hj; cases hj
        exact ⟨⟨.obj (n₀ + n) false (some ps), ty, c⟩, by simp [RcCtx.set], trivial, hjig⟩
      · exact ⟨j, by simpa [RcCtx.set, epx] using hj, hjl, hjig⟩

private theorem wf_set_reback {Γ : RcCtx} {z p : FVarId} {i ip : VarInfo} {n np : Nat} {ep : Bool}
    (hwf : Γ.WF) (hz : Γ z = some i) (hzp : z ≠ p) (hp : Γ p = some ip)
    (hpm : ip.mode = .obj np ep none) (hig : ¬ IsIgnoredTy ip.ty) :
    (Γ.set z (some { i with mode := .obj n false (some [p]) })).WF := by
  refine wf_set_same_live hwf hz trivial rfl fun _ _ ps hpm' q hq => ?_
  cases hpm'
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨ip, by simpa [RcCtx.set, Ne.symm hzp] using hp, by simp [VarInfo.IsLive, hpm], hig⟩

private theorem wf_set_convert {Γ : RcCtx} {t : FVarId} {ty : Expr}
    (hwf : Γ.WF) (ht : Γ t = none) :
    (Γ.set t (some ⟨.obj 1 true none, ty, none⟩)).WF := by
  intro z iz nz ez ps hz hm p hp
  by_cases ezt : z = t
  · subst ezt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
    subst hz; cases hm
  · simp only [RcCtx.set, ezt, ↓reduceIte] at hz
    obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
    have hpt : p ≠ t := fun e => by subst e; rw [ht] at hj; cases hj
    exact ⟨j, by simpa [RcCtx.set, hpt] using hj, hjl, hjig⟩

private theorem wf_bind_nonref {Γ : RcCtx} {x : FVarId} {ty : Expr}
    (hwf : Γ.WF) (hx : Γ x = none) :
    (Γ.bind x ty .nonref).WF := by
  intro z iz nz ez ps hz hm p hp
  by_cases ezx : z = x
  · subst ezx
    simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
    subst hz; simp only [ite_self] at hm; cases hm
  · simp only [RcCtx.bind, RcCtx.set, ezx, ↓reduceIte] at hz
    obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
    have hpx : p ≠ x := fun e => by subst e; rw [hx] at hj; cases hj
    exact ⟨j, by simpa [RcCtx.bind, RcCtx.set, hpx] using hj, hjl, hjig⟩

private theorem wf_bind_obj_none {Γ : RcCtx} {x : FVarId} {ty : Expr} {n : Nat} {e : Bool}
    (hwf : Γ.WF) (hx : Γ x = none) :
    (Γ.bind x ty (.obj n e none)).WF := by
  intro z iz nz ez ps hz hm p hp
  by_cases ezx : z = x
  · subst ezx
    simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
    subst hz; split at hm <;> cases hm
  · simp only [RcCtx.bind, RcCtx.set, ezx, ↓reduceIte] at hz
    obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
    have hpx : p ≠ x := fun e => by subst e; rw [hx] at hj; cases hj
    exact ⟨j, by simpa [RcCtx.bind, RcCtx.set, hpx] using hj, hjl, hjig⟩

private theorem wf_bind_oproj {Γ : RcCtx} {x y : FVarId} {ty : Expr} {jy : VarInfo}
    (hwf : Γ.WF) (hx : Γ x = none) (hy : Γ y = some jy) (hyl : jy.IsLive)
    (hyig : ¬ IsIgnoredTy jy.ty) :
    (Γ.bind x ty (.obj 0 false (some [y]))).WF := by
  have hxy : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
  intro z iz nz ez ps hz hm p hp
  by_cases ezx : z = x
  · subst ezx
    simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
    subst hz
    split at hm
    · cases hm
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨jy, by simpa [RcCtx.bind, RcCtx.set, hxy] using hy, hyl, hyig⟩
    · cases hm
  · simp only [RcCtx.bind, RcCtx.set, ezx, ↓reduceIte] at hz
    obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
    have hpx : p ≠ x := fun e => by subst e; rw [hx] at hj; cases hj
    exact ⟨j, by simpa [RcCtx.bind, RcCtx.set, hpx] using hj, hjl, hjig⟩

private theorem wf_refine {Γ : RcCtx} {d : FVarId} {info : CtorInfo}
    (hwf : Γ.WF) : (Γ.refine d info).WF := by
  unfold RcCtx.refine
  cases hd : Γ d with
  | none => exact hwf
  | some id =>
    rcases id with ⟨md, tyd, cd⟩
    cases md with
    | nonref => exact hwf
    | obj n e b =>
      refine wf_set_same_live hwf hd (by by_cases hr : info.isRef <;> simp [VarInfo.IsLive, hr]) rfl ?_
      intro nz ez ps hpm p hp
      by_cases hr : info.isRef
      · simp only [hr, ↓reduceIte] at hpm
        cases hpm
        obtain ⟨j, hj, hjl, hjig⟩ := hwf d _ n e ps hd rfl p hp
        by_cases epd : p = d
        · subst epd; rw [hd] at hj; cases hj
          exact ⟨⟨.obj n e (some ps), tyd, cd.or (some info)⟩, by simp [RcCtx.set, hr], trivial, hjig⟩
        · exact ⟨j, by simpa [RcCtx.set, epd] using hj, hjl, hjig⟩
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hpm; cases hpm
    | persistent =>
      refine wf_set_same_live hwf hd (by by_cases hr : info.isRef <;> simp [VarInfo.IsLive, hr]) rfl ?_
      intro _ _ _ hpm; by_cases hr : info.isRef <;> simp [hr] at hpm
    | token =>
      intro z iz nz ez ps hz hm p hp
      by_cases ezd : z = d
      · subst ezd
        simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz
        subst hz; by_cases hr : info.isRef <;> simp [hr] at hm
      · simp only [RcCtx.set, ezd, ↓reduceIte] at hz
        obtain ⟨j, hj, hjl, hjig⟩ := hwf z iz nz ez ps hz hm p hp
        have hpd : p ≠ d := fun e => by subst e; rw [hd] at hj; cases hj; exact hjl
        exact ⟨j, by simpa [RcCtx.set, hpd] using hj, hjl, hjig⟩

private theorem dropPt_isPtr {i i' : VarInfo} (h : DropPt (some i) (some i')) (hp : i'.IsPtr) :
    i.IsPtr := by
  obtain ⟨hty, hc, -⟩ := h
  rcases hp with ht | ⟨c, hc', hr⟩
  · exact .inl (hty ▸ ht)
  · rcases hc with hnone | heq
    · rw [hnone] at hc'; cases hc'
    · exact .inr ⟨c, heq ▸ hc', hr⟩

private theorem dropPt_excludes {i i' : VarInfo} {info : CtorInfo}
    (h : DropPt (some i) (some i')) (he : i'.Excludes info) : i.Excludes info := by
  obtain ⟨-, hc, hm⟩ := h
  rcases he with ⟨hmn, hr⟩ | ⟨c, hc', hne⟩
  · rcases i with ⟨mi, ty, ci⟩
    rcases i' with ⟨mi', ty', ci'⟩
    simp only at hmn hm
    subst hmn
    cases mi <;> simp_all [VarInfo.Excludes]
  · rcases hc with hnone | heq
    · rw [hnone] at hc'; cases hc'
    · exact .inr ⟨c, heq ▸ hc', hne⟩

private theorem dropPt_isLive {i i' : VarInfo} (h : DropPt (some i) (some i')) (hl : i'.IsLive) :
    i.IsLive := by
  obtain ⟨-, -, hm⟩ := h
  rcases i with ⟨mi, ty, ci⟩
  rcases i' with ⟨mi', ty', ci'⟩
  cases mi <;> cases mi' <;> simp_all [VarInfo.IsLive]

private theorem dropPt_nonPtr {i i' : VarInfo} (h : DropPt (some i) (some i')) (hn : i'.NonPtr) :
    i.NonPtr := by
  obtain ⟨hty, -, hm⟩ := h
  rcases i with ⟨mi, ty, ci⟩
  rcases i' with ⟨mi', ty', ci'⟩
  obtain ⟨hmn, hobj, hig⟩ := hn
  simp only at hty hmn hm hobj hig
  subst hmn; subst hty
  cases mi <;> simp_all [VarInfo.NonPtr]

private theorem dropPt_isRef_or_nonPtr {i i' : VarInfo} (h : DropPt (some i) (some i'))
    (hr : i'.IsRef ∨ i'.NonPtr) : i.IsRef ∨ i.NonPtr := by
  obtain ⟨hty, -, hm⟩ := h
  rcases i with ⟨mi, ty, ci⟩
  rcases i' with ⟨mi', ty', ci'⟩
  simp only at hty hm
  cases mi <;> cases mi' <;> simp_all [VarInfo.IsRef, VarInfo.NonPtr]
  · obtain ⟨hpr, -⟩ := hm
    exact ⟨isObjTy_of_possibleRef hpr, not_ignored_of_possibleRef hpr⟩
  · exact ⟨isObjTy_of_possibleRef hm, not_ignored_of_possibleRef hm⟩

private theorem refine_apply_ne {Γ : RcCtx} {d y : FVarId} {info : CtorInfo} (h : y ≠ d) :
    Γ.refine d info y = Γ y := by
  unfold RcCtx.refine
  cases Γ d with
  | none => rfl
  | some i => rcases i with ⟨m, ty, c⟩; cases m <;> simp [RcCtx.set, h]

private theorem dropsTo_refine_eq {Γ Γ' : RcCtx} {d : FVarId} {info : CtorInfo}
    (hd : Γ.DropsTo Γ') (heq : Γ d = Γ' d) :
    (Γ.refine d info).DropsTo (Γ'.refine d info) := by
  intro y
  show DropPt _ _
  by_cases ey : y = d
  · subst ey
    have hEq : Γ.refine y info y = Γ'.refine y info y := by
      unfold RcCtx.refine
      rw [heq]
      cases h1 : Γ' y with
      | none => exact heq
      | some i1 =>
        rcases i1 with ⟨m1, ty1, c1⟩
        cases m1 <;> simp [RcCtx.set, heq]
    rw [hEq]; exact dropPt_refl _
  · rw [refine_apply_ne ey, refine_apply_ne ey]
    exact hd y

private theorem consumeN_refine_ne {Γ Γ₁ : RcCtx} {d y : FVarId} {n : Nat} {info : CtorInfo}
    (hne : y ≠ d) (hc : Γ.consumeN y n = some Γ₁) :
    (Γ.refine d info).consumeN y n = some (Γ₁.refine d info) := by
  unfold RcCtx.consumeN at hc ⊢
  rw [refine_apply_ne hne]
  cases hy : Γ y with
  | none => rw [hy] at hc; cases hc
  | some iy =>
    rw [hy] at hc
    rcases iy with ⟨my, ty, cy⟩
    cases my with
    | nonref | persistent => cases hc; rfl
    | token => cases hc
    | obj m e b =>
      simp only at hc ⊢
      split at hc
      · rename_i hle
        simp only [hle, ↓reduceIte]
        cases hc
        congr 1; funext z
        by_cases ezd : z = d
        · subst ezd
          unfold RcCtx.refine
          simp only [RcCtx.set, Ne.symm hne, ↓reduceIte]
          cases Γ z with
          | none => simp [RcCtx.set, Ne.symm hne]
          | some id => rcases id with ⟨md, td, cd⟩; cases md <;> simp [RcCtx.set, Ne.symm hne]
        · by_cases ezy : z = y
          · subst ezy
            rw [refine_apply_ne hne]; simp [RcCtx.set]
          · rw [refine_apply_ne ezd]; simp [RcCtx.set, ezy, refine_apply_ne ezd]
      · cases hc

private theorem consumeArg_refine_ne {Γ Γ₁ : RcCtx} {d : FVarId} {a : Arg .impure} {info : CtorInfo}
    (hne : a ≠ .fvar d) (hc : Γ.consumeArg a = some Γ₁) :
    (Γ.refine d info).consumeArg a = some (Γ₁.refine d info) := by
  cases a with
  | fvar y => exact consumeN_refine_ne (fun e => hne (e ▸ rfl)) hc
  | _ => cases hc; rfl

private theorem refine_set_comm {Γ : RcCtx} {d x : FVarId} {o : Option VarInfo} {info : CtorInfo}
    (hne : x ≠ d) :
    (Γ.set x o).refine d info = (Γ.refine d info).set x o := by
  funext z
  by_cases ezx : z = x
  · subst ezx; rw [refine_apply_ne hne]; simp [RcCtx.set]
  · by_cases ezd : z = d
    · subst ezd
      unfold RcCtx.refine
      simp only [RcCtx.set, Ne.symm hne, ↓reduceIte]
      cases Γ z with
      | none => simp [RcCtx.set, Ne.symm hne]
      | some id => rcases id with ⟨md, td, cd⟩; cases md <;> simp [RcCtx.set, Ne.symm hne]
    · rw [refine_apply_ne ezd]; simp [RcCtx.set, ezx, refine_apply_ne ezd]

private theorem consumeArg_ne {Γ Γ' : RcCtx} {y z : FVarId}
    (hc : Γ.consumeArg (.fvar y) = some Γ') (hne : z ≠ y) : Γ' z = Γ z := by
  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hc
  cases hy : Γ y with
  | none => rw [hy] at hc; cases hc
  | some iy =>
    rw [hy] at hc
    rcases iy with ⟨my, ty, cy⟩
    cases my with
    | nonref | persistent => cases hc; rfl
    | token => cases hc
    | obj n e b =>
      simp only at hc
      split at hc
      · cases hc; simp [RcCtx.set, hne]
      · cases hc

private theorem consumeArg_dropsTo_of_nonref_or_pers {Γ Γ' : RcCtx} {y : FVarId} {i : VarInfo}
    (h : Γ y = some i) (hm : i.mode = .nonref ∨ i.mode = .persistent)
    (hc : Γ.consumeArg (.fvar y) = some Γ') : Γ' = Γ := by
  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h] at hc
  rcases i with ⟨mi, ty, ci⟩
  simp only at hm
  rcases hm with rfl | rfl <;> cases hc <;> rfl

private theorem bindLet_dropsTo {X X' : TokCtx} {x : FVarId} {v : LetValue .impure}
    (hX : X.DropsTo X') : (X.bindLet x v).DropsTo (X'.bindLet x v) := by
  refine ⟨fun t ti ht => hX.1 t ti ht, fun y f hf => ?_, fun y b hb => ?_, fun y hp => ?_⟩
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf ⊢
    by_cases e : y = x
    · simpa [e] using hf
    · simp only [e, ↓reduceIte] at hf ⊢; exact hX.2.1 y f hf
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool] at hb ⊢
    by_cases e : y = x
    · simp [e] at hb
    · simp only [e, ↓reduceIte] at hb ⊢; exact hX.2.2.1 y b hb
  · simp only [TokCtx.bindLet, TokCtx.setPtr] at hp ⊢
    by_cases e : y = x
    · simp [e] at hp
    · simp only [e, ↓reduceIte] at hp ⊢; exact hX.2.2.2 y hp

private theorem bind_dropsTo {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hd : Γ.DropsTo Γ') : (Γ.bind x ty m c).DropsTo (Γ'.bind x ty m c) := by
  intro y
  show DropPt _ _
  by_cases e : y = x
  · subst e; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact dropPt_refl _
  · simp only [RcCtx.bind, RcCtx.set, e, ↓reduceIte]; exact hd y

private theorem set_dropsTo {Γ Γ' : RcCtx} {x : FVarId} {o : Option VarInfo}
    (hd : Γ.DropsTo Γ') : (Γ.set x o).DropsTo (Γ'.set x o) := by
  intro y
  show DropPt _ _
  by_cases e : y = x
  · subst e; simp only [RcCtx.set, ↓reduceIte]; exact dropPt_refl _
  · simp only [RcCtx.set, e, ↓reduceIte]; exact hd y

private theorem set_dropsTo_both {Γ Γ' : RcCtx} {x : FVarId} {o o' : Option VarInfo}
    (hd : Γ.DropsTo Γ') (ho : DropPt o o') : (Γ.set x o).DropsTo (Γ'.set x o') := by
  intro y
  show DropPt _ _
  by_cases e : y = x
  · subst e; simp only [RcCtx.set, ↓reduceIte]; exact ho
  · simp only [RcCtx.set, e, ↓reduceIte]; exact hd y

private theorem dropPt_obj_dropBack {n : Nat} {e : Bool} {b : Option (List FVarId)}
    {ty : Expr} {c : Option CtorInfo} (hpos : 0 < n) :
    DropPt (some ⟨.obj n e b, ty, c⟩) (some ⟨.obj n false none, ty, c⟩) := by
  simp [DropPt, hpos]

private theorem dropPt_obj_same {n : Nat} {e e' : Bool} {b : Option (List FVarId)}
    {ty ty' : Expr} {c c' : Option CtorInfo}
    (hty : ty' = ty) (hc : c' = none ∨ c' = c) (he : e' = true → e = true) :
    DropPt (some ⟨.obj n e b, ty, c⟩) (some ⟨.obj n e' b, ty', c'⟩) := by
  unfold DropPt; exact ⟨hty, hc, rfl, he, .inl rfl⟩

private theorem dropPt_obj_unback {n : Nat} {e e' : Bool} {b : Option (List FVarId)}
    {ty ty' : Expr} {c c' : Option CtorInfo}
    (hty : ty' = ty) (hc : c' = none ∨ c' = c) (he : e' = true → e = true) (hpos : 0 < n) :
    DropPt (some ⟨.obj n e b, ty, c⟩) (some ⟨.obj n e' none, ty', c'⟩) := by
  unfold DropPt; exact ⟨hty, hc, rfl, he, .inr ⟨hpos, rfl⟩⟩

private theorem dropPt_nonref_obj {n : Nat} {b : Option (List FVarId)}
    {ty ty' : Expr} {c c' : Option CtorInfo}
    (hty : ty' = ty) (hc : c' = none ∨ c' = c) (hpr : ty.isPossibleRef = true)
    (hb : b = none → 0 < n) :
    DropPt (some ⟨.nonref, ty, c⟩) (some ⟨.obj n false b, ty', c'⟩) := by
  unfold DropPt; exact ⟨hty, hc, hpr, rfl, hb⟩

private theorem isLive_of_isRef {i : VarInfo} (h : i.IsRef) : i.IsLive := by
  rcases i with ⟨m, _, _⟩
  cases m with
  | obj _ _ _ | persistent => trivial
  | nonref | token => exact False.elim h

/-! ## `mkPreDec` and `DecPrem`: hoisting structural rules past `dec root 1` -/

/-- Strengthens `Γ₂` back to hold `root`'s pre-`dec` info from `Γ`, dropping `root`'s backing
unless `Γ₂` retains it (so `WF` is inherited directly from `Γ₂.WF`). -/
private def mkPreDec (Γ Γ₂ : RcCtx) (root : FVarId) : RcCtx := fun z =>
  if z = root then
    match Γ root with
    | some i =>
      match i.mode with
      | .obj n _ (some ps) =>
        let keepBack :=
          match Γ₂ root with
          | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
          | none => false
        some { i with mode := .obj n false (if keepBack then some ps else none) }
      | _ => some i
    | none => none
  else Γ₂ z

private structure DecPrem (Γ : RcCtx) (X : TokCtx) (root : FVarId) (dchk : Bool)
    (dobjs? : Option Nat) (Γ₂ : RcCtx) (X₂ : TokCtx) : Prop where
  wf : Γ.WF
  disj : Disj Γ X
  eqOff : ∀ z, z ≠ root → Γ z = Γ₂ z
  tokEq : X.toks = X₂.toks
  fldEq : X.flds = X₂.flds
  boolEq : X.bools = X₂.bools
  ptrLe : ∀ y, X₂.ptrs y = true → X.ptrs y = true
  decEx : ∃ i Γ₁,
    Γ root = some i ∧
    (match i.mode with
      | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
      | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN root 1 = some Γ₁) ∧
    Γ₁.DropsTo Γ₂ ∧ Γ₂.WF ∧
    (dchk = false → i.IsPtr ∨ X.ptrs root = true) ∧
    (i.mode ≠ .token → i.IsObj) ∧
    (∀ s, dobjs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)

private theorem DecPrem.xDrops {Γ X root dchk dobjs? Γ₂ X₂}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂) : X.DropsTo X₂ :=
  ⟨fun _ ti ht => ⟨ti, dp.tokEq ▸ ht, rfl, rfl, fun _ h => h⟩,
   fun _ _ hf => dp.fldEq ▸ hf,
   fun _ _ hb => dp.boolEq ▸ hb,
   dp.ptrLe⟩

private theorem mkPreDec_build {Γ Γ₁ Γ₂ : RcCtx} {X X₂ : TokCtx} {root : FVarId}
    {dchk : Bool} {dobjs? : Option Nat} {i : VarInfo}
    (hdisj : Disj Γ X)
    (hroot : Γ root = some i)
    (hm : match i.mode with
      | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
      | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN root 1 = some Γ₁)
    (hd : Γ₁.DropsTo Γ₂) (hwf₂ : Γ₂.WF)
    (hchk : dchk = false → i.IsPtr ∨ X.ptrs root = true)
    (hobj : i.mode ≠ .token → i.IsObj)
    (ho : ∀ s, dobjs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
    (htok : X.toks = X₂.toks) (hfld : X.flds = X₂.flds) (hbool : X.bools = X₂.bools)
    (hptr : ∀ y, X₂.ptrs y = true → X.ptrs y = true) :
    Γ.DropsTo (mkPreDec Γ Γ₂ root) ∧
    DecPrem (mkPreDec Γ Γ₂ root) X root dchk dobjs? Γ₂ X₂ := by
  have hΓ₁_ne : ∀ z, z ≠ root → Γ₁ z = Γ z := by
    intro z hz
    rcases i with ⟨mi, ty, ci⟩
    cases mi with
    | token => obtain ⟨-, -, rfl⟩ := hm; simp [RcCtx.set, hz]
    | nonref => obtain ⟨-, -, -, rfl⟩ := hm; rfl
    | persistent =>
      simp only [RcCtx.consumeN, hroot] at hm; cases hm; rfl
    | obj n e b =>
      simp only [RcCtx.consumeN, hroot] at hm
      split at hm
      · cases hm; simp [RcCtx.set, hz]
      · cases hm
  have hobj_pos : ∀ n e b, i.mode = .obj n e b → 1 ≤ n := by
    intro n e b hmi
    rcases i with ⟨mi, ty, ci⟩
    simp only at hmi; subst hmi
    simp only [RcCtx.consumeN, hroot] at hm
    split at hm
    · assumption
    · cases hm
  have hdrops : Γ.DropsTo (mkPreDec Γ Γ₂ root) := by
    intro z
    show DropPt _ _
    by_cases ez : z = root
    · rw [ez]
      simp only [mkPreDec, ↓reduceIte, hroot]
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | nonref | persistent | token => exact dropPt_refl _
      | obj n e b =>
        cases b with
        | none => exact dropPt_refl _
        | some ps =>
          have hn : 1 ≤ n := hobj_pos n e (some ps) rfl
          let kb := match Γ₂ root with
            | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
            | none => false
          change DropPt (some ⟨.obj n e (some ps), ty, ci⟩)
            (some ⟨.obj n false (if kb then some ps else none), ty, ci⟩)
          by_cases hkb : kb = true
          · simp [hkb, DropPt]
          · simp only [hkb, Bool.false_eq_true, ↓reduceIte]
            exact dropPt_obj_dropBack (by omega)
    · simp only [mkPreDec, ez, ↓reduceIte]
      have hdz := hd z
      rwa [hΓ₁_ne z ez] at hdz
  have hwf_pre : (mkPreDec Γ Γ₂ root).WF := by
    intro z iz nz ez ps hz hm_z p hp
    have hlive_root : ∀ j₂, Γ₂ root = some j₂ → j₂.IsLive → ¬ IsIgnoredTy j₂.ty →
        ∃ j, mkPreDec Γ Γ₂ root root = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
      intro j₂ hj₂ _ hjig₂
      have hdt := hd root
      rw [hj₂] at hdt
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | token =>
        obtain ⟨-, -, rfl⟩ := hm
        simp [RcCtx.set] at hdt
      | nonref =>
        obtain ⟨-, -, -, rfl⟩ := hm
        rw [hroot] at hdt
        obtain ⟨hty, -⟩ := hdt
        exact ⟨⟨.nonref, ty, ci⟩, by simp [mkPreDec, hroot], trivial, hty ▸ hjig₂⟩
      | persistent =>
        simp only [RcCtx.consumeN, hroot] at hm; cases hm
        rw [hroot] at hdt
        obtain ⟨hty, -⟩ := hdt
        exact ⟨⟨.persistent, ty, ci⟩, by simp [mkPreDec, hroot], trivial, hty ▸ hjig₂⟩
      | obj n e b =>
        simp only [RcCtx.consumeN, hroot] at hm
        split at hm
        · cases hm
          simp only [RcCtx.set, ↓reduceIte] at hdt
          cases hmo : Mode.obj? (n - 1) b with
          | none => rw [hmo] at hdt; exact hdt.elim
          | some m' =>
            rw [hmo] at hdt
            obtain ⟨hty, -⟩ := hdt
            cases b with
            | none => exact ⟨⟨.obj n e none, ty, ci⟩, by simp [mkPreDec, hroot], trivial, hty ▸ hjig₂⟩
            | some qs =>
              let kb := match Γ₂ root with
                | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
                | none => false
              exact ⟨⟨.obj n false (if kb then some qs else none), ty, ci⟩,
                by simp [mkPreDec, hroot, kb], trivial, hty ▸ hjig₂⟩
        · cases hm
    by_cases ezr : z = root
    · rw [ezr] at hz
      simp only [mkPreDec, ↓reduceIte, hroot] at hz
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | nonref | persistent | token =>
        cases hz; cases hm_z
      | obj n e b =>
        cases b with
        | none => cases hz; cases hm_z
        | some qs =>
          simp only [Option.some.injEq] at hz
          subst hz
          simp only at hm_z
          let kb := match Γ₂ root with
            | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
            | none => false
          change Mode.obj n false (if kb then some qs else none) = Mode.obj nz ez (some ps) at hm_z
          by_cases hkb : kb = true
          · simp only [hkb, ↓reduceIte, Mode.obj.injEq, Option.some.injEq] at hm_z
            obtain ⟨-, -, hqps⟩ := hm_z
            subst hqps
            cases h2 : Γ₂ root with
            | none => simp [kb, h2] at hkb
            | some i₂ =>
              cases hm₂ : i₂.mode with
              | nonref | persistent | token => simp [kb, h2, hm₂] at hkb
              | obj n₂ e₂ b₂ =>
                cases b₂ with
                | none => simp [kb, h2, hm₂] at hkb
                | some qs₂ =>
                  have hqeq : qs₂ = qs := by
                    have hdt := hd root
                    rw [h2] at hdt
                    simp only [RcCtx.consumeN, hroot] at hm
                    split at hm
                    · cases hm
                      have hobj_ps : Mode.obj? (n - 1) (some qs) = some (.obj (n - 1) false (some qs)) := by
                        simp [obj?_eq]
                      simp only [RcCtx.set, ↓reduceIte, hobj_ps, Option.map_some] at hdt
                      obtain ⟨-, -, hmd⟩ := hdt
                      rw [hm₂] at hmd
                      rcases hmd.2.2 with heq | ⟨-, hnone⟩
                      · cases heq; rfl
                      · cases hnone
                    · cases hm
                  subst hqeq
                  obtain ⟨j, hj, hjl, hjig⟩ := hwf₂ root i₂ n₂ e₂ qs₂ h2 hm₂ p hp
                  by_cases epr : p = root
                  · rw [epr] at hj ⊢; exact hlive_root j hj hjl hjig
                  · exact ⟨j, by simpa [mkPreDec, epr] using hj, hjl, hjig⟩
          · simp only [hkb, Bool.false_eq_true, ↓reduceIte, Mode.obj.injEq] at hm_z
            cases hm_z.2.2
    · simp only [mkPreDec, ezr, ↓reduceIte] at hz
      obtain ⟨j, hj, hjl, hjig⟩ := hwf₂ z iz nz ez ps hz hm_z p hp
      by_cases epr : p = root
      · rw [epr] at hj ⊢; exact hlive_root j hj hjl hjig
      · exact ⟨j, by simpa [mkPreDec, epr] using hj, hjl, hjig⟩
  refine ⟨hdrops, {
    wf := hwf_pre
    disj := disj_of_drops hdisj hdrops (.refl X)
    eqOff := fun z hz => by simp [mkPreDec, hz]
    tokEq := htok
    fldEq := hfld
    boolEq := hbool
    ptrLe := hptr
    decEx := ?_
  }⟩
  rcases i with ⟨mi, ty, ci⟩
  cases mi with
  | token =>
    obtain ⟨rfl, rfl, hΓ₁⟩ := hm
    rw [hΓ₁] at hd
    refine ⟨⟨.token, ty, ci⟩, (mkPreDec Γ Γ₂ root).set root none,
      by simp [mkPreDec, hroot], ⟨rfl, rfl, rfl⟩, ?_, hwf₂, hchk, hobj, ho⟩
    intro z
    show DropPt _ _
    by_cases ez : z = root
    · rw [ez]
      have hdt := hd root; simp only [RcCtx.set, ↓reduceIte] at hdt
      cases h2 : Γ₂ root with
      | none => simp [RcCtx.set, DropPt]
      | some _ => rw [h2] at hdt; exact hdt.elim
    · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
  | nonref =>
    obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm
    rw [hΓ₁] at hd
    refine ⟨⟨.nonref, ty, ci⟩, mkPreDec Γ Γ₂ root,
      by simp [mkPreDec, hroot], ⟨hio, rfl, rfl, rfl⟩, ?_, hwf₂, hchk, hobj, ho⟩
    intro z
    show DropPt _ _
    by_cases ez : z = root
    · rw [ez]; have hdt := hd root; simp only [mkPreDec, ↓reduceIte, hroot]; rwa [hroot] at hdt
    · simp only [mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
  | persistent =>
    simp only [RcCtx.consumeN, hroot] at hm; cases hm
    refine ⟨⟨.persistent, ty, ci⟩, mkPreDec Γ Γ₂ root,
      by simp [mkPreDec, hroot], by simp [RcCtx.consumeN, mkPreDec, hroot], ?_, hwf₂, hchk, hobj, ho⟩
    intro z
    show DropPt _ _
    by_cases ez : z = root
    · rw [ez]; have hdt := hd root; simp only [mkPreDec, ↓reduceIte, hroot]; rwa [hroot] at hdt
    · simp only [mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
  | obj n e b =>
    simp only [RcCtx.consumeN, hroot] at hm
    split at hm
    · rename_i hn
      cases hm
      cases b with
      | none =>
        refine ⟨⟨.obj n e none, ty, ci⟩,
          (mkPreDec Γ Γ₂ root).set root ((Mode.obj? (n - 1) none).map ({ mode := ·, ty, ctor? := ci })),
          by simp [mkPreDec, hroot], by simp [RcCtx.consumeN, mkPreDec, hroot, hn], ?_, hwf₂, hchk, hobj, ho⟩
        intro z
        show DropPt _ _
        by_cases ez : z = root
        · rw [ez]
          have hdt := hd root
          simp only [RcCtx.set, ↓reduceIte] at hdt ⊢
          exact hdt
        · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
      | some qs =>
        let kb := match Γ₂ root with
          | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
          | none => false
        let b' := if kb then some qs else none
        refine ⟨⟨.obj n false b', ty, ci⟩,
          (mkPreDec Γ Γ₂ root).set root ((Mode.obj? (n - 1) b').map ({ mode := ·, ty, ctor? := ci })),
          by simp [mkPreDec, hroot, b', kb],
          by simp [RcCtx.consumeN, mkPreDec, hroot, hn, b', kb], ?_, hwf₂, hchk, fun _ => hobj (by simp), ho⟩
        intro z
        show DropPt _ _
        by_cases ez : z = root
        · rw [ez]
          have hdt := hd root
          simp only [RcCtx.set, ↓reduceIte] at hdt ⊢
          by_cases hkb : kb = true
          · simp only [b', hkb, ↓reduceIte]; exact hdt
          · have hkb' : kb = false := Bool.eq_false_iff.2 hkb
            simp only [b', hkb', Bool.false_eq_true, ↓reduceIte]
            have hobj_qs : Mode.obj? (n - 1) (some qs) = some (.obj (n - 1) false (some qs)) := by
              simp [obj?_eq]
            rw [hobj_qs, Option.map_some] at hdt
            cases h2 : Γ₂ root with
            | none =>
              rw [h2] at hdt
              have hn1 : n - 1 = 0 := hdt
              simp [obj?_eq, hn1, DropPt]
            | some i₂ =>
              rw [h2] at hdt
              obtain ⟨hty, hc, hmd⟩ := hdt
              rcases i₂ with ⟨m₂, ty₂, c₂⟩
              cases m₂ with
              | nonref | persistent | token => exact hmd.elim
              | obj n₂ e₂ b₂ =>
                cases b₂ with
                | some _ => simp [kb, h2] at hkb'
                | none =>
                  obtain ⟨rfl, he₂, hb₂⟩ := hmd
                  rcases hb₂ with hfalse | ⟨hpos, -⟩
                  · cases hfalse
                  · have hobj_n : Mode.obj? (n - 1) none = some (.obj (n - 1) false none) := by
                      simp [obj?_eq, Nat.ne_of_gt hpos]
                    rw [hobj_n, Option.map_some]
                    exact dropPt_obj_same hty hc he₂
        · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
    · cases hm

/-! ### Hoisting structural rules on `DecPrem` -/

private theorem decPrem_weaken {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {root : FVarId} {dchk : Bool} {dobjs? : Option Nat}
    {Γ₂ Γ₂' : RcCtx} {X₂ X₂' : TokCtx} {c_out : Code .impure}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (hd' : Γ₂.DropsTo Γ₂') (hwf' : Γ₂'.WF) (hX' : X₂.DropsTo X₂')
    (ih : ∀ {Γ' X'}, DecPrem Γ' X' root dchk dobjs? Γ₂' X₂' → RcTypedTok S retTy rl? J Γ' X' c_out) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  obtain ⟨i, Γ₁, hroot, hm, hd, -, hchk, hobj, ho⟩ := dp.decEx
  let X' : TokCtx := X₂'.setPtr root (X.ptrs root)
  have hX_drops : X.DropsTo X' := by
    have h1 := tokDropsTo_trans dp.xDrops hX'
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun y hy => ?_⟩
    by_cases ey : y = root
    · subst ey; simpa [X', TokCtx.setPtr] using hy
    · simp only [X', TokCtx.setPtr, ey, ↓reduceIte] at hy; exact h1.2.2.2 y hy
  have hdisj' : Disj Γ X' := disj_of_drops dp.disj (.refl Γ) hX_drops
  have hchk' : dchk = false → i.IsPtr ∨ X'.ptrs root = true := by
    simpa [X', TokCtx.setPtr] using hchk
  have htok' : X'.toks = X₂'.toks := rfl
  have hfld' : X'.flds = X₂'.flds := rfl
  have hbool' : X'.bools = X₂'.bools := rfl
  obtain ⟨hΓ_drops, dp'⟩ := mkPreDec_build hdisj' hroot hm (dt_trans hd hd') hwf' hchk' hobj ho
    htok' hfld' hbool' (fun y hy => by
      by_cases ey : y = root
      · subst ey; simp only [X', TokCtx.setPtr, ↓reduceIte]; exact dp.ptrLe y (hX'.2.2.2 y hy)
      · simpa [X', TokCtx.setPtr, ey] using hy)
  exact .weaken hΓ_drops dp'.wf hX_drops (ih dp')

private theorem decPrem_convert {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {root : FVarId} {dchk : Bool} {dobjs? : Option Nat}
    {Γ₂ : RcCtx} {X₂ : TokCtx} {t : FVarId} {ti : TokInfo} {c_out : Code .impure}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (htok : X₂.toks t = some ti) (hfl : ti.flag = none) (hgarb : ti.garbage = [])
    (hpr : ti.ty.isPossibleRef = true)
    (ih : ∀ {Γ' X'}, DecPrem Γ' X' root dchk dobjs?
      (Γ₂.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X₂.setTok t none) →
      RcTypedTok S retTy rl? J Γ' X' c_out) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  obtain ⟨i, Γ₁, hroot, hm, hd, hwf₂, hchk, hobj, ho⟩ := dp.decEx
  have htokX : X.toks t = some ti := dp.tokEq.symm ▸ htok
  have htr : t ≠ root := fun e => by
    subst e; have := dp.disj t (by simp [hroot]); rw [htokX] at this; cases this
  have hΓt : Γ t = none := by
    cases h : Γ t with
    | none => rfl
    | some _ => have := dp.disj t (by simp [h]); rw [htokX] at this; cases this
  have hΓ₂t : Γ₂ t = none := by rw [← dp.eqOff t htr, hΓt]
  let Γ' := Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)
  let X' := X.setTok t none
  have hdisj' : Disj Γ' X' := by
    intro y hy
    by_cases ey : y = t
    · subst ey; simp [X', TokCtx.setTok]
    · simp only [X', TokCtx.setTok, ey, ↓reduceIte]
      exact dp.disj y (by simpa [Γ', RcCtx.set, ey] using hy)
  have hroot' : Γ' root = some i := by simpa [Γ', RcCtx.set, Ne.symm htr] using hroot
  have hwf' : Γ'.WF := wf_set_convert dp.wf hΓt
  have hwf₂' : (Γ₂.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).WF := wf_set_convert hwf₂ hΓ₂t
  refine .convert htokX hfl hgarb hΓt hpr (ih {
    wf := hwf'
    disj := hdisj'
    eqOff := fun z hz => by
      by_cases ezt : z = t
      · subst ezt; simp [RcCtx.set]
      · simp [RcCtx.set, ezt, dp.eqOff z hz]
    tokEq := by funext y; simp [TokCtx.setTok, dp.tokEq]
    fldEq := dp.fldEq
    boolEq := dp.boolEq
    ptrLe := dp.ptrLe
    decEx := ?_
  })
  refine ⟨i, Γ₁.set t (some ⟨.obj 1 true none, ti.ty, none⟩), hroot', ?_, set_dropsTo hd, hwf₂',
    hchk, hobj, ho⟩
  rcases i with ⟨mi, ty, ci⟩
  cases mi with
  | token =>
    obtain ⟨rfl, rfl, hΓ₁⟩ := hm
    rw [hΓ₁]
    refine ⟨rfl, rfl, ?_⟩
    funext z; by_cases e1 : z = root
    · subst e1; simp [RcCtx.set, Ne.symm htr]
    · by_cases e2 : z = t <;> simp [RcCtx.set, e1, e2, htr]
  | nonref => obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm; rw [hΓ₁]; exact ⟨hio, rfl, rfl, rfl⟩
  | persistent =>
    simp only [RcCtx.consumeN, hroot] at hm; cases hm
    change Γ'.consumeN root 1 = some Γ'
    simp [RcCtx.consumeN, hroot']
  | obj n e b =>
    simp only [RcCtx.consumeN, hroot] at hm
    split at hm
    · rename_i hn
      cases hm
      change Γ'.consumeN root 1 = _
      simp only [RcCtx.consumeN, hroot', hn, ↓reduceIte, Option.some.injEq]
      funext z; by_cases e1 : z = root
      · subst e1; simp [Γ', RcCtx.set, Ne.symm htr]
      · by_cases e2 : z = t <;> simp [Γ', RcCtx.set, e1, e2, htr]
    · cases hm

/-- Shared helper for `leak` and `cover` on `DecPrem`: produces a weakened `Γ_pre` (with `Γ_pre.WF`)
on which `consumeArg (.fvar y)` succeeds with `Γ_pre'.WF` and yields a new `DecPrem` for `Γ₂'`. -/
private theorem decPrem_consume {Γ Γ₂ Γ₂' : RcCtx} {X X₂ : TokCtx}
    {root y : FVarId} {dchk : Bool} {dobjs? : Option Nat}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (hc : Γ₂.consumeArg (.fvar y) = some Γ₂') (hwf₂' : Γ₂'.WF) :
    ∃ Γ_pre Γ_pre',
      Γ.DropsTo Γ_pre ∧ Γ_pre.WF ∧
      (Γ₂.ArgObj (.fvar y) → Γ_pre.ArgObj (.fvar y)) ∧
      Γ_pre.consumeArg (.fvar y) = some Γ_pre' ∧ Γ_pre'.WF ∧
      DecPrem Γ_pre' X root dchk dobjs? Γ₂' X₂ := by
  obtain ⟨i, Γ₁, hroot, hm, hd, -, hchk, hobj, ho⟩ := dp.decEx
  by_cases eyr : y = root
  · subst eyr
    rcases i with ⟨mi, ty, ci⟩
    cases mi with
    | token =>
      obtain ⟨-, -, rfl⟩ := hm
      have hdt := hd y; simp [RcCtx.set] at hdt
      cases h2 : Γ₂ y with
      | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h2] at hc
      | some _ => rw [h2] at hdt; exact hdt.elim
    | nonref =>
      obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm
      rw [hΓ₁] at hd
      have hdt' : Γ.DropsTo Γ₂' := by
        intro z
        show DropPt _ _
        by_cases ez : z = y
        · rw [ez, hroot]
          have h2dt := hd y; rw [hroot] at h2dt
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hc
          cases h2 : Γ₂ y with
          | none => rw [h2] at hc; cases hc
          | some i₂ =>
            rw [h2] at hc h2dt
            rcases i₂ with ⟨m₂, ty₂, c₂⟩
            cases m₂ with
            | nonref | persistent => cases hc; rw [h2]; exact h2dt
            | token => cases hc
            | obj n₂ e₂ b₂ =>
              simp only at hc
              split at hc
              · cases hc
                obtain ⟨hty, hct, hpr, -, -⟩ := h2dt
                simp only [RcCtx.set, ↓reduceIte, obj?_eq]
                by_cases h0 : n₂ - 1 = 0 ∧ b₂ = none
                · simp [h0, DropPt]
                · simp only [h0, ↓reduceIte, Option.map_some]
                  exact dropPt_nonref_obj hty hct hpr fun hb =>
                    Nat.pos_of_ne_zero fun h0' => h0 ⟨h0', hb⟩
              · cases hc
        · rw [consumeArg_ne hc ez]; exact hd z
      have heqOff : ∀ z, z ≠ y → Γ z = Γ₂' z := fun z hz => by
        rw [dp.eqOff z hz]; exact (consumeArg_ne hc hz).symm
      refine ⟨Γ, Γ, .refl Γ, dp.wf, fun _ => ⟨_, hroot, hio⟩,
        by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hroot], dp.wf, {
          wf := dp.wf
          disj := dp.disj
          eqOff := heqOff
          tokEq := dp.tokEq
          fldEq := dp.fldEq
          boolEq := dp.boolEq
          ptrLe := dp.ptrLe
          decEx := ⟨⟨.nonref, ty, ci⟩, Γ, hroot, ⟨hio, rfl, rfl, rfl⟩, hdt', hwf₂', hchk, hobj, ho⟩
        }⟩
    | persistent =>
      simp only [RcCtx.consumeN, hroot] at hm; cases hm
      have h2eq : Γ₂' = Γ₂ := by
        have h2dt := hd y; rw [hroot] at h2dt
        cases h2 : Γ₂ y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h2] at hc
        | some i₂ =>
          rw [h2] at h2dt
          rcases i₂ with ⟨m₂, ty₂, c₂⟩
          cases m₂ with
          | persistent => exact consumeArg_dropsTo_of_nonref_or_pers h2 (.inr rfl) hc
          | nonref | obj _ _ _ | token => exact h2dt.2.2.elim
      subst h2eq
      refine ⟨Γ, Γ, .refl Γ, dp.wf, fun _ => ⟨_, hroot, hobj (by simp)⟩,
        by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hroot], dp.wf, {
          wf := dp.wf
          disj := dp.disj
          eqOff := dp.eqOff
          tokEq := dp.tokEq
          fldEq := dp.fldEq
          boolEq := dp.boolEq
          ptrLe := dp.ptrLe
          decEx := ⟨⟨.persistent, ty, ci⟩, Γ, hroot, by simp [RcCtx.consumeN, hroot], hd, hwf₂',
            hchk, hobj, ho⟩
        }⟩
    | obj n e b =>
      simp only [RcCtx.consumeN, hroot] at hm
      split at hm
      · rename_i hn
        cases hm
        have hdt := hd y; simp only [RcCtx.set, ↓reduceIte] at hdt
        cases h2 : Γ₂ y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h2] at hc
        | some i₂ =>
          rw [h2] at hdt
          cases hmo : Mode.obj? (n - 1) b with
          | none => rw [hmo] at hdt; exact hdt.elim
          | some m₁ =>
            rw [hmo] at hdt
            obtain ⟨hty, hct, hmd⟩ := hdt
            have hm₁ : m₁ = .obj (n - 1) false b := by
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
            subst hm₁
            rcases i₂ with ⟨m₂, ty₂, c₂⟩
            cases m₂ with
            | nonref | persistent | token => exact hmd.elim
            | obj n₂ e₂ b₂ =>
              obtain ⟨hn2, -, hb2⟩ := hmd
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h2] at hc
              split at hc
              · rename_i hn2_ge
                cases hc
                have hn_ge2 : 2 ≤ n := by omega
                let i' : VarInfo := ⟨.obj (n - 1) false b, ty, ci⟩
                let Γ' := Γ.set y (some i')
                have hconsΓ : Γ.consumeArg (.fvar y) = some Γ' := by
                  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hroot, hn, ↓reduceIte,
                    obj?_eq, show n - 1 ≠ 0 by omega, false_and, Option.map_some]
                  rfl
                have hwf' : Γ'.WF := by
                  refine wf_set_same_live dp.wf hroot trivial rfl fun _ _ ps hpm p hp => ?_
                  cases hpm
                  obtain ⟨j, hj, hjl, hjig⟩ := dp.wf y _ n e ps hroot rfl p hp
                  by_cases epy : p = y
                  · subst epy; rw [hroot] at hj; cases hj
                    exact ⟨i', by simp [RcCtx.set], trivial, hjig⟩
                  · exact ⟨j, by simpa [Γ', RcCtx.set, epy] using hj, hjl, hjig⟩
                have hroot' : Γ' y = some i' := by simp [Γ']
                have hcons' : Γ'.consumeN y 1 =
                    some (Γ'.set y ((Mode.obj? (n - 1 - 1) b).map ({ mode := ·, ty, ctor? := ci }))) := by
                  simp [RcCtx.consumeN, hroot', i', show 1 ≤ n - 1 by omega]
                have hdt' : (Γ'.set y ((Mode.obj? (n - 1 - 1) b).map ({ mode := ·, ty, ctor? := ci }))).DropsTo
                    (Γ₂.set y ((Mode.obj? (n₂ - 1) b₂).map ({ mode := ·, ty := ty₂, ctor? := c₂ }))) := by
                  intro z
                  show DropPt _ _
                  by_cases ez : z = y
                  · rw [ez]
                    simp only [RcCtx.set, ↓reduceIte, show n₂ - 1 = n - 1 - 1 by omega, obj?_eq]
                    rcases hb2 with rfl | ⟨-, rfl⟩
                    · by_cases h0 : n - 1 - 1 = 0 ∧ b₂ = none
                      · simp [h0, DropPt]
                      · simp only [h0, ↓reduceIte, Option.map_some]
                        exact dropPt_obj_same hty hct (fun h => by cases h)
                    · by_cases h0 : n - 1 - 1 = 0
                      · simp only [h0, and_true, ↓reduceIte, Option.map_none]
                        by_cases hb : b = none <;> simp [hb, DropPt]
                      · simp only [h0, false_and, ↓reduceIte, Option.map_some]
                        exact dropPt_obj_unback hty hct (fun h => by cases h) (by omega)
                  · simp only [Γ', RcCtx.set, ez, ↓reduceIte, dp.eqOff z ez]; exact dropPt_refl _
                refine ⟨Γ, Γ', .refl Γ, dp.wf, fun _ => ⟨_, hroot, hobj (by simp)⟩,
                  hconsΓ, hwf', {
                    wf := hwf'
                    disj := disj_of_consumeArg dp.disj hconsΓ
                    eqOff := fun z hz => by simp [Γ', RcCtx.set, hz, dp.eqOff z hz]
                    tokEq := dp.tokEq
                    fldEq := dp.fldEq
                    boolEq := dp.boolEq
                    ptrLe := dp.ptrLe
                    decEx := ⟨i', _, hroot', hcons', hdt', hwf₂', hchk, fun _ => hobj (by simp), ho⟩
                  }⟩
              · cases hc
      · cases hm
  · -- `y ≠ root`: `Γ y = Γ₂ y`. First drop `root`'s backing if `Γ₂' root` doesn't keep backing.
    have hyEq : Γ y = Γ₂ y := dp.eqOff y eyr
    let dropRootBack : Bool :=
      match Γ₂' root with
      | some i₂ => match i₂.mode with | .obj _ _ (some _) => false | _ => true
      | none => true
    let Γ_pre : RcCtx :=
      match Γ root with
      | some ir =>
        match ir.mode with
        | .obj n _ (some _) =>
          if dropRootBack then Γ.set root (some { ir with mode := .obj n false none }) else Γ
        | _ => Γ
      | none => Γ
    have hΓ_pre_ne : ∀ z, z ≠ root → Γ_pre z = Γ z := fun z hz => by
      simp only [Γ_pre, hroot]
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | obj n e b => cases b with | none => rfl | some ps => split <;> simp [RcCtx.set, hz]
      | _ => rfl
    have hdrops_pre : Γ.DropsTo Γ_pre := by
      simp only [Γ_pre, hroot]
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | obj n e b =>
        cases b with
        | none => exact .refl Γ
        | some ps =>
          by_cases hdb : dropRootBack = true
          · simp only [hdb, ↓reduceIte]
            simp only [RcCtx.consumeN, hroot] at hm
            split at hm
            · rename_i hn
              intro z
              show DropPt _ _
              by_cases ez : z = root
              · rw [ez]; simp only [RcCtx.set, ↓reduceIte, hroot]
                exact dropPt_obj_dropBack (by omega)
              · simp only [RcCtx.set, ez, ↓reduceIte]; exact dropPt_refl _
            · cases hm
          · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact .refl Γ
      | _ => exact .refl Γ
    have hwf_pre : Γ_pre.WF := by
      simp only [Γ_pre, hroot]
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | obj n e b =>
        cases b with
        | none => exact dp.wf
        | some ps =>
          by_cases hdb : dropRootBack = true
          · simp only [hdb, ↓reduceIte]
            exact wf_set_same_live dp.wf hroot trivial rfl fun _ _ _ hpm => by cases hpm
          · simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact dp.wf
      | _ => exact dp.wf
    have hcons_pre : ∃ Γ_pre', Γ_pre.consumeArg (.fvar y) = some Γ_pre' ∧
        (∀ z, z ≠ root → Γ_pre' z = Γ₂' z) ∧ Γ_pre' root = Γ_pre root := by
      have hy_pre : Γ_pre y = Γ₂ y := by rw [hΓ_pre_ne y eyr, hyEq]
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy_pre] at hc ⊢
      cases h2y : Γ₂ y with
      | none => rw [h2y] at hc; cases hc
      | some iy =>
        rw [h2y] at hc
        rcases iy with ⟨my, tyy, cy⟩
        cases my with
        | nonref | persistent =>
          cases hc
          exact ⟨Γ_pre, rfl, fun z hz => by rw [hΓ_pre_ne z hz, dp.eqOff z hz], rfl⟩
        | token => cases hc
        | obj ny ey by_ =>
          simp only at hc ⊢
          split at hc
          · rename_i hle
            simp only [hle, ↓reduceIte]
            cases hc
            refine ⟨_, rfl, fun z hz => ?_, by simp [RcCtx.set, Ne.symm eyr]⟩
            by_cases ezy : z = y
            · subst ezy; simp [RcCtx.set]
            · simp [RcCtx.set, ezy, hΓ_pre_ne z hz, dp.eqOff z hz]
          · cases hc
    obtain ⟨Γ_pre', hcons_eq, heqOff', hroot_eq'⟩ := hcons_pre
    have hwf_pre' : Γ_pre'.WF := by
      intro z iz nz ez ps hz hmz p hp
      have hlive_root : ∀ j₂, Γ₂' root = some j₂ → j₂.IsLive → ¬ IsIgnoredTy j₂.ty →
          ∃ j, Γ_pre' root = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
        intro j₂ hj₂ _ hjig₂
        have h2r : Γ₂ root = some j₂ := by rwa [← consumeArg_ne hc (Ne.symm eyr)]
        have hdt := hd root; rw [h2r] at hdt
        rw [hroot_eq']
        simp only [Γ_pre, hroot]
        rcases i with ⟨mi, ty, ci⟩
        cases mi with
        | token => obtain ⟨-, -, rfl⟩ := hm; simp [RcCtx.set] at hdt
        | nonref => obtain ⟨-, -, -, rfl⟩ := hm; rw [hroot] at hdt; exact ⟨⟨.nonref, ty, ci⟩, hroot, trivial, hdt.1 ▸ hjig₂⟩
        | persistent => simp only [RcCtx.consumeN, hroot] at hm; cases hm; rw [hroot] at hdt; exact ⟨⟨.persistent, ty, ci⟩, hroot, trivial, hdt.1 ▸ hjig₂⟩
        | obj n e b =>
          simp only [RcCtx.consumeN, hroot] at hm
          split at hm
          · cases hm
            simp only [RcCtx.set, ↓reduceIte] at hdt
            cases hmo : Mode.obj? (n - 1) b with
            | none => rw [hmo] at hdt; exact hdt.elim
            | some _ =>
              rw [hmo] at hdt
              cases b with
              | none => exact ⟨⟨.obj n e none, ty, ci⟩, hroot, trivial, hdt.1 ▸ hjig₂⟩
              | some qs =>
                by_cases hdb : dropRootBack = true
                · exact ⟨⟨.obj n false none, ty, ci⟩, by simp [hdb, RcCtx.set], trivial, hdt.1 ▸ hjig₂⟩
                · exact ⟨⟨.obj n e (some qs), ty, ci⟩, by simp [hdb, hroot], trivial, hdt.1 ▸ hjig₂⟩
          · cases hm
      by_cases ezr : z = root
      · rw [ezr, hroot_eq'] at hz
        simp only [Γ_pre, hroot] at hz
        rcases i with ⟨mi, ty, ci⟩
        cases mi with
        | nonref | persistent | token =>
          simp only [hroot, Option.some.injEq] at hz; subst hz; cases hmz
        | obj n e b =>
          cases b with
          | none => simp only [hroot, Option.some.injEq] at hz; subst hz; cases hmz
          | some qs =>
            by_cases hdb : dropRootBack = true
            · simp only [hdb, ↓reduceIte, RcCtx.set, Option.some.injEq] at hz; subst hz; cases hmz
            · simp only [hdb, Bool.false_eq_true, ↓reduceIte, hroot, Option.some.injEq] at hz
              subst hz
              simp only [Mode.obj.injEq, Option.some.injEq] at hmz
              obtain ⟨-, -, hqps⟩ := hmz
              subst hqps
              cases h2r : Γ₂' root with
              | none => simp [dropRootBack, h2r] at hdb
              | some i₂ =>
                cases hm₂ : i₂.mode with
                | nonref | persistent | token => simp [dropRootBack, h2r, hm₂] at hdb
                | obj n₂ e₂ b₂ =>
                  cases b₂ with
                  | none => simp [dropRootBack, h2r, hm₂] at hdb
                  | some qs₂ =>
                    have hqeq : qs₂ = qs := by
                      have h2r' : Γ₂ root = some i₂ := by rwa [← consumeArg_ne hc (Ne.symm eyr)]
                      have hdt := hd root; rw [h2r'] at hdt
                      simp only [RcCtx.consumeN, hroot] at hm
                      split at hm
                      · cases hm
                        have hobj_ps : Mode.obj? (n - 1) (some qs) = some (.obj (n - 1) false (some qs)) := by
                          simp [obj?_eq]
                        simp only [RcCtx.set, ↓reduceIte, hobj_ps, Option.map_some] at hdt
                        obtain ⟨-, -, hmd⟩ := hdt
                        rw [hm₂] at hmd
                        rcases hmd.2.2 with heq | ⟨-, hnone⟩
                        · cases heq; rfl
                        · cases hnone
                      · cases hm
                    subst hqeq
                    obtain ⟨j, hj, hjl, hjig⟩ := hwf₂' root i₂ n₂ e₂ qs₂ h2r hm₂ p hp
                    by_cases epr : p = root
                    · rw [epr] at hj ⊢; exact hlive_root j hj hjl hjig
                    · exact ⟨j, by rw [heqOff' p epr]; exact hj, hjl, hjig⟩
      · rw [heqOff' z ezr] at hz
        obtain ⟨j, hj, hjl, hjig⟩ := hwf₂' z iz nz ez ps hz hmz p hp
        by_cases epr : p = root
        · rw [epr] at hj ⊢; exact hlive_root j hj hjl hjig
        · exact ⟨j, by rw [heqOff' p epr]; exact hj, hjl, hjig⟩
    have hdp' : DecPrem Γ_pre' X root dchk dobjs? Γ₂' X₂ := by
      refine {
        wf := hwf_pre'
        disj := disj_of_consumeArg (disj_of_drops dp.disj hdrops_pre (.refl X)) hcons_eq
        eqOff := heqOff'
        tokEq := dp.tokEq
        fldEq := dp.fldEq
        boolEq := dp.boolEq
        ptrLe := dp.ptrLe
        decEx := ?_
      }
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | token =>
        obtain ⟨rfl, rfl, hΓ₁⟩ := hm
        rw [hΓ₁] at hd
        have hrr : Γ_pre' root = some ⟨.token, ty, ci⟩ := by rw [hroot_eq']; simp [Γ_pre, hroot]
        refine ⟨⟨.token, ty, ci⟩, Γ_pre'.set root none, hrr, ⟨rfl, rfl, rfl⟩, ?_, hwf₂', hchk, hobj, ho⟩
        intro z
        by_cases ez : z = root
        · rw [ez]
          have hdt := hd root; simp [RcCtx.set] at hdt
          have h2eq : Γ₂' root = Γ₂ root := consumeArg_ne hc (Ne.symm eyr)
          rw [h2eq]; cases h2 : Γ₂ root with
          | none => simp [RcCtx.set]
          | some _ => rw [h2] at hdt; exact hdt.elim
        · simp only [RcCtx.set, ez, ↓reduceIte, heqOff' z ez]; exact dropPt_refl _
      | nonref =>
        obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm
        rw [hΓ₁] at hd
        have hrr : Γ_pre' root = some ⟨.nonref, ty, ci⟩ := by rw [hroot_eq']; simp [Γ_pre, hroot]
        refine ⟨⟨.nonref, ty, ci⟩, Γ_pre', hrr, ⟨hio, rfl, rfl, rfl⟩, ?_, hwf₂', hchk, hobj, ho⟩
        intro z
        by_cases ez : z = root
        · rw [ez, hrr, consumeArg_ne hc (Ne.symm eyr)]; have hdt := hd root; rwa [hroot] at hdt
        · rw [heqOff' z ez]; exact dropPt_refl _
      | persistent =>
        simp only [RcCtx.consumeN, hroot] at hm; cases hm
        have hrr : Γ_pre' root = some ⟨.persistent, ty, ci⟩ := by rw [hroot_eq']; simp [Γ_pre, hroot]
        refine ⟨⟨.persistent, ty, ci⟩, Γ_pre', hrr, by simp [RcCtx.consumeN, hrr], ?_, hwf₂', hchk, hobj, ho⟩
        intro z
        by_cases ez : z = root
        · rw [ez, hrr, consumeArg_ne hc (Ne.symm eyr)]; have hdt := hd root; rwa [hroot] at hdt
        · rw [heqOff' z ez]; exact dropPt_refl _
      | obj n e b =>
        simp only [RcCtx.consumeN, hroot] at hm
        split at hm
        · rename_i hn
          cases hm
          have h2eq : Γ₂' root = Γ₂ root := consumeArg_ne hc (Ne.symm eyr)
          cases b with
          | none =>
            have hrr : Γ_pre' root = some ⟨.obj n e none, ty, ci⟩ := by rw [hroot_eq']; simp [Γ_pre, hroot]
            refine ⟨⟨.obj n e none, ty, ci⟩,
              Γ_pre'.set root ((Mode.obj? (n - 1) none).map ({ mode := ·, ty, ctor? := ci })),
              hrr, by simp [RcCtx.consumeN, hrr, hn], ?_, hwf₂', hchk, hobj, ho⟩
            intro z
            by_cases ez : z = root
            · rw [ez, h2eq]; have hdt := hd root; simp only [RcCtx.set, ↓reduceIte] at hdt ⊢; exact hdt
            · simp only [RcCtx.set, ez, ↓reduceIte, heqOff' z ez]; exact dropPt_refl _
          | some qs =>
            by_cases hdb : dropRootBack = true
            · have hrr : Γ_pre' root = some ⟨.obj n false none, ty, ci⟩ := by
                rw [hroot_eq']; simp [Γ_pre, hroot, hdb]
              refine ⟨⟨.obj n false none, ty, ci⟩,
                Γ_pre'.set root ((Mode.obj? (n - 1) none).map ({ mode := ·, ty, ctor? := ci })),
                hrr, by simp [RcCtx.consumeN, hrr, hn], ?_, hwf₂', hchk, fun _ => hobj (by simp), ho⟩
              intro z
              show DropPt _ _
              by_cases ez : z = root
              · rw [ez]
                have hdt := hd root
                simp only [RcCtx.set, ↓reduceIte] at hdt ⊢
                rw [← h2eq] at hdt
                have hobj_qs : Mode.obj? (n - 1) (some qs) = some (.obj (n - 1) false (some qs)) := by
                  simp [obj?_eq]
                rw [hobj_qs, Option.map_some] at hdt
                cases h2 : Γ₂' root with
                | none =>
                  rw [h2] at hdt
                  have hn1 : n - 1 = 0 := hdt
                  simp [obj?_eq, hn1, DropPt]
                | some i₂ =>
                  rw [h2] at hdt
                  obtain ⟨hty, hct, hmd⟩ := hdt
                  cases hm₂ : i₂.mode with
                  | nonref | persistent | token => rw [hm₂] at hmd; exact hmd.elim
                  | obj n₂ e₂ b₂ =>
                    cases b₂ with
                    | some _ => simp [dropRootBack, h2, hm₂] at hdb
                    | none =>
                      rw [hm₂] at hmd
                      obtain ⟨rfl, he₂, hb₂⟩ := hmd
                      rcases hb₂ with hfalse | ⟨hpos, -⟩
                      · cases hfalse
                      · have hobj_n : Mode.obj? (n - 1) none = some (.obj (n - 1) false none) := by
                          simp [obj?_eq, Nat.ne_of_gt hpos]
                        rw [hobj_n, Option.map_some]
                        rcases i₂ with ⟨m₂, ty₂, c₂⟩
                        simp only at hm₂; subst hm₂
                        exact dropPt_obj_same hty hct he₂
              · simp only [RcCtx.set, ez, ↓reduceIte, heqOff' z ez]; exact dropPt_refl _
            · have hrr : Γ_pre' root = some ⟨.obj n e (some qs), ty, ci⟩ := by
                rw [hroot_eq']; simp [Γ_pre, hroot, hdb]
              refine ⟨⟨.obj n e (some qs), ty, ci⟩,
                Γ_pre'.set root ((Mode.obj? (n - 1) (some qs)).map ({ mode := ·, ty, ctor? := ci })),
                hrr, by simp [RcCtx.consumeN, hrr, hn], ?_, hwf₂', hchk, hobj, ho⟩
              intro z
              by_cases ez : z = root
              · rw [ez, h2eq]; have hdt := hd root; simp only [RcCtx.set, ↓reduceIte] at hdt ⊢; exact hdt
              · simp only [RcCtx.set, ez, ↓reduceIte, heqOff' z ez]; exact dropPt_refl _
        · cases hm
    exact ⟨Γ_pre, Γ_pre', hdrops_pre, hwf_pre,
      fun harg => by
        obtain ⟨iy, hiy, hobjy⟩ := harg
        exact ⟨iy, by rw [hΓ_pre_ne y eyr, hyEq]; exact hiy, hobjy⟩,
      hcons_eq, hwf_pre', hdp'⟩

private theorem decPrem_leak {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {root y : FVarId} {dchk : Bool} {dobjs? : Option Nat}
    {Γ₂ Γ₂' : RcCtx} {X₂ : TokCtx} {c_out : Code .impure}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (hc : Γ₂.consumeArg (.fvar y) = some Γ₂') (hwf₂' : Γ₂'.WF)
    (ih : ∀ {Γ' X'}, DecPrem Γ' X' root dchk dobjs? Γ₂' X₂ → RcTypedTok S retTy rl? J Γ' X' c_out) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  obtain ⟨Γ_pre, Γ_pre', hd_pre, hwf_pre, -, hc_pre, hwf_pre', dp'⟩ := decPrem_consume dp hc hwf₂'
  exact .weaken hd_pre hwf_pre (.refl X) (.leak hc_pre hwf_pre' (ih dp'))

private theorem decPrem_cover {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {root t y : FVarId} {ti : TokInfo} {j : Nat}
    {dchk : Bool} {dobjs? : Option Nat} {Γ₂ Γ₂' : RcCtx} {X₂ : TokCtx} {c_out : Code .impure}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (htok : X₂.toks t = some ti) (hfl : ti.flag = none) (hfld : X₂.flds y = some (t, j))
    (harg : Γ₂.ArgObj (.fvar y)) (hc : Γ₂.consumeArg (.fvar y) = some Γ₂') (hwf₂' : Γ₂'.WF)
    (ih : ∀ {Γ' X'}, DecPrem Γ' X' root dchk dobjs? Γ₂'
      (((X₂.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) →
      RcTypedTok S retTy rl? J Γ' X' c_out) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  obtain ⟨Γ_pre, Γ_pre', hd_pre, hwf_pre, harg_pre, hc_pre, hwf_pre', dp'⟩ :=
    decPrem_consume dp hc hwf₂'
  let X' := ((X.clearFld t j).setFld t none).setTok t
    (some { ti with garbage := ti.garbage.filter (· ≠ j) })
  have hdisj' : Disj Γ_pre' X' := by
    intro z hz
    have := dp'.disj z hz
    by_cases ezt : z = t
    · rw [ezt] at hz
      have hnone : Γ_pre' t = none := by
        cases h : Γ_pre' t with
        | none => rfl
        | some _ => have := dp'.disj t (by simp [h]); rw [dp.tokEq, htok] at this; cases this
      rw [hnone] at hz; cases hz
    · simpa [X', TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ezt] using this
  have dp'' : DecPrem Γ_pre' X' root dchk dobjs? Γ₂'
      (((X₂.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := {
    wf := dp'.wf
    disj := hdisj'
    eqOff := dp'.eqOff
    tokEq := by funext z; simp [X', TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, dp.tokEq]
    fldEq := by funext z; simp [X', TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, dp.fldEq]
    boolEq := dp.boolEq
    ptrLe := dp.ptrLe
    decEx := dp'.decEx
  }
  exact .weaken hd_pre hwf_pre (.refl X)
    (.cover (dp.tokEq.symm ▸ htok) hfl (dp.fldEq.symm ▸ hfld) (harg_pre harg) hc_pre hwf_pre'
      (ih dp''))

private theorem decPrem_reback {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {root z p : FVarId} {j n np : Nat} {e ep : Bool}
    {b : Option (List FVarId)} {iz ip : VarInfo} {dchk : Bool} {dobjs? : Option Nat}
    {Γ₂ : RcCtx} {X₂ : TokCtx} {c_out : Code .impure}
    (dp : DecPrem Γ X root dchk dobjs? Γ₂ X₂)
    (hfld : X₂.flds z = some (p, j)) (hzp : z ≠ p)
    (hz : Γ₂ z = some iz) (hzm : iz.mode = .obj n e b)
    (hp : Γ₂ p = some ip) (hpm : ip.mode = .obj np ep none) (hig : ¬ IsIgnoredTy ip.ty)
    (ih : ∀ {Γ' X'}, DecPrem Γ' X' root dchk dobjs?
      (Γ₂.set z (some { iz with mode := .obj n false (some [p]) })) X₂ →
      RcTypedTok S retTy rl? J Γ' X' c_out) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  obtain ⟨i, Γ₁, hroot, hm, hd, hwf₂, hchk, hobj, ho⟩ := dp.decEx
  have hwf₂' : (Γ₂.set z (some { iz with mode := .obj n false (some [p]) })).WF :=
    wf_set_reback hwf₂ hz hzp hp hpm hig
  by_cases ezr : z = root
  · subst ezr
    rcases i with ⟨mi, ty, ci⟩
    cases mi with
    | token =>
      obtain ⟨-, -, rfl⟩ := hm
      have hdt := hd z; simp [RcCtx.set, hz] at hdt
    | nonref =>
      obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm
      rw [hΓ₁] at hd
      have hdt := hd z; rw [hroot, hz] at hdt
      obtain ⟨hty, hct, hmd⟩ := hdt
      rw [hzm] at hmd
      refine ih {
        wf := dp.wf
        disj := dp.disj
        eqOff := fun w hw => by simp [RcCtx.set, hw, dp.eqOff w hw]
        tokEq := dp.tokEq
        fldEq := dp.fldEq
        boolEq := dp.boolEq
        ptrLe := dp.ptrLe
        decEx := ⟨⟨.nonref, ty, ci⟩, Γ, hroot, ⟨hio, rfl, rfl, rfl⟩, ?_, hwf₂', hchk, hobj, ho⟩
      }
      intro w
      show DropPt _ _
      by_cases ezw : w = z
      · rw [ezw, hroot]; simp only [RcCtx.set, ↓reduceIte]
        exact dropPt_nonref_obj hty hct hmd.1 fun h => by cases h
      · simp only [RcCtx.set, ezw, ↓reduceIte]; exact hd w
    | persistent =>
      simp only [RcCtx.consumeN, hroot] at hm; cases hm
      have hdt := hd z; rw [hroot, hz] at hdt; obtain ⟨-, -, hmd⟩ := hdt; rw [hzm] at hmd; exact hmd.elim
    | obj m er br =>
      simp only [RcCtx.consumeN, hroot] at hm
      split at hm
      · rename_i hm1
        cases hm
        have hpΓ : Γ p = some ip := by rw [dp.eqOff p (Ne.symm hzp), hp]
        let Γ' := Γ.set z (some ⟨.obj m false (some [p]), ty, ci⟩)
        have hwf' : Γ'.WF := wf_set_reback dp.wf hroot hzp hpΓ hpm hig
        have hroot' : Γ' z = some ⟨.obj m false (some [p]), ty, ci⟩ := by simp [Γ']
        have hcons' : Γ'.consumeN z 1 =
            some (Γ'.set z ((Mode.obj? (m - 1) (some [p])).map ({ mode := ·, ty, ctor? := ci }))) := by
          simp [RcCtx.consumeN, hroot', hm1]
        have hdt' : (Γ'.set z ((Mode.obj? (m - 1) (some [p])).map ({ mode := ·, ty, ctor? := ci }))).DropsTo
            (Γ₂.set z (some { iz with mode := .obj n false (some [p]) })) := by
          intro w
          show DropPt _ _
          by_cases ezw : w = z
          · rw [ezw]
            have hdt := hd z; simp only [RcCtx.set, ↓reduceIte, hz] at hdt
            cases hmo : Mode.obj? (m - 1) br with
            | none => rw [hmo] at hdt; exact hdt.elim
            | some m₁ =>
              rw [hmo] at hdt
              have hm₁ : m₁ = .obj (m - 1) false br := by
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm₁
              obtain ⟨hty, hct, hmd⟩ := hdt
              rw [hzm] at hmd
              have hobj_p : Mode.obj? (m - 1) (some [p]) = some (.obj (m - 1) false (some [p])) := by
                simp [obj?_eq]
              simp only [RcCtx.set, ↓reduceIte, hobj_p, Option.map_some]
              have hne_n : n = m - 1 := hmd.1
              subst hne_n
              exact dropPt_obj_same hty hct (fun h => by cases h)
          · simp only [Γ', RcCtx.set, ezw, ↓reduceIte, dp.eqOff w ezw]; exact dropPt_refl _
        exact .reback (dp.fldEq.symm ▸ hfld) hzp hroot rfl hpΓ hpm hig (ih {
          wf := hwf'
          disj := disj_of_set_some dp.disj (dp.disj z (by simp [hroot]))
          eqOff := fun w hw => by simp [RcCtx.set, hw, dp.eqOff w hw]
          tokEq := dp.tokEq
          fldEq := dp.fldEq
          boolEq := dp.boolEq
          ptrLe := dp.ptrLe
          decEx := ⟨⟨.obj m false (some [p]), ty, ci⟩, _, hroot', hcons', hdt', hwf₂',
            hchk, fun _ => hobj (by simp), ho⟩
        })
      · cases hm
  · by_cases epr : p = root
    · subst epr
      have hzΓ : Γ z = some iz := by rw [dp.eqOff z ezr, hz]
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | token =>
        obtain ⟨-, -, rfl⟩ := hm
        have hdt := hd p; simp [RcCtx.set, hp] at hdt
      | persistent =>
        simp only [RcCtx.consumeN, hroot] at hm; cases hm
        have hdt := hd p; rw [hroot, hp] at hdt; obtain ⟨-, -, hmd⟩ := hdt; rw [hpm] at hmd; exact hmd.elim
      | nonref =>
        obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm
        rw [hΓ₁] at hd
        have hdt := hd p; rw [hroot, hp] at hdt
        obtain ⟨hty, hct, hmd⟩ := hdt
        rw [hpm] at hmd
        obtain ⟨hpr, hep, hpos⟩ := hmd
        let Γw := Γ.set p (some ⟨.obj (np + 1) false none, ty, ci⟩)
        have hdw : Γ.DropsTo Γw := by
          intro w
          show DropPt _ _
          by_cases ewp : w = p
          · rw [ewp, hroot]; simp only [Γw, RcCtx.set, ↓reduceIte]
            exact dropPt_nonref_obj rfl (.inr rfl) hpr fun _ => by omega
          · simp only [Γw, RcCtx.set, ewp, ↓reduceIte]; exact dropPt_refl _
        have hwfw : Γw.WF := wf_set_same_live dp.wf hroot trivial rfl (fun _ _ _ h => by cases h)
        have hpΓw : Γw p = some ⟨.obj (np + 1) false none, ty, ci⟩ := by simp [Γw]
        have hzΓw : Γw z = some iz := by simpa [Γw, RcCtx.set, ezr] using hzΓ
        let Γ' := Γw.set z (some { iz with mode := .obj n false (some [p]) })
        have hwf' : Γ'.WF := wf_set_reback hwfw hzΓw hzp hpΓw rfl (hty ▸ hig)
        have hroot' : Γ' p = some ⟨.obj (np + 1) false none, ty, ci⟩ := by
          simpa [Γ', RcCtx.set, Ne.symm ezr] using hpΓw
        have hcons' : Γ'.consumeN p 1 =
            some (Γ'.set p (some ⟨.obj np false none, ty, ci⟩)) := by
          simp [RcCtx.consumeN, hroot', obj?_eq, Nat.ne_of_gt (hpos rfl)]
        have hdt' : (Γ'.set p (some ⟨.obj np false none, ty, ci⟩)).DropsTo
            (Γ₂.set z (some { iz with mode := .obj n false (some [p]) })) := by
          intro w
          show DropPt _ _
          by_cases ewp : w = p
          · rw [ewp]; simp only [RcCtx.set, ↓reduceIte, Ne.symm ezr, hp]
            rcases ip with ⟨mp, typ, cp⟩
            simp only at hpm hty hct; subst hpm; subst hep
            exact dropPt_obj_same hty hct (fun h => by cases h)
          · by_cases ewz : w = z
            · rw [ewz]; simp only [Γ', RcCtx.set, ↓reduceIte, ezr]; exact dropPt_refl _
            · simp only [Γ', Γw, RcCtx.set, ewp, ewz, ↓reduceIte, dp.eqOff w ewp]; exact dropPt_refl _
        exact .weaken hdw hwfw (.refl X)
          (.reback (dp.fldEq.symm ▸ hfld) hzp hzΓw hzm hpΓw rfl (hty ▸ hig) (ih {
            wf := hwf'
            disj := disj_of_set_some (disj_of_drops dp.disj hdw (.refl X)) (dp.disj z (by simp [hzΓ]))
            eqOff := fun w hw => by
              by_cases ewz : w = z
              · subst ewz; simp [RcCtx.set]
              · simp [Γw, RcCtx.set, hw, ewz, dp.eqOff w hw]
            tokEq := dp.tokEq
            fldEq := dp.fldEq
            boolEq := dp.boolEq
            ptrLe := dp.ptrLe
            decEx := ⟨⟨.obj (np + 1) false none, ty, ci⟩, _, hroot', hcons', hdt', hwf₂',
              (fun h => by cases h), (fun _ => hio), (fun _ h => by cases h)⟩
          }))
      | obj m er br =>
        simp only [RcCtx.consumeN, hroot] at hm
        split at hm
        · rename_i hm1
          cases hm
          have hdt := hd p; simp only [RcCtx.set, ↓reduceIte, hp] at hdt
          cases hmo : Mode.obj? (m - 1) br with
          | none => rw [hmo] at hdt; exact hdt.elim
          | some m₁ =>
            rw [hmo] at hdt
            have hm₁ : m₁ = .obj (m - 1) false br := by
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
            subst hm₁
            obtain ⟨hty, hct, hmd⟩ := hdt
            rw [hpm] at hmd
            obtain ⟨hnp, hep, hbr⟩ := hmd
            let Γw := Γ.set p (some ⟨.obj m false none, ty, ci⟩)
            have hdw : Γ.DropsTo Γw := by
              intro w
              show DropPt _ _
              by_cases ewp : w = p
              · rw [ewp, hroot]; simp only [Γw, RcCtx.set, ↓reduceIte]
                exact dropPt_obj_dropBack (by omega)
              · simp only [Γw, RcCtx.set, ewp, ↓reduceIte]; exact dropPt_refl _
            have hwfw : Γw.WF := wf_set_same_live dp.wf hroot trivial rfl (fun _ _ _ h => by cases h)
            have hpΓw : Γw p = some ⟨.obj m false none, ty, ci⟩ := by simp [Γw]
            have hzΓw : Γw z = some iz := by simpa [Γw, RcCtx.set, ezr] using hzΓ
            let Γ' := Γw.set z (some { iz with mode := .obj n false (some [p]) })
            have hwf' : Γ'.WF := wf_set_reback hwfw hzΓw hzp hpΓw rfl (hty ▸ hig)
            have hroot' : Γ' p = some ⟨.obj m false none, ty, ci⟩ := by
              simpa [Γ', RcCtx.set, Ne.symm ezr] using hpΓw
            have hcons' : Γ'.consumeN p 1 =
                some (Γ'.set p ((Mode.obj? (m - 1) none).map ({ mode := ·, ty, ctor? := ci }))) := by
              simp [RcCtx.consumeN, hroot', hm1]
            have hdt' : (Γ'.set p ((Mode.obj? (m - 1) none).map ({ mode := ·, ty, ctor? := ci }))).DropsTo
                (Γ₂.set z (some { iz with mode := .obj n false (some [p]) })) := by
              intro w
              show DropPt _ _
              by_cases ewp : w = p
              · rw [ewp]
                simp only [RcCtx.set, ↓reduceIte, Ne.symm ezr, hp]
                rcases ip with ⟨mp, typ, cp⟩
                simp only at hpm hty hct; subst hpm
                subst hnp
                rcases hbr with hbr_eq | ⟨hpos, -⟩
                · subst hbr_eq
                  rw [hmo, Option.map_some]
                  exact dropPt_obj_same hty hct hep
                · have hobj_n : Mode.obj? (m - 1) none = some (.obj (m - 1) false none) := by
                    simp [obj?_eq, Nat.ne_of_gt hpos]
                  rw [hobj_n, Option.map_some]
                  exact dropPt_obj_same hty hct hep
              · by_cases ewz : w = z
                · rw [ewz]; simp only [Γ', RcCtx.set, ↓reduceIte, ezr]; exact dropPt_refl _
                · simp only [Γ', Γw, RcCtx.set, ewp, ewz, ↓reduceIte, dp.eqOff w ewp]; exact dropPt_refl _
            exact .weaken hdw hwfw (.refl X)
              (.reback (dp.fldEq.symm ▸ hfld) hzp hzΓw hzm hpΓw rfl (hty ▸ hig) (ih {
                wf := hwf'
                disj := disj_of_set_some (disj_of_drops dp.disj hdw (.refl X)) (dp.disj z (by simp [hzΓ]))
                eqOff := fun w hw => by
                  by_cases ewz : w = z
                  · subst ewz; simp [RcCtx.set]
                  · simp [Γw, RcCtx.set, hw, ewz, dp.eqOff w hw]
                tokEq := dp.tokEq
                fldEq := dp.fldEq
                boolEq := dp.boolEq
                ptrLe := dp.ptrLe
                decEx := ⟨⟨.obj m false none, ty, ci⟩, _, hroot', hcons', hdt', hwf₂',
                  hchk, fun _ => hobj (by simp), ho⟩
              }))
        · cases hm
    · -- `z ≠ root` and `p ≠ root`: `reback` applies directly on `Γ`!
      have hzΓ : Γ z = some iz := by rw [dp.eqOff z ezr, hz]
      have hpΓ : Γ p = some ip := by rw [dp.eqOff p epr, hp]
      let Γ' := Γ.set z (some { iz with mode := .obj n false (some [p]) })
      have hwf' : Γ'.WF := wf_set_reback dp.wf hzΓ hzp hpΓ hpm hig
      have hroot' : Γ' root = some i := by simpa [Γ', RcCtx.set, Ne.symm ezr] using hroot
      refine .reback (dp.fldEq.symm ▸ hfld) hzp hzΓ hzm hpΓ hpm hig (ih {
        wf := hwf'
        disj := disj_of_set_some dp.disj (dp.disj z (by simp [hzΓ]))
        eqOff := fun w hw => by
          by_cases ewz : w = z
          · subst ewz; simp [RcCtx.set]
          · simp [RcCtx.set, ewz, dp.eqOff w hw]
        tokEq := dp.tokEq
        fldEq := dp.fldEq
        boolEq := dp.boolEq
        ptrLe := dp.ptrLe
        decEx := ?_
      })
      refine ⟨i, Γ₁.set z (some { iz with mode := .obj n false (some [p]) }), hroot', ?_,
        set_dropsTo hd, hwf₂', hchk, hobj, ho⟩
      rcases i with ⟨mi, ty, ci⟩
      cases mi with
      | token =>
        obtain ⟨rfl, rfl, hΓ₁⟩ := hm
        rw [hΓ₁]
        refine ⟨rfl, rfl, ?_⟩
        funext w; by_cases e1 : w = root
        · subst e1; simp [RcCtx.set, Ne.symm ezr]
        · by_cases e2 : w = z <;> simp [RcCtx.set, e1, e2, ezr]
      | nonref => obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm; rw [hΓ₁]; exact ⟨hio, rfl, rfl, rfl⟩
      | persistent =>
        simp only [RcCtx.consumeN, hroot] at hm; cases hm
        change Γ'.consumeN root 1 = some Γ'
        simp [RcCtx.consumeN, hroot']
      | obj m er br =>
        simp only [RcCtx.consumeN, hroot] at hm
        split at hm
        · rename_i hm1
          cases hm
          change Γ'.consumeN root 1 = _
          simp only [RcCtx.consumeN, hroot', hm1, ↓reduceIte, Option.some.injEq]
          funext w; by_cases e1 : w = root
          · subst e1; simp [Γ', RcCtx.set, Ne.symm ezr]
          · by_cases e2 : w = z <;> simp [Γ', RcCtx.set, e1, e2, ezr]
        · cases hm

/-- Strips structural rules before `dec root 1 dchk false dobjs? c_in`, then invokes `hcore`
with `DecPrem`. -/
private theorem dec_strip_outer {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {root : FVarId} {dchk : Bool} {dobjs? : Option Nat} {c_in c_out : Code .impure} {hdec}
    (hcore : ∀ {J' Γ' X' Γ₂ X₂},
      DecPrem Γ' X' root dchk dobjs? Γ₂ X₂ →
      RcTypedTok S retTy rl? J' Γ₂ X₂ c_in →
      RcTypedTok S retTy rl? J' Γ' X' c_out)
    (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.dec root 1 dchk false dobjs? c_in hdec)) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  generalize hc : Code.dec root 1 dchk false dobjs? c_in hdec = code at h
  induction h generalizing c_in with
  | weaken hd hwf hX _ ih =>
    exact .weaken hd hwf hX (ih hcore (disj_of_drops hdisj hd hX) hc)
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih hcore hdisj hc)
  | @cover J_ Γ_ X_ t ti j y Γ₁ c_ htok hfl hfld harg hcons hwf _ ih =>
    have hdisj' : Disj Γ₁ (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := by
      intro z hz
      have h1 := disj_of_consumeArg hdisj hcons z hz
      by_cases ezt : z = t
      · rw [ezt] at hz
        have hnone : Γ₁ t = none := by
          cases h' : Γ₁ t with
          | none => rfl
          | some _ => have := disj_of_consumeArg hdisj hcons t (by simp [h']); rw [htok] at this; cases this
        rw [hnone] at hz; cases hz
      · simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ezt] using h1
    exact .cover htok hfl hfld harg hcons hwf (ih hcore hdisj' hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
    have hdisj' : Disj (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
      intro z hz
      by_cases ezt : z = t
      · subst ezt; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, ezt, ↓reduceIte]
        exact hdisj z (by simpa [RcCtx.set, ezt] using hz)
    exact .convert htok hfl hgarb hnone hpr (ih hcore hdisj' hc)
  | leak hcons hwf _ ih =>
    exact .leak hcons hwf (ih hcore (disj_of_consumeArg hdisj hcons) hc)
  | reback hfld hne hz hzm hp hpm hig _ ih =>
    exact .reback hfld hne hz hzm hp hpm hig
      (ih hcore (disj_of_set_some hdisj (hdisj _ (by simp [hz]))) hc)
  | @dec J_ Γ_ X_ x_ n_ chk_ pers_ objs?_ k_ hdec_ ir Γ₁ Γ₂ hroot hm hd hwf _ hchk hobj ho hk _ =>
    cases hc
    have hm' : match ir.mode with
        | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ_.set root none
        | .nonref => ir.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ_
        | _ => Γ_.consumeN root 1 = some Γ₁ := by
      rcases ir with ⟨mi, ty, ci⟩
      cases mi with
      | token => exact hm.2
      | _ => exact hm
    obtain ⟨hΓ_drops, dp⟩ := mkPreDec_build hdisj hroot hm' hd hwf hchk hobj ho rfl rfl rfl (fun _ h => h)
    exact .weaken hΓ_drops dp.wf (.refl _) (hcore dp hk)
  | _ => cases hc

private theorem decMode_to_rule {Γ Γ₁ : RcCtx} {root : FVarId} {dchk : Bool}
    {dobjs? : Option Nat} {i : VarInfo}
    (hm : match i.mode with
      | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
      | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN root 1 = some Γ₁) :
    match i.mode with
    | .token => 1 = 1 ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
    | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
    | _ => Γ.consumeN root 1 = some Γ₁ := by
  rcases i with ⟨mi, ty, ci⟩
  cases mi with
  | token => exact ⟨rfl, hm⟩
  | _ => exact hm

private theorem decMode_set {Γ Γ₁ : RcCtx} {root y : FVarId} {o : Option VarInfo}
    {dchk : Bool} {dobjs? : Option Nat} {i : VarInfo}
    (hne : y ≠ root) (hroot : Γ root = some i)
    (hm : match i.mode with
      | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
      | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN root 1 = some Γ₁) :
    match i.mode with
    | .token => 1 = 1 ∧ dchk = true ∧ dobjs? = none ∧ Γ₁.set y o = (Γ.set y o).set root none
    | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁.set y o = Γ.set y o
    | _ => (Γ.set y o).consumeN root 1 = some (Γ₁.set y o) := by
  have hroot' : (Γ.set y o) root = some i := by simpa [RcCtx.set, Ne.symm hne] using hroot
  rcases i with ⟨mi, ty, ci⟩
  cases mi with
  | token =>
    obtain ⟨rfl, rfl, hΓ₁⟩ := hm; subst hΓ₁
    refine ⟨rfl, rfl, rfl, ?_⟩
    funext z; by_cases e1 : z = root <;> by_cases e2 : z = y <;> simp_all [RcCtx.set]
  | nonref => obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hm; subst hΓ₁; exact ⟨hio, rfl, rfl, rfl⟩
  | persistent =>
    simp only [RcCtx.consumeN, hroot] at hm; cases hm
    simp [RcCtx.consumeN, hroot']
  | obj m e b =>
    simp only [RcCtx.consumeN, hroot] at hm
    split at hm
    · rename_i hm1
      cases hm
      change (Γ.set y o).consumeN root 1 = _
      simp only [RcCtx.consumeN, hroot', hm1, ↓reduceIte, Option.some.injEq]
      funext z; by_cases e1 : z = root <;> by_cases e2 : z = y <;> simp_all [RcCtx.set]
    · cases hm

private theorem decMode_bind {Γ Γ₁ : RcCtx} {root y : FVarId} {ty : Expr} {m : Mode}
    {dchk : Bool} {dobjs? : Option Nat} {i : VarInfo}
    (hne : y ≠ root) (hroot : Γ root = some i)
    (hm : match i.mode with
      | .token => dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ.set root none
      | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ
      | _ => Γ.consumeN root 1 = some Γ₁) :
    match i.mode with
    | .token => 1 = 1 ∧ dchk = true ∧ dobjs? = none ∧ Γ₁.bind y ty m = (Γ.bind y ty m).set root none
    | .nonref => i.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁.bind y ty m = Γ.bind y ty m
    | _ => (Γ.bind y ty m).consumeN root 1 = some (Γ₁.bind y ty m) :=
  decMode_set hne hroot hm

/-! ## Lemmas 1, 3, 5: commuting `let` (read), `inc`, and `cases` left past `dec root 1` -/

/-- Lemma 1: commute a projection or scalar read left past `dec root 1`. -/
private theorem comm_let_dec {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {root : FVarId} {dchk : Bool} {dobjs? : Option Nat} {d : LetDecl .impure}
    {k : Code .impure} {x : FVarId} {hdec}
    (hread : IsReadOf d.value x) (hne_d : d.fvarId ≠ root) (hne_x : x ≠ root)
    (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.dec root 1 dchk false dobjs? (.let d k) hdec)) :
    RcTypedTok S retTy rl? J Γ X (.let d (.dec root 1 dchk false dobjs? k hdec)) := by
  refine dec_strip_outer (fun {J' Γ' X' Γ₂ X₂} dp hk => ?_) hdisj h
  generalize hc : Code.let d k = code at hk
  induction hk generalizing Γ' X' with
  | weaken hd' hwf' hX' _ ih =>
    exact decPrem_weaken dp hd' hwf' hX' fun dp' => ih dp' hc
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih dp hc)
  | convert htok hfl hgarb _ hpr _ ih =>
    exact decPrem_convert dp htok hfl hgarb hpr fun dp' => ih dp' hc
  | leak hcons hwf' _ ih =>
    exact decPrem_leak dp hcons hwf' fun dp' => ih dp' hc
  | cover htok hfl hfld harg hcons hwf' _ ih =>
    exact decPrem_cover dp htok hfl hfld harg hcons hwf' fun dp' => ih dp' hc
  | reback hfld hne hz hzm hp hpm hig _ ih =>
    exact decPrem_reback dp hfld hne hz hzm hp hpm hig fun dp' => ih dp' hc
  | deadEnd hde =>
    cases hc
    rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
    · simp only [hv, LetValue.DeadEnd] at hde
      obtain ⟨j, hj, hnp⟩ := hde
      exact .deadEnd (by simp only [hv, LetValue.DeadEnd]; exact ⟨j, by rw [dp.eqOff x hne_x]; exact hj, hnp⟩)
    all_goals simp only [hv, LetValue.DeadEnd] at hde
  | isShared hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | isSharedCases _ hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | @tokOproj J_ Γ₂_ X₂_ decl_ k_ t ti j h1 hv hfrΓ hfrX htok hfl hng hty hk' _ =>
    cases hc
    have htx : t = x := by
      rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;>
        rw [h'] at hv <;> cases hv; rfl
    subst htx
    obtain ⟨ir, Γ₁, hroot, hm, hd, hwf₂, hchk, hobj, ho⟩ := dp.decEx
    have hfrΓ' : Γ' d.fvarId = none := by rw [dp.eqOff d.fvarId hne_d]; exact hfrΓ
    have hfrX' : X'.toks d.fvarId = none := dp.tokEq.symm ▸ hfrX
    have htok' : X'.toks t = some ti := dp.tokEq.symm ▸ htok
    let Γ_b := Γ'.bind d.fvarId d.type (.obj 1 false none)
    let X_b := (X'.bindLet d.fvarId d.value).setTok t (some { ti with garbage := j :: ti.garbage })
    have hX_drops : X_b.DropsTo
        ((X₂_.bindLet d.fvarId d.value).setTok t (some { ti with garbage := j :: ti.garbage })) := by
      have h1 := bindLet_dropsTo (x := d.fvarId) (v := d.value) dp.xDrops
      refine ⟨fun w tw hw => ?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
      by_cases ewt : w = t
      · subst ewt; simp only [X_b, TokCtx.setTok, ↓reduceIte] at hw ⊢
        exact ⟨tw, hw, rfl, rfl, fun _ h => h⟩
      · simp only [X_b, TokCtx.setTok, ewt, ↓reduceIte] at hw ⊢
        exact h1.1 w tw hw
    have hroot_b : Γ_b root = some ir := by
      simpa [Γ_b, RcCtx.bind, RcCtx.set, Ne.symm hne_d] using hroot
    have hchk_b : dchk = false → ir.IsPtr ∨ X_b.ptrs root = true := by
      simpa [X_b, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
        Ne.symm hne_d] using hchk
    refine .tokOproj hv hfrΓ' hfrX' htok' hfl hng hty ?_
    exact .dec hroot_b (Γ₁ := Γ₁.bind d.fvarId d.type (.obj 1 false none))
      (Γ₂ := Γ₂_.bind d.fvarId d.type (.obj 1 false none))
      (decMode_bind hne_d hroot hm) (bind_dropsTo hd) (wf_bind_obj_none hwf₂ hfrΓ)
      (fun h => by cases h) hchk_b hobj ho
      (.weaken (.refl _) (wf_bind_obj_none hwf₂ hfrΓ) hX_drops hk')
  | @let_ J_ Γ₂_ X₂_ decl_ k_ Γ₂' Γ₂'' hfrΓ hfrX hlet hd2 hwf2'' hk' _ =>
    cases hc
    obtain ⟨ir, Γ₁, hroot, hm, hd, hwf₂, hchk, hobj, ho⟩ := dp.decEx
    have hfrΓ' : Γ' d.fvarId = none := by rw [dp.eqOff d.fvarId hne_d]; exact hfrΓ
    have hfrX' : X'.toks d.fvarId = none := dp.tokEq.symm ▸ hfrX
    have hxEq : Γ' x = Γ₂_ x := dp.eqOff x hne_x
    have hX_drops : (X'.bindLet d.fvarId d.value).DropsTo (X₂_.bindLet d.fvarId d.value) :=
      bindLet_dropsTo dp.xDrops
    have hchk_b : dchk = false → ir.IsPtr ∨ (X'.bindLet d.fvarId d.value).ptrs root = true := by
      simpa [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, Ne.symm hne_d] using hchk
    have hlet_ex : ∃ m_d,
        Γ₂' = Γ₂_.bind d.fvarId d.type m_d ∧
        LetTyped S Γ' d.fvarId d.type d.value (Γ'.bind d.fvarId d.type m_d) ∧
        (m_d = .nonref ∨ m_d = .obj 0 false (some [x])) ∧
        (m_d = .obj 0 false (some [x]) → ∃ jx, Γ₂_ x = some jx ∧ jx.IsLive) := by
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · rw [hv] at hlet ⊢
        cases hlet with
        | oproj h1' h2 h3 =>
          exact ⟨.obj 0 false (some [x]), rfl, .oproj h1' (hxEq.symm ▸ h2) h3, .inr rfl,
            fun _ => ⟨_, h2, isLive_of_isRef h3⟩⟩
      · rw [hv] at hlet ⊢
        cases hlet with
        | unbox h1' h2 h3 h4 =>
          exact ⟨.nonref, rfl, .unbox h1' (hxEq.symm ▸ h2) h3 h4, .inl rfl, fun h => by cases h⟩
      · rw [hv] at hlet ⊢
        cases hlet with
        | uproj h1' h2 h3 =>
          exact ⟨.nonref, rfl, .uproj h1' (hxEq.symm ▸ h2) h3, .inl rfl, fun h => by cases h⟩
      · rw [hv] at hlet ⊢
        cases hlet with
        | sproj h1' h2 h3 =>
          exact ⟨.nonref, rfl, .sproj h1' (hxEq.symm ▸ h2) h3, .inl rfl, fun h => by cases h⟩
    obtain ⟨m_d, rfl, hlet', hmd_cases, hmd_live⟩ := hlet_ex
    cases hd2_d : Γ₂'' d.fvarId with
    | none =>
      have hdrop_self : (Γ'.bind d.fvarId d.type m_d).DropsTo Γ' := by
        intro z
        by_cases ezd : z = d.fvarId
        · rw [ezd, hfrΓ']
          simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]
          rcases hmd_cases with rfl | rfl <;> (by_cases hpr : d.type.isPossibleRef <;> simp [hpr])
        · simp only [RcCtx.bind, RcCtx.set, ezd, ↓reduceIte]; exact dropPt_refl _
      have hdt_to_2'' : Γ₁.DropsTo Γ₂'' := by
        intro z
        by_cases ezd : z = d.fvarId
        · rw [ezd, hd2_d]
          have h1d : Γ₁ d.fvarId = none := by
            rcases ir with ⟨mi, ty, ci⟩
            cases mi with
            | token => obtain ⟨-, -, hΓ₁⟩ := hm; subst hΓ₁; simp [RcCtx.set, hne_d, hfrΓ']
            | nonref => obtain ⟨-, -, -, hΓ₁⟩ := hm; subst hΓ₁; exact hfrΓ'
            | persistent => simp only [RcCtx.consumeN, hroot] at hm; cases hm; exact hfrΓ'
            | obj m e b =>
              simp only [RcCtx.consumeN, hroot] at hm
              split at hm
              · cases hm; simp [RcCtx.set, hne_d, hfrΓ']
              · cases hm
          rw [h1d]; trivial
        · have h2z := hd2 z; simp only [RcCtx.bind, RcCtx.set, ezd, ↓reduceIte] at h2z
          exact dropPt_trans (hd z) h2z
      exact .let_ hfrΓ' hfrX' hlet' hdrop_self dp.wf
        (.dec hroot (decMode_to_rule hm) hdt_to_2'' hwf2'' (fun h => by cases h) hchk_b hobj ho
          (.weaken (.refl _) hwf2'' hX_drops hk'))
    | some id'' =>
      have hwf_b : (Γ'.bind d.fvarId d.type m_d).WF := by
        rcases hmd_cases with rfl | rfl
        · exact wf_bind_nonref dp.wf hfrΓ'
        · by_cases hpr : d.type.isPossibleRef = true
          · have hdt_d := hd2 d.fvarId
            rw [hd2_d] at hdt_d
            simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr] at hdt_d
            obtain ⟨-, -, hmd⟩ := hdt_d
            cases hmid : id''.mode with
            | nonref | persistent | token => rw [hmid] at hmd; exact hmd.elim
            | obj n'' e'' b'' =>
              rw [hmid] at hmd
              obtain ⟨rfl, -, hb''⟩ := hmd
              rcases hb'' with rfl | ⟨hpos, -⟩
              · obtain ⟨jx'', hjx'', -, hjxig⟩ := hwf2'' d.fvarId id'' 0 e'' [x] hd2_d hmid x List.mem_cons_self
                obtain ⟨jx, hjx, hjxl⟩ := hmd_live rfl
                have hty_eq : jx''.ty = jx.ty := by
                  have hne_xd : x ≠ d.fvarId := fun e => by subst e; rw [hfrΓ] at hjx; cases hjx
                  have hdx := hd2 x
                  simp only [RcCtx.bind, RcCtx.set, hne_xd, ↓reduceIte, hjx, hjx''] at hdx
                  exact hdx.1
                exact wf_bind_oproj dp.wf hfrΓ' (hxEq.symm ▸ hjx) hjxl (hty_eq ▸ hjxig)
              · omega
          · have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
            have hbe : Γ'.bind d.fvarId d.type (.obj 0 false (some [x])) = Γ'.bind d.fvarId d.type .nonref := by
              funext z; by_cases e : z = d.fvarId <;> simp [RcCtx.bind, RcCtx.set, e, hpr']
            rw [hbe]; exact wf_bind_nonref dp.wf hfrΓ'
      let Γ_b := Γ'.bind d.fvarId d.type m_d
      have hroot_b : Γ_b root = some ir := by
        simpa [Γ_b, RcCtx.bind, RcCtx.set, Ne.symm hne_d] using hroot
      refine .let_ hfrΓ' hfrX' hlet' (.refl _) hwf_b ?_
      exact .dec hroot_b (Γ₁ := Γ₁.bind d.fvarId d.type m_d) (Γ₂ := Γ₂'')
        (decMode_bind hne_d hroot hm) (dt_trans (bind_dropsTo hd) hd2) hwf2''
        (fun h => by cases h) hchk_b hobj ho
        (.weaken (.refl _) hwf2'' hX_drops hk')
  | _ => cases hc

/-- Lemma 3: commute `inc y n chk false` left past `dec root 1`. -/
private theorem comm_inc_dec {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {root y : FVarId} {n : Nat} {chk dchk : Bool} {dobjs? : Option Nat}
    {k : Code .impure} {hinc hdec}
    (hne : y ≠ root) (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.dec root 1 dchk false dobjs? (.inc y n chk false k hinc) hdec)) :
    RcTypedTok S retTy rl? J Γ X (.inc y n chk false (.dec root 1 dchk false dobjs? k hdec) hinc) := by
  refine dec_strip_outer (fun {J' Γ' X' Γ₂ X₂} dp hk => ?_) hdisj h
  generalize hc : Code.inc y n chk false k hinc = code at hk
  induction hk generalizing Γ' X' with
  | weaken hd' hwf' hX' _ ih =>
    exact decPrem_weaken dp hd' hwf' hX' fun dp' => ih dp' hc
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih dp hc)
  | convert htok hfl hgarb _ hpr _ ih =>
    exact decPrem_convert dp htok hfl hgarb hpr fun dp' => ih dp' hc
  | leak hcons hwf' _ ih =>
    exact decPrem_leak dp hcons hwf' fun dp' => ih dp' hc
  | cover htok hfl hfld harg hcons hwf' _ ih =>
    exact decPrem_cover dp htok hfl hfld harg hcons hwf' fun dp' => ih dp' hc
  | reback hfld hne' hz hzm hp hpm hig _ ih =>
    exact decPrem_reback dp hfld hne' hz hzm hp hpm hig fun dp' => ih dp' hc
  | @inc J_ Γ₂_ X₂_ y_ n_ chk_ pers_ k_ hinc_ iy my hy hm hpers hchk_y hobj_y hn hk' _ =>
    cases hc
    obtain ⟨ir, Γ₁, hroot, hmr, hd, hwf₂, hchkr, hobjr, hor⟩ := dp.decEx
    have hy' : Γ' y = some iy := by rw [dp.eqOff y hne]; exact hy
    let Γ_i := Γ'.set y (some { iy with mode := my })
    have hroot_i : Γ_i root = some ir := by simpa [Γ_i, RcCtx.set, Ne.symm hne] using hroot
    have hwf₂_i : (Γ₂_.set y (some { iy with mode := my })).WF := wf_set_inc hwf₂ hy hm
    refine .inc hy' hm hpers hchk_y hobj_y hn ?_
    exact .dec hroot_i (Γ₁ := Γ₁.set y (some { iy with mode := my }))
      (Γ₂ := Γ₂_.set y (some { iy with mode := my }))
      (decMode_set hne hroot hmr) (set_dropsTo hd) hwf₂_i (fun h => by cases h) hchkr hobjr hor
      (.weaken (.refl _) hwf₂_i dp.xDrops hk')
  | _ => cases hc

/-- Lemma 5: push `dec root 1` into every alternative of `cases cs`. -/
private theorem comm_cases_dec {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {root : FVarId} {dchk : Bool} {dobjs? : Option Nat} {cs : Cases .impure} {hdec}
    (hne : cs.discr ≠ root) (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.dec root 1 dchk false dobjs? (.cases cs) hdec)) :
    RcTypedTok S retTy rl? J Γ X
      (.cases (cs.updateAlts (cs.alts.map fun a =>
        a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec)))) := by
  have halts_ctor : ∀ info k' h',
      Alt.ctorAlt info k' h' ∈ (cs.updateAlts (cs.alts.map fun a =>
        a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec))).alts.toList →
      ∃ arm, Alt.ctorAlt info arm h' ∈ cs.alts.toList ∧
        k' = .dec root 1 dchk false dobjs? arm hdec := by
    intro info k' h' hm
    rcases cs with ⟨tn, rt, discr, alts⟩
    have hm' : Alt.ctorAlt info k' h' ∈
        (alts.map fun a => a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec)).toList := by
      exact hm
    rw [Array.toList_map, List.mem_map] at hm'
    obtain ⟨a, ha, he⟩ := hm'
    cases a with
    | ctorAlt info₀ arm h₀ =>
      simp only [Alt.updateCode, Alt.getCode, Alt.ctorAlt.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact ⟨arm, ha, rfl⟩
    | default _ => simp [Alt.updateCode] at he
    | alt _ _ _ h₀ => nomatch h₀
  have halts_def : ∀ k',
      Alt.default k' ∈ (cs.updateAlts (cs.alts.map fun a =>
        a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec))).alts.toList →
      ∃ arm, Alt.default arm ∈ cs.alts.toList ∧
        k' = .dec root 1 dchk false dobjs? arm hdec := by
    intro k' hm
    rcases cs with ⟨tn, rt, discr, alts⟩
    have hm' : Alt.default k' ∈
        (alts.map fun a => a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec)).toList := by
      exact hm
    rw [Array.toList_map, List.mem_map] at hm'
    obtain ⟨a, ha, he⟩ := hm'
    cases a with
    | ctorAlt _ _ _ => simp [Alt.updateCode] at he
    | default arm =>
      simp only [Alt.updateCode, Alt.getCode, Alt.default.injEq] at he
      subst he; exact ⟨arm, ha, rfl⟩
    | alt _ _ _ h₀ => nomatch h₀
  have hdiscr_upd : (cs.updateAlts (cs.alts.map fun a =>
      a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec))).discr = cs.discr := by
    rcases cs with ⟨tn, rt, discr, alts⟩; rfl
  refine dec_strip_outer (fun {J' Γ' X' Γ₂ X₂} dp hk => ?_) hdisj h
  generalize hc : Code.cases cs = code at hk
  induction hk generalizing Γ' X' with
  | weaken hd' hwf' hX' _ ih =>
    exact decPrem_weaken dp hd' hwf' hX' fun dp' => ih dp' hc
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih dp hc)
  | convert htok hfl hgarb _ hpr _ ih =>
    exact decPrem_convert dp htok hfl hgarb hpr fun dp' => ih dp' hc
  | leak hcons hwf' _ ih =>
    exact decPrem_leak dp hcons hwf' fun dp' => ih dp' hc
  | cover htok hfl hfld harg hcons hwf' _ ih =>
    exact decPrem_cover dp htok hfl hfld harg hcons hwf' fun dp' => ih dp' hc
  | reback hfld hne' hz hzm hp hpm hig _ ih =>
    exact decPrem_reback dp hfld hne' hz hzm hp hpm hig fun dp' => ih dp' hc
  | @cases J_ Γ₂_ X₂_ cs_ id hdiscr hlive hig hwf_arms hctor hdef _ _ =>
    cases hc
    obtain ⟨ir, Γ₁, hroot, hmr, hd, hwf₂, hchkr, hobjr, hor⟩ := dp.decEx
    have hdiscr' : Γ' cs.discr = some id := by rw [dp.eqOff cs.discr hne]; exact hdiscr
    refine .cases (hdiscr_upd.symm ▸ hdiscr') hlive hig
      (fun info _ _ _ _ => hdiscr_upd.symm ▸ wf_refine dp.wf)
      (fun info k' h' hm hnex => ?_)
      (fun k' hm => ?_)
    · obtain ⟨arm, harm, rfl⟩ := halts_ctor info k' h' hm
      rw [hdiscr_upd]
      have hroot_ref : (Γ'.refine cs.discr info) root = some ir := by
        rw [refine_apply_ne (Ne.symm hne)]; exact hroot
      have hwf_arm : (Γ₂_.refine cs.discr info).WF := hwf_arms info arm h' harm hnex
      have h1eq : Γ₁ cs.discr = Γ₂_ cs.discr := by
        have hΓ₁_ne : Γ₁ cs.discr = Γ' cs.discr := by
          rcases ir with ⟨mi, ty, ci⟩
          cases mi with
          | token => obtain ⟨-, -, hΓ₁⟩ := hmr; rw [hΓ₁]; simp [RcCtx.set, hne]
          | nonref => obtain ⟨-, -, -, hΓ₁⟩ := hmr; rw [hΓ₁]
          | persistent => simp only [RcCtx.consumeN, hroot] at hmr; cases hmr; rfl
          | obj m e b =>
            simp only [RcCtx.consumeN, hroot] at hmr
            split at hmr
            · cases hmr; simp [RcCtx.set, hne]
            · cases hmr
        rw [hΓ₁_ne, dp.eqOff cs.discr hne]
      refine .dec hroot_ref (Γ₁ := Γ₁.refine cs.discr info) (Γ₂ := Γ₂_.refine cs.discr info)
        ?_ (dropsTo_refine_eq hd h1eq) hwf_arm (fun h => by cases h) hchkr hobjr hor
        (.weaken (.refl _) hwf_arm dp.xDrops (hctor info arm h' harm hnex))
      rcases ir with ⟨mi, ty, ci⟩
      cases mi with
      | token =>
        obtain ⟨rfl, rfl, hΓ₁⟩ := hmr; rw [hΓ₁]
        exact ⟨rfl, rfl, rfl, refine_set_comm (Ne.symm hne)⟩
      | nonref => obtain ⟨hio, rfl, rfl, hΓ₁⟩ := hmr; rw [hΓ₁]; exact ⟨hio, rfl, rfl, rfl⟩
      | persistent =>
        simp only [RcCtx.consumeN, hroot] at hmr; cases hmr
        exact consumeN_refine_ne (Ne.symm hne) (by simp [RcCtx.consumeN, hroot])
      | obj m e b => exact consumeN_refine_ne (Ne.symm hne) hmr
    · obtain ⟨arm, harm, rfl⟩ := halts_def k' hm
      exact .dec hroot (decMode_to_rule hmr) hd hwf₂ (fun h => by cases h) hchkr hobjr hor
        (.weaken (.refl _) hwf₂ dp.xDrops (hdef arm harm))
  | @flagCases J_ Γ₂_ X₂_ cs_ t ti f hdiscr htok hfl hc0 hc1 hdef _ _ _ =>
    cases hc
    obtain ⟨ir, Γ₁, hroot, hmr, hd, hwf₂, hchkr, hobjr, hor⟩ := dp.decEx
    refine .flagCases (hdiscr_upd.trans hdiscr) (dp.tokEq.symm ▸ htok) hfl
      (fun info k' h' hm h0 => ?_)
      (fun info k' h' hm h1 => ?_)
      (fun k' hm => ?_)
    · obtain ⟨arm, harm, rfl⟩ := halts_ctor info k' h' hm
      have hXd : ((X'.setTok t (some { ti with flag := none })).setBool f (some false)).DropsTo
          ((X₂_.setTok t (some { ti with flag := none })).setBool f (some false)) :=
        ⟨fun w tw hw => by
          by_cases ewt : w = t
          · subst ewt; simp only [TokCtx.setBool, TokCtx.setTok, ↓reduceIte] at hw ⊢
            exact ⟨tw, hw, rfl, rfl, fun _ h => h⟩
          · simp only [TokCtx.setBool, TokCtx.setTok, ewt, ↓reduceIte] at hw ⊢
            exact dp.xDrops.1 w tw hw,
         dp.xDrops.2.1,
         fun w bw hw => by
          by_cases ewf : w = f
          · subst ewf; simpa [TokCtx.setBool] using hw
          · simp only [TokCtx.setBool, ewf, ↓reduceIte] at hw ⊢; exact dp.xDrops.2.2.1 w bw hw,
         dp.xDrops.2.2.2⟩
      exact .dec hroot (decMode_to_rule hmr) hd hwf₂ (fun h => by cases h) hchkr hobjr hor
        (.weaken (.refl _) hwf₂ hXd (hc0 info arm h' harm h0))
    · obtain ⟨arm, harm, rfl⟩ := halts_ctor info k' h' hm
      have hXd : ((X'.setTok t none).setBool f (some true)).DropsTo
          ((X₂_.setTok t none).setBool f (some true)) :=
        ⟨fun w tw hw => by
          by_cases ewt : w = t
          · subst ewt; simp [TokCtx.setBool, TokCtx.setTok] at hw
          · simp only [TokCtx.setBool, TokCtx.setTok, ewt, ↓reduceIte] at hw ⊢
            exact dp.xDrops.1 w tw hw,
         dp.xDrops.2.1,
         fun w bw hw => by
          by_cases ewf : w = f
          · subst ewf; simpa [TokCtx.setBool] using hw
          · simp only [TokCtx.setBool, ewf, ↓reduceIte] at hw ⊢; exact dp.xDrops.2.2.1 w bw hw,
         dp.xDrops.2.2.2⟩
      exact .dec hroot (decMode_to_rule hmr) hd hwf₂ (fun h => by cases h) hchkr hobjr hor
        (.weaken (.refl _) hwf₂ hXd (hc1 info arm h' harm h1))
    · obtain ⟨arm, harm, rfl⟩ := halts_def k' hm
      exact .dec hroot (decMode_to_rule hmr) hd hwf₂ (fun h => by cases h) hchkr hobjr hor
        (.weaken (.refl _) hwf₂ dp.xDrops (hdef arm harm))
  | _ => cases hc

/-! ## `inc_strip_outer` and `mkPreInc` helpers -/

private theorem goodForInc_convert {Γ : RcCtx} {p t : FVarId} {ty : Expr}
    (hg : GoodForInc Γ p) (hnone : Γ t = none) :
    GoodForInc (Γ.set t (some ⟨.obj 1 true none, ty, none⟩)) p := by
  rcases hg with hwf | hne0
  · exact .inl (wf_set_convert hwf hnone)
  · right; intro ip e b hp
    by_cases ept : p = t
    · subst ept; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp; subst hp; simp
    · simp only [RcCtx.set, ept, ↓reduceIte] at hp; exact hne0 ip e b hp

private theorem goodForInc_reback {Γ : RcCtx} {p z q : FVarId} {iz iq : VarInfo}
    {nz nq : Nat} {ez eq_ : Bool} {bz : Option (List FVarId)}
    (hg : GoodForInc Γ p) (hz : Γ z = some iz) (hzm : iz.mode = .obj nz ez bz)
    (hzq : z ≠ q) (hq : Γ q = some iq) (hqm : iq.mode = .obj nq eq_ none) (hig : ¬ IsIgnoredTy iq.ty) :
    GoodForInc (Γ.set z (some { iz with mode := .obj nz false (some [q]) })) p := by
  rcases hg with hwf | hne0
  · exact .inl (wf_set_reback hwf hz hzq hq hqm hig)
  · right; intro ip e b hp
    by_cases epz : p = z
    · subst epz
      simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      have hnz : nz ≠ 0 := fun h0 => by subst h0; exact hne0 iz ez bz hz hzm
      simp [hnz]
    · simp only [RcCtx.set, epz, ↓reduceIte] at hp; exact hne0 ip e b hp

private theorem notFlag_drops {X X' : TokCtx} {x : FVarId}
    (hnf : NotFlag X x) (hX : X.DropsTo X') : NotFlag X' x := by
  intro t ti' ht'
  obtain ⟨ti, ht, -, hfl, -⟩ := hX.1 t ti' ht'
  rw [hfl]; exact hnf t ti ht

private theorem notFlag_cover {X : TokCtx} {x t : FVarId} {ti : TokInfo} {j : Nat}
    (hnf : NotFlag X x) (htok : X.toks t = some ti) :
    NotFlag (((X.clearFld t j).setFld t none).setTok t
      (some { ti with garbage := ti.garbage.filter (· ≠ j) })) x := by
  intro w tw hw
  by_cases ewt : w = t
  · rw [ewt] at hw; simp only [TokCtx.setTok, ↓reduceIte, Option.some.injEq] at hw
    subst hw; exact hnf t ti htok
  · simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ewt, ↓reduceIte] at hw
    exact hnf w tw hw

private theorem notFlag_convert {X : TokCtx} {x t : FVarId} (hnf : NotFlag X x) :
    NotFlag (X.setTok t none) x := by
  intro w tw hw
  by_cases ewt : w = t
  · subst ewt; simp [TokCtx.setTok] at hw
  · simp only [TokCtx.setTok, ewt, ↓reduceIte] at hw; exact hnf w tw hw

private theorem noFldParent_drops {X X' : TokCtx} {x : FVarId}
    (hnp : NoFldParent X x) (hX : X.DropsTo X') : NoFldParent X' x :=
  fun y j hf => hnp y j (hX.2.1 y (x, j) hf)

private theorem noFldParent_cover {X : TokCtx} {x t : FVarId} {ti : TokInfo} {j : Nat}
    (hnp : NoFldParent X x) :
    NoFldParent (((X.clearFld t j).setFld t none).setTok t
      (some { ti with garbage := ti.garbage.filter (· ≠ j) })) x := by
  intro y k hf
  simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
  by_cases eyt : y = t
  · simp [eyt] at hf
  · simp only [eyt, ↓reduceIte] at hf
    split at hf
    · cases hf
    · exact hnp y k hf

/-- Strips structural rules before `inc p 1 chk1 false c_in`, preserving `Disj`, `GoodForInc`,
and any invariant `Q : RcCtx → TokCtx → Prop`. -/
private theorem inc_strip_outer {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p : FVarId} {chk1 : Bool} {c_in c_out : Code .impure} {hinc}
    (Q : RcCtx → TokCtx → Prop)
    (hQ_weaken : ∀ {Γ Γ' X X'}, Q Γ X → Γ.DropsTo Γ' → Γ'.WF → X.DropsTo X' → Q Γ' X')
    (hQ_cover : ∀ {Γ Γ₁ X t ti j y}, Q Γ X → X.toks t = some ti → ti.flag = none →
      X.flds y = some (t, j) → Γ.ArgObj (.fvar y) → Γ.consumeArg (.fvar y) = some Γ₁ → Γ₁.WF →
      Q Γ₁ (((X.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })))
    (hQ_convert : ∀ {Γ X t ti}, Q Γ X → X.toks t = some ti → ti.flag = none → ti.garbage = [] →
      Γ t = none → ti.ty.isPossibleRef = true →
      Q (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none))
    (hQ_leak : ∀ {Γ Γ₁ X y}, Q Γ X → Γ.consumeArg (.fvar y) = some Γ₁ → Γ₁.WF → Q Γ₁ X)
    (hQ_reback : ∀ {Γ X z q j iz nz ez bz iq nq eq_}, Q Γ X → X.flds z = some (q, j) → z ≠ q →
      Γ z = some iz → iz.mode = .obj nz ez bz → Γ q = some iq → iq.mode = .obj nq eq_ none →
      ¬ IsIgnoredTy iq.ty → Q (Γ.set z (some { iz with mode := .obj nz false (some [q]) })) X)
    (hcore : ∀ {J' Γ' X' ip mp},
      Disj Γ' X' → GoodForInc Γ' p → Q Γ' X' →
      Γ' p = some ip → IncMode ip 1 chk1 mp →
      (chk1 = false → ip.IsPtr) → ip.IsObj →
      RcTypedTok S retTy rl? J' (Γ'.set p (some { ip with mode := mp })) X' c_in →
      RcTypedTok S retTy rl? J' Γ' X' c_out)
    (hdisj : Disj Γ X) (hgood : GoodForInc Γ p) (hQ : Q Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 chk1 false c_in hinc)) :
    RcTypedTok S retTy rl? J Γ X c_out := by
  generalize hc : Code.inc p 1 chk1 false c_in hinc = code at h
  induction h generalizing c_in with
  | weaken hd hwf hX _ ih =>
    exact .weaken hd hwf hX (ih hcore (disj_of_drops hdisj hd hX) (.inl hwf) (hQ_weaken hQ hd hwf hX) hc)
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih hcore hdisj hgood hQ hc)
  | @cover J_ Γ_ X_ t ti j y Γ₁ c_ htok hfl hfld harg hcons hwf _ ih =>
    have hdisj' : Disj Γ₁ (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := by
      intro z hz
      have h1 := disj_of_consumeArg hdisj hcons z hz
      by_cases ezt : z = t
      · rw [ezt] at hz
        have hnone : Γ₁ t = none := by
          cases h' : Γ₁ t with
          | none => rfl
          | some _ => have := disj_of_consumeArg hdisj hcons t (by simp [h']); rw [htok] at this; cases this
        rw [hnone] at hz; cases hz
      · simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ezt] using h1
    exact .cover htok hfl hfld harg hcons hwf
      (ih hcore hdisj' (.inl hwf) (hQ_cover hQ htok hfl hfld harg hcons hwf) hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
    have hdisj' : Disj (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
      intro z hz
      by_cases ezt : z = t
      · subst ezt; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, ezt, ↓reduceIte]
        exact hdisj z (by simpa [RcCtx.set, ezt] using hz)
    exact .convert htok hfl hgarb hnone hpr
      (ih hcore hdisj' (goodForInc_convert hgood hnone) (hQ_convert hQ htok hfl hgarb hnone hpr) hc)
  | leak hcons hwf _ ih =>
    exact .leak hcons hwf (ih hcore (disj_of_consumeArg hdisj hcons) (.inl hwf) (hQ_leak hQ hcons hwf) hc)
  | reback hfld hne hz hzm hp hpm hig _ ih =>
    exact .reback hfld hne hz hzm hp hpm hig
      (ih hcore (disj_of_set_some hdisj (hdisj _ (by simp [hz])))
        (goodForInc_reback hgood hz hzm hne hp hpm hig)
        (hQ_reback hQ hfld hne hz hzm hp hpm hig) hc)
  | inc hp hm _ hchk hobj _ hk _ =>
    cases hc
    exact hcore hdisj hgood hQ hp hm hchk hobj hk
  | _ => cases hc

/-- When `Γ p = some ip` has `ip.mode ≠ .obj 0 e b`, and `(Γ.set p (some { ip with mode := mp })).DropsTo Γ₂`
with `Γ₂.WF`, `mkPreDec Γ Γ₂ p` gives a `WF` context `Γ_pre` with `Γ.DropsTo Γ_pre` whose
post-`inc p 1` context still `DropsTo` `Γ₂`. -/
private theorem mkPreInc_build {Γ Γ₂ : RcCtx} {p : FVarId} {chk1 : Bool} {ip : VarInfo} {mp : Mode}
    (hp : Γ p = some ip) (hm : IncMode ip 1 chk1 mp)
    (hne0 : ∀ e b, ip.mode ≠ .obj 0 e b)
    (hd : (Γ.set p (some { ip with mode := mp })).DropsTo Γ₂) (hwf₂ : Γ₂.WF) :
    ∃ ip' mp',
      Γ.DropsTo (mkPreDec Γ Γ₂ p) ∧ (mkPreDec Γ Γ₂ p).WF ∧
      mkPreDec Γ Γ₂ p p = some ip' ∧ IncMode ip' 1 chk1 mp' ∧
      ip'.ty = ip.ty ∧ ip'.ctor? = ip.ctor? ∧
      (ip.IsPtr → ip'.IsPtr) ∧ (ip.IsObj → ip'.IsObj) ∧
      ((mkPreDec Γ Γ₂ p).set p (some { ip' with mode := mp' })).DropsTo Γ₂ := by
  have hobj_pos : ∀ n e b, ip.mode = .obj n e b → 1 ≤ n := by
    intro n e b hmi
    cases n with
    | zero => exact False.elim (hne0 e b hmi)
    | succ k => omega
  have hdrops : Γ.DropsTo (mkPreDec Γ Γ₂ p) := by
    intro z
    show DropPt _ _
    by_cases ez : z = p
    · rw [ez]; simp only [mkPreDec, ↓reduceIte, hp]
      rcases ip with ⟨mi, ty, ci⟩
      cases mi with
      | nonref | persistent | token => exact dropPt_refl _
      | obj n e b =>
        cases b with
        | none => exact dropPt_refl _
        | some ps =>
          have hn : 1 ≤ n := hobj_pos n e (some ps) rfl
          let kb := match Γ₂ p with
            | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
            | none => false
          change DropPt (some ⟨.obj n e (some ps), ty, ci⟩)
            (some ⟨.obj n false (if kb then some ps else none), ty, ci⟩)
          by_cases hkb : kb = true
          · simp [hkb, DropPt]
          · simp only [hkb, Bool.false_eq_true, ↓reduceIte]
            exact dropPt_obj_dropBack (by omega)
    · simp only [mkPreDec, ez, ↓reduceIte]
      have hdz := hd z; simp only [RcCtx.set, ez, ↓reduceIte] at hdz; exact hdz
  have hwf_pre : (mkPreDec Γ Γ₂ p).WF := by
    intro z iz nz ez ps hz hmz q hq
    have hlive_p : ∀ j₂, Γ₂ p = some j₂ → j₂.IsLive → ¬ IsIgnoredTy j₂.ty →
        ∃ j, mkPreDec Γ Γ₂ p p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
      intro j₂ hj₂ _ hjig₂
      have hdt := hd p; simp only [RcCtx.set, ↓reduceIte, hj₂] at hdt
      obtain ⟨hty, -⟩ := hdt
      rcases ip with ⟨mi, ty, ci⟩
      cases mi with
      | token => simp only [IncMode] at hm
      | nonref => exact ⟨⟨.nonref, ty, ci⟩, by simp [mkPreDec, hp], trivial, hty ▸ hjig₂⟩
      | persistent => exact ⟨⟨.persistent, ty, ci⟩, by simp [mkPreDec, hp], trivial, hty ▸ hjig₂⟩
      | obj n e b =>
        cases b with
        | none => exact ⟨⟨.obj n e none, ty, ci⟩, by simp [mkPreDec, hp], trivial, hty ▸ hjig₂⟩
        | some qs =>
          let kb := match Γ₂ p with
            | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
            | none => false
          exact ⟨⟨.obj n false (if kb then some qs else none), ty, ci⟩,
            by simp [mkPreDec, hp, kb], trivial, hty ▸ hjig₂⟩
    by_cases ezp : z = p
    · rw [ezp] at hz; simp only [mkPreDec, ↓reduceIte, hp] at hz
      rcases ip with ⟨mi, ty, ci⟩
      cases mi with
      | nonref | persistent | token => cases hz; cases hmz
      | obj n e b =>
        cases b with
        | none => cases hz; cases hmz
        | some qs =>
          simp only [Option.some.injEq] at hz; subst hz
          simp only [IncMode] at hm; subst hm
          let kb := match Γ₂ p with
            | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
            | none => false
          change Mode.obj n false (if kb then some qs else none) = Mode.obj nz ez (some ps) at hmz
          by_cases hkb : kb = true
          · simp only [hkb, ↓reduceIte, Mode.obj.injEq, Option.some.injEq] at hmz
            obtain ⟨-, -, hqps⟩ := hmz; subst hqps
            cases h2 : Γ₂ p with
            | none => simp [kb, h2] at hkb
            | some i₂ =>
              cases hm₂ : i₂.mode with
              | nonref | persistent | token => simp [kb, h2, hm₂] at hkb
              | obj n₂ e₂ b₂ =>
                cases b₂ with
                | none => simp [kb, h2, hm₂] at hkb
                | some qs₂ =>
                  have hqeq : qs₂ = qs := by
                    have hdt := hd p; simp only [RcCtx.set, ↓reduceIte, h2] at hdt
                    obtain ⟨-, -, hmd⟩ := hdt; rw [hm₂] at hmd
                    rcases hmd.2.2 with heq | ⟨-, hnone⟩
                    · cases heq; rfl
                    · cases hnone
                  subst hqeq
                  obtain ⟨j, hj, hjl, hjig⟩ := hwf₂ p i₂ n₂ e₂ qs₂ h2 hm₂ q hq
                  by_cases eqp : q = p
                  · rw [eqp] at hj ⊢; exact hlive_p j hj hjl hjig
                  · exact ⟨j, by simpa [mkPreDec, eqp] using hj, hjl, hjig⟩
          · simp only [hkb, Bool.false_eq_true, ↓reduceIte, Mode.obj.injEq] at hmz; cases hmz.2.2
    · simp only [mkPreDec, ezp, ↓reduceIte] at hz
      obtain ⟨j, hj, hjl, hjig⟩ := hwf₂ z iz nz ez ps hz hmz q hq
      by_cases eqp : q = p
      · rw [eqp] at hj ⊢; exact hlive_p j hj hjl hjig
      · exact ⟨j, by simpa [mkPreDec, eqp] using hj, hjl, hjig⟩
  rcases ip with ⟨mi, ty, ci⟩
  cases mi with
  | token => simp only [IncMode] at hm
  | nonref =>
    refine ⟨⟨.nonref, ty, ci⟩, mp, hdrops, hwf_pre, by simp [mkPreDec, hp], hm, rfl, rfl, id, id, ?_⟩
    intro z; show DropPt _ _
    by_cases ez : z = p
    · rw [ez]; simp only [RcCtx.set, ↓reduceIte]; have hdt := hd p; simp only [RcCtx.set, ↓reduceIte] at hdt; exact hdt
    · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
  | persistent =>
    refine ⟨⟨.persistent, ty, ci⟩, mp, hdrops, hwf_pre, by simp [mkPreDec, hp], hm, rfl, rfl, id, id, ?_⟩
    intro z; show DropPt _ _
    by_cases ez : z = p
    · rw [ez]; simp only [RcCtx.set, ↓reduceIte]; have hdt := hd p; simp only [RcCtx.set, ↓reduceIte] at hdt; exact hdt
    · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
  | obj n e b =>
    simp only [IncMode] at hm; subst hm
    cases b with
    | none =>
      refine ⟨⟨.obj n e none, ty, ci⟩, .obj (n + 1) false none, hdrops, hwf_pre,
        by simp [mkPreDec, hp], rfl, rfl, rfl, id, id, ?_⟩
      intro z; show DropPt _ _
      by_cases ez : z = p
      · rw [ez]; simp only [RcCtx.set, ↓reduceIte]; have hdt := hd p; simp only [RcCtx.set, ↓reduceIte] at hdt; exact hdt
      · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _
    | some qs =>
      let kb := match Γ₂ p with
        | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
        | none => false
      let b' := if kb then some qs else none
      refine ⟨⟨.obj n false b', ty, ci⟩, .obj (n + 1) false b', hdrops, hwf_pre,
        by simp [mkPreDec, hp, b', kb], rfl, rfl, rfl, id, id, ?_⟩
      intro z; show DropPt _ _
      by_cases ez : z = p
      · rw [ez]
        have hdt := hd p; simp only [RcCtx.set, ↓reduceIte] at hdt ⊢
        by_cases hkb : kb = true
        · simp only [b', hkb, ↓reduceIte]; exact hdt
        · have hkb' : kb = false := Bool.eq_false_iff.2 hkb
          simp only [b', hkb', Bool.false_eq_true, ↓reduceIte]
          cases h2 : Γ₂ p with
          | none => rw [h2] at hdt; omega
          | some i₂ =>
            rw [h2] at hdt
            obtain ⟨hty, hct, hmd⟩ := hdt
            rcases i₂ with ⟨m₂, ty₂, c₂⟩
            cases m₂ with
            | nonref | persistent | token => exact hmd.elim
            | obj n₂ e₂ b₂ =>
              cases b₂ with
              | some _ => simp [kb, h2] at hkb'
              | none =>
                obtain ⟨rfl, he₂, -⟩ := hmd
                exact dropPt_obj_same hty hct he₂
      · simp only [RcCtx.set, mkPreDec, ez, ↓reduceIte]; exact dropPt_refl _

/-- When `Γ₁ = Γ.set p (some { ip with mode := mp })`, `ip.mode ≠ .obj 0 e b`, and
`Γ₁.consumeArg (.fvar y) = some Γ₂` with `Γ₂.WF`, `Γ.WF` already holds directly! -/
private theorem wf_of_inc_consume {Γ Γ₂ : RcCtx} {p y : FVarId} {chk1 : Bool}
    {ip : VarInfo} {mp : Mode}
    (hp : Γ p = some ip) (hm : IncMode ip 1 chk1 mp)
    (hne0 : ∀ e b, ip.mode ≠ .obj 0 e b)
    (hc : (Γ.set p (some { ip with mode := mp })).consumeArg (.fvar y) = some Γ₂)
    (hwf₂ : Γ₂.WF) : Γ.WF := by
  have hwf_same_p : ∀ Γ_a Γ_b : RcCtx, Γ_b.WF →
      (∀ z, z ≠ p → Γ_a z = Γ_b z) →
      (∀ j, Γ_a p = some j → ∃ j', Γ_b p = some j' ∧ j'.ty = j.ty ∧ j'.IsLive ∧
        (∀ n e ps, j.mode = .obj n e (some ps) → ∃ n' e', j'.mode = .obj n' e' (some ps))) →
      (∀ j', Γ_b p = some j' → j'.IsLive → ∃ j, Γ_a p = some j ∧ j.ty = j'.ty ∧ j.IsLive) →
      Γ_a.WF := by
    intro Γ_a Γ_b hwfB heq hA2B hB2A z iz nz ez ps hz hmz q hq
    by_cases ezp : z = p
    · rw [ezp] at hz
      obtain ⟨j', hj', -, -, hmb⟩ := hA2B iz hz
      obtain ⟨n', e', hmj'⟩ := hmb nz ez ps hmz
      obtain ⟨jq, hjq, hjql, hjqig⟩ := hwfB p j' n' e' ps hj' hmj' q hq
      by_cases eqp : q = p
      · rw [eqp] at hjq ⊢
        obtain ⟨ja, hja, hty, hjal⟩ := hB2A jq hjq hjql
        exact ⟨ja, hja, hjal, hty.symm ▸ hjqig⟩
      · exact ⟨jq, by rw [heq q eqp]; exact hjq, hjql, hjqig⟩
    · rw [heq z ezp] at hz
      obtain ⟨jq, hjq, hjql, hjqig⟩ := hwfB z iz nz ez ps hz hmz q hq
      by_cases eqp : q = p
      · rw [eqp] at hjq ⊢
        obtain ⟨ja, hja, hty, hjal⟩ := hB2A jq hjq hjql
        exact ⟨ja, hja, hjal, hty.symm ▸ hjqig⟩
      · exact ⟨jq, by rw [heq q eqp]; exact hjq, hjql, hjqig⟩
  by_cases eyp : y = p
  · subst eyp
    refine hwf_same_p Γ Γ₂ hwf₂ (fun z hz => by rw [consumeArg_ne hc hz]; simp [RcCtx.set, hz]) ?_ ?_
    · intro j hj
      rw [hp, Option.some.injEq] at hj; subst hj
      rcases ip with ⟨mi, ty, ci⟩
      cases mi with
      | token => simp only [IncMode] at hm
      | nonref =>
        simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte] at hc
        cases hc
        exact ⟨⟨.nonref, ty, ci⟩, by simp [RcCtx.set], rfl, trivial, fun _ _ _ h => by cases h⟩
      | persistent =>
        simp only [IncMode] at hm; subst hm
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte] at hc
        cases hc
        exact ⟨⟨.persistent, ty, ci⟩, by simp [RcCtx.set], rfl, trivial, fun _ _ _ h => by cases h⟩
      | obj n e b =>
        simp only [IncMode] at hm; subst hm
        have hpos : n ≠ 0 := fun h0 => by subst h0; exact hne0 e b rfl
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte,
          show 1 ≤ n + 1 by omega, Nat.add_sub_cancel, obj?_eq, hpos, false_and, Option.map_some] at hc
        cases hc
        exact ⟨⟨.obj n false b, ty, ci⟩, by simp [RcCtx.set], rfl, trivial,
          fun _ _ ps h => by cases h; exact ⟨n, false, rfl⟩⟩
    · intro j' hj' _
      rcases ip with ⟨mi, ty, ci⟩
      cases mi with
      | token => simp only [IncMode] at hm
      | nonref =>
        simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte] at hc
        cases hc; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj'; subst hj'
        exact ⟨⟨.nonref, ty, ci⟩, hp, rfl, trivial⟩
      | persistent =>
        simp only [IncMode] at hm; subst hm
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte] at hc
        cases hc; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj'; subst hj'
        exact ⟨⟨.persistent, ty, ci⟩, hp, rfl, trivial⟩
      | obj n e b =>
        simp only [IncMode] at hm; subst hm
        have hpos : n ≠ 0 := fun h0 => by subst h0; exact hne0 e b rfl
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte,
          show 1 ≤ n + 1 by omega, Nat.add_sub_cancel, obj?_eq, hpos, false_and, Option.map_some] at hc
        cases hc; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj'; subst hj'
        exact ⟨⟨.obj n e b, ty, ci⟩, hp, rfl, trivial⟩
  · have hy1 : (Γ.set p (some { ip with mode := mp })) y = Γ y := by simp [RcCtx.set, eyp]
    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy1] at hc
    cases hy : Γ y with
    | none => rw [hy] at hc; cases hc
    | some iy =>
      rw [hy] at hc
      rcases iy with ⟨my, tyy, cy⟩
      cases my with
      | token => cases hc
      | nonref | persistent =>
        cases hc
        refine hwf_same_p Γ (Γ.set p (some { ip with mode := mp })) hwf₂
          (fun z hz => by simp [RcCtx.set, hz]) ?_ ?_
        · intro j hj; rw [hp, Option.some.injEq] at hj; subst hj
          rcases ip with ⟨mi, ty, ci⟩
          cases mi with
          | token => simp only [IncMode] at hm
          | nonref =>
            simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm
            exact ⟨_, by simp [RcCtx.set], rfl, trivial, (fun _ _ _ h => by cases h)⟩
          | persistent =>
            simp only [IncMode] at hm; subst hm
            exact ⟨_, by simp [RcCtx.set], rfl, trivial, (fun _ _ _ h => by cases h)⟩
          | obj n e b =>
            simp only [IncMode] at hm; subst hm
            exact ⟨⟨.obj (n + 1) false b, ty, ci⟩, by simp [RcCtx.set], rfl, trivial,
              (fun _ _ ps h => by cases h; exact ⟨n + 1, false, rfl⟩)⟩
        · intro j' hj' _; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj'; subst hj'
          exact ⟨ip, hp, rfl, (by
            rcases ip with ⟨mi, _, _⟩; cases mi with
            | token => simp only [IncMode] at hm
            | _ => trivial)⟩
      | obj ny ey by_ =>
        simp only at hc
        split at hc
        · cases hc
          intro z iz nz ez ps hz hmz q hq
          have h2_z : ∃ iz₂ nz₂ ez₂,
              ((Γ.set p (some { ip with mode := mp })).set y
                ((Mode.obj? (ny - 1) by_).map ({ mode := ·, ty := tyy, ctor? := cy }))) z = some iz₂ ∧
              iz₂.mode = .obj nz₂ ez₂ (some ps) := by
            by_cases ezy : z = y
            · subst ezy
              rw [hy, Option.some.injEq] at hz; subst hz; cases hmz
              have hobj : Mode.obj? (ny - 1) (some ps) = some (.obj (ny - 1) false (some ps)) := by
                simp [obj?_eq]
              exact ⟨⟨.obj (ny - 1) false (some ps), tyy, cy⟩, ny - 1, false,
                by simp [RcCtx.set, hobj, Option.map_some], rfl⟩
            · by_cases ezp : z = p
              · subst ezp
                rw [hp, Option.some.injEq] at hz; subst hz
                rcases ip with ⟨mi, ty, ci⟩
                cases mi with
                | token => simp only [IncMode] at hm
                | nonref | persistent => cases hmz
                | obj np ep bp =>
                  simp only [IncMode] at hm; subst hm; cases hmz
                  exact ⟨⟨.obj (nz + 1) false (some ps), ty, ci⟩, nz + 1, false,
                    by simp [RcCtx.set, Ne.symm eyp], rfl⟩
              · exact ⟨iz, nz, ez, by simp [RcCtx.set, ezy, ezp, hz], hmz⟩
          obtain ⟨iz₂, nz₂, ez₂, hz₂, hmz₂⟩ := h2_z
          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ z iz₂ nz₂ ez₂ ps hz₂ hmz₂ q hq
          by_cases eqy : q = y
          · subst eqy
            simp only [RcCtx.set, ↓reduceIte] at hjq
            cases hmo : Mode.obj? (ny - 1) by_ with
            | none => rw [hmo] at hjq; cases hjq
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hjq; subst hjq
              exact ⟨⟨.obj ny ey by_, tyy, cy⟩, hy, trivial, hjqig⟩
          · by_cases eqp : q = p
            · subst eqp
              simp only [RcCtx.set, Ne.symm eyp, ↓reduceIte, Option.some.injEq] at hjq; subst hjq
              exact ⟨ip, hp, (by rcases ip with ⟨mi, _, _⟩; cases mi with | token => simp [IncMode] at hm | _ => trivial), hjqig⟩
            · simp only [RcCtx.set, eqy, eqp, ↓reduceIte] at hjq
              exact ⟨jq, hjq, hjql, hjqig⟩
        · cases hc

/-! ## Lemma 2: commuting a projection or scalar read left past `inc p 1` -/

private theorem bind_eq_transfer {Γ₁ Γ₂ : RcCtx} {x : FVarId} {ty : Expr} {m₁ m₂ : Mode}
    (h : Γ₂.bind x ty m₁ = Γ₂.bind x ty m₂) : Γ₁.bind x ty m₁ = Γ₁.bind x ty m₂ := by
  have hx := congrFun h x
  simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hx
  funext z
  by_cases ez : z = x
  · subst ez; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact hx
  · simp [RcCtx.bind, RcCtx.set, ez]

private theorem letTyped_read_lift {S : Sigs} {Γ₁ Γ₂ : RcCtx} {d : LetDecl .impure} {x : FVarId} {m_d : Mode}
    (hread : IsReadOf d.value x)
    (hlet₂ : LetTyped S Γ₂ d.fvarId d.type d.value (Γ₂.bind d.fvarId d.type m_d))
    (hlift : ∀ j₂, Γ₂ x = some j₂ → ∃ j₁, Γ₁ x = some j₁ ∧ j₁.ty = j₂.ty ∧
      (j₂.IsLive → j₁.IsLive) ∧ (j₂.IsRef → j₁.IsRef) ∧ (j₂.NonPtr → j₁.NonPtr)) :
    LetTyped S Γ₁ d.fvarId d.type d.value (Γ₁.bind d.fvarId d.type m_d) := by
  generalize hΓo : Γ₂.bind d.fvarId d.type m_d = Γo at hlet₂
  rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩ <;> rw [hv] at hlet₂ ⊢
  · cases hlet₂ with
    | oproj h1' h2 h3 =>
      obtain ⟨j₁, hj₁, -, -, hr₁, -⟩ := hlift _ h2
      rw [bind_eq_transfer hΓo]; exact .oproj h1' hj₁ (hr₁ h3)
  · cases hlet₂ with
    | unbox h1' h2 h3 h4 =>
      obtain ⟨j₁, hj₁, hty, hl₁, -, -⟩ := hlift _ h2
      rw [bind_eq_transfer hΓo]
      exact .unbox h1' hj₁ (hl₁ h3) (by simpa [VarInfo.IsObj, hty] using h4)
  · cases hlet₂ with
    | uproj h1' h2 h3 =>
      obtain ⟨j₁, hj₁, -, -, hr₁, hnp₁⟩ := hlift _ h2
      rw [bind_eq_transfer hΓo]
      exact .uproj h1' hj₁ (h3.elim (fun h => .inl (hr₁ h)) (fun h => .inr (hnp₁ h)))
  · cases hlet₂ with
    | sproj h1' h2 h3 =>
      obtain ⟨j₁, hj₁, -, -, hr₁, hnp₁⟩ := hlift _ h2
      rw [bind_eq_transfer hΓo]
      exact .sproj h1' hj₁ (h3.elim (fun h => .inl (hr₁ h)) (fun h => .inr (hnp₁ h)))

/-- Extracts the `let d` read (`IsReadOf d.value x`, `X.toks x = none`) across any leading
structural rules of `hk : RcTypedTok S retTy rl? J Γ₁ X (.let d k)`. -/
private theorem rcTypedTok_after_read {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ₁ : RcCtx} {X : TokCtx} {d : LetDecl .impure} {k : Code .impure} {x : FVarId}
    (hread : IsReadOf d.value x)
    (hfrΓ : Γ₁ d.fvarId = none) (hfrX : X.toks d.fvarId = none) (htx : X.toks x = none)
    (hk : RcTypedTok S retTy rl? J Γ₁ X (.let d k)) :
    LetValue.DeadEnd S Γ₁ d.value ∨
    (∃ m_d, LetTyped S Γ₁ d.fvarId d.type d.value (Γ₁.bind d.fvarId d.type m_d) ∧
      (m_d = .nonref ∨ m_d = .obj 0 false (some [x])) ∧
      (RcTypedTok S retTy rl? J Γ₁ (X.bindLet d.fvarId d.value) k ∨
       ((m_d = .obj 0 false (some [x]) → d.type.isPossibleRef = true →
           ∃ jx, Γ₁ x = some jx ∧ jx.IsLive ∧ ¬ IsIgnoredTy jx.ty) ∧
        RcTypedTok S retTy rl? J (Γ₁.bind d.fvarId d.type m_d) (X.bindLet d.fvarId d.value) k))) := by
  have hne_xd : ∀ (Γ' : RcCtx) j, Γ' d.fvarId = none → Γ' x = some j → x ≠ d.fvarId :=
    fun Γ' j h1 h2 e => by subst e; rw [h1] at h2; cases h2
  generalize hc : Code.let d k = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hd hwf₂ hX _ ih =>
    have hfrΓ₂ : Γ₂ d.fvarId = none := hd.weak.dom hfrΓ
    have hfrX₂ : X₂.toks d.fvarId = none := TokCtx.DropsTo.toks_none hX hfrX
    have htx₂ : X₂.toks x = none := TokCtx.DropsTo.toks_none hX htx
    rcases ih hfrΓ₂ hfrX₂ htx₂ hc with hde | ⟨m_d, hlet₂, hmd_cases, hbody⟩
    · left
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde ⊢
        obtain ⟨j₂, hj₂, hnp₂⟩ := hde
        have hdx := hd x; rw [hj₂] at hdx
        cases h1x : Γ_ x with
        | none => rw [h1x] at hdx; exact hdx.elim
        | some j₁ => rw [h1x] at hdx; exact ⟨j₁, h1x, dropPt_nonPtr hdx hnp₂⟩
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · -- Lift `LetTyped S Γ₂ ...` back to `Γ_` (or `DeadEnd` if `oproj` on `.nonref`)
      have hlift : LetValue.DeadEnd S Γ_ d.value ∨
          LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) := by
        generalize hΓo : Γ₂.bind d.fvarId d.type m_d = Γo at hlet₂
        rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
        · rw [hv] at hlet₂ ⊢
          cases hlet₂ with
          | oproj h1' h2 h3 =>
            rename_i j₂
            have hdx := hd x; rw [h2] at hdx
            cases h1x : Γ_ x with
            | none => rw [h1x] at hdx; exact hdx.elim
            | some j₁ =>
              rw [h1x] at hdx
              rcases j₁ with ⟨m₁, ty₁, c₁⟩
              rcases j₂ with ⟨m₂, ty₂, c₂⟩
              cases m₁ with
              | obj _ _ _ | persistent =>
                rw [bind_eq_transfer hΓo]; exact .inr (.oproj h1' h1x trivial)
              | token =>
                obtain ⟨-, -, hmd⟩ := hdx
                cases m₂ <;> simp_all [VarInfo.IsRef]
              | nonref =>
                obtain ⟨-, -, hmd⟩ := hdx
                have hpr : ty₁.isPossibleRef = true := by
                  cases m₂ <;> simp_all [VarInfo.IsRef]
                exact .inl (by simp only [LetValue.DeadEnd]; exact ⟨⟨.nonref, ty₁, c₁⟩, h1x, rfl,
                  isObjTy_of_possibleRef hpr, not_ignored_of_possibleRef hpr⟩)
        · rw [hv] at hlet₂ ⊢
          cases hlet₂ with
          | unbox h1' h2 h3 h4 =>
            have hdx := hd x; rw [h2] at hdx
            cases h1x : Γ_ x with
            | none => rw [h1x] at hdx; exact hdx.elim
            | some j₁ =>
              rw [h1x] at hdx
              rw [bind_eq_transfer hΓo]
              exact .inr (.unbox h1' h1x (dropPt_isLive hdx h3) (by simpa [VarInfo.IsObj, hdx.1] using h4))
        · rw [hv] at hlet₂ ⊢
          cases hlet₂ with
          | uproj h1' h2 h3 =>
            have hdx := hd x; rw [h2] at hdx
            cases h1x : Γ_ x with
            | none => rw [h1x] at hdx; exact hdx.elim
            | some j₁ =>
              rw [h1x] at hdx; rw [bind_eq_transfer hΓo]
              exact .inr (.uproj h1' h1x (dropPt_isRef_or_nonPtr hdx h3))
        · rw [hv] at hlet₂ ⊢
          cases hlet₂ with
          | sproj h1' h2 h3 =>
            have hdx := hd x; rw [h2] at hdx
            cases h1x : Γ_ x with
            | none => rw [h1x] at hdx; exact hdx.elim
            | some j₁ =>
              rw [h1x] at hdx; rw [bind_eq_transfer hΓo]
              exact .inr (.sproj h1' h1x (dropPt_isRef_or_nonPtr hdx h3))
      rcases hlift with hde | hlet₁
      · exact .inl hde
      · right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
        rcases hbody with hk_un | ⟨hig₂, hk_used⟩
        · exact .inl (.weaken hd hwf₂ (bindLet_dropsTo hX) hk_un)
        · right
          have hwf₂_b : (Γ₂.bind d.fvarId d.type m_d).WF := by
            rcases hmd_cases with rfl | rfl
            · exact wf_bind_nonref hwf₂ hfrΓ₂
            · by_cases hpr : d.type.isPossibleRef = true
              · obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ rfl hpr
                exact wf_bind_oproj hwf₂ hfrΓ₂ hjx₂ hjl₂ hjig₂
              · have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
                have hbe : Γ₂.bind d.fvarId d.type (.obj 0 false (some [x])) = Γ₂.bind d.fvarId d.type .nonref := by
                  funext z; by_cases e : z = d.fvarId <;> simp [RcCtx.bind, RcCtx.set, e, hpr']
                rw [hbe]; exact wf_bind_nonref hwf₂ hfrΓ₂
          refine ⟨fun hmd hpr => ?_, .weaken (bind_dropsTo hd) hwf₂_b (bindLet_dropsTo hX) hk_used⟩
          obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ hmd hpr
          have hdx := hd x; rw [hjx₂] at hdx
          cases h1x : Γ_ x with
          | none => rw [h1x] at hdx; exact hdx.elim
          | some jx₁ => rw [h1x] at hdx; exact ⟨jx₁, rfl, dropPt_isLive hdx hjl₂, hdx.1 ▸ hjig₂⟩
  | weakenJ hJ _ ih =>
    rcases ih hfrΓ hfrX htx hc with hde | ⟨m_d, hlet, hmd_cases, hbody⟩
    · exact .inl hde
    · refine .inr ⟨m_d, hlet, hmd_cases, ?_⟩
      rcases hbody with hk_un | ⟨hig, hk_used⟩
      · exact .inl (.weakenJ hJ hk_un)
      · exact .inr ⟨hig, .weakenJ hJ hk_used⟩
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
    have htd : t ≠ d.fvarId := fun e => by subst e; rw [hfrX] at htok; cases htok
    have htx_ne : t ≠ x := fun e => by subst e; rw [htx] at htok; cases htok
    have hfrΓ₂ : (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) d.fvarId = none := by
      simpa [RcCtx.set, Ne.symm htd] using hfrΓ
    have hfrX₂ : (X_.setTok t none).toks d.fvarId = none := by
      simpa [TokCtx.setTok, Ne.symm htd] using hfrX
    have htx₂ : (X_.setTok t none).toks x = none := by
      simpa [TokCtx.setTok, Ne.symm htx_ne] using htx
    have hsetX : (X_.bindLet d.fvarId d.value).setTok t none = (X_.setTok t none).bindLet d.fvarId d.value := by
      cases X_; simp [TokCtx.bindLet, TokCtx.setTok, TokCtx.setFld, TokCtx.setBool, TokCtx.setPtr]
    have hsetΓ : ∀ m_d, (Γ_.bind d.fvarId d.type m_d).set t (some ⟨.obj 1 true none, ti.ty, none⟩) =
        (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).bind d.fvarId d.type m_d := fun m_d => by
      funext z; by_cases e1 : z = t
      · subst e1; simp [RcCtx.bind, RcCtx.set, htd]
      · by_cases e2 : z = d.fvarId
        · subst e2; simp [RcCtx.bind, RcCtx.set, Ne.symm htd]
        · simp [RcCtx.bind, RcCtx.set, e1, e2]
    rcases ih hfrΓ₂ hfrX₂ htx₂ hc with hde | ⟨m_d, hlet₂, hmd_cases, hbody⟩
    · left
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde ⊢
        obtain ⟨j, hj, hnp⟩ := hde
        exact ⟨j, by simpa [RcCtx.set, Ne.symm htx_ne] using hj, hnp⟩
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · have hlet₁ : LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) :=
        letTyped_read_lift hread hlet₂ (fun j hj => ⟨j, by simpa [RcCtx.set, Ne.symm htx_ne] using hj, rfl, id, id, id⟩)
      right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
      rcases hbody with hk_un | ⟨hig₂, hk_used⟩
      · exact .inl (.convert htok hfl hgarb hnone hpr (hsetX.symm ▸ hk_un))
      · right
        refine ⟨fun hmd hpr' => ?_, ?_⟩
        · obtain ⟨jx, hjx, hjl, hjig⟩ := hig₂ hmd hpr'
          exact ⟨jx, by simpa [RcCtx.set, Ne.symm htx_ne] using hjx, hjl, hjig⟩
        · refine .convert htok hfl hgarb (by simp [RcCtx.bind, RcCtx.set, htd, hnone]) hpr ?_
          rw [hsetΓ, hsetX]; exact hk_used
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ _ ih =>
    have hfrΓ₂ : Γ₂ d.fvarId = none := (consumeArg_weak hcons).dom hfrΓ
    have hyd : y ≠ d.fvarId := fun e => by
      subst e; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hfrΓ] at hcons
    have hcons_lift : ∀ j₂, Γ₂ x = some j₂ → ∃ j₁, Γ_ x = some j₁ ∧ j₁.ty = j₂.ty ∧
        (j₂.IsLive → j₁.IsLive) ∧ (j₂.IsRef → j₁.IsRef) ∧ (j₂.NonPtr → j₁.NonPtr) := by
      intro j₂ hj₂
      by_cases exy : x = y
      · subst exy
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases hx : Γ_ x with
        | none => rw [hx] at hcons; cases hcons
        | some j₁ =>
          rw [hx] at hcons
          rcases j₁ with ⟨m₁, ty₁, c₁⟩
          cases m₁ with
          | nonref | persistent => cases hcons; rw [hx] at hj₂; cases hj₂; exact ⟨_, rfl, rfl, id, id, id⟩
          | token => cases hcons
          | obj n₁ e₁ b₁ =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hj₂
              cases hmo : Mode.obj? (n₁ - 1) b₁ with
              | none => rw [hmo] at hj₂; cases hj₂
              | some m' =>
                rw [hmo, Option.map_some, Option.some.injEq] at hj₂; subst hj₂
                refine ⟨_, rfl, rfl, fun _ => trivial, fun _ => trivial, fun hnp => ?_⟩
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo
                cases hnp.1
            · cases hcons
      · rw [consumeArg_ne hcons exy] at hj₂; exact ⟨j₂, hj₂, rfl, id, id, id⟩
    have hcons_bind : ∀ m_d, (Γ_.bind d.fvarId d.type m_d).consumeArg (.fvar y) =
        some (Γ₂.bind d.fvarId d.type m_d) := fun m_d => by
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
      have hy_b : (Γ_.bind d.fvarId d.type m_d) y = Γ_ y := by simp [RcCtx.bind, RcCtx.set, hyd]
      rw [hy_b]
      cases hy : Γ_ y with
      | none => rw [hy] at hcons; cases hcons
      | some iy =>
        rw [hy] at hcons
        rcases iy with ⟨my, tyy, cy⟩
        cases my with
        | nonref | persistent => cases hcons; rfl
        | token => cases hcons
        | obj ny ey by_ =>
          simp only at hcons ⊢; split at hcons
          · rename_i hny; simp only [hny, ↓reduceIte]; cases hcons; congr 1
            funext z; by_cases e1 : z = y
            · subst e1; simp [RcCtx.bind, RcCtx.set, hyd]
            · by_cases e2 : z = d.fvarId
              · subst e2; simp [RcCtx.bind, RcCtx.set, Ne.symm hyd]
              · simp [RcCtx.bind, RcCtx.set, e1, e2]
          · cases hcons
    rcases ih hfrΓ₂ hfrX htx hc with hde | ⟨m_d, hlet₂, hmd_cases, hbody⟩
    · left
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde ⊢
        obtain ⟨j₂, hj₂, hnp₂⟩ := hde
        obtain ⟨j₁, hj₁, -, -, -, hnp₁⟩ := hcons_lift j₂ hj₂
        exact ⟨j₁, hj₁, hnp₁ hnp₂⟩
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · have hlet₁ : LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) :=
        letTyped_read_lift hread hlet₂ hcons_lift
      right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
      rcases hbody with hk_un | ⟨hig₂, hk_used⟩
      · exact .inl (.leak hcons hwf₂ hk_un)
      · right
        have hwf₂_b : (Γ₂.bind d.fvarId d.type m_d).WF := by
          rcases hmd_cases with rfl | rfl
          · exact wf_bind_nonref hwf₂ hfrΓ₂
          · by_cases hpr : d.type.isPossibleRef = true
            · obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ rfl hpr
              exact wf_bind_oproj hwf₂ hfrΓ₂ hjx₂ hjl₂ hjig₂
            · have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
              have hbe : Γ₂.bind d.fvarId d.type (.obj 0 false (some [x])) = Γ₂.bind d.fvarId d.type .nonref := by
                funext z; by_cases e : z = d.fvarId <;> simp [RcCtx.bind, RcCtx.set, e, hpr']
              rw [hbe]; exact wf_bind_nonref hwf₂ hfrΓ₂
        refine ⟨fun hmd hpr => ?_, .leak (hcons_bind m_d) hwf₂_b hk_used⟩
        obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ hmd hpr
        obtain ⟨jx₁, hjx₁, hty, hjl₁, -, -⟩ := hcons_lift jx₂ hjx₂
        exact ⟨jx₁, hjx₁, hjl₁ hjl₂, hty.symm ▸ hjig₂⟩
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ _ ih =>
    have hfrΓ₂ : Γ₂ d.fvarId = none := (consumeArg_weak hcons).dom hfrΓ
    have htd : t ≠ d.fvarId := fun e => by subst e; rw [hfrX] at htok; cases htok
    have htx_ne : t ≠ x := fun e => by subst e; rw [htx] at htok; cases htok
    have hyd : y ≠ d.fvarId := fun e => by
      subst e; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hfrΓ] at hcons
    let X₂ := ((X_.clearFld t j).setFld t none).setTok t
      (some { ti with garbage := ti.garbage.filter (· ≠ j) })
    have hfrX₂ : X₂.toks d.fvarId = none := by
      simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, Ne.symm htd] using hfrX
    have htx₂ : X₂.toks x = none := by
      simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, Ne.symm htx_ne] using htx
    have hX_comm : (((X_.bindLet d.fvarId d.value).clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) }) = X₂.bindLet d.fvarId d.value := by
      cases X_
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩ <;> rw [hv]
      all_goals
        simp only [X₂, TokCtx.bindLet, TokCtx.clearFld, TokCtx.setFld, TokCtx.setTok,
          TokCtx.setBool, TokCtx.setPtr, TokCtx.mk.injEq]
        refine ⟨trivial, ?_, trivial, trivial⟩
        funext z
        by_cases ezd : z = d.fvarId
        · subst ezd; simp [Ne.symm htd, Ne.symm htx_ne]
        · by_cases ezt : z = t
          · subst ezt; simp [htd]
          · simp [ezd, ezt]
    have hcons_lift : ∀ j₂, Γ₂ x = some j₂ → ∃ j₁, Γ_ x = some j₁ ∧ j₁.ty = j₂.ty ∧
        (j₂.IsLive → j₁.IsLive) ∧ (j₂.IsRef → j₁.IsRef) ∧ (j₂.NonPtr → j₁.NonPtr) := by
      intro j₂ hj₂
      by_cases exy : x = y
      · subst exy
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases hx : Γ_ x with
        | none => rw [hx] at hcons; cases hcons
        | some j₁ =>
          rw [hx] at hcons
          rcases j₁ with ⟨m₁, ty₁, c₁⟩
          cases m₁ with
          | nonref | persistent => cases hcons; rw [hx] at hj₂; cases hj₂; exact ⟨_, rfl, rfl, id, id, id⟩
          | token => cases hcons
          | obj n₁ e₁ b₁ =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hj₂
              cases hmo : Mode.obj? (n₁ - 1) b₁ with
              | none => rw [hmo] at hj₂; cases hj₂
              | some m' =>
                rw [hmo, Option.map_some, Option.some.injEq] at hj₂; subst hj₂
                refine ⟨_, rfl, rfl, fun _ => trivial, fun _ => trivial, fun hnp => ?_⟩
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo
                cases hnp.1
            · cases hcons
      · rw [consumeArg_ne hcons exy] at hj₂; exact ⟨j₂, hj₂, rfl, id, id, id⟩
    have hcons_bind : ∀ m_d, (Γ_.bind d.fvarId d.type m_d).consumeArg (.fvar y) =
        some (Γ₂.bind d.fvarId d.type m_d) := fun m_d => by
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
      have hy_b : (Γ_.bind d.fvarId d.type m_d) y = Γ_ y := by simp [RcCtx.bind, RcCtx.set, hyd]
      rw [hy_b]
      cases hy : Γ_ y with
      | none => rw [hy] at hcons; cases hcons
      | some iy =>
        rw [hy] at hcons
        rcases iy with ⟨my, tyy, cy⟩
        cases my with
        | nonref | persistent => cases hcons; rfl
        | token => cases hcons
        | obj ny ey by_ =>
          simp only at hcons ⊢; split at hcons
          · rename_i hny; simp only [hny, ↓reduceIte]; cases hcons; congr 1
            funext z; by_cases e1 : z = y
            · subst e1; simp [RcCtx.bind, RcCtx.set, hyd]
            · by_cases e2 : z = d.fvarId
              · subst e2; simp [RcCtx.bind, RcCtx.set, Ne.symm hyd]
              · simp [RcCtx.bind, RcCtx.set, e1, e2]
          · cases hcons
    have hfld_b : (X_.bindLet d.fvarId d.value).flds y = some (t, j) := by
      simpa [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hyd] using hfld
    rcases ih hfrΓ₂ hfrX₂ htx₂ hc with hde | ⟨m_d, hlet₂, hmd_cases, hbody⟩
    · left
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde ⊢
        obtain ⟨j₂, hj₂, hnp₂⟩ := hde
        obtain ⟨j₁, hj₁, -, -, -, hnp₁⟩ := hcons_lift j₂ hj₂
        exact ⟨j₁, hj₁, hnp₁ hnp₂⟩
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · have hlet₁ : LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) :=
        letTyped_read_lift hread hlet₂ hcons_lift
      right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
      rcases hbody with hk_un | ⟨hig₂, hk_used⟩
      · exact .inl (.cover htok hfl hfld_b harg hcons hwf₂ (hX_comm.symm ▸ hk_un))
      · right
        have hwf₂_b : (Γ₂.bind d.fvarId d.type m_d).WF := by
          rcases hmd_cases with rfl | rfl
          · exact wf_bind_nonref hwf₂ hfrΓ₂
          · by_cases hpr : d.type.isPossibleRef = true
            · obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ rfl hpr
              exact wf_bind_oproj hwf₂ hfrΓ₂ hjx₂ hjl₂ hjig₂
            · have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
              have hbe : Γ₂.bind d.fvarId d.type (.obj 0 false (some [x])) = Γ₂.bind d.fvarId d.type .nonref := by
                funext z; by_cases e : z = d.fvarId <;> simp [RcCtx.bind, RcCtx.set, e, hpr']
              rw [hbe]; exact wf_bind_nonref hwf₂ hfrΓ₂
        have harg_b : (Γ_.bind d.fvarId d.type m_d).ArgObj (.fvar y) := by
          obtain ⟨iy, hiy, hobjy⟩ := harg
          exact ⟨iy, by simpa [RcCtx.bind, RcCtx.set, hyd] using hiy, hobjy⟩
        refine ⟨fun hmd hpr => ?_, .cover htok hfl hfld_b harg_b (hcons_bind m_d) hwf₂_b (hX_comm.symm ▸ hk_used)⟩
        obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ hmd hpr
        obtain ⟨jx₁, hjx₁, hty, hjl₁, -, -⟩ := hcons_lift jx₂ hjx₂
        exact ⟨jx₁, hjx₁, hjl₁ hjl₂, hty.symm ▸ hjig₂⟩
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    have hzd : z ≠ d.fvarId := fun e => by subst e; rw [hfrΓ] at hz; cases hz
    have hqd : q ≠ d.fvarId := fun e => by subst e; rw [hfrΓ] at hq; cases hq
    let Γ₂ := Γ_.set z (some { iz with mode := .obj nz false (some [q]) })
    have hfrΓ₂ : Γ₂ d.fvarId = none := by simpa [Γ₂, RcCtx.set, Ne.symm hzd] using hfrΓ
    have hlift_x : ∀ j₂, Γ₂ x = some j₂ → ∃ j₁, Γ_ x = some j₁ ∧ j₁.ty = j₂.ty ∧
        (j₂.IsLive → j₁.IsLive) ∧ (j₂.IsRef → j₁.IsRef) ∧ (j₂.NonPtr → j₁.NonPtr) := by
      intro j₂ hj₂
      by_cases exz : x = z
      · subst exz
        simp only [Γ₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hj₂; subst hj₂
        refine ⟨iz, hz, rfl, fun _ => by simp [VarInfo.IsLive, hzm],
          fun _ => by simp [VarInfo.IsRef, hzm], fun hnp => by cases hnp.1⟩
      · exact ⟨j₂, by simpa [Γ₂, RcCtx.set, exz] using hj₂, rfl, id, id, id⟩
    have hfld_b : (X_.bindLet d.fvarId d.value).flds z = some (q, j) := by
      simpa [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hzd] using hfld
    have hset_comm : ∀ m_d, (Γ_.bind d.fvarId d.type m_d).set z (some { iz with mode := .obj nz false (some [q]) }) =
        Γ₂.bind d.fvarId d.type m_d := fun m_d => by
      funext w; by_cases e1 : w = z
      · subst e1; simp [Γ₂, RcCtx.bind, RcCtx.set, hzd]
      · by_cases e2 : w = d.fvarId
        · subst e2; simp [Γ₂, RcCtx.bind, RcCtx.set, Ne.symm hzd]
        · simp [Γ₂, RcCtx.bind, RcCtx.set, e1, e2]
    rcases ih hfrΓ₂ hfrX htx hc with hde | ⟨m_d, hlet₂, hmd_cases, hbody⟩
    · left
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde ⊢
        obtain ⟨j₂, hj₂, hnp₂⟩ := hde
        obtain ⟨j₁, hj₁, -, -, -, hnp₁⟩ := hlift_x j₂ hj₂
        exact ⟨j₁, hj₁, hnp₁ hnp₂⟩
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · have hlet₁ : LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) :=
        letTyped_read_lift hread hlet₂ hlift_x
      right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
      rcases hbody with hk_un | ⟨hig₂, hk_used⟩
      · exact .inl (.reback hfld_b hzq hz hzm hq hqm hig hk_un)
      · right
        refine ⟨fun hmd hpr => ?_, ?_⟩
        · obtain ⟨jx₂, hjx₂, hjl₂, hjig₂⟩ := hig₂ hmd hpr
          obtain ⟨jx₁, hjx₁, hty, hjl₁, -, -⟩ := hlift_x jx₂ hjx₂
          exact ⟨jx₁, hjx₁, hjl₁ hjl₂, hty.symm ▸ hjig₂⟩
        · refine .reback hfld_b hzq (by simpa [RcCtx.bind, RcCtx.set, hzd] using hz) hzm
            (by simpa [RcCtx.bind, RcCtx.set, hqd] using hq) hqm hig ?_
          rw [hset_comm]; exact hk_used
  | deadEnd hde => cases hc; exact .inl hde
  | isShared hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | isSharedCases _ hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | tokOproj hv _ _ htok =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
    rw [htx] at htok; cases htok
  | @let_ J_ Γ_ X_ decl_ k_ Γ' Γ'' _ _ hlet hd hwf'' hk' _ =>
    cases hc
    have hlet_ex : ∃ m_d,
        Γ' = Γ_.bind d.fvarId d.type m_d ∧
        LetTyped S Γ_ d.fvarId d.type d.value (Γ_.bind d.fvarId d.type m_d) ∧
        (m_d = .nonref ∨ m_d = .obj 0 false (some [x])) ∧
        (m_d = .obj 0 false (some [x]) → ∃ jx, Γ_ x = some jx ∧ jx.IsLive) := by
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩ <;> rw [hv] at hlet ⊢
      · cases hlet with
        | oproj h1' h2 h3 => exact ⟨.obj 0 false (some [x]), rfl, .oproj h1' h2 h3, .inr rfl, fun _ => ⟨_, h2, isLive_of_isRef h3⟩⟩
      · cases hlet with
        | unbox h1' h2 h3 h4 => exact ⟨.nonref, rfl, .unbox h1' h2 h3 h4, .inl rfl, fun h => by cases h⟩
      · cases hlet with
        | uproj h1' h2 h3 => exact ⟨.nonref, rfl, .uproj h1' h2 h3, .inl rfl, fun h => by cases h⟩
      · cases hlet with
        | sproj h1' h2 h3 => exact ⟨.nonref, rfl, .sproj h1' h2 h3, .inl rfl, fun h => by cases h⟩
    obtain ⟨m_d, rfl, hlet₁, hmd_cases, hmd_live⟩ := hlet_ex
    right; refine ⟨m_d, hlet₁, hmd_cases, ?_⟩
    cases hd_d : Γ'' d.fvarId with
    | none =>
      have hdt : Γ_.DropsTo Γ'' := by
        intro z
        by_cases ezd : z = d.fvarId
        · rw [ezd, hfrΓ, hd_d]; trivial
        · have hdz := hd z; simpa [RcCtx.bind, RcCtx.set, ezd] using hdz
      exact .inl (.weaken hdt hwf'' (.refl _) hk')
    | some id'' =>
      right
      refine ⟨fun hmd hpr => ?_, .weaken hd hwf'' (.refl _) hk'⟩
      subst hmd
      have hdt_d := hd d.fvarId
      rw [hd_d] at hdt_d
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr] at hdt_d
      obtain ⟨-, -, hmd'⟩ := hdt_d
      cases hmid : id''.mode with
      | nonref | persistent | token => rw [hmid] at hmd'; exact hmd'.elim
      | obj n'' e'' b'' =>
        rw [hmid] at hmd'
        obtain ⟨rfl, -, hb''⟩ := hmd'
        rcases hb'' with rfl | ⟨hpos, -⟩
        · obtain ⟨jx'', hjx'', -, hjxig⟩ := hwf'' d.fvarId id'' 0 e'' [x] hd_d hmid x List.mem_cons_self
          obtain ⟨jx, hjx, hjxl⟩ := hmd_live rfl
          have hne := hne_xd Γ_ jx hfrΓ hjx
          have hdx := hd x; simp only [RcCtx.bind, RcCtx.set, hne, ↓reduceIte, hjx, hjx''] at hdx
          exact ⟨jx, hjx, hjxl, hdx.1 ▸ hjxig⟩
        · omega
  | _ => cases hc

/-- Lemma 2: commute a projection or scalar read left past `inc p 1`. -/
private theorem comm_let_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p : FVarId} {chk1 : Bool} {d : LetDecl .impure} {k : Code .impure} {x : FVarId} {hinc}
    (hread : IsReadOf d.value x) (hne_d : d.fvarId ≠ p)
    (hfrΓ : Γ d.fvarId = none) (hfrX : X.toks d.fvarId = none) (htx : X.toks x = none)
    (hdisj : Disj Γ X) (hgood : GoodForInc Γ p)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 chk1 false (.let d k) hinc)) :
    RcTypedTok S retTy rl? J Γ X (.let d (.inc p 1 chk1 false k hinc)) := by
  -- Inner helper when `Γ'.WF` holds (the main case, via `rcTypedTok_after_read`)
  have hwf_case : ∀ {J' Γ' X' ip mp},
      Γ'.WF → Γ' d.fvarId = none → X'.toks d.fvarId = none → X'.toks x = none →
      Γ' p = some ip → IncMode ip 1 chk1 mp → (chk1 = false → ip.IsPtr) → ip.IsObj →
      RcTypedTok S retTy rl? J' (Γ'.set p (some { ip with mode := mp })) X' (.let d k) →
      RcTypedTok S retTy rl? J' Γ' X' (.let d (.inc p 1 chk1 false k hinc)) := by
    intro J' Γ' X' ip mp hwf' hfrΓ' hfrX' htx' hp hm hchk1 hobj1 hk
    let Γ₁ := Γ'.set p (some { ip with mode := mp })
    have hfrΓ₁ : Γ₁ d.fvarId = none := by simpa [Γ₁, RcCtx.set, hne_d] using hfrΓ'
    have hlift_x : ∀ j₁, Γ₁ x = some j₁ → ∃ j₀, Γ' x = some j₀ ∧ j₀.ty = j₁.ty ∧
        (j₁.IsLive → j₀.IsLive) ∧ (j₁.IsRef → j₀.IsRef) ∧ (j₁.NonPtr → j₀.NonPtr) := by
      intro j₁ hj₁
      by_cases exp : x = p
      · subst exp
        simp only [Γ₁, RcCtx.set, ↓reduceIte, Option.some.injEq] at hj₁; subst hj₁
        refine ⟨ip, hp, rfl, ?_, ?_, ?_⟩
        · intro _; rcases ip with ⟨mi, _, _⟩; cases mi with | token => simp [IncMode] at hm | _ => trivial
        · intro hr; rcases ip with ⟨mi, _, _⟩; cases mi with
          | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; exact False.elim hr
          | obj _ _ _ | persistent => trivial
          | token => simp [IncMode] at hm
        · intro hnp; rcases ip with ⟨mi, _, _⟩; cases mi with
          | nonref => exact ⟨rfl, hnp.2.1, hnp.2.2⟩
          | obj _ _ _ => simp only [IncMode] at hm; subst hm; cases hnp.1
          | persistent => simp only [IncMode] at hm; subst hm; cases hnp.1
          | token => simp [IncMode] at hm
      · exact ⟨j₁, by simpa [Γ₁, RcCtx.set, exp] using hj₁, rfl, id, id, id⟩
    rcases rcTypedTok_after_read hread hfrΓ₁ hfrX' htx' hk with hde | ⟨m_d, hlet₁, hmd_cases, hbody⟩
    · rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde
        obtain ⟨j₁, hj₁, hnp₁⟩ := hde
        obtain ⟨j₀, hj₀, -, -, -, hnp₀⟩ := hlift_x j₁ hj₁
        exact .deadEnd (by simp only [hv, LetValue.DeadEnd]; exact ⟨j₀, hj₀, hnp₀ hnp₁⟩)
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    · have hlet₀ : LetTyped S Γ' d.fvarId d.type d.value (Γ'.bind d.fvarId d.type m_d) :=
        letTyped_read_lift hread hlet₁ hlift_x
      rcases hbody with hk_un | ⟨hig₁, hk_used⟩
      · have hdrop_self : (Γ'.bind d.fvarId d.type m_d).DropsTo Γ' := by
          intro z
          by_cases ezd : z = d.fvarId
          · rw [ezd, hfrΓ']; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]
            rcases hmd_cases with rfl | rfl <;> (by_cases hpr : d.type.isPossibleRef <;> simp [hpr])
          · simp only [RcCtx.bind, RcCtx.set, ezd, ↓reduceIte]; exact dropPt_refl _
        exact .let_ hfrΓ' hfrX' hlet₀ hdrop_self hwf'
          (.inc hp hm (fun h => by cases h) hchk1 hobj1 (by omega) hk_un)
      · have hwf'_b : (Γ'.bind d.fvarId d.type m_d).WF := by
          rcases hmd_cases with rfl | rfl
          · exact wf_bind_nonref hwf' hfrΓ'
          · by_cases hpr : d.type.isPossibleRef = true
            · obtain ⟨jx₁, hjx₁, hjl₁, hjig₁⟩ := hig₁ rfl hpr
              obtain ⟨jx₀, hjx₀, hty, hjl₀, -, -⟩ := hlift_x jx₁ hjx₁
              exact wf_bind_oproj hwf' hfrΓ' hjx₀ (hjl₀ hjl₁) (hty.symm ▸ hjig₁)
            · have hpr' : d.type.isPossibleRef = false := Bool.eq_false_iff.2 hpr
              have hbe : Γ'.bind d.fvarId d.type (.obj 0 false (some [x])) = Γ'.bind d.fvarId d.type .nonref := by
                funext z; by_cases e : z = d.fvarId <;> simp [RcCtx.bind, RcCtx.set, e, hpr']
              rw [hbe]; exact wf_bind_nonref hwf' hfrΓ'
        have hp_b : (Γ'.bind d.fvarId d.type m_d) p = some ip := by
          simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_d] using hp
        have hset_comm : (Γ'.bind d.fvarId d.type m_d).set p (some { ip with mode := mp }) =
            Γ₁.bind d.fvarId d.type m_d := by
          funext z; by_cases e1 : z = p
          · subst e1; simp [Γ₁, RcCtx.bind, RcCtx.set, Ne.symm hne_d]
          · by_cases e2 : z = d.fvarId
            · subst e2; simp [Γ₁, RcCtx.bind, RcCtx.set, hne_d]
            · simp [Γ₁, RcCtx.bind, RcCtx.set, e1, e2]
        exact .let_ hfrΓ' hfrX' hlet₀ (.refl _) hwf'_b
          (.inc hp_b hm (fun h => by cases h) hchk1 hobj1 (by omega) (hset_comm.symm ▸ hk_used))
  -- Now strip outer structural rules before `inc p 1`
  refine inc_strip_outer (fun Γ' X' => Γ' d.fvarId = none ∧ X'.toks d.fvarId = none ∧ X'.toks x = none)
    (fun hQ hd _ hX => ⟨hd.weak.dom hQ.1, TokCtx.DropsTo.toks_none hX hQ.2.1, TokCtx.DropsTo.toks_none hX hQ.2.2⟩)
    (fun {Γ_ Γ₁ X_ t ti j y} hQ htok _ _ _ hcons _ => by
      have h1 : d.fvarId ≠ t := fun e => by subst e; rw [hQ.2.1] at htok; cases htok
      have h2 : x ≠ t := fun e => by subst e; rw [hQ.2.2] at htok; cases htok
      exact ⟨(consumeArg_weak hcons).dom hQ.1,
        by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, h1] using hQ.2.1,
        by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, h2] using hQ.2.2⟩)
    (fun {Γ_ X_ t ti} hQ htok _ _ _ _ => by
      have h1 : d.fvarId ≠ t := fun e => by subst e; rw [hQ.2.1] at htok; cases htok
      have h2 : x ≠ t := fun e => by subst e; rw [hQ.2.2] at htok; cases htok
      exact ⟨by simpa [RcCtx.set, h1] using hQ.1,
        by simpa [TokCtx.setTok, h1] using hQ.2.1,
        by simpa [TokCtx.setTok, h2] using hQ.2.2⟩)
    (fun hQ hcons _ => ⟨(consumeArg_weak hcons).dom hQ.1, hQ.2.1, hQ.2.2⟩)
    (fun {Γ_ X_ z q j iz _ _ _ _ _ _} hQ _ _ hz _ _ _ _ => by
      have h1 : d.fvarId ≠ z := fun e => by subst e; rw [hQ.1] at hz; cases hz
      exact ⟨by simpa [RcCtx.set, h1] using hQ.1, hQ.2.1, hQ.2.2⟩)
    (fun {J' Γ' X' ip mp} hdisj' hgood' hQ' hp hm hchk1 hobj1 hk => ?_)
    hdisj hgood ⟨hfrΓ, hfrX, htx⟩ h
  rcases hgood' with hwf' | hne0
  · exact hwf_case hwf' hQ'.1 hQ'.2.1 hQ'.2.2 hp hm hchk1 hobj1 hk
  · -- `hne0`: `ip.mode ≠ .obj 0 e b`. Strip `weakenJ`/`convert`/`reback` until `weaken`/`cover`/`leak`/`let_`/`deadEnd`.
    have hne0_ip : ∀ e b, ip.mode ≠ .obj 0 e b := fun e b => hne0 ip e b hp
    clear hne0
    generalize hΓ₁ : Γ'.set p (some { ip with mode := mp }) = Γ₁ at hk
    generalize hc : Code.let d k = code at hk
    induction hk generalizing Γ' ip mp with
    | @weaken J_ Γ₁_ Γ₂ X_ X₂ c_ hd hwf₂ hX hk' _ =>
      subst hΓ₁; subst hc
      obtain ⟨ip', mp', hΓ_drops, hwf_pre, hp', hm', -, -, hptr', hobj', hdt_pre⟩ :=
        mkPreInc_build hp hm hne0_ip hd hwf₂
      exact .weaken hΓ_drops hwf_pre hX
        (hwf_case hwf_pre (hΓ_drops.weak.dom hQ'.1) (TokCtx.DropsTo.toks_none hX hQ'.2.1)
          (TokCtx.DropsTo.toks_none hX hQ'.2.2) hp' hm' (fun hc' => hptr' (hchk1 hc'))
          (hobj' hobj1) (.weaken hdt_pre hwf₂ (.refl _) hk'))
    | weakenJ hJ _ ih =>
      exact .weakenJ hJ (ih hdisj' hQ' hp hm hchk1 hobj1 hne0_ip hΓ₁ hc)
    | @cover J_ Γ₁_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ hk' _ =>
      subst hΓ₁; subst hc
      have hwf' := wf_of_inc_consume hp hm hne0_ip hcons hwf₂
      exact hwf_case hwf' hQ'.1 hQ'.2.1 hQ'.2.2 hp hm hchk1 hobj1
        (.cover htok hfl hfld harg hcons hwf₂ hk')
    | @leak J_ Γ₁_ X_ y Γ₂ c_ hcons hwf₂ hk' _ =>
      subst hΓ₁; subst hc
      have hwf' := wf_of_inc_consume hp hm hne0_ip hcons hwf₂
      exact hwf_case hwf' hQ'.1 hQ'.2.1 hQ'.2.2 hp hm hchk1 hobj1 (.leak hcons hwf₂ hk')
    | @convert J_ Γ₁_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
      subst hΓ₁; subst hc
      have htp : t ≠ p := fun e => by
        subst e; have := hdisj' t (by simp [hp]); rw [htok] at this; cases this
      have htd : t ≠ d.fvarId := fun e => by subst e; rw [hQ'.2.1] at htok; cases htok
      have htx_ne : t ≠ x := fun e => by subst e; rw [hQ'.2.2] at htok; cases htok
      have hΓ't : Γ' t = none := by simpa [RcCtx.set, htp] using hnone
      have hdisj_c : Disj (Γ'.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
        intro z hz; by_cases ezt : z = t
        · subst ezt; simp [TokCtx.setTok]
        · simp only [TokCtx.setTok, ezt, ↓reduceIte]; exact hdisj' z (by simpa [RcCtx.set, ezt] using hz)
      have hset_comm : (Γ'.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).set p (some { ip with mode := mp }) =
          (Γ'.set p (some { ip with mode := mp })).set t (some ⟨.obj 1 true none, ti.ty, none⟩) := by
        funext z; by_cases e1 : z = p
        · subst e1; simp [RcCtx.set, Ne.symm htp]
        · by_cases e2 : z = t
          · subst e2; simp [RcCtx.set, htp]
          · simp [RcCtx.set, e1, e2]
      exact .convert htok hfl hgarb hΓ't hpr
        (ih hdisj_c
          ⟨by simpa [RcCtx.set, Ne.symm htd] using hQ'.1,
           by simpa [TokCtx.setTok, Ne.symm htd] using hQ'.2.1,
           by simpa [TokCtx.setTok, Ne.symm htx_ne] using hQ'.2.2⟩
          (by simpa [RcCtx.set, Ne.symm htp] using hp) hm hchk1 hobj1 hne0_ip hset_comm rfl)
    | @reback J_ Γ₁_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
      subst hΓ₁; subst hc
      have hzd : z ≠ d.fvarId := fun e => by
        subst e; simp only [RcCtx.set, hne_d, ↓reduceIte] at hz; rw [hQ'.1] at hz; cases hz
      by_cases ezp : z = p
      · subst ezp
        simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz; subst hz
        have hq' : Γ' q = some iq := by simpa [RcCtx.set, Ne.symm hzq] using hq
        rcases ip with ⟨mi, ty, ci⟩
        cases mi with
        | token => simp only [IncMode] at hm
        | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; cases hzm
        | persistent => simp only [IncMode] at hm; subst hm; cases hzm
        | obj np ep bp =>
          simp only [IncMode] at hm; subst hm; cases hzm
          have hnp0 : np ≠ 0 := fun h0 => by subst h0; exact hne0_ip ep bz rfl
          let ip' : VarInfo := ⟨.obj np false (some [q]), ty, ci⟩
          have hset_eq : (Γ'.set z (some ip')).set z (some { ip' with mode := .obj (np + 1) false (some [q]) }) =
              (Γ'.set z (some ⟨.obj (np + 1) false bz, ty, ci⟩)).set z (some ⟨.obj (np + 1) false (some [q]), ty, ci⟩) := by
            funext w; by_cases ew : w = z <;> simp [RcCtx.set, ew, ip']
          exact .reback hfld hzq hp rfl hq' hqm hig
            (ih (ip := ip') (mp := .obj (np + 1) false (some [q]))
              (disj_of_set_some hdisj' (hdisj' z (by simp [hp])))
              ⟨by simpa [RcCtx.set, Ne.symm hzd] using hQ'.1, hQ'.2.1, hQ'.2.2⟩
              (by simp [RcCtx.set, ip']) (by simp [IncMode, ip']) hchk1 hobj1
              (fun _ _ h => by cases h; exact hnp0 rfl) hset_eq rfl)
      · have hz' : Γ' z = some iz := by simpa [RcCtx.set, ezp] using hz
        by_cases eqp : q = p
        · subst eqp
          simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hq; subst hq
          rcases ip with ⟨mi, ty, ci⟩
          cases mi with
          | token => simp only [IncMode] at hm
          | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; cases hqm
          | persistent => simp only [IncMode] at hm; subst hm; cases hqm
          | obj np ep bp =>
            simp only [IncMode] at hm; subst hm; cases hqm
            have hset_comm : (Γ'.set z (some { iz with mode := .obj nz false (some [q]) })).set q
                (some ⟨.obj (np + 1) false none, ty, ci⟩) =
                (Γ'.set q (some ⟨.obj (np + 1) false none, ty, ci⟩)).set z
                  (some { iz with mode := .obj nz false (some [q]) }) := by
              funext w; by_cases e1 : w = q
              · subst e1; simp [RcCtx.set, Ne.symm ezp]
              · by_cases e2 : w = z
                · subst e2; simp [RcCtx.set, ezp]
                · simp [RcCtx.set, e1, e2]
            exact .reback hfld hzq hz' hzm hp rfl hig
              (ih (disj_of_set_some hdisj' (hdisj' z (by simp [hz'])))
                ⟨by simpa [RcCtx.set, Ne.symm hzd] using hQ'.1, hQ'.2.1, hQ'.2.2⟩
                (by simpa [RcCtx.set, Ne.symm ezp] using hp) (by simp [IncMode]) hchk1 hobj1 hne0_ip hset_comm rfl)
        · have hq' : Γ' q = some iq := by simpa [RcCtx.set, eqp] using hq
          have hset_comm : (Γ'.set z (some { iz with mode := .obj nz false (some [q]) })).set p
              (some { ip with mode := mp }) =
              (Γ'.set p (some { ip with mode := mp })).set z
                (some { iz with mode := .obj nz false (some [q]) }) := by
            funext w; by_cases e1 : w = p
            · subst e1; simp [RcCtx.set, Ne.symm ezp]
            · by_cases e2 : w = z
              · subst e2; simp [RcCtx.set, ezp]
              · simp [RcCtx.set, e1, e2]
          exact .reback hfld hzq hz' hzm hq' hqm hig
            (ih (disj_of_set_some hdisj' (hdisj' z (by simp [hz'])))
              ⟨by simpa [RcCtx.set, Ne.symm hzd] using hQ'.1, hQ'.2.1, hQ'.2.2⟩
              (by simpa [RcCtx.set, Ne.symm ezp] using hp) hm hchk1 hobj1 hne0_ip hset_comm rfl)
    | deadEnd hde =>
      subst hΓ₁; cases hc
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · simp only [hv, LetValue.DeadEnd] at hde
        obtain ⟨j₁, hj₁, hnp₁⟩ := hde
        by_cases exp : x = p
        · subst exp
          simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj₁; subst hj₁
          have hnp0 : ip.NonPtr := by
            rcases ip with ⟨mi, ty, ci⟩
            cases mi with
            | nonref => exact ⟨rfl, hnp₁.2.1, hnp₁.2.2⟩
            | obj _ _ _ => simp only [IncMode] at hm; subst hm; cases hnp₁.1
            | persistent => simp only [IncMode] at hm; subst hm; cases hnp₁.1
            | token => simp [IncMode] at hm
          exact .deadEnd (by simp only [hv, LetValue.DeadEnd]; exact ⟨ip, hp, hnp0⟩)
        · exact .deadEnd (by simp only [hv, LetValue.DeadEnd]; exact ⟨j₁, by simpa [RcCtx.set, exp] using hj₁, hnp₁⟩)
      all_goals simp only [hv, LetValue.DeadEnd] at hde
    | isShared hv =>
      cases hc
      rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
    | isSharedCases _ hv =>
      cases hc
      rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
    | tokOproj hv _ _ htok =>
      cases hc
      rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
      rw [hQ'.2.2] at htok; cases htok
    | @let_ J_ Γ₁_ X_ decl_ k_ Γ₁' Γ₁'' _ _ hlet hd hwf'' hk' _ =>
      subst hΓ₁; cases hc
      have hlift_x : ∀ j₁, (Γ'.set p (some { ip with mode := mp })) x = some j₁ →
          ∃ j₀, Γ' x = some j₀ ∧ j₀.ty = j₁.ty ∧
            (j₁.IsLive → j₀.IsLive) ∧ (j₁.IsRef → j₀.IsRef) ∧ (j₁.NonPtr → j₀.NonPtr) := by
        intro j₁ hj₁
        by_cases exp : x = p
        · subst exp
          simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hj₁; subst hj₁
          refine ⟨ip, hp, rfl, ?_, ?_, ?_⟩
          · intro _; rcases ip with ⟨mi, _, _⟩; cases mi with | token => simp [IncMode] at hm | _ => trivial
          · intro hr; rcases ip with ⟨mi, _, _⟩; cases mi with
            | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; exact False.elim hr
            | obj _ _ _ | persistent => trivial
            | token => simp [IncMode] at hm
          · intro hnp; rcases ip with ⟨mi, _, _⟩; cases mi with
            | nonref => exact ⟨rfl, hnp.2.1, hnp.2.2⟩
            | obj _ _ _ => simp only [IncMode] at hm; subst hm; cases hnp.1
            | persistent => simp only [IncMode] at hm; subst hm; cases hnp.1
            | token => simp [IncMode] at hm
        · exact ⟨j₁, by simpa [RcCtx.set, exp] using hj₁, rfl, id, id, id⟩
      have hlet_ex : ∃ m_d,
          Γ₁' = (Γ'.set p (some { ip with mode := mp })).bind d.fvarId d.type m_d ∧
          LetTyped S Γ' d.fvarId d.type d.value (Γ'.bind d.fvarId d.type m_d) := by
        rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩ <;> rw [hv] at hlet ⊢
        · cases hlet with
          | oproj h1' h2 h3 =>
            obtain ⟨j₀, hj₀, -, -, hr₀, -⟩ := hlift_x _ h2; exact ⟨_, rfl, .oproj h1' hj₀ (hr₀ h3)⟩
        · cases hlet with
          | unbox h1' h2 h3 h4 =>
            obtain ⟨j₀, hj₀, hty, hl₀, -, -⟩ := hlift_x _ h2
            exact ⟨_, rfl, .unbox h1' hj₀ (hl₀ h3) (by simpa [VarInfo.IsObj, hty] using h4)⟩
        · cases hlet with
          | uproj h1' h2 h3 =>
            obtain ⟨j₀, hj₀, -, -, hr₀, hnp₀⟩ := hlift_x _ h2
            exact ⟨_, rfl, .uproj h1' hj₀ (h3.elim (fun h => .inl (hr₀ h)) (fun h => .inr (hnp₀ h)))⟩
        · cases hlet with
          | sproj h1' h2 h3 =>
            obtain ⟨j₀, hj₀, -, -, hr₀, hnp₀⟩ := hlift_x _ h2
            exact ⟨_, rfl, .sproj h1' hj₀ (h3.elim (fun h => .inl (hr₀ h)) (fun h => .inr (hnp₀ h)))⟩
      obtain ⟨m_d, rfl, hlet₀⟩ := hlet_ex
      have hp_b : (Γ'.bind d.fvarId d.type m_d) p = some ip := by
        simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_d] using hp
      have hset_comm : (Γ'.bind d.fvarId d.type m_d).set p (some { ip with mode := mp }) =
          (Γ'.set p (some { ip with mode := mp })).bind d.fvarId d.type m_d := by
        funext z; by_cases e1 : z = p
        · subst e1; simp [RcCtx.bind, RcCtx.set, Ne.symm hne_d]
        · by_cases e2 : z = d.fvarId
          · subst e2; simp [RcCtx.bind, RcCtx.set, hne_d]
          · simp [RcCtx.bind, RcCtx.set, e1, e2]
      obtain ⟨ip', mp', hΓ_drops, hwf_mid, hp_mid, hm_mid, -, -, hptr_mid, hobj_mid, hdt_mid⟩ :=
        mkPreInc_build hp_b hm hne0_ip (hset_comm.symm ▸ hd) hwf''
      exact .let_ hQ'.1 hQ'.2.1 hlet₀ hΓ_drops hwf_mid
        (.inc hp_mid hm_mid (fun h => by cases h) (fun hc' => hptr_mid (hchk1 hc'))
          (hobj_mid hobj1) (by omega) (.weaken hdt_mid hwf'' (.refl _) hk'))
    | _ => cases hc

/-! ## Lemma 4: commuting `inc y n chk2 false` left past `inc p 1` -/

/-- `y` cannot be upgraded from `.nonref` to `.obj`/`.persistent` when `chk2 = false`. -/
private def NotUpgradeable (Γ : RcCtx) (y : FVarId) (chk2 : Bool) : Prop :=
  ∀ iy, Γ y = some iy → iy.mode = .nonref → chk2 = true ∨ iy.ty.isPossibleRef = false

private theorem notUpgradeable_drops {Γ Γ' : RcCtx} {y : FVarId} {chk2 : Bool}
    (hnu : NotUpgradeable Γ y chk2) (hd : Γ.DropsTo Γ') : NotUpgradeable Γ' y chk2 := by
  intro iy' hy' hmn'
  have hdy := hd y; rw [hy'] at hdy
  cases hy : Γ y with
  | none => rw [hy] at hdy; exact hdy.elim
  | some iy =>
    rw [hy] at hdy
    obtain ⟨hty, -, hmd⟩ := hdy
    rcases iy with ⟨m, ty, c⟩
    cases m with
    | nonref => rw [hty]; exact hnu _ hy rfl
    | obj _ _ _ | persistent | token => rw [hmn'] at hmd; exact hmd.elim

private theorem notUpgradeable_consumeArg {Γ Γ' : RcCtx} {y z : FVarId} {chk2 : Bool}
    (hnu : NotUpgradeable Γ y chk2) (hc : Γ.consumeArg (.fvar z) = some Γ') :
    NotUpgradeable Γ' y chk2 := by
  intro iy' hy' hmn'
  by_cases eyz : y = z
  · subst eyz
    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hc
    cases hy : Γ y with
    | none => rw [hy] at hc; cases hc
    | some iy =>
      rw [hy] at hc
      rcases iy with ⟨m, ty, c⟩
      cases m with
      | nonref => cases hc; rw [hy] at hy'; cases hy'; exact hnu _ hy rfl
      | persistent => cases hc; rw [hy] at hy'; cases hy'; cases hmn'
      | token => cases hc
      | obj n e b =>
        simp only at hc; split at hc
        · cases hc; simp only [RcCtx.set, ↓reduceIte] at hy'
          cases hmo : Mode.obj? (n - 1) b with
          | none => rw [hmo] at hy'; cases hy'
          | some m' =>
            rw [hmo, Option.map_some, Option.some.injEq] at hy'; subst hy'
            simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hmn'
        · cases hc
  · rw [consumeArg_ne hc eyz] at hy'; exact hnu iy' hy' hmn'

/-- Extracts `inc y n chk2 false` across leading structural rules of `hk`
(when `X.toks y = none` and `NotUpgradeable Γ₁ y chk2`). -/
private theorem rcTypedTok_after_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ₁ : RcCtx} {X : TokCtx} {y : FVarId} {n : Nat} {chk2 : Bool} {k : Code .impure} {h2}
    (hty_none : X.toks y = none) (hnu : NotUpgradeable Γ₁ y chk2)
    (hk : RcTypedTok S retTy rl? J Γ₁ X (.inc y n chk2 false k h2)) :
    ∃ iy my, Γ₁ y = some iy ∧ IncMode iy n chk2 my ∧
      (chk2 = false → iy.IsPtr) ∧ iy.IsObj ∧ 0 < n ∧
      RcTypedTok S retTy rl? J (Γ₁.set y (some { iy with mode := my })) X k := by
  generalize hc : Code.inc y n chk2 false k h2 = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hd hwf₂ hX _ ih =>
    have hty₂ : X₂.toks y = none := TokCtx.DropsTo.toks_none hX hty_none
    obtain ⟨iy₂, my₂, hy₂, hm₂, hptr₂, hobj₂, hn, hk₂⟩ := ih hty₂ (notUpgradeable_drops hnu hd) hc
    have hdy := hd y; rw [hy₂] at hdy
    cases h1y : Γ_ y with
    | none => rw [h1y] at hdy; exact hdy.elim
    | some iy₁ =>
      rw [h1y] at hdy
      have hobj₁ : iy₁.IsObj := by simpa [VarInfo.IsObj, hdy.1] using hobj₂
      have hptr₁ : chk2 = false → iy₁.IsPtr := fun hc' => dropPt_isPtr hdy (hptr₂ hc')
      rcases iy₁ with ⟨m₁, ty₁, c₁⟩
      cases m₁ with
      | token =>
        obtain ⟨-, -, hmd⟩ := hdy
        rcases iy₂ with ⟨m₂, _, _⟩; cases m₂ <;> simp_all [IncMode]
      | persistent =>
        obtain ⟨hty, hct, hmd⟩ := hdy
        rcases iy₂ with ⟨m₂, ty₂, c₂⟩; cases m₂ with
        | persistent =>
          simp only [IncMode] at hm₂; subst hm₂
          have hset_eq : Γ_.set y (some ⟨.persistent, ty₁, c₁⟩) = Γ_ := by
            funext z; by_cases e : z = y <;> simp [RcCtx.set, e, h1y]
          have hset2_eq : Γ₂.set y (some ⟨.persistent, ty₂, c₂⟩) = Γ₂ := by
            funext z; by_cases e : z = y <;> simp [RcCtx.set, e, hy₂]
          exact ⟨⟨.persistent, ty₁, c₁⟩, .persistent, rfl, rfl, hptr₁, hobj₁, hn,
            by rw [hset_eq]; rw [hset2_eq] at hk₂; exact .weaken hd hwf₂ hX hk₂⟩
        | _ => exact hmd.elim
      | obj n₁ e₁ b₁ =>
        obtain ⟨hty, hct, hmd⟩ := hdy
        rcases iy₂ with ⟨m₂, ty₂, c₂⟩; cases m₂ with
        | obj n₂ e₂ b₂ =>
          obtain ⟨hn_eq, -, hb⟩ := hmd; subst hn_eq
          simp only [IncMode] at hm₂; subst hm₂
          have hwf₂' : (Γ₂.set y (some ⟨.obj (n₂ + n) false b₂, ty₂, c₂⟩)).WF :=
            wf_set_inc (chk := chk2) hwf₂ hy₂ rfl
          have hdt_set : (Γ_.set y (some ⟨.obj (n₂ + n) false b₁, ty₁, c₁⟩)).DropsTo
              (Γ₂.set y (some ⟨.obj (n₂ + n) false b₂, ty₂, c₂⟩)) := by
            refine set_dropsTo_both hd ?_
            rcases hb with rfl | ⟨-, rfl⟩
            · exact dropPt_obj_same hty hct (fun h => by cases h)
            · exact dropPt_obj_unback hty hct (fun h => by cases h) (by omega)
          exact ⟨⟨.obj n₂ e₁ b₁, ty₁, c₁⟩, .obj (n₂ + n) false b₁, rfl, rfl, hptr₁, hobj₁, hn,
            .weaken hdt_set hwf₂' hX hk₂⟩
        | _ => exact hmd.elim
      | nonref =>
        obtain ⟨hty, hct, hmd⟩ := hdy
        have hchk_true : chk2 = true := by
          rcases hnu _ h1y rfl with hct' | hpr_f
          · exact hct'
          · rcases iy₂ with ⟨m₂, _, _⟩; cases m₂ with
            | nonref => simp only [IncMode] at hm₂; exact hm₂.2.1
            | token => simp [IncMode] at hm₂
            | obj _ _ _ => rw [hpr_f] at hmd; cases hmd.1
            | persistent => rw [hpr_f] at hmd; cases hmd
        subst hchk_true
        have hset_eq : Γ_.set y (some ⟨.nonref, ty₁, c₁⟩) = Γ_ := by
          funext z; by_cases e : z = y <;> simp [RcCtx.set, e, h1y]
        have hwf₂' : (Γ₂.set y (some { iy₂ with mode := my₂ })).WF := wf_set_inc hwf₂ hy₂ hm₂
        have hdt_set : Γ_.DropsTo (Γ₂.set y (some { iy₂ with mode := my₂ })) := by
          intro z; show DropPt _ _
          by_cases ez : z = y
          · rw [ez, h1y]; simp only [RcCtx.set, ↓reduceIte]
            rcases iy₂ with ⟨m₂, ty₂, c₂⟩; cases m₂ with
            | nonref =>
              simp only [IncMode] at hm₂; obtain ⟨-, -, rfl⟩ := hm₂
              have hdy' := hd y; rw [h1y, hy₂] at hdy'; exact hdy'
            | persistent =>
              simp only [IncMode] at hm₂; subst hm₂
              have hdy' := hd y; rw [h1y, hy₂] at hdy'; exact hdy'
            | token => simp [IncMode] at hm₂
            | obj n₂ e₂ b₂ =>
              simp only [IncMode] at hm₂; subst hm₂
              exact dropPt_nonref_obj hty hct hmd.1 (fun _ => by omega)
          · simp only [RcCtx.set, ez, ↓reduceIte]; exact hd z
        exact ⟨⟨.nonref, ty₁, c₁⟩, .nonref, rfl, ⟨hobj₁, rfl, rfl⟩, hptr₁, hobj₁, hn,
          by rw [hset_eq]; exact .weaken hdt_set hwf₂' hX hk₂⟩
  | weakenJ hJ _ ih =>
    obtain ⟨iy, my, hy, hm, hptr, hobj, hn, hk'⟩ := ih hty_none hnu hc
    exact ⟨iy, my, hy, hm, hptr, hobj, hn, .weakenJ hJ hk'⟩
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
    have hty_ne : t ≠ y := fun e => by subst e; rw [hty_none] at htok; cases htok
    have hnu' : NotUpgradeable (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) y chk2 := by
      intro iy hy hmn; exact hnu iy (by simpa [RcCtx.set, Ne.symm hty_ne] using hy) hmn
    obtain ⟨iy, my, hy, hm, hptr, hobj, hn, hk'⟩ :=
      ih (by simpa [TokCtx.setTok, Ne.symm hty_ne] using hty_none) hnu' hc
    have hy' : Γ_ y = some iy := by simpa [RcCtx.set, Ne.symm hty_ne] using hy
    have hset_comm : (Γ_.set y (some { iy with mode := my })).set t (some ⟨.obj 1 true none, ti.ty, none⟩) =
        (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).set y (some { iy with mode := my }) := by
      funext z; by_cases e1 : z = t
      · subst e1; simp [RcCtx.set, hty_ne]
      · by_cases e2 : z = y
        · subst e2; simp [RcCtx.set, Ne.symm hty_ne]
        · simp [RcCtx.set, e1, e2]
    exact ⟨iy, my, hy', hm, hptr, hobj, hn,
      .convert htok hfl hgarb (by simp [RcCtx.set, hty_ne, hnone]) hpr (hset_comm ▸ hk')⟩
  | @leak J_ Γ_ X_ z Γ₂ c_ hcons hwf₂ _ ih =>
    obtain ⟨iy₂, my₂, hy₂, hm₂, hptr₂, hobj₂, hn, hk₂⟩ :=
      ih hty_none (notUpgradeable_consumeArg hnu hcons) hc
    by_cases eyz : y = z
    · subst eyz
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hy₁ : Γ_ y with
      | none => rw [hy₁] at hcons; cases hcons
      | some iy₁ =>
        rw [hy₁] at hcons
        rcases iy₁ with ⟨m₁, ty₁, c₁⟩
        cases m₁ with
        | nonref =>
          cases hcons; rw [hy₁, Option.some.injEq] at hy₂; subst hy₂
          simp only [IncMode] at hm₂; obtain ⟨hobj_m, hchk_m, rfl⟩ := hm₂
          have hset_eq : Γ_.set y (some ⟨.nonref, ty₁, c₁⟩) = Γ_ := by
            funext w; by_cases e : w = y <;> simp [RcCtx.set, e, hy₁]
          have hcons' : (Γ_.set y (some ⟨.nonref, ty₁, c₁⟩)).consumeArg (.fvar y) = some Γ_ := by
            rw [hset_eq]; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy₁]
          exact ⟨_, .nonref, rfl, ⟨hobj_m, hchk_m, rfl⟩, hptr₂, hobj₂, hn,
            .leak hcons' hwf₂ (by simpa [hset_eq] using hk₂)⟩
        | persistent =>
          cases hcons; rw [hy₁, Option.some.injEq] at hy₂; subst hy₂
          simp only [IncMode] at hm₂; subst hm₂
          have hset_eq : Γ_.set y (some ⟨.persistent, ty₁, c₁⟩) = Γ_ := by
            funext w; by_cases e : w = y <;> simp [RcCtx.set, e, hy₁]
          have hcons' : (Γ_.set y (some ⟨.persistent, ty₁, c₁⟩)).consumeArg (.fvar y) = some Γ_ := by
            rw [hset_eq]; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy₁]
          exact ⟨_, .persistent, rfl, rfl, hptr₂, hobj₂, hn,
            .leak hcons' hwf₂ (by simpa [hset_eq] using hk₂)⟩
        | token => cases hcons
        | obj n₁ e₁ b₁ =>
          simp only at hcons; split at hcons
          · rename_i hn1
            cases hcons
            simp only [RcCtx.set, ↓reduceIte] at hy₂
            cases hmo : Mode.obj? (n₁ - 1) b₁ with
            | none => rw [hmo] at hy₂; cases hy₂
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hy₂; subst hy₂
              have hm' : m' = .obj (n₁ - 1) false b₁ := by
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm'
              simp only [IncMode] at hm₂; subst hm₂
              have hcons' : (Γ_.set y (some ⟨.obj (n₁ + n) false b₁, ty₁, c₁⟩)).consumeArg (.fvar y) =
                  some ((Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)).set y
                    (some ⟨.obj (n₁ - 1 + n) false b₁, ty₁, c₁⟩)) := by
                simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte,
                  show 1 ≤ n₁ + n by omega, obj?_eq, show n₁ + n - 1 ≠ 0 by omega, false_and,
                  Option.map_some, Option.some.injEq]
                funext w; by_cases e : w = y
                · subst e; simp [RcCtx.set]; omega
                · simp [RcCtx.set, e]
              have hobj_eq : (Γ_.set y ((Mode.obj? (n₁ - 1) b₁).map ({ mode := ·, ty := ty₁, ctor? := c₁ }))) =
                  Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩) := by rw [hmo]; rfl
              have hpy : (Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)) y =
                  some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩ := by simp [RcCtx.set]
              have hwf₂' : ((Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)).set y
                  (some ⟨.obj (n₁ - 1 + n) false b₁, ty₁, c₁⟩)).WF :=
                wf_set_inc (chk := chk2) (hobj_eq ▸ hwf₂) hpy rfl
              exact ⟨⟨.obj n₁ e₁ b₁, ty₁, c₁⟩, .obj (n₁ + n) false b₁, rfl, rfl, hptr₂, hobj₂, hn,
                .leak hcons' hwf₂' (hobj_eq ▸ hk₂)⟩
          · cases hcons
    · have hy₁ : Γ_ y = some iy₂ := by rwa [consumeArg_ne hcons eyz] at hy₂
      have hcons' : (Γ_.set y (some { iy₂ with mode := my₂ })).consumeArg (.fvar z) =
          some (Γ₂.set y (some { iy₂ with mode := my₂ })) := by
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
        rw [show (Γ_.set y (some { iy₂ with mode := my₂ })) z = Γ_ z by simp [RcCtx.set, Ne.symm eyz]]
        cases hz : Γ_ z with
        | none => rw [hz] at hcons; cases hcons
        | some iz =>
          rw [hz] at hcons
          rcases iz with ⟨mz, tyz, cz⟩
          cases mz with
          | nonref | persistent => cases hcons; rfl
          | token => cases hcons
          | obj nz ez bz =>
            simp only at hcons ⊢; split at hcons
            · rename_i hnz; simp only [hnz, ↓reduceIte]; cases hcons; congr 1
              funext w; by_cases e1 : w = z
              · subst e1; simp [RcCtx.set, Ne.symm eyz]
              · by_cases e2 : w = y
                · subst e2; simp [RcCtx.set, eyz]
                · simp [RcCtx.set, e1, e2]
            · cases hcons
      exact ⟨iy₂, my₂, hy₁, hm₂, hptr₂, hobj₂, hn, .leak hcons' (wf_set_inc hwf₂ hy₂ hm₂) hk₂⟩
  | @cover J_ Γ_ X_ t ti j z Γ₂ c_ htok hfl hfld harg hcons hwf₂ _ ih =>
    have hty_ne : t ≠ y := fun e => by subst e; rw [hty_none] at htok; cases htok
    have hty₂ : (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks y = none := by
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, Ne.symm hty_ne] using hty_none
    obtain ⟨iy₂, my₂, hy₂, hm₂, hptr₂, hobj₂, hn, hk₂⟩ :=
      ih hty₂ (notUpgradeable_consumeArg hnu hcons) hc
    by_cases eyz : y = z
    · subst eyz
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hy₁ : Γ_ y with
      | none => rw [hy₁] at hcons; cases hcons
      | some iy₁ =>
        rw [hy₁] at hcons
        rcases iy₁ with ⟨m₁, ty₁, c₁⟩
        cases m₁ with
        | nonref =>
          cases hcons; rw [hy₁, Option.some.injEq] at hy₂; subst hy₂
          simp only [IncMode] at hm₂; obtain ⟨hobj_m, hchk_m, rfl⟩ := hm₂
          have hset_eq : Γ_.set y (some ⟨.nonref, ty₁, c₁⟩) = Γ_ := by
            funext w; by_cases e : w = y <;> simp [RcCtx.set, e, hy₁]
          exact ⟨_, .nonref, rfl, ⟨hobj_m, hchk_m, rfl⟩, hptr₂, hobj₂, hn,
            .cover htok hfl hfld (by simpa [hset_eq] using harg)
              (by rw [hset_eq]; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy₁]) hwf₂
              (by simpa [hset_eq] using hk₂)⟩
        | persistent =>
          cases hcons; rw [hy₁, Option.some.injEq] at hy₂; subst hy₂
          simp only [IncMode] at hm₂; subst hm₂
          have hset_eq : Γ_.set y (some ⟨.persistent, ty₁, c₁⟩) = Γ_ := by
            funext w; by_cases e : w = y <;> simp [RcCtx.set, e, hy₁]
          exact ⟨_, .persistent, rfl, rfl, hptr₂, hobj₂, hn,
            .cover htok hfl hfld (by simpa [hset_eq] using harg)
              (by rw [hset_eq]; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy₁]) hwf₂
              (by simpa [hset_eq] using hk₂)⟩
        | token => cases hcons
        | obj n₁ e₁ b₁ =>
          simp only at hcons; split at hcons
          · rename_i hn1
            cases hcons
            simp only [RcCtx.set, ↓reduceIte] at hy₂
            cases hmo : Mode.obj? (n₁ - 1) b₁ with
            | none => rw [hmo] at hy₂; cases hy₂
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hy₂; subst hy₂
              have hm' : m' = .obj (n₁ - 1) false b₁ := by
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm'
              simp only [IncMode] at hm₂; subst hm₂
              have hcons' : (Γ_.set y (some ⟨.obj (n₁ + n) false b₁, ty₁, c₁⟩)).consumeArg (.fvar y) =
                  some ((Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)).set y
                    (some ⟨.obj (n₁ - 1 + n) false b₁, ty₁, c₁⟩)) := by
                simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, RcCtx.set, ↓reduceIte,
                  show 1 ≤ n₁ + n by omega, obj?_eq, show n₁ + n - 1 ≠ 0 by omega, false_and,
                  Option.map_some, Option.some.injEq]
                funext w; by_cases e : w = y
                · subst e; simp [RcCtx.set]; omega
                · simp [RcCtx.set, e]
              have hobj_eq : (Γ_.set y ((Mode.obj? (n₁ - 1) b₁).map ({ mode := ·, ty := ty₁, ctor? := c₁ }))) =
                  Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩) := by rw [hmo]; rfl
              have hpy : (Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)) y =
                  some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩ := by simp [RcCtx.set]
              have hwf₂' : ((Γ_.set y (some ⟨.obj (n₁ - 1) false b₁, ty₁, c₁⟩)).set y
                  (some ⟨.obj (n₁ - 1 + n) false b₁, ty₁, c₁⟩)).WF :=
                wf_set_inc (chk := chk2) (hobj_eq ▸ hwf₂) hpy rfl
              exact ⟨⟨.obj n₁ e₁ b₁, ty₁, c₁⟩, .obj (n₁ + n) false b₁, rfl, rfl, hptr₂, hobj₂, hn,
                .cover htok hfl hfld ⟨⟨.obj (n₁ + n) false b₁, ty₁, c₁⟩, by simp [RcCtx.set], hobj₂⟩
                  hcons' hwf₂' (hobj_eq ▸ hk₂)⟩
          · cases hcons
    · have hy₁ : Γ_ y = some iy₂ := by rwa [consumeArg_ne hcons eyz] at hy₂
      have harg' : (Γ_.set y (some { iy₂ with mode := my₂ })).ArgObj (.fvar z) := by
        obtain ⟨iz, hiz, hobjz⟩ := harg; exact ⟨iz, by simpa [RcCtx.set, Ne.symm eyz] using hiz, hobjz⟩
      have hcons' : (Γ_.set y (some { iy₂ with mode := my₂ })).consumeArg (.fvar z) =
          some (Γ₂.set y (some { iy₂ with mode := my₂ })) := by
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
        rw [show (Γ_.set y (some { iy₂ with mode := my₂ })) z = Γ_ z by simp [RcCtx.set, Ne.symm eyz]]
        cases hz : Γ_ z with
        | none => rw [hz] at hcons; cases hcons
        | some iz =>
          rw [hz] at hcons
          rcases iz with ⟨mz, tyz, cz⟩
          cases mz with
          | nonref | persistent => cases hcons; rfl
          | token => cases hcons
          | obj nz ez bz =>
            simp only at hcons ⊢; split at hcons
            · rename_i hnz; simp only [hnz, ↓reduceIte]; cases hcons; congr 1
              funext w; by_cases e1 : w = z
              · subst e1; simp [RcCtx.set, Ne.symm eyz]
              · by_cases e2 : w = y
                · subst e2; simp [RcCtx.set, eyz]
                · simp [RcCtx.set, e1, e2]
            · cases hcons
      exact ⟨iy₂, my₂, hy₁, hm₂, hptr₂, hobj₂, hn,
        .cover htok hfl hfld harg' hcons' (wf_set_inc hwf₂ hy₂ hm₂) hk₂⟩
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    have hnu' : NotUpgradeable (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) y chk2 := by
      intro iy hy hmn
      by_cases eyz : y = z
      · subst eyz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hy; subst hy; cases hmn
      · exact hnu iy (by simpa [RcCtx.set, eyz] using hy) hmn
    obtain ⟨iy₂, my₂, hy₂, hm₂, hptr₂, hobj₂, hn, hk₂⟩ := ih hty_none hnu' hc
    by_cases eyz : y = z
    · subst eyz
      simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hy₂; subst hy₂
      simp only [IncMode] at hm₂; subst hm₂
      have hset_eq : (Γ_.set y (some { iz with mode := .obj (nz + n) false bz })).set y
          (some { iz with mode := .obj (nz + n) false (some [q]) }) =
          (Γ_.set y (some { iz with mode := .obj nz false (some [q]) })).set y
            (some { iz with mode := .obj (nz + n) false (some [q]) }) := by
        funext w; by_cases e : w = y <;> simp [RcCtx.set, e]
      exact ⟨iz, .obj (nz + n) false bz, hz,
        (by rcases iz with ⟨m, _, _⟩; simp only at hzm; subst hzm; rfl), hptr₂, hobj₂, hn,
        .reback (i := { iz with mode := .obj (nz + n) false bz }) hfld hzq (by simp [RcCtx.set]) rfl
          (by simpa [RcCtx.set, Ne.symm hzq] using hq) hqm hig (hset_eq ▸ hk₂)⟩
    · have hy₁ : Γ_ y = some iy₂ := by simpa [RcCtx.set, eyz] using hy₂
      have hset_comm : (Γ_.set y (some { iy₂ with mode := my₂ })).set z
          (some { iz with mode := .obj nz false (some [q]) }) =
          (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })).set y
            (some { iy₂ with mode := my₂ }) := by
        funext w; by_cases e1 : w = z
        · subst e1; simp [RcCtx.set, Ne.symm eyz]
        · by_cases e2 : w = y
          · subst e2; simp [RcCtx.set, eyz]
          · simp [RcCtx.set, e1, e2]
      by_cases eyq : y = q
      · subst eyq
        rw [hq, Option.some.injEq] at hy₁; subst hy₁
        simp only [IncMode, hqm] at hm₂; subst hm₂
        have hq_inc : (Γ_.set y (some { iq with mode := .obj (nq + n) false none })) y =
            some { iq with mode := .obj (nq + n) false none } := by simp [RcCtx.set]
        exact ⟨iq, .obj (nq + n) false none, hq,
          (by rcases iq with ⟨m, _, _⟩; simp only at hqm; subst hqm; rfl), hptr₂, hobj₂, hn,
          .reback hfld hzq (by simpa [RcCtx.set, Ne.symm eyz] using hz) hzm hq_inc
            rfl hig (hset_comm ▸ hk₂)⟩
      · exact ⟨iy₂, my₂, hy₁, hm₂, hptr₂, hobj₂, hn,
          .reback hfld hzq (by simpa [RcCtx.set, Ne.symm eyz] using hz) hzm
            (by simpa [RcCtx.set, Ne.symm eyq] using hq) hqm hig (hset_comm ▸ hk₂)⟩
  | inc hy hm _ hptr hobj hn hk' _ =>
    cases hc
    exact ⟨_, _, hy, hm, hptr, hobj, hn, hk'⟩
  | _ => cases hc

/-- Lemma 4: commute `inc y n chk2 false` left past `inc p 1`. -/
private theorem comm_inc_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p y : FVarId} {n : Nat} {chk1 chk2 : Bool} {k : Code .impure} {h1 h2}
    (hne : y ≠ p) (hty_none : X.toks y = none) (hnu : NotUpgradeable Γ y chk2)
    (hdisj : Disj Γ X) (hgood : GoodForInc Γ p)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 chk1 false (.inc y n chk2 false k h2) h1)) :
    RcTypedTok S retTy rl? J Γ X (.inc y n chk2 false (.inc p 1 chk1 false k h1) h2) := by
  refine inc_strip_outer (fun Γ' X' => X'.toks y = none ∧ NotUpgradeable Γ' y chk2)
    (fun hQ hd _ hX => ⟨TokCtx.DropsTo.toks_none hX hQ.1, notUpgradeable_drops hQ.2 hd⟩)
    (fun {Γ_ Γ₁ X_ t ti j z} hQ htok _ _ _ hcons _ => by
      have h1' : y ≠ t := fun e => by subst e; rw [hQ.1] at htok; cases htok
      exact ⟨by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, h1'] using hQ.1,
        notUpgradeable_consumeArg hQ.2 hcons⟩)
    (fun {Γ_ X_ t ti} hQ htok _ _ _ _ => by
      have h1' : y ≠ t := fun e => by subst e; rw [hQ.1] at htok; cases htok
      exact ⟨by simpa [TokCtx.setTok, h1'] using hQ.1,
        fun iy hy hmn => hQ.2 iy (by simpa [RcCtx.set, h1'] using hy) hmn⟩)
    (fun hQ hcons _ => ⟨hQ.1, notUpgradeable_consumeArg hQ.2 hcons⟩)
    (fun {Γ_ X_ z q j iz _ _ _ _ _ _} hQ _ _ _ _ _ _ _ =>
      ⟨hQ.1, fun iy hy hmn => by
        by_cases eyz : y = z
        · subst eyz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hy; subst hy; cases hmn
        · exact hQ.2 iy (by simpa [RcCtx.set, eyz] using hy) hmn⟩)
    (fun {J' Γ' X' ip mp} _ _ hQ' hp hm hchk1 hobj1 hk => ?_)
    hdisj hgood ⟨hty_none, hnu⟩ h
  have hnu₁ : NotUpgradeable (Γ'.set p (some { ip with mode := mp })) y chk2 := fun iy hy hmn =>
    hQ'.2 iy (by simpa [RcCtx.set, hne] using hy) hmn
  obtain ⟨iy, my, hy₁, hm_y, hptr_y, hobj_y, hn, hk'⟩ := rcTypedTok_after_inc hQ'.1 hnu₁ hk
  have hy' : Γ' y = some iy := by simpa [RcCtx.set, hne] using hy₁
  have hp_y : (Γ'.set y (some { iy with mode := my })) p = some ip := by
    simpa [RcCtx.set, Ne.symm hne] using hp
  have hset_comm : (Γ'.set y (some { iy with mode := my })).set p (some { ip with mode := mp }) =
      (Γ'.set p (some { ip with mode := mp })).set y (some { iy with mode := my }) := by
    funext z; by_cases e1 : z = p
    · subst e1; simp [RcCtx.set, Ne.symm hne]
    · by_cases e2 : z = y
      · subst e2; simp [RcCtx.set, hne]
      · simp [RcCtx.set, e1, e2]
  exact .inc hy' hm_y (fun h => by cases h) hptr_y hobj_y hn
    (.inc hp_y hm (fun h => by cases h) hchk1 hobj1 (by omega) (hset_comm ▸ hk'))

/-! ## Lemma 6: pushing `inc p 1` into heap arms of `cases p` (dropping on scalar arms) -/

private theorem dropsTo_refine_none {Γ Γ' : RcCtx} {d : FVarId} {info : CtorInfo}
    (hd : Γ.DropsTo Γ') (hc0 : ∀ i, Γ d = some i → i.ctor? = none)
    (hnu : NotUpgradeable Γ d false) :
    (Γ.refine d info).DropsTo (Γ'.refine d info) := by
  intro y; show DropPt _ _
  by_cases ey : y = d
  · subst ey
    have hdy := hd y
    unfold RcCtx.refine
    cases h0 : Γ y with
    | none =>
      rw [h0] at hdy
      cases h1 : Γ' y with
      | none => simp [h0, h1, DropPt]
      | some _ => rw [h1] at hdy; exact hdy.elim
    | some i0 =>
      rw [h0] at hdy
      have hc0' : i0.ctor? = none := hc0 i0 h0
      cases h1 : Γ' y with
      | none =>
        rw [h1] at hdy
        rcases i0 with ⟨m0, ty0, c0⟩
        cases m0 with
        | nonref => simp [h0, h1, DropPt]
        | persistent => by_cases hr : info.isRef <;> simp [h1, RcCtx.set, hr, DropPt]
        | token => simp at hdy
        | obj n0 e0 b0 =>
          simp only at hdy
          by_cases hr : info.isRef <;> simp [h1, RcCtx.set, hr, DropPt, hdy]
      | some i1 =>
        rw [h1] at hdy
        obtain ⟨hty, hc1, hmd⟩ := hdy
        have hc1' : i1.ctor? = none := by rcases hc1 with h | h <;> simp [h, hc0']
        rcases i0 with ⟨m0, ty0, c0⟩
        rcases i1 with ⟨m1, ty1, c1⟩
        simp only at hc0' hc1' hty hmd; subst hc0'; subst hc1'
        cases m0 <;> cases m1
        all_goals simp only [h0, h1, RcCtx.set, ↓reduceIte, Option.or]
        · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
        · have hpr_f : ty0.isPossibleRef = false := (hnu _ h0 rfl).resolve_left (by decide)
          rw [hpr_f] at hmd; cases hmd.1
        · have hpr_f : ty0.isPossibleRef = false := (hnu _ h0 rfl).resolve_left (by decide)
          rw [hpr_f] at hmd; cases hmd
        · exact hmd.elim
        · exact hmd.elim
        · by_cases hr : info.isRef <;> simp only [hr, Bool.false_eq_true, ↓reduceIte]
          · unfold DropPt; exact ⟨hty, .inr rfl, hmd⟩
          · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
        · exact hmd.elim
        · exact hmd.elim
        · exact hmd.elim
        · exact hmd.elim
        · by_cases hr : info.isRef <;> simp only [hr, Bool.false_eq_true, ↓reduceIte]
          · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
          · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
        · exact hmd.elim
        · exact hmd.elim
        · exact hmd.elim
        · exact hmd.elim
        · by_cases hr : info.isRef <;> simp only [hr, Bool.false_eq_true, ↓reduceIte]
          · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
          · unfold DropPt; exact ⟨hty, .inr rfl, trivial⟩
  · rw [refine_apply_ne ey, refine_apply_ne ey]; exact hd y

private theorem consumeArg_refine_self_isRef {Γ Γ₁ : RcCtx} {p : FVarId} {info : CtorInfo}
    (hr : info.isRef = true) (hc : Γ.consumeArg (.fvar p) = some Γ₁) :
    (Γ.refine p info).consumeArg (.fvar p) = some (Γ₁.refine p info) := by
  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hc ⊢
  unfold RcCtx.refine
  cases hp : Γ p with
  | none => rw [hp] at hc; cases hc
  | some ip =>
    rw [hp] at hc
    rcases ip with ⟨mp, typ, cp⟩
    cases mp with
    | nonref => cases hc; simp [hp]
    | persistent => cases hc; simp [RcCtx.set, hp, hr]
    | token => cases hc
    | obj n e b =>
      simp only at hc
      split at hc
      · rename_i hn
        cases hc
        simp only [RcCtx.set, ↓reduceIte, hr, hn, Option.some.injEq]
        funext z; by_cases ez : z = p
        · subst ez
          simp only [RcCtx.set, ↓reduceIte]
          cases hmo : Mode.obj? (n - 1) b with
          | none => simp [RcCtx.set]
          | some m' =>
            have hm' : m' = .obj (n - 1) false b := by
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
            subst hm'; simp [RcCtx.set]
        · simp only [RcCtx.set, ez, ↓reduceIte]
          cases hmo : Mode.obj? (n - 1) b with
          | none => simp [RcCtx.set, ez]
          | some m' =>
            have hm' : m' = .obj (n - 1) false b := by
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
            subst hm'; simp [RcCtx.set, ez]
      · cases hc

private theorem refine_eq_of_nonref {Γ₁ Γ₂ : RcCtx} {p : FVarId} {info : CtorInfo}
    {i₁ i₂ : VarInfo}
    (hr : info.isRef = false)
    (heq : ∀ z, z ≠ p → Γ₁ z = Γ₂ z)
    (h1 : Γ₁ p = some i₁) (h2 : Γ₂ p = some i₂)
    (hty : i₁.ty = i₂.ty) (hc : i₁.ctor? = i₂.ctor?)
    (hnt1 : i₁.mode ≠ .token) (hnt2 : i₂.mode ≠ .token)
    (hmn : i₁.mode = .nonref ↔ i₂.mode = .nonref) :
    Γ₁.refine p info = Γ₂.refine p info := by
  funext z
  by_cases ez : z = p
  · subst ez
    unfold RcCtx.refine
    rw [h1, h2]
    rcases i₁ with ⟨m1, ty1, c1⟩; rcases i₂ with ⟨m2, ty2, c2⟩
    simp only at hty hc hnt1 hnt2 hmn; subst hty; subst hc
    cases m1 <;> cases m2 <;> simp_all [RcCtx.set]
  · rw [refine_apply_ne ez, refine_apply_ne ez]; exact heq z ez

private theorem wf_refine_of_set_inc {Γ : RcCtx} {p : FVarId} {info : CtorInfo}
    {chk1 : Bool} {ip : VarInfo} {mp : Mode}
    (hp : Γ p = some ip) (hm : IncMode ip 1 chk1 mp)
    (hwf : ((Γ.set p (some { ip with mode := mp })).refine p info).WF) :
    (Γ.refine p info).WF := by
  by_cases hnr : ip.mode = .nonref
  · have hmp_nr : mp = .nonref := by
      rcases ip with ⟨m, _, _⟩; simp only at hnr; subst hnr; simp only [IncMode] at hm; exact hm.2.2
    have hset_eq : Γ.set p (some { ip with mode := mp }) = Γ := by
      funext z; by_cases ez : z = p
      · subst ez; simp only [RcCtx.set, ↓reduceIte, hp, hmp_nr]; congr 1
        rcases ip with ⟨m, _, _⟩; simp only at hnr; subst hnr; rfl
      · simp [RcCtx.set, ez]
    rwa [hset_eq] at hwf
  · have hnt1 : ip.mode ≠ .token := by
      intro h; rcases ip with ⟨m, _, _⟩; simp only at h; subst h; simp [IncMode] at hm
    have hnt2 : mp ≠ .token := by
      rcases ip with ⟨m, _, _⟩; cases m with
      | token => simp [IncMode] at hm
      | nonref => exact absurd rfl hnr
      | persistent => simp only [IncMode] at hm; subst hm; intro h; cases h
      | obj _ _ _ => simp only [IncMode] at hm; subst hm; intro h; cases h
    have hnr2 : mp ≠ .nonref := by
      rcases ip with ⟨m, _, _⟩; cases m with
      | token => simp [IncMode] at hm
      | nonref => exact absurd rfl hnr
      | persistent => simp only [IncMode] at hm; subst hm; intro h; cases h
      | obj _ _ _ => simp only [IncMode] at hm; subst hm; intro h; cases h
    by_cases hr : info.isRef = true
    · intro z iz nz ez ps hz hmz q hq
      have hp_ref : (Γ.refine p info) p = some { ip with ctor? := ip.ctor? <|> some info } := by
        unfold RcCtx.refine; rw [hp]
        rcases ip with ⟨m, ty, c⟩; cases m <;> simp_all [RcCtx.set]
      have hp_ref1 : ((Γ.set p (some { ip with mode := mp })).refine p info) p =
          some { ip with mode := mp, ctor? := ip.ctor? <|> some info } := by
        unfold RcCtx.refine; simp only [RcCtx.set, ↓reduceIte]
        cases hm_mp : mp <;> simp_all
      have heq_ne : ∀ w, w ≠ p → (Γ.refine p info) w = ((Γ.set p (some { ip with mode := mp })).refine p info) w := by
        intro w hw; rw [refine_apply_ne hw, refine_apply_ne hw]; simp [RcCtx.set, hw]
      have hlive_back : ∀ j', ((Γ.set p (some { ip with mode := mp })).refine p info) p = some j' →
          ¬ IsIgnoredTy j'.ty →
          ∃ j, (Γ.refine p info) p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
        intro j' hj' hjig
        rw [hp_ref1, Option.some.injEq] at hj'; subst hj'
        refine ⟨{ ip with ctor? := ip.ctor? <|> some info }, hp_ref, ?_, hjig⟩
        rcases ip with ⟨m, _, _⟩; cases m <;> simp_all [VarInfo.IsLive]
      by_cases ezp : z = p
      · rw [ezp, hp_ref, Option.some.injEq] at hz; subst hz
        rcases ip with ⟨m, ty, c⟩; simp only at hmz
        cases m with
        | nonref | persistent | token => cases hmz
        | obj np ep bp =>
          cases hmz; simp only [IncMode] at hm; subst hm
          obtain ⟨j', hj', hjl', hjig'⟩ := hwf p _ (nz + 1) false ps hp_ref1 rfl q hq
          by_cases eqp : q = p
          · rw [eqp] at hj' ⊢; exact hlive_back j' hj' hjig'
          · exact ⟨j', by rw [heq_ne q eqp]; exact hj', hjl', hjig'⟩
      · rw [heq_ne z ezp] at hz
        obtain ⟨j', hj', hjl', hjig'⟩ := hwf z iz nz ez ps hz hmz q hq
        by_cases eqp : q = p
        · rw [eqp] at hj' ⊢; exact hlive_back j' hj' hjig'
        · exact ⟨j', by rw [heq_ne q eqp]; exact hj', hjl', hjig'⟩
    · have hrf : info.isRef = false := Bool.eq_false_iff.2 hr
      have heq : Γ.refine p info = (Γ.set p (some { ip with mode := mp })).refine p info :=
        refine_eq_of_nonref hrf (fun z hz => by simp [RcCtx.set, hz])
          hp (by simp [RcCtx.set] : (Γ.set p (some { ip with mode := mp })) p = some { ip with mode := mp })
          rfl rfl hnt1 hnt2 (by simp [hnr, hnr2])
      rw [heq]; exact hwf

private theorem excludes_set_inc {ip : VarInfo} {chk1 : Bool} {mp : Mode} {info : CtorInfo}
    (hm : IncMode ip 1 chk1 mp) :
    ({ ip with mode := mp } : VarInfo).Excludes info ↔ ip.Excludes info := by
  rcases ip with ⟨m, ty, c⟩
  cases m with
  | token => simp [IncMode] at hm
  | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; rfl
  | persistent => simp only [IncMode] at hm; subst hm; rfl
  | obj _ _ _ => simp only [IncMode] at hm; subst hm; simp [VarInfo.Excludes]

/-- Extracts `Γ p` liveness/non-ignoredness and pushes structural rules of `hk` into an arm
`Alt.ctorAlt info arm h'` of `cases cs` (where `cs.discr = p`). -/
private theorem cases_push_refine {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p : FVarId} {cs : Cases .impure}
    (hdiscr : cs.discr = p) (hdisj : Disj Γ X) (htp_none : X.toks p = none)
    (hnf : NotFlag X p) (hnp : NoFldParent X p)
    (hc0 : ∀ i, Γ p = some i → i.ctor? = none)
    (hnu : NotUpgradeable Γ p false)
    (hk : RcTypedTok S retTy rl? J Γ X (.cases cs)) :
    (∃ ip, Γ p = some ip ∧ ip.IsLive ∧ ¬ IsIgnoredTy ip.ty) ∧
    (∀ info arm h', Alt.ctorAlt info arm h' ∈ cs.alts.toList →
      ∀ ip, Γ p = some ip → ¬ ip.Excludes info → (Γ.refine p info).WF →
      RcTypedTok S retTy rl? J (Γ.refine p info) X arm) := by
  generalize hc : Code.cases cs = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hd hwf₂ hX _ ih =>
    have hc0' : ∀ i, Γ₂ p = some i → i.ctor? = none := fun i hi => by
      have hdp := hd p; rw [hi] at hdp
      cases h0 : Γ_ p with
      | none => rw [h0] at hdp; exact hdp.elim
      | some i0 => rw [h0] at hdp; rcases hdp.2.1 with h | h <;> simp [h, hc0 i0 h0]
    obtain ⟨⟨ip₂, hp₂, hlp₂, hig₂⟩, harms₂⟩ :=
      ih (disj_of_drops hdisj hd hX) (TokCtx.DropsTo.toks_none hX htp_none)
        (notFlag_drops hnf hX) (noFldParent_drops hnp hX) hc0' (notUpgradeable_drops hnu hd) hc
    have hdp := hd p; rw [hp₂] at hdp
    cases hp₁ : Γ_ p with
    | none => rw [hp₁] at hdp; exact hdp.elim
    | some ip₁ =>
      rw [hp₁] at hdp
      refine ⟨⟨ip₁, rfl, dropPt_isLive hdp hlp₂, hdp.1 ▸ hig₂⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
      rw [Option.some.injEq] at hp; subst hp
      have hnex₂ : ¬ ip₂.Excludes info := fun he => hnex (dropPt_excludes hdp he)
      exact .weaken (dropsTo_refine_none hd hc0 hnu) (wf_refine hwf₂) hX
        (harms₂ info arm h' hm ip₂ hp₂ hnex₂ (wf_refine hwf₂))
  | weakenJ hJ _ ih =>
    obtain ⟨hex, harms⟩ := ih hdisj htp_none hnf hnp hc0 hnu hc
    exact ⟨hex, fun info arm h' hm ip hp hnex hwf => .weakenJ hJ (harms info arm h' hm ip hp hnex hwf)⟩
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp_none] at htok; cases htok
    have hdisj' : Disj (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
      intro z hz; by_cases ezt : z = t
      · subst ezt; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, ezt, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, ezt] using hz)
    have hc0' : ∀ i, (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p = some i → i.ctor? = none := by
      intro i hi; exact hc0 i (by simpa [RcCtx.set, hpt] using hi)
    have hnu' : NotUpgradeable (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p false := by
      intro i hi hmn; exact hnu i (by simpa [RcCtx.set, hpt] using hi) hmn
    obtain ⟨⟨ip₂, hp₂, hlp₂, hig₂⟩, harms₂⟩ :=
      ih hdisj' (by simpa [TokCtx.setTok, hpt] using htp_none) (notFlag_convert hnf) hnp hc0' hnu' hc
    have hp₁ : Γ_ p = some ip₂ := by simpa [RcCtx.set, hpt] using hp₂
    refine ⟨⟨ip₂, hp₁, hlp₂, hig₂⟩, fun info arm h' hm ip hp hnex hwf => ?_⟩
    rw [hp₁, Option.some.injEq] at hp; subst hp
    have hnone' : (Γ_.refine p info) t = none := by rw [refine_apply_ne (Ne.symm hpt)]; exact hnone
    refine .convert htok hfl hgarb hnone' hpr ?_
    rw [← refine_set_comm (Ne.symm hpt)]
    exact harms₂ info arm h' hm ip₂ hp₂ hnex (by rw [refine_set_comm (Ne.symm hpt)]; exact wf_set_convert hwf hnone')
  | @leak J_ Γ_ X_ z Γ₂ c_ hcons hwf₂ _ ih =>
    have hdisj' : Disj Γ₂ X_ := disj_of_consumeArg hdisj hcons
    have hc0' : ∀ i, Γ₂ p = some i → i.ctor? = none := fun i hi => by
      by_cases epz : p = z
      · subst epz
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases hp₁ : Γ_ p with
        | none => rw [hp₁] at hcons; cases hcons
        | some ip₁ =>
          rw [hp₁] at hcons
          have hc1 := hc0 ip₁ hp₁
          rcases ip₁ with ⟨m1, ty1, c1⟩; simp only at hc1; subst hc1
          cases m1 with
          | nonref | persistent => cases hcons; rw [hp₁] at hi; cases hi; rfl
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hi
              cases hmo : Mode.obj? (n1 - 1) b1 <;> rw [hmo] at hi <;> cases hi; rfl
            · cases hcons
      · exact hc0 i (by rwa [consumeArg_ne hcons epz] at hi)
    obtain ⟨⟨ip₂, hp₂, hlp₂, hig₂⟩, harms₂⟩ :=
      ih hdisj' htp_none hnf hnp hc0' (notUpgradeable_consumeArg hnu hcons) hc
    by_cases epz : p = z
    · subst epz
      have hcons_full : Γ_.consumeArg (.fvar p) = some Γ₂ := hcons
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp₁ : Γ_ p with
      | none => rw [hp₁] at hcons; cases hcons
      | some ip₁ =>
        rw [hp₁] at hcons
        have hnt1 : ip₁.mode ≠ .token := by
          intro h; rcases ip₁ with ⟨m1, _, _⟩; simp only at h; subst h; cases hcons
        have hnt2 : ip₂.mode ≠ .token := by
          intro h; rcases ip₂ with ⟨m2, _, _⟩; simp only at h; subst h; exact hlp₂
        have hmeta : ip₁.ty = ip₂.ty ∧ ip₁.ctor? = ip₂.ctor? ∧
            (ip₁.mode = .nonref ↔ ip₂.mode = .nonref) ∧
            (∀ info, ip₂.Excludes info → ip₁.Excludes info) := by
          rcases ip₁ with ⟨m1, ty1, c1⟩
          cases m1 with
          | nonref | persistent =>
            cases hcons; rw [hp₁, Option.some.injEq] at hp₂; subst hp₂
            exact ⟨rfl, rfl, Iff.rfl, fun _ h => h⟩
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp₂
              cases hmo : Mode.obj? (n1 - 1) b1 with
              | none => rw [hmo] at hp₂; cases hp₂
              | some m' =>
                rw [hmo, Option.map_some, Option.some.injEq] at hp₂; subst hp₂
                have hm' : m' = .obj (n1 - 1) false b1 := by
                  simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                subst hm'; exact ⟨rfl, rfl, by simp, fun _ h => by simpa [VarInfo.Excludes] using h⟩
            · cases hcons
        have hlp₁ : ip₁.IsLive := by rcases ip₁ with ⟨m1, _, _⟩; cases m1 <;> simp_all [VarInfo.IsLive]
        refine ⟨⟨ip₁, rfl, hlp₁, hmeta.1 ▸ hig₂⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
        rw [Option.some.injEq] at hp; subst hp
        have hnex₂ : ¬ ip₂.Excludes info := fun he => hnex (hmeta.2.2.2 info he)
        by_cases hr : info.isRef = true
        · have hcons' : (Γ_.refine p info).consumeArg (.fvar p) = some (Γ₂.refine p info) :=
            consumeArg_refine_self_isRef hr hcons_full
          exact .leak hcons' (wf_refine hwf₂) (harms₂ info arm h' hm ip₂ hp₂ hnex₂ (wf_refine hwf₂))
        · have hrf : info.isRef = false := Bool.eq_false_iff.2 hr
          have heq : Γ_.refine p info = Γ₂.refine p info :=
            refine_eq_of_nonref hrf (fun w hw => (consumeArg_ne hcons_full hw).symm)
              hp₁ hp₂ hmeta.1 hmeta.2.1 hnt1 hnt2 hmeta.2.2.1
          rw [heq]; exact harms₂ info arm h' hm ip₂ hp₂ hnex₂ (wf_refine hwf₂)
    · have hp₁ : Γ_ p = some ip₂ := by rwa [consumeArg_ne hcons epz] at hp₂
      refine ⟨⟨ip₂, hp₁, hlp₂, hig₂⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
      rw [hp₁, Option.some.injEq] at hp; subst hp
      exact .leak (consumeArg_refine_ne (by simp [Ne.symm epz]) hcons) (wf_refine hwf₂)
        (harms₂ info arm h' hm ip₂ hp₂ hnex (wf_refine hwf₂))
  | @cover J_ Γ_ X_ t ti j z Γ₂ c_ htok hfl hfld harg hcons hwf₂ _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp_none] at htok; cases htok
    have hdisj' : Disj Γ₂ (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := by
      intro w hw
      have h1 := disj_of_consumeArg hdisj hcons w hw
      by_cases ewt : w = t
      · rw [ewt] at hw
        have hnone : Γ₂ t = none := by
          cases h' : Γ₂ t with
          | none => rfl
          | some _ => have := disj_of_consumeArg hdisj hcons t (by simp [h']); rw [htok] at this; cases this
        rw [hnone] at hw; cases hw
      · simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ewt] using h1
    have htp' : (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks p = none := by
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt] using htp_none
    have hnf' : NotFlag (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) p := by
      intro t' ti' htok'
      by_cases ett : t' = t
      · rw [ett] at htok'; simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ↓reduceIte,
          Option.some.injEq] at htok'; subst htok'; exact hnf t ti htok
      · simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ett, ↓reduceIte] at htok'
        exact hnf t' ti' htok'
    have hnp' : NoFldParent (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) p := by
      intro w j' hwf'
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hwf'
      split at hwf'
      · cases hwf'
      · split at hwf'
        · cases hwf'
        · exact hnp w j' hwf'
    have hc0' : ∀ i, Γ₂ p = some i → i.ctor? = none := fun i hi => by
      by_cases epz : p = z
      · subst epz
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases hp₁ : Γ_ p with
        | none => rw [hp₁] at hcons; cases hcons
        | some ip₁ =>
          rw [hp₁] at hcons
          have hc1 := hc0 ip₁ hp₁
          rcases ip₁ with ⟨m1, ty1, c1⟩; simp only at hc1; subst hc1
          cases m1 with
          | nonref | persistent => cases hcons; rw [hp₁] at hi; cases hi; rfl
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hi
              cases hmo : Mode.obj? (n1 - 1) b1 <;> rw [hmo] at hi <;> cases hi; rfl
            · cases hcons
      · exact hc0 i (by rwa [consumeArg_ne hcons epz] at hi)
    obtain ⟨⟨ip₂, hp₂, hlp₂, hig₂⟩, harms₂⟩ :=
      ih hdisj' htp' hnf' hnp' hc0' (notUpgradeable_consumeArg hnu hcons) hc
    by_cases epz : p = z
    · subst epz
      have hcons_full : Γ_.consumeArg (.fvar p) = some Γ₂ := hcons
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp₁ : Γ_ p with
      | none => rw [hp₁] at hcons; cases hcons
      | some ip₁ =>
        rw [hp₁] at hcons
        have hnt1 : ip₁.mode ≠ .token := by
          intro h; rcases ip₁ with ⟨m1, _, _⟩; simp only at h; subst h; cases hcons
        have hnt2 : ip₂.mode ≠ .token := by
          intro h; rcases ip₂ with ⟨m2, _, _⟩; simp only at h; subst h; exact hlp₂
        have hmeta : ip₁.ty = ip₂.ty ∧ ip₁.ctor? = ip₂.ctor? ∧
            (ip₁.mode = .nonref ↔ ip₂.mode = .nonref) ∧
            (∀ info, ip₂.Excludes info → ip₁.Excludes info) := by
          rcases ip₁ with ⟨m1, ty1, c1⟩
          cases m1 with
          | nonref | persistent =>
            cases hcons; rw [hp₁, Option.some.injEq] at hp₂; subst hp₂
            exact ⟨rfl, rfl, Iff.rfl, fun _ h => h⟩
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp₂
              cases hmo : Mode.obj? (n1 - 1) b1 with
              | none => rw [hmo] at hp₂; cases hp₂
              | some m' =>
                rw [hmo, Option.map_some, Option.some.injEq] at hp₂; subst hp₂
                have hm' : m' = .obj (n1 - 1) false b1 := by
                  simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                subst hm'; exact ⟨rfl, rfl, by simp, fun _ h => by simpa [VarInfo.Excludes] using h⟩
            · cases hcons
        have hlp₁ : ip₁.IsLive := by rcases ip₁ with ⟨m1, _, _⟩; cases m1 <;> simp_all [VarInfo.IsLive]
        refine ⟨⟨ip₁, rfl, hlp₁, hmeta.1 ▸ hig₂⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
        rw [Option.some.injEq] at hp; subst hp
        have hnex₂ : ¬ ip₂.Excludes info := fun he => hnex (hmeta.2.2.2 info he)
        obtain ⟨iz, hiz, hobjz⟩ := harg
        rw [hp₁, Option.some.injEq] at hiz; subst hiz
        by_cases hr : info.isRef = true
        · have harg' : (Γ_.refine p info).ArgObj (.fvar p) := by
            rcases ip₁ with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref => exact ⟨⟨.nonref, ty1, c1⟩, by simp [RcCtx.refine, hp₁], hobjz⟩
            | token => exact absurd rfl hnt1
            | persistent =>
              refine ⟨⟨.persistent, ty1, c1 <|> some info⟩, ?_, hobjz⟩
              unfold RcCtx.refine; rw [hp₁]; simp [RcCtx.set, hr]
            | obj n1 e1 b1 =>
              refine ⟨⟨.obj n1 e1 b1, ty1, c1 <|> some info⟩, ?_, hobjz⟩
              unfold RcCtx.refine; rw [hp₁]; simp [RcCtx.set, hr]
          have hcons' : (Γ_.refine p info).consumeArg (.fvar p) = some (Γ₂.refine p info) :=
            consumeArg_refine_self_isRef hr hcons_full
          exact .cover htok hfl hfld harg' hcons' (wf_refine hwf₂)
            (harms₂ info arm h' hm ip₂ hp₂ hnex₂ (wf_refine hwf₂))
        · have hrf : info.isRef = false := Bool.eq_false_iff.2 hr
          have heq : Γ_.refine p info = Γ₂.refine p info :=
            refine_eq_of_nonref hrf (fun w hw => (consumeArg_ne hcons_full hw).symm)
              hp₁ hp₂ hmeta.1 hmeta.2.1 hnt1 hnt2 hmeta.2.2.1
          have hnonref_ex : ∃ c', (Γ_.refine p info) p = some ⟨.nonref, ip₁.ty, c'⟩ := by
            rcases ip₁ with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref => exact ⟨c1, by simp [RcCtx.refine, hp₁]⟩
            | token => exact absurd rfl hnt1
            | obj _ _ _ | persistent =>
              exact ⟨c1 <|> some info, by unfold RcCtx.refine; rw [hp₁]; simp [RcCtx.set, hrf]⟩
          obtain ⟨c', hp_nonref⟩ := hnonref_ex
          have harg' : (Γ_.refine p info).ArgObj (.fvar p) := ⟨_, hp_nonref, hobjz⟩
          have hcons' : (Γ_.refine p info).consumeArg (.fvar p) = some (Γ₂.refine p info) := by
            rw [← heq]; simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp_nonref]
          exact .cover htok hfl hfld harg' hcons' (wf_refine hwf₂)
            (harms₂ info arm h' hm ip₂ hp₂ hnex₂ (wf_refine hwf₂))
    · have hp₁ : Γ_ p = some ip₂ := by rwa [consumeArg_ne hcons epz] at hp₂
      refine ⟨⟨ip₂, hp₁, hlp₂, hig₂⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
      rw [hp₁, Option.some.injEq] at hp; subst hp
      obtain ⟨iz, hiz, hobjz⟩ := harg
      have harg' : (Γ_.refine p info).ArgObj (.fvar z) :=
        ⟨iz, by rw [refine_apply_ne (Ne.symm epz)]; exact hiz, hobjz⟩
      exact .cover htok hfl hfld harg' (consumeArg_refine_ne (by simp [Ne.symm epz]) hcons) (wf_refine hwf₂)
        (harms₂ info arm h' hm ip₂ hp₂ hnex (wf_refine hwf₂))
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    have hpq : p ≠ q := fun e => by subst e; exact hnp z j hfld
    have hdisj' : Disj (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) X_ :=
      disj_of_set_some hdisj (hdisj z (by simp [hz]))
    have hc0' : ∀ i, (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) p = some i →
        i.ctor? = none := fun i hi => by
      by_cases epz : p = z
      · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; exact hc0 iz hz
      · exact hc0 i (by simpa [RcCtx.set, epz] using hi)
    have hnu' : NotUpgradeable (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) p false := by
      intro i hi hmn
      by_cases epz : p = z
      · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; cases hmn
      · exact hnu i (by simpa [RcCtx.set, epz] using hi) hmn
    obtain ⟨⟨ip₂, hp₂, hlp₂, hig₂⟩, harms₂⟩ := ih hdisj' htp_none hnf hnp hc0' hnu' hc
    by_cases epz : p = z
    · subst epz
      simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp₂; subst hp₂
      refine ⟨⟨iz, hz, by rw [VarInfo.IsLive, hzm]; trivial, hig₂⟩, fun info arm h' hm ip hp hnex hwf => ?_⟩
      rw [hz, Option.some.injEq] at hp; subst hp
      by_cases hr : info.isRef = true
      · have hz_ref : (Γ_.refine p info) p = some { iz with ctor? := iz.ctor? <|> some info } := by
          unfold RcCtx.refine; rw [hz]
          rcases iz with ⟨m, _, _⟩; simp only at hzm; subst hzm; simp [RcCtx.set, hr]
        have hq_ref : (Γ_.refine p info) q = some iq := by rw [refine_apply_ne (Ne.symm hpq)]; exact hq
        have hset_eq : (Γ_.refine p info).set p (some ⟨.obj nz false (some [q]), iz.ty, iz.ctor? <|> some info⟩) =
            (Γ_.set p (some { iz with mode := .obj nz false (some [q]) })).refine p info := by
          funext w; by_cases ew : w = p
          · subst ew; unfold RcCtx.refine; simp [RcCtx.set, hr]
          · simp only [RcCtx.set, ew, ↓reduceIte]
            rw [refine_apply_ne ew, refine_apply_ne ew]; simp [RcCtx.set, ew]
        refine .reback hfld hzq hz_ref hzm hq_ref hqm hig ?_
        rw [hset_eq]
        exact harms₂ info arm h' hm { iz with mode := .obj nz false (some [q]) } (by simp [RcCtx.set])
          (by intro he; apply hnex; rcases iz with ⟨m, _, _⟩; simp only at hzm; subst hzm
              simpa [VarInfo.Excludes] using he)
          (by rw [← hset_eq]; exact wf_set_reback hwf hz_ref hzq hq_ref hqm hig)
      · have hrf : info.isRef = false := Bool.eq_false_iff.2 hr
        have hp2_set : (Γ_.set p (some { iz with mode := .obj nz false (some [q]) })) p =
            some { iz with mode := .obj nz false (some [q]) } := by simp [RcCtx.set]
        have heq : Γ_.refine p info =
            (Γ_.set p (some { iz with mode := .obj nz false (some [q]) })).refine p info :=
          refine_eq_of_nonref hrf (fun w hw => by simp [RcCtx.set, hw])
            hz hp2_set rfl rfl
            (by intro h; rw [h] at hzm; cases hzm) (fun h => by cases h) (by simp [hzm])
        rw [heq]
        exact harms₂ info arm h' hm { iz with mode := .obj nz false (some [q]) } (by simp [RcCtx.set])
          (by intro he; apply hnex; rcases iz with ⟨m, _, _⟩; simp only at hzm; subst hzm
              simpa [VarInfo.Excludes] using he) (heq ▸ hwf)
    · have hp₁ : Γ_ p = some ip₂ := by simpa [RcCtx.set, epz] using hp₂
      refine ⟨⟨ip₂, hp₁, hlp₂, hig₂⟩, fun info arm h' hm ip hp hnex hwf => ?_⟩
      rw [hp₁, Option.some.injEq] at hp; subst hp
      have hz_ref : (Γ_.refine p info) z = some iz := by rw [refine_apply_ne (Ne.symm epz)]; exact hz
      have hq_ref : (Γ_.refine p info) q = some iq := by rw [refine_apply_ne (Ne.symm hpq)]; exact hq
      refine .reback hfld hzq hz_ref hzm hq_ref hqm hig ?_
      rw [← refine_set_comm (Ne.symm epz)]
      exact harms₂ info arm h' hm ip₂ hp₂ hnex
        (by rw [refine_set_comm (Ne.symm epz)]; exact wf_set_reback hwf hz_ref hzq hq_ref hqm hig)
  | @cases J_ Γ_ X_ cs_ id hd_ hlive hig _ hctor _ _ _ =>
    cases hc; rw [hdiscr] at hd_
    refine ⟨⟨id, hd_, hlive, hig⟩, fun info arm h' hm ip hp hnex _ => ?_⟩
    rw [hd_, Option.some.injEq] at hp; subst hp
    exact hdiscr ▸ hctor info arm h' hm hnex
  | @flagCases J_ Γ_ X_ cs_ t ti f hd_ htok hfl _ _ _ _ _ _ =>
    cases hc; rw [hdiscr] at hd_; subst hd_; exact absurd hfl (hnf t ti htok)
  | _ => cases hc

/-- Lemma 6: push `inc p 1` into heap arms of `cases p` (dropping it on scalar arms). -/
private theorem comm_cases_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p : FVarId} {chk1 : Bool} {cs : Cases .impure} {alts' : Array (Alt .impure)} {h1}
    (hdiscr : cs.discr = p)
    (halts_ctor : ∀ info arm' h', Alt.ctorAlt info arm' h' ∈ alts'.toList →
      (info.isScalar = true ∧ Alt.ctorAlt info arm' h' ∈ cs.alts.toList) ∨
      (info.isScalar = false ∧ ∃ arm, arm' = .inc p 1 chk1 false arm h1 ∧
        Alt.ctorAlt info arm h' ∈ cs.alts.toList))
    (halts_no_def : ∀ arm', Alt.default arm' ∉ alts'.toList)
    (hdisj : Disj Γ X) (hgood : GoodForInc Γ p)
    (hnf : NotFlag X p) (hnp : NoFldParent X p)
    (hc0 : ∀ i, Γ p = some i → i.ctor? = none)
    (hnu : NotUpgradeable Γ p false)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 chk1 false (.cases cs) h1)) :
    RcTypedTok S retTy rl? J Γ X (.cases (cs.updateAlts alts')) := by
  have hdiscr_upd : (cs.updateAlts alts').discr = p := by rcases cs with ⟨_, _, _, _⟩; exact hdiscr
  have halts_upd : (cs.updateAlts alts').alts = alts' := by rcases cs with ⟨_, _, _, _⟩; rfl
  have hbuild_arms : ∀ {J' : RcJCtxTok} {Γ' : RcCtx} {X' : TokCtx} {ip : VarInfo} {mp : Mode}
      (hp : Γ' p = some ip) (hm : IncMode ip 1 chk1 mp)
      (hchk1 : chk1 = false → ip.IsPtr) (hobj1 : ip.IsObj)
      (hig : ¬ IsIgnoredTy ip.ty)
      (hwf_arms : ∀ info arm h', Alt.ctorAlt info arm h' ∈ cs.alts.toList →
        ¬ ip.Excludes info → (Γ'.refine p info).WF)
      (harms : ∀ info arm h', Alt.ctorAlt info arm h' ∈ cs.alts.toList →
        ¬ ip.Excludes info →
        RcTypedTok S retTy rl? J' ((Γ'.set p (some { ip with mode := mp })).refine p info) X' arm),
      RcTypedTok S retTy rl? J' Γ' X' (.cases (cs.updateAlts alts')) := by
    intro J' Γ' X' ip mp hp hm hchk1 hobj1 hig hwf_arms harms
    have hnt1 : ip.mode ≠ .token := by
      intro h; rcases ip with ⟨m, _, _⟩; simp only at h; subst h; simp [IncMode] at hm
    have hnt2 : mp ≠ .token := by
      rcases ip with ⟨m, _, _⟩; cases m with
      | token => simp [IncMode] at hm
      | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; intro h; cases h
      | persistent => simp only [IncMode] at hm; subst hm; intro h; cases h
      | obj _ _ _ => simp only [IncMode] at hm; subst hm; intro h; cases h
    have hmn : ip.mode = .nonref ↔ mp = .nonref := by
      rcases ip with ⟨m, _, _⟩; cases m with
      | token => simp [IncMode] at hm
      | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; exact Iff.rfl
      | persistent => simp only [IncMode] at hm; subst hm; simp
      | obj _ _ _ => simp only [IncMode] at hm; subst hm; simp
    have hlive : ip.IsLive := by rcases ip with ⟨m, _, _⟩; cases m <;> simp_all [VarInfo.IsLive]
    refine .cases (hdiscr_upd.symm ▸ hp) hlive hig ?_ ?_ ?_
    · intro info arm' h' hm' hnex
      rw [hdiscr_upd]
      rw [halts_upd] at hm'
      rcases halts_ctor info arm' h' hm' with ⟨-, hm_cs⟩ | ⟨-, arm, rfl, hm_cs⟩
      · exact hwf_arms info arm' h' hm_cs hnex
      · exact hwf_arms info arm h' hm_cs hnex
    · intro info arm' h' hm' hnex
      rw [hdiscr_upd]
      rw [halts_upd] at hm'
      rcases halts_ctor info arm' h' hm' with ⟨hsc, hm_cs⟩ | ⟨hsc, arm, rfl, hm_cs⟩
      · have hrf : info.isRef = false := by
          simp only [CtorInfo.isScalar, Bool.not_eq_true'] at hsc; exact hsc
        have heq : Γ'.refine p info = (Γ'.set p (some { ip with mode := mp })).refine p info :=
          refine_eq_of_nonref hrf (fun z hz => by simp [RcCtx.set, hz])
            hp (by simp [RcCtx.set] : (Γ'.set p (some { ip with mode := mp })) p = some { ip with mode := mp })
            rfl rfl hnt1 hnt2 hmn
        rw [heq]; exact harms info arm' h' hm_cs hnex
      · have hrt : info.isRef = true := by
          simp only [CtorInfo.isScalar, Bool.not_eq_false'] at hsc; exact hsc
        have hnr : ip.mode ≠ .nonref := fun h => hnex (.inl ⟨h, hrt⟩)
        have hnr2 : mp ≠ .nonref := fun h => hnr (hmn.2 h)
        have hp_ref : (Γ'.refine p info) p = some { ip with ctor? := ip.ctor? <|> some info } := by
          unfold RcCtx.refine; rw [hp]
          rcases ip with ⟨m, _, _⟩; cases m <;> simp_all [RcCtx.set]
        have hm_ref : IncMode { ip with ctor? := ip.ctor? <|> some info } 1 chk1 mp := by
          rcases ip with ⟨m, _, _⟩; cases m <;> exact hm
        have hset_eq : (Γ'.refine p info).set p (some ⟨mp, ip.ty, ip.ctor? <|> some info⟩) =
            (Γ'.set p (some { ip with mode := mp })).refine p info := by
          funext z; by_cases ez : z = p
          · subst ez; unfold RcCtx.refine; simp only [RcCtx.set, ↓reduceIte]
            cases hmp : mp <;> simp_all
          · simp only [RcCtx.set, ez, ↓reduceIte]
            rw [refine_apply_ne ez, refine_apply_ne ez]; simp [RcCtx.set, ez]
        exact .inc hp_ref hm_ref (fun h => by cases h)
          (fun hc' => by
            rcases hchk1 hc' with hty | ⟨c, hc_eq, hcr⟩
            · exact .inl hty
            · exact .inr ⟨c, by simp [hc_eq], hcr⟩)
          hobj1 (by omega) (hset_eq ▸ harms info arm h' hm_cs hnex)
    · intro arm' hm'; rw [halts_upd] at hm'; exact absurd hm' (halts_no_def arm')
  have hwf_case : ∀ {J' : RcJCtxTok} {Γ' : RcCtx} {X' : TokCtx} {ip : VarInfo} {mp : Mode},
      Γ'.WF → Disj Γ' X' → NotFlag X' p → NoFldParent X' p →
      (∀ i, Γ' p = some i → i.ctor? = none) → NotUpgradeable Γ' p false →
      Γ' p = some ip → IncMode ip 1 chk1 mp → (chk1 = false → ip.IsPtr) → ip.IsObj →
      RcTypedTok S retTy rl? J' (Γ'.set p (some { ip with mode := mp })) X' (.cases cs) →
      RcTypedTok S retTy rl? J' Γ' X' (.cases (cs.updateAlts alts')) := by
    intro J' Γ' X' ip mp hwf' hdisj_ hnf_ hnp_ hc0_ hnu_ hp_ hm_ hchk1_ hobj1_ hk_
    have htp_none : X'.toks p = none := hdisj_ p (by simp [hp_])
    have hdisj1 : Disj (Γ'.set p (some { ip with mode := mp })) X' :=
      disj_of_set_some hdisj_ htp_none
    have hc0_1 : ∀ i, (Γ'.set p (some { ip with mode := mp })) p = some i → i.ctor? = none := by
      intro i hi; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; exact hc0_ ip hp_
    have hnu_1 : NotUpgradeable (Γ'.set p (some { ip with mode := mp })) p false := by
      intro i hi hmn
      simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi
      have hmn0 : ip.mode = .nonref := by
        rcases ip with ⟨m, _, _⟩; cases m with
        | nonref => rfl
        | token => simp [IncMode] at hm_
        | persistent => simp only [IncMode] at hm_; subst hm_; cases hmn
        | obj _ _ _ => simp only [IncMode] at hm_; subst hm_; cases hmn
      exact hnu_ ip hp_ hmn0
    obtain ⟨⟨ip₁, hp₁, -, hig₁⟩, harms₁⟩ :=
      cases_push_refine hdiscr hdisj1 htp_none hnf_ hnp_ hc0_1 hnu_1 hk_
    simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp₁; subst hp₁
    exact hbuild_arms hp_ hm_ hchk1_ hobj1_ hig₁
      (fun info _ _ _ _ => wf_refine hwf')
      (fun info arm h' hm_cs hnex =>
        harms₁ info arm h' hm_cs _ (by simp [RcCtx.set])
          (fun he => hnex ((excludes_set_inc hm_).1 he))
          (wf_refine (wf_set_inc hwf' hp_ hm_)))
  refine inc_strip_outer
    (fun Γ' X' => NotFlag X' p ∧ NoFldParent X' p ∧
      (∀ i, Γ' p = some i → i.ctor? = none) ∧ NotUpgradeable Γ' p false)
    (fun {Γ_ Γ₂ X_ X₂} hQ hd _ hX => ⟨notFlag_drops hQ.1 hX, noFldParent_drops hQ.2.1 hX,
      fun i hi => by
        have hdp := hd p; rw [hi] at hdp
        cases h0 : Γ_ p with
        | none => rw [h0] at hdp; exact hdp.elim
        | some i0 => rw [h0] at hdp; rcases hdp.2.1 with h | h <;> simp [h, hQ.2.2.1 i0 h0],
      notUpgradeable_drops hQ.2.2.2 hd⟩)
    (fun {Γ_ Γ₁ X_ t ti j z} hQ htok _ _ _ hcons _ => by
      refine ⟨fun t' ti' htok' => ?_, fun w j' hwf' => ?_, fun i hi => ?_,
        notUpgradeable_consumeArg hQ.2.2.2 hcons⟩
      · by_cases ett : t' = t
        · rw [ett] at htok'; simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ↓reduceIte,
            Option.some.injEq] at htok'; subst htok'; exact hQ.1 t ti htok
        · simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, ett, ↓reduceIte] at htok'
          exact hQ.1 t' ti' htok'
      · simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hwf'
        split at hwf'
        · cases hwf'
        · split at hwf'
          · cases hwf'
          · exact hQ.2.1 w j' hwf'
      · by_cases epz : p = z
        · subst epz
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
          cases hp₁ : Γ_ p with
          | none => rw [hp₁] at hcons; cases hcons
          | some ip₁ =>
            rw [hp₁] at hcons
            have hc1 := hQ.2.2.1 ip₁ hp₁
            rcases ip₁ with ⟨m1, ty1, c1⟩; simp only at hc1; subst hc1
            cases m1 with
            | nonref | persistent => cases hcons; rw [hp₁] at hi; cases hi; rfl
            | token => cases hcons
            | obj n1 e1 b1 =>
              simp only at hcons; split at hcons
              · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hi
                cases hmo : Mode.obj? (n1 - 1) b1 <;> rw [hmo] at hi <;> cases hi; rfl
              · cases hcons
        · exact hQ.2.2.1 i (by rwa [consumeArg_ne hcons epz] at hi))
    (fun {Γ_ X_ t ti} hQ _ _ _ _ _ =>
      ⟨notFlag_convert hQ.1, hQ.2.1,
       fun i hi => by
        by_cases ept : p = t
        · subst ept; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; rfl
        · exact hQ.2.2.1 i (by simpa [RcCtx.set, ept] using hi),
       fun i hi hmn => by
        by_cases ept : p = t
        · subst ept; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; cases hmn
        · exact hQ.2.2.2 i (by simpa [RcCtx.set, ept] using hi) hmn⟩)
    (fun {Γ_ Γ₁ X_ z} hQ hcons _ => ⟨hQ.1, hQ.2.1, fun i hi => by
      by_cases epz : p = z
      · subst epz
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases hp₁ : Γ_ p with
        | none => rw [hp₁] at hcons; cases hcons
        | some ip₁ =>
          rw [hp₁] at hcons
          have hc1 := hQ.2.2.1 ip₁ hp₁
          rcases ip₁ with ⟨m1, ty1, c1⟩; simp only at hc1; subst hc1
          cases m1 with
          | nonref | persistent => cases hcons; rw [hp₁] at hi; cases hi; rfl
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hi
              cases hmo : Mode.obj? (n1 - 1) b1 <;> rw [hmo] at hi <;> cases hi; rfl
            · cases hcons
      · exact hQ.2.2.1 i (by rwa [consumeArg_ne hcons epz] at hi),
      notUpgradeable_consumeArg hQ.2.2.2 hcons⟩)
    (fun {Γ_ X_ z q j iz _ _ _ _ _ _} hQ _ _ hz _ _ _ _ =>
      ⟨hQ.1, hQ.2.1,
       fun i hi => by
        by_cases epz : p = z
        · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; exact hQ.2.2.1 iz hz
        · exact hQ.2.2.1 i (by simpa [RcCtx.set, epz] using hi),
       fun i hi hmn => by
        by_cases epz : p = z
        · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; cases hmn
        · exact hQ.2.2.2 i (by simpa [RcCtx.set, epz] using hi) hmn⟩)
    (fun {J' Γ' X' ip mp} hdisj' hgood' hQ' hp hm hchk1 hobj1 hk => ?_)
    hdisj hgood ⟨hnf, hnp, hc0, hnu⟩ h
  rcases hgood' with hwf' | hne0
  · exact hwf_case hwf' hdisj' hQ'.1 hQ'.2.1 hQ'.2.2.1 hQ'.2.2.2 hp hm hchk1 hobj1 hk
  · have hne0_ip : ∀ e b, ip.mode ≠ .obj 0 e b := fun e b => hne0 ip e b hp
    clear hne0
    generalize hΓ₁ : Γ'.set p (some { ip with mode := mp }) = Γ₁ at hk
    generalize hc : Code.cases cs = code at hk
    induction hk generalizing Γ' ip mp with
    | @weaken J_ Γ₁_ Γ₂ X_ X₂ c_ hd hwf₂ hX hk' _ =>
      subst hΓ₁; subst hc
      obtain ⟨ip', mp', hΓ_drops, hwf_pre, hp', hm', -, -, hptr', hobj', hdt_pre⟩ :=
        mkPreInc_build hp hm hne0_ip hd hwf₂
      have hc0_pre : ∀ i, (mkPreDec Γ' Γ₂ p) p = some i → i.ctor? = none := fun i hi => by
        have hdp := hΓ_drops p; rw [hi, hp] at hdp
        rcases hdp.2.1 with h | h <;> simp [h, hQ'.2.2.1 ip hp]
      exact .weaken hΓ_drops hwf_pre hX
        (hwf_case hwf_pre (disj_of_drops hdisj' hΓ_drops hX)
          (notFlag_drops hQ'.1 hX) (noFldParent_drops hQ'.2.1 hX) hc0_pre
          (notUpgradeable_drops hQ'.2.2.2 hΓ_drops)
          hp' hm' (fun hc' => hptr' (hchk1 hc')) (hobj' hobj1)
          (.weaken hdt_pre hwf₂ (.refl _) hk'))
    | weakenJ hJ _ ih =>
      exact .weakenJ hJ (ih hdisj' hQ' hp hm hchk1 hobj1 hne0_ip hΓ₁ hc)
    | @cover J_ Γ₁_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ hk' _ =>
      subst hΓ₁; subst hc
      have hwf' := wf_of_inc_consume hp hm hne0_ip hcons hwf₂
      exact hwf_case hwf' hdisj' hQ'.1 hQ'.2.1 hQ'.2.2.1 hQ'.2.2.2 hp hm hchk1 hobj1
        (.cover htok hfl hfld harg hcons hwf₂ hk')
    | @leak J_ Γ₁_ X_ y Γ₂ c_ hcons hwf₂ hk' _ =>
      subst hΓ₁; subst hc
      have hwf' := wf_of_inc_consume hp hm hne0_ip hcons hwf₂
      exact hwf_case hwf' hdisj' hQ'.1 hQ'.2.1 hQ'.2.2.1 hQ'.2.2.2 hp hm hchk1 hobj1 (.leak hcons hwf₂ hk')
    | @convert J_ Γ₁_ X_ t ti c_ htok hfl hgarb hnone hpr _ ih =>
      subst hΓ₁; subst hc
      have htp : t ≠ p := fun e => by
        subst e; have := hdisj' t (by simp [hp]); rw [htok] at this; cases this
      have hΓ't : Γ' t = none := by simpa [RcCtx.set, htp] using hnone
      have hdisj_c : Disj (Γ'.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
        intro z hz; by_cases ezt : z = t
        · subst ezt; simp [TokCtx.setTok]
        · simp only [TokCtx.setTok, ezt, ↓reduceIte]; exact hdisj' z (by simpa [RcCtx.set, ezt] using hz)
      have hset_comm : (Γ'.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).set p (some { ip with mode := mp }) =
          (Γ'.set p (some { ip with mode := mp })).set t (some ⟨.obj 1 true none, ti.ty, none⟩) := by
        funext z; by_cases e1 : z = p
        · subst e1; simp [RcCtx.set, Ne.symm htp]
        · by_cases e2 : z = t
          · subst e2; simp [RcCtx.set, htp]
          · simp [RcCtx.set, e1, e2]
      exact .convert htok hfl hgarb hΓ't hpr
        (ih hdisj_c
          ⟨notFlag_convert hQ'.1, hQ'.2.1,
           fun i hi => hQ'.2.2.1 i (by simpa [RcCtx.set, Ne.symm htp] using hi),
           fun i hi hmn => hQ'.2.2.2 i (by simpa [RcCtx.set, Ne.symm htp] using hi) hmn⟩
          (by simpa [RcCtx.set, Ne.symm htp] using hp) hm hchk1 hobj1 hne0_ip hset_comm rfl)
    | @reback J_ Γ₁_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
      subst hΓ₁; subst hc
      have hqp : q ≠ p := fun e => by subst e; exact hQ'.2.1 z j hfld
      by_cases ezp : z = p
      · subst ezp
        simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz; subst hz
        have hq' : Γ' q = some iq := by simpa [RcCtx.set, Ne.symm hzq] using hq
        rcases ip with ⟨mi, ty, ci⟩
        cases mi with
        | token => simp only [IncMode] at hm
        | nonref => simp only [IncMode] at hm; obtain ⟨-, -, rfl⟩ := hm; cases hzm
        | persistent => simp only [IncMode] at hm; subst hm; cases hzm
        | obj np ep bp =>
          simp only [IncMode] at hm; subst hm; cases hzm
          have hnp0 : np ≠ 0 := fun h0 => by subst h0; exact hne0_ip ep bz rfl
          let ip' : VarInfo := ⟨.obj np false (some [q]), ty, ci⟩
          have hset_eq : (Γ'.set z (some ip')).set z (some { ip' with mode := .obj (np + 1) false (some [q]) }) =
              (Γ'.set z (some ⟨.obj (np + 1) false bz, ty, ci⟩)).set z (some ⟨.obj (np + 1) false (some [q]), ty, ci⟩) := by
            funext w; by_cases ew : w = z <;> simp [RcCtx.set, ew, ip']
          exact .reback hfld hzq hp rfl hq' hqm hig
            (ih (ip := ip') (mp := .obj (np + 1) false (some [q]))
              (disj_of_set_some hdisj' (hdisj' z (by simp [hp])))
              ⟨hQ'.1, hQ'.2.1,
               fun i hi => by
                 simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi
                 exact hQ'.2.2.1 ⟨.obj np ep bz, ty, ci⟩ hp,
               fun i hi hmn => by
                 simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hi; subst hi; cases hmn⟩
              (by simp [RcCtx.set, ip']) (by simp [IncMode, ip']) hchk1 hobj1
              (fun _ _ h => by cases h; exact hnp0 rfl) hset_eq rfl)
      · have hz' : Γ' z = some iz := by simpa [RcCtx.set, ezp] using hz
        have hq' : Γ' q = some iq := by simpa [RcCtx.set, hqp] using hq
        have hset_comm : (Γ'.set z (some { iz with mode := .obj nz false (some [q]) })).set p
            (some { ip with mode := mp }) =
            (Γ'.set p (some { ip with mode := mp })).set z
              (some { iz with mode := .obj nz false (some [q]) }) := by
          funext w; by_cases e1 : w = p
          · subst e1; simp [RcCtx.set, Ne.symm ezp]
          · by_cases e2 : w = z
            · subst e2; simp [RcCtx.set, ezp]
            · simp [RcCtx.set, e1, e2]
        exact .reback hfld hzq hz' hzm hq' hqm hig
          (ih (disj_of_set_some hdisj' (hdisj' z (by simp [hz'])))
            ⟨hQ'.1, hQ'.2.1,
             fun i hi => hQ'.2.2.1 i (by simpa [RcCtx.set, Ne.symm ezp] using hi),
             fun i hi hmn => hQ'.2.2.2 i (by simpa [RcCtx.set, Ne.symm ezp] using hi) hmn⟩
            (by simpa [RcCtx.set, Ne.symm ezp] using hp) hm hchk1 hobj1 hne0_ip hset_comm rfl)
    | @cases J_ Γ₁_ X_ cs_ id hd_ hlive hig hwf_arms hctor _ _ _ =>
      subst hΓ₁; cases hc
      rw [hdiscr] at hd_; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hd_; subst hd_
      exact hbuild_arms hp hm hchk1 hobj1 hig
        (fun info arm h' hm_cs hnex =>
          wf_refine_of_set_inc hp hm
            (hdiscr ▸ hwf_arms info arm h' hm_cs (fun he => hnex ((excludes_set_inc hm).1 he))))
        (fun info arm h' hm_cs hnex =>
          hdiscr ▸ hctor info arm h' hm_cs (fun he => hnex ((excludes_set_inc hm).1 he)))
    | @flagCases J_ Γ₁_ X_ cs_ t ti f hd_ htok hfl _ _ _ _ _ _ =>
      cases hc; rw [hdiscr] at hd_; subst hd_; exact absurd hfl (hQ'.1 t ti htok)
    | _ => cases hc

/-! ## Lemma 7: cancelling `inc p 1; dec root 1; dec p 1` → `dec root 1` -/

/-- `x` is `p` or transitively 0-ref backed by `p` within `S` in `Γ`. -/
private inductive ZeroBackedBy (Γ : RcCtx) (p : FVarId) (S : List FVarId) : FVarId → Prop
  | self : ZeroBackedBy Γ p S p
  | step {x i e ps q} : x ∈ S → Γ x = some i → i.mode = .obj 0 e (some ps) → q ∈ ps →
      ZeroBackedBy Γ p S q → ZeroBackedBy Γ p S x

private theorem zeroBackedBy_mode_of_ne {Γ : RcCtx} {p x : FVarId} {S : List FVarId}
    (hzb : ZeroBackedBy Γ p S x) (hne : x ≠ p) :
    ∃ i e ps, Γ x = some i ∧ i.mode = .obj 0 e (some ps) := by
  cases hzb with
  | self => exact absurd rfl hne
  | step _ hx hxm _ _ => exact ⟨_, _, _, hx, hxm⟩

private theorem zeroBackedBy_none_of_drops {Γ Γ' : RcCtx} {p : FVarId} {S : List FVarId}
    (hd : Γ.DropsTo Γ') (hwf' : Γ'.WF) (hp : Γ' p = none) :
    ∀ {z}, ZeroBackedBy Γ p S z → Γ' z = none := by
  intro z hzb
  induction hzb with
  | self => exact hp
  | @step x i e ps q _ hx hxm hq _ ih =>
    cases hx' : Γ' x with
    | none => rfl
    | some i' =>
      have hdx := hd x; rw [hx, hx'] at hdx
      obtain ⟨-, -, hmd⟩ := hdx
      rw [hxm] at hmd
      cases hm' : i'.mode with
      | nonref | persistent | token => rw [hm'] at hmd; exact hmd.elim
      | obj n' e' b' =>
        rw [hm'] at hmd
        obtain ⟨rfl, -, hb⟩ := hmd
        rcases hb with rfl | ⟨hpos, -⟩
        · obtain ⟨jq, hjq, -, -⟩ := hwf' x i' 0 e' ps hx' hm' q hq
          rw [ih] at hjq; cases hjq
        · omega

private theorem zeroBackedBy_of_drops {Γ Γ' : RcCtx} {p : FVarId} {S : List FVarId}
    (hd : Γ.DropsTo Γ') (hwf' : Γ'.WF) :
    ∀ {z}, ZeroBackedBy Γ p S z → (z = p ∨ (Γ' z).isSome) → ZeroBackedBy Γ' p S z := by
  intro z hzb
  induction hzb with
  | self => intro _; exact .self
  | @step x i e ps q hxS hx hxm hq _ ih =>
    intro hne
    rcases hne with rfl | hsome
    · exact .self
    · cases hx' : Γ' x with
      | none => rw [hx'] at hsome; cases hsome
      | some i' =>
        have hdx := hd x; rw [hx, hx'] at hdx
        obtain ⟨-, -, hmd⟩ := hdx
        rw [hxm] at hmd
        cases hm' : i'.mode with
        | nonref | persistent | token => rw [hm'] at hmd; exact hmd.elim
        | obj n' e' b' =>
          rw [hm'] at hmd
          obtain ⟨rfl, -, hb⟩ := hmd
          rcases hb with rfl | ⟨hpos, -⟩
          · obtain ⟨jq, hjq, -, -⟩ := hwf' x i' 0 e' ps hx' hm' q hq
            exact .step hxS hx' hm' hq (ih (.inr (by simp [hjq])))
          · omega

private theorem zeroBackedBy_set_outside {Γ : RcCtx} {p t : FVarId} {S : List FVarId} {o : Option VarInfo}
    (htS : t ∉ S) :
    ∀ {z}, ZeroBackedBy Γ p S z → ZeroBackedBy (Γ.set t o) p S z := by
  intro z hzb
  induction hzb with
  | self => exact .self
  | @step x i e ps q hxS hx hxm hq _ ih =>
    have hxt : x ≠ t := fun h => by subst h; exact htS hxS
    exact .step hxS (by simp [RcCtx.set, hxt, hx]) hxm hq ih

private theorem zeroBackedBy_consume_ne {Γ Γ₁ : RcCtx} {p y : FVarId} {S : List FVarId}
    (hcons : Γ.consumeArg (.fvar y) = some Γ₁) :
    ∀ {z}, ZeroBackedBy Γ p S z → ZeroBackedBy Γ₁ p S z := by
  intro z hzb
  induction hzb with
  | self => exact .self
  | @step x i e ps q hxS hx hxm hq _ ih =>
    have hxy : x ≠ y := fun h => by
      subst h
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hx] at hcons
      rcases i with ⟨m, _, _⟩; simp only at hxm; subst hxm
      simp at hcons
    exact .step hxS (by rw [consumeArg_ne hcons hxy]; exact hx) hxm hq ih

/-- `dec p 1` is impossible when `X.toks p = none` and `Γ p` is `none` or `.obj 0 _ _`. -/
private theorem no_dec_of_zero_or_none {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p : FVarId} {dchk : Bool} {dobjs? : Option Nat} {k : Code .impure} {h}
    (htp : X.toks p = none)
    (hp : Γ p = none ∨ ∃ i e b, Γ p = some i ∧ i.mode = .obj 0 e b)
    (hd : RcTypedTok S retTy rl? J Γ X (.dec p 1 dchk false dobjs? k h)) : False := by
  generalize hc : Code.dec p 1 dchk false dobjs? k h = code at hd
  induction hd with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt _ hX _ ih =>
    apply ih (TokCtx.DropsTo.toks_none hX htp) _ hc
    rcases hp with hnone | ⟨i, e, b, hpi, him⟩
    · exact .inl (hdt.weak.dom hnone)
    · cases h2 : Γ₂ p with
      | none => exact .inl rfl
      | some i2 =>
        have hdp := hdt p; rw [hpi, h2] at hdp
        obtain ⟨-, -, hmd⟩ := hdp; rw [him] at hmd
        cases hm2 : i2.mode with
        | nonref | persistent | token => rw [hm2] at hmd; exact hmd.elim
        | obj n2 e2 b2 => rw [hm2] at hmd; obtain ⟨rfl, -, -⟩ := hmd; exact .inr ⟨i2, e2, b2, rfl, hm2⟩
  | weakenJ _ _ ih => exact ih htp hp hc
  | @convert J_ Γ_ X_ t ti c_ htok _ _ _ _ _ ih =>
    have htp' : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, htp'] using htp) _ hc
    rcases hp with hnone | ⟨i, e, b, hpi, him⟩
    · exact .inl (by simpa [RcCtx.set, htp'] using hnone)
    · exact .inr ⟨i, e, b, by simpa [RcCtx.set, htp'] using hpi, him⟩
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons _ _ ih =>
    apply ih htp _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases i with ⟨m, _, _⟩; simp only at him; subst him; simp at hcons
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨i, e, b, by rwa [consumeArg_ne hcons epy], him⟩
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok _ _ _ hcons _ _ ih =>
    have htp' : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, htp'] using htp) _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases i with ⟨m, _, _⟩; simp only at him; subst him; simp at hcons
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨i, e, b, by rwa [consumeArg_ne hcons epy], him⟩
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ _ _ hz hzm _ _ _ _ ih =>
    apply ih htp _ hc
    by_cases epz : p = z
    · subst epz
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · rw [hnone] at hz; cases hz
      · rw [hpi, Option.some.injEq] at hz; subst hz
        rw [him] at hzm; cases hzm
        exact .inr ⟨{ i with mode := .obj 0 false (some [q]) }, false, some [q], by simp [RcCtx.set], rfl⟩
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by simpa [RcCtx.set, epz] using hnone)
      · exact .inr ⟨i, e, b, by simpa [RcCtx.set, epz] using hpi, him⟩
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ i_ Γ₁_ Γ₂_ _ hx hm _ _ _ _ _ _ _ _ =>
    cases hc
    rcases hp with hnone | ⟨i, e, b, hpi, him⟩
    · rw [hnone] at hx; cases hx
    · rw [hpi, Option.some.injEq] at hx; subst hx
      rcases i with ⟨m, ty, c⟩; simp only at him; subst him
      simp [RcCtx.consumeN, hpi] at hm
  | _ => cases hc

/-- `S` is a closed fresh projection chain rooted at `p`:
- `p ∈ S`, and no member of `S` is a token in `X`
- `p`'s field-fact parent (if any) lies outside `S`, is not a token, is not `.nonref`, and is the sole backing of `p` when `p` has 0 refs
- every `z ∈ S \ {p}` has field-fact parent in `S` and (if `obj` in `Γ`) is backed by that parent, with all its `Γ`-backings inside `S`
- if `z ∈ S` has a field-fact parent `u ∈ S \ {p}`, then `ZeroBackedBy Γ p u`
- no `w ∉ S` has a field-fact parent in `S` or a `Γ`-backing in `S`. -/
private structure ChainIn (Γ : RcCtx) (X : TokCtx) (p : FVarId) (S : List FVarId) : Prop where
  mem_p : p ∈ S
  noTok : ∀ z ∈ S, X.toks z = none
  p_fld : ∀ q j, X.flds p = some (q, j) →
    q ∉ S ∧ (∀ iq, Γ q = some iq → iq.mode ≠ .nonref) ∧
    (∀ ip n e ps, Γ p = some ip → ip.mode = .obj n e (some ps) → ps = [q])
  p_back : ∀ ip n e ps, Γ p = some ip → ip.mode = .obj n e (some ps) → ∀ q ∈ ps, q ∉ S
  in_fld : ∀ z q j, z ∈ S → z ≠ p → X.flds z = some (q, j) →
    q ∈ S ∧
    (∀ iz nz ez bz, Γ z = some iz → iz.mode = .obj nz ez bz → bz = some [q]) ∧
    (q ≠ p → Γ q = none ∨ ZeroBackedBy Γ p S q)
  in_back : ∀ z iz nz ez ps, z ∈ S → z ≠ p → Γ z = some iz → iz.mode = .obj nz ez (some ps) →
    ps ≠ [] ∧ ∀ q ∈ ps, q ∈ S ∧ ZeroBackedBy Γ p S q
  out_fld : ∀ w q j, w ∉ S → X.flds w = some (q, j) → q ∉ S
  out_back : ∀ w iw nw ew ps, w ∉ S → Γ w = some iw → iw.mode = .obj nw ew (some ps) →
    ∀ q ∈ ps, q ∉ S
  zero_in : ∀ z iz e b, z ∈ S → Γ z = some iz → iz.mode = .obj 0 e b → ZeroBackedBy Γ p S z

/-- When `Γ_out p = none` in `CancelDead`, `p`'s field-fact parent cannot serve as a `reback` target. -/
private def CantRebackP (Γ : RcCtx) (X : TokCtx) (p : FVarId) : Prop :=
  ∀ q j, X.flds p = some (q, j) → X.toks q = none ∧
    match Γ q with
    | none => True
    | some iq => iq.mode = .persistent ∨ iq.mode = .token ∨
        (∃ e ps, iq.mode = .obj 0 e (some ps)) ∨ IsIgnoredTy iq.ty

private def CancelAtAlive (o_out o_in : Option VarInfo) : Prop :=
  match o_out, o_in with
  | some ⟨.nonref, ty, c⟩, o_in => DropPt (some ⟨.nonref, ty, c⟩) o_in
  | some ⟨.persistent, ty, c⟩, some ⟨.persistent, ty', c'⟩ =>
      ty' = ty ∧ (c' = none ∨ c' = c)
  | some ⟨.obj n e b, ty, c⟩, some ⟨.obj n' e' b', ty', c'⟩ =>
      ty' = ty ∧ (c' = none ∨ c' = c) ∧ n' = n + 1 ∧ (e' = true → e = true) ∧ (b' = b ∨ b' = none)
  | _, _ => False

/-- Alive-phase invariant: `Γ_out p = some _` and `Γ_in p` holds one extra reference (or matches nonref/persistent). -/
private structure CancelAlive (p : FVarId) (S : List FVarId) (Γ_out Γ_in : RcCtx) (X : TokCtx) : Prop where
  wf_out : Γ_out.WF
  disj_out : Disj Γ_out X
  chain : ChainIn Γ_out X p S
  at_p : CancelAtAlive (Γ_out p) (Γ_in p)
  off_p : ∀ z, z ≠ p → DropPt (Γ_out z) (Γ_in z)

/-- Dead-phase invariant: `Γ_out p = none` while `Γ_in p = some ⟨.obj 1 _ none, ...⟩`, and
no variable in `Γ_out` is backed by anything in `S`. -/
private structure CancelDead (p : FVarId) (S : List FVarId) (Γ_out Γ_in : RcCtx) (X : TokCtx) : Prop where
  wf_out : Γ_out.WF
  disj_out : Disj Γ_out X
  mem_p : p ∈ S
  noTok : ∀ z ∈ S, X.toks z = none
  out_fld : ∀ w q j, w ∉ S → X.flds w = some (q, j) → q ∉ S
  out_back : ∀ w iw nw ew ps, w ∉ S → Γ_out w = some iw → iw.mode = .obj nw ew (some ps) →
    ∀ q ∈ ps, q ∉ S
  in_fld_dead : ∀ z q j, z ∈ S → z ≠ p → X.flds z = some (q, j) →
    q ∈ S ∧ (q ≠ p → Γ_in q = none ∨ ZeroBackedBy Γ_in p S q)
  in_no_back : ∀ z iz nz ez ps, z ∈ S → Γ_out z = some iz → iz.mode ≠ .obj nz ez (some ps)
  cant_reback : CantRebackP Γ_in X p
  out_p_none : Γ_out p = none
  in_p_one : ∃ ip e, Γ_in p = some ip ∧ ip.mode = .obj 1 e none
  off_S : ∀ w, w ∉ S → DropPt (Γ_out w) (Γ_in w)
  on_S : ∀ z, z ∈ S → z ≠ p →
    DropPt (Γ_out z) (Γ_in z) ∨
    (Γ_out z = none ∧ ZeroBackedBy Γ_in p S z) ∨
    (∃ iz nz ez bz iz' e' ps, Γ_out z = some iz ∧ iz.mode = .obj nz ez bz ∧
      Γ_in z = some iz' ∧ iz'.ty = iz.ty ∧ (iz'.ctor? = none ∨ iz'.ctor? = iz.ctor?) ∧
      (e' = true → ez = true) ∧ iz'.mode = .obj nz e' (some ps) ∧ ∃ r ∈ ps, ZeroBackedBy Γ_in p S r)

private abbrev CancelState (p : FVarId) (S : List FVarId) (Γ_out Γ_in : RcCtx) (X : TokCtx) : Prop :=
  CancelAlive p S Γ_out Γ_in X ∨ CancelDead p S Γ_out Γ_in X

private theorem cancelAtAlive_drops {o_out o_in o_in' : Option VarInfo}
    (ha : CancelAtAlive o_out o_in) (hd : DropPt o_in o_in') (hnn : o_in' ≠ none) :
    CancelAtAlive o_out o_in' := by
  cases o_out with
  | none => exact ha.elim
  | some i_out =>
    rcases i_out with ⟨m_out, ty_out, c_out⟩
    cases m_out with
    | token => exact ha.elim
    | nonref => exact dropPt_trans ha hd
    | persistent =>
      cases o_in with
      | none => exact ha.elim
      | some i_in =>
        rcases i_in with ⟨m_in, ty_in, c_in⟩
        cases m_in with
        | persistent =>
          cases o_in' with
          | none => exact absurd rfl hnn
          | some i_in' =>
            rcases i_in' with ⟨m_in', ty_in', c_in'⟩
            obtain ⟨hty, hc⟩ := ha
            obtain ⟨hty', hc', hmd'⟩ := hd
            cases m_in' with
            | persistent =>
              refine ⟨hty'.trans hty, ?_⟩
              rcases hc' with h | h
              · exact .inl h
              · rcases hc with h2 | h2
                · exact .inl (h.trans h2)
                · exact .inr (h.trans h2)
            | _ => exact hmd'.elim
        | _ => exact ha.elim
    | obj n e b =>
      cases o_in with
      | none => exact ha.elim
      | some i_in =>
        rcases i_in with ⟨m_in, ty_in, c_in⟩
        cases m_in with
        | obj n_in e_in b_in =>
          obtain ⟨hty, hc, hn, he, hb⟩ := ha
          cases o_in' with
          | none => simp only [DropPt] at hd; omega
          | some i_in' =>
            rcases i_in' with ⟨m_in', ty_in', c_in'⟩
            obtain ⟨hty', hc', hmd'⟩ := hd
            cases m_in' with
            | obj n' e' b' =>
              obtain ⟨rfl, he', hb'⟩ := hmd'
              refine ⟨hty'.trans hty, ?_, hn, fun h => he (he' h), ?_⟩
              · rcases hc' with h | h
                · exact .inl h
                · rcases hc with h2 | h2
                  · exact .inl (h.trans h2)
                  · exact .inr (h.trans h2)
              · rcases hb' with rfl | ⟨-, rfl⟩
                · exact hb
                · exact .inr rfl
            | _ => exact hmd'.elim
        | _ => exact ha.elim

private theorem cancelAtAlive_some {o_out o_in : Option VarInfo}
    (ha : CancelAtAlive o_out o_in) : ∃ i_out, o_out = some i_out ∧ i_out.IsLive := by
  cases o_out with
  | none => exact ha.elim
  | some i_out =>
    rcases i_out with ⟨m, ty, c⟩
    cases m with
    | token => exact ha.elim
    | _ => exact ⟨_, rfl, trivial⟩

private theorem cantRebackP_drops {Γ Γ' : RcCtx} {X X' : TokCtx} {p : FVarId}
    (hcr : CantRebackP Γ X p) (hd : Γ.DropsTo Γ') (hX : X.DropsTo X') :
    CantRebackP Γ' X' p := by
  intro q j hf
  obtain ⟨htq, hq⟩ := hcr q j (hX.2.1 p (q, j) hf)
  refine ⟨TokCtx.DropsTo.toks_none hX htq, ?_⟩
  cases h2 : Γ' q with
  | none => trivial
  | some iq2 =>
    have hdq := hd q; rw [h2] at hdq
    cases h1 : Γ q with
    | none => rw [h1] at hdq; exact hdq.elim
    | some iq1 =>
      rw [h1] at hdq hq
      obtain ⟨hty, -, hmd⟩ := hdq
      rcases hq with hp | htok | ⟨e, ps, h0⟩ | hig
      · rw [hp] at hmd
        cases hm2 : iq2.mode with
        | persistent => exact .inl hm2
        | _ => rw [hm2] at hmd; exact hmd.elim
      · rw [htok] at hmd
        cases hm2 : iq2.mode with
        | token => exact .inr (.inl hm2)
        | _ => rw [hm2] at hmd; exact hmd.elim
      · rw [h0] at hmd
        cases hm2 : iq2.mode with
        | obj n2 e2 b2 =>
          rw [hm2] at hmd; obtain ⟨rfl, -, hb2⟩ := hmd
          rcases hb2 with rfl | ⟨hpos, -⟩
          · exact .inr (.inr (.inl ⟨e2, ps, hm2⟩))
          · omega
        | _ => rw [hm2] at hmd; exact hmd.elim
      · exact .inr (.inr (.inr (hty.symm ▸ hig)))

private theorem cantRebackP_convert {Γ : RcCtx} {X : TokCtx} {p t : FVarId} {ti : TokInfo}
    (hcr : CantRebackP Γ X p) (htok : X.toks t = some ti) :
    CantRebackP (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) p := by
  intro q j hf
  obtain ⟨htq, hq⟩ := hcr q j hf
  have hqt : q ≠ t := fun e => by subst e; rw [htq] at htok; cases htok
  refine ⟨by simpa [TokCtx.setTok, hqt] using htq, ?_⟩
  simpa [RcCtx.set, hqt] using hq

private theorem cantRebackP_consume {Γ Γ₁ : RcCtx} {X : TokCtx} {p y : FVarId}
    (hcr : CantRebackP Γ X p) (hcons : Γ.consumeArg (.fvar y) = some Γ₁) :
    CantRebackP Γ₁ X p := by
  intro q j hf
  obtain ⟨htq, hq⟩ := hcr q j hf
  refine ⟨htq, ?_⟩
  by_cases eqy : q = y
  · subst eqy
    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
    cases h1 : Γ q with
    | none => rw [h1] at hcons; cases hcons
    | some iq1 =>
      rw [h1] at hcons hq
      rcases iq1 with ⟨m1, ty1, c1⟩
      cases m1 with
      | nonref =>
        cases hcons; rw [h1]
        rcases hq with h | h | ⟨_, _, h⟩ | hig
        · cases h
        · cases h
        · cases h
        · exact .inr (.inr (.inr hig))
      | persistent => cases hcons; rw [h1]; exact .inl rfl
      | token => cases hcons
      | obj n1 e1 b1 =>
        simp only at hcons; split at hcons
        · rename_i hn1; cases hcons; simp only [RcCtx.set, ↓reduceIte]
          cases hmo : Mode.obj? (n1 - 1) b1 with
          | none => trivial
          | some m' =>
            simp only [Option.map_some]
            rcases hq with h | h | ⟨_, _, h⟩ | hig
            · cases h
            · cases h
            · cases h; omega
            · exact .inr (.inr (.inr hig))
        · cases hcons
  · rw [consumeArg_ne hcons eqy]; exact hq

private theorem cantRebackP_reback {Γ : RcCtx} {X : TokCtx} {p z r : FVarId} {iz : VarInfo} {nz : Nat}
    (hcr : CantRebackP Γ X p) (hz : Γ z = some iz) (hzm : ∃ ez bz, iz.mode = .obj nz ez bz) :
    CantRebackP (Γ.set z (some { iz with mode := .obj nz false (some [r]) })) X p := by
  intro q j hf
  obtain ⟨htq, hq⟩ := hcr q j hf
  refine ⟨htq, ?_⟩
  by_cases eqz : q = z
  · subst eqz
    rw [hz] at hq
    simp only [RcCtx.set, ↓reduceIte]
    obtain ⟨ez, bz, hm⟩ := hzm
    rcases hq with hp | htok | ⟨e, ps, h0⟩ | hig
    · rw [hm] at hp; cases hp
    · rw [hm] at htok; cases htok
    · rw [hm] at h0; cases h0; exact .inr (.inr (.inl ⟨false, [r], rfl⟩))
    · exact .inr (.inr (.inr hig))
  · simpa [RcCtx.set, eqz] using hq

private theorem no_dec_root_dec_p_of_zero_or_none {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p root : FVarId} {dchk1 dchk2 : Bool}
    {dobjs1? dobjs2? : Option Nat} {rest : Code .impure} {h2 h3}
    (hne : p ≠ root) (htp : X.toks p = none)
    (hp : Γ p = none ∨ ∃ i e b, Γ p = some i ∧ i.mode = .obj 0 e b)
    (hd : RcTypedTok S retTy rl? J Γ X
      (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2)) : False := by
  generalize hc : Code.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2 = code at hd
  induction hd with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt _ hX _ ih =>
    apply ih (TokCtx.DropsTo.toks_none hX htp) _ hc
    rcases hp with hnone | ⟨i, e, b, hpi, him⟩
    · exact .inl (hdt.weak.dom hnone)
    · cases h2' : Γ₂ p with
      | none => exact .inl rfl
      | some i2 =>
        have hdp := hdt p; rw [hpi, h2'] at hdp
        obtain ⟨-, -, hmd⟩ := hdp; rw [him] at hmd
        cases hm2 : i2.mode with
        | nonref | persistent | token => rw [hm2] at hmd; exact hmd.elim
        | obj n2 e2 b2 => rw [hm2] at hmd; obtain ⟨rfl, -, -⟩ := hmd; exact .inr ⟨i2, e2, b2, rfl, hm2⟩
  | weakenJ _ _ ih => exact ih htp hp hc
  | @convert J_ Γ_ X_ t ti c_ htok _ _ _ _ _ ih =>
    have htp' : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, htp'] using htp) _ hc
    rcases hp with hnone | ⟨i, e, b, hpi, him⟩
    · exact .inl (by simpa [RcCtx.set, htp'] using hnone)
    · exact .inr ⟨i, e, b, by simpa [RcCtx.set, htp'] using hpi, him⟩
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons _ _ ih =>
    apply ih htp _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases i with ⟨m, _, _⟩; simp only at him; subst him; simp at hcons
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨i, e, b, by rwa [consumeArg_ne hcons epy], him⟩
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok _ _ _ hcons _ _ ih =>
    have htp' : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, htp'] using htp) _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases i with ⟨m, _, _⟩; simp only at him; subst him; simp at hcons
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨i, e, b, by rwa [consumeArg_ne hcons epy], him⟩
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ _ _ hz hzm _ _ _ _ ih =>
    apply ih htp _ hc
    by_cases epz : p = z
    · subst epz
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · rw [hnone] at hz; cases hz
      · rw [hpi, Option.some.injEq] at hz; subst hz
        rw [him] at hzm; cases hzm
        exact .inr ⟨{ i with mode := .obj 0 false (some [q]) }, false, some [q], by simp [RcCtx.set], rfl⟩
    · rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (by simpa [RcCtx.set, epz] using hnone)
      · exact .inr ⟨i, e, b, by simpa [RcCtx.set, epz] using hpi, him⟩
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ _ ir_ Γ₁_ Γ₂_ hx hm hdt _ _ _ _ _ hk' _ =>
    cases hc
    have h1p : Γ₁_ p = Γ_ p := by
      rcases ir_ with ⟨mr, tyr, cr⟩
      cases mr with
      | token => obtain ⟨-, -, -, h1⟩ := hm; rw [h1]; simp [RcCtx.set, hne]
      | nonref => obtain ⟨-, -, -, h1⟩ := hm; rw [h1]
      | persistent => simp only [RcCtx.consumeN, hx] at hm; cases hm; rfl
      | obj nr er br =>
        simp only [RcCtx.consumeN, hx] at hm; split at hm
        · cases hm; simp [RcCtx.set, hne]
        · cases hm
    have hp2 : Γ₂_ p = none ∨ ∃ i e b, Γ₂_ p = some i ∧ i.mode = .obj 0 e b := by
      rcases hp with hnone | ⟨i, e, b, hpi, him⟩
      · exact .inl (hdt.weak.dom (h1p.trans hnone))
      · cases h2' : Γ₂_ p with
        | none => exact .inl rfl
        | some i2 =>
          have hdp := hdt p; rw [h1p, hpi, h2'] at hdp
          obtain ⟨-, -, hmd⟩ := hdp; rw [him] at hmd
          cases hm2 : i2.mode with
          | nonref | persistent | token => rw [hm2] at hmd; exact hmd.elim
          | obj n2 e2 b2 => rw [hm2] at hmd; obtain ⟨rfl, -, -⟩ := hmd; exact .inr ⟨i2, e2, b2, rfl, hm2⟩
    exact no_dec_of_zero_or_none htp hp2 hk'
  | _ => cases hc

/-- `weaken` step for `CancelState`: advances `X` to `X'` via `.weaken (.refl _)`, keeping `Γ_out` fixed. -/
private theorem cancelState_weaken {p : FVarId} {S : List FVarId}
    {Γ_out Γ_in Γ_in' : RcCtx} {X X' : TokCtx}
    (hs : CancelState p S Γ_out Γ_in X)
    (hd : Γ_in.DropsTo Γ_in') (hwf' : Γ_in'.WF) (hX : X.DropsTo X')
    (hnn : Γ_in' p ≠ none) :
    Γ_out.WF ∧ CancelState p S Γ_out Γ_in' X' := by
  rcases hs with ha | hd_
  · refine ⟨ha.wf_out, .inl ⟨ha.wf_out, disj_of_drops ha.disj_out (.refl _) hX, ?_,
      cancelAtAlive_drops ha.at_p (hd p) hnn, fun z hzp => dropPt_trans (ha.off_p z hzp) (hd z)⟩⟩
    exact ⟨ha.chain.mem_p,
      fun z hz => TokCtx.DropsTo.toks_none hX (ha.chain.noTok z hz),
      fun q j hf => ha.chain.p_fld q j (hX.2.1 p (q, j) hf),
      ha.chain.p_back,
      fun z q j hz hzp hf => ha.chain.in_fld z q j hz hzp (hX.2.1 z (q, j) hf),
      ha.chain.in_back,
      fun w q j hw hf => ha.chain.out_fld w q j hw (hX.2.1 w (q, j) hf),
      ha.chain.out_back,
      ha.chain.zero_in⟩
  · refine ⟨hd_.wf_out, .inr ?_⟩
    obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
    have hpin' : ∃ ip' ep', Γ_in' p = some ip' ∧ ip'.mode = .obj 1 ep' none := by
      cases h2 : Γ_in' p with
      | none => exact absurd h2 hnn
      | some ip' =>
        have hdp := hd p; rw [hpin, h2] at hdp
        obtain ⟨-, -, hmd⟩ := hdp; rw [hpm] at hmd
        cases hm' : ip'.mode with
        | nonref | persistent | token => rw [hm'] at hmd; exact hmd.elim
        | obj n' e' b' =>
          rw [hm'] at hmd; obtain ⟨rfl, -, hb'⟩ := hmd
          rcases hb' with rfl | ⟨-, rfl⟩ <;> exact ⟨ip', e', rfl, hm'⟩
    refine ⟨hd_.wf_out, disj_of_drops hd_.disj_out (.refl _) hX, hd_.mem_p,
      fun z hz => TokCtx.DropsTo.toks_none hX (hd_.noTok z hz),
      fun w q j hw hf => hd_.out_fld w q j hw (hX.2.1 w (q, j) hf),
      hd_.out_back,
      fun z q j hz hzp hf => ?_,
      hd_.in_no_back,
      cantRebackP_drops hd_.cant_reback hd hX,
      hd_.out_p_none,
      hpin',
      fun w hw => dropPt_trans (hd_.off_S w hw) (hd w),
      fun z hz hzp => ?_⟩
    · obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hz hzp (hX.2.1 z (q, j) hf)
      refine ⟨hqS, fun hqp => ?_⟩
      rcases hqdead hqp with hqn | hqzb
      · exact .inl (hd.weak.dom hqn)
      · cases h2q : Γ_in' q with
        | none => exact .inl rfl
        | some _ => exact .inr (zeroBackedBy_of_drops hd hwf' hqzb (.inr (by simp [h2q])))
    · rcases hd_.on_S z hz hzp with hdrop | ⟨hnone, hzb⟩ | ⟨iz, nz, ez, bz, iz', e', ps, hzo, hzm, hzi, hty, hct, hez, hzim, r, hr, hzr⟩
      · exact .inl (dropPt_trans hdrop (hd z))
      · cases h2z : Γ_in' z with
        | none => exact .inl (by simp [hnone, DropPt])
        | some _ => exact .inr (.inl ⟨hnone, zeroBackedBy_of_drops hd hwf' hzb (.inr (by simp [h2z]))⟩)
      · cases h2z : Γ_in' z with
        | none =>
          have hdz := hd z; rw [hzi, h2z] at hdz; simp only [hzim] at hdz
          exact .inl (by simp [hzo, DropPt, hzm, hdz])
        | some iz2 =>
          have hdz := hd z; rw [hzi, h2z] at hdz
          obtain ⟨hty2, hct2, hmd2⟩ := hdz; rw [hzim] at hmd2
          cases hm2 : iz2.mode with
          | nonref | persistent | token => rw [hm2] at hmd2; exact hmd2.elim
          | obj n2 e2 b2 =>
            rw [hm2] at hmd2; obtain ⟨rfl, he2, hb2⟩ := hmd2
            have hct' : iz2.ctor? = none ∨ iz2.ctor? = iz.ctor? := by
              rcases hct2 with h | h
              · exact .inl h
              · rcases hct with h2 | h2
                · exact .inl (h.trans h2)
                · exact .inr (h.trans h2)
            rcases hb2 with rfl | ⟨hpos, rfl⟩
            · obtain ⟨jr, hjr, -, -⟩ := hwf' z iz2 n2 e2 ps h2z hm2 r hr
              exact .inr (.inr ⟨iz, n2, ez, bz, iz2, e2, ps, hzo, hzm, rfl, hty2.trans hty, hct',
                fun h => hez (he2 h), hm2,
                r, hr, zeroBackedBy_of_drops hd hwf' hzr (.inr (by simp [hjr]))⟩)
            · left; rw [hzo]; rcases iz with ⟨m, ty, c⟩; rcases iz2 with ⟨m2, ty2, c2⟩
              simp only at hzm hm2 hty hty2 hct'; subst hzm; subst hm2
              exact dropPt_obj_unback (hty2.trans hty) hct' (fun h => hez (he2 h)) hpos

/-- `convert` step for `CancelState`: mirrors `convert` on `Γ_out`. -/
private theorem cancelState_convert {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p t : FVarId} {S : List FVarId} {ti : TokInfo} {Γ_out Γ_in : RcCtx} {X : TokCtx} {c : Code .impure}
    (hs : CancelState p S Γ_out Γ_in X)
    (htok : X.toks t = some ti) (hfl : ti.flag = none) (hgarb : ti.garbage = [])
    (hnone : Γ_in t = none) (hpr : ti.ty.isPossibleRef = true) :
    CancelState p S (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩))
      (Γ_in.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) ∧
    (RcTypedTok Sigs_ retTy rl? J (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) c →
     RcTypedTok Sigs_ retTy rl? J Γ_out X c) := by
  have hconv_disj : ∀ (Γ_ : RcCtx), Disj Γ_ X →
      Γ_ t = none ∧ Disj (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) := by
    intro Γ_ hd_
    have hgt : Γ_ t = none := by
      cases h : Γ_ t with
      | none => rfl
      | some _ => have := hd_ t (by simp [h]); rw [htok] at this; cases this
    refine ⟨hgt, fun z hz => ?_⟩
    by_cases ezt : z = t
    · subst ezt; simp [TokCtx.setTok]
    · simp only [TokCtx.setTok, ezt, ↓reduceIte]; exact hd_ z (by simpa [RcCtx.set, ezt] using hz)
  rcases hs with ha | hd_
  · obtain ⟨hgt, hdisj'⟩ := hconv_disj Γ_out ha.disj_out
    have htS : t ∉ S := fun h => by have := ha.chain.noTok t h; rw [htok] at this; cases this
    have htp : t ≠ p := fun e => by subst e; exact htS ha.chain.mem_p
    refine ⟨.inl ⟨wf_set_convert ha.wf_out hgt, hdisj', ?_,
        by simpa [RcCtx.set, Ne.symm htp] using ha.at_p,
        fun z hzp => ?_⟩,
      .convert htok hfl hgarb hgt hpr⟩
    · refine ⟨ha.chain.mem_p,
        fun z hz => by have hzt : z ≠ t := fun e => by subst e; exact htS hz
                       simpa [TokCtx.setTok, hzt] using ha.chain.noTok z hz,
        fun q j hf => by
          obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
          refine ⟨hqS, fun iq hiq => ?_,
            fun ip n e ps hip him => hqps ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him⟩
          by_cases eqt : q = t
          · subst eqt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiq; subst hiq; intro h; cases h
          · exact hqnr iq (by simpa [RcCtx.set, eqt] using hiq),
        fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him,
        fun z q j hz hzp hf => by
          obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hz hzp hf
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          have hqt : q ≠ t := fun e => by subst e; exact htS hqS
          exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [RcCtx.set, hzt] using hiz) him,
            fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [RcCtx.set, hqt] using hn))
              (fun hz' => .inr (zeroBackedBy_set_outside htS hz'))⟩,
        fun z iz nz ez ps hz hzp hiz him => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hz hzp (by simpa [RcCtx.set, hzt] using hiz) him
          exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, zeroBackedBy_set_outside htS (hq q hqm).2⟩⟩,
        ha.chain.out_fld,
        fun w iw nw ew ps hw hiw him q hq => by
          by_cases ewt : w = t
          · subst ewt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
          · exact ha.chain.out_back w iw nw ew ps hw (by simpa [RcCtx.set, ewt] using hiw) him q hq,
        fun z iz e b hz hiz him => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          exact zeroBackedBy_set_outside htS
            (ha.chain.zero_in z iz e b hz (by simpa [RcCtx.set, hzt] using hiz) him)⟩
    · by_cases ezt : z = t
      · subst ezt; simp [RcCtx.set]; exact dropPt_refl _
      · simp only [RcCtx.set, ezt, ↓reduceIte]; exact ha.off_p z hzp
  · obtain ⟨hgt, hdisj'⟩ := hconv_disj Γ_out hd_.disj_out
    have htS : t ∉ S := fun h => by have := hd_.noTok t h; rw [htok] at this; cases this
    have htp : t ≠ p := fun e => by subst e; exact htS hd_.mem_p
    obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
    refine ⟨.inr ⟨wf_set_convert hd_.wf_out hgt, hdisj', hd_.mem_p,
        fun z hz => by have hzt : z ≠ t := fun e => by subst e; exact htS hz
                       simpa [TokCtx.setTok, hzt] using hd_.noTok z hz,
        hd_.out_fld,
        fun w iw nw ew ps hw hiw him q hq => by
          by_cases ewt : w = t
          · subst ewt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
          · exact hd_.out_back w iw nw ew ps hw (by simpa [RcCtx.set, ewt] using hiw) him q hq,
        fun z q j hz hzp hf => by
          obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hz hzp hf
          have hqt : q ≠ t := fun e => by subst e; exact htS hqS
          refine ⟨hqS, fun hqp => ?_⟩
          rcases hqdead hqp with hqn | hqzb
          · exact .inl (by simpa [RcCtx.set, hqt] using hqn)
          · exact .inr (zeroBackedBy_set_outside htS hqzb),
        fun z iz nz ez ps hz hiz => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          exact hd_.in_no_back z iz nz ez ps hz (by simpa [RcCtx.set, hzt] using hiz),
        cantRebackP_convert hd_.cant_reback htok,
        by simpa [RcCtx.set, Ne.symm htp] using hd_.out_p_none,
        ⟨ip, ep, by simpa [RcCtx.set, Ne.symm htp] using hpin, hpm⟩,
        fun w hw => by
          by_cases ewt : w = t
          · subst ewt; simp [RcCtx.set]; exact dropPt_refl _
          · simp only [RcCtx.set, ewt, ↓reduceIte]; exact hd_.off_S w hw,
        fun z hz hzp => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          simp only [RcCtx.set, hzt, ↓reduceIte]
          rcases hd_.on_S z hz hzp with hdrop | ⟨hn, hzb⟩ | ⟨iz, nz, ez, bz, iz', e', ps, hzo, hzm, hzi, hty, hct, hez, hzim, r, hr, hzr⟩
          · exact .inl hdrop
          · exact .inr (.inl ⟨hn, zeroBackedBy_set_outside htS hzb⟩)
          · exact .inr (.inr ⟨iz, nz, ez, bz, iz', e', ps, hzo, hzm, hzi, hty, hct, hez, hzim,
              r, hr, zeroBackedBy_set_outside htS hzr⟩)⟩,
      .convert htok hfl hgarb hgt hpr⟩

/-- Transfers `ZeroBackedBy Γ_out p S z` to `Γ_in` when `Γ_out` drops to `Γ_in` on `S \ {p}` and `Γ_in.WF`. -/
private theorem zeroBackedBy_of_off_drops {Γ_out Γ_in : RcCtx} {p : FVarId} {S : List FVarId}
    (hoff : ∀ z, z ∈ S → z ≠ p → DropPt (Γ_out z) (Γ_in z)) (hwf_in : Γ_in.WF) :
    ∀ {z}, ZeroBackedBy Γ_out p S z → (z = p ∨ (Γ_in z).isSome) → ZeroBackedBy Γ_in p S z := by
  intro z hzb
  induction hzb with
  | self => intro _; exact .self
  | @step x i e ps q hxS hx hxm hq _ ih =>
    intro hne
    by_cases exp : x = p
    · subst exp; exact .self
    · rcases hne with rfl | hsome
      · exact .self
      · cases hx' : Γ_in x with
        | none => rw [hx'] at hsome; cases hsome
        | some i' =>
          have hdx := hoff x hxS exp; rw [hx, hx'] at hdx
          obtain ⟨-, -, hmd⟩ := hdx; rw [hxm] at hmd
          cases hm' : i'.mode with
          | nonref | persistent | token => rw [hm'] at hmd; exact hmd.elim
          | obj n' e' b' =>
            rw [hm'] at hmd; obtain ⟨rfl, -, hb⟩ := hmd
            rcases hb with rfl | ⟨hpos, -⟩
            · obtain ⟨jq, hjq, -, -⟩ := hwf_in x i' 0 e' ps hx' hm' q hq
              exact .step hxS hx' hm' hq (ih (.inr (by simp [hjq])))
            · omega

/-- Unbacks or upgrades a single variable `q ∉ S` in `Γ_out` to `.obj nq false none` when
`DropPt (Γ_out q) (Γ_in q)` and `Γ_in q = some ⟨.obj nq eq_ none, ...⟩`. -/
private theorem prepare_reback_target {p q : FVarId} {S : List FVarId}
    {Γ_out Γ_in : RcCtx} {X : TokCtx} {iq : VarInfo} {nq : Nat} {eq_ : Bool}
    (hqS : q ∉ S) (hq : Γ_in q = some iq) (hqm : iq.mode = .obj nq eq_ none)
    (hs : CancelState p S Γ_out Γ_in X) :
    ∃ Γ_out' iq' eq',
      Γ_out.DropsTo Γ_out' ∧ Γ_out'.WF ∧
      Γ_out' q = some iq' ∧ iq'.mode = .obj nq eq' none ∧ iq'.ty = iq.ty ∧
      (∀ z, z ≠ q → Γ_out' z = Γ_out z) ∧
      CancelState p S Γ_out' Γ_in X := by
  have hqp : q ≠ p := fun e => by
    subst e; rcases hs with ha | hd_
    · exact hqS ha.chain.mem_p
    · exact hqS hd_.mem_p
  have hdq : DropPt (Γ_out q) (Γ_in q) := by
    rcases hs with ha | hd_
    · exact ha.off_p q hqp
    · exact hd_.off_S q hqS
  rw [hq] at hdq
  cases hq0 : Γ_out q with
  | none => rw [hq0] at hdq; exact hdq.elim
  | some iq0 =>
    rw [hq0] at hdq
    obtain ⟨hty, hct, hmd⟩ := hdq
    rw [hqm] at hmd
    rcases iq0 with ⟨mq0, ty0, c0⟩
    cases mq0 with
    | token | persistent => exact hmd.elim
    | obj nq0 eq0 bq0 =>
      obtain ⟨rfl, heq0, hbq⟩ := hmd
      cases bq0 with
      | none =>
        have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
        exact ⟨Γ_out, ⟨.obj nq eq0 none, ty0, c0⟩, eq0, .refl _, hwf0,
          hq0, rfl, hty.symm, fun _ _ => rfl, hs⟩
      | some ps0 =>
        have hpos : 0 < nq := by rcases hbq with h | ⟨hpos, -⟩; cases h; exact hpos
        let Γ_out' := Γ_out.set q (some ⟨.obj nq eq0 none, ty0, c0⟩)
        have hdt : Γ_out.DropsTo Γ_out' := by
          intro z; show DropPt _ _
          by_cases ez : z = q
          · rw [ez, hq0]; simp only [Γ_out', RcCtx.set, ↓reduceIte]; exact dropPt_obj_unback rfl (.inr rfl) id hpos
          · simp only [Γ_out', RcCtx.set, ez, ↓reduceIte]; exact dropPt_refl _
        have hwf' : Γ_out'.WF := by
          have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
          exact wf_set_same_live hwf0 hq0 trivial rfl (fun _ _ _ h => by cases h)
        have hdp' : DropPt (Γ_out' q) (Γ_in q) := by
          rw [hq]; simp only [Γ_out', RcCtx.set, ↓reduceIte]
          rcases iq with ⟨miq, tyiq, ciq⟩; simp only at hqm hty hct; subst hqm
          exact dropPt_obj_same hty hct heq0
        have hzb_set : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out' p S z :=
          zeroBackedBy_set_outside hqS
        refine ⟨Γ_out', ⟨.obj nq eq0 none, ty0, c0⟩, eq0, hdt, hwf',
          by simp [Γ_out'], rfl, hty.symm, fun z hz => by simp [Γ_out', RcCtx.set, hz], ?_⟩
        rcases hs with ha | hd_
        · left
          refine ⟨hwf', disj_of_set_some ha.disj_out (ha.disj_out q (by simp [hq0])), ?_,
            by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using ha.at_p,
            fun z hzp => by
              by_cases ezq : z = q
              · subst ezq; exact hdp'
              · simp only [Γ_out', RcCtx.set, ezq, ↓reduceIte]; exact ha.off_p z hzp⟩
          refine ⟨ha.chain.mem_p, ha.chain.noTok,
            fun r j hf => by
              obtain ⟨hrS, hrnr, hrps⟩ := ha.chain.p_fld r j hf
              refine ⟨hrS, fun ir hir => ?_, fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hip) him⟩
              by_cases erq : r = q
              · subst erq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hir; subst hir; intro h; cases h
              · exact hrnr ir (by simpa [Γ_out', RcCtx.set, erq] using hir),
            fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hip) him,
            fun z r j hz hzp hf => by
              obtain ⟨hrS, hzb, hrzb⟩ := ha.chain.in_fld z r j hz hzp hf
              have hzq : z ≠ q := fun e => by subst e; exact hqS hz
              have hrq : r ≠ q := fun e => by subst e; exact hqS hrS
              exact ⟨hrS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him,
                fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ_out', RcCtx.set, hrq] using hn))
                  (fun hz' => .inr (hzb_set hz'))⟩,
            fun z iz nz ez ps hz hzp hiz him => by
              have hzq : z ≠ q := fun e => by subst e; exact hqS hz
              obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hz hzp (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him
              exact ⟨hne, fun r hr => ⟨(hq r hr).1, hzb_set (hq r hr).2⟩⟩,
            ha.chain.out_fld,
            fun w iw nw ew ps hw hiw him r hr => by
              by_cases ewq : w = q
              · subst ewq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
              · exact ha.chain.out_back w iw nw ew ps hw (by simpa [Γ_out', RcCtx.set, ewq] using hiw) him r hr,
            fun z iz e b hz hiz him => by
              have hzq : z ≠ q := fun e => by subst e; exact hqS hz
              exact hzb_set (ha.chain.zero_in z iz e b hz (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him)⟩
        · right
          refine ⟨hwf', disj_of_set_some hd_.disj_out (hd_.disj_out q (by simp [hq0])),
            hd_.mem_p, hd_.noTok, hd_.out_fld,
            fun w iw nw ew ps hw hiw him r hr => by
              by_cases ewq : w = q
              · subst ewq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
              · exact hd_.out_back w iw nw ew ps hw (by simpa [Γ_out', RcCtx.set, ewq] using hiw) him r hr,
            hd_.in_fld_dead,
            fun z iz nz ez ps hz hiz => by
              have hzq : z ≠ q := fun e => by subst e; exact hqS hz
              exact hd_.in_no_back z iz nz ez ps hz (by simpa [Γ_out', RcCtx.set, hzq] using hiz),
            hd_.cant_reback,
            by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hd_.out_p_none,
            hd_.in_p_one,
            fun w hw => by
              by_cases ewq : w = q
              · subst ewq; exact hdp'
              · simp only [Γ_out', RcCtx.set, ewq, ↓reduceIte]; exact hd_.off_S w hw,
            fun z hz hzp => by
              have hzq : z ≠ q := fun e => by subst e; exact hqS hz
              simpa [Γ_out', RcCtx.set, hzq] using hd_.on_S z hz hzp⟩
    | nonref =>
      obtain ⟨hpr, heq_f, hpos_fn⟩ := hmd
      subst heq_f
      have hpos : 0 < nq := hpos_fn rfl
      let Γ_out' := Γ_out.set q (some ⟨.obj nq false none, ty0, c0⟩)
      have hdt : Γ_out.DropsTo Γ_out' := by
        intro z; show DropPt _ _
        by_cases ez : z = q
        · rw [ez, hq0]; simp only [Γ_out', RcCtx.set, ↓reduceIte]
          exact dropPt_nonref_obj rfl (.inr rfl) hpr (fun _ => hpos)
        · simp only [Γ_out', RcCtx.set, ez, ↓reduceIte]; exact dropPt_refl _
      have hwf' : Γ_out'.WF := by
        have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
        exact wf_set_same_live hwf0 hq0 trivial rfl (fun _ _ _ h => by cases h)
      have hdp' : DropPt (Γ_out' q) (Γ_in q) := by
        rw [hq]; simp only [Γ_out', RcCtx.set, ↓reduceIte]
        rcases iq with ⟨miq, tyiq, ciq⟩; simp only at hqm hty hct; subst hqm
        exact dropPt_obj_same hty hct (fun h => by cases h)
      have hzb_set : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out' p S z :=
        zeroBackedBy_set_outside hqS
      refine ⟨Γ_out', ⟨.obj nq false none, ty0, c0⟩, false, hdt, hwf',
        by simp [Γ_out'], rfl, hty.symm, fun z hz => by simp [Γ_out', RcCtx.set, hz], ?_⟩
      rcases hs with ha | hd_
      · left
        refine ⟨hwf', disj_of_set_some ha.disj_out (ha.disj_out q (by simp [hq0])), ?_,
          by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using ha.at_p,
          fun z hzp => by
            by_cases ezq : z = q
            · subst ezq; exact hdp'
            · simp only [Γ_out', RcCtx.set, ezq, ↓reduceIte]; exact ha.off_p z hzp⟩
        refine ⟨ha.chain.mem_p, ha.chain.noTok,
          fun r j hf => by
            obtain ⟨hrS, hrnr, hrps⟩ := ha.chain.p_fld r j hf
            refine ⟨hrS, fun ir hir => ?_, fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hip) him⟩
            by_cases erq : r = q
            · subst erq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hir; subst hir; intro h; cases h
            · exact hrnr ir (by simpa [Γ_out', RcCtx.set, erq] using hir),
          fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hip) him,
          fun z r j hz hzp hf => by
            obtain ⟨hrS, hzb, hrzb⟩ := ha.chain.in_fld z r j hz hzp hf
            have hzq : z ≠ q := fun e => by subst e; exact hqS hz
            have hrq : r ≠ q := fun e => by subst e; exact hqS hrS
            exact ⟨hrS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him,
              fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ_out', RcCtx.set, hrq] using hn))
                (fun hz' => .inr (hzb_set hz'))⟩,
          fun z iz nz ez ps hz hzp hiz him => by
            have hzq : z ≠ q := fun e => by subst e; exact hqS hz
            obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hz hzp (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him
            exact ⟨hne, fun r hr => ⟨(hq r hr).1, hzb_set (hq r hr).2⟩⟩,
          ha.chain.out_fld,
          fun w iw nw ew ps hw hiw him r hr => by
            by_cases ewq : w = q
            · subst ewq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
            · exact ha.chain.out_back w iw nw ew ps hw (by simpa [Γ_out', RcCtx.set, ewq] using hiw) him r hr,
          fun z iz e b hz hiz him => by
            have hzq : z ≠ q := fun e => by subst e; exact hqS hz
            exact hzb_set (ha.chain.zero_in z iz e b hz (by simpa [Γ_out', RcCtx.set, hzq] using hiz) him)⟩
      · right
        refine ⟨hwf', disj_of_set_some hd_.disj_out (hd_.disj_out q (by simp [hq0])),
          hd_.mem_p, hd_.noTok, hd_.out_fld,
          fun w iw nw ew ps hw hiw him r hr => by
            by_cases ewq : w = q
            · subst ewq; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
            · exact hd_.out_back w iw nw ew ps hw (by simpa [Γ_out', RcCtx.set, ewq] using hiw) him r hr,
          hd_.in_fld_dead,
          fun z iz nz ez ps hz hiz => by
            have hzq : z ≠ q := fun e => by subst e; exact hqS hz
            exact hd_.in_no_back z iz nz ez ps hz (by simpa [Γ_out', RcCtx.set, hzq] using hiz),
          hd_.cant_reback,
          by simpa [Γ_out', RcCtx.set, Ne.symm hqp] using hd_.out_p_none,
          hd_.in_p_one,
          fun w hw => by
            by_cases ewq : w = q
            · subst ewq; exact hdp'
            · simp only [Γ_out', RcCtx.set, ewq, ↓reduceIte]; exact hd_.off_S w hw,
          fun z hz hzp => by
            have hzq : z ≠ q := fun e => by subst e; exact hqS hz
            simpa [Γ_out', RcCtx.set, hzq] using hd_.on_S z hz hzp⟩

private theorem not_nonref_of_drops {Γ Γ' : RcCtx} {r : FVarId}
    (hd : Γ.DropsTo Γ') (hnn : ∀ ir, Γ r = some ir → ir.mode ≠ .nonref) :
    ∀ ir', Γ' r = some ir' → ir'.mode ≠ .nonref := by
  intro ir' hr' hmn
  have hdr := hd r; rw [hr'] at hdr
  cases hr : Γ r with
  | none => rw [hr] at hdr; exact hdr.elim
  | some ir =>
    rw [hr] at hdr; obtain ⟨-, -, hmd⟩ := hdr; rw [hmn] at hmd
    rcases ir with ⟨mr, _, _⟩
    cases mr with
    | nonref => exact hnn _ hr rfl
    | _ => exact hmd.elim

private theorem not_nonref_of_consumeArg {Γ Γ' : RcCtx} {y r : FVarId}
    (hcons : Γ.consumeArg (.fvar y) = some Γ') (hnn : ∀ ir, Γ r = some ir → ir.mode ≠ .nonref) :
    ∀ ir', Γ' r = some ir' → ir'.mode ≠ .nonref := by
  intro ir' hr' hmn
  by_cases ery : r = y
  · subst ery
    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
    cases hr : Γ r with
    | none => rw [hr] at hcons; cases hcons
    | some ir =>
      rw [hr] at hcons; rcases ir with ⟨mr, tyr, cr⟩
      cases mr with
      | nonref => exact hnn _ hr rfl
      | persistent => cases hcons; rw [hr, Option.some.injEq] at hr'; subst hr'; cases hmn
      | token => cases hcons
      | obj n e b =>
        simp only at hcons; split at hcons
        · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hr'
          cases hmo : Mode.obj? (n - 1) b with
          | none => rw [hmo] at hr'; cases hr'
          | some m' =>
            rw [hmo, Option.map_some, Option.some.injEq] at hr'; subst hr'
            simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hmn
        · cases hcons
  · rw [consumeArg_ne hcons ery] at hr'; exact hnn ir' hr' hmn

/-- `reback` step for `CancelState`. -/
private theorem cancelState_reback {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p z q : FVarId} {S : List FVarId} {j : Nat}
    {iz iq : VarInfo} {nz nq : Nat} {ez eq_ : Bool} {bz : Option (List FVarId)}
    {Γ_out Γ_in : RcCtx} {X : TokCtx} {c : Code .impure}
    (hs : CancelState p S Γ_out Γ_in X)
    (hfld : X.flds z = some (q, j)) (hzq : z ≠ q)
    (hz : Γ_in z = some iz) (hzm : iz.mode = .obj nz ez bz)
    (hq : Γ_in q = some iq) (hqm : iq.mode = .obj nq eq_ none) (hig : ¬ IsIgnoredTy iq.ty) :
    ∃ Γ_out',
      CancelState p S Γ_out' (Γ_in.set z (some { iz with mode := .obj nz false (some [q]) })) X ∧
      (∀ r, (∀ ir, Γ_out r = some ir → ir.mode ≠ .nonref) → ∀ ir', Γ_out' r = some ir' → ir'.mode ≠ .nonref) ∧
      (RcTypedTok Sigs_ retTy rl? J Γ_out' X c → RcTypedTok Sigs_ retTy rl? J Γ_out X c) := by
  let Γ_in' := Γ_in.set z (some { iz with mode := .obj nz false (some [q]) })
  by_cases hzS : z ∈ S
  · by_cases ezp : z = p
    · subst ezp
      rcases hs with ha | hd_
      · obtain ⟨hqS, -, -⟩ := ha.chain.p_fld q j hfld
        obtain ⟨Γ_out1, iq', eq', hdt1, hwf1, hq1, hqm1, htyq, hne1, hs1⟩ :=
          prepare_reback_target hqS hq hqm (.inl ha)
        rcases hs1 with ha1 | hd1
        · cases hp0 : Γ_out1 z with
          | none => have := ha1.at_p; rw [hp0] at this; exact this.elim
          | some ip0 =>
            have hat := ha1.at_p; rw [hp0, hz] at hat
            rcases ip0 with ⟨mp0, typ0, cp0⟩
            cases mp0 with
            | token => exact hat.elim
            | persistent =>
              rcases iz with ⟨miz, tyiz, ciz⟩; simp only at hzm; subst hzm; exact hat.elim
            | nonref =>
              refine ⟨Γ_out1, .inl ⟨ha1.wf_out, ha1.disj_out, ha1.chain, ?_,
                fun w hwp => by simpa [Γ_in', RcCtx.set, hwp] using ha1.off_p w hwp⟩,
                fun _ hnn => not_nonref_of_drops hdt1 hnn,
                fun h => .weaken hdt1 hwf1 (.refl _) h⟩
              rw [hp0]; simp only [RcCtx.set, ↓reduceIte]
              obtain ⟨hty, hct, hmd⟩ := hat; rw [hzm] at hmd
              exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
            | obj np0 ep0 bp0 =>
              rcases iz with ⟨miz, tyiz, ciz⟩; simp only at hzm; subst hzm
              obtain ⟨hty, hct, hneq, -, -⟩ := hat
              let Γ_out2 := Γ_out1.set z (some ⟨.obj np0 false (some [q]), typ0, cp0⟩)
              have hwf2 : Γ_out2.WF := wf_set_reback ha1.wf_out hp0 hzq hq1 hqm1 (htyq.symm ▸ hig)
              have hzb_set : ∀ {w}, ZeroBackedBy Γ_out1 z S w → ZeroBackedBy Γ_out2 z S w := by
                intro w hzb; induction hzb with
                | self => exact .self
                | @step x ix ex ps r hxS hx hxm hr _ ih =>
                  by_cases exp : x = z
                  · subst exp; exact .self
                  · exact .step hxS (by simp [Γ_out2, RcCtx.set, exp, hx]) hxm hr ih
              refine ⟨Γ_out2, .inl ⟨hwf2, disj_of_set_some ha1.disj_out (ha1.disj_out z (by simp [hp0])),
                ?_, ?_, fun w hwp => by simpa [Γ_out2, Γ_in', RcCtx.set, hwp] using ha1.off_p w hwp⟩,
                fun r hnn ir' hr' => by
                  by_cases erz : r = z
                  · subst erz; simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hr'; subst hr'; intro h; cases h
                  · exact not_nonref_of_drops hdt1 hnn ir' (by simpa [Γ_out2, RcCtx.set, erz] using hr'),
                fun h => .weaken hdt1 hwf1 (.refl _) (.reback hfld hzq hp0 rfl hq1 hqm1 (htyq.symm ▸ hig) h)⟩
              · refine ⟨ha1.chain.mem_p, ha1.chain.noTok,
                  fun r j' hf' => by
                    obtain ⟨hrS, hrnr, hrps⟩ := ha1.chain.p_fld r j' hf'
                    have heqq : r = q := by rw [hfld, Option.some.injEq, Prod.mk.injEq] at hf'; exact hf'.1.symm
                    subst heqq
                    refine ⟨hrS, fun ir hir => hrnr ir (by simpa [Γ_out2, RcCtx.set, Ne.symm hzq] using hir),
                      fun ip n e ps hip him => ?_⟩
                    simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; cases him; rfl,
                  fun ip n e ps hip him r hr => by
                    simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; cases him
                    simp only [List.mem_singleton] at hr; subst hr; exact hqS,
                  fun w r j' hw hwp hf' => by
                    obtain ⟨hrS, hwb, hrzb⟩ := ha1.chain.in_fld w r j' hw hwp hf'
                    exact ⟨hrS, fun iw nw ew bw hiw him => hwb iw nw ew bw (by simpa [Γ_out2, RcCtx.set, hwp] using hiw) him,
                      fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ_out2, RcCtx.set, hrp] using hn))
                        (fun hz' => .inr (hzb_set hz'))⟩,
                  fun w iw nw ew ps hw hwp hiw him => by
                    obtain ⟨hne, hq⟩ := ha1.chain.in_back w iw nw ew ps hw hwp (by simpa [Γ_out2, RcCtx.set, hwp] using hiw) him
                    exact ⟨hne, fun r hr => ⟨(hq r hr).1, hzb_set (hq r hr).2⟩⟩,
                  ha1.chain.out_fld,
                  fun w iw nw ew ps hw hiw him r hr => by
                    have hwp : w ≠ z := fun e => by subst e; exact hw ha1.chain.mem_p
                    exact ha1.chain.out_back w iw nw ew ps hw (by simpa [Γ_out2, RcCtx.set, hwp] using hiw) him r hr,
                  fun w iw e b hw hiw him => by
                    by_cases ewp : w = z
                    · subst ewp; exact .self
                    · exact hzb_set (ha1.chain.zero_in w iw e b hw (by simpa [Γ_out2, RcCtx.set, ewp] using hiw) him)⟩
              · simp only [Γ_out2, RcCtx.set, ↓reduceIte, CancelAtAlive]
                exact ⟨hty, hct, hneq, (fun h => by cases h), Or.inl trivial⟩
        · exact absurd hd1.out_p_none (by
            have ⟨i0, hi0, _⟩ := cancelAtAlive_some ha.at_p
            rw [hne1 z hzq, hi0]; simp)
      · -- `CancelDead` at `z = p`: impossible by `cant_reback`!
        obtain ⟨-, hcr⟩ := hd_.cant_reback q j hfld
        rw [hq] at hcr
        rcases hcr with h1 | h2 | ⟨_, _, h3⟩ | h4
        · rw [hqm] at h1; cases h1
        · rw [hqm] at h2; cases h2
        · rw [hqm] at h3; cases h3
        · exact absurd h4 hig
    · -- `z ∈ S, z ≠ p`: `q` must be `p` (otherwise `q ∈ S \ {p}` is `ZeroBackedBy`, contradicting `hqm`!)
      rcases hs with ha | hd_
      · obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS ezp hfld
        have eqp : q = p := by
          by_cases h : q = p
          · exact h
          · rcases hqzb h with hqn | hqzb'
            · have hdq := ha.off_p q h; rw [hqn, hq] at hdq; exact hdq.elim
            · obtain ⟨jq, eq', ps', hjq, hjqm⟩ := zeroBackedBy_mode_of_ne hqzb' h
              have hdq := ha.off_p q h; rw [hjq, hq] at hdq
              obtain ⟨-, -, hmd⟩ := hdq; rw [hjqm, hqm] at hmd
              rcases hmd.2.2 with heq | ⟨hpos, -⟩
              · cases heq
              · omega
        subst eqp
        refine ⟨Γ_out, .inl ⟨ha.wf_out, ha.disj_out, ha.chain,
          by simpa [Γ_in', RcCtx.set, Ne.symm ezp] using ha.at_p, fun w hwp => ?_⟩, fun _ hnn => hnn, id⟩
        by_cases ewz : w = z
        · subst ewz
          simp only [RcCtx.set, ↓reduceIte]
          have hdz := ha.off_p w ezp; rw [hz] at hdz
          cases hzw : Γ_out w with
          | none => rw [hzw] at hdz; exact hdz.elim
          | some iz0 =>
            rw [hzw] at hdz
            obtain ⟨hty, hct, hmd⟩ := hdz; rw [hzm] at hmd
            rcases iz0 with ⟨mz0, ty0, c0⟩
            cases mz0 with
            | token | persistent => exact hmd.elim
            | nonref => exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
            | obj nz0 ez0 bz0 =>
              have hbz0 : bz0 = some [q] := hzb _ nz0 ez0 bz0 hzw rfl
              subst hbz0
              obtain ⟨rfl, -, -⟩ := hmd
              exact dropPt_obj_same hty hct (fun h => by cases h)
        · simp only [RcCtx.set, ewz, ↓reduceIte]; exact ha.off_p w hwp
      · -- `CancelDead`, `z ∈ S, z ≠ p`:
        obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS ezp hfld
        have eqp : q = p := by
          by_cases h : q = p
          · exact h
          · rcases hqdead h with hqn | hqzb
            · rw [hqn] at hq; cases hq
            · obtain ⟨jq, eq', ps', hjq, hjqm⟩ := zeroBackedBy_mode_of_ne hqzb h
              rw [hjq, Option.some.injEq] at hq; subst hq; rw [hjqm] at hqm; cases hqm
        subst eqp
        obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
        have hzb_set : ∀ {w}, ZeroBackedBy Γ_in q S w → ZeroBackedBy Γ_in' q S w := by
          intro w hzb; induction hzb with
          | self => exact .self
          | @step x ix ex ps r hxS hx hxm hr _ ih =>
            by_cases exz : x = z
            · subst exz
              rw [hz, Option.some.injEq] at hx; subst hx; rw [hxm] at hzm; cases hzm
              exact @ZeroBackedBy.step _ _ _ _ { iz with mode := .obj 0 false (some [q]) } _ _ _ hxS
                (by simp [Γ_in']) rfl List.mem_cons_self .self
            · exact .step hxS (by simp [Γ_in', RcCtx.set, exz, hx]) hxm hr ih
        refine ⟨Γ_out, .inr ⟨hd_.wf_out, hd_.disj_out, hd_.mem_p, hd_.noTok, hd_.out_fld, hd_.out_back,
          fun w r j' hw hwp hf' => by
            obtain ⟨hrS, hrdead⟩ := hd_.in_fld_dead w r j' hw hwp hf'
            refine ⟨hrS, fun hrp => ?_⟩
            rcases hrdead hrp with hrn | hrzb
            · by_cases erz : r = z
              · subst erz; rw [hrn] at hz; cases hz
              · exact .inl (by simpa [Γ_in', RcCtx.set, erz] using hrn)
            · exact .inr (hzb_set hrzb),
          hd_.in_no_back,
          cantRebackP_reback hd_.cant_reback hz ⟨ez, bz, hzm⟩,
          hd_.out_p_none,
          ⟨ip, ep, by simpa [Γ_in', RcCtx.set, Ne.symm ezp] using hpin, hpm⟩,
          fun w hw => by
            have hwz : w ≠ z := fun e => by subst e; exact hw hzS
            simpa [Γ_in', RcCtx.set, hwz] using hd_.off_S w hw,
          fun w hw hwp => ?_⟩, fun _ hnn => hnn, id⟩
        by_cases ewz : w = z
        · subst ewz
          simp only [RcCtx.set, ↓reduceIte]
          rcases hd_.on_S w hw hwp with hdrop | ⟨hnone, hzb⟩ | ⟨iz0, nz0, ez0, bz0, iz', e', ps, hwo, hwm, hwi, hty, hct, -, hzim, -, -, -⟩
          · rw [hz] at hdrop
            cases hwo : Γ_out w with
            | none => rw [hwo] at hdrop; exact hdrop.elim
            | some iz0 =>
              rw [hwo] at hdrop
              obtain ⟨hty, hct, hmd⟩ := hdrop; rw [hzm] at hmd
              rcases iz0 with ⟨mz0, ty0, c0⟩
              cases mz0 with
              | token | persistent => exact hmd.elim
              | nonref => left; exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
              | obj nz0 ez0 bz0 =>
                obtain ⟨rfl, -, -⟩ := hmd
                exact .inr (.inr ⟨⟨.obj nz ez0 bz0, ty0, c0⟩, nz, ez0, bz0,
                  { iz with mode := .obj nz false (some [q]) }, false, [q],
                  rfl, rfl, rfl, hty, hct, (fun h => by cases h), rfl, q, List.mem_cons_self, .self⟩)
          · right; left
            obtain ⟨i_z, _, _, hzi, hzim⟩ := zeroBackedBy_mode_of_ne hzb hwp
            rw [hz, Option.some.injEq] at hzi; subst hzi; rw [hzim] at hzm; cases hzm
            exact ⟨hnone, @ZeroBackedBy.step _ _ _ _ { iz with mode := .obj 0 false (some [q]) } _ _ _ hw
              (by simp [RcCtx.set]) rfl List.mem_cons_self .self⟩
          · rw [hz, Option.some.injEq] at hwi; subst hwi; rw [hzm] at hzim; cases hzim
            exact .inr (.inr ⟨iz0, nz, ez0, bz0, { iz with mode := .obj nz false (some [q]) },
              false, [q], hwo, hwm, rfl, hty, hct, (fun h => by cases h), rfl, q, List.mem_cons_self, .self⟩)
        · simp only [RcCtx.set, ewz, ↓reduceIte]
          rcases hd_.on_S w hw hwp with hdrop | ⟨hnone, hzb⟩ | ⟨iz0, nz0, ez0, bz0, iz', e', ps, hwo, hwm, hwi, hty, hct, hez, hzim, r, hr, hzr⟩
          · exact .inl hdrop
          · exact .inr (.inl ⟨hnone, hzb_set hzb⟩)
          · exact .inr (.inr ⟨iz0, nz0, ez0, bz0, iz', e', ps, hwo, hwm, hwi, hty, hct, hez, hzim, r, hr, hzb_set hzr⟩)
  · -- `z ∉ S`: then `q ∉ S`! Mirror `reback (z, q, j)` on `Γ_out`.
    have hqS : q ∉ S := by
      rcases hs with ha | hd_
      · exact ha.chain.out_fld z q j hzS hfld
      · exact hd_.out_fld z q j hzS hfld
    obtain ⟨Γ_out1, iq', eq', hdt1, hwf1, hq1, hqm1, htyq, _, hs1⟩ :=
      prepare_reback_target hqS hq hqm hs
    have hzp : z ≠ p := fun e => by
      subst e; rcases hs1 with ha1 | hd1
      · exact hzS ha1.chain.mem_p
      · exact hzS hd1.mem_p
    have hdz : DropPt (Γ_out1 z) (Γ_in z) := by
      rcases hs1 with ha1 | hd1
      · exact ha1.off_p z hzp
      · exact hd1.off_S z hzS
    rw [hz] at hdz
    cases hz0 : Γ_out1 z with
    | none => rw [hz0] at hdz; exact hdz.elim
    | some iz0 =>
      rw [hz0] at hdz
      obtain ⟨hty, hct, hmd⟩ := hdz; rw [hzm] at hmd
      have hzb_in_set : ∀ {w}, ZeroBackedBy Γ_in p S w → ZeroBackedBy Γ_in' p S w :=
        zeroBackedBy_set_outside hzS
      rcases iz0 with ⟨mz0, ty0, c0⟩
      cases mz0 with
      | token | persistent => exact hmd.elim
      | nonref =>
        refine ⟨Γ_out1, ?_, fun _ hnn => not_nonref_of_drops hdt1 hnn, fun h => .weaken hdt1 hwf1 (.refl _) h⟩
        rcases hs1 with ha1 | hd1
        · left
          refine ⟨ha1.wf_out, ha1.disj_out, ha1.chain,
            by simpa [Γ_in', RcCtx.set, Ne.symm hzp] using ha1.at_p,
            fun w hwp => ?_⟩
          by_cases ewz : w = z
          · subst ewz; rw [hz0]; simp only [RcCtx.set, ↓reduceIte]
            exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
          · simp only [RcCtx.set, ewz, ↓reduceIte]; exact ha1.off_p w hwp
        · right
          obtain ⟨ip, ep, hpin, hpm⟩ := hd1.in_p_one
          refine ⟨hd1.wf_out, hd1.disj_out, hd1.mem_p, hd1.noTok, hd1.out_fld, hd1.out_back,
            fun w r j' hw hwp hf' => by
              obtain ⟨hrS, hrdead⟩ := hd1.in_fld_dead w r j' hw hwp hf'
              have hrz : r ≠ z := fun e => by subst e; exact hzS hrS
              refine ⟨hrS, fun hrp => ?_⟩
              rcases hrdead hrp with hrn | hrzb
              · exact .inl (by simpa [Γ_in', RcCtx.set, hrz] using hrn)
              · exact .inr (hzb_in_set hrzb),
            hd1.in_no_back,
            cantRebackP_reback hd1.cant_reback hz ⟨ez, bz, hzm⟩,
            hd1.out_p_none,
            ⟨ip, ep, by simpa [Γ_in', RcCtx.set, Ne.symm hzp] using hpin, hpm⟩,
            fun w hw => by
              by_cases ewz : w = z
              · subst ewz; rw [hz0]; simp only [RcCtx.set, ↓reduceIte]
                exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
              · simp only [RcCtx.set, ewz, ↓reduceIte]; exact hd1.off_S w hw,
            fun w hw hwp => by
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              simp only [RcCtx.set, hwz, ↓reduceIte]
              rcases hd1.on_S w hw hwp with hdrop | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez, hwim, r, hr, hzr⟩
              · exact .inl hdrop
              · exact .inr (.inl ⟨hn, hzb_in_set hzb⟩)
              · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez, hwim, r, hr, hzb_in_set hzr⟩)⟩
      | obj nz0 ez0 bz0 =>
        obtain ⟨rfl, -, -⟩ := hmd
        let Γ_out2 := Γ_out1.set z (some ⟨.obj nz false (some [q]), ty0, c0⟩)
        have hwf2 : Γ_out2.WF := wf_set_reback hwf1 hz0 hzq hq1 hqm1 (htyq.symm ▸ hig)
        have hdpz : DropPt (Γ_out2 z) (Γ_in' z) := by
          simp only [Γ_out2, Γ_in', RcCtx.set, ↓reduceIte]
          exact dropPt_obj_same hty hct (fun h => by cases h)
        refine ⟨Γ_out2, ?_,
          fun r hnn ir' hr' => by
            by_cases erz : r = z
            · subst erz; simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hr'; subst hr'; intro h; cases h
            · exact not_nonref_of_drops hdt1 hnn ir' (by simpa [Γ_out2, RcCtx.set, erz] using hr'),
          fun h => .weaken hdt1 hwf1 (.refl _) (.reback hfld hzq hz0 rfl hq1 hqm1 (htyq.symm ▸ hig) h)⟩
        rcases hs1 with ha1 | hd1
        · left
          have hzb_out2 : ∀ {w}, ZeroBackedBy Γ_out1 p S w → ZeroBackedBy Γ_out2 p S w :=
            zeroBackedBy_set_outside hzS
          refine ⟨hwf2, disj_of_set_some ha1.disj_out (ha1.disj_out z (by simp [hz0])), ?_,
            by simpa [Γ_out2, Γ_in', RcCtx.set, Ne.symm hzp] using ha1.at_p,
            fun w hwp => by
              by_cases ewz : w = z
              · subst ewz; exact hdpz
              · simp only [Γ_out2, RcCtx.set, ewz, ↓reduceIte]; exact ha1.off_p w hwp⟩
          refine ⟨ha1.chain.mem_p, ha1.chain.noTok,
            fun r j' hf' => by
              obtain ⟨hrS, hrnr, hrps⟩ := ha1.chain.p_fld r j' hf'
              refine ⟨hrS, fun ir hir => ?_,
                fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ_out2, RcCtx.set, Ne.symm hzp] using hip) him⟩
              by_cases erz : r = z
              · subst erz; simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hir; subst hir; intro h; cases h
              · exact hrnr ir (by simpa [Γ_out2, RcCtx.set, erz] using hir),
            fun ip n e ps hip him => ha1.chain.p_back ip n e ps (by simpa [Γ_out2, RcCtx.set, Ne.symm hzp] using hip) him,
            fun w r j' hw hwp hf' => by
              obtain ⟨hrS, hwb, hrzb⟩ := ha1.chain.in_fld w r j' hw hwp hf'
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              have hrz : r ≠ z := fun e => by subst e; exact hzS hrS
              exact ⟨hrS, fun iw nw ew bw hiw him => hwb iw nw ew bw (by simpa [Γ_out2, RcCtx.set, hwz] using hiw) him,
                fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ_out2, RcCtx.set, hrz] using hn))
                  (fun hz' => .inr (hzb_out2 hz'))⟩,
            fun w iw nw ew ps hw hwp hiw him => by
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              obtain ⟨hne, hq⟩ := ha1.chain.in_back w iw nw ew ps hw hwp (by simpa [Γ_out2, RcCtx.set, hwz] using hiw) him
              exact ⟨hne, fun r hr => ⟨(hq r hr).1, hzb_out2 (hq r hr).2⟩⟩,
            ha1.chain.out_fld,
            fun w iw nw ew ps hw hiw him r hr => by
              by_cases ewz : w = z
              · subst ewz; simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                cases him; simp only [List.mem_singleton] at hr; subst hr; exact hqS
              · exact ha1.chain.out_back w iw nw ew ps hw (by simpa [Γ_out2, RcCtx.set, ewz] using hiw) him r hr,
            fun w iw e b hw hiw him => by
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              exact hzb_out2 (ha1.chain.zero_in w iw e b hw (by simpa [Γ_out2, RcCtx.set, hwz] using hiw) him)⟩
        · right
          obtain ⟨ip, ep, hpin, hpm⟩ := hd1.in_p_one
          refine ⟨hwf2, disj_of_set_some hd1.disj_out (hd1.disj_out z (by simp [hz0])),
            hd1.mem_p, hd1.noTok, hd1.out_fld,
            fun w iw nw ew ps hw hiw him r hr => by
              by_cases ewz : w = z
              · subst ewz; simp only [Γ_out2, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                cases him; simp only [List.mem_singleton] at hr; subst hr; exact hqS
              · exact hd1.out_back w iw nw ew ps hw (by simpa [Γ_out2, RcCtx.set, ewz] using hiw) him r hr,
            fun w r j' hw hwp hf' => by
              obtain ⟨hrS, hrdead⟩ := hd1.in_fld_dead w r j' hw hwp hf'
              have hrz : r ≠ z := fun e => by subst e; exact hzS hrS
              refine ⟨hrS, fun hrp => ?_⟩
              rcases hrdead hrp with hrn | hrzb
              · exact .inl (by simpa [Γ_in', RcCtx.set, hrz] using hrn)
              · exact .inr (hzb_in_set hrzb),
            fun w iw nw ew ps hw hiw => by
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              exact hd1.in_no_back w iw nw ew ps hw (by simpa [Γ_out2, RcCtx.set, hwz] using hiw),
            cantRebackP_reback hd1.cant_reback hz ⟨ez, bz, hzm⟩,
            by simpa [Γ_out2, RcCtx.set, Ne.symm hzp] using hd1.out_p_none,
            ⟨ip, ep, by simpa [Γ_in', RcCtx.set, Ne.symm hzp] using hpin, hpm⟩,
            fun w hw => by
              by_cases ewz : w = z
              · subst ewz; exact hdpz
              · simp only [Γ_out2, RcCtx.set, ewz, ↓reduceIte]; exact hd1.off_S w hw,
            fun w hw hwp => by
              have hwz : w ≠ z := fun e => by subst e; exact hzS hw
              simp only [Γ_out2, RcCtx.set, hwz, ↓reduceIte]
              rcases hd1.on_S w hw hwp with hdrop | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez, hwim, r, hr, hzr⟩
              · exact .inl hdrop
              · exact .inr (.inl ⟨hn, hzb_in_set hzb⟩)
              · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez, hwim, r, hr, hzb_in_set hzr⟩)⟩

/-- Updating `X` by `cover` preserves `CancelState` (since `toks` domain is unchanged and `flds` only shrink). -/
private theorem cancelState_cover_X {p t : FVarId} {S : List FVarId} {ti : TokInfo} {j : Nat}
    {Γ_out Γ_in : RcCtx} {X : TokCtx}
    (htok : X.toks t = some ti)
    (hs : CancelState p S Γ_out Γ_in X) :
    CancelState p S Γ_out Γ_in
      (((X.clearFld t j).setFld t none).setTok t (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := by
  let X₂ := ((X.clearFld t j).setFld t none).setTok t (some { ti with garbage := ti.garbage.filter (· ≠ j) })
  have htok_none : ∀ w, X.toks w = none → X₂.toks w = none := fun w hw => by
    have hwt : w ≠ t := fun e => by subst e; rw [hw] at htok; cases htok
    simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using hw
  have hfld_sub : ∀ w f, X₂.flds w = some f → X.flds w = some f := fun w f hf => by
    simp only [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · exact hf
  rcases hs with ha | hd_
  · left
    refine ⟨ha.wf_out, fun w hw => htok_none w (ha.disj_out w hw), ?_, ha.at_p, ha.off_p⟩
    refine ⟨ha.chain.mem_p, fun z hz => htok_none z (ha.chain.noTok z hz),
      fun q k hf => ha.chain.p_fld q k (hfld_sub p (q, k) hf),
      ha.chain.p_back,
      fun z q k hz hzp hf => ha.chain.in_fld z q k hz hzp (hfld_sub z (q, k) hf),
      ha.chain.in_back,
      fun w q k hw hf => ha.chain.out_fld w q k hw (hfld_sub w (q, k) hf),
      ha.chain.out_back, ha.chain.zero_in⟩
  · right
    refine ⟨hd_.wf_out, fun w hw => htok_none w (hd_.disj_out w hw), hd_.mem_p,
      fun z hz => htok_none z (hd_.noTok z hz),
      fun w q k hw hf => hd_.out_fld w q k hw (hfld_sub w (q, k) hf),
      hd_.out_back,
      fun z q k hz hzp hf => hd_.in_fld_dead z q k hz hzp (hfld_sub z (q, k) hf),
      hd_.in_no_back,
      fun q k hf => by
        obtain ⟨h1, h2⟩ := hd_.cant_reback q k (hfld_sub p (q, k) hf)
        exact ⟨htok_none q h1, h2⟩,
      hd_.out_p_none, hd_.in_p_one, hd_.off_S, hd_.on_S⟩

/-- Helper: transitions `CancelAlive` into `CancelDead` when `Γ_out` drops `p` (at 0 refs) and
all 0-ref variables in `S`, unbacking positive-ref variables in `S`, while keeping non-`S`
variables from `Γ_out_off` (which agrees with `Γ_in₂` except keeping `.nonref` from `Γ_out`). -/
private theorem cancelAlive_to_dead_offS {p y : FVarId} {S : List FVarId}
    {Γ_out Γ_in Γ_in₂ : RcCtx} {X : TokCtx}
    (hyS : y ∉ S) (hcons : Γ_in.consumeArg (.fvar y) = some Γ_in₂) (hwf_in₂ : Γ_in₂.WF)
    (hy_dead : Γ_in₂ y = none)
    (ha : CancelAlive p S Γ_out Γ_in X)
    (hp_dead_in : ∃ ip e, Γ_in p = some ip ∧ ip.mode = .obj 1 e none)
    (hp_out_zero : ∃ ip0 e0 b0, Γ_out p = some ip0 ∧ ip0.mode = .obj 0 e0 b0)
    (hcr : CantRebackP Γ_in₂ X p)
    (tyy : Expr) (cy : Option CtorInfo) (ey : Bool) (by_ : Option (List FVarId))
    (hy_out : Γ_out y = some ⟨.obj 1 ey by_, tyy, cy⟩) :
    ∃ Γ_out_pre Γ_out₂,
      Γ_out.DropsTo Γ_out_pre ∧ Γ_out_pre.WF ∧
      Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ ∧ Γ_out₂.WF ∧
      (Γ_out_pre y).map (fun i => (i.ty, i.ctor?)) = (Γ_out y).map (fun i => (i.ty, i.ctor?)) ∧
      (Γ_out.ArgObj (.fvar y) → Γ_out_pre.ArgObj (.fvar y)) ∧
      CancelDead p S Γ_out₂ Γ_in₂ X := by
  have hyp : y ≠ p := fun e => by subst e; exact hyS ha.chain.mem_p
  let Γ_out_pre : RcCtx := fun w =>
    if w = y then some ⟨.obj 1 false none, tyy, cy⟩
    else if w ∈ S then
      if w = p then none
      else match Γ_out w with
        | some ⟨.obj nz ez _, tyz, cz⟩ => if nz = 0 then none else some ⟨.obj nz ez none, tyz, cz⟩
        | o => o
    else
      match Γ_out w with
      | some ⟨.nonref, tyw, cw⟩ => some ⟨.nonref, tyw, cw⟩
      | _ => Γ_in₂ w
  let Γ_out₂ : RcCtx := Γ_out_pre.set y none
  have hcons_out : Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ := by
    simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_out_pre, Γ_out₂, obj?_eq]
  have hdt_pre : Γ_out.DropsTo Γ_out_pre := by
    intro w; show DropPt _ _
    by_cases ewy : w = y
    · subst ewy; rw [hy_out]; simp only [Γ_out_pre, ↓reduceIte]
      cases by_ with
      | none => exact dropPt_obj_same rfl (.inr rfl) (fun h => by cases h)
      | some _ => exact dropPt_obj_unback rfl (.inr rfl) (fun h => by cases h) (by omega)
    · by_cases hwS : w ∈ S
      · by_cases ewp : w = p
        · subst ewp
          obtain ⟨ip0, e0, b0, hp0, hpm0⟩ := hp_out_zero
          rw [hp0]; simp only [Γ_out_pre, ewy, hwS, ↓reduceIte, DropPt, hpm0]
        · simp only [Γ_out_pre, ewy, hwS, ewp, ↓reduceIte]
          cases hw0 : Γ_out w with
          | none => exact dropPt_refl _
          | some iw =>
            rcases iw with ⟨mw, tyw, cw⟩
            cases mw with
            | nonref | persistent | token => exact dropPt_refl _
            | obj nz ez bz =>
              by_cases h0 : nz = 0
              · subst h0; simp [DropPt]
              · simp only [h0, ↓reduceIte]
                exact dropPt_obj_unback rfl (.inr rfl) id (by omega)
      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte]
        have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
        have hdw := ha.off_p w hwp
        rw [← consumeArg_ne hcons ewy] at hdw
        cases hw0 : Γ_out w with
        | none => rw [hw0] at hdw; exact hdw
        | some iw =>
          rcases iw with ⟨mw, tyw, cw⟩
          cases mw with
          | nonref => exact dropPt_refl _
          | obj _ _ _ | persistent | token => rw [hw0] at hdw; exact hdw
  have hwf_of_pre_or_2 : ∀ (Γ_ : RcCtx),
      (∀ w, w ≠ y → Γ_ w = Γ_out_pre w) →
      (Γ_ y = none ∨ Γ_ y = some ⟨.obj 1 false none, tyy, cy⟩) →
      Γ_.WF := by
    intro Γ_ heq hy_case w iw nw ew ps hw hwm q hq
    by_cases ewy : w = y
    · rw [ewy] at hw
      cases hy_case with
      | inl hn => rw [hn] at hw; cases hw
      | inr hs => rw [hs] at hw; cases hw; cases hwm
    · rw [heq w ewy] at hw
      by_cases hwS : w ∈ S
      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
        split at hw
        · cases hw
        · cases hw0 : Γ_out w with
          | none => rw [hw0] at hw; cases hw
          | some iw0 =>
            rw [hw0] at hw
            rcases iw0 with ⟨mw0, tyw0, cw0⟩
            cases mw0 with
            | nonref | persistent | token => cases hw; cases hwm
            | obj nz ez bz =>
              simp only at hw; split at hw <;> cases hw; cases hwm
      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
        have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
        cases hw0 : Γ_out w with
        | none =>
          rw [hw0] at hw; simp only at hw
          have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw; exact hdw.elim
        | some iw0 =>
          rw [hw0] at hw
          rcases iw0 with ⟨mw0, tyw0, cw0⟩
          cases mw0 with
          | nonref => cases hw; cases hwm
          | persistent | token =>
            simp only at hw
            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
            obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd; exact hmd.elim
          | obj nw0 ew0 bw0 =>
            simp only at hw
            obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_in₂ w iw nw ew ps hw hwm q hq
            have hqy : q ≠ y := fun e => by subst e; rw [hy_dead] at hjq; cases hjq
            have hqS : q ∉ S := by
              have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
              obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd
              obtain ⟨rfl, -, hbw⟩ := hmd
              rcases hbw with hbw_eq | ⟨-, hnone⟩
              · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps hwS hw0 (by simp [hbw_eq]) q hq
              · cases hnone
            cases hq0 : Γ_out q with
            | none => exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0, hjq], hjql, hjqig⟩
            | some iq0 =>
              rcases iq0 with ⟨mq0, tyq0, cq0⟩
              cases mq0 with
              | nonref =>
                have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                have hdq := ha.off_p q hqp; rw [hq0, ← consumeArg_ne hcons hqy, hjq] at hdq
                exact ⟨⟨.nonref, tyq0, cq0⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0], trivial, hdq.1 ▸ hjqig⟩
              | obj _ _ _ | persistent | token =>
                exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0, hjq], hjql, hjqig⟩
  have hwf_pre : Γ_out_pre.WF := hwf_of_pre_or_2 Γ_out_pre (fun _ _ => rfl) (.inr (by simp [Γ_out_pre]))
  have hwf_2 : Γ_out₂.WF := hwf_of_pre_or_2 Γ_out₂ (fun w hw => by simp [Γ_out₂, RcCtx.set, hw]) (.inl (by simp [Γ_out₂]))
  have hdisj_2 : Disj Γ_out₂ X := by
    intro w hw; by_cases ewy : w = y
    · subst ewy; simp [Γ_out₂] at hw
    · exact ha.disj_out w (by
        cases h0 : Γ_out w with
        | some _ => rfl
        | none =>
          have h1 := hdt_pre.weak.dom h0
          simp only [Γ_out₂, RcCtx.set, ewy, ↓reduceIte, h1] at hw; cases hw)
  have harg_pre : Γ_out.ArgObj (.fvar y) → Γ_out_pre.ArgObj (.fvar y) := by
    intro ⟨iy, hiy, hobjy⟩; rw [hy_out, Option.some.injEq] at hiy; subst hiy
    exact ⟨⟨.obj 1 false none, tyy, cy⟩, by simp [Γ_out_pre], hobjy⟩
  have hzb_in2 : ∀ {z}, ZeroBackedBy Γ_out p S z → (z = p ∨ (Γ_in₂ z).isSome) → ZeroBackedBy Γ_in₂ p S z := by
    refine zeroBackedBy_of_off_drops (fun z hzS hzp => ?_) hwf_in₂
    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
    rw [consumeArg_ne hcons hzy]; exact ha.off_p z hzp
  refine ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, by simp [Γ_out_pre, hy_out], harg_pre, ?_⟩
  obtain ⟨ip, ep, hpin, hpm⟩ := hp_dead_in
  refine ⟨hwf_2, hdisj_2, ha.chain.mem_p, ha.chain.noTok, ha.chain.out_fld, ?_, ?_, ?_, hcr,
    by simp [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ha.chain.mem_p],
    ⟨ip, ep, by rw [consumeArg_ne hcons (Ne.symm hyp)]; exact hpin, hpm⟩, ?_, ?_⟩
  · intro w iw nw ew ps hwS hiw him q hq
    have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hiw
    simp only [Γ_out₂, RcCtx.set, hwy, ↓reduceIte, Γ_out_pre, hwS] at hiw
    have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
    cases hw0 : Γ_out w with
    | none =>
      rw [hw0] at hiw; simp only at hiw
      have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw; exact hdw.elim
    | some iw0 =>
      rw [hw0] at hiw
      rcases iw0 with ⟨mw0, tyw0, cw0⟩
      cases mw0 with
      | nonref => cases hiw; cases him
      | persistent | token =>
        simp only at hiw
        have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
        obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; exact hmd.elim
      | obj nw0 ew0 bw0 =>
        simp only at hiw
        have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
        obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd
        obtain ⟨rfl, -, hbw⟩ := hmd
        rcases hbw with hbw_eq | ⟨-, hnone⟩
        · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps hwS hw0 (by simp [hbw_eq]) q hq
        · cases hnone
  · intro z q j hzS hzp hf
    obtain ⟨hqS, -, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
    refine ⟨hqS, fun hqp => ?_⟩
    cases h2q : Γ_in₂ q with
    | none => exact .inl rfl
    | some _ =>
      rcases hqzb hqp with hqn | hqzb'
      · have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
        have hdq := ha.off_p q hqp; rw [hqn, ← consumeArg_ne hcons hqy, h2q] at hdq; exact hdq.elim
      · exact .inr (hzb_in2 hqzb' (.inr (by simp [h2q])))
  · intro z iz nz ez ps hzS hiz him
    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
    simp only [Γ_out₂, RcCtx.set, hzy, ↓reduceIte, Γ_out_pre, hzS] at hiz
    split at hiz
    · cases hiz
    · cases hz0 : Γ_out z with
      | none => rw [hz0] at hiz; cases hiz
      | some iz0 =>
        rw [hz0] at hiz; rcases iz0 with ⟨mz0, tyz0, cz0⟩
        cases mz0 with
        | nonref | persistent | token => cases hiz; cases him
        | obj n0 e0 b0 => simp only at hiz; split at hiz <;> cases hiz; cases him
  · intro w hwS
    by_cases ewy : w = y
    · subst ewy; simp [Γ_out₂, hy_dead, DropPt]
    · simp only [Γ_out₂, RcCtx.set, ewy, ↓reduceIte, Γ_out_pre, hwS]
      cases hw0 : Γ_out w with
      | none => exact dropPt_refl _
      | some iw0 =>
        rcases iw0 with ⟨mw0, tyw0, cw0⟩
        cases mw0 with
        | nonref =>
          have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
          have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy] at hdw; exact hdw
        | _ => exact dropPt_refl _
  · intro z hzS hzp
    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
    have hdz := ha.off_p z hzp; rw [← consumeArg_ne hcons hzy] at hdz
    simp only [Γ_out₂, RcCtx.set, hzy, ↓reduceIte, Γ_out_pre, hzS, hzp]
    cases hz0 : Γ_out z with
    | none => rw [hz0] at hdz; exact .inl hdz
    | some iz0 =>
      rw [hz0] at hdz
      rcases iz0 with ⟨mz0, tyz0, cz0⟩
      cases mz0 with
      | nonref | persistent | token => exact .inl hdz
      | obj nz ez bz =>
        by_cases h0 : nz = 0
        · subst h0; simp only [↓reduceIte]
          cases h2z : Γ_in₂ z with
          | none => exact .inl (by simp [DropPt])
          | some _ => exact .inr (.inl ⟨trivial, hzb_in2 (ha.chain.zero_in z _ ez bz hzS hz0 rfl) (.inr (by simp [h2z]))⟩)
        · simp only [h0, ↓reduceIte]
          cases h2z : Γ_in₂ z with
          | none => rw [h2z] at hdz; simp only [DropPt] at hdz; omega
          | some iz2 =>
            rw [h2z] at hdz
            obtain ⟨hty, hct, hmd⟩ := hdz
            rcases iz2 with ⟨mz2, tyz2, cz2⟩
            cases mz2 with
            | nonref | persistent | token => exact hmd.elim
            | obj nz2 ez2 bz2 =>
              obtain ⟨rfl, hez, hbz⟩ := hmd
              rcases hbz with rfl | ⟨-, rfl⟩
              · cases bz2 with
                | none => exact .inl (dropPt_obj_same hty hct hez)
                | some ps =>
                  obtain ⟨hne_ps, hq_ps⟩ := ha.chain.in_back z _ nz2 ez ps hzS hzp hz0 rfl
                  cases ps with
                  | nil => exact absurd rfl hne_ps
                  | cons r rs =>
                    have hr : r ∈ r :: rs := List.mem_cons_self
                    obtain ⟨jr, hjr, -, -⟩ := hwf_in₂ z _ nz2 ez2 (r :: rs) h2z rfl r hr
                    exact .inr (.inr ⟨⟨.obj nz2 ez none, tyz0, cz0⟩, nz2, ez, none,
                      ⟨.obj nz2 ez2 (some (r :: rs)), tyz2, cz2⟩, ez2, r :: rs,
                      rfl, rfl, rfl, hty, hct, hez, rfl, r, hr,
                      hzb_in2 (hq_ps r hr).2 (.inr (by simp [hjr]))⟩)
              · exact .inl (dropPt_obj_same hty hct hez)

/-- `consumeArg (.fvar y)` step for `CancelState` when `y ≠ p` (used by `leak` and `cover`). -/
private theorem cancelState_consume
    {p y : FVarId} {S : List FVarId} {Γ_out Γ_in Γ_in₂ : RcCtx} {X : TokCtx}
    (hyp : y ≠ p) (hs : CancelState p S Γ_out Γ_in X)
    (hcons : Γ_in.consumeArg (.fvar y) = some Γ_in₂) (hwf_in₂ : Γ_in₂.WF) :
    ∃ Γ_out_pre Γ_out₂,
      Γ_out.DropsTo Γ_out_pre ∧ Γ_out_pre.WF ∧
      Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ ∧ Γ_out₂.WF ∧
      (Γ_out_pre y).map (fun i => (i.ty, i.ctor?)) = (Γ_out y).map (fun i => (i.ty, i.ctor?)) ∧
      (Γ_in.ArgObj (.fvar y) → Γ_out_pre.ArgObj (.fvar y)) ∧
      CancelState p S Γ_out₂ Γ_in₂ X := by
  by_cases hyS : y ∈ S
  · -- Case 1: `y ∈ S, y ≠ p`
    have eyp : y ≠ p := hyp
    rcases hs with ha | hd_
    ·
        have hdy := ha.off_p y eyp
        cases hy0 : Γ_out y with
        | none =>
          rw [hy0] at hdy
          cases h1y : Γ_in y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
          | some _ => rw [h1y] at hdy; exact hdy.elim
        | some iy0 =>
          rw [hy0] at hdy
          rcases iy0 with ⟨my0, tyy, cy⟩
          cases my0 with
          | token =>
            cases h1y : Γ_in y with
            | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
            | some iy1 =>
              rw [h1y] at hdy; obtain ⟨-, -, hmd⟩ := hdy
              rcases iy1 with ⟨m1, _, _⟩; cases m1 with
              | token => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
              | _ => exact hmd.elim
          | nonref =>
            refine ⟨Γ_out, Γ_out, .refl _, ha.wf_out, by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0],
              ha.wf_out, by rw [hy0], fun ⟨iy, hiy, hobj⟩ => by
                rw [hiy] at hdy; exact ⟨_, hy0, by simpa [VarInfo.IsObj, hdy.1] using hobj⟩,
              .inl ⟨ha.wf_out, ha.disj_out, ha.chain,
                by rw [consumeArg_ne hcons (Ne.symm eyp)]; exact ha.at_p,
                fun z hzp => ?_⟩⟩
            by_cases ezy : z = y
            · subst ezy
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
              cases h1y : Γ_in z with
              | none => rw [h1y] at hcons; cases hcons
              | some iy1 =>
                rw [h1y] at hcons hdy
                rcases iy1 with ⟨m1, ty1, c1⟩
                cases m1 with
                | nonref | persistent => cases hcons; rw [hy0, h1y]; exact hdy
                | token => cases hcons
                | obj n1 e1 b1 =>
                  simp only at hcons; split at hcons
                  · cases hcons; rw [hy0]; simp only [RcCtx.set, ↓reduceIte]
                    cases hmo : Mode.obj? (n1 - 1) b1 with
                    | none => simp [DropPt]
                    | some m' =>
                      have hm' : m' = .obj (n1 - 1) false b1 := by
                        simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                      subst hm'; simp only [Option.map_some]
                      exact dropPt_nonref_obj hdy.1 hdy.2.1 hdy.2.2.1 (fun hbn => by
                        simp only [obj?_eq, hbn, and_true] at hmo; split at hmo <;> cases hmo; omega)
                  · cases hcons
            · rw [consumeArg_ne hcons ezy]; exact ha.off_p z hzp
          | persistent =>
            cases h1y : Γ_in y with
            | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
            | some iy1 =>
              rw [h1y] at hdy; rcases iy1 with ⟨m1, ty1, c1⟩
              cases m1 with
              | persistent =>
                have h2eq : Γ_in₂ = Γ_in := by
                  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y, Option.some.injEq] at hcons
                  exact hcons.symm
                subst h2eq
                refine ⟨Γ_out, Γ_out, .refl _, ha.wf_out, by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0],
                  ha.wf_out, by rw [hy0], fun ⟨iy, hiy, hobj⟩ => by
                    rw [h1y, Option.some.injEq] at hiy; subst hiy
                    exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from hdy.1] using hobj⟩,
                  .inl ha⟩
              | _ => exact hdy.2.2.elim
          | obj ny ey by_ =>
            cases h1y : Γ_in y with
            | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
            | some iy1 =>
              rw [h1y] at hdy; obtain ⟨htyy, hcty, hmdy⟩ := hdy
              rcases iy1 with ⟨m1, ty1, c1⟩
              cases m1 with
              | nonref | persistent | token => exact hmdy.elim
              | obj ny1 ey1 by1 =>
                obtain ⟨rfl, -, hby⟩ := hmdy
                simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
                split at hcons
                · rename_i hny1
                  cases hcons
                  let Γ_out₂ := Γ_out.set y ((Mode.obj? (ny1 - 1) by_).map ({ mode := ·, ty := tyy, ctor? := cy }))
                  have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
                    simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0, hny1, Γ_out₂]
                  have hwf_out2 : Γ_out₂.WF := by
                    cases hmo : Mode.obj? (ny1 - 1) by_ with
                    | some m' =>
                      have hm' : m' = .obj (ny1 - 1) false by_ := by
                        simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                      subst hm'
                      have h2eq : Γ_out₂ = Γ_out.set y (some ⟨.obj (ny1 - 1) false by_, tyy, cy⟩) := by
                        simp [Γ_out₂, hmo]
                      rw [h2eq]
                      exact wf_set_same_live ha.wf_out hy0 trivial rfl fun _ _ ps h r hr => by
                        cases h
                        obtain ⟨jr, hjr, hjrl, hjrig⟩ := ha.wf_out y _ ny1 ey ps hy0 rfl r hr
                        by_cases ery : r = y
                        · subst ery; rw [hy0, Option.some.injEq] at hjr; subst hjr
                          exact ⟨⟨.obj (ny1 - 1) false (some ps), tyy, cy⟩, by simp [RcCtx.set], trivial, hjrig⟩
                        · exact ⟨jr, by simp [RcCtx.set, ery, hjr], hjrl, hjrig⟩
                    | none =>
                      -- `ny1 = 1 ∧ by_ = none`, so `¬ ZeroBackedBy Γ_out p S y`, hence NO var in `Γ_out` is backed by `y`!
                      have hny_eq : ny1 = 1 ∧ by_ = none := by
                        simp only [obj?_eq] at hmo; split at hmo
                        · rename_i h; exact ⟨by omega, h.2⟩
                        · cases hmo
                      have h2eq : Γ_out₂ = Γ_out.set y none := by simp [Γ_out₂, hmo]
                      rw [h2eq]
                      intro w iw nw ew ps hw hwm q hq
                      have hwy : w ≠ y := fun e => by subst e; simp [RcCtx.set] at hw
                      simp only [RcCtx.set, hwy, ↓reduceIte] at hw
                      have hqy : q ≠ y := by
                        intro e; subst e
                        by_cases hwS : w ∈ S
                        · by_cases ewp : w = p
                          · subst ewp
                            exact absurd hyS (ha.chain.p_back iw nw ew ps hw hwm q hq)
                          · obtain ⟨-, hqS⟩ := ha.chain.in_back w iw nw ew ps hwS ewp hw hwm
                            obtain ⟨_, _, _, hy', hym'⟩ := zeroBackedBy_mode_of_ne (hqS q hq).2 eyp
                            rw [hy0, Option.some.injEq] at hy'; subst hy'; simp only at hym'; cases hym'; omega
                        · exact absurd hyS (ha.chain.out_back w iw nw ew ps hwS hw hwm q hq)
                      obtain ⟨jq, hjq, hjql, hjqig⟩ := ha.wf_out w iw nw ew ps hw hwm q hq
                      exact ⟨jq, by simp [RcCtx.set, hqy, hjq], hjql, hjqig⟩
                  have hzb_out2 : ∀ {w}, ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ_out₂ p S w :=
                    zeroBackedBy_consume_ne hcons_out
                  refine ⟨Γ_out, Γ_out₂, .refl _, ha.wf_out, hcons_out, hwf_out2, by rw [hy0],
                    fun ⟨iy, hiy, hobj⟩ => by
                      rw [h1y, Option.some.injEq] at hiy; subst hiy
                      exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩,
                    .inl ⟨hwf_out2, disj_of_consumeArg ha.disj_out hcons_out, ?_,
                      by simp only [Γ_out₂, RcCtx.set, Ne.symm eyp, ↓reduceIte]; exact ha.at_p,
                      fun z hzp => ?_⟩⟩
                  · refine ⟨ha.chain.mem_p, ha.chain.noTok,
                      fun q j hf => by
                        obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                        have hqy : q ≠ y := fun e => by subst e; exact hqS hyS
                        exact ⟨hqS, fun iq hiq => hqnr iq (by simpa [Γ_out₂, RcCtx.set, hqy] using hiq),
                          fun ip n e ps hip him => hqps ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm eyp] using hip) him⟩,
                      fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm eyp] using hip) him,
                      fun z q j hzS hzp hf => by
                        obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                        refine ⟨hqS, fun iz nz ez bz hiz him => ?_, fun hqp =>
                          (hqzb hqp).elim (fun hn => .inl ((consumeArg_weak hcons_out).dom hn))
                            (fun hz' => .inr (hzb_out2 hz'))⟩
                        by_cases ezy : z = y
                        · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hiz
                          cases hmo : Mode.obj? (ny1 - 1) by_ with
                          | none => rw [hmo] at hiz; cases hiz
                          | some m' =>
                            rw [hmo, Option.map_some, Option.some.injEq] at hiz; subst hiz
                            have hm' : m' = .obj (ny1 - 1) false by_ := by
                              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                            subst hm'; cases him; exact hzb _ ny1 ey by_ hy0 rfl
                        · exact hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him,
                      fun z iz nz ez ps hzS hzp hiz him => by
                        by_cases ezy : z = y
                        · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hiz
                          cases hmo : Mode.obj? (ny1 - 1) by_ with
                          | none => rw [hmo] at hiz; cases hiz
                          | some m' =>
                            rw [hmo, Option.map_some, Option.some.injEq] at hiz; subst hiz
                            have hm' : m' = .obj (ny1 - 1) false by_ := by
                              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                            subst hm'; simp only [Mode.obj.injEq] at him
                            obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                            obtain ⟨hne, hq⟩ := ha.chain.in_back z _ ny1 ey ps hzS hzp hy0 rfl
                            exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb_out2 (hq q hqm).2⟩⟩
                        · obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him
                          exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb_out2 (hq q hqm).2⟩⟩,
                      ha.chain.out_fld,
                      fun w iw nw ew ps hwS hiw him q hq => by
                        have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                        exact ha.chain.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him q hq,
                      fun z iz e b hzS hiz him => by
                        by_cases ezy : z = y
                        · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hiz
                          cases hmo : Mode.obj? (ny1 - 1) by_ with
                          | none => rw [hmo] at hiz; cases hiz
                          | some m' =>
                            rw [hmo, Option.map_some, Option.some.injEq] at hiz; subst hiz
                            have hm' : m' = .obj (ny1 - 1) false by_ := by
                              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                            subst hm'; simp only [Mode.obj.injEq] at him
                            obtain ⟨hn0, -, -⟩ := him
                            cases by_ with
                            | none => rw [hn0] at hmo; simp [obj?_eq] at hmo
                            | some ps =>
                              obtain ⟨hne, hq⟩ := ha.chain.in_back z _ ny1 ey ps hzS eyp hy0 rfl
                              cases ps with
                              | nil => exact absurd rfl hne
                              | cons r rs =>
                                exact @ZeroBackedBy.step _ _ _ _ { mode := .obj 0 false (some (r :: rs)), ty := tyy, ctor? := cy } _ _ _ hzS
                                  (by simp [Γ_out₂, hn0, obj?_eq]) rfl List.mem_cons_self
                                  (hzb_out2 (hq r List.mem_cons_self).2)
                        · exact hzb_out2 (ha.chain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him)⟩
                  · by_cases ezy : z = y
                    · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte]
                      cases hmo1 : Mode.obj? (ny1 - 1) by1 with
                      | none =>
                        have hny1' : ny1 - 1 = 0 ∧ by1 = none := by
                          simp only [obj?_eq] at hmo1; split at hmo1
                          · assumption
                          · cases hmo1
                        cases hmo0 : Mode.obj? (ny1 - 1) by_ with
                        | none => simp [DropPt]
                        | some m0 =>
                          have hm0 : m0 = .obj (ny1 - 1) false by_ := by
                            simp only [obj?_eq] at hmo0; split at hmo0 <;> cases hmo0; rfl
                          subst hm0; simp [DropPt, hny1'.1]
                      | some m1' =>
                        have hm1' : m1' = .obj (ny1 - 1) false by1 := by
                          simp only [obj?_eq] at hmo1; split at hmo1 <;> cases hmo1; rfl
                        subst hm1'
                        cases hmo0 : Mode.obj? (ny1 - 1) by_ with
                        | none =>
                          have h0 : ny1 - 1 = 0 ∧ by_ = none := by
                            simp only [obj?_eq] at hmo0; split at hmo0
                            · assumption
                            · cases hmo0
                          have hby1 : by1 = none := by
                            rcases hby with h | ⟨-, h⟩
                            · rw [h0.2] at h; exact h
                            · exact h
                          rw [h0.1, hby1] at hmo1; simp [obj?_eq] at hmo1
                        | some m0 =>
                          have hm0 : m0 = .obj (ny1 - 1) false by_ := by
                            simp only [obj?_eq] at hmo0; split at hmo0 <;> cases hmo0; rfl
                          subst hm0; simp only [Option.map_some]
                          rcases hby with rfl | ⟨_, rfl⟩
                          · exact dropPt_obj_same htyy hcty (fun h => by cases h)
                          · have hpos' : 0 < ny1 - 1 := by
                              simp only [obj?_eq, and_true] at hmo1; split at hmo1 <;> cases hmo1; omega
                            exact dropPt_obj_unback htyy hcty (fun h => by cases h) hpos'
                    · simp only [Γ_out₂, RcCtx.set, ezy, ↓reduceIte]; exact ha.off_p z hzp
                · cases hcons
    ·
        -- `CancelDead`, `y ∈ S, y ≠ p`:
        have hzb_in2 : ∀ {w}, ZeroBackedBy Γ_in p S w → ZeroBackedBy Γ_in₂ p S w :=
          zeroBackedBy_consume_ne hcons
        obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
        have hpin2 : Γ_in₂ p = some ip := by rw [consumeArg_ne hcons (Ne.symm eyp)]; exact hpin
        rcases hd_.on_S y hyS eyp with hdy | ⟨hynone, hyzb⟩ | ⟨iy0, ny, ey, by_, iy1, ey1, psy1, hy0, hym0, hy1, htyy, hcty, -, hym1, r, hr, hzr⟩
        · -- `DropPt (Γ_out y) (Γ_in y)`
          cases hy0 : Γ_out y with
          | none =>
            rw [hy0] at hdy
            cases h1y : Γ_in y with
            | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
            | some _ => rw [h1y] at hdy; exact hdy.elim
          | some iy0 =>
            rw [hy0] at hdy; rcases iy0 with ⟨my0, tyy, cy⟩
            cases my0 with
            | token =>
              cases h1y : Γ_in y with
              | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
              | some iy1 =>
                rw [h1y] at hdy; obtain ⟨-, -, hmd⟩ := hdy
                rcases iy1 with ⟨m1, _, _⟩; cases m1 with
                | token => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
                | _ => exact hmd.elim
            | nonref =>
              refine ⟨Γ_out, Γ_out, .refl _, hd_.wf_out, by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0],
                hd_.wf_out, by rw [hy0], fun ⟨iy, hiy, hobj⟩ => by
                  rw [hiy] at hdy; exact ⟨_, hy0, by simpa [VarInfo.IsObj, hdy.1] using hobj⟩,
                .inr ⟨hd_.wf_out, hd_.disj_out, hd_.mem_p, hd_.noTok, hd_.out_fld, hd_.out_back,
                  fun z q j hzS hzp hf => by
                    obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                    refine ⟨hqS, fun hqp => ?_⟩
                    rcases hqdead hqp with hqn | hqzb
                    · exact .inl ((consumeArg_weak hcons).dom hqn)
                    · exact .inr (hzb_in2 hqzb),
                  hd_.in_no_back, cantRebackP_consume hd_.cant_reback hcons, hd_.out_p_none,
                  ⟨ip, ep, hpin2, hpm⟩,
                  fun w hwS => by
                    have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                    rw [consumeArg_ne hcons hwy]; exact hd_.off_S w hwS,
                  fun z hzS hzp => ?_⟩⟩
              by_cases ezy : z = y
              · subst ezy; left
                simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
                cases h1y : Γ_in z with
                | none => rw [h1y] at hcons; cases hcons
                | some iy1 =>
                  rw [h1y] at hcons hdy; rcases iy1 with ⟨m1, ty1, c1⟩
                  cases m1 with
                  | nonref | persistent => cases hcons; rw [hy0, h1y]; exact hdy
                  | token => cases hcons
                  | obj n1 e1 b1 =>
                    simp only at hcons; split at hcons
                    · cases hcons; rw [hy0]; simp only [RcCtx.set, ↓reduceIte]
                      cases hmo : Mode.obj? (n1 - 1) b1 with
                      | none => simp [DropPt]
                      | some m' =>
                        have hm' : m' = .obj (n1 - 1) false b1 := by
                          simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                        subst hm'; simp only [Option.map_some]
                        exact dropPt_nonref_obj hdy.1 hdy.2.1 hdy.2.2.1 (fun hbn => by
                          simp only [obj?_eq, hbn, and_true] at hmo; split at hmo <;> cases hmo; omega)
                    · cases hcons
              · rw [consumeArg_ne hcons ezy]
                rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                · exact .inl h
                · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
                · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)
            | persistent =>
              cases h1y : Γ_in y with
              | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
              | some iy1 =>
                rw [h1y] at hdy; rcases iy1 with ⟨m1, ty1, c1⟩
                cases m1 with
                | persistent =>
                  have h2eq : Γ_in₂ = Γ_in := by
                    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y, Option.some.injEq] at hcons
                    exact hcons.symm
                  subst h2eq
                  refine ⟨Γ_out, Γ_out, .refl _, hd_.wf_out, by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0],
                    hd_.wf_out, by rw [hy0], fun ⟨iy, hiy, hobj⟩ => by
                      rw [h1y, Option.some.injEq] at hiy; subst hiy
                      exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from hdy.1] using hobj⟩,
                    .inr hd_⟩
                | _ => exact hdy.2.2.elim
            | obj ny ey by_ =>
              have hby_none : by_ = none := by
                cases by_ with | none => rfl | some ps => exact absurd rfl (hd_.in_no_back y _ ny ey ps hyS hy0)
              subst hby_none
              cases h1y : Γ_in y with
              | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
              | some iy1 =>
                rw [h1y] at hdy; obtain ⟨htyy, hcty, hmdy⟩ := hdy
                rcases iy1 with ⟨m1, ty1, c1⟩
                cases m1 with
                | nonref | persistent | token => exact hmdy.elim
                | obj ny1 ey1 by1 =>
                  obtain ⟨rfl, -, hby1⟩ := hmdy
                  have hby1' : by1 = none := by rcases hby1 with h | ⟨-, h⟩ <;> exact h
                  subst hby1'
                  have hcons_orig : Γ_in.consumeArg (.fvar y) = some Γ_in₂ := hcons
                  simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
                  split at hcons
                  · rename_i hny1
                    cases hcons
                    let Γ_out₂ := Γ_out.set y ((Mode.obj? (ny1 - 1) none).map ({ mode := ·, ty := tyy, ctor? := cy }))
                    have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
                      simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0, hny1, Γ_out₂]
                    have hwf_out2 : Γ_out₂.WF := by
                      intro w iw nw ew ps hw hwm q hq
                      have hwy : w ≠ y := by
                        intro e; subst e; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hw
                        cases hmo : Mode.obj? (ny1 - 1) none with
                        | none => rw [hmo] at hw; cases hw
                        | some m' =>
                          rw [hmo, Option.map_some, Option.some.injEq] at hw; subst hw
                          simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hwm
                      simp only [Γ_out₂, RcCtx.set, hwy, ↓reduceIte] at hw
                      have hqy : q ≠ y := by
                        intro e; subst e
                        by_cases hwS : w ∈ S
                        · exact hd_.in_no_back w iw nw ew ps hwS hw hwm
                        · exact absurd hyS (hd_.out_back w iw nw ew ps hwS hw hwm q hq)
                      obtain ⟨jq, hjq, hjql, hjqig⟩ := hd_.wf_out w iw nw ew ps hw hwm q hq
                      exact ⟨jq, by simp [Γ_out₂, RcCtx.set, hqy, hjq], hjql, hjqig⟩
                    refine ⟨Γ_out, Γ_out₂, .refl _, hd_.wf_out, hcons_out, hwf_out2, by rw [hy0],
                      fun ⟨iy, hiy, hobj⟩ => by
                        rw [h1y, Option.some.injEq] at hiy; subst hiy
                        exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩,
                      .inr ⟨hwf_out2, disj_of_consumeArg hd_.disj_out hcons_out, hd_.mem_p, hd_.noTok,
                        hd_.out_fld,
                        fun w iw nw ew ps hwS hiw him q hq => by
                          have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                          exact hd_.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him q hq,
                        fun z q j hzS hzp hf => by
                          obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                          refine ⟨hqS, fun hqp => ?_⟩
                          rcases hqdead hqp with hqn | hqzb
                          · exact .inl ((consumeArg_weak hcons_orig).dom hqn)
                          · exact .inr (hzb_in2 hqzb),
                        fun z iz nz ez ps hzS hiz him => by
                          by_cases ezy : z = y
                          · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hiz
                            cases hmo : Mode.obj? (ny1 - 1) none with
                            | none => rw [hmo] at hiz; cases hiz
                            | some m' =>
                              rw [hmo, Option.map_some, Option.some.injEq] at hiz; subst hiz
                              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases him
                          · exact hd_.in_no_back z iz nz ez ps hzS (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him,
                        cantRebackP_consume hd_.cant_reback hcons_orig,
                        by simpa [Γ_out₂, RcCtx.set, Ne.symm eyp] using hd_.out_p_none,
                        ⟨ip, ep, hpin2, hpm⟩,
                        fun w hwS => by
                          have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                          simp only [Γ_out₂, RcCtx.set, hwy, ↓reduceIte]; exact hd_.off_S w hwS,
                        fun z hzS hzp => ?_⟩⟩
                    by_cases ezy : z = y
                    · subst ezy; left; simp only [Γ_out₂, RcCtx.set, ↓reduceIte]
                      cases hmo : Mode.obj? (ny1 - 1) none with
                      | none => simp [DropPt]
                      | some m' =>
                        have hm' : m' = .obj (ny1 - 1) false none := by
                          simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                        subst hm'; simp only [Option.map_some]
                        exact dropPt_obj_same htyy hcty (fun h => by cases h)
                    · simp only [Γ_out₂, RcCtx.set, ezy, ↓reduceIte]
                      rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                      · exact .inl h
                      · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
                      · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)
                  · cases hcons
        · -- `Γ_out y = none ∧ ZeroBackedBy Γ_in p S y`: impossible since `consumeArg` succeeded on `y`!
          obtain ⟨iy1, ey1, psy1, hy1, hym1⟩ := zeroBackedBy_mode_of_ne hyzb eyp
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy1] at hcons
          rcases iy1 with ⟨m1, _, _⟩; simp only at hym1; subst hym1; simp at hcons
        · -- Disjunct 3 on `y`: `Γ_out y = some ⟨.obj ny ey none, ...⟩`, `Γ_in y = some ⟨.obj ny ey1 (some psy1), ...⟩`
          have hby_none : by_ = none := by
            cases by_ with | none => rfl | some ps => exact absurd hym0 (hd_.in_no_back y iy0 ny ey ps hyS hy0)
          subst hby_none
          have hcons_orig : Γ_in.consumeArg (.fvar y) = some Γ_in₂ := hcons
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy1] at hcons
          rcases iy1 with ⟨m1, ty1, c1⟩; simp only at hym1 htyy hcty; subst hym1
          simp only at hcons; split at hcons
          · rename_i hny1
            cases hcons
            let Γ_out₂ := Γ_out.set y ((Mode.obj? (ny - 1) none).map ({ mode := ·, ty := iy0.ty, ctor? := iy0.ctor? }))
            have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
              rcases iy0 with ⟨m0, ty0, c0⟩; simp only at hym0; subst hym0
              simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0, hny1, Γ_out₂]
            have hwf_out2 : Γ_out₂.WF := by
              intro w iw nw ew ps hw hwm q hq
              have hwy : w ≠ y := by
                intro e; subst e; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hw
                cases hmo : Mode.obj? (ny - 1) none with
                | none => rw [hmo] at hw; cases hw
                | some m' =>
                  rw [hmo, Option.map_some, Option.some.injEq] at hw; subst hw
                  simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hwm
              simp only [Γ_out₂, RcCtx.set, hwy, ↓reduceIte] at hw
              have hqy : q ≠ y := by
                intro e; subst e
                by_cases hwS : w ∈ S
                · exact hd_.in_no_back w iw nw ew ps hwS hw hwm
                · exact absurd hyS (hd_.out_back w iw nw ew ps hwS hw hwm q hq)
              obtain ⟨jq, hjq, hjql, hjqig⟩ := hd_.wf_out w iw nw ew ps hw hwm q hq
              exact ⟨jq, by simp [Γ_out₂, RcCtx.set, hqy, hjq], hjql, hjqig⟩
            refine ⟨Γ_out, Γ_out₂, .refl _, hd_.wf_out, hcons_out, hwf_out2, rfl,
              fun ⟨iy, hiy, hobj⟩ => by
                rw [hy1, Option.some.injEq] at hiy; subst hiy
                exact ⟨iy0, hy0, by simpa [VarInfo.IsObj, htyy] using hobj⟩,
              .inr ⟨hwf_out2, disj_of_consumeArg hd_.disj_out hcons_out, hd_.mem_p, hd_.noTok,
                hd_.out_fld,
                fun w iw nw ew ps hwS hiw him q hq => by
                  have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                  exact hd_.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him q hq,
                fun z q j hzS hzp hf => by
                  obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                  refine ⟨hqS, fun hqp => ?_⟩
                  rcases hqdead hqp with hqn | hqzb
                  · exact .inl ((consumeArg_weak hcons_orig).dom hqn)
                  · exact .inr (hzb_in2 hqzb),
                fun z iz nz ez ps hzS hiz him => by
                  by_cases ezy : z = y
                  · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte] at hiz
                    cases hmo : Mode.obj? (ny - 1) none with
                    | none => rw [hmo] at hiz; cases hiz
                    | some m' =>
                      rw [hmo, Option.map_some, Option.some.injEq] at hiz; subst hiz
                      simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases him
                  · exact hd_.in_no_back z iz nz ez ps hzS (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him,
                cantRebackP_consume hd_.cant_reback hcons_orig,
                by simpa [Γ_out₂, RcCtx.set, Ne.symm eyp] using hd_.out_p_none,
                ⟨ip, ep, hpin2, hpm⟩,
                fun w hwS => by
                  have hwy : w ≠ y := fun e => by subst e; exact hwS hyS
                  simp only [Γ_out₂, RcCtx.set, hwy, ↓reduceIte]; exact hd_.off_S w hwS,
                fun z hzS hzp => ?_⟩⟩
            by_cases ezy : z = y
            · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte]
              have hmo1 : Mode.obj? (ny - 1) (some psy1) = some (.obj (ny - 1) false (some psy1)) := by
                simp [obj?_eq]
              rw [hmo1]; simp only [Option.map_some]
              by_cases h1 : ny - 1 = 0
              · rw [h1]; simp only [obj?_eq, and_self, ↓reduceIte, Option.map_none]
                refine .inr (.inl ⟨trivial, @ZeroBackedBy.step _ _ _ _
                  { mode := .obj 0 false (some psy1), ty := ty1, ctor? := c1 } _ _ _ hzS
                  (by simp [RcCtx.set]) rfl hr ?_⟩)
                have hzr2 := hzb_in2 hzr
                rw [hmo1] at hzr2; simp only [Option.map_some, h1] at hzr2; exact hzr2
              · have hmo0 : Mode.obj? (ny - 1) none = some (.obj (ny - 1) false none) := by
                  simp [obj?_eq, h1]
                rw [hmo0]; simp only [Option.map_some]
                exact .inr (.inr ⟨⟨.obj (ny - 1) false none, iy0.ty, iy0.ctor?⟩, ny - 1, false, none,
                  ⟨.obj (ny - 1) false (some psy1), ty1, c1⟩, false, psy1,
                  rfl, rfl, rfl, htyy, hcty, (fun h => by cases h), rfl, r, hr,
                  by simpa [hmo1] using hzb_in2 hzr⟩)
            · simp only [Γ_out₂, RcCtx.set, ezy, ↓reduceIte]
              rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
              · exact .inl h
              · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
              · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)
          · cases hcons
  · -- Case 2: `y ∉ S` (so `y ≠ p`)
    have hdy : DropPt (Γ_out y) (Γ_in y) := by
      rcases hs with ha | hd_
      · exact ha.off_p y hyp
      · exact hd_.off_S y hyS
    cases hy0 : Γ_out y with
    | none =>
      rw [hy0] at hdy
      cases h1y : Γ_in y with
      | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
      | some _ => rw [h1y] at hdy; exact hdy.elim
    | some iy0 =>
      rw [hy0] at hdy; rcases iy0 with ⟨my0, tyy, cy⟩
      cases my0 with
      | token =>
        cases h1y : Γ_in y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
        | some iy1 =>
          rw [h1y] at hdy; obtain ⟨-, -, hmd⟩ := hdy
          rcases iy1 with ⟨m1, _, _⟩; cases m1 with
          | token => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
          | _ => exact hmd.elim
      | nonref =>
        have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
          simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0]
        have hdy2 : DropPt (Γ_out y) (Γ_in₂ y) := by
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
          cases h1y : Γ_in y with
          | none => rw [h1y] at hcons; cases hcons
          | some iy1 =>
            rw [h1y] at hcons hdy; rcases iy1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref | persistent => cases hcons; rw [hy0, h1y]; exact hdy
            | token => cases hcons
            | obj n1 e1 b1 =>
              simp only at hcons; split at hcons
              · cases hcons; rw [hy0]; simp only [RcCtx.set, ↓reduceIte]
                cases hmo : Mode.obj? (n1 - 1) b1 with
                | none => simp [DropPt]
                | some m' =>
                  have hm' : m' = .obj (n1 - 1) false b1 := by
                    simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                  subst hm'; simp only [Option.map_some]
                  exact dropPt_nonref_obj hdy.1 hdy.2.1 hdy.2.2.1 (fun hbn => by
                    simp only [obj?_eq, hbn, and_true] at hmo; split at hmo <;> cases hmo; omega)
              · cases hcons
        have harg : Γ_in.ArgObj (.fvar y) → Γ_out.ArgObj (.fvar y) := fun ⟨iy, hiy, hobj⟩ => by
          rw [hiy] at hdy; exact ⟨_, hy0, by simpa [VarInfo.IsObj, hdy.1] using hobj⟩
        rcases hs with ha | hd_
        · exact ⟨Γ_out, Γ_out, .refl _, ha.wf_out, hcons_out, ha.wf_out, by rw [hy0], harg, .inl ⟨ha.wf_out, ha.disj_out, ha.chain,
            by rw [consumeArg_ne hcons (Ne.symm hyp)]; exact ha.at_p,
            fun z hzp => by
              by_cases ezy : z = y
              · subst ezy; exact hdy2
              · rw [consumeArg_ne hcons ezy]; exact ha.off_p z hzp⟩⟩
        · have hzb_in2 : ∀ {w}, ZeroBackedBy Γ_in p S w → ZeroBackedBy Γ_in₂ p S w :=
            zeroBackedBy_consume_ne hcons
          obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
          exact ⟨Γ_out, Γ_out, .refl _, hd_.wf_out, hcons_out, hd_.wf_out, by rw [hy0], harg, .inr ⟨hd_.wf_out, hd_.disj_out,
            hd_.mem_p, hd_.noTok, hd_.out_fld, hd_.out_back,
            fun z q j hzS hzp hf => by
              obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
              refine ⟨hqS, fun hqp => ?_⟩
              rcases hqdead hqp with hqn | hqzb
              · exact .inl ((consumeArg_weak hcons).dom hqn)
              · exact .inr (hzb_in2 hqzb),
            hd_.in_no_back, cantRebackP_consume hd_.cant_reback hcons, hd_.out_p_none,
            ⟨ip, ep, by rw [consumeArg_ne hcons (Ne.symm hyp)]; exact hpin, hpm⟩,
            fun w hwS => by
              by_cases ewy : w = y
              · subst ewy; exact hdy2
              · rw [consumeArg_ne hcons ewy]; exact hd_.off_S w hwS,
            fun z hzS hzp => by
              have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
              rw [consumeArg_ne hcons hzy]
              rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
              · exact .inl h
              · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
              · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)⟩⟩
      | persistent =>
        cases h1y : Γ_in y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
        | some iy1 =>
          rw [h1y] at hdy; rcases iy1 with ⟨m1, ty1, c1⟩
          cases m1 with
          | persistent =>
            have h2eq : Γ_in₂ = Γ_in := by
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y, Option.some.injEq] at hcons
              exact hcons.symm
            subst h2eq
            have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
            exact ⟨Γ_out, Γ_out, .refl _, hwf0, by simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0],
              hwf0, by rw [hy0],
              fun ⟨iy, hiy, hobj⟩ => by
                rw [h1y, Option.some.injEq] at hiy; subst hiy
                exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from hdy.1] using hobj⟩,
              hs⟩
          | _ => exact hdy.2.2.elim
      | obj ny ey by_ =>
        cases h1y : Γ_in y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
        | some iy1 =>
          rw [h1y] at hdy; obtain ⟨htyy, hcty, hmdy⟩ := hdy
          rcases iy1 with ⟨m1, ty1, c1⟩
          cases m1 with
          | nonref | persistent | token => exact hmdy.elim
          | obj ny1 ey1 by1 =>
            obtain ⟨rfl, -, hby⟩ := hmdy
            have hny1 : 1 ≤ ny1 := by
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y] at hcons
              split at hcons
              · assumption
              · cases hcons
            have h2in_eq : Γ_in₂ = Γ_in.set y ((Mode.obj? (ny1 - 1) by1).map ({ mode := ·, ty := ty1, ctor? := c1 })) := by
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1y, hny1, ↓reduceIte, Option.some.injEq] at hcons
              exact hcons.symm
            cases hy2_in : Γ_in₂ y with
            | some iy2 =>
              -- Subcase 1a: `y` survives in `Γ_in₂` (hence survives in `Γ_out` too!)
              have hmo1 : ∃ m1', Mode.obj? (ny1 - 1) by1 = some m1' := by
                rw [h2in_eq] at hy2_in; simp only [RcCtx.set, ↓reduceIte] at hy2_in
                cases h : Mode.obj? (ny1 - 1) by1 with
                | none => rw [h] at hy2_in; cases hy2_in
                | some m1' => exact ⟨m1', rfl⟩
              obtain ⟨m1', hm1'⟩ := hmo1
              have hmo0 : Mode.obj? (ny1 - 1) by_ = some (.obj (ny1 - 1) false by_) := by
                simp only [obj?_eq] at hm1' ⊢
                split at hm1'
                · cases hm1'
                · rename_i hnot
                  have hnot0 : ¬ (ny1 - 1 = 0 ∧ by_ = none) := by
                    rintro ⟨h0, hbn⟩; apply hnot; refine ⟨h0, ?_⟩
                    rcases hby with h | ⟨-, h⟩
                    · rw [hbn] at h; exact h
                    · exact h
                  simp [hnot0]
              let Γ_out₂ := Γ_out.set y (some ⟨.obj (ny1 - 1) false by_, tyy, cy⟩)
              have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
                simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0, hny1, hmo0, Γ_out₂]
              have hwf_out0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
              have hwf_out2 : Γ_out₂.WF :=
                wf_set_same_live hwf_out0 hy0 trivial rfl fun _ _ ps h r hr => by
                  cases h
                  obtain ⟨jr, hjr, hjrl, hjrig⟩ := hwf_out0 y _ ny1 ey ps hy0 rfl r hr
                  by_cases ery : r = y
                  · subst ery; rw [hy0, Option.some.injEq] at hjr; subst hjr
                    exact ⟨⟨.obj (ny1 - 1) false (some ps), tyy, cy⟩, by simp [RcCtx.set], trivial, hjrig⟩
                  · exact ⟨jr, by simp [RcCtx.set, ery, hjr], hjrl, hjrig⟩
              have hdy2 : DropPt (Γ_out₂ y) (Γ_in₂ y) := by
                rw [h2in_eq]; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, hm1', Option.map_some]
                have hm1_eq : m1' = .obj (ny1 - 1) false by1 := by
                  simp only [obj?_eq] at hm1'; split at hm1' <;> cases hm1'; rfl
                subst hm1_eq
                rcases hby with rfl | ⟨_, rfl⟩
                · exact dropPt_obj_same htyy hcty (fun h => by cases h)
                · have hpos' : 0 < ny1 - 1 := by
                    simp only [obj?_eq, and_true] at hm1'; split at hm1' <;> cases hm1'; omega
                  exact dropPt_obj_unback htyy hcty (fun h => by cases h) hpos'
              have harg : Γ_in.ArgObj (.fvar y) → Γ_out.ArgObj (.fvar y) := fun ⟨iy, hiy, hobj⟩ => by
                rw [h1y, Option.some.injEq] at hiy; subst hiy
                exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩
              refine ⟨Γ_out, Γ_out₂, .refl _, hwf_out0, hcons_out, hwf_out2, by rw [hy0], harg, ?_⟩
              rcases hs with ha | hd_
              · left
                have hzb_out2 : ∀ {w}, ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ_out₂ p S w :=
                  zeroBackedBy_set_outside hyS
                refine ⟨hwf_out2, disj_of_set_some ha.disj_out (ha.disj_out y (by simp [hy0])), ?_,
                  by simp only [Γ_out₂, h2in_eq, RcCtx.set, Ne.symm hyp, ↓reduceIte]; exact ha.at_p,
                  fun z hzp => by
                    by_cases ezy : z = y
                    · subst ezy; exact hdy2
                    · simp only [Γ_out₂, h2in_eq, RcCtx.set, ezy, ↓reduceIte]; exact ha.off_p z hzp⟩
                refine ⟨ha.chain.mem_p, ha.chain.noTok,
                  fun q j hf => by
                    obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                    refine ⟨hqS, fun iq hiq => ?_,
                      fun ip n e ps hip him => hqps ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hip) him⟩
                    by_cases eqy : q = y
                    · subst eqy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiq; subst hiq; intro h; cases h
                    · exact hqnr iq (by simpa [Γ_out₂, RcCtx.set, eqy] using hiq),
                  fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hip) him,
                  fun z q j hzS hzp hf => by
                    obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                    have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
                    exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him,
                      fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₂, RcCtx.set, hqy] using hn))
                        (fun hz' => .inr (hzb_out2 hz'))⟩,
                  fun z iz nz ez ps hzS hzp hiz him => by
                    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                    obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him
                    exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb_out2 (hq q hqm).2⟩⟩,
                  ha.chain.out_fld,
                  fun w iw nw ew ps hwS hiw him q hq => by
                    by_cases ewy : w = y
                    · subst ewy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                      simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                      exact ha.chain.out_back w _ ny1 ey ps hwS hy0 rfl q hq
                    · exact ha.chain.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, ewy] using hiw) him q hq,
                  fun z iz e b hzS hiz him => by
                    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                    exact hzb_out2 (ha.chain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him)⟩
              · right
                have hzb_in2 : ∀ {w}, ZeroBackedBy Γ_in p S w → ZeroBackedBy Γ_in₂ p S w :=
                  zeroBackedBy_consume_ne hcons
                obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
                refine ⟨hwf_out2, disj_of_set_some hd_.disj_out (hd_.disj_out y (by simp [hy0])),
                  hd_.mem_p, hd_.noTok, hd_.out_fld,
                  fun w iw nw ew ps hwS hiw him q hq => by
                    by_cases ewy : w = y
                    · subst ewy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                      simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                      exact hd_.out_back w _ ny1 ey ps hwS hy0 rfl q hq
                    · exact hd_.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, ewy] using hiw) him q hq,
                  fun z q j hzS hzp hf => by
                    obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                    refine ⟨hqS, fun hqp => ?_⟩
                    rcases hqdead hqp with hqn | hqzb
                    · exact .inl ((consumeArg_weak hcons).dom hqn)
                    · exact .inr (hzb_in2 hqzb),
                  fun z iz nz ez ps hzS hiz => by
                    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                    exact hd_.in_no_back z iz nz ez ps hzS (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz),
                  cantRebackP_consume hd_.cant_reback hcons,
                  by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hd_.out_p_none,
                  ⟨ip, ep, by rw [consumeArg_ne hcons (Ne.symm hyp)]; exact hpin, hpm⟩,
                  fun w hwS => by
                    by_cases ewy : w = y
                    · subst ewy; exact hdy2
                    · simp only [Γ_out₂, h2in_eq, RcCtx.set, ewy, ↓reduceIte]; exact hd_.off_S w hwS,
                  fun z hzS hzp => by
                    have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                    simp only [Γ_out₂, RcCtx.set, hzy, ↓reduceIte]
                    rw [consumeArg_ne hcons hzy]
                    rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                    · exact .inl h
                    · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
                    · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)⟩
            | none =>
              -- Subcase 1b: `Γ_in₂ y = none` (`ny1 = 1`, `by1 = none`, `y` DIED!)
              have hny_eq : ny1 = 1 ∧ by1 = none := by
                rw [h2in_eq] at hy2_in; simp only [RcCtx.set, ↓reduceIte] at hy2_in
                cases hmo : Mode.obj? (ny1 - 1) by1 with
                | some _ => rw [hmo] at hy2_in; cases hy2_in
                | none =>
                  simp only [obj?_eq] at hmo; split at hmo
                  · rename_i h; exact ⟨by omega, h.2⟩
                  · cases hmo
              obtain ⟨rfl, rfl⟩ := hny_eq
              rcases hs with ha | hd_
              · -- Check if `Γ_out p` loses a backing parent in `Γ_in₂`!
                by_cases hp_loses : ∃ ip0 np0 ep0 ps, Γ_out p = some ip0 ∧ ip0.mode = .obj np0 ep0 (some ps) ∧
                    ∃ q ∈ ps, Γ_in₂ q = none
                · obtain ⟨ip0, np0, ep0, ps, hp0, hpm0, q0, hq0, hq0_dead⟩ := hp_loses
                  cases np0 with
                  | zero =>
                    -- `p` has 0 refs and lost its parent → `cancelAlive_to_dead_offS`!
                    have hp_dead_in : ∃ ip e, Γ_in p = some ip ∧ ip.mode = .obj 1 e none := by
                      have hat := ha.at_p; rw [hp0] at hat
                      rcases ip0 with ⟨mp0, typ0, cp0⟩; simp only at hpm0; subst hpm0
                      cases h1p : Γ_in p with
                      | none => rw [h1p] at hat; exact hat.elim
                      | some ip1 =>
                        rw [h1p] at hat; rcases ip1 with ⟨mp1, typ1, cp1⟩
                        cases mp1 with
                        | nonref | persistent | token => exact hat.elim
                        | obj n1 e1 b1 =>
                          obtain ⟨-, -, rfl, -, hb1⟩ := hat
                          rcases hb1 with rfl | rfl
                          · have h2p : Γ_in₂ p = some ⟨.obj 1 e1 (some ps), typ1, cp1⟩ := by
                              rw [consumeArg_ne hcons (Ne.symm hyp)]; exact h1p
                            obtain ⟨jq, hjq, -, -⟩ := hwf_in₂ p _ 1 e1 ps h2p rfl q0 hq0
                            rw [hq0_dead] at hjq; cases hjq
                          · exact ⟨_, e1, rfl, rfl⟩
                    have hcr : CantRebackP Γ_in₂ X p := by
                      intro q j hf
                      obtain ⟨hqS, -, hqps⟩ := ha.chain.p_fld q j hf
                      have hps_eq : ps = [q] := hqps ip0 0 ep0 ps hp0 hpm0
                      subst hps_eq
                      simp only [List.mem_singleton] at hq0; subst hq0
                      obtain ⟨jq, hjq, -, -⟩ := ha.wf_out p ip0 0 ep0 [q0] hp0 hpm0 q0 List.mem_cons_self
                      exact ⟨ha.disj_out q0 (by simp [hjq]), by rw [hq0_dead]; trivial⟩
                    obtain ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, htyc, harg_pre, hdead⟩ :=
                      cancelAlive_to_dead_offS hyS hcons hwf_in₂ hy2_in ha hp_dead_in ⟨ip0, ep0, some ps, hp0, hpm0⟩
                        hcr tyy cy ey by_ hy0
                    exact ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, htyc.trans (by rw [hy0]),
                      fun harg => harg_pre (by
                        obtain ⟨iy, hiy, hobj⟩ := harg; rw [h1y, Option.some.injEq] at hiy; subst hiy
                        exact ⟨_, hy0, by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩),
                      .inr hdead⟩
                  | succ np' =>
                    -- `p` has `np' + 1 > 0` refs: unback `p` to `none`, sync non-`S` with `Γ_in₂`, stay in `CancelAlive`!
                    let Γ_out_pre : RcCtx := fun w =>
                      if w = y then some ⟨.obj 1 false none, tyy, cy⟩
                      else if w = p then some { ip0 with mode := .obj (np' + 1) ep0 none }
                      else if w ∈ S then Γ_out w
                      else match Γ_out w with
                        | some ⟨.nonref, tyw, cw⟩ => some ⟨.nonref, tyw, cw⟩
                        | _ => Γ_in₂ w
                    let Γ_out₂ : RcCtx := Γ_out_pre.set y none
                    have hcons_out : Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ := by
                      simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_out_pre, Γ_out₂, obj?_eq]
                    have hdt_pre : Γ_out.DropsTo Γ_out_pre := by
                      intro w; show DropPt _ _
                      by_cases ewy : w = y
                      · subst ewy; rw [hy0]; simp only [Γ_out_pre, ↓reduceIte]
                        cases by_ with
                        | none => exact dropPt_obj_same rfl (.inr rfl) (fun h => by cases h)
                        | some _ => exact dropPt_obj_unback rfl (.inr rfl) (fun h => by cases h) (by omega)
                      · by_cases ewp : w = p
                        · subst ewp; rw [hp0]; simp only [Γ_out_pre, ewy, ↓reduceIte]
                          rcases ip0 with ⟨m, ty, c⟩; simp only at hpm0; subst hpm0
                          exact dropPt_obj_unback rfl (.inr rfl) id (by omega)
                        · by_cases hwS : w ∈ S
                          · simp only [Γ_out_pre, ewy, ewp, hwS, ↓reduceIte]; exact dropPt_refl _
                          · simp only [Γ_out_pre, ewy, ewp, hwS, ↓reduceIte]
                            have hdw := ha.off_p w ewp; rw [← consumeArg_ne hcons ewy] at hdw
                            cases hw0 : Γ_out w with
                            | none => rw [hw0] at hdw; exact hdw
                            | some iw => rcases iw with ⟨mw, tyw, cw⟩; cases mw with
                              | nonref => exact dropPt_refl _
                              | _ => rw [hw0] at hdw; exact hdw
                    have hwf_of : ∀ (Γ_ : RcCtx),
                        (∀ w, w ≠ y → Γ_ w = Γ_out_pre w) →
                        (Γ_ y = none ∨ Γ_ y = some ⟨.obj 1 false none, tyy, cy⟩) → Γ_.WF := by
                      intro Γ_ heq hy_case w iw nw ew ps' hw hwm q hq
                      by_cases ewy : w = y
                      · rw [ewy] at hw
                        cases hy_case with
                        | inl hn => rw [hn] at hw; cases hw
                        | inr hs' => rw [hs'] at hw; cases hw; cases hwm
                      · rw [heq w ewy] at hw
                        by_cases ewp : w = p
                        · subst ewp; simp only [Γ_out_pre, ewy, ↓reduceIte, Option.some.injEq] at hw; rw [← hw] at hwm; cases hwm
                        · by_cases hwS : w ∈ S
                          · simp only [Γ_out_pre, ewy, ewp, hwS, ↓reduceIte] at hw
                            obtain ⟨-, hqS_fn⟩ := ha.chain.in_back w iw nw ew ps' hwS ewp hw hwm
                            have hqS : q ∈ S := (hqS_fn q hq).1
                            have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
                            obtain ⟨jq, hjq, hjql, hjqig⟩ := ha.wf_out w iw nw ew ps' hw hwm q hq
                            by_cases eqp : q = p
                            · subst eqp; rw [hp0, Option.some.injEq] at hjq; subst hjq
                              exact ⟨{ ip0 with mode := .obj (np' + 1) ep0 none },
                                by rw [heq q hqy]; simp [Γ_out_pre, hqy], trivial, hjqig⟩
                            · exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, eqp, hqS, hjq], hjql, hjqig⟩
                          · simp only [Γ_out_pre, ewy, ewp, hwS, ↓reduceIte] at hw
                            cases hw0 : Γ_out w with
                            | none =>
                              rw [hw0] at hw; simp only at hw
                              have hdw := ha.off_p w ewp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw; exact hdw.elim
                            | some iw0 =>
                              rw [hw0] at hw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                              cases mw0 with
                              | nonref => cases hw; cases hwm
                              | persistent | token =>
                                simp only at hw
                                have hdw := ha.off_p w ewp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                                obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd; exact hmd.elim
                              | obj nw0 ew0 bw0 =>
                                simp only at hw
                                obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_in₂ w iw nw ew ps' hw hwm q hq
                                have hqy : q ≠ y := fun e => by subst e; rw [hy2_in] at hjq; cases hjq
                                have hqS : q ∉ S := by
                                  have hdw := ha.off_p w ewp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                                  obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd
                                  obtain ⟨rfl, -, hbw⟩ := hmd
                                  rcases hbw with hbw_eq | ⟨-, hnone⟩
                                  · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                                  · cases hnone
                                have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                                cases hq0' : Γ_out q with
                                | none => exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqp, hqS, hq0', hjq], hjql, hjqig⟩
                                | some iq0' =>
                                  rcases iq0' with ⟨mq0', tyq0', cq0'⟩
                                  cases mq0' with
                                  | nonref =>
                                    have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hjq] at hdq
                                    exact ⟨⟨.nonref, tyq0', cq0'⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqp, hqS, hq0'], trivial, hdq.1 ▸ hjqig⟩
                                  | obj _ _ _ | persistent | token =>
                                    exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqp, hqS, hq0', hjq], hjql, hjqig⟩
                    have hwf_pre : Γ_out_pre.WF := hwf_of Γ_out_pre (fun _ _ => rfl) (.inr (by simp [Γ_out_pre]))
                    have hwf_2 : Γ_out₂.WF := hwf_of Γ_out₂ (fun w hw => by simp [Γ_out₂, RcCtx.set, hw]) (.inl (by simp [Γ_out₂]))
                    have hzb_2 : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out₂ p S z := by
                      intro z hzb; induction hzb with
                      | self => exact .self
                      | @step x ix ex ps' r hxS hx hxm hr _ ih =>
                        by_cases exp : x = p
                        · subst exp; exact .self
                        · have hxy : x ≠ y := fun e => by subst e; exact hyS hxS
                          exact .step hxS (by simp [Γ_out₂, Γ_out_pre, RcCtx.set, hxy, exp, hxS, hx]) hxm hr ih
                    refine ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, by simp [Γ_out_pre],
                      fun ⟨iy, hiy, hobj⟩ => by
                        rw [h1y, Option.some.injEq] at hiy; subst hiy
                        exact ⟨⟨.obj 1 false none, tyy, cy⟩, by simp [Γ_out_pre], by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩,
                      .inl ⟨hwf_2, ?_, ?_, ?_, ?_⟩⟩
                    · intro w hw
                      by_cases ewy : w = y
                      · subst ewy; simp [Γ_out₂] at hw
                      · exact ha.disj_out w (by
                          cases h0 : Γ_out w with
                          | some _ => rfl
                          | none =>
                            have h1' := hdt_pre.weak.dom h0
                            simp only [Γ_out₂, RcCtx.set, ewy, ↓reduceIte, h1'] at hw; cases hw)
                    · refine ⟨ha.chain.mem_p, ha.chain.noTok,
                        (fun q j hf => by
                          obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                          have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                          refine ⟨hqS, fun iq hiq => ?_, fun ip n e ps' hip him => by
                            simp only [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ↓reduceIte, Option.some.injEq] at hip
                            rw [← hip] at him; cases him⟩
                          have hqy : q ≠ y := fun e => by subst e; simp [Γ_out₂] at hiq
                          simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hqy, hqp, hqS, ↓reduceIte] at hiq
                          cases hq0' : Γ_out q with
                          | none =>
                            rw [hq0'] at hiq; simp only at hiq
                            have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hiq] at hdq; exact hdq.elim
                          | some iq0' =>
                            rw [hq0'] at hiq
                            rcases iq0' with ⟨mq0', tyq0', cq0'⟩
                            cases mq0' with
                            | nonref => exact absurd rfl (hqnr _ hq0')
                            | obj _ _ _ | persistent | token =>
                              simp only at hiq
                              have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hiq] at hdq
                              obtain ⟨-, -, hmdq⟩ := hdq
                              intro hmn; rw [hmn] at hmdq; exact hmdq.elim),
                        (fun ip n e ps' hip him => by
                          simp only [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ↓reduceIte, Option.some.injEq] at hip
                          rw [← hip] at him; cases him),
                        fun z q j hzS hzp hf => by
                          obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                          have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                          have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
                          exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by
                            simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzp, hzS] using hiz) him,
                            fun hqp => (hqzb hqp).elim
                              (fun hn => .inl (by simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hqy, hqp, hqS] using hn))
                              (fun hz' => .inr (hzb_2 hz'))⟩,
                        fun z iz nz ez ps' hzS hzp hiz him => by
                          have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                          obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps' hzS hzp (by
                            simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzp, hzS] using hiz) him
                          exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb_2 (hq q hqm).2⟩⟩,
                        ha.chain.out_fld,
                        (fun w iw nw ew ps' hwS hiw him q hq => by
                          have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hiw
                          have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                          simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hwy, hwp, hwS, ↓reduceIte] at hiw
                          cases hw0 : Γ_out w with
                          | none =>
                            rw [hw0] at hiw; simp only at hiw
                            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw; exact hdw.elim
                          | some iw0 =>
                            rw [hw0] at hiw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                            cases mw0 with
                            | nonref => cases hiw; cases him
                            | persistent | token =>
                              simp only at hiw
                              have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                              obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; exact hmd.elim
                            | obj nw0 ew0 bw0 =>
                              simp only at hiw
                              have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                              obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; obtain ⟨rfl, -, hbw⟩ := hmd
                              rcases hbw with hbw_eq | ⟨-, hnone⟩
                              · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                              · cases hnone),
                        fun z iz e b hzS hiz him => by
                          by_cases ezp : z = p
                          · subst ezp; exact .self
                          · have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                            exact hzb_2 (ha.chain.zero_in z iz e b hzS (by
                              simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, ezp, hzS] using hiz) him)⟩
                    · -- `CancelAtAlive (Γ_out₂ p) (Γ_in₂ p)`: since `Γ_in₂ q0 = none` and `hwf_in₂`, `Γ_in₂ p` MUST have `b' = none`!
                      have hat := ha.at_p; rw [hp0] at hat
                      rw [consumeArg_ne hcons (Ne.symm hyp)]
                      rcases ip0 with ⟨mp0, typ0, cp0⟩; simp only at hpm0; subst hpm0
                      cases h1p : Γ_in p with
                      | none => rw [h1p] at hat; exact hat.elim
                      | some ip1 =>
                        rw [h1p] at hat; rcases ip1 with ⟨mp1, typ1, cp1⟩
                        cases mp1 with
                        | nonref | persistent | token => exact hat.elim
                        | obj n1 e1 b1 =>
                          obtain ⟨htyp, hctp, rfl, hep0, hb1⟩ := hat
                          have hb1_none : b1 = none := by
                            rcases hb1 with rfl | rfl
                            · have h2p : Γ_in₂ p = some ⟨.obj (np' + 1 + 1) e1 (some ps), typ1, cp1⟩ := by
                                rw [consumeArg_ne hcons (Ne.symm hyp)]; exact h1p
                              obtain ⟨jq, hjq, -, -⟩ := hwf_in₂ p _ (np' + 1 + 1) e1 ps h2p rfl q0 hq0
                              rw [hq0_dead] at hjq; cases hjq
                            · rfl
                          subst hb1_none
                          simp only [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ↓reduceIte, CancelAtAlive]
                          exact ⟨htyp, hctp, trivial, hep0, Or.inr trivial⟩
                    · intro w hwp
                      by_cases ewy : w = y
                      · subst ewy; simp [Γ_out₂, hy2_in, DropPt]
                      · by_cases hwS : w ∈ S
                        · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ewy, hwp, hwS, ↓reduceIte]
                          rw [consumeArg_ne hcons ewy]; exact ha.off_p w hwp
                        · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ewy, hwp, hwS, ↓reduceIte]
                          cases hw0 : Γ_out w with
                          | none => exact dropPt_refl _
                          | some iw0 =>
                            rcases iw0 with ⟨mw0, _, _⟩
                            cases mw0 with
                            | nonref =>
                              have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy] at hdw; exact hdw
                            | _ => exact dropPt_refl _
                · -- `¬ hp_loses`: `Γ_out p` keeps all its backing parents alive in `Γ_in₂`! Sync non-`S` with `Γ_in₂`, keep ALL of `S`!
                  let Γ_out_pre : RcCtx := fun w =>
                    if w = y then some ⟨.obj 1 false none, tyy, cy⟩
                    else if w ∈ S then Γ_out w
                    else match Γ_out w with
                      | some ⟨.nonref, tyw, cw⟩ => some ⟨.nonref, tyw, cw⟩
                      | _ => Γ_in₂ w
                  let Γ_out₂ : RcCtx := Γ_out_pre.set y none
                  have hcons_out : Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ := by
                    simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_out_pre, Γ_out₂, obj?_eq]
                  have hdt_pre : Γ_out.DropsTo Γ_out_pre := by
                    intro w; show DropPt _ _
                    by_cases ewy : w = y
                    · subst ewy; rw [hy0]; simp only [Γ_out_pre, ↓reduceIte]
                      cases by_ with
                      | none => exact dropPt_obj_same rfl (.inr rfl) (fun h => by cases h)
                      | some _ => exact dropPt_obj_unback rfl (.inr rfl) (fun h => by cases h) (by omega)
                    · by_cases hwS : w ∈ S
                      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte]; exact dropPt_refl _
                      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte]
                        have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                        have hdw := ha.off_p w hwp; rw [← consumeArg_ne hcons ewy] at hdw
                        cases hw0 : Γ_out w with
                        | none => rw [hw0] at hdw; exact hdw
                        | some iw => rcases iw with ⟨mw, tyw, cw⟩; cases mw with
                          | nonref => exact dropPt_refl _
                          | _ => rw [hw0] at hdw; exact hdw
                  have hwf_of : ∀ (Γ_ : RcCtx),
                      (∀ w, w ≠ y → Γ_ w = Γ_out_pre w) →
                      (Γ_ y = none ∨ Γ_ y = some ⟨.obj 1 false none, tyy, cy⟩) → Γ_.WF := by
                    intro Γ_ heq hy_case w iw nw ew ps' hw hwm q hq
                    by_cases ewy : w = y
                    · rw [ewy] at hw
                      cases hy_case with
                      | inl hn => rw [hn] at hw; cases hw
                      | inr hs' => rw [hs'] at hw; cases hw; cases hwm
                    · rw [heq w ewy] at hw
                      by_cases hwS : w ∈ S
                      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
                        by_cases ewp : w = p
                        · subst ewp
                          have hq_alive : Γ_in₂ q ≠ none := fun hqn =>
                            hp_loses ⟨iw, nw, ew, ps', hw, hwm, q, hq, hqn⟩
                          have hqy : q ≠ y := fun e => by subst e; exact hq_alive hy2_in
                          obtain ⟨jq, hjq, hjql, hjqig⟩ := ha.wf_out w iw nw ew ps' hw hwm q hq
                          by_cases hqS : q ∈ S
                          · exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hjq], hjql, hjqig⟩
                          · cases h2q : Γ_in₂ q with
                            | none => exact absurd h2q hq_alive
                            | some jq2 =>
                              have hqp : q ≠ w := fun e => by subst e; exact hqS ha.chain.mem_p
                              have hdq := ha.off_p q hqp; rw [hjq, ← consumeArg_ne hcons hqy, h2q] at hdq
                              rcases jq with ⟨mq, tyq, cq⟩
                              cases mq with
                              | nonref =>
                                exact ⟨⟨.nonref, tyq, cq⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hjq], trivial, hjqig⟩
                              | token => exact hjql.elim
                              | persistent =>
                                rcases jq2 with ⟨m2, ty2, c2⟩
                                cases m2 with
                                | persistent =>
                                  exact ⟨⟨.persistent, ty2, c2⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hjq, h2q], trivial, hdq.1.symm ▸ hjqig⟩
                                | _ => exact hdq.2.2.elim
                              | obj _ _ _ =>
                                rcases jq2 with ⟨m2, ty2, c2⟩
                                cases m2 with
                                | obj n2 e2 b2 =>
                                  exact ⟨⟨.obj n2 e2 b2, ty2, c2⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hjq, h2q], trivial, hdq.1.symm ▸ hjqig⟩
                                | _ => exact hdq.2.2.elim
                        · obtain ⟨-, hqS_fn⟩ := ha.chain.in_back w iw nw ew ps' hwS ewp hw hwm
                          have hqS : q ∈ S := (hqS_fn q hq).1
                          have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
                          obtain ⟨jq, hjq, hjql, hjqig⟩ := ha.wf_out w iw nw ew ps' hw hwm q hq
                          exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hjq], hjql, hjqig⟩
                      · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
                        have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                        cases hw0 : Γ_out w with
                        | none =>
                          rw [hw0] at hw; simp only at hw
                          have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw; exact hdw.elim
                        | some iw0 =>
                          rw [hw0] at hw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                          cases mw0 with
                          | nonref => cases hw; cases hwm
                          | persistent | token =>
                            simp only at hw
                            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                            obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd; exact hmd.elim
                          | obj nw0 ew0 bw0 =>
                            simp only at hw
                            obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_in₂ w iw nw ew ps' hw hwm q hq
                            have hqy : q ≠ y := fun e => by subst e; rw [hy2_in] at hjq; cases hjq
                            have hqS : q ∉ S := by
                              have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                              obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd
                              obtain ⟨rfl, -, hbw⟩ := hmd
                              rcases hbw with hbw_eq | ⟨-, hnone⟩
                              · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                              · cases hnone
                            cases hq0' : Γ_out q with
                            | none => exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0', hjq], hjql, hjqig⟩
                            | some iq0' =>
                              rcases iq0' with ⟨mq0', tyq0', cq0'⟩
                              cases mq0' with
                              | nonref =>
                                have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                                have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hjq] at hdq
                                exact ⟨⟨.nonref, tyq0', cq0'⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0'], trivial, hdq.1 ▸ hjqig⟩
                              | obj _ _ _ | persistent | token =>
                                exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0', hjq], hjql, hjqig⟩
                  have hwf_pre : Γ_out_pre.WF := hwf_of Γ_out_pre (fun _ _ => rfl) (.inr (by simp [Γ_out_pre]))
                  have hwf_2 : Γ_out₂.WF := hwf_of Γ_out₂ (fun w hw => by simp [Γ_out₂, RcCtx.set, hw]) (.inl (by simp [Γ_out₂]))
                  have hzb_2 : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out₂ p S z := by
                    intro z hzb; induction hzb with
                    | self => exact .self
                    | @step x ix ex ps' r hxS hx hxm hr _ ih =>
                      have hxy : x ≠ y := fun e => by subst e; exact hyS hxS
                      exact .step hxS (by simp [Γ_out₂, Γ_out_pre, RcCtx.set, hxy, hxS, hx]) hxm hr ih
                  refine ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, by simp [Γ_out_pre],
                    fun ⟨iy, hiy, hobj⟩ => by
                      rw [h1y, Option.some.injEq] at hiy; subst hiy
                      exact ⟨⟨.obj 1 false none, tyy, cy⟩, by simp [Γ_out_pre], by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩,
                    .inl ⟨hwf_2, ?_, ?_, ?_, ?_⟩⟩
                  · intro w hw
                    by_cases ewy : w = y
                    · subst ewy; simp [Γ_out₂] at hw
                    · exact ha.disj_out w (by
                        cases h0 : Γ_out w with
                        | some _ => rfl
                        | none =>
                          have h1' := hdt_pre.weak.dom h0
                          simp only [Γ_out₂, RcCtx.set, ewy, ↓reduceIte, h1'] at hw; cases hw)
                  · refine ⟨ha.chain.mem_p, ha.chain.noTok,
                      (fun q j hf => by
                        obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                        have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                        refine ⟨hqS, fun iq hiq => ?_,
                          fun ip n e ps' hip him => hqps ip n e ps' (by
                            simpa [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ha.chain.mem_p] using hip) him⟩
                        have hqy : q ≠ y := fun e => by subst e; simp [Γ_out₂] at hiq
                        simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hqy, hqS, ↓reduceIte] at hiq
                        cases hq0' : Γ_out q with
                        | none =>
                          rw [hq0'] at hiq; simp only at hiq
                          have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hiq] at hdq; exact hdq.elim
                        | some iq0' =>
                          rw [hq0'] at hiq; rcases iq0' with ⟨mq0', _, _⟩
                          cases mq0' with
                          | nonref => exact absurd rfl (hqnr _ hq0')
                          | obj _ _ _ | persistent | token =>
                            simp only at hiq
                            have hdq := ha.off_p q hqp; rw [hq0', ← consumeArg_ne hcons hqy, hiq] at hdq
                            obtain ⟨-, -, hmdq⟩ := hdq
                            intro hmn; rw [hmn] at hmdq; exact hmdq.elim),
                      fun ip n e ps' hip him => ha.chain.p_back ip n e ps' (by
                        simpa [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ha.chain.mem_p] using hip) him,
                      fun z q j hzS hzp hf => by
                        obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                        have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                        have hqy : q ≠ y := fun e => by subst e; exact hyS hqS
                        exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by
                          simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzS] using hiz) him,
                          fun hqp => (hqzb hqp).elim
                            (fun hn => .inl (by simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hqy, hqS] using hn))
                            (fun hz' => .inr (hzb_2 hz'))⟩,
                      fun z iz nz ez ps' hzS hzp hiz him => by
                        have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                        obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps' hzS hzp (by
                          simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzS] using hiz) him
                        exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb_2 (hq q hqm).2⟩⟩,
                      ha.chain.out_fld,
                      (fun w iw nw ew ps' hwS hiw him q hq => by
                        have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hiw
                        have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                        simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hwy, hwS, ↓reduceIte] at hiw
                        cases hw0 : Γ_out w with
                        | none =>
                          rw [hw0] at hiw; simp only at hiw
                          have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw; exact hdw.elim
                        | some iw0 =>
                          rw [hw0] at hiw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                          cases mw0 with
                          | nonref => cases hiw; cases him
                          | persistent | token =>
                            simp only at hiw
                            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                            obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; exact hmd.elim
                          | obj nw0 ew0 bw0 =>
                            simp only at hiw
                            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                            obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; obtain ⟨rfl, -, hbw⟩ := hmd
                            rcases hbw with hbw_eq | ⟨-, hnone⟩
                            · exact ha.chain.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                            · cases hnone),
                      fun z iz e b hzS hiz him => by
                        have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                        exact hzb_2 (ha.chain.zero_in z iz e b hzS (by
                          simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzS] using hiz) him)⟩
                  · rw [consumeArg_ne hcons (Ne.symm hyp)]
                    simpa [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, ha.chain.mem_p] using ha.at_p
                  · intro w hwp
                    by_cases ewy : w = y
                    · subst ewy; simp [Γ_out₂, hy2_in, DropPt]
                    · by_cases hwS : w ∈ S
                      · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ewy, hwS, ↓reduceIte]
                        rw [consumeArg_ne hcons ewy]; exact ha.off_p w hwp
                      · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ewy, hwS, ↓reduceIte]
                        cases hw0 : Γ_out w with
                        | none => exact dropPt_refl _
                        | some iw0 =>
                          rcases iw0 with ⟨mw0, _, _⟩
                          cases mw0 with
                          | nonref =>
                            have hdw := ha.off_p w hwp; rw [hw0, ← consumeArg_ne hcons ewy] at hdw; exact hdw
                          | _ => exact dropPt_refl _
              · -- `CancelDead`, `y ∉ S`, `y` died: sync non-`S` with `Γ_in₂`, keep `S` completely unchanged!
                let Γ_out_pre : RcCtx := fun w =>
                  if w = y then some ⟨.obj 1 false none, tyy, cy⟩
                  else if w ∈ S then Γ_out w
                  else match Γ_out w with
                    | some ⟨.nonref, tyw, cw⟩ => some ⟨.nonref, tyw, cw⟩
                    | _ => Γ_in₂ w
                let Γ_out₂ : RcCtx := Γ_out_pre.set y none
                have hcons_out : Γ_out_pre.consumeArg (.fvar y) = some Γ_out₂ := by
                  simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_out_pre, Γ_out₂, obj?_eq]
                have hdt_pre : Γ_out.DropsTo Γ_out_pre := by
                  intro w; show DropPt _ _
                  by_cases ewy : w = y
                  · subst ewy; rw [hy0]; simp only [Γ_out_pre, ↓reduceIte]
                    cases by_ with
                    | none => exact dropPt_obj_same rfl (.inr rfl) (fun h => by cases h)
                    | some _ => exact dropPt_obj_unback rfl (.inr rfl) (fun h => by cases h) (by omega)
                  · by_cases hwS : w ∈ S
                    · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte]; exact dropPt_refl _
                    · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte]
                      have hdw := hd_.off_S w hwS; rw [← consumeArg_ne hcons ewy] at hdw
                      cases hw0 : Γ_out w with
                      | none => rw [hw0] at hdw; exact hdw
                      | some iw => rcases iw with ⟨mw, _, _⟩; cases mw with
                        | nonref => exact dropPt_refl _
                        | _ => rw [hw0] at hdw; exact hdw
                have hwf_of : ∀ (Γ_ : RcCtx),
                    (∀ w, w ≠ y → Γ_ w = Γ_out_pre w) →
                    (Γ_ y = none ∨ Γ_ y = some ⟨.obj 1 false none, tyy, cy⟩) → Γ_.WF := by
                  intro Γ_ heq hy_case w iw nw ew ps' hw hwm q hq
                  by_cases ewy : w = y
                  · rw [ewy] at hw
                    cases hy_case with
                    | inl hn => rw [hn] at hw; cases hw
                    | inr hs' => rw [hs'] at hw; cases hw; cases hwm
                  · rw [heq w ewy] at hw
                    by_cases hwS : w ∈ S
                    · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
                      exact absurd hwm (hd_.in_no_back w iw nw ew ps' hwS hw)
                    · simp only [Γ_out_pre, ewy, hwS, ↓reduceIte] at hw
                      cases hw0 : Γ_out w with
                      | none =>
                        rw [hw0] at hw; simp only at hw
                        have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw; exact hdw.elim
                      | some iw0 =>
                        rw [hw0] at hw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                        cases mw0 with
                        | nonref => cases hw; cases hwm
                        | persistent | token =>
                          simp only at hw
                          have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                          obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd; exact hmd.elim
                        | obj nw0 ew0 bw0 =>
                          simp only at hw
                          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_in₂ w iw nw ew ps' hw hwm q hq
                          have hqy : q ≠ y := fun e => by subst e; rw [hy2_in] at hjq; cases hjq
                          have hqS : q ∉ S := by
                            have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons ewy, hw] at hdw
                            obtain ⟨-, -, hmd⟩ := hdw; rw [hwm] at hmd
                            obtain ⟨rfl, -, hbw⟩ := hmd
                            rcases hbw with hbw_eq | ⟨-, hnone⟩
                            · exact hd_.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                            · cases hnone
                          cases hq0' : Γ_out q with
                          | none => exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0', hjq], hjql, hjqig⟩
                          | some iq0' =>
                            rcases iq0' with ⟨mq0', tyq0', cq0'⟩
                            cases mq0' with
                            | nonref =>
                              have hdq := hd_.off_S q hqS; rw [hq0', ← consumeArg_ne hcons hqy, hjq] at hdq
                              exact ⟨⟨.nonref, tyq0', cq0'⟩, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0'], trivial, hdq.1 ▸ hjqig⟩
                            | obj _ _ _ | persistent | token =>
                              exact ⟨jq, by rw [heq q hqy]; simp [Γ_out_pre, hqy, hqS, hq0', hjq], hjql, hjqig⟩
                have hwf_pre : Γ_out_pre.WF := hwf_of Γ_out_pre (fun _ _ => rfl) (.inr (by simp [Γ_out_pre]))
                have hwf_2 : Γ_out₂.WF := hwf_of Γ_out₂ (fun w hw => by simp [Γ_out₂, RcCtx.set, hw]) (.inl (by simp [Γ_out₂]))
                have hzb_in2 : ∀ {w}, ZeroBackedBy Γ_in p S w → ZeroBackedBy Γ_in₂ p S w :=
                  zeroBackedBy_consume_ne hcons
                obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
                refine ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_2, by simp [Γ_out_pre],
                  fun ⟨iy, hiy, hobj⟩ => by
                    rw [h1y, Option.some.injEq] at hiy; subst hiy
                    exact ⟨⟨.obj 1 false none, tyy, cy⟩, by simp [Γ_out_pre], by simpa [VarInfo.IsObj, show ty1 = tyy from htyy] using hobj⟩,
                  .inr ⟨hwf_2, ?_, hd_.mem_p, hd_.noTok, hd_.out_fld, ?_, ?_, ?_,
                    cantRebackP_consume hd_.cant_reback hcons,
                    by simpa [Γ_out₂, Γ_out_pre, RcCtx.set, Ne.symm hyp, hd_.mem_p] using hd_.out_p_none,
                    ⟨ip, ep, by rw [consumeArg_ne hcons (Ne.symm hyp)]; exact hpin, hpm⟩, ?_, ?_⟩⟩
                · intro w hw
                  by_cases ewy : w = y
                  · subst ewy; simp [Γ_out₂] at hw
                  · exact hd_.disj_out w (by
                      cases h0 : Γ_out w with
                      | some _ => rfl
                      | none =>
                        have h1' := hdt_pre.weak.dom h0
                        simp only [Γ_out₂, RcCtx.set, ewy, ↓reduceIte, h1'] at hw; cases hw)
                · intro w iw nw ew ps' hwS hiw him q hq
                  have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hiw
                  simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hwy, hwS, ↓reduceIte] at hiw
                  cases hw0 : Γ_out w with
                  | none =>
                    rw [hw0] at hiw; simp only at hiw
                    have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw; exact hdw.elim
                  | some iw0 =>
                    rw [hw0] at hiw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                    cases mw0 with
                    | nonref => cases hiw; cases him
                    | persistent | token =>
                      simp only at hiw
                      have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                      obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; exact hmd.elim
                    | obj nw0 ew0 bw0 =>
                      simp only at hiw
                      have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons hwy, hiw] at hdw
                      obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd; obtain ⟨rfl, -, hbw⟩ := hmd
                      rcases hbw with hbw_eq | ⟨-, hnone⟩
                      · exact hd_.out_back w ⟨.obj nw ew0 bw0, tyw0, cw0⟩ nw ew0 ps' hwS hw0 (by simp [hbw_eq]) q hq
                      · cases hnone
                · intro z q j hzS hzp hf
                  obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                  refine ⟨hqS, fun hqp => ?_⟩
                  rcases hqdead hqp with hqn | hqzb
                  · exact .inl ((consumeArg_weak hcons).dom hqn)
                  · exact .inr (hzb_in2 hqzb)
                · intro z iz nz ez ps' hzS hiz
                  have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                  exact hd_.in_no_back z iz nz ez ps' hzS (by simpa [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzS] using hiz)
                · intro w hwS
                  by_cases ewy : w = y
                  · subst ewy; simp [Γ_out₂, hy2_in, DropPt]
                  · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ewy, hwS, ↓reduceIte]
                    cases hw0 : Γ_out w with
                    | none => exact dropPt_refl _
                    | some iw0 =>
                      rcases iw0 with ⟨mw0, _, _⟩
                      cases mw0 with
                      | nonref =>
                        have hdw := hd_.off_S w hwS; rw [hw0, ← consumeArg_ne hcons ewy] at hdw; exact hdw
                      | _ => exact dropPt_refl _
                · intro z hzS hzp
                  have hzy : z ≠ y := fun e => by subst e; exact hyS hzS
                  simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hzy, hzS, ↓reduceIte]
                  rw [consumeArg_ne hcons hzy]
                  rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                  · exact .inl h
                  · exact .inr (.inl ⟨hn, hzb_in2 hzb⟩)
                  · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in2 hzr'⟩)

private theorem dropsTo_trans {Γ₁ Γ₂ Γ₃ : RcCtx}
    (h1 : Γ₁.DropsTo Γ₂) (h2 : Γ₂.DropsTo Γ₃) : Γ₁.DropsTo Γ₃ :=
  fun z => dropPt_trans (h1 z) (h2 z)

/-- Drops a `dec p 1 dchk false dobjs?` when `X.toks p = none` and `Γ p` is not `.token`,
replacing the `.obj` case by `.weaken` + `.leak` + `.weaken`. -/
private theorem rcTypedTok_drop_dec {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p : FVarId} {dchk : Bool} {dobjs? : Option Nat} {k : Code .impure} {h}
    (htp : X.toks p = none) (hnt : ∀ ip, Γ p = some ip → ip.mode ≠ .token)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ X (.dec p 1 dchk false dobjs? k h)) :
    RcTypedTok Sigs_ retTy rl? J Γ X k := by
  generalize hc : Code.dec p 1 dchk false dobjs? k h = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt hwf₂ hX _ ih =>
    refine .weaken hdt hwf₂ hX (ih (TokCtx.DropsTo.toks_none hX htp) ?_ hc)
    intro ip2 hp2 hm2
    have hdp := hdt p; rw [hp2] at hdp
    cases hp1 : Γ_ p with
    | none => rw [hp1] at hdp; exact hdp.elim
    | some ip1 =>
      rw [hp1] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm2] at hmd
      rcases ip1 with ⟨m1, _, _⟩
      cases m1 with
      | token => exact hnt _ hp1 rfl
      | _ => exact hmd.elim
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih htp hnt hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hgn hpr _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    refine .convert htok hfl hgarb hgn hpr (ih (by simpa [TokCtx.setTok, hpt] using htp) ?_ hc)
    intro ip hp; exact hnt ip (by simpa [RcCtx.set, hpt] using hp)
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ _ ih =>
    refine .leak hcons hwf₂ (ih htp ?_ hc)
    intro ip2 hp2 hm2
    by_cases epy : p = y
    · subst epy
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp1 : Γ_ p with
      | none => rw [hp1] at hcons; cases hcons
      | some ip1 =>
        rw [hp1] at hcons; rcases ip1 with ⟨m1, _, _⟩
        cases m1 with
        | nonref => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | persistent => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | token => cases hcons
        | obj n e b =>
          simp only at hcons; split at hcons
          · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp2
            cases hmo : Mode.obj? (n - 1) b with
            | none => rw [hmo] at hp2; cases hp2
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hp2; subst hp2
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hm2
          · cases hcons
    · rw [consumeArg_ne hcons epy] at hp2; exact hnt ip2 hp2 hm2
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    refine .cover htok hfl hfld harg hcons hwf₂
      (ih (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt] using htp) ?_ hc)
    intro ip2 hp2 hm2
    by_cases epy : p = y
    · subst epy
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp1 : Γ_ p with
      | none => rw [hp1] at hcons; cases hcons
      | some ip1 =>
        rw [hp1] at hcons; rcases ip1 with ⟨m1, _, _⟩
        cases m1 with
        | nonref => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | persistent => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | token => cases hcons
        | obj n e b =>
          simp only at hcons; split at hcons
          · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp2
            cases hmo : Mode.obj? (n - 1) b with
            | none => rw [hmo] at hp2; cases hp2
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hp2; subst hp2
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hm2
          · cases hcons
    · rw [consumeArg_ne hcons epy] at hp2; exact hnt ip2 hp2 hm2
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    refine .reback hfld hzq hz hzm hq hqm hig (ih htp ?_ hc)
    intro ip2 hp2 hm2
    by_cases epz : p = z
    · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp2; subst hp2; cases hm2
    · exact hnt ip2 (by simpa [RcCtx.set, epz] using hp2) hm2
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ _ ip Γ₁ Γ₂ hx hm hdt hwf₂ _ _ _ _ hk' _ =>
    cases hc
    rcases ip with ⟨mp, typ, cp⟩
    cases mp with
    | token => exact absurd rfl (hnt _ hx)
    | nonref =>
      obtain ⟨-, -, -, h1eq⟩ := hm; subst h1eq
      exact .weaken hdt hwf₂ (.refl _) hk'
    | persistent =>
      simp only [RcCtx.consumeN, hx, Option.some.injEq] at hm; subst hm
      exact .weaken hdt hwf₂ (.refl _) hk'
    | obj n e b =>
      simp only [RcCtx.consumeN, hx] at hm
      split at hm
      · rename_i hn1
        cases hm
        let kb : Bool := match Γ₂ p with
          | some i₂ => match i₂.mode with | .obj _ _ (some _) => true | _ => false
          | none => false
        let b_pre : Option (List FVarId) := match b with
          | none => none
          | some ps => if kb then some ps else none
        let Γ_pre : RcCtx := fun z =>
          if z = p then some ⟨.obj n (if b.isNone then e else false) b_pre, typ, cp⟩ else Γ₂ z
        let Γ_mid : RcCtx := Γ_pre.set p ((Mode.obj? (n - 1) b_pre).map ({ mode := ·, ty := typ, ctor? := cp }))
        have hdt_pre : Γ_.DropsTo Γ_pre := by
          intro z; show DropPt _ _
          by_cases ezp : z = p
          · subst ezp; rw [hx]; simp only [Γ_pre, ↓reduceIte]
            cases b with
            | none => simp only [Option.isNone_none, ↓reduceIte, b_pre]; exact dropPt_refl _
            | some ps =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, b_pre]
              cases hkb : kb with
              | true => simp only [↓reduceIte]; exact dropPt_obj_same rfl (.inr rfl) (fun h => by cases h)
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact dropPt_obj_dropBack (by omega)
          · simp only [Γ_pre, ezp, ↓reduceIte]
            have hdz : DropPt ((Γ_.set p ((Mode.obj? (n - 1) b).map ({ mode := ·, ty := typ, ctor? := cp }))) z) (Γ₂ z) := hdt z
            simp only [RcCtx.set, ezp, ↓reduceIte] at hdz; exact hdz
        have hcons_pre : Γ_pre.consumeArg (.fvar p) = some Γ_mid := by
          simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_pre, Γ_mid, hn1]
        have hmid_p_of_2 : ∀ j₂, Γ₂ p = some j₂ → j₂.IsLive → ¬ IsIgnoredTy j₂.ty →
            ∃ j, Γ_mid p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
          intro j₂ hj₂ _ hjig₂
          have hdp := hdt p; rw [hj₂] at hdp; simp only [RcCtx.set, ↓reduceIte] at hdp
          cases hmo1 : Mode.obj? (n - 1) b with
          | none => rw [hmo1] at hdp; exact hdp.elim
          | some m1 =>
            rw [hmo1, Option.map_some] at hdp
            have hm1 : m1 = .obj (n - 1) false b := by
              simp only [obj?_eq] at hmo1; split at hmo1 <;> cases hmo1; rfl
            subst hm1; obtain ⟨hty, -, hmd⟩ := hdp
            rcases j₂ with ⟨mj2, tyj2, cj2⟩
            cases mj2 with
            | nonref | persistent | token => exact hmd.elim
            | obj n2 e2 b2 =>
              obtain ⟨rfl, -, hb2⟩ := hmd
              have hmo_pre : Mode.obj? (n - 1) b_pre = some (.obj (n - 1) false b_pre) := by
                cases b with
                | none => simpa [b_pre] using hmo1
                | some ps =>
                  cases b2 with
                  | some ps2 => simp [b_pre, kb, hj₂, obj?_eq]
                  | none =>
                    have hpos : 0 < n - 1 := by rcases hb2 with h | ⟨hpos, -⟩; cases h; exact hpos
                    simp [b_pre, kb, hj₂, obj?_eq, show n - 1 ≠ 0 by omega]
              exact ⟨⟨.obj (n - 1) false b_pre, typ, cp⟩, by simp [Γ_mid, hmo_pre],
                trivial, hty ▸ hjig₂⟩
        have hwf_shared : ∀ (Γ_ : RcCtx),
            (∀ z, z ≠ p → Γ_ z = Γ₂ z) →
            (∀ iz nz ez ps, Γ_ p = some iz → iz.mode = .obj nz ez (some ps) →
              ∃ i₂ n₂ e₂, Γ₂ p = some i₂ ∧ i₂.mode = .obj n₂ e₂ (some ps)) →
            (∀ j₂, Γ₂ p = some j₂ → j₂.IsLive → ¬ IsIgnoredTy j₂.ty →
              ∃ j, Γ_ p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty) →
            Γ_.WF := by
          intro Γ_ heq hp_back hp_live z iz nz ez ps hz hzm q hq
          by_cases ezp : z = p
          · subst ezp
            obtain ⟨i₂, n₂, e₂, h2p, h2m⟩ := hp_back iz nz ez ps hz hzm
            obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ z i₂ n₂ e₂ ps h2p h2m q hq
            by_cases eqp : q = z
            · subst eqp; exact hp_live jq hjq hjql hjqig
            · exact ⟨jq, by rw [heq q eqp]; exact hjq, hjql, hjqig⟩
          · rw [heq z ezp] at hz
            obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ z iz nz ez ps hz hzm q hq
            by_cases eqp : q = p
            · subst eqp; exact hp_live jq hjq hjql hjqig
            · exact ⟨jq, by rw [heq q eqp]; exact hjq, hjql, hjqig⟩
        have h2_back_eq : ∀ ps, kb = true → b = some ps →
            ∃ i₂ n₂ e₂, Γ₂ p = some i₂ ∧ i₂.mode = .obj n₂ e₂ (some ps) := by
          intro ps hkb hb_eq; subst hb_eq
          have hmo_ps : Mode.obj? (n - 1) (some ps) = some (.obj (n - 1) false (some ps)) := by simp [obj?_eq]
          have hdp : DropPt ((Γ_.set p ((Mode.obj? (n - 1) (some ps)).map ({ mode := ·, ty := typ, ctor? := cp }))) p) (Γ₂ p) := hdt p
          simp only [RcCtx.set, ↓reduceIte, hmo_ps, Option.map_some] at hdp
          cases h2p : Γ₂ p with
          | none => simp [kb, h2p] at hkb
          | some i₂ =>
            rw [h2p] at hdp; obtain ⟨-, -, hmd⟩ := hdp
            rcases i₂ with ⟨m2, ty2, c2⟩
            cases m2 with
            | nonref | persistent | token => exact hmd.elim
            | obj n2 e2 b2 =>
              cases b2 with
              | none => simp [kb, h2p] at hkb
              | some ps2 =>
                obtain ⟨-, -, hb2⟩ := hmd
                rcases hb2 with heq | ⟨-, hnone⟩
                · cases heq; exact ⟨_, n2, e2, rfl, rfl⟩
                · cases hnone
        have hbp_none : b = none → b_pre = none := fun h => by subst h; rfl
        have hbp_some : ∀ ps, b = some ps → b_pre = (if kb then some ps else none) := fun ps h => by subst h; rfl
        have hwf_pre : Γ_pre.WF := hwf_shared Γ_pre (fun z hz => by simp [Γ_pre, hz])
          (fun iz nz ez ps hz hzm => by
            simp only [Γ_pre, ↓reduceIte, Option.some.injEq] at hz; subst hz
            cases hb : b with
            | none => rw [hbp_none hb] at hzm; cases hzm
            | some ps0 =>
              rw [hbp_some ps0 hb] at hzm
              cases hkb : kb with
              | false => simp [hkb] at hzm
              | true =>
                simp only [hkb, ↓reduceIte, Mode.obj.injEq, Option.some.injEq] at hzm
                obtain ⟨-, -, hps_eq⟩ := hzm; subst hps_eq; exact h2_back_eq ps0 hkb hb)
          (fun j₂ hj₂ _ hjig₂ => by
            have hdp : DropPt ((Γ_.set p ((Mode.obj? (n - 1) b).map ({ mode := ·, ty := typ, ctor? := cp }))) p) (Γ₂ p) := hdt p
            rw [hj₂] at hdp; simp only [RcCtx.set, ↓reduceIte] at hdp
            cases hmo1 : Mode.obj? (n - 1) b with
            | none => rw [hmo1] at hdp; exact hdp.elim
            | some m1 =>
              rw [hmo1, Option.map_some] at hdp; obtain ⟨hty, -⟩ := hdp
              exact ⟨⟨.obj n (if b.isNone then e else false) b_pre, typ, cp⟩, by simp [Γ_pre], trivial, hty ▸ hjig₂⟩)
        have hwf_mid : Γ_mid.WF := hwf_shared Γ_mid (fun z hz => by simp [Γ_mid, Γ_pre, RcCtx.set, hz])
          (fun iz nz ez ps hz hzm => by
            simp only [Γ_mid, RcCtx.set, ↓reduceIte] at hz
            cases hmo : Mode.obj? (n - 1) b_pre with
            | none => rw [hmo] at hz; cases hz
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hz; subst hz
              have hm' : m' = .obj (n - 1) false b_pre := by
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm'; simp only [Mode.obj.injEq] at hzm
              cases hb : b with
              | none => rw [hbp_none hb] at hzm; cases hzm.2.2
              | some ps0 =>
                rw [hbp_some ps0 hb] at hzm
                cases hkb : kb with
                | false => simp [hkb] at hzm
                | true =>
                  simp only [hkb, ↓reduceIte, Option.some.injEq] at hzm
                  obtain ⟨-, -, hps_eq⟩ := hzm; subst hps_eq; exact h2_back_eq ps0 hkb hb)
          hmid_p_of_2
        have hdt_mid : Γ_mid.DropsTo Γ₂ := by
          intro z; show DropPt _ _
          by_cases ezp : z = p
          · subst ezp; simp only [Γ_mid, RcCtx.set, ↓reduceIte]
            have hdp : DropPt ((Γ_.set z ((Mode.obj? (n - 1) b).map ({ mode := ·, ty := typ, ctor? := cp }))) z) (Γ₂ z) := hdt z
            simp only [RcCtx.set, ↓reduceIte] at hdp
            cases hb : b with
            | none => rw [hbp_none hb]; rw [hb] at hdp; exact hdp
            | some ps =>
              cases hkb : kb with
              | true => rw [hbp_some ps hb]; simp only [hkb, ↓reduceIte]; rw [hb] at hdp; exact hdp
              | false =>
                rw [hbp_some ps hb]; simp only [hkb, Bool.false_eq_true, ↓reduceIte]
                have hmo_ps : Mode.obj? (n - 1) (some ps) = some (.obj (n - 1) false (some ps)) := by simp [obj?_eq]
                rw [hb, hmo_ps, Option.map_some] at hdp
                cases h2p : Γ₂ z with
                | none =>
                  rw [h2p] at hdp; simp only [DropPt] at hdp
                  have hmo0 : Mode.obj? (n - 1) none = none := by simp [obj?_eq, hdp]
                  rw [hmo0]; exact dropPt_refl _
                | some j₂ =>
                  rw [h2p] at hdp
                  obtain ⟨hty, hct, hmd⟩ := hdp
                  rcases j₂ with ⟨mj2, tyj2, cj2⟩
                  cases mj2 with
                  | nonref | persistent | token => exact hmd.elim
                  | obj n2 e2 b2 =>
                    cases b2 with
                    | some _ => simp [kb, h2p] at hkb
                    | none =>
                      obtain ⟨rfl, he2, hb2⟩ := hmd
                      have hpos : 0 < n - 1 := by rcases hb2 with h | ⟨hpos, -⟩; cases h; exact hpos
                      have hmo0 : Mode.obj? (n - 1) none = some (.obj (n - 1) false none) := by
                        simp [obj?_eq, show n - 1 ≠ 0 by omega]
                      rw [hmo0]; simp only [Option.map_some]
                      exact dropPt_obj_same hty hct he2
          · simp only [Γ_mid, Γ_pre, RcCtx.set, ezp, ↓reduceIte]; exact dropPt_refl _
        exact .weaken hdt_pre hwf_pre (.refl _) (.leak hcons_pre hwf_mid (.weaken hdt_mid hwf₂ (.refl _) hk'))
      · cases hm
  | _ => cases hc

/-- Drops `dec p 1` inside `dec root 1 ... (dec p 1 ... k)` when `p ≠ root`, `X.toks p = none`,
and `Γ p` is not `.token`. -/
private theorem rcTypedTok_drop_dec_after_root {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p root : FVarId} {dchk1 dchk2 : Bool}
    {dobjs1? dobjs2? : Option Nat} {k : Code .impure} {h2 h3}
    (hne : p ≠ root) (htp : X.toks p = none) (hnt : ∀ ip, Γ p = some ip → ip.mode ≠ .token)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ X
      (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? k h3) h2)) :
    RcTypedTok Sigs_ retTy rl? J Γ X (.dec root 1 dchk1 false dobjs1? k h2) := by
  generalize hc : Code.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? k h3) h2 = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt hwf₂ hX _ ih =>
    refine .weaken hdt hwf₂ hX (ih (TokCtx.DropsTo.toks_none hX htp) ?_ hc)
    intro ip2 hp2 hm2
    have hdp := hdt p; rw [hp2] at hdp
    cases hp1 : Γ_ p with
    | none => rw [hp1] at hdp; exact hdp.elim
    | some ip1 =>
      rw [hp1] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm2] at hmd
      rcases ip1 with ⟨m1, _, _⟩
      cases m1 with
      | token => exact hnt _ hp1 rfl
      | _ => exact hmd.elim
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih htp hnt hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hgn hpr _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    refine .convert htok hfl hgarb hgn hpr (ih (by simpa [TokCtx.setTok, hpt] using htp) ?_ hc)
    intro ip hp; exact hnt ip (by simpa [RcCtx.set, hpt] using hp)
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ _ ih =>
    refine .leak hcons hwf₂ (ih htp ?_ hc)
    intro ip2 hp2 hm2
    by_cases epy : p = y
    · subst epy
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp1 : Γ_ p with
      | none => rw [hp1] at hcons; cases hcons
      | some ip1 =>
        rw [hp1] at hcons; rcases ip1 with ⟨m1, _, _⟩
        cases m1 with
        | nonref => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | persistent => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | token => cases hcons
        | obj n e b =>
          simp only at hcons; split at hcons
          · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp2
            cases hmo : Mode.obj? (n - 1) b with
            | none => rw [hmo] at hp2; cases hp2
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hp2; subst hp2
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hm2
          · cases hcons
    · rw [consumeArg_ne hcons epy] at hp2; exact hnt ip2 hp2 hm2
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    refine .cover htok hfl hfld harg hcons hwf₂
      (ih (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt] using htp) ?_ hc)
    intro ip2 hp2 hm2
    by_cases epy : p = y
    · subst epy
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hp1 : Γ_ p with
      | none => rw [hp1] at hcons; cases hcons
      | some ip1 =>
        rw [hp1] at hcons; rcases ip1 with ⟨m1, _, _⟩
        cases m1 with
        | nonref => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | persistent => cases hcons; rw [hp1, Option.some.injEq] at hp2; subst hp2; cases hm2
        | token => cases hcons
        | obj n e b =>
          simp only at hcons; split at hcons
          · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp2
            cases hmo : Mode.obj? (n - 1) b with
            | none => rw [hmo] at hp2; cases hp2
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hp2; subst hp2
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hm2
          · cases hcons
    · rw [consumeArg_ne hcons epy] at hp2; exact hnt ip2 hp2 hm2
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    refine .reback hfld hzq hz hzm hq hqm hig (ih htp ?_ hc)
    intro ip2 hp2 hm2
    by_cases epz : p = z
    · subst epz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp2; subst hp2; cases hm2
    · exact hnt ip2 (by simpa [RcCtx.set, epz] using hp2) hm2
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ _ ir Γ₁ Γ₂ hx hm hdt hwf₂ hpers hchk hobj hobjs hk' _ =>
    cases hc
    have h1p : Γ₁ p = Γ_ p := by
      rcases ir with ⟨mr, tyr, cr⟩
      cases mr with
      | token => obtain ⟨-, -, -, h1⟩ := hm; rw [h1]; simp [RcCtx.set, hne]
      | nonref => obtain ⟨-, -, -, h1⟩ := hm; rw [h1]
      | persistent => simp only [RcCtx.consumeN, hx, Option.some.injEq] at hm; rw [← hm]
      | obj nr er br =>
        simp only [RcCtx.consumeN, hx] at hm; split at hm
        · cases hm; simp [RcCtx.set, hne]
        · cases hm
    have hnt2 : ∀ ip2, Γ₂ p = some ip2 → ip2.mode ≠ .token := by
      intro ip2 hp2 hm2
      have hdp := hdt p; rw [h1p, hp2] at hdp
      cases hp1 : Γ_ p with
      | none => rw [hp1] at hdp; exact hdp.elim
      | some ip1 =>
        rw [hp1] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm2] at hmd
        rcases ip1 with ⟨m1, _, _⟩
        cases m1 with
        | token => exact hnt _ hp1 rfl
        | _ => exact hmd.elim
    exact .dec hx hm hdt hwf₂ hpers hchk hobj hobjs (rcTypedTok_drop_dec htp hnt2 hk')
  | _ => cases hc

/-- In `CancelAlive`, consuming `p` once on `Γ_in` makes `Γ_out.DropsTo Γ_in₂` hold directly! -/
private theorem cancelAlive_dropsTo_after_consume_p {p : FVarId} {S : List FVarId}
    {Γ_out Γ_in Γ_in₂ : RcCtx} {X : TokCtx}
    (ha : CancelAlive p S Γ_out Γ_in X) (hcons : Γ_in.consumeArg (.fvar p) = some Γ_in₂) :
    Γ_out.DropsTo Γ_in₂ ∧ (∀ ip, Γ_in₂ p = some ip → ip.mode ≠ .token) := by
  refine ⟨fun z => ?_, fun ip hp hm => ?_⟩
  · show DropPt _ _
    by_cases ezp : z = p
    · subst ezp
      have hat := ha.at_p
      cases hp0 : Γ_out z with
      | none => rw [hp0] at hat; exact hat.elim
      | some ip0 =>
        rw [hp0] at hat; rcases ip0 with ⟨mp0, typ0, cp0⟩
        cases mp0 with
        | token => exact hat.elim
        | nonref =>
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
          cases h1 : Γ_in z with
          | none => rw [h1] at hcons; cases hcons
          | some ip1 =>
            rw [h1] at hcons hat; rcases ip1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref | persistent => cases hcons; rw [h1]; exact hat
            | token => cases hcons
            | obj n1 e1 b1 =>
              simp only at hcons; split at hcons
              · cases hcons; simp only [RcCtx.set, ↓reduceIte]
                cases hmo : Mode.obj? (n1 - 1) b1 with
                | none => exact trivial
                | some m' =>
                  have hm' : m' = .obj (n1 - 1) false b1 := by
                    simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                  subst hm'; simp only [Option.map_some]
                  exact dropPt_nonref_obj hat.1 hat.2.1 hat.2.2.1 (fun hbn => by
                    have hbn' : b1 = none := hbn; subst hbn'
                    simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega)
              · cases hcons
        | persistent =>
          cases h1 : Γ_in z with
          | none => rw [h1] at hat; exact hat.elim
          | some ip1 =>
            rw [h1] at hat; rcases ip1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | persistent =>
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1, Option.some.injEq] at hcons
              rw [← hcons, h1]; exact ⟨hat.1, hat.2, trivial⟩
            | _ => exact hat.elim
        | obj np ep bp =>
          cases h1 : Γ_in z with
          | none => rw [h1] at hat; exact hat.elim
          | some ip1 =>
            rw [h1] at hat; rcases ip1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | obj n1 e1 b1 =>
              obtain ⟨hty, hct, rfl, -, hb1⟩ := hat
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1,
                show 1 ≤ np + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hcons
              rw [← hcons]; simp only [RcCtx.set, ↓reduceIte]
              cases hmo : Mode.obj? np b1 with
              | none =>
                have h0 : np = 0 ∧ b1 = none := by
                  simp only [obj?_eq] at hmo; split at hmo
                  · assumption
                  · cases hmo
                simp [DropPt, h0.1]
              | some m' =>
                have hm' : m' = .obj np false b1 := by
                  simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                subst hm'; simp only [Option.map_some]
                rcases hb1 with rfl | rfl
                · exact dropPt_obj_same hty hct (fun h => by cases h)
                · have hpos : 0 < np := by
                    simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega
                  exact dropPt_obj_unback hty hct (fun h => by cases h) hpos
            | _ => exact hat.elim
    · rw [consumeArg_ne hcons ezp]; exact ha.off_p z ezp
  · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
    cases h1 : Γ_in p with
    | none => rw [h1] at hcons; cases hcons
    | some ip1 =>
      rw [h1] at hcons; rcases ip1 with ⟨m1, _, _⟩
      cases m1 with
      | nonref => cases hcons; rw [h1, Option.some.injEq] at hp; subst hp; cases hm
      | persistent => cases hcons; rw [h1, Option.some.injEq] at hp; subst hp; cases hm
      | token => cases hcons
      | obj n1 e1 b1 =>
        simp only at hcons; split at hcons
        · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hp
          cases hmo : Mode.obj? (n1 - 1) b1 with
          | none => rw [hmo] at hp; cases hp
          | some m' =>
            rw [hmo, Option.map_some, Option.some.injEq] at hp; subst hp
            simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; cases hm
        · cases hcons

/-- When `p` is dropped to `none` in `Γ₁` and `Γ₁.DropsTo Γ₂` with `Γ₂.WF`, every variable
`ZeroBackedBy Γ_in p S` must also be `none` in `Γ₂`. -/
private theorem zeroBackedBy_dead_of_p_none {Γ_in Γ₁ Γ₂ : RcCtx} {p : FVarId} {S : List FVarId}
    (h1p : Γ₁ p = none) (h1ne : ∀ w, w ≠ p → Γ₁ w = Γ_in w)
    (hdt : Γ₁.DropsTo Γ₂) (hwf₂ : Γ₂.WF) :
    ∀ {w}, ZeroBackedBy Γ_in p S w → Γ₂ w = none := by
  intro w hzb
  induction hzb with
  | self => exact hdt.weak.dom h1p
  | @step x ix ex ps q hxS hx hxm hq _ ih =>
    by_cases exp : x = p
    · subst exp; exact hdt.weak.dom h1p
    · cases h2x : Γ₂ x with
      | none => rfl
      | some ix2 =>
        have hdx := hdt x; rw [h1ne x exp, hx, h2x] at hdx
        obtain ⟨-, -, hmd⟩ := hdx; rw [hxm] at hmd
        cases hm2 : ix2.mode with
        | nonref | persistent | token => rw [hm2] at hmd; exact hmd.elim
        | obj n2 e2 b2 =>
          rw [hm2] at hmd; obtain ⟨rfl, -, hb2⟩ := hmd
          rcases hb2 with rfl | ⟨habs, -⟩
          · obtain ⟨jq, hjq, -, -⟩ := hwf₂ x ix2 0 e2 ps h2x hm2 q hq
            rw [ih] at hjq; cases hjq
          · omega

/-- Final `dec p 1` step: in both `CancelAlive` and `CancelDead`, `Γ_out.DropsTo Γ₂` holds directly! -/
private theorem cancelState_dec_p {p : FVarId} {S : List FVarId}
    {Γ_out Γ_in Γ₁ Γ₂ : RcCtx} {X : TokCtx} {ip : VarInfo} {dchk : Bool} {dobjs? : Option Nat}
    (hs : CancelState p S Γ_out Γ_in X)
    (hx : Γ_in p = some ip)
    (hm : match ip.mode with
      | .token => 1 = 1 ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ_in.set p none
      | .nonref => ip.IsObj ∧ dchk = true ∧ dobjs? = none ∧ Γ₁ = Γ_in
      | _ => Γ_in.consumeN p 1 = some Γ₁)
    (hdt : Γ₁.DropsTo Γ₂) (hwf₂ : Γ₂.WF) :
    Γ_out.DropsTo Γ₂ := by
  rcases hs with ha | hd_
  · rcases ip with ⟨mp, typ, cp⟩
    cases mp with
    | token =>
      have hat := ha.at_p; rw [hx] at hat
      cases hp0 : Γ_out p with
      | none => rw [hp0] at hat; exact hat.elim
      | some ip0 =>
        rw [hp0] at hat; rcases ip0 with ⟨mp0, _, _⟩
        cases mp0 with
        | nonref => exact hat.2.2.elim
        | _ => exact hat.elim
    | nonref =>
      obtain ⟨-, -, -, rfl⟩ := hm
      have h1 : Γ_out.DropsTo Γ₁ := by
        intro z; show DropPt _ _
        by_cases ezp : z = p
        · subst ezp; have hat := ha.at_p; rw [hx] at hat
          cases hp0 : Γ_out z with
          | none => rw [hp0] at hat; exact hat.elim
          | some ip0 =>
            rw [hp0] at hat; rcases ip0 with ⟨mp0, _, _⟩
            cases mp0 with
            | nonref => rw [hx]; exact hat
            | _ => exact hat.elim
        · exact ha.off_p z ezp
      exact dropsTo_trans h1 hdt
    | persistent =>
      simp only [RcCtx.consumeN, hx, Option.some.injEq] at hm; subst hm
      have h1 : Γ_out.DropsTo Γ_in := by
        intro z; show DropPt _ _
        by_cases ezp : z = p
        · subst ezp; have hat := ha.at_p; rw [hx] at hat
          cases hp0 : Γ_out z with
          | none => rw [hp0] at hat; exact hat.elim
          | some ip0 =>
            rw [hp0] at hat; rcases ip0 with ⟨mp0, _, _⟩
            cases mp0 with
            | nonref => rw [hx]; exact hat
            | persistent => rw [hx]; exact ⟨hat.1, hat.2, trivial⟩
            | _ => exact hat.elim
        · exact ha.off_p z ezp
      exact dropsTo_trans h1 hdt
    | obj n e b =>
      have hcons : Γ_in.consumeArg (.fvar p) = some Γ₁ := hm
      exact dropsTo_trans (cancelAlive_dropsTo_after_consume_p ha hcons).1 hdt
  · obtain ⟨ip1, ep1, hpin, hpm⟩ := hd_.in_p_one
    rw [hpin, Option.some.injEq] at hx; subst hx
    rcases ip1 with ⟨mp1, typ1, cp1⟩; simp only at hpm; subst hpm
    simp only [RcCtx.consumeN, hpin, Nat.le_refl, ↓reduceIte, Nat.sub_self, obj?_eq, and_self,
      Option.map_none, Option.some.injEq] at hm
    subst hm
    have h1p : (Γ_in.set p none) p = none := by simp [RcCtx.set]
    have h1ne : ∀ w, w ≠ p → (Γ_in.set p none) w = Γ_in w := fun w hw => by simp [RcCtx.set, hw]
    have hdead : ∀ {w}, ZeroBackedBy Γ_in p S w → Γ₂ w = none :=
      zeroBackedBy_dead_of_p_none h1p h1ne hdt hwf₂
    intro z; show DropPt _ _
    by_cases ezp : z = p
    · subst ezp; rw [hd_.out_p_none, hdt.weak.dom h1p]; exact dropPt_refl _
    · by_cases hzS : z ∈ S
      · rcases hd_.on_S z hzS ezp with hdrop | ⟨hnone, hzb⟩ | ⟨iz, nz, ez, bz, iz', e', ps, hzo, hzm, hzi, hty, hct, hez, hzim, r, hr, hzr⟩
        · exact dropPt_trans hdrop (by rw [← h1ne z ezp]; exact hdt z)
        · rw [hnone, hdead hzb]; exact dropPt_refl _
        · have hdz := hdt z; rw [h1ne z ezp, hzi] at hdz
          cases h2z : Γ₂ z with
          | none =>
            rw [h2z] at hdz; simp only [hzim] at hdz
            rw [hzo]; simp [DropPt, hzm, hdz]
          | some iz2 =>
            rw [h2z] at hdz; obtain ⟨hty2, hct2, hmd2⟩ := hdz; rw [hzim] at hmd2
            rcases iz2 with ⟨mz2, tyz2, cz2⟩
            cases mz2 with
            | nonref | persistent | token => exact hmd2.elim
            | obj nz2 ez2 bz2 =>
              obtain ⟨rfl, he2, hbz2⟩ := hmd2
              rcases hbz2 with rfl | ⟨hpos, rfl⟩
              · obtain ⟨jr, hjr, -, -⟩ := hwf₂ z _ nz2 ez2 ps h2z rfl r hr
                rw [hdead hzr] at hjr; cases hjr
              · have hbz_none : bz = none := by
                  cases bz with | none => rfl | some ps0 => exact absurd hzm (hd_.in_no_back z iz nz2 ez ps0 hzS hzo)
                subst hbz_none
                rw [hzo]; rcases iz with ⟨m0, ty0, c0⟩; simp only at hzm hty hct; subst hzm
                have hct' : cz2 = none ∨ cz2 = c0 := by
                  rcases hct2 with h | h
                  · exact .inl h
                  · rcases hct with h2 | h2
                    · exact .inl (h.trans h2)
                    · exact .inr (h.trans h2)
                exact dropPt_obj_same (hty2.trans hty) hct' (fun h => hez (he2 h))
      · exact dropPt_trans (hd_.off_S z hzS) (by rw [← h1ne z ezp]; exact hdt z)

/-- `cover` step when `y = p` in `CancelAlive` (can occur when `p` was projected from a token
via `tokOproj`): consumes one reference of `p` in `Γ_out` and clears `X.flds p`. -/
private theorem cancelState_cover_p {p t : FVarId} {S : List FVarId} {ti : TokInfo} {j : Nat}
    {Γ_out Γ_in Γ_in₂ : RcCtx} {X : TokCtx}
    (ha : CancelAlive p S Γ_out Γ_in X)
    (htok : X.toks t = some ti) (hfld : X.flds p = some (t, j))
    (harg : Γ_in.ArgObj (.fvar p))
    (hcons : Γ_in.consumeArg (.fvar p) = some Γ_in₂) (hwf_in₂ : Γ_in₂.WF)
    (hp2_nn : Γ_in₂ p ≠ none) :
    ∃ Γ_out_pre Γ_out₂,
      Γ_out.DropsTo Γ_out_pre ∧ Γ_out_pre.WF ∧ Γ_out_pre.ArgObj (.fvar p) ∧
      Γ_out_pre.consumeArg (.fvar p) = some Γ_out₂ ∧ Γ_out₂.WF ∧
      (∀ w, w ∉ S → Γ_out₂ w = Γ_out w) ∧
      CancelState p S Γ_out₂ Γ_in₂
        (((X.clearFld t j).setFld t none).setTok t
          (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := by
  let X₂ := ((X.clearFld t j).setFld t none).setTok t (some { ti with garbage := ti.garbage.filter (· ≠ j) })
  have htS : t ∉ S := (ha.chain.p_fld t j hfld).1
  have hpt : p ≠ t := fun e => by subst e; exact htS ha.chain.mem_p
  have hgt : Γ_out t = none := by
    cases h : Γ_out t with
    | none => rfl
    | some _ => have := ha.disj_out t (by simp [h]); rw [htok] at this; cases this
  have hxfp : X₂.flds p = none := by
    simp [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt, hfld]
  have htok_none : ∀ w, X.toks w = none → X₂.toks w = none := fun w hw => by
    have hwt : w ≠ t := fun e => by subst e; rw [hw] at htok; cases htok
    simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using hw
  have hfld_sub : ∀ w f, X₂.flds w = some f → X.flds w = some f := fun w f hf => by
    simp only [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · exact hf
  have hat := ha.at_p
  cases hp0 : Γ_out p with
  | none => rw [hp0] at hat; exact hat.elim
  | some ip0 =>
    rw [hp0] at hat; rcases ip0 with ⟨mp0, typ0, cp0⟩
    cases mp0 with
    | token => exact hat.elim
    | nonref =>
      have harg0 : Γ_out.ArgObj (.fvar p) := by
        obtain ⟨iy, hiy, hobj⟩ := harg; rw [hiy] at hat
        exact ⟨_, hp0, by simpa [VarInfo.IsObj, hat.1] using hobj⟩
      have hcons0 : Γ_out.consumeArg (.fvar p) = some Γ_out := by
        simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
      have hat2 : CancelAtAlive (Γ_out p) (Γ_in₂ p) := by
        rw [hp0]; simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases h1 : Γ_in p with
        | none => rw [h1] at hcons; cases hcons
        | some ip1 =>
          rw [h1] at hcons hat; rcases ip1 with ⟨m1, ty1, c1⟩
          cases m1 with
          | nonref | persistent => cases hcons; rw [h1]; exact hat
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte]
              cases hmo : Mode.obj? (n1 - 1) b1 with
              | none => exact absurd (by simp [RcCtx.set, hmo]) hp2_nn
              | some m' =>
                have hm' : m' = .obj (n1 - 1) false b1 := by
                  simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                subst hm'; simp only [Option.map_some]
                exact dropPt_nonref_obj hat.1 hat.2.1 hat.2.2.1 (fun hbn => by
                  have hbn' : b1 = none := hbn; subst hbn'
                  simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega)
            · cases hcons
      exact ⟨Γ_out, Γ_out, .refl _, ha.wf_out, harg0, hcons0, ha.wf_out, fun _ _ => rfl,
        cancelState_cover_X htok (.inl ⟨ha.wf_out, ha.disj_out, ha.chain, hat2,
          fun z hzp => by rw [consumeArg_ne hcons hzp]; exact ha.off_p z hzp⟩)⟩
    | persistent =>
      cases h1 : Γ_in p with
      | none => rw [h1] at hat; exact hat.elim
      | some ip1 =>
        rw [h1] at hat; rcases ip1 with ⟨m1, ty1, c1⟩
        cases m1 with
        | persistent =>
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1, Option.some.injEq] at hcons
          subst hcons
          have harg0 : Γ_out.ArgObj (.fvar p) := by
            obtain ⟨iy, hiy, hobj⟩ := harg; rw [h1, Option.some.injEq] at hiy; subst hiy
            exact ⟨_, hp0, by simpa [VarInfo.IsObj, hat.1] using hobj⟩
          have hcons0 : Γ_out.consumeArg (.fvar p) = some Γ_out := by
            simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
          exact ⟨Γ_out, Γ_out, .refl _, ha.wf_out, harg0, hcons0, ha.wf_out, fun _ _ => rfl,
            cancelState_cover_X htok (.inl ha)⟩
        | _ => exact hat.elim
    | obj np ep bp =>
      have hbp : bp = none := by
        cases bp with
        | none => rfl
        | some ps =>
          have hps : ps = [t] := (ha.chain.p_fld t j hfld).2.2 _ np ep ps hp0 rfl
          subst hps
          obtain ⟨jt, hjt, -, -⟩ := ha.wf_out p _ np ep [t] hp0 rfl t List.mem_cons_self
          rw [hgt] at hjt; cases hjt
      subst hbp
      cases h1 : Γ_in p with
      | none => rw [h1] at hat; exact hat.elim
      | some ip1 =>
        rw [h1] at hat; rcases ip1 with ⟨m1, ty1, c1⟩
        cases m1 with
        | nonref | persistent | token => exact hat.elim
        | obj n1 e1 b1 =>
          obtain ⟨hty, hct, rfl, -, hb1⟩ := hat
          have hb1n : b1 = none := by rcases hb1 with h | h <;> exact h
          subst hb1n
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1,
            show 1 ≤ np + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Option.some.injEq] at hcons
          have harg0 : Γ_out.ArgObj (.fvar p) := by
            obtain ⟨iy, hiy, hobj⟩ := harg; rw [h1, Option.some.injEq] at hiy; subst hiy
            exact ⟨_, hp0, by simpa [VarInfo.IsObj, hty] using hobj⟩
          match np with
          | 0 =>
            have h2p : Γ_in₂ p = none := by rw [← hcons]; simp [RcCtx.set, obj?_eq]
            exact absurd h2p hp2_nn
          | 1 =>
            have h2p : Γ_in₂ p = some ⟨.obj 1 false none, ty1, c1⟩ := by
              rw [← hcons]; simp [RcCtx.set, obj?_eq]
            let Γ_out_pre : RcCtx := fun w =>
              if w = p then some ⟨.obj 1 ep none, typ0, cp0⟩
              else if w ∈ S then
                match Γ_out w with
                | some ⟨.obj nz ez _, tyz, cz⟩ => if nz = 0 then none else some ⟨.obj nz ez none, tyz, cz⟩
                | o => o
              else Γ_out w
            let Γ_out₂ : RcCtx := Γ_out_pre.set p none
            have hdt_pre : Γ_out.DropsTo Γ_out_pre := by
              intro w; show DropPt _ _
              by_cases ewp : w = p
              · subst ewp; rw [hp0]; simp only [Γ_out_pre, ↓reduceIte]; exact dropPt_refl _
              · by_cases hwS : w ∈ S
                · simp only [Γ_out_pre, ewp, hwS, ↓reduceIte]
                  cases hw0 : Γ_out w with
                  | none => exact dropPt_refl _
                  | some iw =>
                    rcases iw with ⟨mw, tyw, cw⟩
                    cases mw with
                    | nonref | persistent | token => exact dropPt_refl _
                    | obj nw ew bw =>
                      by_cases h0 : nw = 0
                      · subst h0; simp [DropPt]
                      · simp only [h0, ↓reduceIte]
                        cases bw with
                        | none => exact dropPt_refl _
                        | some _ => exact dropPt_obj_unback rfl (.inr rfl) id (by omega)
                · simp only [Γ_out_pre, ewp, hwS, ↓reduceIte]; exact dropPt_refl _
            have hwf_of : ∀ (Γ_ : RcCtx),
                (∀ w, w ≠ p → Γ_ w = Γ_out_pre w) →
                (Γ_ p = none ∨ Γ_ p = some ⟨.obj 1 ep none, typ0, cp0⟩) → Γ_.WF := by
              intro Γ_ heq hp_case w iw nw ew ps hw hwm q hq
              by_cases ewp : w = p
              · rw [ewp] at hw
                rcases hp_case with hn | hs
                · rw [hn] at hw; cases hw
                · rw [hs] at hw; cases hw; cases hwm
              · rw [heq w ewp] at hw
                by_cases hwS : w ∈ S
                · simp only [Γ_out_pre, ewp, hwS, ↓reduceIte] at hw
                  cases hw0 : Γ_out w with
                  | none => rw [hw0] at hw; cases hw
                  | some iw0 =>
                    rw [hw0] at hw; rcases iw0 with ⟨mw0, tyw0, cw0⟩
                    cases mw0 with
                    | nonref | persistent | token => cases hw; cases hwm
                    | obj nw0 ew0 bw0 =>
                      simp only at hw; split at hw
                      · cases hw
                      · cases hw; cases hwm
                · simp only [Γ_out_pre, ewp, hwS, ↓reduceIte] at hw
                  have hqS : q ∉ S := ha.chain.out_back w iw nw ew ps hwS hw hwm q hq
                  have hqp : q ≠ p := fun e => by subst e; exact hqS ha.chain.mem_p
                  obtain ⟨jq, hjq, hjql, hjqig⟩ := ha.wf_out w iw nw ew ps hw hwm q hq
                  exact ⟨jq, by rw [heq q hqp]; simp [Γ_out_pre, hqp, hqS, hjq], hjql, hjqig⟩
            have hwf_pre : Γ_out_pre.WF := hwf_of Γ_out_pre (fun _ _ => rfl) (.inr (by simp [Γ_out_pre]))
            have hwf_2 : Γ_out₂.WF := hwf_of Γ_out₂ (fun w hw => by simp [Γ_out₂, RcCtx.set, hw]) (.inl (by simp [Γ_out₂]))
            have hcons_out : Γ_out_pre.consumeArg (.fvar p) = some Γ_out₂ := by
              simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_out_pre, Γ_out₂, obj?_eq]
            have harg_pre : Γ_out_pre.ArgObj (.fvar p) := by
              obtain ⟨iy, hiy, hobj⟩ := harg0; rw [hp0, Option.some.injEq] at hiy; subst hiy
              exact ⟨_, by simp [Γ_out_pre], hobj⟩
            have hzb_in2 : ∀ {z}, ZeroBackedBy Γ_out p S z → (z = p ∨ (Γ_in₂ z).isSome) → ZeroBackedBy Γ_in₂ p S z := by
              refine zeroBackedBy_of_off_drops (fun z _ hzp => ?_) hwf_in₂
              rw [← hcons]; simp only [RcCtx.set, hzp, ↓reduceIte]; exact ha.off_p z hzp
            refine ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, harg_pre, hcons_out, hwf_2,
              fun w hwS => by
                have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                simp [Γ_out₂, Γ_out_pre, RcCtx.set, hwp, hwS],
              .inr ⟨hwf_2, ?_, ha.chain.mem_p,
                fun z hz => htok_none z (ha.chain.noTok z hz),
                fun w q k hw hf => ha.chain.out_fld w q k hw (hfld_sub w (q, k) hf),
                ?_, ?_, ?_,
                (fun q k hf => by rw [hxfp] at hf; cases hf),
                by simp [Γ_out₂],
                ⟨⟨.obj 1 false none, ty1, c1⟩, false, h2p, rfl⟩,
                fun w hwS => by
                  have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                  simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hwp, hwS, ↓reduceIte]
                  rw [← hcons]; simp only [RcCtx.set, hwp, ↓reduceIte]; exact ha.off_p w hwp,
                ?_⟩⟩
            · intro w hw; apply htok_none w; apply ha.disj_out w
              by_cases ewp : w = p
              · subst ewp; simp [Γ_out₂] at hw
              · cases h0 : Γ_out w with
                | some _ => rfl
                | none =>
                  have h1' := hdt_pre.weak.dom h0
                  simp only [Γ_out₂, RcCtx.set, ewp, ↓reduceIte, h1'] at hw; cases hw
            · intro w iw nw ew ps hwS hiw him q hq
              have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
              simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hwp, hwS, ↓reduceIte] at hiw
              exact ha.chain.out_back w iw nw ew ps hwS hiw him q hq
            · intro z q k hzS hzp hf
              obtain ⟨hqS, -, hqzb⟩ := ha.chain.in_fld z q k hzS hzp (hfld_sub z (q, k) hf)
              refine ⟨hqS, fun hqp => ?_⟩
              cases h2q : Γ_in₂ q with
              | none => exact .inl rfl
              | some _ =>
                rcases hqzb hqp with hqn | hqzb'
                · have hdq := ha.off_p q hqp; rw [hqn] at hdq
                  have h2q' : Γ_in₂ q = Γ_in q := by rw [← hcons]; simp [RcCtx.set, hqp]
                  rw [← h2q', h2q] at hdq; exact hdq.elim
                · exact .inr (hzb_in2 hqzb' (.inr (by simp [h2q])))
            · intro z iz nz ez ps hzS hiz hzm
              by_cases ezp : z = p
              · subst ezp; simp [Γ_out₂] at hiz
              · simp only [Γ_out₂, Γ_out_pre, RcCtx.set, ezp, hzS, ↓reduceIte] at hiz
                cases hz0 : Γ_out z with
                | none => rw [hz0] at hiz; cases hiz
                | some iz0 =>
                  rw [hz0] at hiz; rcases iz0 with ⟨mz0, _, _⟩
                  cases mz0 with
                  | nonref | persistent | token => cases hiz; cases hzm
                  | obj _ _ _ => simp only at hiz; split at hiz <;> cases hiz; cases hzm
            · intro z hzS hzp
              have hdz := ha.off_p z hzp
              have h2z_eq : Γ_in₂ z = Γ_in z := by rw [← hcons]; simp [RcCtx.set, hzp]
              rw [h2z_eq]
              simp only [Γ_out₂, Γ_out_pre, RcCtx.set, hzp, hzS, ↓reduceIte]
              cases hz0 : Γ_out z with
              | none => rw [hz0] at hdz; exact .inl hdz
              | some iz0 =>
                rw [hz0] at hdz; rcases iz0 with ⟨mz0, tyz0, cz0⟩
                cases mz0 with
                | nonref | persistent | token => exact .inl hdz
                | obj nz ez bz =>
                  by_cases h0 : nz = 0
                  · subst h0; simp only [↓reduceIte]
                    cases h2z : Γ_in z with
                    | none => exact .inl (by simp [DropPt])
                    | some _ => exact .inr (.inl ⟨trivial, hzb_in2 (ha.chain.zero_in z _ ez bz hzS hz0 rfl) (.inr (by simp [h2z_eq, h2z]))⟩)
                  · simp only [h0, ↓reduceIte]
                    cases h2z : Γ_in z with
                    | none => rw [h2z] at hdz; simp only [DropPt] at hdz; omega
                    | some iz2 =>
                      rw [h2z] at hdz; obtain ⟨hty2, hct2, hmd2⟩ := hdz
                      rcases iz2 with ⟨mz2, tyz2, cz2⟩
                      cases mz2 with
                      | nonref | persistent | token => exact hmd2.elim
                      | obj nz2 ez2 bz2 =>
                        obtain ⟨rfl, hez, hbz⟩ := hmd2
                        rcases hbz with rfl | ⟨-, rfl⟩
                        · cases bz2 with
                          | none => exact .inl (dropPt_obj_same hty2 hct2 hez)
                          | some ps =>
                            obtain ⟨hne_ps, hq_ps⟩ := ha.chain.in_back z _ nz2 ez ps hzS hzp hz0 rfl
                            cases ps with
                            | nil => exact absurd rfl hne_ps
                            | cons r rs =>
                              obtain ⟨jr, hjr, -, -⟩ := hwf_in₂ z _ nz2 ez2 (r :: rs) (by rw [h2z_eq]; exact h2z) rfl r List.mem_cons_self
                              exact .inr (.inr ⟨⟨.obj nz2 ez none, tyz0, cz0⟩, nz2, ez, none,
                                ⟨.obj nz2 ez2 (some (r :: rs)), tyz2, cz2⟩, ez2, r :: rs,
                                rfl, rfl, rfl, hty2, hct2, hez, rfl, r, List.mem_cons_self,
                                hzb_in2 (hq_ps r List.mem_cons_self).2 (.inr (by simp [hjr]))⟩)
                        · exact .inl (dropPt_obj_same hty2 hct2 hez)
          | np' + 2 =>
            have h2p : Γ_in₂ p = some ⟨.obj (np' + 2) false none, ty1, c1⟩ := by
              rw [← hcons]; simp [RcCtx.set, obj?_eq]
            let Γ_out₂ := Γ_out.set p (some ⟨.obj (np' + 1) false none, typ0, cp0⟩)
            have hcons_out : Γ_out.consumeArg (.fvar p) = some Γ_out₂ := by
              simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0, obj?_eq, Γ_out₂]
            have hwf_2 : Γ_out₂.WF :=
              wf_set_same_live ha.wf_out hp0 trivial rfl (fun _ _ _ h => by cases h)
            have hzb2 : ∀ {w}, ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ_out₂ p S w := by
              intro w hzb; induction hzb with
              | self => exact .self
              | @step x ix ex ps r hxS hx hxm hr _ ih =>
                by_cases exp : x = p
                · subst exp; exact .self
                · exact .step hxS (by simp [Γ_out₂, RcCtx.set, exp, hx]) hxm hr ih
            refine ⟨Γ_out, Γ_out₂, .refl _, ha.wf_out, harg0, hcons_out, hwf_2,
              fun w hwS => by
                have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                simp [Γ_out₂, RcCtx.set, hwp],
              .inl ⟨hwf_2,
                fun w hw => htok_none w (disj_of_set_some ha.disj_out (ha.chain.noTok p ha.chain.mem_p) w hw),
                ⟨ha.chain.mem_p, fun z hz => htok_none z (ha.chain.noTok z hz),
                  (fun q k hf => by rw [hxfp] at hf; cases hf),
                  (fun ip n e ps hip him => by
                    simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; cases him),
                  fun z q k hzS hzp hf => by
                    obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q k hzS hzp (hfld_sub z (q, k) hf)
                    exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him,
                      fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₂, RcCtx.set, hqp] using hn))
                        (fun hz' => .inr (hzb2 hz'))⟩,
                  fun z iz nz ez ps hzS hzp hiz him => by
                    obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him
                    exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb2 (hq q hqm).2⟩⟩,
                  fun w q k hw hf => ha.chain.out_fld w q k hw (hfld_sub w (q, k) hf),
                  fun w iw nw ew ps hwS hiw him q hq => by
                    have hwp : w ≠ p := fun e => by subst e; exact hwS ha.chain.mem_p
                    exact ha.chain.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwp] using hiw) him q hq,
                  fun z iz e b hzS hiz him => by
                    by_cases ezp : z = p
                    · subst ezp; exact .self
                    · exact hzb2 (ha.chain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, ezp] using hiz) him)⟩,
                by simp only [Γ_out₂, RcCtx.set, ↓reduceIte, h2p, CancelAtAlive]
                   exact ⟨hty, hct, trivial, (fun h => by cases h), Or.inl trivial⟩,
                fun z hzp => by
                  simp only [Γ_out₂, RcCtx.set, hzp, ↓reduceIte]
                  rw [← hcons]; simp only [RcCtx.set, hzp, ↓reduceIte]; exact ha.off_p z hzp⟩⟩

/-- Phase B: eliminates `dec p 1 dchk false dobjs? rest` under `CancelState p S Γ_out Γ_in X`. -/
private theorem cancelState_phaseB {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p : FVarId} {S : List FVarId} {Γ_out Γ_in : RcCtx} {X : TokCtx}
    {dchk : Bool} {dobjs? : Option Nat} {rest : Code .impure} {h}
    (hs : CancelState p S Γ_out Γ_in X)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ_in X (.dec p 1 dchk false dobjs? rest h)) :
    RcTypedTok Sigs_ retTy rl? J Γ_out X rest := by
  generalize hc : Code.dec p 1 dchk false dobjs? rest h = code at hk
  induction hk generalizing Γ_out with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt hwf₂ hX hk' ih =>
    have htp : X_.toks p = none := by
      rcases hs with ha | hd_
      · exact ha.chain.noTok p ha.chain.mem_p
      · exact hd_.noTok p hd_.mem_p
    by_cases hnn : Γ₂ p = none
    · rw [← hc] at hk'
      exact absurd hk' (no_dec_of_zero_or_none (TokCtx.DropsTo.toks_none hX htp) (.inl hnn))
    · obtain ⟨hwf_out, hs'⟩ := cancelState_weaken hs hdt hwf₂ hX hnn
      exact .weaken (.refl _) hwf_out hX (ih hs' hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hs hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hgn hpr _ ih =>
    obtain ⟨hs', hwrap⟩ := cancelState_convert hs htok hfl hgarb hgn hpr
    exact hwrap (ih hs' hc)
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ hk' ih =>
    by_cases eyp : y = p
    · subst eyp
      rcases hs with ha | hd_
      · obtain ⟨hdt_p, hnt_p⟩ := cancelAlive_dropsTo_after_consume_p ha hcons
        rw [← hc] at hk'
        exact .weaken hdt_p hwf₂ (.refl _)
          (rcTypedTok_drop_dec (ha.chain.noTok y ha.chain.mem_p) hnt_p hk')
      · obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpin] at hcons
        rcases ip with ⟨mp, _, _⟩; simp only at hpm; subst hpm
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, obj?_eq, and_self,
          Option.map_none, Option.some.injEq] at hcons
        rw [← hc] at hk'
        exact absurd hk' (no_dec_of_zero_or_none (hd_.noTok y hd_.mem_p)
          (.inl (by rw [← hcons]; simp [RcCtx.set])))
    · obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, -, hs'⟩ :=
        cancelState_consume eyp hs hcons hwf₂
      exact .weaken hdt_pre hwf_pre (.refl _) (.leak hcons_out hwf_out2 (ih hs' hc))
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ hk' ih =>
    by_cases eyp : y = p
    · subst eyp
      rcases hs with ha | hd_
      · have hyt : y ≠ t := fun e => by subst e; exact (ha.chain.p_fld y j hfld).1 ha.chain.mem_p
        have htp2 : (((X_.clearFld t j).setFld t none).setTok t
            (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks y = none := by
          simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hyt] using ha.chain.noTok y ha.chain.mem_p
        have hp2_nn : Γ₂ y ≠ none := fun h => by
          rw [← hc] at hk'; exact no_dec_of_zero_or_none htp2 (.inl h) hk'
        obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, harg_pre, hcons_out, hwf_out2, -, hs'⟩ :=
          cancelState_cover_p ha htok hfld harg hcons hwf₂ hp2_nn
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.cover htok hfl hfld harg_pre hcons_out hwf_out2 (ih hs' hc))
      · have := (hd_.cant_reback t j hfld).1; rw [htok] at this; cases this
    · obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, harg_fn, hs'⟩ :=
        cancelState_consume eyp hs hcons hwf₂
      exact .weaken hdt_pre hwf_pre (.refl _)
        (.cover htok hfl hfld (harg_fn harg) hcons_out hwf_out2
          (ih (cancelState_cover_X htok hs') hc))
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    obtain ⟨Γ_out', hs', -, hwrap⟩ := cancelState_reback hs hfld hzq hz hzm hq hqm hig
    exact hwrap (ih hs' hc)
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ _ ip Γ₁ Γ₂ hx hm hdt hwf₂ _ _ _ _ hk' _ =>
    cases hc
    exact .weaken (cancelState_dec_p hs hx hm hdt hwf₂) hwf₂ (.refl _) hk'
  | _ => cases hc

/-- `dec root 1` transition from Phase A to Phase B when `root ∉ S` and `Γ_out root ≠ .nonref`. -/
private theorem cancelState_dec_root {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root : FVarId} {S : List FVarId} {Γ_out Γ_in Γ₁ Γ₂ : RcCtx} {X : TokCtx}
    {ir : VarInfo} {dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat}
    {rest : Code .impure} {h2 h3}
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref)
    (hs : CancelState p S Γ_out Γ_in X)
    (hx : Γ_in root = some ir)
    (hm : match ir.mode with
      | .token => 1 = 1 ∧ dchk1 = true ∧ dobjs1? = none ∧ Γ₁ = Γ_in.set root none
      | .nonref => ir.IsObj ∧ dchk1 = true ∧ dobjs1? = none ∧ Γ₁ = Γ_in
      | _ => Γ_in.consumeN root 1 = some Γ₁)
    (hdt : Γ₁.DropsTo Γ₂) (hwf₂ : Γ₂.WF)
    (hchk : dchk1 = false → ir.IsPtr ∨ X.ptrs root = true)
    (hobj : ir.mode ≠ .token → ir.IsObj)
    (hobjs : ∀ s, dobjs1? = some s → ∃ c, ir.ctor? = some c ∧ c.isRef ∧ c.size = s)
    (hk' : RcTypedTok Sigs_ retTy rl? J Γ₂ X (.dec p 1 dchk2 false dobjs2? rest h3)) :
    RcTypedTok Sigs_ retTy rl? J Γ_out X (.dec root 1 dchk1 false dobjs1? rest h2) := by
  have htp : X.toks p = none := by
    rcases hs with ha | hd_
    · exact ha.chain.noTok p ha.chain.mem_p
    · exact hd_.noTok p hd_.mem_p
  have hp2_nn : Γ₂ p ≠ none := fun hpn => no_dec_of_zero_or_none htp (.inl hpn) hk'
  have hrootp : root ≠ p := fun e => by
    subst e; rcases hs with ha | hd_
    · exact hrootS ha.chain.mem_p
    · exact hrootS hd_.mem_p
  have hdrop_r : DropPt (Γ_out root) (Γ_in root) := by
    rcases hs with ha | hd_
    · exact ha.off_p root hrootp
    · exact hd_.off_S root hrootS
  rw [hx] at hdrop_r
  cases hr0 : Γ_out root with
  | none => rw [hr0] at hdrop_r; exact hdrop_r.elim
  | some ir0 =>
    rw [hr0] at hdrop_r
    obtain ⟨htyr, hctr, hmdr⟩ := hdrop_r
    have hchk0 : dchk1 = false → ir0.IsPtr ∨ X.ptrs root = true := fun hf =>
      (hchk hf).elim (fun hp => .inl (dropPt_isPtr ⟨htyr, hctr, hmdr⟩ hp)) .inr
    have hobj0 : ir0.mode ≠ .token → ir0.IsObj := fun hnt => by
      have hnt1 : ir.mode ≠ .token := by
        intro h; rw [h] at hmdr; rcases ir0 with ⟨mr0, _, _⟩
        cases mr0 with
        | token => exact hnt rfl
        | _ => exact hmdr.elim
      simpa [VarInfo.IsObj, htyr] using hobj hnt1
    have hobjs0 : ∀ s, dobjs1? = some s → ∃ c, ir0.ctor? = some c ∧ c.isRef ∧ c.size = s := by
      intro s hs'; obtain ⟨c, hc1, hcr, hcs⟩ := hobjs s hs'
      rcases hctr with hnone | heq
      · rw [hnone] at hc1; cases hc1
      · exact ⟨c, heq ▸ hc1, hcr, hcs⟩
    rcases ir0 with ⟨mr0, tyr0, cr0⟩
    cases mr0 with
    | nonref => exact absurd rfl (hroot_nn _ hr0)
    | token =>
      rcases ir with ⟨mr1, tyr1, cr1⟩
      cases mr1 with
      | token =>
        obtain ⟨-, hd1, ho1, rfl⟩ := hm
        let Γ_out₁ := Γ_out.set root none
        have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
        have hwf_out1 : Γ_out₁.WF := by
          intro w iw nw ew ps hw hwm q hq
          have hwr : w ≠ root := fun e => by subst e; simp [Γ_out₁] at hw
          simp only [Γ_out₁, RcCtx.set, hwr, ↓reduceIte] at hw
          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf0 w iw nw ew ps hw hwm q hq
          have hqr : q ≠ root := fun e => by subst e; rw [hr0, Option.some.injEq] at hjq; subst hjq; exact hjql
          exact ⟨jq, by simp [Γ_out₁, RcCtx.set, hqr, hjq], hjql, hjqig⟩
        have hs1 : CancelState p S Γ_out₁ (Γ_in.set root none) X := by
          rcases hs with ha | hd_
          · left
            have hzb1 : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out₁ p S z :=
              zeroBackedBy_set_outside hrootS
            refine ⟨hwf_out1, fun w hw => ha.disj_out w (by
                by_cases ewr : w = root
                · subst ewr; simp [Γ_out₁] at hw
                · simpa [Γ_out₁, RcCtx.set, ewr] using hw),
              ⟨ha.chain.mem_p, ha.chain.noTok,
                fun q j hf => by
                  obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                  exact ⟨hqS, fun iq hiq => by
                    have hqr : q ≠ root := fun e => by subst e; simp [Γ_out₁] at hiq
                    exact hqnr iq (by simpa [Γ_out₁, RcCtx.set, hqr] using hiq),
                    fun ip n e ps hip him => hqps ip n e ps (by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hip) him⟩,
                fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hip) him,
                fun z q j hzS hzp hf => by
                  obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                  have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                  have hqr : q ≠ root := fun e => by subst e; exact hrootS hqS
                  exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him,
                    fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₁, RcCtx.set, hqr] using hn))
                      (fun hz' => .inr (hzb1 hz'))⟩,
                fun z iz nz ez ps hzS hzp hiz him => by
                  have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                  obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him
                  exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb1 (hq q hqm).2⟩⟩,
                ha.chain.out_fld,
                fun w iw nw ew ps hwS hiw him q hq => by
                  have hwr : w ≠ root := fun e => by subst e; simp [Γ_out₁] at hiw
                  exact ha.chain.out_back w iw nw ew ps hwS (by simpa [Γ_out₁, RcCtx.set, hwr] using hiw) him q hq,
                fun z iz e b hzS hiz him => by
                  have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                  exact hzb1 (ha.chain.zero_in z iz e b hzS (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him)⟩,
              by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using ha.at_p,
              fun z hzp => by
                by_cases ezr : z = root
                · subst ezr; simp [Γ_out₁, RcCtx.set, DropPt]
                · simp only [Γ_out₁, RcCtx.set, ezr, ↓reduceIte]; exact ha.off_p z hzp⟩
          · right
            have hzb_in1 : ∀ {z}, ZeroBackedBy Γ_in p S z → ZeroBackedBy (Γ_in.set root none) p S z :=
              zeroBackedBy_set_outside hrootS
            obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
            refine ⟨hwf_out1, fun w hw => hd_.disj_out w (by
                by_cases ewr : w = root
                · subst ewr; simp [Γ_out₁] at hw
                · simpa [Γ_out₁, RcCtx.set, ewr] using hw),
              hd_.mem_p, hd_.noTok, hd_.out_fld,
              fun w iw nw ew ps hwS hiw him q hq => by
                have hwr : w ≠ root := fun e => by subst e; simp [Γ_out₁] at hiw
                exact hd_.out_back w iw nw ew ps hwS (by simpa [Γ_out₁, RcCtx.set, hwr] using hiw) him q hq,
              fun z q j hzS hzp hf => by
                obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                have hqr : q ≠ root := fun e => by subst e; exact hrootS hqS
                refine ⟨hqS, fun hqp => ?_⟩
                rcases hqdead hqp with hqn | hqzb
                · exact .inl (by simpa [RcCtx.set, hqr] using hqn)
                · exact .inr (hzb_in1 hqzb),
              fun z iz nz ez ps hzS hiz => by
                have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                exact hd_.in_no_back z iz nz ez ps hzS (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz),
              fun q j hf => by
                obtain ⟨htq, hq⟩ := hd_.cant_reback q j hf
                refine ⟨htq, ?_⟩
                by_cases eqr : q = root
                · subst eqr; simp [RcCtx.set]
                · simpa [RcCtx.set, eqr] using hq,
              by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hd_.out_p_none,
              ⟨ip, ep, by simpa [RcCtx.set, Ne.symm hrootp] using hpin, hpm⟩,
              fun w hwS => by
                by_cases ewr : w = root
                · subst ewr; simp [Γ_out₁, RcCtx.set, DropPt]
                · simp only [Γ_out₁, RcCtx.set, ewr, ↓reduceIte]; exact hd_.off_S w hwS,
              fun z hzS hzp => by
                have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                simp only [Γ_out₁, RcCtx.set, hzr, ↓reduceIte]
                rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                · exact .inl h
                · exact .inr (.inl ⟨hn, hzb_in1 hzb⟩)
                · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in1 hzr'⟩)⟩
        obtain ⟨-, hs2⟩ := cancelState_weaken hs1 hdt hwf₂ (.refl X) hp2_nn
        exact .dec hr0 ⟨rfl, hd1, ho1, rfl⟩ (.refl _) hwf_out1 (fun h => by cases h) hchk0 hobj0 hobjs0
          (cancelState_phaseB hs2 hk')
      | _ => exact hmdr.elim
    | persistent =>
      rcases ir with ⟨mr1, tyr1, cr1⟩
      cases mr1 with
      | persistent =>
        simp only [RcCtx.consumeN, hx, Option.some.injEq] at hm; subst hm
        obtain ⟨hwf_out, hs2⟩ := cancelState_weaken hs hdt hwf₂ (.refl X) hp2_nn
        exact .dec hr0 (by simp [RcCtx.consumeN, hr0]) (.refl _) hwf_out (fun h => by cases h)
          hchk0 hobj0 hobjs0 (cancelState_phaseB hs2 hk')
      | _ => exact hmdr.elim
    | obj nr0 er0 br0 =>
      rcases ir with ⟨mr1, tyr1, cr1⟩
      cases mr1 with
      | nonref | persistent | token => exact hmdr.elim
      | obj nr1 er1 br1 =>
        obtain ⟨rfl, -, hbr⟩ := hmdr
        simp only [RcCtx.consumeN, hx] at hm
        split at hm
        · rename_i hnr1
          cases hm
          let Γ_out₁ := Γ_out.set root ((Mode.obj? (nr1 - 1) br0).map ({ mode := ·, ty := tyr0, ctor? := cr0 }))
          have hm_out : Γ_out.consumeN root 1 = some Γ_out₁ := by
            simp [RcCtx.consumeN, hr0, hnr1, Γ_out₁]
          cases hmo0 : Mode.obj? (nr1 - 1) br0 with
          | some m0 =>
            -- `root` stays LIVE in `Γ_out₁`!
            have hm0 : m0 = .obj (nr1 - 1) false br0 := by
              simp only [obj?_eq] at hmo0; split at hmo0 <;> cases hmo0; rfl
            subst hm0
            have hwf0 : Γ_out.WF := by rcases hs with ha | hd_; exact ha.wf_out; exact hd_.wf_out
            have h1eq : Γ_out₁ = Γ_out.set root (some ⟨.obj (nr1 - 1) false br0, tyr0, cr0⟩) := by
              simp [Γ_out₁, hmo0]
            have hwf_out1 : Γ_out₁.WF := by
              rw [h1eq]
              exact wf_set_same_live hwf0 hr0 trivial rfl fun _ _ ps h r hr => by
                cases h
                obtain ⟨jr, hjr, hjrl, hjrig⟩ := hwf0 root _ nr1 er0 ps hr0 rfl r hr
                by_cases err : r = root
                · subst err; rw [hr0, Option.some.injEq] at hjr; subst hjr
                  exact ⟨⟨.obj (nr1 - 1) false (some ps), tyr0, cr0⟩, by simp [RcCtx.set], trivial, hjrig⟩
                · exact ⟨jr, by simp [RcCtx.set, err, hjr], hjrl, hjrig⟩
            have hcons_in : Γ_in.consumeArg (.fvar root) = some (Γ_in.set root
                ((Mode.obj? (nr1 - 1) br1).map ({ mode := ·, ty := tyr1, ctor? := cr1 }))) := by
              simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hx, hnr1]
            have hdrop_r1 : DropPt (Γ_out₁ root)
                ((Γ_in.set root ((Mode.obj? (nr1 - 1) br1).map ({ mode := ·, ty := tyr1, ctor? := cr1 }))) root) := by
              rw [h1eq]; simp only [RcCtx.set, ↓reduceIte]
              cases hmo1 : Mode.obj? (nr1 - 1) br1 with
              | none =>
                have h0 : nr1 - 1 = 0 ∧ br1 = none := by
                  simp only [obj?_eq] at hmo1; split at hmo1
                  · assumption
                  · cases hmo1
                rw [h0.1]; simp [DropPt]
              | some m1 =>
                have hm1 : m1 = .obj (nr1 - 1) false br1 := by
                  simp only [obj?_eq] at hmo1; split at hmo1 <;> cases hmo1; rfl
                subst hm1; simp only [Option.map_some]
                rcases hbr with rfl | ⟨_, rfl⟩
                · exact dropPt_obj_same htyr hctr (fun h => by cases h)
                · have hpos : 0 < nr1 - 1 := by
                    simp only [obj?_eq, and_true] at hmo1; split at hmo1 <;> cases hmo1; omega
                  exact dropPt_obj_unback htyr hctr (fun h => by cases h) hpos
            have hs1 : CancelState p S Γ_out₁
                (Γ_in.set root ((Mode.obj? (nr1 - 1) br1).map ({ mode := ·, ty := tyr1, ctor? := cr1 }))) X := by
              rcases hs with ha | hd_
              · left
                have hzb1 : ∀ {z}, ZeroBackedBy Γ_out p S z → ZeroBackedBy Γ_out₁ p S z := by
                  rw [h1eq]; exact zeroBackedBy_set_outside hrootS
                refine ⟨hwf_out1, by rw [h1eq]; exact disj_of_set_some ha.disj_out (ha.disj_out root (by simp [hr0])),
                  ⟨ha.chain.mem_p, ha.chain.noTok,
                    fun q j hf => by
                      obtain ⟨hqS, hqnr, hqps⟩ := ha.chain.p_fld q j hf
                      refine ⟨hqS, fun iq hiq => ?_,
                        fun ip n e ps hip him => hqps ip n e ps (by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hip) him⟩
                      by_cases eqr : q = root
                      · subst eqr; rw [h1eq] at hiq; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiq; subst hiq; intro h; cases h
                      · exact hqnr iq (by simpa [Γ_out₁, RcCtx.set, eqr] using hiq),
                    fun ip n e ps hip him => ha.chain.p_back ip n e ps (by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hip) him,
                    fun z q j hzS hzp hf => by
                      obtain ⟨hqS, hzb, hqzb⟩ := ha.chain.in_fld z q j hzS hzp hf
                      have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                      have hqr : q ≠ root := fun e => by subst e; exact hrootS hqS
                      exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him,
                        fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₁, RcCtx.set, hqr] using hn))
                          (fun hz' => .inr (hzb1 hz'))⟩,
                    fun z iz nz ez ps hzS hzp hiz him => by
                      have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                      obtain ⟨hne, hq⟩ := ha.chain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him
                      exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb1 (hq q hqm).2⟩⟩,
                    ha.chain.out_fld,
                    fun w iw nw ew ps hwS hiw him q hq => by
                      by_cases ewr : w = root
                      · subst ewr; rw [h1eq] at hiw; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                        simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                        exact ha.chain.out_back w _ nr1 er0 ps hwS hr0 rfl q hq
                      · exact ha.chain.out_back w iw nw ew ps hwS (by simpa [Γ_out₁, RcCtx.set, ewr] using hiw) him q hq,
                    fun z iz e b hzS hiz him => by
                      have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                      exact hzb1 (ha.chain.zero_in z iz e b hzS (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz) him)⟩,
                  by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using ha.at_p,
                  fun z hzp => by
                    by_cases ezr : z = root
                    · subst ezr; exact hdrop_r1
                    · simp only [Γ_out₁, RcCtx.set, ezr, ↓reduceIte]; exact ha.off_p z hzp⟩
              · right
                have hzb_in1 : ∀ {z}, ZeroBackedBy Γ_in p S z →
                    ZeroBackedBy (Γ_in.set root ((Mode.obj? (nr1 - 1) br1).map ({ mode := ·, ty := tyr1, ctor? := cr1 }))) p S z :=
                  zeroBackedBy_consume_ne hcons_in
                obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
                refine ⟨hwf_out1, by rw [h1eq]; exact disj_of_set_some hd_.disj_out (hd_.disj_out root (by simp [hr0])),
                  hd_.mem_p, hd_.noTok, hd_.out_fld,
                  fun w iw nw ew ps hwS hiw him q hq => by
                    by_cases ewr : w = root
                    · subst ewr; rw [h1eq] at hiw; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
                      simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                      exact hd_.out_back w _ nr1 er0 ps hwS hr0 rfl q hq
                    · exact hd_.out_back w iw nw ew ps hwS (by simpa [Γ_out₁, RcCtx.set, ewr] using hiw) him q hq,
                  fun z q j hzS hzp hf => by
                    obtain ⟨hqS, hqdead⟩ := hd_.in_fld_dead z q j hzS hzp hf
                    refine ⟨hqS, fun hqp => ?_⟩
                    rcases hqdead hqp with hqn | hqzb
                    · exact .inl ((consumeArg_weak hcons_in).dom hqn)
                    · exact .inr (hzb_in1 hqzb),
                  fun z iz nz ez ps hzS hiz => by
                    have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                    exact hd_.in_no_back z iz nz ez ps hzS (by simpa [Γ_out₁, RcCtx.set, hzr] using hiz),
                  cantRebackP_consume hd_.cant_reback hcons_in,
                  by simpa [Γ_out₁, RcCtx.set, Ne.symm hrootp] using hd_.out_p_none,
                  ⟨ip, ep, by simpa [RcCtx.set, Ne.symm hrootp] using hpin, hpm⟩,
                  fun w hwS => by
                    by_cases ewr : w = root
                    · subst ewr; exact hdrop_r1
                    · simp only [Γ_out₁, RcCtx.set, ewr, ↓reduceIte]; exact hd_.off_S w hwS,
                  fun z hzS hzp => by
                    have hzr : z ≠ root := fun e => by subst e; exact hrootS hzS
                    simp only [Γ_out₁, RcCtx.set, hzr, ↓reduceIte]
                    rcases hd_.on_S z hzS hzp with h | ⟨hn, hzb⟩ | ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzr'⟩
                    · exact .inl h
                    · exact .inr (.inl ⟨hn, hzb_in1 hzb⟩)
                    · exact .inr (.inr ⟨iw0, nw0, ew0, bw0, iw', e', ps, hwo, hwm, hwi, hty', hct', hez', hwim, r', hr', hzb_in1 hzr'⟩)⟩
            obtain ⟨-, hs2⟩ := cancelState_weaken hs1 hdt hwf₂ (.refl X) hp2_nn
            exact .dec hr0 hm_out (.refl _) hwf_out1 (fun h => by cases h) hchk0 hobj0 hobjs0
              (cancelState_phaseB hs2 hk')
          | none =>
            -- `root` dies (`nr1 = 1 ∧ br0 = none`, hence `br1 = none`, `Γ₂ root = none`):
            -- factor through `Γ_in_mid` and delegate directly to `cancelState_weaken` + `cancelState_consume`!
            have h0 : nr1 = 1 ∧ br0 = none := by
              simp only [obj?_eq] at hmo0; split at hmo0
              · rename_i h; exact ⟨by omega, h.2⟩
              · cases hmo0
            obtain ⟨rfl, rfl⟩ := h0
            have hbr1 : br1 = none := by rcases hbr with h | ⟨-, h⟩ <;> exact h
            subst hbr1
            have h2r : Γ₂ root = none := hdt.weak.dom (by simp [RcCtx.set, obj?_eq])
            let Γ_in_mid : RcCtx := fun w => if w = root then some ⟨.obj 1 er1 none, tyr1, cr1⟩ else Γ₂ w
            have hdt_mid : Γ_in.DropsTo Γ_in_mid := by
              intro w; show DropPt _ _
              by_cases ewr : w = root
              · subst ewr; simp [Γ_in_mid, hx]; exact dropPt_refl _
              · simp only [Γ_in_mid, ewr, ↓reduceIte]
                have hdw : DropPt ((Γ_in.set root ((Mode.obj? (1 - 1) none).map ({ mode := ·, ty := tyr1, ctor? := cr1 }))) w) (Γ₂ w) := hdt w
                simp only [RcCtx.set, ewr, ↓reduceIte] at hdw; exact hdw
            have hwf_mid : Γ_in_mid.WF := by
              intro w iw nw ew ps hw hwm q hq
              by_cases ewr : w = root
              · subst ewr; simp only [Γ_in_mid, ↓reduceIte, Option.some.injEq] at hw; subst hw; cases hwm
              · simp only [Γ_in_mid, ewr, ↓reduceIte] at hw
                obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w iw nw ew ps hw hwm q hq
                have hqr : q ≠ root := fun e => by subst e; rw [h2r] at hjq; cases hjq
                exact ⟨jq, by simp [Γ_in_mid, hqr, hjq], hjql, hjqig⟩
            have hcons_mid : Γ_in_mid.consumeArg (.fvar root) = some Γ₂ := by
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_in_mid, ↓reduceIte,
                Nat.le_refl, Nat.sub_self, obj?_eq, and_self, Option.map_none, Option.some.injEq]
              funext w; by_cases ewr : w = root
              · subst ewr; simp [RcCtx.set, h2r]
              · simp [RcCtx.set, ewr]
            obtain ⟨-, hs_mid⟩ := cancelState_weaken hs hdt_mid hwf_mid (.refl X)
              (by simpa [Γ_in_mid, Ne.symm hrootp] using hp2_nn)
            obtain ⟨Γ_out_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, htyc, -, hs2⟩ :=
              cancelState_consume hrootp hs_mid hcons_mid hwf₂
            cases hr_pre : Γ_out_pre root with
            | none => rw [hr_pre, hr0] at htyc; simp at htyc
            | some ir_pre =>
              rw [hr_pre, hr0] at htyc
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at htyc
              obtain ⟨htyp_eq, hct_eq⟩ := htyc
              have hm_pre : Γ_out_pre.consumeN root 1 = some Γ_out₂ := hcons_out
              have hmode_pre : ∃ e_p b_p, ir_pre.mode = .obj 1 e_p b_p := by
                have hd := hdt_pre root; rw [hr0, hr_pre] at hd
                obtain ⟨-, -, hmd⟩ := hd
                cases hmp : ir_pre.mode with
                | nonref | persistent | token => rw [hmp] at hmd; exact hmd.elim
                | obj np ep bp => rw [hmp] at hmd; obtain ⟨rfl, -⟩ := hmd; exact ⟨ep, bp, rfl⟩
              obtain ⟨ep_pre, bp_pre, hmp_pre⟩ := hmode_pre
              have hm_dec : (match ir_pre.mode with
                  | .token => 1 = 1 ∧ dchk1 = true ∧ dobjs1? = none ∧ Γ_out₂ = Γ_out_pre.set root none
                  | .nonref => ir_pre.IsObj ∧ dchk1 = true ∧ dobjs1? = none ∧ Γ_out₂ = Γ_out_pre
                  | _ => Γ_out_pre.consumeN root 1 = some Γ_out₂) := by
                rw [hmp_pre]; exact hm_pre
              have hchk_pre : dchk1 = false → ir_pre.IsPtr ∨ X.ptrs root = true := fun hf =>
                (hchk0 hf).elim (fun hp => .inl (by
                  rcases hp with ht | ⟨c, hc, hcr⟩
                  · exact .inl (htyp_eq.trans ht)
                  · exact .inr ⟨c, hct_eq.trans hc, hcr⟩)) .inr
              have hobj_pre : ir_pre.mode ≠ .token → ir_pre.IsObj := fun _ => by
                simpa [VarInfo.IsObj, htyp_eq] using hobj0 (by intro h; cases h)
              have hobjs_pre : ∀ s, dobjs1? = some s → ∃ c, ir_pre.ctor? = some c ∧ c.isRef ∧ c.size = s := by
                intro s hs'; obtain ⟨c, hc, hcr, hcs⟩ := hobjs0 s hs'
                exact ⟨c, hct_eq.trans hc, hcr, hcs⟩
              exact .weaken hdt_pre hwf_pre (.refl _)
                (.dec hr_pre hm_dec (.refl _) hwf_out2 (fun h => by cases h)
                  hchk_pre hobj_pre hobjs_pre (cancelState_phaseB hs2 hk'))
        · cases hm

/-- Phase A: transforms `dec root 1 ... (dec p 1 ... rest)` into `dec root 1 ... rest`
under `CancelState p S Γ_out Γ_in X`, `root ∉ S`, and `Γ_out root ≠ .nonref`. -/
private theorem cancelState_phaseA {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root : FVarId} {S : List FVarId} {Γ_out Γ_in : RcCtx} {X : TokCtx}
    {dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat} {rest : Code .impure} {h2 h3}
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref)
    (hs : CancelState p S Γ_out Γ_in X)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ_in X
      (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2)) :
    RcTypedTok Sigs_ retTy rl? J Γ_out X (.dec root 1 dchk1 false dobjs1? rest h2) := by
  generalize hc : Code.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2 = code at hk
  induction hk generalizing Γ_out with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt hwf₂ hX hk' ih =>
    have htp : X_.toks p = none := by
      rcases hs with ha | hd_
      · exact ha.chain.noTok p ha.chain.mem_p
      · exact hd_.noTok p hd_.mem_p
    have hpr : p ≠ root := fun e => by
      subst e; rcases hs with ha | hd_
      · exact hrootS ha.chain.mem_p
      · exact hrootS hd_.mem_p
    by_cases hnn : Γ₂ p = none
    · rw [← hc] at hk'
      exact absurd hk' (no_dec_root_dec_p_of_zero_or_none hpr (TokCtx.DropsTo.toks_none hX htp) (.inl hnn))
    · obtain ⟨hwf_out, hs'⟩ := cancelState_weaken hs hdt hwf₂ hX hnn
      exact .weaken (.refl _) hwf_out hX (ih hroot_nn hs' hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hroot_nn hs hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hgn hpr _ ih =>
    obtain ⟨hs', hwrap⟩ := cancelState_convert hs htok hfl hgarb hgn hpr
    have hroot_nn' : ∀ i0, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) root = some i0 → i0.mode ≠ .nonref := by
      intro i0 hr0
      by_cases ert : root = t
      · subst ert; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr0; subst hr0; intro h; cases h
      · exact hroot_nn i0 (by simpa [RcCtx.set, ert] using hr0)
    exact hwrap (ih hroot_nn' hs' hc)
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ hk' ih =>
    by_cases eyp : y = p
    · subst eyp
      rcases hs with ha | hd_
      · obtain ⟨hdt_p, hnt_p⟩ := cancelAlive_dropsTo_after_consume_p ha hcons
        have hpr : y ≠ root := fun e => by subst e; exact hrootS ha.chain.mem_p
        rw [← hc] at hk'
        exact .weaken hdt_p hwf₂ (.refl _)
          (rcTypedTok_drop_dec_after_root hpr (ha.chain.noTok y ha.chain.mem_p) hnt_p hk')
      · obtain ⟨ip, ep, hpin, hpm⟩ := hd_.in_p_one
        have hpr : y ≠ root := fun e => by subst e; exact hrootS hd_.mem_p
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpin] at hcons
        rcases ip with ⟨mp, _, _⟩; simp only at hpm; subst hpm
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, obj?_eq, and_self,
          Option.map_none, Option.some.injEq] at hcons
        rw [← hc] at hk'
        exact absurd hk' (no_dec_root_dec_p_of_zero_or_none hpr (hd_.noTok y hd_.mem_p)
          (.inl (by rw [← hcons]; simp [RcCtx.set])))
    · obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, -, hs'⟩ :=
        cancelState_consume eyp hs hcons hwf₂
      have hroot_nn' := not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn)
      exact .weaken hdt_pre hwf_pre (.refl _) (.leak hcons_out hwf_out2 (ih hroot_nn' hs' hc))
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ hk' ih =>
    by_cases eyp : y = p
    · subst eyp
      rcases hs with ha | hd_
      · have hyt : y ≠ t := fun e => by subst e; exact (ha.chain.p_fld y j hfld).1 ha.chain.mem_p
        have hpr : y ≠ root := fun e => by subst e; exact hrootS ha.chain.mem_p
        have htp2 : (((X_.clearFld t j).setFld t none).setTok t
            (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks y = none := by
          simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hyt] using ha.chain.noTok y ha.chain.mem_p
        have hp2_nn : Γ₂ y ≠ none := fun h => by
          rw [← hc] at hk'; exact no_dec_root_dec_p_of_zero_or_none hpr htp2 (.inl h) hk'
        obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, harg_pre, hcons_out, hwf_out2, hoff, hs'⟩ :=
          cancelState_cover_p ha htok hfld harg hcons hwf₂ hp2_nn
        have hroot_nn' : ∀ i0, Γ_out₂ root = some i0 → i0.mode ≠ .nonref := by
          intro i0 hr; rw [hoff root hrootS] at hr; exact hroot_nn i0 hr
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.cover htok hfl hfld harg_pre hcons_out hwf_out2 (ih hroot_nn' hs' hc))
      · have := (hd_.cant_reback t j hfld).1; rw [htok] at this; cases this
    · obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, harg_fn, hs'⟩ :=
        cancelState_consume eyp hs hcons hwf₂
      have hroot_nn' := not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn)
      exact .weaken hdt_pre hwf_pre (.refl _)
        (.cover htok hfl hfld (harg_fn harg) hcons_out hwf_out2
          (ih hroot_nn' (cancelState_cover_X htok hs') hc))
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig _ ih =>
    obtain ⟨Γ_out', hs', hnn_fn, hwrap⟩ := cancelState_reback hs hfld hzq hz hzm hq hqm hig
    exact hwrap (ih (hnn_fn root hroot_nn) hs' hc)
  | @dec J_ Γ_ X_ x_ n_ dchk_ dpers_ dobjs_ k_ _ ir Γ₁ Γ₂ hx hm hdt hwf₂ _ hchk hobj hobjs hk' _ =>
    cases hc
    exact cancelState_dec_root hrootS hroot_nn hs hx hm hdt hwf₂ hchk hobj hobjs hk'
  | _ => cases hc

/-- `inc p 1` is impossible when `X.toks p = none` and `Γ p` is `none` or `.token`. -/
private theorem no_inc_of_none_or_token {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {p : FVarId} {ichk : Bool} {k : Code .impure} {h}
    (htp : X.toks p = none) (hp : Γ p = none ∨ ∃ ip, Γ p = some ip ∧ ip.mode = .token)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ X (.inc p 1 ichk false k h)) : False := by
  generalize hc : Code.inc p 1 ichk false k h = code at hk
  induction hk with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt _ hX _ ih =>
    apply ih (TokCtx.DropsTo.toks_none hX htp) _ hc
    rcases hp with hnone | ⟨ip, hpi, hpm⟩
    · exact .inl (hdt.weak.dom hnone)
    · cases h2 : Γ₂ p with
      | none => exact .inl rfl
      | some ip2 =>
        have hdp := hdt p; rw [hpi, h2] at hdp
        obtain ⟨-, -, hmd⟩ := hdp; rw [hpm] at hmd
        cases hm2 : ip2.mode with
        | token => exact .inr ⟨ip2, rfl, hm2⟩
        | _ => rw [hm2] at hmd; exact hmd.elim
  | weakenJ _ _ ih => exact ih htp hp hc
  | @convert J_ Γ_ X_ t ti c_ htok _ _ _ _ _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, hpt] using htp) _ hc
    rcases hp with hnone | ⟨ip, hpi, hpm⟩
    · exact .inl (by simpa [RcCtx.set, hpt] using hnone)
    · exact .inr ⟨ip, by simpa [RcCtx.set, hpt] using hpi, hpm⟩
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons _ _ ih =>
    apply ih htp _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases ip with ⟨m, _, _⟩; simp only at hpm; subst hpm; cases hcons
    · rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨ip, by rwa [consumeArg_ne hcons epy], hpm⟩
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok _ _ _ hcons _ _ ih =>
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    apply ih (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt] using htp) _ hc
    by_cases epy : p = y
    · subst epy
      rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hnone] at hcons
      · simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hpi] at hcons
        rcases ip with ⟨m, _, _⟩; simp only at hpm; subst hpm; cases hcons
    · rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · exact .inl (by rwa [consumeArg_ne hcons epy])
      · exact .inr ⟨ip, by rwa [consumeArg_ne hcons epy], hpm⟩
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ _ _ hz hzm _ _ _ _ ih =>
    apply ih htp _ hc
    by_cases epz : p = z
    · subst epz
      rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · rw [hnone] at hz; cases hz
      · rw [hpi, Option.some.injEq] at hz; subst hz; rw [hpm] at hzm; cases hzm
    · rcases hp with hnone | ⟨ip, hpi, hpm⟩
      · exact .inl (by simpa [RcCtx.set, epz] using hnone)
      · exact .inr ⟨ip, by simpa [RcCtx.set, epz] using hpi, hpm⟩
  | @inc J_ Γ_ X_ x_ n_ ichk_ ipers_ k_ _ ip m_ hx hm _ _ _ _ _ _ =>
    cases hc
    rcases hp with hnone | ⟨ip0, hpi, hpm⟩
    · rw [hnone] at hx; cases hx
    · rw [hpi, Option.some.injEq] at hx; subst hx; rw [hpm] at hm; exact hm
  | _ => cases hc

private def bumpOptInfo (o : Option VarInfo) : Option VarInfo :=
  o.map fun i => match i.mode with
    | .obj n e b => { i with mode := .obj (n + 1) e b }
    | _ => i

private theorem bump_to_cancelAtAlive {o_out o_in : Option VarInfo}
    (hd : DropPt o_out o_in) (hnn : o_in ≠ none)
    (hnt : ∀ i, o_in = some i → i.mode ≠ .token) :
    CancelAtAlive o_out (bumpOptInfo o_in) := by
  cases o_in with
  | none => exact absurd rfl hnn
  | some i_in =>
    cases o_out with
    | none => exact hd.elim
    | some i_out =>
      obtain ⟨hty, hct, hmd⟩ := hd
      rcases i_out with ⟨m_out, ty_out, c_out⟩
      rcases i_in with ⟨m_in, ty_in, c_in⟩
      cases m_out with
      | token =>
        cases m_in with
        | token => exact absurd rfl (hnt _ rfl)
        | _ => exact hmd.elim
      | nonref =>
        cases m_in with
        | nonref => exact ⟨hty, hct, trivial⟩
        | persistent => exact ⟨hty, hct, hmd⟩
        | token => exact hmd.elim
        | obj n1 e1 b1 =>
          simp only [bumpOptInfo, Option.map_some]
          obtain ⟨hpr, he1, -⟩ := hmd; subst he1
          exact dropPt_nonref_obj hty hct hpr (fun _ => by omega)
      | persistent =>
        cases m_in with
        | persistent => exact ⟨hty, hct⟩
        | _ => exact hmd.elim
      | obj n0 e0 b0 =>
        cases m_in with
        | obj n1 e1 b1 =>
          obtain ⟨rfl, he, hb⟩ := hmd
          simp only [bumpOptInfo, Option.map_some, CancelAtAlive]
          exact ⟨hty, hct, trivial, he, by rcases hb with rfl | ⟨-, rfl⟩; exact .inl rfl; exact .inr rfl⟩
        | _ => exact hmd.elim

/-- Pre-`inc` cancellation: eliminates `inc p 1` and `dec p 1` from `inc p 1; dec root 1; dec p 1`
maintaining `Γ_out.DropsTo Γ_in`, `ChainIn Γ_out X p S`, `Γ_out root ≠ .nonref`, and `Γ_out p ≠ .obj 0 _ none`. -/
private theorem cancel_inc_dec_dec_aux {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root : FVarId} {S : List FVarId} {Γ_out Γ_in : RcCtx} {X : TokCtx}
    {ichk dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat} {rest : Code .impure} {h1 h2 h3}
    (hwf_out : Γ_out.WF) (hdisj_out : Disj Γ_out X) (hchain : ChainIn Γ_out X p S)
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ_out p = some ip → ip.mode ≠ .obj 0 e none)
    (hdrop : Γ_out.DropsTo Γ_in)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ_in X
      (.inc p 1 ichk false (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1)) :
    RcTypedTok Sigs_ retTy rl? J Γ_out X (.dec root 1 dchk1 false dobjs1? rest h2) := by
  generalize hc : Code.inc p 1 ichk false
    (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1 = code at hk
  induction hk generalizing Γ_out with
  | @weaken J_ Γ_ Γ₂ X_ X₂ c_ hdt hwf₂ hX hk' ih =>
    have hchain' : ChainIn Γ_out X₂ p S :=
      ⟨hchain.mem_p, fun z hz => TokCtx.DropsTo.toks_none hX (hchain.noTok z hz),
        fun q j hf => hchain.p_fld q j (hX.2.1 p (q, j) hf),
        hchain.p_back,
        fun z q j hz hzp hf => hchain.in_fld z q j hz hzp (hX.2.1 z (q, j) hf),
        hchain.in_back,
        fun w q j hw hf => hchain.out_fld w q j hw (hX.2.1 w (q, j) hf),
        hchain.out_back, hchain.zero_in⟩
    exact .weaken (.refl _) hwf_out hX
      (ih hwf_out (disj_of_drops hdisj_out (.refl _) hX) hchain' hroot_nn hp_n0n (dropsTo_trans hdrop hdt) hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hwf_out hdisj_out hchain hroot_nn hp_n0n hdrop hc)
  | @convert J_ Γ_ X_ t ti c_ htok hfl hgarb hgn hpr hk' ih =>
    have htS : t ∉ S := fun h => by have := hchain.noTok t h; rw [htok] at this; cases this
    have htp : t ≠ p := fun e => by subst e; exact htS hchain.mem_p
    have hgt : Γ_out t = none := by
      cases h : Γ_out t with
      | none => rfl
      | some _ => have := hdisj_out t (by simp [h]); rw [htok] at this; cases this
    have hdisj' : Disj (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := by
      intro z hz; by_cases ezt : z = t
      · subst ezt; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, ezt, ↓reduceIte]; exact hdisj_out z (by simpa [RcCtx.set, ezt] using hz)
    have hchain' : ChainIn (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) p S :=
      ⟨hchain.mem_p,
        fun z hz => by have hzt : z ≠ t := fun e => by subst e; exact htS hz
                       simpa [TokCtx.setTok, hzt] using hchain.noTok z hz,
        fun q j hf => by
          obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
          refine ⟨hqS, fun iq hiq => ?_,
            fun ip n e ps hip him => hqps ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him⟩
          by_cases eqt : q = t
          · subst eqt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiq; subst hiq; intro h; cases h
          · exact hqnr iq (by simpa [RcCtx.set, eqt] using hiq),
        fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him,
        fun z q j hz hzp hf => by
          obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hz hzp hf
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          have hqt : q ≠ t := fun e => by subst e; exact htS hqS
          exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [RcCtx.set, hzt] using hiz) him,
            fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [RcCtx.set, hqt] using hn))
              (fun hz' => .inr (zeroBackedBy_set_outside htS hz'))⟩,
        fun z iz nz ez ps hz hzp hiz him => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hz hzp (by simpa [RcCtx.set, hzt] using hiz) him
          exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, zeroBackedBy_set_outside htS (hq q hqm).2⟩⟩,
        hchain.out_fld,
        fun w iw nw ew ps hw hiw him q hq => by
          by_cases ewt : w = t
          · subst ewt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
          · exact hchain.out_back w iw nw ew ps hw (by simpa [RcCtx.set, ewt] using hiw) him q hq,
        fun z iz e b hz hiz him => by
          have hzt : z ≠ t := fun e => by subst e; exact htS hz
          exact zeroBackedBy_set_outside htS (hchain.zero_in z iz e b hz (by simpa [RcCtx.set, hzt] using hiz) him)⟩
    have hroot_nn' : ∀ i0, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) root = some i0 → i0.mode ≠ .nonref := by
      intro i0 hr0; by_cases ert : root = t
      · subst ert; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr0; subst hr0; intro h; cases h
      · exact hroot_nn i0 (by simpa [RcCtx.set, ert] using hr0)
    have hp_n0n' : ∀ ip e, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p = some ip → ip.mode ≠ .obj 0 e none :=
      fun ip e hip => hp_n0n ip e (by simpa [RcCtx.set, Ne.symm htp] using hip)
    have hdrop' : (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)).DropsTo
        (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) := by
      intro z; show DropPt _ _
      by_cases ezt : z = t
      · subst ezt; simp [RcCtx.set]; exact dropPt_refl _
      · simp only [RcCtx.set, ezt, ↓reduceIte]; exact hdrop z
    exact .convert htok hfl hgarb hgt hpr
      (ih (wf_set_convert hwf_out hgt) hdisj' hchain' hroot_nn' hp_n0n' hdrop' hc)
  | @leak J_ Γ_ X_ y Γ₂ c_ hcons hwf₂ hk' ih =>
    have htp : X_.toks p = none := hchain.noTok p hchain.mem_p
    have hp2_nn : Γ₂ p ≠ none := fun h => by
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp (.inl h) hk'
    have hp2_nt : ∀ ip, Γ₂ p = some ip → ip.mode ≠ .token := fun ip hip hm => by
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp (.inr ⟨ip, hip, hm⟩) hk'
    by_cases eyp : y = p
    · subst eyp
      have hdp := hdrop y
      cases hp0 : Γ_out y with
      | none =>
        rw [hp0] at hdp
        cases h1 : Γ_ y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
        | some _ => rw [h1] at hdp; exact hdp.elim
      | some ip0 =>
        rw [hp0] at hdp; rcases ip0 with ⟨mp0, typ0, cp0⟩
        cases mp0 with
        | token =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; obtain ⟨-, -, hmd⟩ := hdp
            rcases ip1 with ⟨m1, _, _⟩
            cases m1 with
            | token => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
            | _ => exact hmd.elim
        | nonref =>
          have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
            simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
          have hdrop' : Γ_out.DropsTo Γ₂ := by
            intro z; show DropPt _ _
            by_cases ezy : z = y
            · subst ezy
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
              cases h1 : Γ_ z with
              | none => rw [h1] at hcons; cases hcons
              | some ip1 =>
                rw [h1] at hcons hdp; rcases ip1 with ⟨m1, ty1, c1⟩
                cases m1 with
                | nonref | persistent => cases hcons; rw [hp0, h1]; exact hdp
                | token => cases hcons
                | obj n1 e1 b1 =>
                  simp only at hcons; split at hcons
                  · cases hcons; rw [hp0]; simp only [RcCtx.set, ↓reduceIte]
                    cases hmo : Mode.obj? (n1 - 1) b1 with
                    | none => simp [DropPt]
                    | some m' =>
                      have hm' : m' = .obj (n1 - 1) false b1 := by
                        simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                      subst hm'; simp only [Option.map_some]
                      exact dropPt_nonref_obj hdp.1 hdp.2.1 hdp.2.2.1 (fun hbn => by
                        have hbn' : b1 = none := hbn; subst hbn'
                        simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega)
                  · cases hcons
            · rw [consumeArg_ne hcons ezy]; exact hdrop z
          exact .leak hcons_out hwf_out (ih hwf_out hdisj_out hchain hroot_nn hp_n0n hdrop' hc)
        | persistent =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; rcases ip1 with ⟨m1, _, _⟩
            cases m1 with
            | persistent =>
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1, Option.some.injEq] at hcons
              subst hcons
              have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
                simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
              exact .leak hcons_out hwf_out
                (ih hwf_out hdisj_out hchain hroot_nn hp_n0n hdrop hc)
            | _ => exact hdp.2.2.elim
        | obj np ep bp =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; obtain ⟨htyp, hctp, hmdp⟩ := hdp
            rcases ip1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref | persistent | token => exact hmdp.elim
            | obj n1 e1 b1 =>
              obtain ⟨rfl, -, hbp⟩ := hmdp
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
              split at hcons
              · rename_i hn1
                cases hcons
                cases hmo1 : Mode.obj? (n1 - 1) b1 with
                | none => exact absurd (by simp [RcCtx.set, hmo1]) hp2_nn
                | some m1' =>
                  have hm1' : m1' = .obj (n1 - 1) false b1 := by
                    simp only [obj?_eq] at hmo1; split at hmo1 <;> cases hmo1; rfl
                  subst hm1'
                  have hmo0 : Mode.obj? (n1 - 1) bp = some (.obj (n1 - 1) false bp) := by
                    simp only [obj?_eq] at hmo1 ⊢
                    split at hmo1
                    · cases hmo1
                    · rename_i hnot
                      have hnot0 : ¬ (n1 - 1 = 0 ∧ bp = none) := by
                        rintro ⟨h0, hbn⟩; apply hnot; refine ⟨h0, ?_⟩
                        rcases hbp with h | ⟨-, h⟩
                        · rw [hbn] at h; exact h
                        · exact h
                      simp [hnot0]
                  let Γ_out₂ := Γ_out.set y (some ⟨.obj (n1 - 1) false bp, typ0, cp0⟩)
                  have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
                    simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0, hn1, hmo0, Γ_out₂]
                  have hwf_out2 : Γ_out₂.WF :=
                    wf_set_same_live hwf_out hp0 trivial rfl fun _ _ ps h r hr => by
                      cases h
                      obtain ⟨jr, hjr, hjrl, hjrig⟩ := hwf_out y _ n1 ep ps hp0 rfl r hr
                      by_cases ery : r = y
                      · subst ery; rw [hp0, Option.some.injEq] at hjr; subst hjr
                        exact ⟨⟨.obj (n1 - 1) false (some ps), typ0, cp0⟩, by simp [RcCtx.set], trivial, hjrig⟩
                      · exact ⟨jr, by simp [RcCtx.set, ery, hjr], hjrl, hjrig⟩
                  have hzb2 : ∀ {w}, ZeroBackedBy Γ_out y S w → ZeroBackedBy Γ_out₂ y S w := by
                    intro w hzb; induction hzb with
                    | self => exact .self
                    | @step x ix ex ps r hxS hx hxm hr _ ih' =>
                      by_cases exy : x = y
                      · subst exy; exact .self
                      · exact .step hxS (by simp [Γ_out₂, RcCtx.set, exy, hx]) hxm hr ih'
                  have hchain2 : ChainIn Γ_out₂ X_ y S :=
                    ⟨hchain.mem_p, hchain.noTok,
                      fun q j hf => by
                        obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
                        have hqy : q ≠ y := fun e => by subst e; exact hqS hchain.mem_p
                        exact ⟨hqS, fun iq hiq => hqnr iq (by simpa [Γ_out₂, RcCtx.set, hqy] using hiq),
                          fun ip n e ps hip him => by
                            simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                            simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                            exact hqps _ n1 ep ps hp0 rfl⟩,
                      fun ip n e ps hip him => by
                        simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                        simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                        exact hchain.p_back _ n1 ep ps hp0 rfl,
                      fun z q j hzS hzp hf => by
                        obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp hf
                        exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him,
                          fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₂, RcCtx.set, hqp] using hn))
                            (fun hz' => .inr (hzb2 hz'))⟩,
                      fun z iz nz ez ps hzS hzp hiz him => by
                        obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him
                        exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb2 (hq q hqm).2⟩⟩,
                      hchain.out_fld,
                      fun w iw nw ew ps hwS hiw him q hq => by
                        have hwy : w ≠ y := fun e => by subst e; exact hwS hchain.mem_p
                        exact hchain.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him q hq,
                      fun z iz e b hzS hiz him => by
                        by_cases ezy : z = y
                        · subst ezy; exact .self
                        · exact hzb2 (hchain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him)⟩
                  have hdrop2 : Γ_out₂.DropsTo (Γ_.set y ((Mode.obj? (n1 - 1) b1).map ({ mode := ·, ty := ty1, ctor? := c1 }))) := by
                    intro z; show DropPt _ _
                    by_cases ezy : z = y
                    · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, hmo1, Option.map_some]
                      rcases hbp with rfl | ⟨_, rfl⟩
                      · exact dropPt_obj_same htyp hctp (fun h => by cases h)
                      · have hpos : 0 < n1 - 1 := by
                          simp only [obj?_eq, and_true] at hmo1; split at hmo1 <;> cases hmo1; omega
                        exact dropPt_obj_unback htyp hctp (fun h => by cases h) hpos
                    · simp only [Γ_out₂, RcCtx.set, ezy, ↓reduceIte]; exact hdrop z
                  have hp_n0n2 : ∀ ip e, Γ_out₂ y = some ip → ip.mode ≠ .obj 0 e none := by
                    intro ip e hip hm
                    simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                    simp only [Mode.obj.injEq] at hm; obtain ⟨h0, -, hbn⟩ := hm
                    rw [h0, hbn] at hmo0; simp [obj?_eq] at hmo0
                  exact .leak hcons_out hwf_out2
                    (ih hwf_out2 (disj_of_consumeArg hdisj_out hcons_out) hchain2
                      (not_nonref_of_consumeArg hcons_out hroot_nn) hp_n0n2 hdrop2 hc)
              · cases hcons
    · -- `y ≠ p`: reuse `cancelState_consume` by temporarily bumping `Γ_ p` and `Γ₂ p` by `+1`!
      have hp1_eq : Γ_ p = Γ₂ p := (consumeArg_ne hcons (Ne.symm eyp)).symm
      have hp1_nn : Γ_ p ≠ none := hp1_eq ▸ hp2_nn
      have hp1_nt : ∀ ip, Γ_ p = some ip → ip.mode ≠ .token := fun ip hip => hp2_nt ip (hp1_eq ▸ hip)
      let Γ_b := Γ_.set p (bumpOptInfo (Γ_ p))
      let Γ₂_b := Γ₂.set p (bumpOptInfo (Γ₂ p))
      have ha_b : CancelAlive p S Γ_out Γ_b X_ :=
        ⟨hwf_out, hdisj_out, hchain,
          by simp only [Γ_b, RcCtx.set, ↓reduceIte]; exact bump_to_cancelAtAlive (hdrop p) hp1_nn hp1_nt,
          fun z hzp => by simp only [Γ_b, RcCtx.set, hzp, ↓reduceIte]; exact hdrop z⟩
      have hcons_b : Γ_b.consumeArg (.fvar y) = some Γ₂_b := by
        have hby : Γ_b y = Γ_ y := by simp [Γ_b, RcCtx.set, eyp]
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
        rw [hby]
        cases h1y : Γ_ y with
        | none => rw [h1y] at hcons; cases hcons
        | some iy =>
          rw [h1y] at hcons; rcases iy with ⟨my, tyy, cy⟩
          cases my with
          | nonref | persistent => cases hcons; rfl
          | token => cases hcons
          | obj ny ey by_ =>
            simp only at hcons ⊢; split at hcons
            · rename_i hny; simp only [hny, ↓reduceIte, Option.some.injEq] at hcons ⊢
              funext w; by_cases ewp : w = p
              · subst ewp; simp [Γ₂_b, Γ_b, RcCtx.set, Ne.symm eyp, ← hcons]
              · by_cases ewy : w = y
                · subst ewy; simp [Γ₂_b, Γ_b, RcCtx.set, eyp, ← hcons]
                · simp [Γ₂_b, Γ_b, RcCtx.set, ewp, ewy, ← hcons]
            · cases hcons
      have hwf₂_b : Γ₂_b.WF := by
        intro w iw nw ew ps hw hwm q hq
        have hlive_q : ∀ jq, Γ₂ q = some jq → jq.IsLive → ¬ IsIgnoredTy jq.ty →
            ∃ j, Γ₂_b q = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
          intro jq hjq hjql hjqig
          by_cases eqp : q = p
          · subst eqp; simp only [Γ₂_b, RcCtx.set, ↓reduceIte, hjq, bumpOptInfo, Option.map_some]
            rcases jq with ⟨mq, tyq, cq⟩
            cases mq with
            | token => exact hjql.elim
            | nonref | persistent | obj _ _ _ => exact ⟨_, rfl, trivial, hjqig⟩
          · exact ⟨jq, by simp [Γ₂_b, RcCtx.set, eqp, hjq], hjql, hjqig⟩
        by_cases ewp : w = p
        · subst ewp; simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hw
          cases h2p : Γ₂ w with
          | none => rw [h2p] at hw; cases hw
          | some ip2 =>
            rw [h2p] at hw; simp only [bumpOptInfo, Option.map_some, Option.some.injEq] at hw
            subst hw; rcases ip2 with ⟨mp2, typ2, cp2⟩
            cases mp2 with
            | nonref | persistent | token => cases hwm
            | obj np2 ep2 bp2 =>
              simp only [Mode.obj.injEq] at hwm; obtain ⟨-, -, hps_eq⟩ := hwm; subst hps_eq
              obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w _ np2 ep2 ps h2p rfl q hq
              exact hlive_q jq hjq hjql hjqig
        · simp only [Γ₂_b, RcCtx.set, ewp, ↓reduceIte] at hw
          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w iw nw ew ps hw hwm q hq
          exact hlive_q jq hjq hjql hjqig
      obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, -, hs_b⟩ :=
        cancelState_consume eyp (.inl ha_b) hcons_b hwf₂_b
      rcases hs_b with ha2 | hd2
      · have hdrop2 : Γ_out₂.DropsTo Γ₂ := by
          intro z; show DropPt _ _
          by_cases ezp : z = p
          · subst ezp
            have hat2 := ha2.at_p
            simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hat2
            cases hp0 : Γ_out₂ z with
            | none => rw [hp0] at hat2; exact hat2.elim
            | some ip0 =>
              rw [hp0] at hat2
              cases h2p : Γ₂ z with
              | none => exact absurd h2p hp2_nn
              | some ip2 =>
                rw [h2p] at hat2; rcases ip0 with ⟨mp0, typ0, cp0⟩; rcases ip2 with ⟨mp2, typ2, cp2⟩
                cases mp0 with
                | token => exact hat2.elim
                | nonref =>
                  cases mp2 with
                  | nonref => exact hat2
                  | persistent => exact hat2
                  | token => exact absurd rfl (hp2_nt _ h2p)
                  | obj n2 e2 b2 =>
                    simp only [bumpOptInfo, Option.map_some] at hat2
                    have hdp_orig := hdrop z; rw [hp1_eq, h2p] at hdp_orig
                    have hpos_if : b2 = none → 0 < n2 := by
                      intro hbn; subst hbn
                      cases hp_o : Γ_out z with
                      | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                      | some ip_o =>
                        rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                        cases mo with
                        | nonref => exact hdp_orig.2.2.2.2 rfl
                        | obj no eo bo =>
                          obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                          rcases hbo with rfl | ⟨hpos, -⟩
                          · cases n2 with
                            | zero => exact absurd rfl (hp_n0n _ eo hp_o)
                            | succ _ => omega
                          · exact hpos
                        | persistent | token => exact hdp_orig.2.2.elim
                    have he2_f : e2 = false := by
                      cases hp_o : Γ_out z with
                      | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                      | some ip_o =>
                        rw [hp_o] at hdp_orig
                        have hd_p := hdt_pre z; rw [hp_o] at hd_p
                        rw [consumeArg_ne hcons_out (Ne.symm eyp)] at hp0; rw [hp0] at hd_p
                        rcases ip_o with ⟨mo, _, _⟩
                        cases mo with
                        | nonref => exact hdp_orig.2.2.2.1
                        | _ => exact hd_p.2.2.elim
                    subst he2_f
                    exact dropPt_nonref_obj hat2.1 hat2.2.1 hat2.2.2.1 hpos_if
                | persistent =>
                  cases mp2 with
                  | persistent => exact ⟨hat2.1, hat2.2, trivial⟩
                  | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                | obj n0 e0 b0 =>
                  cases mp2 with
                  | obj n2 e2 b2 =>
                    simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                    obtain ⟨hty, hct, hn_eq, he2, hb2⟩ := hat2
                    have hneq : n2 = n0 := by omega
                    subst hneq
                    rcases hb2 with rfl | rfl
                    · exact dropPt_obj_same hty hct he2
                    · have hpos : 0 < n2 := by
                        have hdp_orig := hdrop z; rw [hp1_eq, h2p] at hdp_orig
                        cases hp_o : Γ_out z with
                        | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                        | some ip_o =>
                          rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                          cases mo with
                          | nonref => exact hdp_orig.2.2.2.2 rfl
                          | obj no eo bo =>
                            obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                            rcases hbo with rfl | ⟨hpos, -⟩
                            · cases n2 with
                              | zero => exact absurd rfl (hp_n0n _ eo hp_o)
                              | succ _ => omega
                            · exact hpos
                          | persistent | token => exact hdp_orig.2.2.elim
                      exact dropPt_obj_unback hty hct he2 hpos
                  | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
          · have hdz := ha2.off_p z ezp; simpa [Γ₂_b, RcCtx.set, ezp] using hdz
        have hp_n0n2 : ∀ ip e, Γ_out₂ p = some ip → ip.mode ≠ .obj 0 e none := by
          intro ip e hip hm
          rw [consumeArg_ne hcons_out (Ne.symm eyp)] at hip
          have hdp := hdt_pre p; rw [hip] at hdp
          cases hp_o : Γ_out p with
          | none => rw [hp_o] at hdp; exact hdp.elim
          | some ip_o =>
            rw [hp_o] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm] at hmd
            rcases ip_o with ⟨mo, _, _⟩
            cases mo with
            | nonref => exact absurd (hmd.2.2 rfl) (by omega)
            | persistent | token => exact hmd.elim
            | obj no eo bo =>
              obtain ⟨rfl, -, hbo⟩ := hmd
              rcases hbo with h | ⟨hpos, -⟩
              · exact hp_n0n _ eo hp_o (by rw [← h])
              · omega
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.leak hcons_out hwf_out2
            (ih ha2.wf_out ha2.disj_out ha2.chain
              (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
              hp_n0n2 hdrop2 hc))
      · -- `CancelDead`: impossible because `Γ_in p ≠ .obj 0 _ none`!
        obtain ⟨ip_b, eb, hpb, hpm_b⟩ := hd2.in_p_one
        simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hpb
        cases h2p : Γ₂ p with
        | none => exact absurd h2p hp2_nn
        | some ip2 =>
          rw [h2p] at hpb; simp only [bumpOptInfo, Option.map_some, Option.some.injEq] at hpb
          subst hpb; rcases ip2 with ⟨mp2, _, _⟩
          cases mp2 with
          | nonref | persistent | token => cases hpm_b
          | obj n2 e2 b2 =>
            simp only [Mode.obj.injEq] at hpm_b
            obtain ⟨hn0, -, hbn⟩ := hpm_b; subst hbn
            have hn2 : n2 = 0 := by omega
            subst hn2
            have hdp_orig := hdrop p; rw [hp1_eq, h2p] at hdp_orig
            cases hp_o : Γ_out p with
            | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
            | some ip_o =>
              rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
              cases mo with
              | nonref => exact absurd (hdp_orig.2.2.2.2 rfl) (by omega)
              | persistent | token => exact hdp_orig.2.2.elim
              | obj no eo bo =>
                obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                rcases hbo with h | ⟨hpos, -⟩
                · exact (hp_n0n _ eo hp_o (by rw [← h])).elim
                · omega
  | @cover J_ Γ_ X_ t ti j y Γ₂ c_ htok hfl hfld harg hcons hwf₂ hk' ih =>
    have htp : X_.toks p = none := hchain.noTok p hchain.mem_p
    have hpt : p ≠ t := fun e => by subst e; rw [htp] at htok; cases htok
    have htp2 : (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })).toks p = none := by
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hpt] using htp
    have hp2_nn : Γ₂ p ≠ none := fun h => by
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp2 (.inl h) hk'
    have hp2_nt : ∀ ip, Γ₂ p = some ip → ip.mode ≠ .token := fun ip hip hm => by
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp2 (.inr ⟨ip, hip, hm⟩) hk'
    by_cases eyp : y = p
    · subst eyp
      let X₂ := ((X_.clearFld t j).setFld t none).setTok t (some { ti with garbage := ti.garbage.filter (· ≠ j) })
      have htok_none : ∀ w, X_.toks w = none → X₂.toks w = none := fun w hw => by
        have hwt : w ≠ t := fun e => by subst e; rw [hw] at htok; cases htok
        simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using hw
      have hfld_sub : ∀ w f, X₂.flds w = some f → X_.flds w = some f := fun w f hf => by
        simp only [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
        split at hf
        · cases hf
        · split at hf
          · cases hf
          · exact hf
      have harg_out : Γ_out.ArgObj (.fvar y) := by
        obtain ⟨iy, hiy, hobj⟩ := harg; have hdp := hdrop y; rw [hiy] at hdp
        cases hp0 : Γ_out y with
        | none => rw [hp0] at hdp; exact hdp.elim
        | some ip0 => rw [hp0] at hdp; exact ⟨ip0, hp0, by simpa [VarInfo.IsObj, hdp.1] using hobj⟩
      have hchain_X : ∀ {Γ_o}, ChainIn Γ_o X_ y S → ChainIn Γ_o X₂ y S := fun hc_ =>
        ⟨hc_.mem_p, fun z hz => htok_none z (hc_.noTok z hz),
          fun q k hf => hc_.p_fld q k (hfld_sub y (q, k) hf), hc_.p_back,
          fun z q k hz hzp hf => hc_.in_fld z q k hz hzp (hfld_sub z (q, k) hf), hc_.in_back,
          fun w q k hw hf => hc_.out_fld w q k hw (hfld_sub w (q, k) hf), hc_.out_back, hc_.zero_in⟩
      have hdp := hdrop y
      cases hp0 : Γ_out y with
      | none =>
        rw [hp0] at hdp
        cases h1 : Γ_ y with
        | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
        | some _ => rw [h1] at hdp; exact hdp.elim
      | some ip0 =>
        rw [hp0] at hdp; rcases ip0 with ⟨mp0, typ0, cp0⟩
        cases mp0 with
        | token =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rcases ip1 with ⟨m1, _, _⟩
            cases m1 with
            | token => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
            | _ => exact hmd.elim
        | nonref =>
          have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
            simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
          have hdrop' : Γ_out.DropsTo Γ₂ := by
            intro z; show DropPt _ _
            by_cases ezy : z = y
            · subst ezy
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
              cases h1 : Γ_ z with
              | none => rw [h1] at hcons; cases hcons
              | some ip1 =>
                rw [h1] at hcons hdp; rcases ip1 with ⟨m1, ty1, c1⟩
                cases m1 with
                | nonref | persistent => cases hcons; rw [hp0, h1]; exact hdp
                | token => cases hcons
                | obj n1 e1 b1 =>
                  simp only at hcons; split at hcons
                  · cases hcons; rw [hp0]; simp only [RcCtx.set, ↓reduceIte]
                    cases hmo : Mode.obj? (n1 - 1) b1 with
                    | none => exact trivial
                    | some m' =>
                      have hm' : m' = .obj (n1 - 1) false b1 := by
                        simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                      subst hm'; simp only [Option.map_some]
                      exact dropPt_nonref_obj hdp.1 hdp.2.1 hdp.2.2.1 (fun hbn => by
                        have hbn' : b1 = none := hbn; subst hbn'
                        simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega)
                  · cases hcons
            · rw [consumeArg_ne hcons ezy]; exact hdrop z
          exact .cover htok hfl hfld harg_out hcons_out hwf_out
            (ih hwf_out (fun w hw => htok_none w (hdisj_out w hw)) (hchain_X hchain) hroot_nn hp_n0n hdrop' hc)
        | persistent =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; rcases ip1 with ⟨m1, _, _⟩
            cases m1 with
            | persistent =>
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1, Option.some.injEq] at hcons
              subst hcons
              have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
                simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0]
              exact .cover htok hfl hfld harg_out hcons_out hwf_out
                (ih hwf_out (fun w hw => htok_none w (hdisj_out w hw)) (hchain_X hchain) hroot_nn hp_n0n hdrop hc)
            | _ => exact hdp.2.2.elim
        | obj np ep bp =>
          cases h1 : Γ_ y with
          | none => simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
          | some ip1 =>
            rw [h1] at hdp; obtain ⟨htyp, hctp, hmdp⟩ := hdp; rcases ip1 with ⟨m1, ty1, c1⟩
            cases m1 with
            | nonref | persistent | token => exact hmdp.elim
            | obj n1 e1 b1 =>
              obtain ⟨rfl, -, hbp⟩ := hmdp
              simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, h1] at hcons
              split at hcons
              · rename_i hn1
                cases hcons
                cases hmo1 : Mode.obj? (n1 - 1) b1 with
                | none => exact absurd (by simp [RcCtx.set, hmo1]) hp2_nn
                | some m1' =>
                  have hm1' : m1' = .obj (n1 - 1) false b1 := by
                    simp only [obj?_eq] at hmo1; split at hmo1 <;> cases hmo1; rfl
                  subst hm1'
                  have hmo0 : Mode.obj? (n1 - 1) bp = some (.obj (n1 - 1) false bp) := by
                    simp only [obj?_eq] at hmo1 ⊢
                    split at hmo1
                    · cases hmo1
                    · rename_i hnot
                      have hnot0 : ¬ (n1 - 1 = 0 ∧ bp = none) := by
                        rintro ⟨h0, hbn⟩; apply hnot; refine ⟨h0, ?_⟩
                        rcases hbp with h | ⟨-, h⟩
                        · rw [hbn] at h; exact h
                        · exact h
                      simp [hnot0]
                  let Γ_out₂ := Γ_out.set y (some ⟨.obj (n1 - 1) false bp, typ0, cp0⟩)
                  have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out₂ := by
                    simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hp0, hn1, hmo0, Γ_out₂]
                  have hwf_out2 : Γ_out₂.WF :=
                    wf_set_same_live hwf_out hp0 trivial rfl fun _ _ ps h r hr => by
                      cases h
                      obtain ⟨jr, hjr, hjrl, hjrig⟩ := hwf_out y _ n1 ep ps hp0 rfl r hr
                      by_cases ery : r = y
                      · subst ery; rw [hp0, Option.some.injEq] at hjr; subst hjr
                        exact ⟨⟨.obj (n1 - 1) false (some ps), typ0, cp0⟩, by simp [RcCtx.set], trivial, hjrig⟩
                      · exact ⟨jr, by simp [RcCtx.set, ery, hjr], hjrl, hjrig⟩
                  have hzb2 : ∀ {w}, ZeroBackedBy Γ_out y S w → ZeroBackedBy Γ_out₂ y S w := by
                    intro w hzb; induction hzb with
                    | self => exact .self
                    | @step x ix ex ps r hxS hx hxm hr _ ih' =>
                      by_cases exy : x = y
                      · subst exy; exact .self
                      · exact .step hxS (by simp [Γ_out₂, RcCtx.set, exy, hx]) hxm hr ih'
                  have hchain2 : ChainIn Γ_out₂ X_ y S :=
                    ⟨hchain.mem_p, hchain.noTok,
                      fun q j' hf => by
                        obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j' hf
                        have hqy : q ≠ y := fun e => by subst e; exact hqS hchain.mem_p
                        exact ⟨hqS, fun iq hiq => hqnr iq (by simpa [Γ_out₂, RcCtx.set, hqy] using hiq),
                          fun ip n e ps hip him => by
                            simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                            simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                            exact hqps _ n1 ep ps hp0 rfl⟩,
                      fun ip n e ps hip him => by
                        simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                        simp only [Mode.obj.injEq] at him; obtain ⟨-, -, hps_eq⟩ := him; subst hps_eq
                        exact hchain.p_back _ n1 ep ps hp0 rfl,
                      fun z q j' hzS hzp hf => by
                        obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j' hzS hzp hf
                        exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him,
                          fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₂, RcCtx.set, hqp] using hn))
                            (fun hz' => .inr (hzb2 hz'))⟩,
                      fun z iz nz ez ps hzS hzp hiz him => by
                        obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzp] using hiz) him
                        exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb2 (hq q hqm).2⟩⟩,
                      hchain.out_fld,
                      fun w iw nw ew ps hwS hiw him q hq => by
                        have hwy : w ≠ y := fun e => by subst e; exact hwS hchain.mem_p
                        exact hchain.out_back w iw nw ew ps hwS (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him q hq,
                      fun z iz e b hzS hiz him => by
                        by_cases ezy : z = y
                        · subst ezy; exact .self
                        · exact hzb2 (hchain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, ezy] using hiz) him)⟩
                  have hdrop2 : Γ_out₂.DropsTo (Γ_.set y ((Mode.obj? (n1 - 1) b1).map ({ mode := ·, ty := ty1, ctor? := c1 }))) := by
                    intro z; show DropPt _ _
                    by_cases ezy : z = y
                    · subst ezy; simp only [Γ_out₂, RcCtx.set, ↓reduceIte, hmo1, Option.map_some]
                      rcases hbp with rfl | ⟨_, rfl⟩
                      · exact dropPt_obj_same htyp hctp (fun h => by cases h)
                      · have hpos : 0 < n1 - 1 := by
                          simp only [obj?_eq, and_true] at hmo1; split at hmo1 <;> cases hmo1; omega
                        exact dropPt_obj_unback htyp hctp (fun h => by cases h) hpos
                    · simp only [Γ_out₂, RcCtx.set, ezy, ↓reduceIte]; exact hdrop z
                  have hp_n0n2 : ∀ ip e, Γ_out₂ y = some ip → ip.mode ≠ .obj 0 e none := by
                    intro ip e hip hm
                    simp only [Γ_out₂, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
                    simp only [Mode.obj.injEq] at hm; obtain ⟨h0, -, hbn⟩ := hm
                    rw [h0, hbn] at hmo0; simp [obj?_eq] at hmo0
                  exact .cover htok hfl hfld harg_out hcons_out hwf_out2
                    (ih hwf_out2 (fun w hw => htok_none w (disj_of_consumeArg hdisj_out hcons_out w hw))
                      (hchain_X hchain2) (not_nonref_of_consumeArg hcons_out hroot_nn) hp_n0n2 hdrop2 hc)
              · cases hcons
    · have hp1_eq : Γ_ p = Γ₂ p := (consumeArg_ne hcons (Ne.symm eyp)).symm
      have hp1_nn : Γ_ p ≠ none := hp1_eq ▸ hp2_nn
      have hp1_nt : ∀ ip, Γ_ p = some ip → ip.mode ≠ .token := fun ip hip => hp2_nt ip (hp1_eq ▸ hip)
      let Γ_b := Γ_.set p (bumpOptInfo (Γ_ p))
      let Γ₂_b := Γ₂.set p (bumpOptInfo (Γ₂ p))
      have ha_b : CancelAlive p S Γ_out Γ_b X_ :=
        ⟨hwf_out, hdisj_out, hchain,
          by simp only [Γ_b, RcCtx.set, ↓reduceIte]; exact bump_to_cancelAtAlive (hdrop p) hp1_nn hp1_nt,
          fun z hzp => by simp only [Γ_b, RcCtx.set, hzp, ↓reduceIte]; exact hdrop z⟩
      have hcons_b : Γ_b.consumeArg (.fvar y) = some Γ₂_b := by
        have hby : Γ_b y = Γ_ y := by simp [Γ_b, RcCtx.set, eyp]
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
        rw [hby]
        cases h1y : Γ_ y with
        | none => rw [h1y] at hcons; cases hcons
        | some iy =>
          rw [h1y] at hcons; rcases iy with ⟨my, tyy, cy⟩
          cases my with
          | nonref | persistent => cases hcons; rfl
          | token => cases hcons
          | obj ny ey by_ =>
            simp only at hcons ⊢; split at hcons
            · rename_i hny; simp only [hny, ↓reduceIte, Option.some.injEq] at hcons ⊢
              funext w; by_cases ewp : w = p
              · subst ewp; simp [Γ₂_b, Γ_b, RcCtx.set, Ne.symm eyp, ← hcons]
              · by_cases ewy : w = y
                · subst ewy; simp [Γ₂_b, Γ_b, RcCtx.set, eyp, ← hcons]
                · simp [Γ₂_b, Γ_b, RcCtx.set, ewp, ewy, ← hcons]
            · cases hcons
      have hwf₂_b : Γ₂_b.WF := by
        intro w iw nw ew ps hw hwm q hq
        have hlive_q : ∀ jq, Γ₂ q = some jq → jq.IsLive → ¬ IsIgnoredTy jq.ty →
            ∃ j, Γ₂_b q = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty := by
          intro jq hjq hjql hjqig
          by_cases eqp : q = p
          · subst eqp; simp only [Γ₂_b, RcCtx.set, ↓reduceIte, hjq, bumpOptInfo, Option.map_some]
            rcases jq with ⟨mq, tyq, cq⟩
            cases mq with
            | token => exact hjql.elim
            | nonref | persistent | obj _ _ _ => exact ⟨_, rfl, trivial, hjqig⟩
          · exact ⟨jq, by simp [Γ₂_b, RcCtx.set, eqp, hjq], hjql, hjqig⟩
        by_cases ewp : w = p
        · subst ewp; simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hw
          cases h2p : Γ₂ w with
          | none => rw [h2p] at hw; cases hw
          | some ip2 =>
            rw [h2p] at hw; simp only [bumpOptInfo, Option.map_some, Option.some.injEq] at hw
            subst hw; rcases ip2 with ⟨mp2, typ2, cp2⟩
            cases mp2 with
            | nonref | persistent | token => cases hwm
            | obj np2 ep2 bp2 =>
              simp only [Mode.obj.injEq] at hwm; obtain ⟨-, -, hps_eq⟩ := hwm; subst hps_eq
              obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w _ np2 ep2 ps h2p rfl q hq
              exact hlive_q jq hjq hjql hjqig
        · simp only [Γ₂_b, RcCtx.set, ewp, ↓reduceIte] at hw
          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w iw nw ew ps hw hwm q hq
          exact hlive_q jq hjq hjql hjqig
      obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, hcons_out, hwf_out2, -, harg_fn, hs_b⟩ :=
        cancelState_consume eyp (.inl ha_b) hcons_b hwf₂_b
      have harg_b : Γ_b.ArgObj (.fvar y) := by
        obtain ⟨iy, hiy, hobj⟩ := harg; exact ⟨iy, by simp [Γ_b, RcCtx.set, eyp, hiy], hobj⟩
      rcases cancelState_cover_X htok hs_b with ha2 | hd2
      · have hdrop2 : Γ_out₂.DropsTo Γ₂ := by
          intro z; show DropPt _ _
          by_cases ezp : z = p
          · subst ezp
            have hat2 := ha2.at_p; simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hat2
            cases hp0 : Γ_out₂ z with
            | none => rw [hp0] at hat2; exact hat2.elim
            | some ip0 =>
              rw [hp0] at hat2
              cases h2p : Γ₂ z with
              | none => exact absurd h2p hp2_nn
              | some ip2 =>
                rw [h2p] at hat2; rcases ip0 with ⟨mp0, typ0, cp0⟩; rcases ip2 with ⟨mp2, typ2, cp2⟩
                cases mp0 with
                | token => exact hat2.elim
                | nonref =>
                  cases mp2 with
                  | nonref => exact hat2
                  | persistent => exact hat2
                  | token => exact absurd rfl (hp2_nt _ h2p)
                  | obj n2 e2 b2 =>
                    simp only [bumpOptInfo, Option.map_some] at hat2
                    have hdp_orig := hdrop z; rw [hp1_eq, h2p] at hdp_orig
                    have hpos_if : b2 = none → 0 < n2 := by
                      intro hbn; subst hbn
                      cases hp_o : Γ_out z with
                      | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                      | some ip_o =>
                        rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                        cases mo with
                        | nonref => exact hdp_orig.2.2.2.2 rfl
                        | obj no eo bo =>
                          obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                          rcases hbo with rfl | ⟨hpos, -⟩
                          · cases n2 with
                            | zero => exact absurd rfl (hp_n0n _ eo hp_o)
                            | succ _ => omega
                          · exact hpos
                        | persistent | token => exact hdp_orig.2.2.elim
                    have he2_f : e2 = false := by
                      cases hp_o : Γ_out z with
                      | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                      | some ip_o =>
                        rw [hp_o] at hdp_orig
                        have hd_p := hdt_pre z; rw [hp_o] at hd_p
                        rw [consumeArg_ne hcons_out (Ne.symm eyp)] at hp0; rw [hp0] at hd_p
                        rcases ip_o with ⟨mo, _, _⟩
                        cases mo with
                        | nonref => exact hdp_orig.2.2.2.1
                        | _ => exact hd_p.2.2.elim
                    subst he2_f
                    exact dropPt_nonref_obj hat2.1 hat2.2.1 hat2.2.2.1 hpos_if
                | persistent =>
                  cases mp2 with
                  | persistent => exact ⟨hat2.1, hat2.2, trivial⟩
                  | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                | obj n0 e0 b0 =>
                  cases mp2 with
                  | obj n2 e2 b2 =>
                    simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                    obtain ⟨hty, hct, hn_eq, he2, hb2⟩ := hat2
                    have hneq : n2 = n0 := by omega
                    subst hneq
                    rcases hb2 with rfl | rfl
                    · exact dropPt_obj_same hty hct he2
                    · have hpos : 0 < n2 := by
                        have hdp_orig := hdrop z; rw [hp1_eq, h2p] at hdp_orig
                        cases hp_o : Γ_out z with
                        | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                        | some ip_o =>
                          rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                          cases mo with
                          | nonref => exact hdp_orig.2.2.2.2 rfl
                          | obj no eo bo =>
                            obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                            rcases hbo with rfl | ⟨hpos, -⟩
                            · cases n2 with
                              | zero => exact absurd rfl (hp_n0n _ eo hp_o)
                              | succ _ => omega
                            · exact hpos
                          | persistent | token => exact hdp_orig.2.2.elim
                      exact dropPt_obj_unback hty hct he2 hpos
                  | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
          · have hdz := ha2.off_p z ezp; simpa [Γ₂_b, RcCtx.set, ezp] using hdz
        have hp_n0n2 : ∀ ip e, Γ_out₂ p = some ip → ip.mode ≠ .obj 0 e none := by
          intro ip e hip hm
          rw [consumeArg_ne hcons_out (Ne.symm eyp)] at hip
          have hdp := hdt_pre p; rw [hip] at hdp
          cases hp_o : Γ_out p with
          | none => rw [hp_o] at hdp; exact hdp.elim
          | some ip_o =>
            rw [hp_o] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm] at hmd
            rcases ip_o with ⟨mo, _, _⟩
            cases mo with
            | nonref => exact absurd (hmd.2.2 rfl) (by omega)
            | persistent | token => exact hmd.elim
            | obj no eo bo =>
              obtain ⟨rfl, -, hbo⟩ := hmd
              rcases hbo with h | ⟨hpos, -⟩
              · exact hp_n0n _ eo hp_o (by rw [← h])
              · omega
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.cover htok hfl hfld (harg_fn harg_b) hcons_out hwf_out2
            (ih ha2.wf_out ha2.disj_out ha2.chain
              (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
              hp_n0n2 hdrop2 hc))
      · obtain ⟨ip_b, eb, hpb, hpm_b⟩ := hd2.in_p_one
        simp only [Γ₂_b, RcCtx.set, ↓reduceIte] at hpb
        cases h2p : Γ₂ p with
        | none => exact absurd h2p hp2_nn
        | some ip2 =>
          rw [h2p] at hpb; simp only [bumpOptInfo, Option.map_some, Option.some.injEq] at hpb
          subst hpb; rcases ip2 with ⟨mp2, _, _⟩
          cases mp2 with
          | nonref | persistent | token => cases hpm_b
          | obj n2 e2 b2 =>
            simp only [Mode.obj.injEq] at hpm_b
            obtain ⟨hn0, -, hbn⟩ := hpm_b; subst hbn
            have hn2 : n2 = 0 := by omega
            subst hn2
            have hdp_orig := hdrop p; rw [hp1_eq, h2p] at hdp_orig
            cases hp_o : Γ_out p with
            | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
            | some ip_o =>
              rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
              cases mo with
              | nonref => exact absurd (hdp_orig.2.2.2.2 rfl) (by omega)
              | persistent | token => exact hdp_orig.2.2.elim
              | obj no eo bo =>
                obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                rcases hbo with h | ⟨hpos, -⟩
                · exact (hp_n0n _ eo hp_o (by rw [← h])).elim
                · omega
  | @reback J_ Γ_ X_ z q j iz nz ez bz iq nq eq_ c_ hfld hzq hz hzm hq hqm hig hk' ih =>
    have htp : X_.toks p = none := hchain.noTok p hchain.mem_p
    have hp1_nn : Γ_ p ≠ none := fun h => by
      have hp2 : (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) p = none := by
        by_cases epz : p = z
        · subst epz; rw [h] at hz; cases hz
        · simpa [RcCtx.set, epz] using h
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp (.inl hp2) hk'
    have hp1_nt : ∀ ip, Γ_ p = some ip → ip.mode ≠ .token := fun ip hip hm => by
      have hp2 : ∃ ip', (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) p = some ip' ∧ ip'.mode = .token := by
        by_cases epz : p = z
        · subst epz; rw [hip, Option.some.injEq] at hz; subst hz; rw [hm] at hzm; cases hzm
        · exact ⟨ip, by simpa [RcCtx.set, epz] using hip, hm⟩
      rw [← hc] at hk'; exact no_inc_of_none_or_token htp (.inr hp2) hk'
    let Γ_b := Γ_.set p (bumpOptInfo (Γ_ p))
    have ha_b : CancelAlive p S Γ_out Γ_b X_ :=
      ⟨hwf_out, hdisj_out, hchain,
        by simp only [Γ_b, RcCtx.set, ↓reduceIte]; exact bump_to_cancelAtAlive (hdrop p) hp1_nn hp1_nt,
        fun w hwp => by simp only [Γ_b, RcCtx.set, hwp, ↓reduceIte]; exact hdrop w⟩
    -- Notice `q = p` is possible when `z ∈ S \ {p}`, in which case `Γ_b q` has `nq + 1`!
    by_cases ezp : z = p
    · subst ezp
      have hqp : q ≠ z := Ne.symm hzq
      have hq_b : Γ_b q = some iq := by simp [Γ_b, RcCtx.set, hqp, hq]
      have hz_b : Γ_b z = some { iz with mode := .obj (nz + 1) ez bz } := by
        simp only [Γ_b, RcCtx.set, ↓reduceIte, hz, bumpOptInfo, Option.map_some]
        rcases iz with ⟨miz, tyiz, ciz⟩; simp only at hzm; subst hzm; rfl
      obtain ⟨Γ_out', hs', hnn_fn, (hwrap : RcTypedTok Sigs_ retTy rl? J_ Γ_out' X_ (.dec root 1 dchk1 false dobjs1? rest h2) → _)⟩ :=
        cancelState_reback (.inl ha_b) hfld hzq hz_b rfl hq_b hqm hig
      rcases hs' with ha2 | hd2
      · have hdrop2 : Γ_out'.DropsTo (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) := by
          intro w; show DropPt _ _
          by_cases ewz : w = z
          · subst ewz
            have hat2 := ha2.at_p; simp only [RcCtx.set, ↓reduceIte] at hat2 ⊢
            cases hp0 : Γ_out' w with
            | none => rw [hp0] at hat2; exact hat2.elim
            | some ip0 =>
              rw [hp0] at hat2; rcases ip0 with ⟨mp0, _, _⟩
              cases mp0 with
              | token | persistent => exact hat2.elim
              | nonref => exact dropPt_nonref_obj hat2.1 hat2.2.1 hat2.2.2.1 (fun h => by cases h)
              | obj n0 e0 b0 =>
                obtain ⟨hty, hct, hneq, he2, hb2⟩ := hat2
                have hne : nz = n0 := by omega
                subst hne
                rcases hb2 with rfl | hnone
                · exact dropPt_obj_same hty hct (fun h => by cases h)
                · cases hnone
          · have hdw := ha2.off_p w ewz; simpa [Γ_b, RcCtx.set, ewz] using hdw
        have hp_n0n2 : ∀ ip e, Γ_out' z = some ip → ip.mode ≠ .obj 0 e none := by
          intro ip e hip hm
          have hat2 := ha2.at_p; rw [hip] at hat2; simp only [RcCtx.set, ↓reduceIte] at hat2
          rcases ip with ⟨mp, _, _⟩; simp only at hm; subst hm
          rcases hat2.2.2.2.2 with h | h <;> cases h
        exact hwrap (ih ha2.wf_out ha2.disj_out ha2.chain (hnn_fn root hroot_nn) hp_n0n2 hdrop2 hc)
      · exact absurd hd2.in_p_one (by rintro ⟨ip, e, hp, hm⟩; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hp; subst hp; cases hm)
    · by_cases hzS : z ∈ S
      · -- `z ∈ S, z ≠ p`: `q = p` and `Γ_out z` already has `some [p]` (by `in_fld`), so `Γ_out` is unchanged!
        obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS ezp hfld
        have eqp : q = p := by
          by_cases h : q = p
          · exact h
          · rcases hqzb h with hqn | hqzb'
            · have hdq := hdrop q; rw [hqn, hq] at hdq; exact hdq.elim
            · obtain ⟨jq, eq', ps', hjq, hjqm⟩ := zeroBackedBy_mode_of_ne hqzb' h
              have hdq := hdrop q; rw [hjq, hq] at hdq
              obtain ⟨-, -, hmd⟩ := hdq; rw [hjqm, hqm] at hmd
              rcases hmd.2.2 with heq | ⟨hpos, -⟩
              · cases heq
              · omega
        subst eqp
        have hdrop2 : Γ_out.DropsTo (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) := by
          intro w; show DropPt _ _
          by_cases ewz : w = z
          · subst ewz; simp only [RcCtx.set, ↓reduceIte]
            have hdz := hdrop w; rw [hz] at hdz
            cases hzw : Γ_out w with
            | none => rw [hzw] at hdz; exact hdz.elim
            | some iz0 =>
              rw [hzw] at hdz; obtain ⟨hty, hct, hmd⟩ := hdz; rw [hzm] at hmd
              rcases iz0 with ⟨mz0, ty0, c0⟩
              cases mz0 with
              | token | persistent => exact hmd.elim
              | nonref => exact dropPt_nonref_obj hty hct hmd.1 (fun h => by cases h)
              | obj nz0 ez0 bz0 =>
                have hbz0 : bz0 = some [q] := hzb _ nz0 ez0 bz0 hzw rfl
                subst hbz0; obtain ⟨rfl, -, -⟩ := hmd
                exact dropPt_obj_same hty hct (fun h => by cases h)
          · simp only [RcCtx.set, ewz, ↓reduceIte]; exact hdrop w
        exact ih hwf_out hdisj_out hchain hroot_nn hp_n0n hdrop2 hc
      · -- `z ∉ S`: `q ∉ S` (so `q ≠ p`), delegate to `cancelState_reback` on `Γ_b`!
        have hqS : q ∉ S := hchain.out_fld z q j hzS hfld
        have hqp : q ≠ p := fun e => by subst e; exact hqS hchain.mem_p
        have hz_b : Γ_b z = some iz := by simp [Γ_b, RcCtx.set, ezp, hz]
        have hq_b : Γ_b q = some iq := by simp [Γ_b, RcCtx.set, hqp, hq]
        obtain ⟨Γ_out', hs', hnn_fn, (hwrap : RcTypedTok Sigs_ retTy rl? J_ Γ_out' X_ (.dec root 1 dchk1 false dobjs1? rest h2) → _)⟩ :=
          cancelState_reback (.inl ha_b) hfld hzq hz_b hzm hq_b hqm hig
        rcases hs' with ha2 | hd2
        · have hdrop2 : Γ_out'.DropsTo (Γ_.set z (some { iz with mode := .obj nz false (some [q]) })) := by
            intro w; show DropPt _ _
            by_cases ewp : w = p
            · subst ewp
              have hat2 := ha2.at_p; simp only [Γ_b, RcCtx.set, Ne.symm ezp, ↓reduceIte] at hat2
              simp only [RcCtx.set, Ne.symm ezp, ↓reduceIte]
              cases hp0 : Γ_out' w with
              | none => rw [hp0] at hat2; exact hat2.elim
              | some ip0 =>
                rw [hp0] at hat2
                cases h1p : Γ_ w with
                | none => exact absurd h1p hp1_nn
                | some ip1 =>
                  rw [h1p] at hat2; rcases ip0 with ⟨mp0, _, _⟩; rcases ip1 with ⟨mp1, _, _⟩
                  cases mp0 with
                  | token => exact hat2.elim
                  | nonref =>
                    cases mp1 with
                    | nonref => exact hat2
                    | persistent => exact hat2
                    | token => exact absurd rfl (hp1_nt _ h1p)
                    | obj n1 e1 b1 =>
                      have hdp_orig := hdrop w; rw [h1p] at hdp_orig
                      cases hp_o : Γ_out w with
                      | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                      | some ip_o =>
                        rw [hp_o] at hdp_orig
                        simp only [bumpOptInfo, Option.map_some] at hat2
                        rcases ip_o with ⟨mo, _, _⟩
                        cases mo with
                        | nonref =>
                          have he1_f : e1 = false := hdp_orig.2.2.2.1; subst he1_f
                          exact dropPt_nonref_obj hat2.1 hat2.2.1 hat2.2.2.1 hdp_orig.2.2.2.2
                        | obj _ _ _ | persistent | token =>
                          exact absurd rfl (hnn_fn w (fun i0 h0 => by rw [hp_o, Option.some.injEq] at h0; subst h0; intro h; cases h) _ hp0)
                  | persistent =>
                    cases mp1 with
                    | persistent => exact ⟨hat2.1, hat2.2, trivial⟩
                    | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                  | obj n0 e0 b0 =>
                    cases mp1 with
                    | obj n1 e1 b1 =>
                      simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                      obtain ⟨hty, hct, hn_eq, he1, hb1⟩ := hat2
                      have hne : n1 = n0 := by omega
                      subst hne
                      rcases hb1 with rfl | rfl
                      · exact dropPt_obj_same hty hct he1
                      · have hpos : 0 < n1 := by
                          have hdp_orig := hdrop w; rw [h1p] at hdp_orig
                          cases hp_o : Γ_out w with
                          | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                          | some ip_o =>
                            rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                            cases mo with
                            | nonref => exact hdp_orig.2.2.2.2 rfl
                            | obj no eo bo =>
                              obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                              rcases hbo with rfl | ⟨hpos, -⟩
                              · cases n1 with | zero => exact absurd rfl (hp_n0n _ eo hp_o) | succ _ => omega
                              · exact hpos
                            | persistent | token => exact hdp_orig.2.2.elim
                        exact dropPt_obj_unback hty hct he1 hpos
                    | _ => simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
            · have hdw := ha2.off_p w ewp
              by_cases ewz : w = z
              · subst ewz; simpa [RcCtx.set] using hdw
              · simpa [Γ_b, RcCtx.set, ewp, ewz] using hdw
          have hp_n0n2 : ∀ ip e, Γ_out' p = some ip → ip.mode ≠ .obj 0 e none := by
            intro ip e hip hm
            have hat2 := ha2.at_p; rw [hip] at hat2
            simp only [Γ_b, RcCtx.set, Ne.symm ezp, ↓reduceIte] at hat2
            cases h1p : Γ_ p with
            | none => exact absurd h1p hp1_nn
            | some ip1 =>
              rw [h1p] at hat2; rcases ip with ⟨mp, _, _⟩; simp only at hm; subst hm
              rcases ip1 with ⟨mp1, _, _⟩
              cases mp1 with
              | nonref | persistent | token => exact hat2.elim
              | obj n1 e1 b1 =>
                simp only [bumpOptInfo, Option.map_some, CancelAtAlive] at hat2
                obtain ⟨-, -, hn0, -, hb1⟩ := hat2
                have hn1 : n1 = 0 := by omega
                subst hn1
                have hb1' : b1 = none := by rcases hb1 with h | h <;> exact h
                subst hb1'
                have hdp_orig := hdrop p; rw [h1p] at hdp_orig
                cases hp_o : Γ_out p with
                | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
                | some ip_o =>
                  rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                  cases mo with
                  | nonref => exact absurd (hdp_orig.2.2.2.2 rfl) (by omega)
                  | persistent | token => exact hdp_orig.2.2.elim
                  | obj no eo bo =>
                    obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                    rcases hbo with h | ⟨hpos, -⟩
                    · exact hp_n0n _ eo hp_o (by rw [← h])
                    · omega
          exact hwrap (ih ha2.wf_out ha2.disj_out ha2.chain (hnn_fn root hroot_nn) hp_n0n2 hdrop2 hc)
        · obtain ⟨ip_b, eb, hpb, hpm_b⟩ := hd2.in_p_one
          simp only [Γ_b, RcCtx.set, Ne.symm ezp, ↓reduceIte] at hpb
          cases h1p : Γ_ p with
          | none => exact absurd h1p hp1_nn
          | some ip1 =>
            rw [h1p] at hpb; simp only [bumpOptInfo, Option.map_some, Option.some.injEq] at hpb
            subst hpb; rcases ip1 with ⟨mp1, _, _⟩
            cases mp1 with
            | nonref | persistent | token => cases hpm_b
            | obj n1 e1 b1 =>
              simp only [Mode.obj.injEq] at hpm_b; obtain ⟨hn0, -, hbn⟩ := hpm_b; subst hbn
              have hn1 : n1 = 0 := by omega
              subst hn1
              have hdp_orig := hdrop p; rw [h1p] at hdp_orig
              cases hp_o : Γ_out p with
              | none => rw [hp_o] at hdp_orig; exact hdp_orig.elim
              | some ip_o =>
                rw [hp_o] at hdp_orig; rcases ip_o with ⟨mo, _, _⟩
                cases mo with
                | nonref => exact absurd (hdp_orig.2.2.2.2 rfl) (by omega)
                | persistent | token => exact hdp_orig.2.2.elim
                | obj no eo bo =>
                  obtain ⟨-, -, rfl, -, hbo⟩ := hdp_orig
                  rcases hbo with h | ⟨hpos, -⟩
                  · exact (hp_n0n _ eo hp_o (by rw [← h])).elim
                  · omega
  | @inc J_ Γ_ X_ x_ n_ ichk_ ipers_ k_ _ ip m_ hx hm _ _ _ _ hk' _ =>
    cases hc
    have hat : CancelAtAlive (Γ_out p) ((Γ_.set p (some { ip with mode := m_ })) p) := by
      have hdp := hdrop p; rw [hx] at hdp
      simp only [RcCtx.set, ↓reduceIte]
      cases hp0 : Γ_out p with
      | none => rw [hp0] at hdp; exact hdp.elim
      | some ip0 =>
        rw [hp0] at hdp; obtain ⟨hty, hct, hmd⟩ := hdp
        rcases ip0 with ⟨mp0, typ0, cp0⟩; rcases ip with ⟨mp1, typ1, cp1⟩
        cases mp0 with
        | token =>
          cases mp1 with
          | token => exact hm.elim
          | _ => exact hmd.elim
        | nonref =>
          cases mp1 with
          | token => exact hm.elim
          | nonref => obtain ⟨-, -, rfl⟩ := hm; exact ⟨hty, hct, trivial⟩
          | persistent => subst hm; exact ⟨hty, hct, hmd⟩
          | obj n1 e1 b1 =>
            subst hm; exact dropPt_nonref_obj hty hct hmd.1 (fun _ => by omega)
        | persistent =>
          cases mp1 with
          | persistent => subst hm; exact ⟨hty, hct⟩
          | _ => exact hmd.elim
        | obj n0 e0 b0 =>
          cases mp1 with
          | obj n1 e1 b1 =>
            subst hm; obtain ⟨rfl, -, hb⟩ := hmd
            exact ⟨hty, hct, rfl, (fun h => by cases h), by rcases hb with rfl | ⟨-, rfl⟩; exact .inl rfl; exact .inr rfl⟩
          | _ => exact hmd.elim
    have ha : CancelAlive p S Γ_out (Γ_.set p (some { ip with mode := m_ })) X_ :=
      ⟨hwf_out, hdisj_out, hchain, hat, fun z hzp => by simp only [RcCtx.set, hzp, ↓reduceIte]; exact hdrop z⟩
    exact cancelState_phaseA hrootS hroot_nn (.inl ha) hk'
  | _ => cases hc

/-- **Lemma 7** (`cancel_inc_dec_dec`): cancels `inc p 1; dec root 1; dec p 1` into `dec root 1`
when `S` is a closed fresh chain rooted at `p`, `root ∉ S`, `Γ root ≠ .nonref`, and `Γ p ≠ .obj 0 _ none`. -/
private theorem cancel_inc_dec_dec {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root : FVarId} {S : List FVarId} {Γ : RcCtx} {X : TokCtx}
    {ichk dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat} {rest : Code .impure} {h1 h2 h3}
    (hwf : Γ.WF) (hdisj : Disj Γ X) (hchain : ChainIn Γ X p S)
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ p = some ip → ip.mode ≠ .obj 0 e none)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ X
      (.inc p 1 ichk false (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1)) :
    RcTypedTok Sigs_ retTy rl? J Γ X (.dec root 1 dchk1 false dobjs1? rest h2) :=
  cancel_inc_dec_dec_aux hwf hdisj hchain hrootS hroot_nn hp_n0n (.refl _) hk

/-! ## Composition invariants: `RefNotIgnored`, `JFilter`, `NotInBinders`, `WF` -/

private def RefNotIgnored (Γ : RcCtx) : Prop :=
  ∀ x i, Γ x = some i → i.IsRef → ¬ IsIgnoredTy i.ty

private def JRefNotIgnored (J : RcJCtxTok) : Prop :=
  ∀ j ji, J j = some ji → RefNotIgnored ji.ctx

private noncomputable def JFilter (J : RcJCtxTok) : RcJCtxTok :=
  letI := Classical.propDecidable
  fun j => match J j with
    | some ji => if RefNotIgnored ji.ctx then some ji else none
    | none => none

private theorem rni_of_drops {Γ Γ' : RcCtx} (hrni : RefNotIgnored Γ) (hd : Γ.DropsTo Γ') :
    RefNotIgnored Γ' := by
  intro x i' hx' href'
  have hdx := hd x; rw [hx'] at hdx
  cases hx : Γ x with
  | none => rw [hx] at hdx; exact hdx.elim
  | some i =>
    rw [hx] at hdx; obtain ⟨hty, -, hmd⟩ := hdx
    rw [hty]
    rcases i with ⟨m, ty, c⟩; rcases i' with ⟨m', ty', c'⟩
    cases m with
    | nonref =>
      cases m' with
      | nonref | token => exact False.elim href'
      | persistent => exact not_ignored_of_possibleRef hmd
      | obj _ _ _ => exact not_ignored_of_possibleRef hmd.1
    | persistent => exact hrni x _ hx trivial
    | obj _ _ _ => exact hrni x _ hx trivial
    | token => cases m' <;> first | exact hmd.elim | exact False.elim href'

private theorem rni_of_set_none {Γ : RcCtx} {x : FVarId} (hrni : RefNotIgnored Γ) :
    RefNotIgnored (Γ.set x none) := by
  intro y i hy href
  by_cases e : y = x
  · subst e; simp [RcCtx.set] at hy
  · exact hrni y i (by simpa [RcCtx.set, e] using hy) href

private theorem rni_of_set_some {Γ : RcCtx} {x : FVarId} {ix : VarInfo}
    (hrni : RefNotIgnored Γ) (hx : ix.IsRef → ¬ IsIgnoredTy ix.ty) :
    RefNotIgnored (Γ.set x (some ix)) := by
  intro y i hy href
  by_cases e : y = x
  · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hy; subst hy; exact hx href
  · exact hrni y i (by simpa [RcCtx.set, e] using hy) href

private theorem rni_of_bind {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hrni : RefNotIgnored Γ) : RefNotIgnored (Γ.bind x ty m c) := by
  unfold RcCtx.bind
  refine rni_of_set_some hrni fun href => ?_
  by_cases hpr : ty.isPossibleRef = true
  · exact not_ignored_of_possibleRef hpr
  · simp [hpr, VarInfo.IsRef] at href

private theorem rni_of_consumeN {Γ Γ' : RcCtx} {x : FVarId} {n : Nat}
    (hrni : RefNotIgnored Γ) (hc : Γ.consumeN x n = some Γ') : RefNotIgnored Γ' := by
  simp only [RcCtx.consumeN] at hc
  cases hx : Γ x with
  | none => rw [hx] at hc; cases hc
  | some ix =>
    rw [hx] at hc; rcases ix with ⟨m, ty, c⟩
    cases m with
    | nonref | persistent => cases hc; exact hrni
    | token => cases hc
    | obj k e b =>
      simp only at hc; split at hc
      · cases hc
        cases hmo : Mode.obj? (k - n) b with
        | none => exact rni_of_set_none hrni
        | some m' => exact rni_of_set_some hrni fun _ => hrni x ⟨.obj k e b, ty, c⟩ hx trivial
      · cases hc

private theorem rni_of_consumeArg {Γ Γ' : RcCtx} {a : Arg .impure}
    (hrni : RefNotIgnored Γ) (hc : Γ.consumeArg a = some Γ') : RefNotIgnored Γ' := by
  cases a with
  | fvar x => exact rni_of_consumeN hrni hc
  | _ => cases hc; exact hrni

private theorem rni_of_consumeArgs {Γ' : RcCtx} :
    ∀ {as : List (Arg .impure)} {Γ : RcCtx},
      RefNotIgnored Γ → Γ.consumeArgs as = some Γ' → RefNotIgnored Γ'
  | [], _, hrni, hc => by cases hc; exact hrni
  | a :: as, Γ, hrni, hc => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
    obtain ⟨Γ₁, h1, h2⟩ := hc
    exact rni_of_consumeArgs (rni_of_consumeArg hrni h1) h2

private theorem rni_of_consumeArgsWith {Γ' : RcCtx} :
    ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ : RcCtx},
      RefNotIgnored Γ → Γ.consumeArgsWith ps as = some Γ' → RefNotIgnored Γ'
  | [], [], _, hrni, hc => by cases hc; exact hrni
  | p :: ps, a :: as, Γ, hrni, hc => by
    simp only [RcCtx.consumeArgsWith] at hc
    split at hc
    · simp only [Option.bind_eq_bind, Option.bind_some] at hc
      exact rni_of_consumeArgsWith hrni hc
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨Γ₁, h1, h2⟩ := hc
      exact rni_of_consumeArgsWith (rni_of_consumeArg hrni h1) h2
  | [], _ :: _, _, hrni, hc => by cases hc; exact hrni
  | _ :: _, [], _, hrni, hc => by cases hc; exact hrni

private theorem rni_of_bindParams {backs : FVarId → List FVarId} :
    ∀ {ps : List (Param .impure)} {Γ : RcCtx}, RefNotIgnored Γ → RefNotIgnored (Γ.bindParams backs ps)
  | [], _, hrni => hrni
  | p :: ps, Γ, hrni => by
    unfold RcCtx.bindParams
    exact rni_of_bindParams (rni_of_bind hrni)

private theorem rni_of_unexcl {Γ : RcCtx} (hrni : RefNotIgnored Γ) : RefNotIgnored Γ.unexcl := by
  intro x i hx href
  simp only [RcCtx.unexcl] at hx
  cases h0 : Γ x with
  | none => rw [h0] at hx; cases hx
  | some i0 =>
    rw [h0] at hx; rcases i0 with ⟨m0, ty0, c0⟩
    cases m0 with
    | obj n0 e0 b0 => cases hx; exact hrni x ⟨.obj n0 e0 b0, ty0, c0⟩ h0 trivial
    | persistent => cases hx; exact hrni x ⟨.persistent, ty0, c0⟩ h0 trivial
    | nonref => cases hx; exact False.elim href
    | token => cases hx; exact False.elim href

private theorem rni_of_letTyped {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure}
    (hrni : RefNotIgnored Γ) (hl : LetTyped S Γ x ty v Γ') : RefNotIgnored Γ' := by
  cases hl with
  | lit _ | erased _ | unbox _ _ _ _ | uproj _ _ _ | sproj _ _ _ | oproj _ _ _ | box _ _ _ _ _ =>
    exact rni_of_bind hrni
  | ctor _ _ _ _ hcons =>
    exact rni_of_bind (rni_of_consumeArgs hrni hcons)
  | pap _ _ _ hcons =>
    exact rni_of_bind (rni_of_consumeArgs hrni hcons)
  | const _ _ _ => exact rni_of_bind (rni_of_unexcl hrni)
  | fap _ _ _ _ _ _ _ _ hcons _ _ | fapDerived _ _ _ _ _ _ _ _ hcons _ _ _ _ =>
    exact rni_of_bind (rni_of_unexcl (rni_of_consumeArgsWith hrni hcons))
  | ap _ _ _ hcons1 hcons2 _ =>
    exact rni_of_bind (rni_of_unexcl (rni_of_consumeArgs (rni_of_consumeN hrni hcons1) hcons2))
  | reset _ _ _ hcons => exact rni_of_bind (rni_of_consumeN hrni hcons)
  | reuse _ _ _ _ _ _ _ hcons => exact rni_of_bind (rni_of_consumeArgs (rni_of_set_none hrni) hcons)

private theorem rni_of_refine {Γ : RcCtx} {x : FVarId} {info : CtorInfo}
    (hrni : RefNotIgnored Γ) : RefNotIgnored (Γ.refine x info) := by
  unfold RcCtx.refine
  cases hx : Γ x with
  | none => exact hrni
  | some ix =>
    rcases ix with ⟨m, ty, c⟩
    cases m with
    | nonref => exact hrni
    | _ =>
      refine rni_of_set_some hrni fun href => ?_
      by_cases hr : info.isRef = true
      · simp only [hr, ↓reduceIte] at href; exact hrni x ⟨_, ty, c⟩ hx href
      · simp [hr, VarInfo.IsRef] at href

private theorem rni_of_transfer {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)}
    (hrni : RefNotIgnored Γ) : RefNotIgnored (RcCtx.transfer Γ x ts) := by
  intro y i hy href
  simp only [RcCtx.transfer] at hy
  split at hy
  · cases hy
  · cases h0 : Γ y with
    | none => rw [h0] at hy; cases hy
    | some iy =>
      rw [h0] at hy; rcases iy with ⟨m, ty, c⟩
      cases m with
      | obj n0 e0 b0 =>
        simp only at hy; split at hy
        · cases hy; exact hrni y ⟨.obj n0 e0 b0, ty, c⟩ h0 trivial
        · cases hy; exact hrni y ⟨.obj n0 e0 b0, ty, c⟩ h0 trivial
      | nonref => cases hy; exact False.elim href
      | persistent => cases hy; exact hrni y ⟨.persistent, ty, c⟩ h0 trivial
      | token => cases hy; exact False.elim href

private theorem wf_transfer {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)}
    (hwf : Γ.WF)
    (hbk : ∀ z iz m e' ps, Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1)) :
    (RcCtx.transfer Γ x ts).WF := by
  have hlive_q : ∀ q jq, q ≠ x → Γ q = some jq → jq.IsLive → ¬ IsIgnoredTy jq.ty →
      ∃ jq', RcCtx.transfer Γ x ts q = some jq' ∧ jq'.IsLive ∧ ¬ IsIgnoredTy jq'.ty := by
    intro q jq hqx hq hql hqig
    simp only [RcCtx.transfer, hqx, ↓reduceIte, hq]
    rcases jq with ⟨mq, tyq, cq⟩
    cases mq with
    | obj _ _ _ =>
      by_cases hm : q ∈ ts.map (·.1) <;> simp only [hm, ↓reduceIte]
      · exact ⟨_, rfl, trivial, hqig⟩
      · exact ⟨_, rfl, trivial, hqig⟩
    | nonref | persistent => exact ⟨_, rfl, trivial, hqig⟩
    | token => exact hql.elim
  intro z iz nz ez ps hz hzm q hq
  simp only [RcCtx.transfer] at hz
  split at hz
  · cases hz
  · rename_i hzx
    cases hz0 : Γ z with
    | none => rw [hz0] at hz; cases hz
    | some iz0 =>
      rw [hz0] at hz; rcases iz0 with ⟨mz0, tyz0, cz0⟩
      cases mz0 with
      | nonref | persistent | token => cases hz; cases hzm
      | obj mz ez0 bz0 =>
        simp only at hz
        split at hz
        · cases hz; simp only [Mode.obj.injEq] at hzm
          obtain ⟨-, -, hbz⟩ := hzm
          cases bz0 with
          | none => cases hbz
          | some ps0 =>
            simp only [Option.bind_some] at hbz
            split at hbz
            · cases hbz
            · rename_i hxnp; cases hbz
              have hqx : q ≠ x := fun e => by subst e; exact hxnp hq
              obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf z _ mz ez0 ps hz0 rfl q hq
              exact hlive_q q jq hqx hjq hjql hjqig
        · rename_i hnt; cases hz; simp only [Mode.obj.injEq] at hzm
          obtain ⟨-, -, rfl⟩ := hzm
          have hqx : q ≠ x := fun e => by subst e; exact hnt (hbk z _ mz ez0 ps hz0 rfl hq)
          obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf z _ mz ez0 ps hz0 rfl q hq
          exact hlive_q q jq hqx hjq hjql hjqig

private theorem bindParams_apply_local {backs : FVarId → List FVarId} :
    ∀ {ps : List (Param .impure)} {Γ : RcCtx} (y : FVarId),
      Γ.bindParams backs ps y = Γ y ∨
      ∃ p ∈ ps, y = p.fvarId ∧ Γ.bindParams backs ps y = some (RcCtx.paramInfo backs p)
  | [], _, _ => .inl rfl
  | p :: ps, Γ, y => by
    rcases bindParams_apply_local (ps := ps) (Γ := Γ.bind p.fvarId p.type (RcCtx.paramMode backs p)) y with h | ⟨p', hp', rfl, h⟩
    · by_cases e : y = p.fvarId
      · subst e; exact .inr ⟨p, List.mem_cons_self, rfl, by simpa [RcCtx.bindParams, RcCtx.bind, RcCtx.set, RcCtx.paramInfo, RcCtx.paramMode] using h⟩
      · exact .inl (by simpa [RcCtx.bindParams, RcCtx.bind, RcCtx.set, RcCtx.paramMode, e] using h)
    · exact .inr ⟨p', List.mem_cons_of_mem _ hp', rfl, h⟩

private theorem wf_bindParams_of_rni {Γ : RcCtx} {backs : FVarId → List FVarId}
    {ps : List (Param .impure)}
    (hwf : Γ.WF) (hfr : ∀ p ∈ ps, Γ p.fvarId = none)
    (hb : ∀ p ∈ ps, p.borrow → ∀ q ∈ backs p.fvarId, ∃ j, Γ q = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty) :
    (Γ.bindParams backs ps).WF := by
  have hkeep : ∀ q j, Γ q = some j → Γ.bindParams backs ps q = some j := by
    intro q j hq
    have hqnm : q ∉ ps.map (·.fvarId) := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨p, hp, rfl⟩ := hm
      rw [hfr p hp] at hq; cases hq
    rw [RcCtx.bindParams_not_mem hqnm]; exact hq
  intro y i n e qs hy hm q hq
  rcases bindParams_apply_local (backs := backs) (ps := ps) (Γ := Γ) y with h | ⟨p, hp, rfl, h⟩
  · rw [h] at hy
    obtain ⟨j, hj, hl, hig⟩ := hwf y i n e qs hy hm q hq
    exact ⟨j, hkeep q j hj, hl, hig⟩
  · rw [h, Option.some.injEq] at hy; subst hy
    simp only [RcCtx.paramInfo, RcCtx.paramMode] at hm
    split at hm
    · split at hm
      · rename_i hbor; simp only [Mode.obj.injEq, Option.some.injEq] at hm
        obtain ⟨-, -, rfl⟩ := hm
        obtain ⟨j, hj, hl, hig⟩ := hb p hp hbor q hq
        exact ⟨j, hkeep q j hj, hl, hig⟩
      · cases hm
    · cases hm

private theorem wf_bodyCtx_of_rni {ji : JInfoTok} (hwf : ji.WF) (hrni : RefNotIgnored ji.ctx) :
    ji.bodyCtx.WF := by
  obtain ⟨hwfc, hps, hbk, hk, -, -, -⟩ := hwf
  cases hK : ji.kind with
  | normal =>
    simp only [JInfoTok.bodyCtx, hK]
    exact wf_bindParams_of_rni hwfc (fun p hp => (hps p hp).1) fun p hp hbor q hq => by
      obtain ⟨j, hj, href, -⟩ := hbk p hp hbor q hq
      exact ⟨j, hj, isLive_of_isRef href, hrni q j hj href⟩
  | reset G =>
    simp only [JInfoTok.KindOk, hK] at hk
    obtain ⟨t, f, hp, -⟩ := hk
    simp only [JInfoTok.bodyCtx, hK, hp]
    exact wf_bind_nonref hwfc (hps f (by simp [hp])).1
  | reuse =>
    simp only [JInfoTok.KindOk, hK] at hk
    obtain ⟨r, hp, -⟩ := hk
    simp only [JInfoTok.bodyCtx, hK, hp]
    exact wf_bind_obj_none hwfc (hps r (by simp [hp])).1

private theorem rni_bodyCtx_of_rni {ji : JInfoTok} (hwf : ji.WF) (hrni : RefNotIgnored ji.ctx) :
    RefNotIgnored ji.bodyCtx := by
  obtain ⟨-, -, -, hk, -, -, -⟩ := hwf
  cases hK : ji.kind with
  | normal => simp only [JInfoTok.bodyCtx, hK]; exact rni_of_bindParams hrni
  | reset G =>
    simp only [JInfoTok.KindOk, hK] at hk; obtain ⟨t, f, hp, -⟩ := hk
    simp only [JInfoTok.bodyCtx, hK, hp]; exact rni_of_bind hrni
  | reuse =>
    simp only [JInfoTok.KindOk, hK] at hk; obtain ⟨r, hp, -⟩ := hk
    simp only [JInfoTok.bodyCtx, hK, hp]; exact rni_of_bind hrni

private theorem wf_paramsCtx (ps : Array (Param .impure)) : (paramsCtx ps).WF :=
  wf_bindParams_of_rni (fun _ _ _ _ _ h => by cases h) (fun _ _ => rfl) fun _ _ _ _ hq => by cases hq

private theorem rni_paramsCtx (ps : Array (Param .impure)) : RefNotIgnored (paramsCtx ps) :=
  rni_of_bindParams (fun _ _ h => by cases h)

private theorem bindParams_flds_eq {X : TokCtx} :
    ∀ {ps : List (Param .impure)} {y : FVarId} {f : FVarId × Nat},
      (X.bindParams ps).flds y = some f → X.flds y = some f
  | [], _, _, h => h
  | p :: ps, y, f, h => by
    simp only [TokCtx.bindParams] at h
    have h1 := bindParams_flds_eq h
    simp only [TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at h1
    split at h1
    · cases h1
    · exact h1

private theorem disj_of_letValues {Γ Γ₁ : RcCtx} {X : TokCtx} {ps : Array (Param .impure)}
    {fps : Array (Param .impure)} {as : Array (Arg .impure)}
    (hdisj : Disj Γ X)
    (hfr : ∀ p ∈ ps.toList, Γ p.fvarId = none ∧ X.toks p.fvarId = none ∧ p.borrow = false)
    (hcons : Γ.consumeArgsWith fps.toList as.toList = some Γ₁) :
    Disj (Γ₁.unexcl.bindParams (fun _ => []) ps.toList) (X.bindParams ps.toList) := by
  intro z hz
  rw [TokCtx.bindParams_toks]
  rcases bindParams_apply_local (backs := fun _ => []) (ps := ps.toList) (Γ := Γ₁.unexcl) z with h | ⟨p, hp, rfl, -⟩
  · rw [h] at hz
    cases h0 : Γ z with
    | none =>
      have h1 : Γ₁ z = none := (consumeArgs_weak (RcCtx.consumeArgsWith_eq _ _ _ ▸ hcons)).dom h0
      simp [RcCtx.unexcl, h1] at hz
    | some _ => exact hdisj z (by simp [h0])
  · exact (hfr p hp).2.1

private theorem NotInBinders.of_letValues {Γ Γ₁ : RcCtx} {X : TokCtx} {ps : Array (Param .impure)}
    {f : Name} {as : Array (Arg .impure)} {k : Code .impure} {hh}
    {fps : Array (Param .impure)}
    (hnib : NotInBinders Γ X (.letValues ps f as k hh))
    (hhyg : Code.Hygienic (.letValues ps f as k hh))
    (hcons : Γ.consumeArgsWith fps.toList as.toList = some Γ₁) :
    NotInBinders (Γ₁.unexcl.bindParams (fun _ => []) ps.toList) (X.bindParams ps.toList) k := by
  have hnd := hhyg.1
  simp only [Code.binders, List.nodup_append] at hnd
  refine ⟨fun z hz hm => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
  · rcases bindParams_apply_local (backs := fun _ => []) (ps := ps.toList) (Γ := Γ₁.unexcl) z with h | ⟨p, hp, rfl, -⟩
    · rw [h] at hz
      cases h0 : Γ z with
      | none =>
        have h1 : Γ₁ z = none := (consumeArgs_weak (RcCtx.consumeArgsWith_eq _ _ _ ▸ hcons)).dom h0
        simp [RcCtx.unexcl, h1] at hz
      | some _ =>
        exact hnib.1 z (by simp [h0]) (by simp [Code.binders, hm])
    · exact hnd.2.2 p.fvarId (List.mem_map_of_mem hp) p.fvarId hm rfl
  · rw [TokCtx.bindParams_toks] at ht
    exact ⟨fun hm => (hnib.2.1 t ti ht).1 (by simp [Code.binders, hm]),
      fun f' hf' hm => (hnib.2.1 t ti ht).2 f' hf' (by simp [Code.binders, hm])⟩
  · have hf' := bindParams_flds_eq hf
    exact ⟨fun hm => (hnib.2.2 y q j hf').1 (by simp [Code.binders, hm]),
      fun hm => (hnib.2.2 y q j hf').2 (by simp [Code.binders, hm])⟩

private theorem rcTypedTok_jfilter {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {c : Code .impure}
    (hrni : RefNotIgnored Γ)
    (h : RcTypedTok S retTy rl? J Γ X c) :
    RcTypedTok S retTy rl? (JFilter J) Γ X c := by
  induction h with
  | weaken hd hwf hX _ ih => exact .weaken hd hwf hX (ih (rni_of_drops hrni hd))
  | @weakenJ J_ J'_ _ _ _ hJ _ ih =>
    refine .weakenJ (fun j ji hj => ?_) (ih hrni)
    simp only [JFilter] at hj ⊢
    cases h0 : J'_ j with
    | none => rw [h0] at hj; cases hj
    | some ji0 =>
      rw [h0] at hj; simp only at hj; split at hj
      · rename_i hrni_ji; cases hj; rw [hJ j ji h0]; simp [hrni_ji]
      · cases hj
  | cover htok hfl hfld harg hcons hwf _ ih =>
    exact .cover htok hfl hfld harg hcons hwf (ih (rni_of_consumeArg hrni hcons))
  | convert htok hfl hgarb hgn hpr _ ih =>
    exact .convert htok hfl hgarb hgn hpr
      (ih (rni_of_set_some hrni fun _ => not_ignored_of_possibleRef hpr))
  | leak hcons hwf _ ih => exact .leak hcons hwf (ih (rni_of_consumeArg hrni hcons))
  | @reback _ _ _ z _ _ iz _ _ _ _ _ _ _ hfld hzq hz hzm hq hqm hig _ ih =>
    exact .reback hfld hzq hz hzm hq hqm hig
      (ih (rni_of_set_some hrni fun _ => hrni z iz hz (by rw [VarInfo.IsRef, hzm]; trivial)))
  | let_ hfrΓ hfrX hlet hd hwf _ ih =>
    exact .let_ hfrΓ hfrX hlet hd hwf (ih (rni_of_drops (rni_of_letTyped hrni hlet) hd))
  | deadEnd hde => exact .deadEnd hde
  | letValues hps hnd hrl hpos hty hne hbd hfps hsz hfit hcons hwf₁ hbl hd hwf₂ _ ih =>
    exact .letValues hps hnd hrl hpos hty hne hbd hfps hsz hfit hcons hwf₁ hbl hd hwf₂
      (ih (rni_of_drops (rni_of_bindParams (rni_of_unexcl (rni_of_consumeArgsWith hrni hcons))) hd))
  | deadEndLetValues hfps hi hty ha hnp => exact .deadEndLetValues hfps hi hty ha hnp
  | isShared hv hfrΓ hfrX hsc hx href hig _ ih =>
    exact .isShared hv hfrΓ hfrX hsc hx href hig (ih (rni_of_bind hrni))
  | isSharedCases ts hv hdiscr hfrΓ hfrX hsc hx hxm hpos hig hpr hts h0 h1 hd ih0 ih1 ihd =>
    exact .isSharedCases ts hv hdiscr hfrΓ hfrX hsc hx hxm hpos hig hpr hts
      (fun info k h' hm hc0 hn hb => ih0 info k h' hm hc0 hn hb (rni_of_bind (rni_of_transfer hrni)))
      (fun info k h' hm hc0 => ih1 info k h' hm hc0 (rni_of_bind hrni))
      (fun k hm => ihd k hm (rni_of_bind hrni))
  | tokOproj hv hfrΓ hfrX htok hfl hng hty _ ih =>
    exact .tokOproj hv hfrΓ hfrX htok hfl hng hty (ih (rni_of_bind hrni))
  | oset htok hfl harg hcons hwf hJ _ ih =>
    refine .oset htok hfl harg hcons hwf (fun j' ji hj => ?_) (ih (rni_of_consumeArg hrni hcons))
    simp only [JFilter] at hj; split at hj
    · rename_i h0; split at hj
      · cases hj; exact hJ j' ji h0
      · cases hj
    · cases hj
  | setTag htok hfl hle hJ _ ih =>
    refine .setTag htok hfl hle (fun j' ji hj => ?_) (ih hrni)
    simp only [JFilter] at hj; split at hj
    · rename_i h0; split at hj
      · cases hj; exact hJ j' ji h0
      · cases hj
    · cases hj
  | del htok _ ih => exact .del htok (ih hrni)
  | flagCases hdiscr htok hfl h0 h1 hd ih0 ih1 ihd =>
    exact .flagCases hdiscr htok hfl
      (fun info k h' hm hc0 => ih0 info k h' hm hc0 hrni)
      (fun info k h' hm hc0 => ih1 info k h' hm hc0 hrni)
      (fun k hm => ihd k hm hrni)
  | @jp J_ Γ_ X_ decl k ji hJn hps hdom htok_iff htok_dom hwf hfr _ _ ihb ihk =>
    have hJn' : JFilter J_ decl.fvarId = none := by simp [JFilter, hJn]
    by_cases hrni_ji : RefNotIgnored ji.ctx
    · have hJeq : JFilter (fun i => if i = decl.fvarId then some ji else J_ i) =
          (fun i => if i = decl.fvarId then some ji else JFilter J_ i) := by
        funext j; by_cases e : j = decl.fvarId
        · subst e; simp [JFilter, hrni_ji]
        · simp [JFilter, e]
      exact .jp ji hJn' hps hdom htok_iff htok_dom hwf hfr
        (ihb (rni_bodyCtx_of_rni hwf hrni_ji)) (hJeq ▸ ihk hrni)
    · have hJeq : JFilter (fun i => if i = decl.fvarId then some ji else J_ i) = JFilter J_ := by
        funext j; by_cases e : j = decl.fvarId
        · subst e; simp [JFilter, hrni_ji, hJn]
        · simp [JFilter, e]
      exact .jpDead hJn' (hJeq ▸ ihk hrni)
  | jpDead hJn _ ih => exact .jpDead (by simp [JFilter, hJn]) (ih hrni)
  | jmp hj hk hsz hfit hcons hbk hdt hX =>
    have hrni_ji : RefNotIgnored _ := rni_of_drops (rni_of_consumeArgsWith hrni hcons) hdt
    exact .jmp (by simp [JFilter, hj, hrni_ji]) hk hsz hfit hcons hbk hdt hX
  | jmpReset hj hk hps hc hsc hb hf he hdt =>
    have hrni_ji : RefNotIgnored _ := rni_of_drops hrni hdt
    exact .jmpReset (by simp [JFilter, hj, hrni_ji]) hk hps hc hsc hb hf he hdt
  | jmpReuse hj hk hps ha ham hfit hdt hX =>
    have hrni_ji : RefNotIgnored _ := rni_of_drops (rni_of_set_none hrni) hdt
    exact .jmpReuse (by simp [JFilter, hj, hrni_ji]) hk hps ha ham hfit hdt hX
  | cases hx hl hig hwf hca hda ihc ihd =>
    exact .cases hx hl hig hwf
      (fun info k h' hm hnex => ihc info k h' hm hnex (rni_of_refine hrni))
      (fun k hm => ihd k hm hrni)
  | ret hx hobj hcons hno => exact .ret hx hobj hcons hno
  | returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno =>
    exact .returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno
  | unreach => exact .unreach
  | @inc _ _ _ x _ _ _ _ _ ix _ hx hm hpers hchk hobj hn _ ih =>
    refine .inc hx hm hpers hchk hobj hn (ih (rni_of_set_some hrni fun href => ?_))
    rcases ix with ⟨mi, ty, ci⟩; cases mi with
    | nonref => obtain ⟨-, -, rfl⟩ := hm; exact False.elim href
    | persistent => exact hrni x ⟨.persistent, ty, ci⟩ hx trivial
    | obj n0 e0 b0 => exact hrni x ⟨.obj n0 e0 b0, ty, ci⟩ hx trivial
    | token => exact hm.elim
  | @dec J_ Γ_ X_ x n dchk dpers dobjs k _ ix Γ₁ Γ₂ hx hm hdt hwf hpers hchk hobj hobjs _ ih =>
    have hrni1 : RefNotIgnored Γ₁ := by
      rcases ix with ⟨mi, ty, ci⟩; cases mi with
      | token => obtain ⟨-, -, -, rfl⟩ := hm; exact rni_of_set_none hrni
      | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hrni
      | persistent => exact rni_of_consumeN hrni hm
      | obj _ _ _ => exact rni_of_consumeN hrni hm
    exact .dec hx hm hdt hwf hpers hchk hobj hobjs (ih (rni_of_drops hrni1 hdt))
  | uset hx hm hy hly hsc hJ _ ih =>
    refine .uset hx hm hy hly hsc (fun j' ji hj => ?_) (ih hrni)
    simp only [JFilter] at hj; split at hj
    · rename_i h0; split at hj
      · cases hj; exact hJ j' ji h0
      · cases hj
    · cases hj
  | sset hx hm hy hly hsc hty hJ _ ih =>
    refine .sset hx hm hy hly hsc hty (fun j' ji hj => ?_) (ih hrni)
    simp only [JFilter] at hj; split at hj
    · rename_i h0; split at hj
      · cases hj; exact hJ j' ji h0
      · cases hj
    · cases hj

private theorem NotInBinders.mono {Γ : RcCtx} {X : TokCtx} {c c' : Code .impure}
    (h : NotInBinders Γ X c) (hsub : ∀ x, x ∈ Code.binders c' → x ∈ Code.binders c) :
    NotInBinders Γ X c' :=
  ⟨fun x hx hm => h.1 x hx (hsub x hm),
   fun t ti ht => ⟨fun hm => (h.2.1 t ti ht).1 (hsub t hm),
     fun f hf hm => (h.2.1 t ti ht).2 f hf (hsub f hm)⟩,
   fun y q j hf => ⟨fun hm => (h.2.2 y q j hf).1 (hsub y hm),
     fun hm => (h.2.2 y q j hf).2 (hsub q hm)⟩⟩

private theorem NotInBinders.of_drops {Γ Γ' : RcCtx} {X X' : TokCtx} {c : Code .impure}
    (h : NotInBinders Γ X c) (hΓ : Γ.DropsTo Γ') (hX : X.DropsTo X') : NotInBinders Γ' X' c :=
  ⟨fun x hx => h.1 x (by cases h0 : Γ x with | none => rw [hΓ.weak.dom h0] at hx; cases hx | some _ => rfl),
   fun t ti' ht' => by
     obtain ⟨ti, ht, -, hfl, -⟩ := hX.1 t ti' ht'
     exact ⟨(h.2.1 t ti ht).1, fun f hf => (h.2.1 t ti ht).2 f (hfl ▸ hf)⟩,
   fun y q j hf => h.2.2 y q j (hX.2.1 y (q, j) hf)⟩

private theorem NotInBinders.of_convert {Γ : RcCtx} {X : TokCtx} {t : FVarId} {ti : TokInfo}
    {c : Code .impure} (h : NotInBinders Γ X c) (htok : X.toks t = some ti) :
    NotInBinders (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) c :=
  ⟨fun x hx => by
    by_cases e : x = t
    · subst e; exact (h.2.1 x ti htok).1
    · exact h.1 x (by simpa [RcCtx.set, e] using hx),
   fun u ui hu => by
    by_cases e : u = t
    · subst e; simp [TokCtx.setTok] at hu
    · exact h.2.1 u ui (by simpa [TokCtx.setTok, e] using hu),
   h.2.2⟩

private theorem NotInBinders.of_consumeArg {Γ Γ' : RcCtx} {X : TokCtx} {a : Arg .impure}
    {c : Code .impure} (h : NotInBinders Γ X c) (hc : Γ.consumeArg a = some Γ') :
    NotInBinders Γ' X c :=
  ⟨fun x hx => h.1 x (by cases h0 : Γ x with | none => rw [(consumeArg_weak hc).dom h0] at hx; cases hx | some _ => rfl),
   h.2.1, h.2.2⟩

private theorem NotInBinders.of_consumeN {Γ Γ' : RcCtx} {X : TokCtx} {y : FVarId} {n : Nat}
    {c : Code .impure} (h : NotInBinders Γ X c) (hc : Γ.consumeN y n = some Γ') :
    NotInBinders Γ' X c :=
  ⟨fun x hx => h.1 x (by cases h0 : Γ x with | none => rw [(consumeN_weak hc).dom h0] at hx; cases hx | some _ => rfl),
   h.2.1, h.2.2⟩

private theorem NotInBinders.of_cover_X {Γ : RcCtx} {X : TokCtx} {t : FVarId} {ti : TokInfo}
    {j : Nat} {c : Code .impure} (h : NotInBinders Γ X c) (htok : X.toks t = some ti) :
    NotInBinders Γ (((X.clearFld t j).setFld t none).setTok t
      (some { ti with garbage := ti.garbage.filter (· ≠ j) })) c :=
  ⟨h.1,
   fun u ui hu => by
    by_cases e : u = t
    · subst e; simp only [TokCtx.setTok, ↓reduceIte, Option.some.injEq] at hu; subst hu
      exact h.2.1 u ti htok
    · exact h.2.1 u ui (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, e] using hu),
   fun y q k hf => by
    simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · exact h.2.2 y q k hf⟩

private theorem NotInBinders.of_set_same_dom {Γ : RcCtx} {X : TokCtx} {x : FVarId} {i : VarInfo}
    {c : Code .impure} (h : NotInBinders Γ X c) (hx : (Γ x).isSome) :
    NotInBinders (Γ.set x (some i)) X c :=
  ⟨fun z hz => by
    by_cases e : z = x
    · subst e; exact h.1 z hx
    · exact h.1 z (by simpa [RcCtx.set, e] using hz),
   h.2.1, h.2.2⟩

private theorem NotInBinders.of_set_none {Γ : RcCtx} {X : TokCtx} {x : FVarId} {c : Code .impure}
    (h : NotInBinders Γ X c) : NotInBinders (Γ.set x none) X c :=
  ⟨fun z hz => by
    by_cases e : z = x
    · subst e; simp [RcCtx.set] at hz
    · exact h.1 z (by simpa [RcCtx.set, e] using hz),
   h.2.1, h.2.2⟩

private theorem NotInBinders.of_refine {Γ : RcCtx} {X : TokCtx} {x : FVarId} {info : CtorInfo}
    {c : Code .impure} (h : NotInBinders Γ X c) : NotInBinders (Γ.refine x info) X c :=
  ⟨fun z hz => h.1 z (by rwa [refine_dom] at hz), h.2.1, h.2.2⟩

private theorem NotInBinders.of_setFld_none {Γ : RcCtx} {X : TokCtx} {x : FVarId}
    {c : Code .impure} (h : NotInBinders Γ X c) : NotInBinders Γ (X.setFld x none) c :=
  ⟨h.1, h.2.1, fun y q j hf => by
    by_cases e : y = x
    · subst e; simp [TokCtx.setFld] at hf
    · exact h.2.2 y q j (by simpa [TokCtx.setFld, e] using hf)⟩

private theorem NotInBinders.of_setTok_none {Γ : RcCtx} {X : TokCtx} {x : FVarId}
    {c : Code .impure} (h : NotInBinders Γ X c) : NotInBinders Γ (X.setTok x none) c :=
  ⟨h.1, fun t ti ht => by
    by_cases e : t = x
    · subst e; simp [TokCtx.setTok] at ht
    · exact h.2.1 t ti (by simpa [TokCtx.setTok, e] using ht),
   h.2.2⟩

private theorem NotInBinders.of_setBool {Γ : RcCtx} {X : TokCtx} {x : FVarId} {b : Option Bool}
    {c : Code .impure} (h : NotInBinders Γ X c) : NotInBinders Γ (X.setBool x b) c := h

private theorem NotInBinders.of_setPtr {Γ : RcCtx} {X : TokCtx} {x : FVarId} {b : Bool}
    {c : Code .impure} (h : NotInBinders Γ X c) : NotInBinders Γ (X.setPtr x b) c := h

private theorem NotInBinders.of_letTyped {S : Sigs} {Γ Γ' : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {k : Code .impure}
    (h : NotInBinders Γ X (.let decl k)) (hhyg : Code.Hygienic (.let decl k))
    (hl : LetTyped S Γ decl.fvarId decl.type decl.value Γ') :
    NotInBinders Γ' (X.bindLet decl.fvarId decl.value) k := by
  have hdn : decl.fvarId ∉ Code.binders k := by
    have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
  have hsub : ∀ x, x ∈ Code.binders k → x ∈ Code.binders (.let decl k) :=
    fun x hx => List.mem_cons_of_mem _ hx
  have hΓ_sub : ∀ x, (Γ' x).isSome → x = decl.fvarId ∨ (Γ x).isSome := by
    intro x hx
    by_cases e : x = decl.fvarId
    · exact .inl e
    · right
      have hweak : ∀ {Γ₀ Γ₁ : RcCtx}, (∀ y, Γ₀ y = none → Γ₁ y = none) → (Γ₁ x).isSome → (Γ₀ x).isSome := by
        intro Γ₀ Γ₁ hw h1; cases h0 : Γ₀ x with | none => rw [hw x h0] at h1; cases h1 | some _ => rfl
      have hconsArgs : ∀ {as : List (Arg .impure)} {Γ₀ Γ₁ : RcCtx},
          Γ₀.consumeArgs as = some Γ₁ → ∀ y, Γ₀ y = none → Γ₁ y = none := by
        intro as; induction as with
        | nil => intro _ _ hc y hy; cases hc; exact hy
        | cons a as ih =>
          intro _ _ hc y hy
          simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
          obtain ⟨Γm, h1, h2⟩ := hc
          exact ih h2 y ((consumeArg_weak h1).dom hy)
      have hconsArgsW : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ₀ Γ₁ : RcCtx},
          Γ₀.consumeArgsWith ps as = some Γ₁ → ∀ y, Γ₀ y = none → Γ₁ y = none := by
        intro ps; induction ps with
        | nil => intro as _ _ hc y hy; cases as <;> (cases hc; exact hy)
        | cons p ps ih =>
          intro as _ _ hc y hy; cases as with
          | nil => cases hc; exact hy
          | cons a as =>
            simp only [RcCtx.consumeArgsWith] at hc; split at hc
            · simp only [Option.bind_eq_bind, Option.bind_some] at hc; exact ih hc y hy
            · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
              obtain ⟨Γm, h1, h2⟩ := hc; exact ih h2 y ((consumeArg_weak h1).dom hy)
      have hunexcl : ∀ {Γ₀ : RcCtx} {y}, Γ₀ y = none → Γ₀.unexcl y = none := fun hy => by
        simp [RcCtx.unexcl, hy]
      generalize hdv : decl.value = dv at hl
      cases hl with
      | lit _ | erased _ | unbox _ _ _ _ | uproj _ _ _ | sproj _ _ _ | oproj _ _ _ | box _ _ _ _ _ =>
        simpa [RcCtx.bind, RcCtx.set, e] using hx
      | const _ _ _ =>
        exact hweak (fun _ hy => hunexcl hy) (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
      | ctor _ _ _ _ hc | pap _ _ _ hc =>
        exact hweak (hconsArgs hc) (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
      | fap _ _ _ _ _ _ _ _ hc _ _ | fapDerived _ _ _ _ _ _ _ _ hc _ _ _ _ =>
        exact hweak (fun y hy => hunexcl (hconsArgsW hc y hy)) (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
      | ap _ _ _ hc1 hc2 _ =>
        exact hweak (fun y hy => hunexcl (hconsArgs hc2 y ((consumeN_weak hc1).dom hy)))
          (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
      | reset _ _ _ hc =>
        exact hweak (fun y hy => (consumeN_weak hc).dom hy) (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
      | @reuse y_ _ _ _ _ _ _ _ _ _ _ _ _ _ hc =>
        have hx' : ((Γ.set y_ none) x).isSome := hweak (hconsArgs hc) (by simpa [RcCtx.bind, RcCtx.set, e] using hx)
        by_cases e2 : x = y_
        · subst e2; simp [RcCtx.set] at hx'
        · simpa [RcCtx.set, e2] using hx'
  refine ⟨fun x hx => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
  · rcases hΓ_sub x hx with rfl | hx'
    · exact hdn
    · exact fun hm => h.1 x hx' (hsub x hm)
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at ht
    exact ⟨fun hm => (h.2.1 t ti ht).1 (hsub t hm), fun f hf hm => (h.2.1 t ti ht).2 f hf (hsub f hm)⟩
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf
    split at hf
    · rename_i he; subst he
      cases hv : decl.value with
      | oproj i_ r_ h_ =>
        rw [hv] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        refine ⟨hdn, fun hm => ?_⟩
        rw [hv] at hl; cases hl with
        | oproj _ hr _ => exact h.1 r_ (by simp [hr]) (hsub r_ hm)
      | _ => rw [hv] at hf; cases hf
    · exact ⟨fun hm => (h.2.2 y q j hf).1 (hsub y hm), fun hm => (h.2.2 y q j hf).2 (hsub q hm)⟩

private theorem NotInBinders.of_tokOproj {Γ : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {k : Code .impure} {t : FVarId} {ti : TokInfo} {j : Nat} {h1}
    (h : NotInBinders Γ X (.let decl k)) (hhyg : Code.Hygienic (.let decl k))
    (hv : decl.value = .oproj j t h1) (htok : X.toks t = some ti) :
    NotInBinders (Γ.bind decl.fvarId decl.type (.obj 1 false none))
      ((X.bindLet decl.fvarId decl.value).setTok t (some { ti with garbage := j :: ti.garbage })) k := by
  have hdn : decl.fvarId ∉ Code.binders k := by
    have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
  have hsub : ∀ x, x ∈ Code.binders k → x ∈ Code.binders (.let decl k) :=
    fun x hx => List.mem_cons_of_mem _ hx
  refine ⟨fun x hx => ?_, fun u ui hu => ?_, fun y q j' hf => ?_⟩
  · by_cases e : x = decl.fvarId
    · subst e; exact hdn
    · exact fun hm => h.1 x (by simpa [RcCtx.bind, RcCtx.set, e] using hx) (hsub x hm)
  · simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hu
    by_cases e : u = t
    · subst e; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
      exact ⟨fun hm => (h.2.1 u ti htok).1 (hsub u hm),
        fun f hf hm => (h.2.1 u ti htok).2 f hf (hsub f hm)⟩
    · simp only [e, ↓reduceIte] at hu
      exact ⟨fun hm => (h.2.1 u ui hu).1 (hsub u hm),
        fun f hf hm => (h.2.1 u ui hu).2 f hf (hsub f hm)⟩
  · simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf
    split at hf
    · rename_i he; subst he; rw [hv] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨hdn, fun hm => (h.2.1 t ti htok).1 (hsub t hm)⟩
    · exact ⟨fun hm => (h.2.2 y q j' hf).1 (hsub y hm), fun hm => (h.2.2 y q j' hf).2 (hsub q hm)⟩

private theorem NotInBinders.of_bodyCtx {Γ : RcCtx} {X : TokCtx} {decl : FunDecl .impure}
    {k : Code .impure} {ji : JInfoTok}
    (h : NotInBinders Γ X (.jp decl k)) (hhyg : Code.Hygienic (.jp decl k))
    (hps : ji.params = decl.params) (hdom : ∀ y, (ji.ctx y).isSome → (Γ y).isSome)
    (htok_dom : ∀ t, (ji.toks t).isSome → (X.toks t).isSome) (hwf : ji.WF) :
    NotInBinders ji.bodyCtx ji.bodyTokCtx decl.value := by
  have hsub : ∀ x, x ∈ Code.binders decl.value → x ∈ Code.binders (.jp decl k) := fun x hx => by
    rw [binders_jp]; exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hx))
  have hp_not : ∀ p ∈ decl.params.toList, p.fvarId ∉ Code.binders decl.value := fun p hp hm => by
    have hn := hhyg.1
    rw [binders_jp] at hn
    simp only [List.cons_append, List.nodup_cons, List.nodup_append] at hn
    exact hn.2.1.2.2 p.fvarId (List.mem_map_of_mem hp) p.fvarId hm rfl
  obtain ⟨-, -, -, hko, htk, hfld, -⟩ := hwf
  have hctx_not : ∀ y, (ji.ctx y).isSome → y ∉ Code.binders decl.value := fun y hy hm =>
    h.1 y (hdom y hy) (hsub y hm)
  have htok_not : ∀ t, (ji.toks t).isSome → t ∉ Code.binders decl.value := fun t ht hm => by
    cases hXt : X.toks t with
    | none => have := htok_dom t ht; rw [hXt] at this; cases this
    | some ti => exact (h.2.1 t ti hXt).1 (hsub t hm)
  refine ⟨fun y hy => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
  · cases hK : ji.kind with
    | normal =>
      simp only [JInfoTok.bodyCtx, hK] at hy
      rcases bindParams_apply_local (backs := ji.backs) (ps := ji.params.toList) (Γ := ji.ctx) y with he | ⟨p, hp, rfl, -⟩
      · rw [he] at hy; exact hctx_not y hy
      · rw [hps] at hp; exact hp_not p hp
    | reset G =>
      simp only [JInfoTok.KindOk, hK] at hko; obtain ⟨t, f, hp, -⟩ := hko
      simp only [JInfoTok.bodyCtx, hK, hp] at hy
      by_cases e : y = f.fvarId
      · subst e; exact hp_not f (by rw [← hps, hp]; simp)
      · exact hctx_not y (by simpa [RcCtx.bind, RcCtx.set, e] using hy)
    | reuse =>
      simp only [JInfoTok.KindOk, hK] at hko; obtain ⟨r, hp, -⟩ := hko
      simp only [JInfoTok.bodyCtx, hK, hp] at hy
      by_cases e : y = r.fvarId
      · subst e; exact hp_not r (by rw [← hps, hp]; simp)
      · exact hctx_not y (by simpa [RcCtx.bind, RcCtx.set, e] using hy)
  · cases hK : ji.kind with
    | normal | reuse =>
      simp only [JInfoTok.bodyTokCtx, hK] at ht
      refine ⟨htok_not t (by simp [ht]), fun f hf => hctx_not f ((htk t ti ht).2 f hf)⟩
    | reset G =>
      simp only [JInfoTok.KindOk, hK] at hko; obtain ⟨tp, fp, hp, -⟩ := hko
      simp only [JInfoTok.bodyTokCtx, hK, hp] at ht
      by_cases e : t = tp.fvarId
      · subst e; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
        exact ⟨hp_not tp (by rw [← hps, hp]; simp), fun f hf => by cases hf; exact hp_not fp (by rw [← hps, hp]; simp)⟩
      · simp only [e, ↓reduceIte] at ht
        exact ⟨htok_not t (by simp [ht]), fun f hf => hctx_not f ((htk t ti ht).2 f hf)⟩
  · have hf0 : ji.flds y = some (q, j) := by
      cases hK : ji.kind with
      | normal | reuse => simpa [JInfoTok.bodyTokCtx, hK] using hf
      | reset G =>
        simp only [JInfoTok.KindOk, hK] at hko; obtain ⟨tp, fp, hp, -⟩ := hko
        simpa [JInfoTok.bodyTokCtx, hK, hp] using hf
    obtain ⟨hyc, hqc | hqt | hqp⟩ := hfld y q j hf0
    · exact ⟨hctx_not y hyc, hctx_not q hqc⟩
    · exact ⟨hctx_not y hyc, htok_not q hqt⟩
    · rw [hps, List.mem_map] at hqp; obtain ⟨p, hp, rfl⟩ := hqp
      exact ⟨hctx_not y hyc, hp_not p hp⟩

private theorem in_ctx_of_dec {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {x : FVarId} {dchk : Bool} {dobjs? : Option Nat} {k : Code .impure} {h}
    (hk : RcTypedTok S retTy rl? J Γ X (.dec x 1 dchk false dobjs? k h)) :
    (Γ x).isSome ∨ (X.toks x).isSome := by
  generalize hc : Code.dec x 1 dchk false dobjs? k h = code at hk
  induction hk with
  | @weaken _ Γ_ _ X_ _ _ hd _ hX _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ x with | none => rw [hd.weak.dom h0] at h1; cases h1 | some _ => rfl
    · right; cases h0 : X_.toks x with | none => rw [TokCtx.DropsTo.toks_none hX h0] at h2; cases h2 | some _ => rfl
  | weakenJ _ _ ih => exact ih hc
  | @convert _ Γ_ X_ t ti _ htok _ _ _ _ _ ih =>
    by_cases e : x = t
    · subst e; exact .inr (by simp [htok])
    · rcases ih hc with h1 | h2
      · exact .inl (by simpa [RcCtx.set, e] using h1)
      · exact .inr (by simpa [TokCtx.setTok, e] using h2)
  | @leak _ Γ_ _ _ _ _ hcons _ _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ x with | none => rw [(consumeArg_weak hcons).dom h0] at h1; cases h1 | some _ => rfl
    · exact .inr h2
  | @cover _ Γ_ X_ t ti j y _ _ htok _ _ _ hcons _ _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ x with | none => rw [(consumeArg_weak hcons).dom h0] at h1; cases h1 | some _ => rfl
    · right; by_cases e : x = t
      · subst e; simp [htok]
      · simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, e] using h2
  | @reback _ Γ_ _ z _ _ _ _ _ _ _ _ _ _ _ _ hz _ _ _ _ _ ih =>
    rcases ih hc with h1 | h2
    · left; by_cases e : x = z
      · subst e; simp [hz]
      · simpa [RcCtx.set, e] using h1
    · exact .inr h2
  | dec hx _ _ _ _ _ _ _ _ _ => cases hc; exact .inl (by simp [hx])
  | _ => cases hc

private theorem not_obj_zero_none_of_drops {Γ Γ' : RcCtx} {p : FVarId}
    (hd : Γ.DropsTo Γ') (h : ∀ ip e, Γ p = some ip → ip.mode ≠ .obj 0 e none) :
    ∀ ip' e', Γ' p = some ip' → ip'.mode ≠ .obj 0 e' none := by
  intro ip' e' hp' hm'
  have hdp := hd p; rw [hp'] at hdp
  cases hp : Γ p with
  | none => rw [hp] at hdp; exact hdp.elim
  | some ip =>
    rw [hp] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [hm'] at hmd
    rcases ip with ⟨m, _, _⟩
    cases m with
    | nonref => exact absurd (hmd.2.2 rfl) (by omega)
    | persistent | token => exact hmd.elim
    | obj n e b =>
      obtain ⟨rfl, -, hb⟩ := hmd
      rcases hb with rfl | ⟨hpos, -⟩
      · exact h _ e hp rfl
      · omega

private theorem not_obj_zero_none_of_consumeArg {Γ Γ' : RcCtx} {y p : FVarId}
    (hc : Γ.consumeArg (.fvar y) = some Γ') (h : ∀ ip e, Γ p = some ip → ip.mode ≠ .obj 0 e none) :
    ∀ ip' e', Γ' p = some ip' → ip'.mode ≠ .obj 0 e' none := by
  intro ip' e' hp' hm'
  by_cases e : p = y
  · subst e
    simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hc
    cases hp : Γ p with
    | none => rw [hp] at hc; cases hc
    | some ip =>
      rw [hp] at hc; rcases ip with ⟨m, _, _⟩
      cases m with
      | nonref | persistent => cases hc; rw [hp, Option.some.injEq] at hp'; subst hp'; exact h _ e' hp hm'
      | token => cases hc
      | obj n e0 b =>
        simp only at hc; split at hc
        · cases hc; simp only [RcCtx.set, ↓reduceIte] at hp'
          cases hmo : Mode.obj? (n - 1) b with
          | none => rw [hmo] at hp'; cases hp'
          | some m' =>
            rw [hmo, Option.map_some, Option.some.injEq] at hp'; subst hp'
            simp only [obj?_eq] at hmo; split at hmo
            · cases hmo
            · rename_i hnot; cases hmo; simp only [Mode.obj.injEq] at hm'
              exact hnot ⟨hm'.1, hm'.2.2⟩
        · cases hc
  · rw [consumeArg_ne hc e] at hp'; exact h ip' e' hp' hm'

/-! ## Chain constructors and `strip_inc_for_cancel` -/

private def AllInnerZero (Γ : RcCtx) (p : FVarId) (S : List FVarId) : Prop :=
  ∀ z iz, z ∈ S → z ≠ p → Γ z = some iz →
    (∀ nz ez bz, iz.mode = .obj nz ez bz → nz = 0) ∧
    (iz.mode = .nonref → iz.ty.isPossibleRef = false) ∧
    iz.mode ≠ .persistent

private theorem allInnerZero_drops {Γ Γ' : RcCtx} {p : FVarId} {S : List FVarId}
    (hz0 : AllInnerZero Γ p S) (hd : Γ.DropsTo Γ') : AllInnerZero Γ' p S := by
  intro z iz' hzS hzp hz'
  have hdz := hd z; rw [hz'] at hdz
  cases hz : Γ z with
  | none => rw [hz] at hdz; exact hdz.elim
  | some iz =>
    rw [hz] at hdz; obtain ⟨hty, -, hmd⟩ := hdz
    obtain ⟨h0, hnr, hnp⟩ := hz0 z iz hzS hzp hz
    refine ⟨fun nz ez bz hzm => ?_, fun hmn => ?_, fun hmp => ?_⟩
    · rw [hzm] at hmd; rcases iz with ⟨m, _, _⟩
      cases m with
      | nonref => exact absurd hmd.1 (by simp [hnr rfl])
      | persistent | token => exact hmd.elim
      | obj n e b => obtain ⟨rfl, -⟩ := hmd; exact h0 nz e b rfl
    · rw [hmn] at hmd; rcases iz with ⟨m, _, _⟩
      cases m with
      | nonref => rw [hty]; exact hnr rfl
      | _ => exact hmd.elim
    · rw [hmp] at hmd; rcases iz with ⟨m, _, _⟩
      cases m with
      | nonref => exact absurd hmd (by simp [hnr rfl])
      | persistent => exact hnp rfl
      | obj _ _ _ | token => exact hmd.elim

private theorem allInnerZero_single (Γ : RcCtx) (p : FVarId) : AllInnerZero Γ p [p] :=
  fun _ _ hz hzp => absurd (List.mem_singleton.1 hz) hzp

private def NoNonrefUpgrade (Γ Γ' : RcCtx) : Prop :=
  ∀ w ty c, Γ w = some ⟨.nonref, ty, c⟩ → Γ' w = some ⟨.nonref, ty, c⟩

private def cleanCtx (Γ Γ₂ : RcCtx) : RcCtx := fun w =>
  match Γ w with
  | some ⟨.nonref, ty, c⟩ => some ⟨.nonref, ty, c⟩
  | _ => Γ₂ w

private def NonrefDropsTo (Γ_out Γ_in : RcCtx) : Prop :=
  ∀ w, Γ_out w = Γ_in w ∨
    ∃ ty c, Γ_out w = some ⟨.nonref, ty, c⟩ ∧ DropPt (some ⟨.nonref, ty, c⟩) (Γ_in w)

private theorem nonrefDropsTo_refl (Γ : RcCtx) : NonrefDropsTo Γ Γ := fun _ => .inl rfl

private theorem nonrefDropsTo_drops {Γ_out Γ_in : RcCtx} (h : NonrefDropsTo Γ_out Γ_in) :
    Γ_out.DropsTo Γ_in := fun w => by
  show DropPt _ _
  rcases h w with heq | ⟨ty, c, h0, hdp⟩
  · rw [heq]; exact dropPt_refl _
  · rw [h0]; exact hdp

private theorem cleanCtx_spec {Γ Γ₂ : RcCtx} (hdt : Γ.DropsTo Γ₂) (hwf₂ : Γ₂.WF) :
    Γ.DropsTo (cleanCtx Γ Γ₂) ∧
    NoNonrefUpgrade Γ (cleanCtx Γ Γ₂) ∧
    (cleanCtx Γ Γ₂).WF ∧
    NonrefDropsTo (cleanCtx Γ Γ₂) Γ₂ := by
  refine ⟨fun w => ?_, fun w ty c hw => by simp [cleanCtx, hw], fun w iw nw ew ps hw hwm q hq => ?_, fun w => ?_⟩
  · show DropPt _ _
    simp only [cleanCtx]
    cases hw : Γ w with
    | none => have := hdt w; rw [hw] at this; exact this
    | some i =>
      rcases i with ⟨m, ty, c⟩
      cases m with
      | nonref => exact dropPt_refl _
      | _ => have := hdt w; rw [hw] at this; exact this
  · simp only [cleanCtx] at hw
    cases hw0 : Γ w with
    | none =>
      rw [hw0] at hw
      obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w iw nw ew ps hw hwm q hq
      cases hq0 : Γ q with
      | none => exact ⟨jq, by simp [cleanCtx, hq0, hjq], hjql, hjqig⟩
      | some iq0 =>
        rcases iq0 with ⟨mq0, tyq0, cq0⟩
        cases mq0 with
        | nonref =>
          have hdq := hdt q; rw [hq0, hjq] at hdq
          exact ⟨⟨.nonref, tyq0, cq0⟩, by simp [cleanCtx, hq0], trivial, hdq.1 ▸ hjqig⟩
        | _ => exact ⟨jq, by simp [cleanCtx, hq0, hjq], hjql, hjqig⟩
    | some iw0 =>
      rw [hw0] at hw; rcases iw0 with ⟨mw0, _, _⟩
      cases mw0 with
      | nonref => cases hw; cases hwm
      | _ =>
        obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf₂ w iw nw ew ps hw hwm q hq
        cases hq0 : Γ q with
        | none => exact ⟨jq, by simp [cleanCtx, hq0, hjq], hjql, hjqig⟩
        | some iq0 =>
          rcases iq0 with ⟨mq0, tyq0, cq0⟩
          cases mq0 with
          | nonref =>
            have hdq := hdt q; rw [hq0, hjq] at hdq
            exact ⟨⟨.nonref, tyq0, cq0⟩, by simp [cleanCtx, hq0], trivial, hdq.1 ▸ hjqig⟩
          | _ => exact ⟨jq, by simp [cleanCtx, hq0, hjq], hjql, hjqig⟩
  · simp only [cleanCtx]
    cases hw : Γ w with
    | none => exact .inl rfl
    | some i =>
      rcases i with ⟨m, ty, c⟩
      cases m with
      | nonref =>
        have hdw := hdt w; rw [hw] at hdw
        exact .inr ⟨ty, c, rfl, hdw⟩
      | _ => exact .inl rfl

private theorem chainIn_weaken {Γ Γ₂ : RcCtx} {X X₂ : TokCtx} {p : FVarId} {S : List FVarId}
    (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S)
    (hdt : Γ.DropsTo Γ₂) (hnru : NoNonrefUpgrade Γ Γ₂) (hwf₂ : Γ₂.WF) (hX : X.DropsTo X₂) :
    ChainIn Γ₂ X₂ p S ∧ AllInnerZero Γ₂ p S := by
  refine ⟨⟨hchain.mem_p,
    fun z hz => TokCtx.DropsTo.toks_none hX (hchain.noTok z hz),
    (fun q j hf => by
      obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j (hX.2.1 p (q, j) hf)
      refine ⟨hqS, not_nonref_of_drops hdt hqnr, fun ip n e ps hip him => ?_⟩
      have hdp := hdt p; rw [hip] at hdp
      cases hp0 : Γ p with
      | none => rw [hp0] at hdp; exact hdp.elim
      | some ip0 =>
        rw [hp0] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [him] at hmd
        rcases ip0 with ⟨mp0, ty0, c0⟩
        cases mp0 with
        | nonref => rw [hnru p ty0 c0 hp0, Option.some.injEq] at hip; subst hip; cases him
        | persistent | token => exact hmd.elim
        | obj n0 e0 b0 =>
          obtain ⟨rfl, -, hb0⟩ := hmd
          rcases hb0 with h_eq | ⟨-, hnone⟩
          · exact hqps _ n e0 ps hp0 (by simp [h_eq])
          · cases hnone),
    (fun ip n e ps hip him q hq => by
      have hdp := hdt p; rw [hip] at hdp
      cases hp0 : Γ p with
      | none => rw [hp0] at hdp; exact hdp.elim
      | some ip0 =>
        rw [hp0] at hdp; obtain ⟨-, -, hmd⟩ := hdp; rw [him] at hmd
        rcases ip0 with ⟨mp0, ty0, c0⟩
        cases mp0 with
        | nonref => rw [hnru p ty0 c0 hp0, Option.some.injEq] at hip; subst hip; cases him
        | persistent | token => exact hmd.elim
        | obj n0 e0 b0 =>
          obtain ⟨rfl, -, hb0⟩ := hmd
          rcases hb0 with h_eq | ⟨-, hnone⟩
          · exact hchain.p_back _ n e0 ps hp0 (by simp [h_eq]) q hq
          · cases hnone),
    (fun z q j hzS hzp hf => by
      obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp (hX.2.1 z (q, j) hf)
      refine ⟨hqS, fun iz nz ez bz hiz him => ?_, fun hqp => ?_⟩
      · have hdz := hdt z; rw [hiz] at hdz
        cases hz0_ : Γ z with
        | none => rw [hz0_] at hdz; exact hdz.elim
        | some iz0 =>
          rw [hz0_] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [him] at hmd
          obtain ⟨h0, hnr, -⟩ := hz0 z iz0 hzS hzp hz0_
          rcases iz0 with ⟨m0, _, _⟩
          cases m0 with
          | nonref => exact absurd hmd.1 (by simp [hnr rfl])
          | persistent | token => exact hmd.elim
          | obj n0 e0 b0 =>
            obtain ⟨rfl, -, hb⟩ := hmd; have := h0 nz e0 b0 rfl; subst this
            rcases hb with h_eq | ⟨hpos, -⟩
            · rw [h_eq]; exact hzb _ 0 e0 b0 hz0_ rfl
            · omega
      · cases h2q : Γ₂ q with
        | none => exact .inl rfl
        | some _ =>
          rcases hqzb hqp with hqn | hqzb'
          · rw [hdt.weak.dom hqn] at h2q; cases h2q
          · exact .inr (zeroBackedBy_of_drops hdt hwf₂ hqzb' (.inr (by simp [h2q])))),
    (fun z iz nz ez ps hzS hzp hiz him => by
      have hdz := hdt z; rw [hiz] at hdz
      cases hz0_ : Γ z with
      | none => rw [hz0_] at hdz; exact hdz.elim
      | some iz0 =>
        rw [hz0_] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [him] at hmd
        obtain ⟨h0, hnr, -⟩ := hz0 z iz0 hzS hzp hz0_
        rcases iz0 with ⟨m0, _, _⟩
        cases m0 with
        | nonref => exact absurd hmd.1 (by simp [hnr rfl])
        | persistent | token => exact hmd.elim
        | obj n0 e0 b0 =>
          obtain ⟨rfl, -, hb⟩ := hmd; have := h0 nz e0 b0 rfl; subst this
          rcases hb with h_eq | ⟨hpos, -⟩
          · obtain ⟨hne, hq⟩ := hchain.in_back z _ 0 e0 ps hzS hzp hz0_ (by simp [h_eq])
            refine ⟨hne, fun q hqm => ⟨(hq q hqm).1, ?_⟩⟩
            obtain ⟨jq, hjq, -, -⟩ := hwf₂ z iz 0 ez ps hiz him q hqm
            exact zeroBackedBy_of_drops hdt hwf₂ (hq q hqm).2 (.inr (by simp [hjq]))
          · omega),
    (fun w q j hw hf => hchain.out_fld w q j hw (hX.2.1 w (q, j) hf)),
    (fun w iw nw ew ps hw hiw him q hq => by
      have hdw := hdt w; rw [hiw] at hdw
      cases hw0 : Γ w with
      | none => rw [hw0] at hdw; exact hdw.elim
      | some iw0 =>
        rw [hw0] at hdw; obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd
        rcases iw0 with ⟨mw0, ty0, c0⟩
        cases mw0 with
        | nonref => rw [hnru w ty0 c0 hw0, Option.some.injEq] at hiw; subst hiw; cases him
        | persistent | token => exact hmd.elim
        | obj nw0 ew0 bw0 =>
          obtain ⟨rfl, -, hbw⟩ := hmd
          rcases hbw with h_eq | ⟨-, hnone⟩
          · exact hchain.out_back w _ nw ew0 ps hw hw0 (by simp [h_eq]) q hq
          · cases hnone),
    (fun z iz e b hzS hiz him => by
      by_cases ezp : z = p
      · subst ezp; exact .self
      · have hdz := hdt z; rw [hiz] at hdz
        cases hz0_ : Γ z with
        | none => rw [hz0_] at hdz; exact hdz.elim
        | some iz0 =>
          rw [hz0_] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [him] at hmd
          obtain ⟨h0, hnr, -⟩ := hz0 z iz0 hzS ezp hz0_
          rcases iz0 with ⟨m0, _, _⟩
          cases m0 with
          | nonref => exact absurd hmd.1 (by simp [hnr rfl])
          | persistent | token => exact hmd.elim
          | obj n0 e0 b0 =>
            obtain ⟨rfl, -⟩ := hmd
            exact zeroBackedBy_of_drops hdt hwf₂ (hchain.zero_in z _ e0 b0 hzS hz0_ rfl) (.inr (by simp [hiz])))⟩,
    allInnerZero_drops hz0 hdt⟩

private theorem chainIn_convert {Γ : RcCtx} {X : TokCtx} {p t : FVarId} {S : List FVarId} {ti : TokInfo}
    (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S) (htok : X.toks t = some ti) :
    ChainIn (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X.setTok t none) p S ∧
    AllInnerZero (Γ.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p S := by
  have htS : t ∉ S := fun h => by have := hchain.noTok t h; rw [htok] at this; cases this
  have htp : t ≠ p := fun e => by subst e; exact htS hchain.mem_p
  refine ⟨⟨hchain.mem_p,
    fun z hz => by
      have hzt : z ≠ t := fun e => by subst e; exact htS hz
      simpa [TokCtx.setTok, hzt] using hchain.noTok z hz,
    fun q j hf => by
      obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
      refine ⟨hqS, fun iq hiq => ?_,
        fun ip n e ps hip him => hqps ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him⟩
      by_cases eqt : q = t
      · subst eqt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiq; subst hiq; intro h; cases h
      · exact hqnr iq (by simpa [RcCtx.set, eqt] using hiq),
    fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [RcCtx.set, Ne.symm htp] using hip) him,
    fun z q j hzS hzp hf => by
      obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp hf
      have hzt : z ≠ t := fun e => by subst e; exact htS hzS
      have hqt : q ≠ t := fun e => by subst e; exact htS hqS
      exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [RcCtx.set, hzt] using hiz) him,
        fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [RcCtx.set, hqt] using hn))
          (fun hz' => .inr (zeroBackedBy_set_outside htS hz'))⟩,
    fun z iz nz ez ps hzS hzp hiz him => by
      have hzt : z ≠ t := fun e => by subst e; exact htS hzS
      obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp (by simpa [RcCtx.set, hzt] using hiz) him
      exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, zeroBackedBy_set_outside htS (hq q hqm).2⟩⟩,
    hchain.out_fld,
    fun w iw nw ew ps hw hiw him q hq => by
      by_cases ewt : w = t
      · subst ewt; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
      · exact hchain.out_back w iw nw ew ps hw (by simpa [RcCtx.set, ewt] using hiw) him q hq,
    fun z iz e b hzS hiz him => by
      have hzt : z ≠ t := fun e => by subst e; exact htS hzS
      exact zeroBackedBy_set_outside htS (hchain.zero_in z iz e b hzS (by simpa [RcCtx.set, hzt] using hiz) him)⟩,
    fun z iz hzS hzp hiz => by
      have hzt : z ≠ t := fun e => by subst e; exact htS hzS
      exact hz0 z iz hzS hzp (by simpa [RcCtx.set, hzt] using hiz)⟩

private theorem chainIn_consumeArg {Γ Γ₂ : RcCtx} {X : TokCtx} {p y : FVarId} {S : List FVarId}
    (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S)
    (hcons : Γ.consumeArg (.fvar y) = some Γ₂) :
    ChainIn Γ₂ X p S ∧ AllInnerZero Γ₂ p S := by
  have hzb2 : ∀ {w}, ZeroBackedBy Γ p S w → ZeroBackedBy Γ₂ p S w := by
    intro w hzb
    by_cases hyS : y ∈ S
    · by_cases eyp : y = p
      · subst eyp; induction hzb with
        | self => exact .self
        | @step x ix ex ps r hxS hx hxm hr _ ih =>
          by_cases exy : x = y
          · subst exy; exact .self
          · exact .step hxS (by rw [consumeArg_ne hcons exy]; exact hx) hxm hr ih
      · -- `y ∈ S, y ≠ p`: by `AllInnerZero`, `consumeArg` must leave `Γ₂ = Γ`!
        have heq : Γ₂ = Γ := by
          simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
          cases hy : Γ y with
          | none => rw [hy] at hcons; cases hcons
          | some iy =>
            rw [hy] at hcons; obtain ⟨h0, -, hnp⟩ := hz0 y iy hyS eyp hy
            rcases iy with ⟨my, _, _⟩
            cases my with
            | nonref => cases hcons; rfl
            | persistent => exact absurd rfl hnp
            | token => cases hcons
            | obj ny ey by_ =>
              have := h0 ny ey by_ rfl; subst this; simp at hcons
        subst heq; exact hzb
    · exact zeroBackedBy_consume_ne hcons hzb
  have hcons_back : ∀ z iz nz ez ps, Γ₂ z = some iz → iz.mode = .obj nz ez (some ps) →
      ∃ iz0 nz0 ez0, Γ z = some iz0 ∧ iz0.mode = .obj nz0 ez0 (some ps) := by
    intro z iz nz ez ps hz hzm
    by_cases ezy : z = y
    · subst ezy; simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hy : Γ z with
      | none => rw [hy] at hcons; cases hcons
      | some iy =>
        rw [hy] at hcons; rcases iy with ⟨my, _, _⟩
        cases my with
        | nonref | persistent => cases hcons; rw [hy, Option.some.injEq] at hz; subst hz; cases hzm
        | token => cases hcons
        | obj ny ey by_ =>
          simp only at hcons; split at hcons
          · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hz
            cases hmo : Mode.obj? (ny - 1) by_ with
            | none => rw [hmo] at hz; cases hz
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hz; subst hz
              have hm' : m' = .obj (ny - 1) false by_ := by
                simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm'; simp only [Mode.obj.injEq] at hzm; obtain ⟨-, -, rfl⟩ := hzm
              exact ⟨_, ny, ey, rfl, rfl⟩
          · cases hcons
    · rw [consumeArg_ne hcons ezy] at hz; exact ⟨iz, nz, ez, hz, hzm⟩
  have hinner_eq : ∀ z, z ∈ S → z ≠ p → Γ₂ z = Γ z := by
    intro z hzS hzp
    by_cases ezy : z = y
    · subst ezy; simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
      cases hy : Γ z with
      | none => rw [hy] at hcons; cases hcons
      | some iy =>
        rw [hy] at hcons; obtain ⟨h0, -, hnp⟩ := hz0 z iy hzS hzp hy
        rcases iy with ⟨my, _, _⟩
        cases my with
        | nonref => cases hcons; exact hy
        | persistent => exact absurd rfl hnp
        | token => cases hcons
        | obj ny ey by_ => have := h0 ny ey by_ rfl; subst this; simp at hcons
    · exact consumeArg_ne hcons ezy
  refine ⟨⟨hchain.mem_p, hchain.noTok,
    fun q j hf => by
      obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
      refine ⟨hqS, not_nonref_of_consumeArg hcons hqnr, fun ip n e ps hip him => ?_⟩
      obtain ⟨ip0, n0, e0, hp0, hpm0⟩ := hcons_back p ip n e ps hip him
      exact hqps ip0 n0 e0 ps hp0 hpm0,
    fun ip n e ps hip him => by
      obtain ⟨ip0, n0, e0, hp0, hpm0⟩ := hcons_back p ip n e ps hip him
      exact hchain.p_back ip0 n0 e0 ps hp0 hpm0,
    fun z q j hzS hzp hf => by
      obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp hf
      rw [hinner_eq z hzS hzp]
      exact ⟨hqS, hzb, fun hqp => by
        rw [hinner_eq q hqS hqp]
        exact (hqzb hqp).elim .inl (fun hz' => .inr (hzb2 hz'))⟩,
    fun z iz nz ez ps hzS hzp hiz him => by
      rw [hinner_eq z hzS hzp] at hiz
      obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp hiz him
      exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb2 (hq q hqm).2⟩⟩,
    hchain.out_fld,
    fun w iw nw ew ps hw hiw him => by
      obtain ⟨iw0, nw0, ew0, hw0, hwm0⟩ := hcons_back w iw nw ew ps hiw him
      exact hchain.out_back w iw0 nw0 ew0 ps hw hw0 hwm0,
    fun z iz e b hzS hiz him => by
      by_cases ezp : z = p
      · subst ezp; exact .self
      · rw [hinner_eq z hzS ezp] at hiz
        exact hzb2 (hchain.zero_in z iz e b hzS hiz him)⟩,
    fun z iz hzS hzp hiz => by rw [hinner_eq z hzS hzp] at hiz; exact hz0 z iz hzS hzp hiz⟩

private theorem chainIn_cover_X {Γ : RcCtx} {X : TokCtx} {p t : FVarId} {S : List FVarId}
    {ti : TokInfo} {j : Nat}
    (hchain : ChainIn Γ X p S) (htok : X.toks t = some ti) :
    ChainIn Γ (((X.clearFld t j).setFld t none).setTok t
      (some { ti with garbage := ti.garbage.filter (· ≠ j) })) p S := by
  let X₂ := ((X.clearFld t j).setFld t none).setTok t (some { ti with garbage := ti.garbage.filter (· ≠ j) })
  have htok_none : ∀ w, X.toks w = none → X₂.toks w = none := fun w hw => by
    have hwt : w ≠ t := fun e => by subst e; rw [hw] at htok; cases htok
    simpa [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using hw
  have hfld_sub : ∀ w f, X₂.flds w = some f → X.flds w = some f := fun w f hf => by
    simp only [X₂, TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
    split at hf
    · cases hf
    · split at hf
      · cases hf
      · exact hf
  exact ⟨hchain.mem_p, fun z hz => htok_none z (hchain.noTok z hz),
    fun q k hf => hchain.p_fld q k (hfld_sub p (q, k) hf), hchain.p_back,
    fun z q k hz hzp hf => hchain.in_fld z q k hz hzp (hfld_sub z (q, k) hf), hchain.in_back,
    fun w q k hw hf => hchain.out_fld w q k hw (hfld_sub w (q, k) hf), hchain.out_back, hchain.zero_in⟩

private theorem chainIn_reback {Γ : RcCtx} {X : TokCtx} {p z q : FVarId} {S : List FVarId}
    {j nz nq : Nat} {ez eq_ : Bool} {bz : Option (List FVarId)} {iz iq : VarInfo}
    (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S)
    (hfld : X.flds z = some (q, j)) (hzq : z ≠ q)
    (hz : Γ z = some iz) (hzm : iz.mode = .obj nz ez bz)
    (hq : Γ q = some iq) (hqm : iq.mode = .obj nq eq_ none) :
    ChainIn (Γ.set z (some { iz with mode := .obj nz false (some [q]) })) X p S ∧
    AllInnerZero (Γ.set z (some { iz with mode := .obj nz false (some [q]) })) p S := by
  let Γ' := Γ.set z (some { iz with mode := .obj nz false (some [q]) })
  by_cases hzS : z ∈ S
  · by_cases ezp : z = p
    · subst ezp
      obtain ⟨hqS, -, -⟩ := hchain.p_fld q j hfld
      have hzb' : ∀ {w}, ZeroBackedBy Γ z S w → ZeroBackedBy Γ' z S w := by
        intro w hzb; induction hzb with
        | self => exact .self
        | @step x ix ex ps r hxS hx hxm hr _ ih =>
          by_cases exz : x = z
          · subst exz; exact .self
          · exact .step hxS (by simp [Γ', RcCtx.set, exz, hx]) hxm hr ih
      refine ⟨⟨hchain.mem_p, hchain.noTok,
        fun r j' hf' => by
          obtain ⟨hrS, hrnr, -⟩ := hchain.p_fld r j' hf'
          have hrq : r = q := by rw [hfld, Option.some.injEq, Prod.mk.injEq] at hf'; exact hf'.1.symm
          subst hrq
          refine ⟨hrS, fun ir hir => hrnr ir (by simpa [Γ', RcCtx.set, Ne.symm hzq] using hir),
            fun ip n e ps hip him => by
              simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; cases him; rfl⟩,
        fun ip n e ps hip him r hr => by
          simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; cases him
          simp only [List.mem_singleton] at hr; subst hr; exact hqS,
        fun w r j' hw hwp hf' => by
          obtain ⟨hrS, hwb, hrzb⟩ := hchain.in_fld w r j' hw hwp hf'
          exact ⟨hrS, fun iw nw ew bw hiw him => hwb iw nw ew bw (by simpa [Γ', RcCtx.set, hwp] using hiw) him,
            fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ', RcCtx.set, hrp] using hn))
              (fun hz' => .inr (hzb' hz'))⟩,
        fun w iw nw ew ps hw hwp hiw him => by
          obtain ⟨hne, hr⟩ := hchain.in_back w iw nw ew ps hw hwp (by simpa [Γ', RcCtx.set, hwp] using hiw) him
          exact ⟨hne, fun r hrm => ⟨(hr r hrm).1, hzb' (hr r hrm).2⟩⟩,
        hchain.out_fld,
        fun w iw nw ew ps hw hiw him => by
          have hwz : w ≠ z := fun e => by subst e; exact hw hchain.mem_p
          exact hchain.out_back w iw nw ew ps hw (by simpa [Γ', RcCtx.set, hwz] using hiw) him,
        fun w iw e b hw hiw him => by
          by_cases ewz : w = z
          · subst ewz; exact .self
          · exact hzb' (hchain.zero_in w iw e b hw (by simpa [Γ', RcCtx.set, ewz] using hiw) him)⟩,
        fun w iw hw hwp hiw => hz0 w iw hw hwp (by simpa [Γ', RcCtx.set, hwp] using hiw)⟩
    · obtain ⟨hqS, hzb_z, hqzb⟩ := hchain.in_fld z q j hzS ezp hfld
      have eqp : q = p := by
        by_cases h : q = p
        · exact h
        · rcases hqzb h with hqn | hqzb'
          · rw [hqn] at hq; cases hq
          · obtain ⟨jq, eq', ps', hjq, hjqm⟩ := zeroBackedBy_mode_of_ne hqzb' h
            rw [hq, Option.some.injEq] at hjq; subst hjq; rw [hqm] at hjqm; cases hjqm
      subst eqp
      have hnz0 : nz = 0 := (hz0 z iz hzS ezp hz).1 nz ez bz hzm
      subst hnz0
      have hzb' : ∀ {w}, ZeroBackedBy Γ q S w → ZeroBackedBy Γ' q S w := by
        intro w hzb; induction hzb with
        | self => exact .self
        | @step x ix ex ps r hxS hx hxm hr _ ih =>
          by_cases exz : x = z
          · subst exz; exact .step hzS (show Γ' x = some { iz with mode := .obj 0 false (some [q]) } by simp [Γ']) rfl List.mem_cons_self .self
          · exact .step hxS (by simp [Γ', RcCtx.set, exz, hx]) hxm hr ih
      refine ⟨⟨hchain.mem_p, hchain.noTok,
        fun r j' hf' => by
          obtain ⟨hrS, hrnr, hrps⟩ := hchain.p_fld r j' hf'
          have hrz : r ≠ z := fun e => by subst e; exact hrS hzS
          exact ⟨hrS, fun ir hir => hrnr ir (by simpa [Γ', RcCtx.set, hrz] using hir),
            fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ', RcCtx.set, Ne.symm ezp] using hip) him⟩,
        fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [Γ', RcCtx.set, Ne.symm ezp] using hip) him,
        fun w r j' hw hwp hf' => by
          obtain ⟨hrS, hwb, hrzb⟩ := hchain.in_fld w r j' hw hwp hf'
          refine ⟨hrS, fun iw nw ew bw hiw him => ?_, fun hrp => ?_⟩
          · by_cases ewz : w = z
            · subst ewz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
              rw [hfld, Option.some.injEq, Prod.mk.injEq] at hf'; rw [hf'.1]
            · exact hwb iw nw ew bw (by simpa [Γ', RcCtx.set, ewz] using hiw) him
          · by_cases erz : r = z
            · subst erz; exact .inr (.step hzS (show Γ' r = some { iz with mode := .obj 0 false (some [q]) } by simp [Γ']) rfl List.mem_cons_self .self)
            · exact (hrzb hrp).elim (fun hn => .inl (by simpa [Γ', RcCtx.set, erz] using hn))
                (fun hz' => .inr (hzb' hz')),
        fun w iw nw ew ps hw hwp hiw him => by
          by_cases ewz : w = z
          · subst ewz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; cases him
            exact ⟨by simp, fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨hchain.mem_p, .self⟩⟩
          · obtain ⟨hne, hr⟩ := hchain.in_back w iw nw ew ps hw hwp (by simpa [Γ', RcCtx.set, ewz] using hiw) him
            exact ⟨hne, fun r hrm => ⟨(hr r hrm).1, hzb' (hr r hrm).2⟩⟩,
        hchain.out_fld,
        fun w iw nw ew ps hw hiw him => by
          have hwz : w ≠ z := fun e => by subst e; exact hw hzS
          exact hchain.out_back w iw nw ew ps hw (by simpa [Γ', RcCtx.set, hwz] using hiw) him,
        fun w iw e b hw hiw him => by
          by_cases ewz : w = z
          · subst ewz; exact .step hzS (show Γ' w = some { iz with mode := .obj 0 false (some [q]) } by simp [Γ']) rfl List.mem_cons_self .self
          · exact hzb' (hchain.zero_in w iw e b hw (by simpa [Γ', RcCtx.set, ewz] using hiw) him)⟩,
        fun w iw hw hwp hiw => by
          by_cases ewz : w = z
          · subst ewz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
            exact ⟨(fun _ _ _ h => by cases h; rfl), (fun h => by cases h), (fun h => by cases h)⟩
          · exact hz0 w iw hw hwp (by simpa [Γ', RcCtx.set, ewz] using hiw)⟩
  · have hqS : q ∉ S := hchain.out_fld z q j hzS hfld
    have hzp : z ≠ p := fun e => by subst e; exact hzS hchain.mem_p
    have hzb' : ∀ {w}, ZeroBackedBy Γ p S w → ZeroBackedBy Γ' p S w := zeroBackedBy_set_outside hzS
    refine ⟨⟨hchain.mem_p, hchain.noTok,
      fun r j' hf' => by
        obtain ⟨hrS, hrnr, hrps⟩ := hchain.p_fld r j' hf'
        refine ⟨hrS, fun ir hir => ?_,
          fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ', RcCtx.set, Ne.symm hzp] using hip) him⟩
        by_cases erz : r = z
        · subst erz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hir; subst hir; intro h; cases h
        · exact hrnr ir (by simpa [Γ', RcCtx.set, erz] using hir),
      fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [Γ', RcCtx.set, Ne.symm hzp] using hip) him,
      fun w r j' hw hwp hf' => by
        obtain ⟨hrS, hwb, hrzb⟩ := hchain.in_fld w r j' hw hwp hf'
        have hwz : w ≠ z := fun e => by subst e; exact hzS hw
        have hrz : r ≠ z := fun e => by subst e; exact hzS hrS
        exact ⟨hrS, fun iw nw ew bw hiw him => hwb iw nw ew bw (by simpa [Γ', RcCtx.set, hwz] using hiw) him,
          fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ', RcCtx.set, hrz] using hn))
            (fun hz' => .inr (hzb' hz'))⟩,
      fun w iw nw ew ps hw hwp hiw him => by
        have hwz : w ≠ z := fun e => by subst e; exact hzS hw
        obtain ⟨hne, hr⟩ := hchain.in_back w iw nw ew ps hw hwp (by simpa [Γ', RcCtx.set, hwz] using hiw) him
        exact ⟨hne, fun r hrm => ⟨(hr r hrm).1, hzb' (hr r hrm).2⟩⟩,
      hchain.out_fld,
      fun w iw nw ew ps hw hiw him r hr => by
        by_cases ewz : w = z
        · subst ewz; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
          cases him; simp only [List.mem_singleton] at hr; subst hr; exact hqS
        · exact hchain.out_back w iw nw ew ps hw (by simpa [Γ', RcCtx.set, ewz] using hiw) him r hr,
      fun w iw e b hw hiw him => by
        have hwz : w ≠ z := fun e => by subst e; exact hzS hw
        exact hzb' (hchain.zero_in w iw e b hw (by simpa [Γ', RcCtx.set, hwz] using hiw) him)⟩,
      fun w iw hw hwp hiw => by
        have hwz : w ≠ z := fun e => by subst e; exact hzS hw
        exact hz0 w iw hw hwp (by simpa [Γ', RcCtx.set, hwz] using hiw)⟩

private theorem chainIn_single_let_oproj {Γ Γ'' : RcCtx} {X : TokCtx} {d : LetDecl .impure}
    {i : Nat} {parent : FVarId} {h1}
    (hv : d.value = .oproj i parent h1) (hwf : Γ.WF)
    (hfrΓ : Γ d.fvarId = none) (hfrX : X.toks d.fvarId = none)
    (hnf : NotFlag X d.fvarId) (hnp : NoFldParent X d.fvarId)
    (hpar_ref : ∃ ip, Γ parent = some ip ∧ ip.IsRef)
    (hd : (Γ.bind d.fvarId d.type (.obj 0 false (some [parent]))).DropsTo Γ'')
    (hnru : NoNonrefUpgrade (Γ.bind d.fvarId d.type (.obj 0 false (some [parent]))) Γ'') :
    ChainIn Γ'' (X.bindLet d.fvarId d.value) d.fvarId [d.fvarId] ∧
    (∀ ip e, Γ'' d.fvarId = some ip → ip.mode ≠ .obj 0 e none) ∧
    NotUpgradeable Γ'' d.fvarId false ∧
    (∀ ip, Γ'' d.fvarId = some ip → ip.ctor? = none) ∧
    NotFlag (X.bindLet d.fvarId d.value) d.fvarId ∧
    NoFldParent (X.bindLet d.fvarId d.value) d.fvarId := by
  obtain ⟨ipar, hpar, hpar_r⟩ := hpar_ref
  have hne_dp : d.fvarId ≠ parent := fun e => by subst e; rw [hfrΓ] at hpar; cases hpar
  have hpar_nn : ∀ iq, Γ'' parent = some iq → iq.mode ≠ .nonref := by
    refine not_nonref_of_drops hd fun iq hq => ?_
    simp only [RcCtx.bind, RcCtx.set, Ne.symm hne_dp, ↓reduceIte, hpar, Option.some.injEq] at hq
    subst hq; rcases ipar with ⟨mp, _, _⟩; cases mp with | nonref => exact False.elim hpar_r | _ => intro h; cases h
  have hd_orig : ∀ ip e, (Γ.bind d.fvarId d.type (.obj 0 false (some [parent]))) d.fvarId = some ip →
      ip.mode ≠ .obj 0 e none := by
    intro ip e hip; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip
    by_cases hpr : d.type.isPossibleRef = true <;> simp [hpr]
  have hd_back : ∀ ip n e ps, Γ'' d.fvarId = some ip → ip.mode = .obj n e (some ps) → ps = [parent] := by
    intro ip n e ps hip him
    have hdd := hd d.fvarId; rw [hip] at hdd
    simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hdd
    by_cases hpr : d.type.isPossibleRef = true
    · simp only [hpr, ↓reduceIte] at hdd; obtain ⟨-, -, hmd⟩ := hdd; rw [him] at hmd
      obtain ⟨rfl, -, hb⟩ := hmd; rcases hb with h | ⟨hpos, -⟩
      · exact Option.some.inj h
      · omega
    · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hdd; obtain ⟨-, -, hmd⟩ := hdd; rw [him] at hmd
      exact False.elim hmd.1
  refine ⟨⟨List.mem_cons_self,
    (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; simpa [TokCtx.bindLet] using hfrX),
    (fun q j hf => by
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, ↓reduceIte, hv,
        Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨by simp [Ne.symm hne_dp], hpar_nn, hd_back⟩),
    (fun ip n e ps hip him q hq => by
      have := hd_back ip n e ps hip him; subst this
      simp only [List.mem_singleton] at hq; subst hq; simp [Ne.symm hne_dp]),
    (fun z _ _ hz hzp _ => absurd (List.mem_singleton.1 hz) hzp),
    (fun z _ _ _ _ hz hzp _ _ => absurd (List.mem_singleton.1 hz) hzp),
    (fun w q j hw hf => by
      have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hwd, ↓reduceIte] at hf
      intro hq; simp only [List.mem_singleton] at hq; subst hq; exact hnp w j hf),
    (fun w iw nw ew ps hw hiw him q hq => by
      intro hqm; simp only [List.mem_singleton] at hqm; subst hqm
      have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
      have hdw := hd w; simp only [RcCtx.bind, RcCtx.set, hwd, ↓reduceIte, hiw] at hdw
      cases hw0 : Γ w with
      | none => rw [hw0] at hdw; exact hdw.elim
      | some iw0 =>
        rw [hw0] at hdw; obtain ⟨-, -, hmd⟩ := hdw; rw [him] at hmd
        rcases iw0 with ⟨mw0, tyw0, cw0⟩
        cases mw0 with
        | nonref =>
          have := hnru w tyw0 cw0 (by simp [RcCtx.bind, RcCtx.set, hwd, hw0])
          rw [this, Option.some.injEq] at hiw; subst hiw; cases him
        | persistent | token => exact hmd.elim
        | obj nw0 ew0 bw0 =>
          obtain ⟨rfl, -, hbw⟩ := hmd
          rcases hbw with hbw_eq | ⟨-, hnone⟩
          · obtain ⟨jq, hjq, -, -⟩ := hwf w _ nw ew0 ps hw0 (by simp [hbw_eq]) d.fvarId hq
            rw [hfrΓ] at hjq; cases hjq
          · cases hnone),
    (fun z _ _ _ hz _ _ => by simp only [List.mem_singleton] at hz; subst hz; exact .self)⟩,
    not_obj_zero_none_of_drops hd hd_orig,
    notUpgradeable_drops (fun iy hy hmn => by
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hy; subst hy
      by_cases hpr : d.type.isPossibleRef = true
      · simp [hpr] at hmn
      · exact .inr (Bool.eq_false_iff.2 hpr)) hd,
    fun ip hip => by
      have hdd := hd d.fvarId; rw [hip] at hdd; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hdd
      rcases hdd.2.1 with h | h <;> exact h,
    fun t ti ht => by
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at ht
      exact hnf t ti ht,
    fun y j hf => by
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf
      split at hf
      · rw [hv] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; exact hne_dp hf.1.symm
      · exact hnp y j hf⟩

private theorem chainIn_single_tokOproj {Γ : RcCtx} {X : TokCtx} {d : LetDecl .impure}
    {i : Nat} {t : FVarId} {ti : TokInfo} {h1}
    (hv : d.value = .oproj i t h1) (hwf : Γ.WF) (hdisj : Disj Γ X)
    (hfrΓ : Γ d.fvarId = none) (hfrX : X.toks d.fvarId = none) (htok : X.toks t = some ti)
    (hty : d.type = ImpureType.tobject) (hnf : NotFlag X d.fvarId) (hnp : NoFldParent X d.fvarId) :
    let Γ' := Γ.bind d.fvarId d.type (.obj 1 false none)
    let X' := (X.bindLet d.fvarId d.value).setTok t (some { ti with garbage := i :: ti.garbage })
    ChainIn Γ' X' d.fvarId [d.fvarId] ∧
    (∀ ip e, Γ' d.fvarId = some ip → ip.mode ≠ .obj 0 e none) ∧
    NotUpgradeable Γ' d.fvarId false ∧
    (∀ ip, Γ' d.fvarId = some ip → ip.ctor? = none) ∧
    NotFlag X' d.fvarId ∧
    NoFldParent X' d.fvarId := by
  have hne_dt : d.fvarId ≠ t := fun e => by subst e; rw [hfrX] at htok; cases htok
  have hpr : d.type.isPossibleRef = true := by rw [hty]; rfl
  have hgt : Γ t = none := by
    cases h : Γ t with
    | none => rfl
    | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
  refine ⟨⟨List.mem_cons_self,
    (fun z hz => by
      simp only [List.mem_singleton] at hz; subst hz
      simpa [TokCtx.setTok, TokCtx.bindLet, hne_dt] using hfrX),
    (fun q j hf => by
      simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
        ↓reduceIte, hv, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      refine ⟨by simp [Ne.symm hne_dt], fun iq hiq => ?_, fun ip n e ps hip him => ?_⟩
      · simp [RcCtx.bind, RcCtx.set, Ne.symm hne_dt, hgt] at hiq
      · simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr, Option.some.injEq] at hip; subst hip; cases him),
    (fun ip n e ps hip him => by
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr, Option.some.injEq] at hip; subst hip; cases him),
    (fun z _ _ hz hzp _ => absurd (List.mem_singleton.1 hz) hzp),
    (fun z _ _ _ _ hz hzp _ _ => absurd (List.mem_singleton.1 hz) hzp),
    (fun w q j hw hf => by
      have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
      simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
        hwd, ↓reduceIte] at hf
      intro hq; simp only [List.mem_singleton] at hq; subst hq; exact hnp w j hf),
    (fun w iw nw ew ps hw hiw him q hq => by
      intro hqm; simp only [List.mem_singleton] at hqm; subst hqm
      have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
      simp only [RcCtx.bind, RcCtx.set, hwd, ↓reduceIte] at hiw
      obtain ⟨jq, hjq, -, -⟩ := hwf w iw nw ew ps hiw him d.fvarId hq
      rw [hfrΓ] at hjq; cases hjq),
    (fun z _ _ _ hz _ _ => by simp only [List.mem_singleton] at hz; subst hz; exact .self)⟩,
    (fun ip e hip => by
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr, Option.some.injEq] at hip; subst hip; intro h; cases h),
    (fun iy hy hmn => by
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr, Option.some.injEq] at hy; subst hy; cases hmn),
    (fun ip hip => by
      simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, hpr, Option.some.injEq] at hip; subst hip; rfl),
    (fun u ui hu => by
      simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hu
      by_cases e : u = t
      · subst e; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu; exact hnf u ti htok
      · simp only [e, ↓reduceIte] at hu; exact hnf u ui hu),
    (fun y j hf => by
      simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf
      split at hf
      · rw [hv] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; exact hne_dt hf.1.symm
      · exact hnp y j hf)⟩

private theorem chainIn_extend_let_oproj {Γ Γ'' : RcCtx} {X : TokCtx} {p q : FVarId}
    {S : List FVarId} {d : LetDecl .impure} {i : Nat} {h1}
    (hv : d.value = .oproj i q h1) (hwf : Γ.WF)
    (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S)
    (hqS : q ∈ S) (hq_ref : ∃ iq, Γ q = some iq ∧ iq.IsRef)
    (hdS : d.fvarId ∉ S) (hfrΓ : Γ d.fvarId = none) (hfrX : X.toks d.fvarId = none)
    (hnp : NoFldParent X d.fvarId)
    (hd : (Γ.bind d.fvarId d.type (.obj 0 false (some [q]))).DropsTo Γ'')
    (hnru : NoNonrefUpgrade (Γ.bind d.fvarId d.type (.obj 0 false (some [q]))) Γ'')
    (hwf'' : Γ''.WF) :
    ChainIn Γ'' (X.bindLet d.fvarId d.value) p (d.fvarId :: S) ∧
    AllInnerZero Γ'' p (d.fvarId :: S) ∧
    NoFldParent (X.bindLet d.fvarId d.value) d.fvarId ∧
    (∀ z iz nz ez ps, Γ'' z = some iz → iz.mode = .obj nz ez (some ps) → d.fvarId ∉ ps) := by
  let Γ' := Γ.bind d.fvarId d.type (.obj 0 false (some [q]))
  let X' := X.bindLet d.fvarId d.value
  have hdp : d.fvarId ≠ p := fun e => by subst e; exact hdS hchain.mem_p
  have hdq : d.fvarId ≠ q := fun e => by subst e; exact hdS hqS
  have hqzb : q ≠ p → ZeroBackedBy Γ p S q := by
    intro hqp; obtain ⟨iq, hq, hqr⟩ := hq_ref
    obtain ⟨h0, -, hnp_q⟩ := hz0 q iq hqS hqp hq
    rcases iq with ⟨mq, _, _⟩
    cases mq with
    | nonref | token => exact False.elim hqr
    | persistent => exact absurd rfl hnp_q
    | obj nq eq bq =>
      have := h0 nq eq bq rfl; subst this
      exact hchain.zero_in q _ eq bq hqS hq rfl
  have hzb' : ∀ {w}, ZeroBackedBy Γ p S w → ZeroBackedBy Γ' p (d.fvarId :: S) w := by
    intro w hzb; induction hzb with
    | self => exact .self
    | @step x ix ex ps r hxS hx hxm hr _ ih =>
      have hxd : x ≠ d.fvarId := fun e => by subst e; exact hdS hxS
      exact .step (List.mem_cons_of_mem _ hxS) (by simp [Γ', RcCtx.bind, RcCtx.set, hxd, hx]) hxm hr ih
  have hchain' : ChainIn Γ' X' p (d.fvarId :: S) := by
    refine ⟨List.mem_cons_of_mem _ hchain.mem_p,
      fun z hz => by
        simp only [X', TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        rcases List.mem_cons.1 hz with rfl | hz'
        · exact hfrX
        · exact hchain.noTok z hz',
      fun r j hf => by
        simp only [X', TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, Ne.symm hdp, ↓reduceIte] at hf
        obtain ⟨hrS, hrnr, hrps⟩ := hchain.p_fld r j hf
        have hrd : r ≠ d.fvarId := fun e => by subst e; exact hnp p j hf
        exact ⟨fun hm => (List.mem_cons.1 hm).elim hrd hrS,
          fun ir hir => hrnr ir (by simpa [Γ', RcCtx.bind, RcCtx.set, hrd] using hir),
          fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ', RcCtx.bind, RcCtx.set, Ne.symm hdp] using hip) him⟩,
      fun ip n e ps hip him r hr => by
        have h' : Γ p = some ip := by simpa [Γ', RcCtx.bind, RcCtx.set, Ne.symm hdp] using hip
        intro hrm; rcases List.mem_cons.1 hrm with rfl | hrS
        · obtain ⟨jq, hjq, -, -⟩ := hwf p ip n e ps h' him d.fvarId hr; rw [hfrΓ] at hjq; cases hjq
        · exact hchain.p_back ip n e ps h' him r hr hrS,
      fun z r j hzS hzp hf => by
        rcases List.mem_cons.1 hzS with rfl | hzS'
        · simp only [X', TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, ↓reduceIte, hv,
            Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf
          refine ⟨List.mem_cons_of_mem _ hqS, fun iz nz ez bz hiz him => ?_, fun hrp => .inr (hzb' (hqzb hrp))⟩
          simp only [Γ', RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
          by_cases hpr : d.type.isPossibleRef = true
          · simp only [hpr, ↓reduceIte] at him; cases him; rfl
          · simp [hpr] at him
        · have hzd : z ≠ d.fvarId := fun e => by subst e; exact hdS hzS'
          simp only [X', TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hzd, ↓reduceIte] at hf
          obtain ⟨hrS, hzb, hrzb⟩ := hchain.in_fld z r j hzS' hzp hf
          have hrd : r ≠ d.fvarId := fun e => by subst e; exact hdS hrS
          exact ⟨List.mem_cons_of_mem _ hrS,
            fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ', RcCtx.bind, RcCtx.set, hzd] using hiz) him,
            fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ', RcCtx.bind, RcCtx.set, hrd] using hn))
              (fun hz' => .inr (hzb' hz'))⟩,
      fun z iz nz ez ps hzS hzp hiz him => by
        rcases List.mem_cons.1 hzS with rfl | hzS'
        · simp only [Γ', RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
          by_cases hpr : d.type.isPossibleRef = true
          · simp only [hpr, ↓reduceIte, Mode.obj.injEq, Option.some.injEq] at him
            obtain ⟨-, -, rfl⟩ := him
            refine ⟨by simp, fun r hr => ?_⟩
            simp only [List.mem_singleton] at hr; subst hr
            refine ⟨List.mem_cons_of_mem _ hqS, ?_⟩
            by_cases eqp : r = p
            · subst eqp; exact .self
            · exact hzb' (hqzb eqp)
          · simp [hpr] at him
        · have hzd : z ≠ d.fvarId := fun e => by subst e; exact hdS hzS'
          obtain ⟨hne, hr⟩ := hchain.in_back z iz nz ez ps hzS' hzp (by simpa [Γ', RcCtx.bind, RcCtx.set, hzd] using hiz) him
          exact ⟨hne, fun r hrm => ⟨List.mem_cons_of_mem _ (hr r hrm).1, hzb' (hr r hrm).2⟩⟩,
      fun w r j hw hf => by
        have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
        have hwS : w ∉ S := fun h => hw (List.mem_cons_of_mem _ h)
        simp only [X', TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hwd, ↓reduceIte] at hf
        intro hrm; rcases List.mem_cons.1 hrm with rfl | hrS
        · exact hnp w j hf
        · exact hchain.out_fld w r j hwS hf hrS,
      fun w iw nw ew ps hw hiw him r hr => by
        have hwd : w ≠ d.fvarId := fun e => by subst e; exact hw List.mem_cons_self
        have hwS : w ∉ S := fun h => hw (List.mem_cons_of_mem _ h)
        have hw0 : Γ w = some iw := by simpa [Γ', RcCtx.bind, RcCtx.set, hwd] using hiw
        intro hrm; rcases List.mem_cons.1 hrm with rfl | hrS
        · obtain ⟨jq, hjq, -, -⟩ := hwf w iw nw ew ps hw0 him d.fvarId hr; rw [hfrΓ] at hjq; cases hjq
        · exact hchain.out_back w iw nw ew ps hwS hw0 him r hr hrS,
      fun z iz e b hzS hiz him => by
        rcases List.mem_cons.1 hzS with rfl | hzS'
        · simp only [Γ', RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
          by_cases hpr : d.type.isPossibleRef = true
          · simp only [hpr, ↓reduceIte, Mode.obj.injEq] at him; obtain ⟨-, -, rfl⟩ := him
            refine .step List.mem_cons_self (show Γ' d.fvarId = some ⟨.obj 0 false (some [q]), d.type, none⟩ by simp [Γ', RcCtx.bind, hpr]) rfl List.mem_cons_self ?_
            by_cases eqp : q = p
            · subst eqp; exact .self
            · exact hzb' (hqzb eqp)
          · simp [hpr] at him
        · have hzd : z ≠ d.fvarId := fun e => by subst e; exact hdS hzS'
          exact hzb' (hchain.zero_in z iz e b hzS' (by simpa [Γ', RcCtx.bind, RcCtx.set, hzd] using hiz) him)⟩
  have hz0' : AllInnerZero Γ' p (d.fvarId :: S) := by
    intro z iz hzS hzp hiz
    rcases List.mem_cons.1 hzS with rfl | hzS'
    · simp only [Γ', RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
      by_cases hpr : d.type.isPossibleRef = true
      · simp [hpr]
      · simp [hpr]
    · have hzd : z ≠ d.fvarId := fun e => by subst e; exact hdS hzS'
      exact hz0 z iz hzS' hzp (by simpa [Γ', RcCtx.bind, RcCtx.set, hzd] using hiz)
  obtain ⟨hchain'', hz0''⟩ := chainIn_weaken hchain' hz0' hd hnru hwf'' (.refl X')
  refine ⟨hchain'', hz0'',
    (fun y j hf => by
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at hf
      split at hf
      · rw [hv] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; exact hdq hf.1.symm
      · exact hnp y j hf),
    (fun z iz nz ez ps hz hzm hmem => by
      have hdz := hd z; rw [hz] at hdz
      by_cases ezd : z = d.fvarId
      · subst ezd; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hdz
        by_cases hpr : d.type.isPossibleRef = true
        · simp only [hpr, ↓reduceIte] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [hzm] at hmd
          obtain ⟨rfl, -, hb⟩ := hmd; rcases hb with h_eq | ⟨hpos, -⟩
          · have hps_eq : ps = [q] := Option.some.inj h_eq
            rw [hps_eq] at hmem; simp only [List.mem_singleton] at hmem; exact hdq hmem
          · omega
        · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [hzm] at hmd
          exact False.elim hmd.1
      · simp only [RcCtx.bind, RcCtx.set, ezd, ↓reduceIte] at hdz
        cases hz0_ : Γ z with
        | none => rw [hz0_] at hdz; exact hdz.elim
        | some iz0 =>
          rw [hz0_] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [hzm] at hmd
          rcases iz0 with ⟨mz0, tyz0, cz0⟩
          cases mz0 with
          | nonref =>
            have := hnru z tyz0 cz0 (by simp [RcCtx.bind, RcCtx.set, ezd, hz0_])
            rw [this, Option.some.injEq] at hz; subst hz; cases hzm
          | persistent | token => exact hmd.elim
          | obj nz0 ez0 bz0 =>
            obtain ⟨rfl, -, hbz⟩ := hmd
            rcases hbz with h_eq | ⟨-, hnone⟩
            · obtain ⟨jq, hjq, -, -⟩ := hwf z _ nz ez0 ps hz0_ (by simp [h_eq]) d.fvarId hmem
              rw [hfrΓ] at hjq; cases hjq
            · cases hnone)⟩

private theorem leaf_back_drops {Γ Γ₂ : RcCtx} {y : FVarId}
    (h : ∀ z iz nz ez ps, Γ z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps)
    (hdt : Γ.DropsTo Γ₂) (hnru : NoNonrefUpgrade Γ Γ₂) :
    ∀ z iz nz ez ps, Γ₂ z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps := by
  intro z iz nz ez ps hz hzm
  have hdz := hdt z; rw [hz] at hdz
  cases hz0 : Γ z with
  | none => rw [hz0] at hdz; exact hdz.elim
  | some iz0 =>
    rw [hz0] at hdz; obtain ⟨-, -, hmd⟩ := hdz; rw [hzm] at hmd
    rcases iz0 with ⟨mz0, tyz0, cz0⟩
    cases mz0 with
    | nonref => rw [hnru z tyz0 cz0 hz0, Option.some.injEq] at hz; subst hz; cases hzm
    | persistent | token => exact hmd.elim
    | obj nz0 ez0 bz0 =>
      obtain ⟨rfl, -, hbz⟩ := hmd
      rcases hbz with h_eq | ⟨-, hnone⟩
      · exact h z _ nz ez0 ps hz0 (by simp [h_eq])
      · cases hnone

private theorem leaf_back_consumeArg {Γ Γ₂ : RcCtx} {x y : FVarId}
    (h : ∀ z iz nz ez ps, Γ z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps)
    (hcons : Γ.consumeArg (.fvar x) = some Γ₂) :
    ∀ z iz nz ez ps, Γ₂ z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps := by
  intro z iz nz ez ps hz hzm
  by_cases ezx : z = x
  · subst ezx; simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
    cases hx : Γ z with
    | none => rw [hx] at hcons; cases hcons
    | some ix =>
      rw [hx] at hcons; rcases ix with ⟨mx, _, _⟩
      cases mx with
      | nonref | persistent => cases hcons; rw [hx, Option.some.injEq] at hz; subst hz; cases hzm
      | token => cases hcons
      | obj nx ex bx =>
        simp only at hcons; split at hcons
        · cases hcons; simp only [RcCtx.set, ↓reduceIte] at hz
          cases hmo : Mode.obj? (nx - 1) bx with
          | none => rw [hmo] at hz; cases hz
          | some m' =>
            rw [hmo, Option.map_some, Option.some.injEq] at hz; subst hz
            have hm' : m' = .obj (nx - 1) false bx := by
              simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
            subst hm'; simp only [Mode.obj.injEq] at hzm; obtain ⟨-, -, rfl⟩ := hzm
            exact h z _ nx ex ps hx rfl
        · cases hcons
  · rw [consumeArg_ne hcons ezx] at hz; exact h z iz nz ez ps hz hzm

private theorem nonrefDrops_weaken {Γ_out Γ_in Γ₂ : RcCtx}
    (hnd : NonrefDropsTo Γ_out Γ_in) (hdt : Γ_in.DropsTo Γ₂) (hwf₂ : Γ₂.WF) :
    Γ_out.DropsTo (cleanCtx Γ_out Γ₂) ∧
    NoNonrefUpgrade Γ_out (cleanCtx Γ_out Γ₂) ∧
    (cleanCtx Γ_out Γ₂).WF ∧
    NonrefDropsTo (cleanCtx Γ_out Γ₂) Γ₂ :=
  cleanCtx_spec (dropsTo_trans (nonrefDropsTo_drops hnd) hdt) hwf₂

private theorem nonrefDrops_consumeArg {Γ_out Γ_in Γ₂ : RcCtx} {X : TokCtx}
    {p y : FVarId} {S : List FVarId}
    (hwf_out : Γ_out.WF) (hchain : ChainIn Γ_out X p S) (hz0 : AllInnerZero Γ_out p S)
    (hnu_p : NotUpgradeable Γ_out p false)
    (hnd : NonrefDropsTo Γ_out Γ_in) (hcons : Γ_in.consumeArg (.fvar y) = some Γ₂) (hwf₂ : Γ₂.WF) :
    ∃ Γ_pre Γ_out₂,
      Γ_out.DropsTo Γ_pre ∧ Γ_pre.WF ∧
      (Γ_in.ArgObj (.fvar y) → Γ_pre.ArgObj (.fvar y)) ∧
      Γ_pre.consumeArg (.fvar y) = some Γ_out₂ ∧ Γ_out₂.WF ∧
      ChainIn Γ_out₂ X p S ∧ AllInnerZero Γ_out₂ p S ∧ NotUpgradeable Γ_out₂ p false ∧
      NonrefDropsTo Γ_out₂ Γ₂ ∧
      (∀ w iz nz ez ps, Γ_out₂ w = some iz → iz.mode = .obj nz ez (some ps) →
        ∃ iz0 nz0 ez0, Γ_out w = some iz0 ∧ iz0.mode = .obj nz0 ez0 (some ps)) := by
  have hwf_of_nd : ∀ {Γ_o Γ_i : RcCtx}, NonrefDropsTo Γ_o Γ_i → Γ_i.WF → Γ_o.WF := by
    intro Γ_o Γ_i hnd' hwf_i w iw nw ew ps hw hwm q hq
    rcases hnd' w with heq | ⟨_, _, hnr, -⟩
    · rw [heq] at hw
      obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_i w iw nw ew ps hw hwm q hq
      rcases hnd' q with heq' | ⟨tyq, cq, hnrq, hdpq⟩
      · exact ⟨jq, heq'.symm ▸ hjq, hjql, hjqig⟩
      · rw [hjq] at hdpq; exact ⟨⟨.nonref, tyq, cq⟩, hnrq, trivial, hdpq.1 ▸ hjqig⟩
    · rw [hnr, Option.some.injEq] at hw; subst hw; cases hwm
  rcases hnd y with heq | ⟨ty, c, hy0, hdp⟩
  · -- `Γ_out y = Γ_in y`: consume `y` directly on `Γ_out`!
    have hcons_out_ex : ∃ Γ_out₂, Γ_out.consumeArg (.fvar y) = some Γ_out₂ ∧
        Γ_out₂ y = Γ₂ y ∧ ∀ w, w ≠ y → Γ_out₂ w = Γ_out w := by
      simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons ⊢
      rw [heq]
      cases h1y : Γ_in y with
      | none => rw [h1y] at hcons; cases hcons
      | some iy =>
        rw [h1y] at hcons; rcases iy with ⟨my, tyy, cy⟩
        cases my with
        | nonref | persistent => cases hcons; exact ⟨Γ_out, rfl, heq, fun _ _ => rfl⟩
        | token => cases hcons
        | obj ny ey by_ =>
          simp only at hcons ⊢; split at hcons
          · rename_i hge; cases hcons
            exact ⟨Γ_out.set y ((Mode.obj? (ny - 1) by_).map ({ mode := ·, ty := tyy, ctor? := cy })),
              by simp [hge], by simp [RcCtx.set], fun w hw => by simp [RcCtx.set, hw]⟩
          · cases hcons
    obtain ⟨Γ_out₂, hcons_out, h2y_eq, h2ne⟩ := hcons_out_ex
    have hnd2 : NonrefDropsTo Γ_out₂ Γ₂ := fun w => by
      by_cases e : w = y
      · subst e; exact .inl h2y_eq
      · rw [h2ne w e, consumeArg_ne hcons e]; exact hnd w
    obtain ⟨hchain₂, hz0₂⟩ := chainIn_consumeArg hchain hz0 hcons_out
    refine ⟨Γ_out, Γ_out₂, .refl _, hwf_out,
      (fun ⟨iy, hiy, hobj⟩ => ⟨iy, heq.trans hiy, hobj⟩),
      hcons_out, hwf_of_nd hnd2 hwf₂, hchain₂, hz0₂, notUpgradeable_consumeArg hnu_p hcons_out, hnd2, ?_⟩
    intro w iz nz ez ps hw hwm
    by_cases e : w = y
    · subst e; simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons_out
      cases hy : Γ_out w with
      | none => rw [hy] at hcons_out; cases hcons_out
      | some iy =>
        rw [hy] at hcons_out; rcases iy with ⟨my, _, _⟩
        cases my with
        | nonref | persistent => cases hcons_out; rw [hy, Option.some.injEq] at hw; subst hw; cases hwm
        | token => cases hcons_out
        | obj ny ey by_ =>
          simp only at hcons_out; split at hcons_out
          · cases hcons_out; simp only [RcCtx.set, ↓reduceIte] at hw
            cases hmo : Mode.obj? (ny - 1) by_ with
            | none => rw [hmo] at hw; cases hw
            | some m' =>
              rw [hmo, Option.map_some, Option.some.injEq] at hw; subst hw
              have hm' : m' = .obj (ny - 1) false by_ := by simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
              subst hm'; simp only [Mode.obj.injEq] at hwm; obtain ⟨-, -, rfl⟩ := hwm
              exact ⟨_, ny, ey, rfl, rfl⟩
          · cases hcons_out
    · rw [h2ne w e] at hw; exact ⟨iz, nz, ez, hw, hwm⟩
  · -- `Γ_out y = some ⟨.nonref, ty, c⟩` and `DropPt (some ⟨.nonref, ty, c⟩) (Γ_in y)`
    have harg_out : Γ_in.ArgObj (.fvar y) → Γ_out.ArgObj (.fvar y) := by
      intro ⟨iy, hiy, hobj⟩; rw [hiy] at hdp
      exact ⟨_, hy0, by simpa [VarInfo.IsObj, hdp.1] using hobj⟩
    cases h2y : Γ₂ y with
    | some iy2 =>
      have hcons_out : Γ_out.consumeArg (.fvar y) = some Γ_out := by
        simp [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, hy0]
      have hdp2 : DropPt (some ⟨.nonref, ty, c⟩) (some iy2) := by
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases h1y : Γ_in y with
        | none => rw [h1y] at hcons; cases hcons
        | some iy1 =>
          rw [h1y] at hcons hdp; rcases iy1 with ⟨m1, ty1, c1⟩
          cases m1 with
          | nonref | persistent => cases hcons; rw [h1y, Option.some.injEq] at h2y; subst h2y; exact hdp
          | token => cases hcons
          | obj n1 e1 b1 =>
            simp only at hcons; split at hcons
            · cases hcons; simp only [RcCtx.set, ↓reduceIte] at h2y
              cases hmo : Mode.obj? (n1 - 1) b1 with
              | none => rw [hmo] at h2y; cases h2y
              | some m' =>
                rw [hmo, Option.map_some, Option.some.injEq] at h2y; subst h2y
                have hm' : m' = .obj (n1 - 1) false b1 := by simp only [obj?_eq] at hmo; split at hmo <;> cases hmo; rfl
                subst hm'
                exact dropPt_nonref_obj hdp.1 hdp.2.1 hdp.2.2.1 fun hbn => by
                  have hbn' : b1 = none := hbn; subst hbn'
                  simp only [obj?_eq, and_true] at hmo; split at hmo <;> cases hmo; omega
            · cases hcons
      have hnd2 : NonrefDropsTo Γ_out Γ₂ := fun w => by
        by_cases e : w = y
        · subst e; exact .inr ⟨ty, c, hy0, h2y ▸ hdp2⟩
        · rw [consumeArg_ne hcons e]; exact hnd w
      exact ⟨Γ_out, Γ_out, .refl _, hwf_out, harg_out, hcons_out, hwf_out, hchain, hz0, hnu_p, hnd2,
        fun _ iz nz ez ps hw hwm => ⟨iz, nz, ez, hw, hwm⟩⟩
    | none =>
      have hy_not_S : y ∉ S := by
        intro hyS
        have hpr_f : ty.isPossibleRef = false := by
          by_cases eyp : y = p
          · subst eyp; rcases hnu_p _ hy0 rfl with h | h; cases h; exact h
          · exact (hz0 y _ hyS eyp hy0).2.1 rfl
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases h1y : Γ_in y with
        | none => rw [h1y] at hcons; cases hcons
        | some iy1 =>
          rw [h1y] at hcons hdp; rcases iy1 with ⟨m1, _, _⟩
          cases m1 with
          | nonref => cases hcons; rw [h1y] at h2y; cases h2y
          | persistent => have := hdp.2.2; rw [hpr_f] at this; cases this
          | token => cases hcons
          | obj _ _ _ => have := hdp.2.2.1; rw [hpr_f] at this; cases this
      have hpr_t : ty.isPossibleRef = true := by
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN] at hcons
        cases h1y : Γ_in y with
        | none => rw [h1y] at hcons; cases hcons
        | some iy1 =>
          rw [h1y] at hcons hdp; rcases iy1 with ⟨m1, _, _⟩
          cases m1 with
          | nonref => cases hcons; rw [h1y] at h2y; cases h2y
          | persistent => exact hdp.2.2
          | token => cases hcons
          | obj _ _ _ => exact hdp.2.2.1
      have hyp : y ≠ p := fun e => by subst e; exact hy_not_S hchain.mem_p
      let Γ_pre := Γ_out.set y (some ⟨.obj 1 false none, ty, c⟩)
      let Γ_out₂ := Γ_out.set y none
      have hdt_pre : Γ_out.DropsTo Γ_pre := fun w => by
        show DropPt _ _
        by_cases e : w = y
        · subst e; rw [hy0]; simp only [Γ_pre, RcCtx.set, ↓reduceIte]
          exact dropPt_nonref_obj rfl (.inr rfl) hpr_t (fun _ => by omega)
        · simp only [Γ_pre, RcCtx.set, e, ↓reduceIte]; exact dropPt_refl _
      have hwf_pre : Γ_pre.WF := wf_set_same_live hwf_out hy0 trivial rfl (fun _ _ _ h => by cases h)
      have hcons_out : Γ_pre.consumeArg (.fvar y) = some Γ_out₂ := by
        simp only [RcCtx.consumeArg, RcCtx.consume, RcCtx.consumeN, Γ_pre, RcCtx.set, ↓reduceIte,
          Nat.le_refl, Nat.sub_self, obj?_eq, and_self, Option.map_none, Option.some.injEq]
        funext w; by_cases e : w = y <;> simp [Γ_out₂, RcCtx.set, e]
      have hnd2 : NonrefDropsTo Γ_out₂ Γ₂ := fun w => by
        by_cases e : w = y
        · subst e; simp [Γ_out₂, h2y]
        · rw [consumeArg_ne hcons e]; simp only [Γ_out₂, RcCtx.set, e, ↓reduceIte]; exact hnd w
      have hzb2 : ∀ {w}, ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ_out₂ p S w :=
        zeroBackedBy_set_outside hy_not_S
      have hchain₂ : ChainIn Γ_out₂ X p S :=
        ⟨hchain.mem_p, hchain.noTok,
          (fun q j hf => by
            obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
            refine ⟨hqS, fun iq hiq => ?_, fun ip n e ps hip him => hqps ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hip) him⟩
            have hqy : q ≠ y := fun e => by subst e; simp [Γ_out₂] at hiq
            exact hqnr iq (by simpa [Γ_out₂, RcCtx.set, hqy] using hiq)),
          (fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hip) him),
          (fun z q j hzS hzp hf => by
            obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp hf
            have hzy : z ≠ y := fun e => by subst e; exact hy_not_S hzS
            have hqy : q ≠ y := fun e => by subst e; exact hy_not_S hqS
            exact ⟨hqS, fun iz nz ez bz hiz him => hzb iz nz ez bz (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him,
              fun hqp => (hqzb hqp).elim (fun hn => .inl (by simpa [Γ_out₂, RcCtx.set, hqy] using hn))
                (fun hz' => .inr (hzb2 hz'))⟩),
          (fun z iz nz ez ps hzS hzp hiz him => by
            have hzy : z ≠ y := fun e => by subst e; exact hy_not_S hzS
            obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him
            exact ⟨hne, fun q hqm => ⟨(hq q hqm).1, hzb2 (hq q hqm).2⟩⟩),
          hchain.out_fld,
          (fun w iw nw ew ps hw hiw him => by
            have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hiw
            exact hchain.out_back w iw nw ew ps hw (by simpa [Γ_out₂, RcCtx.set, hwy] using hiw) him),
          (fun z iz e b hzS hiz him => by
            have hzy : z ≠ y := fun e => by subst e; exact hy_not_S hzS
            exact hzb2 (hchain.zero_in z iz e b hzS (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz) him))⟩
      refine ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre,
        (fun h => by obtain ⟨iy, hiy, hobj⟩ := harg_out h; rw [hy0, Option.some.injEq] at hiy; subst hiy; exact ⟨⟨.obj 1 false none, ty, c⟩, by simp [Γ_pre], by simpa [VarInfo.IsObj] using hobj⟩),
        hcons_out, hwf_of_nd hnd2 hwf₂, hchain₂,
        (fun z iz hzS hzp hiz => by
          have hzy : z ≠ y := fun e => by subst e; exact hy_not_S hzS
          exact hz0 z iz hzS hzp (by simpa [Γ_out₂, RcCtx.set, hzy] using hiz)),
        (fun iy hy hmn => hnu_p iy (by simpa [Γ_out₂, RcCtx.set, Ne.symm hyp] using hy) hmn),
        hnd2,
        (fun w iz nz ez ps hw hwm => by
          have hwy : w ≠ y := fun e => by subst e; simp [Γ_out₂] at hw
          exact ⟨iz, nz, ez, by simpa [Γ_out₂, RcCtx.set, hwy] using hw, hwm⟩)⟩

private theorem nonrefDrops_reback {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ_out Γ_in : RcCtx} {X : TokCtx} {p z q : FVarId} {S : List FVarId}
    {j nz nq : Nat} {ez eq_ : Bool} {bz : Option (List FVarId)} {iz iq : VarInfo}
    (hwf_out : Γ_out.WF) (hdisj_out : Disj Γ_out X) (hchain : ChainIn Γ_out X p S)
    (hz0 : AllInnerZero Γ_out p S) (hnu_p : NotUpgradeable Γ_out p false)
    (hnd : NonrefDropsTo Γ_out Γ_in)
    (hfld : X.flds z = some (q, j)) (hzq : z ≠ q)
    (hz : Γ_in z = some iz) (hzm : iz.mode = .obj nz ez bz)
    (hq : Γ_in q = some iq) (hqm : iq.mode = .obj nq eq_ none) (hig : ¬ IsIgnoredTy iq.ty) :
    ∃ Γ_out',
      Γ_out'.WF ∧ Disj Γ_out' X ∧ ChainIn Γ_out' X p S ∧ AllInnerZero Γ_out' p S ∧
      NotUpgradeable Γ_out' p false ∧
      NonrefDropsTo Γ_out' (Γ_in.set z (some { iz with mode := .obj nz false (some [q]) })) ∧
      (∀ r, (∀ ir, Γ_out r = some ir → ir.mode ≠ .nonref) → ∀ ir', Γ_out' r = some ir' → ir'.mode ≠ .nonref) ∧
      ((∀ ip e, Γ_out p = some ip → ip.mode ≠ .obj 0 e none) → ∀ ip e, Γ_out' p = some ip → ip.mode ≠ .obj 0 e none) ∧
      (∀ c, NotInBinders Γ_out X c → NotInBinders Γ_out' X c) ∧
      (∀ y, NoFldParent X y → (∀ w iw nw ew ps, Γ_out w = some iw → iw.mode = .obj nw ew (some ps) → y ∉ ps) →
        ∀ w iw nw ew ps, Γ_out' w = some iw → iw.mode = .obj nw ew (some ps) → y ∉ ps) ∧
      (∀ c, RcTypedTok Sigs_ retTy rl? J Γ_out' X c → RcTypedTok Sigs_ retTy rl? J Γ_out X c) := by
  rcases hnd z with heq_z | ⟨tyz, cz, hz0_nr, hdpz⟩
  · have hz_out : Γ_out z = some iz := heq_z.trans hz
    rcases hnd q with heq_q | ⟨tyq, cq, hq0_nr, hdpq⟩
    · have hq_out : Γ_out q = some iq := heq_q.trans hq
      obtain ⟨hchain', hz0'⟩ := chainIn_reback hchain hz0 hfld hzq hz_out hzm hq_out hqm
      let Γ_out' := Γ_out.set z (some { iz with mode := .obj nz false (some [q]) })
      refine ⟨Γ_out', wf_set_reback hwf_out hz_out hzq hq_out hqm hig,
        disj_of_set_some hdisj_out (hdisj_out z (by simp [hz_out])),
        hchain', hz0',
        (fun ip hp hmn => by
          by_cases e : p = z
          · subst e; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hp; subst hp; cases hmn
          · exact hnu_p ip (by simpa [Γ_out', RcCtx.set, e] using hp) hmn),
        (fun w => by
          by_cases e : w = z
          · subst e; simp [Γ_out', RcCtx.set]
          · simp only [Γ_out', RcCtx.set, e, ↓reduceIte]; exact hnd w),
        (fun r hnn ir' hr' => by
          by_cases e : r = z
          · subst e; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hr'; subst hr'; intro h; cases h
          · exact hnn ir' (by simpa [Γ_out', RcCtx.set, e] using hr')),
        (fun hp_n0n ip e hip => by
          by_cases e' : p = z
          · subst e'; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; intro h; cases h
          · exact hp_n0n ip e (by simpa [Γ_out', RcCtx.set, e'] using hip)),
        (fun _ hnib => hnib.of_set_same_dom (by simp [hz_out])),
        (fun y hlf hlb w iw nw ew ps hw hwm => by
          by_cases e : w = z
          · subst e; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hw; subst hw; cases hwm
            simp only [List.mem_singleton]; intro hye; subst hye; exact hlf w j hfld
          · exact hlb w iw nw ew ps (by simpa [Γ_out', RcCtx.set, e] using hw) hwm),
        (fun _ h => .reback hfld hzq hz_out hzm hq_out hqm hig h)⟩
    · -- `Γ_out q = some ⟨.nonref, tyq, cq⟩`: weaken `q` directly to `some iq` (`b = none`!), then `.reback`!
      rw [hq] at hdpq; obtain ⟨htyq, hctq, hmdq⟩ := hdpq; rw [hqm] at hmdq
      obtain ⟨hpr_q, -, -⟩ := hmdq
      have hq_not_S : q ∉ S := by
        intro hqS
        have hpr_f : tyq.isPossibleRef = false := by
          by_cases eqp : q = p
          · subst eqp; rcases hnu_p _ hq0_nr rfl with h | h; cases h; exact h
          · exact (hz0 q _ hqS eqp hq0_nr).2.1 rfl
        rw [hpr_f] at hpr_q; cases hpr_q
      have hqp : q ≠ p := fun e => by subst e; exact hq_not_S hchain.mem_p
      let Γ_out1 := Γ_out.set q (some iq)
      have hdt1 : Γ_out.DropsTo Γ_out1 := fun w => by
        show DropPt _ _
        by_cases e : w = q
        · subst e; rw [hq0_nr]; simp only [Γ_out1, RcCtx.set, ↓reduceIte]
          rw [← hq]; exact (hnd w).elim (fun h => by rw [hq0_nr] at h; rw [← h]; exact dropPt_refl _)
            (fun ⟨tyq', cq', h0', hdp'⟩ => by rw [hq0_nr, Option.some.injEq] at h0'; cases h0'; exact hdp')
        · simp only [Γ_out1, RcCtx.set, e, ↓reduceIte]; exact dropPt_refl _
      have hwf1 : Γ_out1.WF := wf_set_same_live hwf_out hq0_nr (by rw [VarInfo.IsLive, hqm]; trivial) htyq
        (fun _ _ _ h => by rw [hqm] at h; cases h)
      have hzb1 : ∀ {w}, ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ_out1 p S w :=
        zeroBackedBy_set_outside hq_not_S
      have hchain1 : ChainIn Γ_out1 X p S :=
        ⟨hchain.mem_p, hchain.noTok,
          (fun r j' hf' => by
            obtain ⟨hrS, hrnr, hrps⟩ := hchain.p_fld r j' hf'
            refine ⟨hrS, fun ir hir => ?_, fun ip n e ps hip him => hrps ip n e ps (by simpa [Γ_out1, RcCtx.set, Ne.symm hqp] using hip) him⟩
            by_cases e : r = q
            · subst e; simp only [Γ_out1, RcCtx.set, ↓reduceIte, Option.some.injEq] at hir; subst hir; rw [hqm]; intro h; cases h
            · exact hrnr ir (by simpa [Γ_out1, RcCtx.set, e] using hir)),
          (fun ip n e ps hip him => hchain.p_back ip n e ps (by simpa [Γ_out1, RcCtx.set, Ne.symm hqp] using hip) him),
          (fun w r j' hwS hwp hf' => by
            obtain ⟨hrS, hwb, hrzb⟩ := hchain.in_fld w r j' hwS hwp hf'
            have hwq : w ≠ q := fun e => by subst e; exact hq_not_S hwS
            have hrq : r ≠ q := fun e => by subst e; exact hq_not_S hrS
            exact ⟨hrS, fun iw nw ew bw hiw him => hwb iw nw ew bw (by simpa [Γ_out1, RcCtx.set, hwq] using hiw) him,
              fun hrp => (hrzb hrp).elim (fun hn => .inl (by simpa [Γ_out1, RcCtx.set, hrq] using hn))
                (fun hz' => .inr (hzb1 hz'))⟩),
          (fun w iw nw ew ps hwS hwp hiw him => by
            have hwq : w ≠ q := fun e => by subst e; exact hq_not_S hwS
            obtain ⟨hne, hr⟩ := hchain.in_back w iw nw ew ps hwS hwp (by simpa [Γ_out1, RcCtx.set, hwq] using hiw) him
            exact ⟨hne, fun r hrm => ⟨(hr r hrm).1, hzb1 (hr r hrm).2⟩⟩),
          hchain.out_fld,
          (fun w iw nw ew ps hw hiw him => by
            by_cases e : w = q
            · subst e; simp only [Γ_out1, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw; rw [hqm] at him; cases him
            · exact hchain.out_back w iw nw ew ps hw (by simpa [Γ_out1, RcCtx.set, e] using hiw) him),
          (fun w iw e b hwS hiw him => by
            have hwq : w ≠ q := fun e => by subst e; exact hq_not_S hwS
            exact hzb1 (hchain.zero_in w iw e b hwS (by simpa [Γ_out1, RcCtx.set, hwq] using hiw) him))⟩
      have hz01 : AllInnerZero Γ_out1 p S := fun w iw hwS hwp hiw => by
        have hwq : w ≠ q := fun e => by subst e; exact hq_not_S hwS
        exact hz0 w iw hwS hwp (by simpa [Γ_out1, RcCtx.set, hwq] using hiw)
      have hz1 : Γ_out1 z = some iz := by simp [Γ_out1, RcCtx.set, hzq, hz_out]
      have hq1 : Γ_out1 q = some iq := by simp [Γ_out1]
      obtain ⟨hchain', hz0'⟩ := chainIn_reback hchain1 hz01 hfld hzq hz1 hzm hq1 hqm
      let Γ_out' := Γ_out1.set z (some { iz with mode := .obj nz false (some [q]) })
      have hdisj1 : Disj Γ_out1 X := disj_of_set_some hdisj_out (hdisj_out q (by simp [hq0_nr]))
      refine ⟨Γ_out', wf_set_reback hwf1 hz1 hzq hq1 hqm hig,
        disj_of_set_some hdisj1 (hdisj1 z (by simp [hz1])),
        hchain', hz0',
        (fun ip hp hmn => by
          by_cases ezp : p = z
          · subst ezp; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hp; subst hp; cases hmn
          · exact hnu_p ip (by simpa [Γ_out', Γ_out1, RcCtx.set, ezp, Ne.symm hqp] using hp) hmn),
        (fun w => by
          by_cases ewz : w = z
          · subst ewz; simp [Γ_out', RcCtx.set]
          · by_cases ewq : w = q
            · subst ewq; exact .inl (by simp [Γ_out', Γ_out1, RcCtx.set, ewz, hq])
            · simp only [Γ_out', Γ_out1, RcCtx.set, ewz, ewq, ↓reduceIte]; exact hnd w),
        (fun r hnn ir' hr' => by
          by_cases e : r = z
          · subst e; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hr'; subst hr'; intro h; cases h
          · exact not_nonref_of_drops hdt1 hnn ir' (by simpa [Γ_out', RcCtx.set, e] using hr')),
        (fun hp_n0n ip e hip => by
          by_cases e' : p = z
          · subst e'; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hip; subst hip; intro h; cases h
          · exact hp_n0n ip e (by simpa [Γ_out', Γ_out1, RcCtx.set, e', Ne.symm hqp] using hip)),
        (fun _ hnib => (hnib.of_set_same_dom (by simp [hq0_nr])).of_set_same_dom (by simp [RcCtx.set, hzq, hz_out])),
        (fun y hlf hlb w iw nw ew ps hw hwm => by
          by_cases ewz : w = z
          · subst ewz; simp only [Γ_out', RcCtx.set, ↓reduceIte, Option.some.injEq] at hw; subst hw; cases hwm
            simp only [List.mem_singleton]; intro hye; subst hye; exact hlf w j hfld
          · by_cases ewq : w = q
            · subst ewq; simp only [Γ_out', Γ_out1, RcCtx.set, ewz, ↓reduceIte, Option.some.injEq] at hw; subst hw; rw [hqm] at hwm; cases hwm
            · exact hlb w iw nw ew ps (by simpa [Γ_out', Γ_out1, RcCtx.set, ewz, ewq] using hw) hwm),
        (fun _ h => .weaken hdt1 hwf1 (.refl _) (.reback hfld hzq hz1 hzm hq1 hqm hig h))⟩
  · -- `Γ_out z = some ⟨.nonref, tyz, cz⟩`: `Γ_out` is UNCHANGED!
    rw [hz] at hdpz; obtain ⟨htyz, hctz, hmdz⟩ := hdpz; rw [hzm] at hmdz
    have hnd' : NonrefDropsTo Γ_out (Γ_in.set z (some { iz with mode := .obj nz false (some [q]) })) := fun w => by
      by_cases e : w = z
      · subst e; refine .inr ⟨tyz, cz, hz0_nr, ?_⟩
        simp only [RcCtx.set, ↓reduceIte]
        exact dropPt_nonref_obj htyz hctz hmdz.1 (fun h => by cases h)
      · simp only [RcCtx.set, e, ↓reduceIte]; exact hnd w
    exact ⟨Γ_out, hwf_out, hdisj_out, hchain, hz0, hnu_p, hnd', fun _ h => h, id, fun _ h => h,
      fun _ _ h => h, fun _ h => h⟩

private theorem comm_let_dec_under_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p root x : FVarId} {ichk dchk : Bool} {dobjs? : Option Nat}
    {d : LetDecl .impure} {k : Code .impure} {hinc hdec}
    (hread : IsReadOf d.value x) (hne_d : d.fvarId ≠ root) (hne_x : x ≠ root) (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.let d k) hdec) hinc)) :
    RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.let d (.dec root 1 dchk false dobjs? k hdec)) hinc) := by
  generalize hc : Code.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.let d k) hdec) hinc = code at h
  induction h with
  | weaken hd hwf hX _ ih => exact .weaken hd hwf hX (ih (disj_of_drops hdisj hd hX) hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hdisj hc)
  | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
    refine .convert htok hfl hgarb hgn hpr (ih (fun z hz => ?_) hc)
    by_cases e : z = t
    · subst e; simp [TokCtx.setTok]
    · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
  | leak hcons hwf _ ih => exact .leak hcons hwf (ih (disj_of_consumeArg hdisj hcons) hc)
  | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf _ ih =>
    refine .cover htok hfl hfld harg hcons hwf (ih (fun z hz => ?_) hc)
    have h0 := disj_of_consumeArg hdisj hcons z hz
    have hzt : z ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
    simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hzt] using h0
  | reback hfld hzq hz hzm hq hqm hig _ ih =>
    exact .reback hfld hzq hz hzm hq hqm hig
      (ih (disj_of_set_some hdisj (hdisj _ (by simp [hz]))) hc)
  | inc hx hm hpers hchk hobj hn hk' _ =>
    cases hc
    exact .inc hx hm hpers hchk hobj hn
      (comm_let_dec hread hne_d hne_x (disj_of_set_some hdisj (hdisj _ (by simp [hx]))) hk')
  | _ => cases hc

private theorem comm_inc_dec_under_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p root y : FVarId} {n : Nat} {ichk chk dchk : Bool} {dobjs? : Option Nat}
    {k : Code .impure} {hinc1 hinc2 hdec}
    (hne : y ≠ root) (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.inc y n chk false k hinc2) hdec) hinc1)) :
    RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.inc y n chk false (.dec root 1 dchk false dobjs? k hdec) hinc2) hinc1) := by
  generalize hc : Code.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.inc y n chk false k hinc2) hdec) hinc1 = code at h
  induction h with
  | weaken hd hwf hX _ ih => exact .weaken hd hwf hX (ih (disj_of_drops hdisj hd hX) hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hdisj hc)
  | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
    refine .convert htok hfl hgarb hgn hpr (ih (fun z hz => ?_) hc)
    by_cases e : z = t
    · subst e; simp [TokCtx.setTok]
    · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
  | leak hcons hwf _ ih => exact .leak hcons hwf (ih (disj_of_consumeArg hdisj hcons) hc)
  | @cover _ Γ_ X_ t ti j y_ _ _ htok hfl hfld harg hcons hwf _ ih =>
    refine .cover htok hfl hfld harg hcons hwf (ih (fun z hz => ?_) hc)
    have h0 := disj_of_consumeArg hdisj hcons z hz
    have hzt : z ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
    simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hzt] using h0
  | reback hfld hzq hz hzm hq hqm hig _ ih =>
    exact .reback hfld hzq hz hzm hq hqm hig
      (ih (disj_of_set_some hdisj (hdisj _ (by simp [hz]))) hc)
  | inc hx hm hpers hchk hobj hn hk' _ =>
    cases hc
    exact .inc hx hm hpers hchk hobj hn
      (comm_inc_dec hne (disj_of_set_some hdisj (hdisj _ (by simp [hx]))) hk')
  | _ => cases hc

private theorem comm_cases_dec_under_inc {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p root : FVarId} {ichk dchk : Bool} {dobjs? : Option Nat}
    {cs : Cases .impure} {hinc hdec}
    (hne : cs.discr ≠ root) (hdisj : Disj Γ X)
    (h : RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.cases cs) hdec) hinc)) :
    RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false
      (.cases (cs.updateAlts (cs.alts.map fun a => a.updateCode (.dec root 1 dchk false dobjs? a.getCode hdec)))) hinc) := by
  generalize hc : Code.inc p 1 ichk false (.dec root 1 dchk false dobjs? (.cases cs) hdec) hinc = code at h
  induction h with
  | weaken hd hwf hX _ ih => exact .weaken hd hwf hX (ih (disj_of_drops hdisj hd hX) hc)
  | weakenJ hJ _ ih => exact .weakenJ hJ (ih hdisj hc)
  | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
    refine .convert htok hfl hgarb hgn hpr (ih (fun z hz => ?_) hc)
    by_cases e : z = t
    · subst e; simp [TokCtx.setTok]
    · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
  | leak hcons hwf _ ih => exact .leak hcons hwf (ih (disj_of_consumeArg hdisj hcons) hc)
  | @cover _ Γ_ X_ t ti j y_ _ _ htok hfl hfld harg hcons hwf _ ih =>
    refine .cover htok hfl hfld harg hcons hwf (ih (fun z hz => ?_) hc)
    have h0 := disj_of_consumeArg hdisj hcons z hz
    have hzt : z ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
    simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hzt] using h0
  | reback hfld hzq hz hzm hq hqm hig _ ih =>
    exact .reback hfld hzq hz hzm hq hqm hig
      (ih (disj_of_set_some hdisj (hdisj _ (by simp [hz]))) hc)
  | inc hx hm hpers hchk hobj hn hk' _ =>
    cases hc
    exact .inc hx hm hpers hchk hobj hn
      (comm_cases_dec hne (disj_of_set_some hdisj (hdisj _ (by simp [hx]))) hk')
  | _ => cases hc

private theorem strip_inc_for_cancel_aux {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p y root : FVarId} {S : List FVarId} {Γ_out Γ_in : RcCtx} {X : TokCtx}
    {n : Nat} {chk ichk dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat}
    {rest : Code .impure} {h0 h1 h2 h3}
    (hwf : Γ_out.WF) (hdisj : Disj Γ_out X) (hchain : ChainIn Γ_out X p S) (hz0 : AllInnerZero Γ_out p S)
    (hnu_p : NotUpgradeable Γ_out p false)
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ_out p = some ip → ip.mode ≠ .obj 0 e none)
    (hyS : y ∈ S) (hyp : y ≠ p)
    (hleaf_fld : NoFldParent X y)
    (hleaf_back : ∀ z iz nz ez ps, Γ_out z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps)
    (hnd : NonrefDropsTo Γ_out Γ_in)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ_in X
      (.inc y n chk false (.inc p 1 ichk false (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1) h0)) :
    RcTypedTok Sigs_ retTy rl? J Γ_out X
      (.inc y n chk false (.dec root 1 dchk1 false dobjs1? rest h2) h0) := by
  have hroot_y : root ≠ y := fun e => by subst e; exact hrootS hyS
  generalize hc : Code.inc y n chk false
    (.inc p 1 ichk false (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1) h0 = code at hk
  induction hk generalizing Γ_out with
  | weaken hdt hwf₂ hX _ ih =>
    obtain ⟨hdt_o, hnru_o, hwf_o, hnd_o⟩ := nonrefDrops_weaken hnd hdt hwf₂
    obtain ⟨hchain', hz0'⟩ := chainIn_weaken hchain hz0 hdt_o hnru_o hwf_o hX
    exact .weaken hdt_o hwf_o hX
      (ih hwf_o (disj_of_drops hdisj hdt_o hX) hchain' hz0' (notUpgradeable_drops hnu_p hdt_o)
        (not_nonref_of_drops hdt_o hroot_nn) (not_obj_zero_none_of_drops hdt_o hp_n0n)
        (fun w j hf => hleaf_fld w j (hX.2.1 w (y, j) hf)) (leaf_back_drops hleaf_back hdt_o hnru_o) hnd_o hc)
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih hwf hdisj hchain hz0 hnu_p hroot_nn hp_n0n hleaf_fld hleaf_back hnd hc)
  | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
    have hgt : Γ_out t = none := by
      cases h : Γ_out t with
      | none => rfl
      | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
    obtain ⟨hchain', hz0'⟩ := chainIn_convert hchain hz0 htok
    have htp : p ≠ t := fun e' => by subst e'; have := hchain.noTok p hchain.mem_p; rw [htok] at this; cases this
    have hdisj' : Disj (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := fun z hz => by
      by_cases e : z = t
      · subst e; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
    have hroot_nn' : ∀ i0, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) root = some i0 → i0.mode ≠ .nonref := fun i0 hr => by
      by_cases e : root = t
      · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr; subst hr; intro h; cases h
      · exact hroot_nn i0 (by simpa [RcCtx.set, e] using hr)
    have hp_n0n' : ∀ ip e, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p = some ip → ip.mode ≠ .obj 0 e none := fun ip e hip =>
      hp_n0n ip e (by simpa [RcCtx.set, htp] using hip)
    have hnu_p' : NotUpgradeable (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p false := fun ip hp hmn =>
      hnu_p ip (by simpa [RcCtx.set, htp] using hp) hmn
    have hlb' : ∀ z iz nz ez ps, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) z = some iz →
        iz.mode = .obj nz ez (some ps) → y ∉ ps := fun z iz nz ez ps hz hzm => by
      by_cases e : z = t
      · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hz; subst hz; cases hzm
      · exact hleaf_back z iz nz ez ps (by simpa [RcCtx.set, e] using hz) hzm
    have hnd' : NonrefDropsTo (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩))
        (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) := fun w => by
      by_cases e : w = t
      · subst e; simp [RcCtx.set]
      · simp only [RcCtx.set, e, ↓reduceIte]; exact hnd w
    exact .convert htok hfl hgarb hgt hpr
      (ih (wf_set_convert hwf hgt) hdisj' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hleaf_fld hlb' hnd' hc)
  | leak hcons hwf₂ _ ih =>
    obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, -, hcons_out, hwf_out2, hchain', hz0', hnu_p', hnd', hbk_fn⟩ :=
      nonrefDrops_consumeArg hwf hchain hz0 hnu_p hnd hcons hwf₂
    exact .weaken hdt_pre hwf_pre (.refl _)
      (.leak hcons_out hwf_out2
        (ih hwf_out2 (disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out)
          hchain' hz0' hnu_p'
          (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
          (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hp_n0n))
          hleaf_fld (fun w iw nw ew ps hw hwm => by
            obtain ⟨iw0, nw0, ew0, hw0, hwm0⟩ := hbk_fn w iw nw ew ps hw hwm
            exact hleaf_back w iw0 nw0 ew0 ps hw0 hwm0) hnd' hc))
  | @cover _ Γ_ X_ t ti j z _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
    obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, harg_fn, hcons_out, hwf_out2, hchain', hz0', hnu_p', hnd', hbk_fn⟩ :=
      nonrefDrops_consumeArg hwf hchain hz0 hnu_p hnd hcons hwf₂
    have hchain'' := chainIn_cover_X (j := j) hchain' htok
    have hdisj' : Disj Γ_out₂
        (((X_.clearFld t j).setFld t none).setTok t
          (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := fun w hw => by
      have h0 := disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out w hw
      have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt, ↓reduceIte]; exact h0
    have hlf' : NoFldParent (((X_.clearFld t j).setFld t none).setTok t
        (some { ti with garbage := ti.garbage.filter (· ≠ j) })) y := fun w j' hf => by
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hf
      split at hf
      · cases hf
      · split at hf
        · cases hf
        · exact hleaf_fld w j' hf
    exact .weaken hdt_pre hwf_pre (.refl _)
      (.cover htok hfl hfld (harg_fn harg) hcons_out hwf_out2
        (ih hwf_out2 hdisj' hchain'' hz0' hnu_p'
          (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
          (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hp_n0n))
          hlf' (fun w iw nw ew ps hw hwm => by
            obtain ⟨iw0, nw0, ew0, hw0, hwm0⟩ := hbk_fn w iw nw ew ps hw hwm
            exact hleaf_back w iw0 nw0 ew0 ps hw0 hwm0) hnd' hc))
  | @reback _ Γ_ X_ z q j iz nz ez bz iq nq eq_ _ hfld hzq hz hzm hq hqm hig _ ih =>
    obtain ⟨Γ_out', hwf', hdisj', hchain', hz0', hnu_p', hnd', hnn_fn, hp_fn, -, hlb_fn, hwrap⟩ :=
      nonrefDrops_reback (Sigs_ := Sigs_) (retTy := retTy) (J := _) hwf hdisj hchain hz0 hnu_p hnd hfld hzq hz hzm hq hqm hig
    exact hwrap _ (ih hwf' hdisj' hchain' hz0' hnu_p' (hnn_fn root hroot_nn) (hp_fn hp_n0n)
      hleaf_fld (hlb_fn y hleaf_fld hleaf_back) hnd' hc)
  | @inc J_ Γ_ X_ x_ n_ chk_ pers_ k_ _ iy my hy hm hpers hchk hobj hn hk' _ =>
    cases hc
    -- Since `y ∈ S, y ≠ p`, `AllInnerZero` guarantees `Γ_out y` has the same `mode` and `ty` as `Γ_in y`!
    have hy_out_ex : ∃ iy0 my0, Γ_out y = some iy0 ∧ IncMode iy0 n chk my0 ∧
        (chk = false → iy0.IsPtr) ∧ iy0.IsObj ∧
        (Γ_out.set y (some { iy0 with mode := my0 })).DropsTo (Γ_.set y (some { iy with mode := my })) ∧
        (∀ nz ez bz, iy0.mode = .obj nz ez bz → nz = 0) := by
      rcases hnd y with heq | ⟨ty, c, hy0, hdp⟩
      · exact ⟨iy, my, heq.trans hy, hm, hchk, hobj,
          set_dropsTo (nonrefDropsTo_drops hnd), (hz0 y iy hyS hyp (heq.trans hy)).1⟩
      · have hpr_f : ty.isPossibleRef = false := (hz0 y _ hyS hyp hy0).2.1 rfl
        rw [hy] at hdp; obtain ⟨hty, hct, hmd⟩ := hdp
        rcases iy with ⟨miy, tyi, ci⟩; simp only at hty hct
        cases miy with
        | nonref =>
          obtain ⟨-, hchk_t, rfl⟩ := hm
          refine ⟨⟨.nonref, ty, c⟩, .nonref, hy0, ⟨by simpa [VarInfo.IsObj, hty] using hobj, hchk_t, rfl⟩,
            (fun hf => by rw [hchk_t] at hf; cases hf), by simpa [VarInfo.IsObj, hty] using hobj, ?_, fun _ _ _ h => by cases h⟩
          intro w; show DropPt _ _
          by_cases e : w = y
          · subst e; simp only [RcCtx.set, ↓reduceIte]; exact ⟨hty, hct, trivial⟩
          · simp only [RcCtx.set, e, ↓reduceIte]; exact nonrefDropsTo_drops hnd w
        | persistent => rw [hpr_f] at hmd; cases hmd
        | obj _ _ _ => rw [hpr_f] at hmd; exact False.elim (Bool.false_ne_true hmd.1)
        | token => exact hmd.elim
    obtain ⟨iy0, my0, hy0, hm0, hchk0, hobj0, hdrop', -⟩ := hy_out_ex
    let Γ' := Γ_out.set y (some { iy0 with mode := my0 })
    have hzb_ne : ∀ {w}, w ≠ y → ZeroBackedBy Γ_out p S w → ZeroBackedBy Γ' p S w := by
      intro w hwy hzb; induction hzb with
      | self => exact .self
      | @step x ix ex ps r hxS hx hxm hr _ ih' =>
        have hry : r ≠ y := fun e => by subst e; exact hleaf_back x ix 0 ex ps hx hxm hr
        exact .step hxS (by simp [Γ', RcCtx.set, hwy, hx]) hxm hr (ih' hry)
    have hchain' : ChainIn Γ' X_ p S := by
      refine ⟨hchain.mem_p, hchain.noTok,
        (fun q j hf => by
          obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
          have hqy : q ≠ y := fun e => by subst e; exact hqS hyS
          exact ⟨hqS, fun iq hiq => hqnr iq (by simpa [Γ', RcCtx.set, hqy] using hiq),
            fun ip n' e ps hip him => hqps ip n' e ps (by simpa [Γ', RcCtx.set, Ne.symm hyp] using hip) him⟩),
        (fun ip n' e ps hip him => hchain.p_back ip n' e ps (by simpa [Γ', RcCtx.set, Ne.symm hyp] using hip) him),
        (fun z q j hzS hzp hf => by
          obtain ⟨hqS, hzb, hqzb⟩ := hchain.in_fld z q j hzS hzp hf
          have hqy : q ≠ y := fun e => by subst e; exact hleaf_fld z j hf
          refine ⟨hqS, fun iz nz ez bz hiz him => ?_, fun hqp =>
            (hqzb hqp).elim (fun hqn => .inl (by simpa [Γ', RcCtx.set, hqy] using hqn))
              (fun hz' => .inr (hzb_ne hqy hz'))⟩
          by_cases ezy : z = y
          · subst ezy; simp only [Γ', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
            rcases iy0 with ⟨miy, _, _⟩
            cases miy with
            | nonref => obtain ⟨-, -, rfl⟩ := hm0; cases him
            | persistent => subst hm0; cases him
            | token => exact hm0.elim
            | obj ny ey by_ => subst hm0; simp only [Mode.obj.injEq] at him; obtain ⟨-, -, rfl⟩ := him; exact hzb _ ny ey by_ hy0 rfl
          · exact hzb iz nz ez bz (by simpa [Γ', RcCtx.set, ezy] using hiz) him),
        (fun z iz nz ez ps hzS hzp hiz him => by
          by_cases ezy : z = y
          · subst ezy; simp only [Γ', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
            rcases iy0 with ⟨miy, _, _⟩
            cases miy with
            | nonref => obtain ⟨-, -, rfl⟩ := hm0; cases him
            | persistent => subst hm0; cases him
            | token => exact hm0.elim
            | obj ny ey by_ =>
              subst hm0; simp only [Mode.obj.injEq] at him; obtain ⟨-, -, rfl⟩ := him
              obtain ⟨hne, hq⟩ := hchain.in_back z _ ny ey ps hzS hzp hy0 rfl
              refine ⟨hne, fun q hqm => ⟨(hq q hqm).1, ?_⟩⟩
              have hqy : q ≠ z := fun e => by subst e; exact hleaf_back q _ ny ey ps hy0 rfl hqm
              exact hzb_ne hqy (hq q hqm).2
          · obtain ⟨hne, hq⟩ := hchain.in_back z iz nz ez ps hzS hzp (by simpa [Γ', RcCtx.set, ezy] using hiz) him
            refine ⟨hne, fun q hqm => ⟨(hq q hqm).1, ?_⟩⟩
            have hqy : q ≠ y := fun e => by subst e; exact hleaf_back z iz nz ez ps (by simpa [Γ', RcCtx.set, ezy] using hiz) him hqm
            exact hzb_ne hqy (hq q hqm).2),
        hchain.out_fld,
        (fun w iw nw ew ps hw hiw him => by
          have hwy : w ≠ y := fun e => by subst e; exact hw hyS
          exact hchain.out_back w iw nw ew ps hw (by simpa [Γ', RcCtx.set, hwy] using hiw) him),
        (fun z iz e b hzS hiz him => by
          by_cases ezy : z = y
          · subst ezy; simp only [Γ', RcCtx.set, ↓reduceIte, Option.some.injEq] at hiz; subst hiz
            rcases iy0 with ⟨miy, _, _⟩
            cases miy with
            | nonref => obtain ⟨-, -, rfl⟩ := hm0; cases him
            | persistent => subst hm0; cases him
            | token => exact hm0.elim
            | obj ny ey by_ =>
              subst hm0; simp only [Mode.obj.injEq] at him; omega
          · exact hzb_ne ezy (hchain.zero_in z iz e b hzS (by simpa [Γ', RcCtx.set, ezy] using hiz) him))⟩
    exact .inc hy0 hm0 (fun h => by cases h) hchk0 hobj0 hn
      (cancel_inc_dec_dec_aux (wf_set_inc hwf hy0 hm0) (disj_of_set_some hdisj (hchain.noTok y hyS))
        hchain' hrootS
        (fun i0 hr => hroot_nn i0 (by simpa [Γ', RcCtx.set, hroot_y] using hr))
        (fun ip e hip => hp_n0n ip e (by simpa [Γ', RcCtx.set, Ne.symm hyp] using hip))
        hdrop' hk')
  | _ => cases hc

private theorem strip_inc_for_cancel {Sigs_ : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p y root : FVarId} {S : List FVarId} {Γ : RcCtx} {X : TokCtx}
    {n : Nat} {chk ichk dchk1 dchk2 : Bool} {dobjs1? dobjs2? : Option Nat}
    {rest : Code .impure} {h0 h1 h2 h3}
    (hwf : Γ.WF) (hdisj : Disj Γ X) (hchain : ChainIn Γ X p S) (hz0 : AllInnerZero Γ p S)
    (hnu_p : NotUpgradeable Γ p false)
    (hrootS : root ∉ S) (hroot_nn : ∀ i0, Γ root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ p = some ip → ip.mode ≠ .obj 0 e none)
    (hyS : y ∈ S) (hyp : y ≠ p)
    (hleaf_fld : NoFldParent X y)
    (hleaf_back : ∀ z iz nz ez ps, Γ z = some iz → iz.mode = .obj nz ez (some ps) → y ∉ ps)
    (hk : RcTypedTok Sigs_ retTy rl? J Γ X
      (.inc y n chk false (.inc p 1 ichk false (.dec root 1 dchk1 false dobjs1? (.dec p 1 dchk2 false dobjs2? rest h3) h2) h1) h0)) :
    RcTypedTok Sigs_ retTy rl? J Γ X
      (.inc y n chk false (.dec root 1 dchk1 false dobjs1? rest h2) h0) :=
  strip_inc_for_cancel_aux hwf hdisj hchain hz0 hnu_p hrootS hroot_nn hp_n0n hyS hyp hleaf_fld hleaf_back (nonrefDropsTo_refl Γ) hk

/-! ## `BorrowProj` and `BorrowDiscr` `RcTypedTok` preservation -/

private theorem in_ctx_of_inc_dec {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx}
    {p root : FVarId} {ichk dchk : Bool} {dobjs? : Option Nat} {k : Code .impure} {h2 h3}
    (hk : RcTypedTok S retTy rl? J Γ X (.inc p 1 ichk false (.dec root 1 dchk false dobjs? k h3) h2)) :
    (Γ root).isSome ∨ (X.toks root).isSome := by
  generalize hc : Code.inc p 1 ichk false (.dec root 1 dchk false dobjs? k h3) h2 = code at hk
  induction hk with
  | @weaken _ Γ_ _ X_ _ _ hd _ hX _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ root with | none => rw [hd.weak.dom h0] at h1; cases h1 | some _ => rfl
    · right; cases h0 : X_.toks root with | none => rw [TokCtx.DropsTo.toks_none hX h0] at h2; cases h2 | some _ => rfl
  | weakenJ _ _ ih => exact ih hc
  | @convert _ Γ_ X_ t ti _ htok _ _ _ _ _ ih =>
    by_cases e : root = t
    · subst e; exact .inr (by simp [htok])
    · rcases ih hc with h1 | h2
      · exact .inl (by simpa [RcCtx.set, e] using h1)
      · exact .inr (by simpa [TokCtx.setTok, e] using h2)
  | @leak _ Γ_ _ _ _ _ hcons _ _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ root with | none => rw [(consumeArg_weak hcons).dom h0] at h1; cases h1 | some _ => rfl
    · exact .inr h2
  | @cover _ Γ_ X_ t ti j y _ _ htok _ _ _ hcons _ _ ih =>
    rcases ih hc with h1 | h2
    · left; cases h0 : Γ_ root with | none => rw [(consumeArg_weak hcons).dom h0] at h1; cases h1 | some _ => rfl
    · right; by_cases e : root = t
      · subst e; simp [htok]
      · simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, e] using h2
  | @reback _ Γ_ _ z _ _ _ _ _ _ _ _ _ _ _ _ hz _ _ _ _ _ ih =>
    rcases ih hc with h1 | h2
    · left; by_cases e : root = z
      · subst e; simp [hz]
      · simpa [RcCtx.set, e] using h1
    · exact .inr h2
  | inc hx _ _ _ _ _ hk' _ =>
    cases hc
    rcases in_ctx_of_dec hk' with h1 | h2
    · left; by_cases e : root = p
      · subst e; simp [hx]
      · simpa [RcCtx.set, e] using h1
    · exact .inr h2
  | _ => cases hc

private theorem ne_of_notInBinders_let {Γ : RcCtx} {X : TokCtx} {d : LetDecl .impure} {k : Code .impure}
    {x : FVarId} (hnib : NotInBinders Γ X (.let d k))
    (hx : (Γ x).isSome ∨ (X.toks x).isSome) : d.fvarId ≠ x := by
  intro e; subst e
  rcases hx with h1 | h2
  · exact hnib.1 d.fvarId h1 List.mem_cons_self
  · cases ht : X.toks d.fvarId with
    | none => rw [ht] at h2; cases h2
    | some ti => exact (hnib.2.1 d.fvarId ti ht).1 List.mem_cons_self

private theorem fresh_of_notInBinders_let {Γ : RcCtx} {X : TokCtx} {d : LetDecl .impure} {k : Code .impure}
    (hnib : NotInBinders Γ X (.let d k)) :
    Γ d.fvarId = none ∧ X.toks d.fvarId = none ∧ NotFlag X d.fvarId ∧ NoFldParent X d.fvarId := by
  refine ⟨?_, ?_, fun t ti ht hf => (hnib.2.1 t ti ht).2 d.fvarId hf List.mem_cons_self,
    fun y j hf => (hnib.2.2 y d.fvarId j hf).2 List.mem_cons_self⟩
  · cases h : Γ d.fvarId with
    | none => rfl
    | some _ => exact absurd List.mem_cons_self (hnib.1 d.fvarId (by simp [h]))
  · cases h : X.toks d.fvarId with
    | none => rfl
    | some ti => exact absurd List.mem_cons_self (hnib.2.1 d.fvarId ti h).1

private theorem not_mem_of_notInBinders_let {d : LetDecl .impure} {k : Code .impure}
    {S : List FVarId}
    (hS : ∀ z ∈ S, z ∉ Code.binders (.let d k)) : d.fvarId ∉ S :=
  fun hm => hS d.fvarId hm List.mem_cons_self

private theorem notInBinders_let_strip_step_aux {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root x : FVarId} {S_ : List FVarId} {Γ_out Γ_in : RcCtx} {X : TokCtx}
    {d : LetDecl .impure} {k_in k_out : Code .impure}
    (hread : IsReadOf d.value x) (hxS : x ∈ S_)
    (hwf : Γ_out.WF) (hdisj : Disj Γ_out X) (hnib : NotInBinders Γ_out X (.let d k_in))
    (hchain : ChainIn Γ_out X p S_) (hz0 : AllInnerZero Γ_out p S_)
    (hnu_p : NotUpgradeable Γ_out p false)
    (hroot_nn : ∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ_out p = some ip → ip.mode ≠ .obj 0 e none)
    (hnd : NonrefDropsTo Γ_out Γ_in)
    (hk : RcTypedTok S retTy rl? J Γ_in X (.let d k_in))
    (hbase : ∀ {J' Γ' Γ₁ Γ₂ X'},
      Γ'.WF → Disj Γ' X' → NotInBinders Γ' X' (.let d k_in) →
      ChainIn Γ' X' p S_ → AllInnerZero Γ' p S_ → NotUpgradeable Γ' p false →
      (∀ i0, Γ' root = some i0 → i0.mode ≠ .nonref) →
      (∀ ip e, Γ' p = some ip → ip.mode ≠ .obj 0 e none) →
      Γ' d.fvarId = none → X'.toks d.fvarId = none →
      LetTyped S Γ' d.fvarId d.type d.value Γ₁ → Γ₁.DropsTo Γ₂ → NoNonrefUpgrade Γ₁ Γ₂ → Γ₂.WF →
      RcTypedTok S retTy rl? J' Γ₂ (X'.bindLet d.fvarId d.value) k_in →
      RcTypedTok S retTy rl? J' Γ₂ (X'.bindLet d.fvarId d.value) k_out) :
    RcTypedTok S retTy rl? J Γ_out X (.let d k_out) := by
  generalize hc : Code.let d k_in = code at hk
  induction hk generalizing Γ_out with
  | weaken hdt hwf₂ hX _ ih =>
    obtain ⟨hdt_o, hnru_o, hwf_o, hnd_o⟩ := nonrefDrops_weaken hnd hdt hwf₂
    obtain ⟨hchain', hz0'⟩ := chainIn_weaken hchain hz0 hdt_o hnru_o hwf_o hX
    exact .weaken hdt_o hwf_o hX
      (ih hwf_o (disj_of_drops hdisj hdt_o hX) (hnib.of_drops hdt_o hX) hchain' hz0'
        (notUpgradeable_drops hnu_p hdt_o)
        (not_nonref_of_drops hdt_o hroot_nn) (not_obj_zero_none_of_drops hdt_o hp_n0n) hnd_o hc)
  | weakenJ hJ _ ih =>
    exact .weakenJ hJ (ih hwf hdisj hnib hchain hz0 hnu_p hroot_nn hp_n0n hnd hc)
  | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
    have hgt : Γ_out t = none := by
      cases h : Γ_out t with
      | none => rfl
      | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
    obtain ⟨hchain', hz0'⟩ := chainIn_convert hchain hz0 htok
    have htp : p ≠ t := fun e' => by subst e'; have := hchain.noTok p hchain.mem_p; rw [htok] at this; cases this
    have hdisj' : Disj (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := fun z hz => by
      by_cases e : z = t
      · subst e; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
    have hroot_nn' : ∀ i0, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) root = some i0 → i0.mode ≠ .nonref := fun i0 hr => by
      by_cases e : root = t
      · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr; subst hr; intro h; cases h
      · exact hroot_nn i0 (by simpa [RcCtx.set, e] using hr)
    have hp_n0n' : ∀ ip e, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p = some ip → ip.mode ≠ .obj 0 e none := fun ip e hip =>
      hp_n0n ip e (by simpa [RcCtx.set, htp] using hip)
    have hnu_p' : NotUpgradeable (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) p false := fun ip hp hmn =>
      hnu_p ip (by simpa [RcCtx.set, htp] using hp) hmn
    have hnd' : NonrefDropsTo (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩))
        (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) := fun w => by
      by_cases e : w = t
      · subst e; simp [RcCtx.set]
      · simp only [RcCtx.set, e, ↓reduceIte]; exact hnd w
    exact .convert htok hfl hgarb hgt hpr
      (ih (wf_set_convert hwf hgt) hdisj' (hnib.of_convert htok) hchain' hz0' hnu_p' hroot_nn' hp_n0n' hnd' hc)
  | leak hcons hwf₂ _ ih =>
    obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, -, hcons_out, hwf_out2, hchain', hz0', hnu_p', hnd', -⟩ :=
      nonrefDrops_consumeArg hwf hchain hz0 hnu_p hnd hcons hwf₂
    exact .weaken hdt_pre hwf_pre (.refl _)
      (.leak hcons_out hwf_out2
        (ih hwf_out2 (disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out)
          ((hnib.of_drops hdt_pre (.refl _)).of_consumeArg hcons_out) hchain' hz0' hnu_p'
          (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
          (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hp_n0n)) hnd' hc))
  | @cover _ Γ_ X_ t ti j z _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
    obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, harg_fn, hcons_out, hwf_out2, hchain', hz0', hnu_p', hnd', -⟩ :=
      nonrefDrops_consumeArg hwf hchain hz0 hnu_p hnd hcons hwf₂
    have hchain'' := chainIn_cover_X (j := j) hchain' htok
    have hdisj' : Disj Γ_out₂
        (((X_.clearFld t j).setFld t none).setTok t
          (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := fun w hw => by
      have h0 := disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out w hw
      have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
      simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt, ↓reduceIte]; exact h0
    exact .weaken hdt_pre hwf_pre (.refl _)
      (.cover htok hfl hfld (harg_fn harg) hcons_out hwf_out2
        (ih hwf_out2 hdisj' (((hnib.of_drops hdt_pre (.refl _)).of_consumeArg hcons_out).of_cover_X htok)
          hchain'' hz0' hnu_p'
          (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
          (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hp_n0n)) hnd' hc))
  | @reback _ Γ_ X_ z q j iz nz ez bz iq nq eq_ _ hfld hzq hz hzm hq hqm hig _ ih =>
    obtain ⟨Γ_out', hwf', hdisj', hchain', hz0', hnu_p', hnd', hnn_fn, hp_fn, hnib_fn, -, hwrap⟩ :=
      nonrefDrops_reback (Sigs_ := S) (retTy := retTy) (rl? := rl?) (J := _) hwf hdisj hchain hz0 hnu_p hnd hfld hzq hz hzm hq hqm hig
    exact hwrap _ (ih hwf' hdisj' (hnib_fn _ hnib) hchain' hz0' hnu_p' (hnn_fn root hroot_nn) (hp_fn hp_n0n) hnd' hc)
  | deadEnd hde =>
    cases hc
    exact .deadEnd (LetValue.DeadEnd.mono hde fun w ⟨iw, hw, hnr, hobj, hnig⟩ => by
      rcases hnd w with heq | ⟨ty0, c0, hw0, hdp⟩
      · exact ⟨iw, heq.trans hw, hnr, hobj, hnig⟩
      · rw [hw] at hdp; exact ⟨⟨.nonref, ty0, c0⟩, hw0, rfl, hdp.1 ▸ hobj, hdp.1 ▸ hnig⟩)
  | isShared hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | isSharedCases _ hv =>
    cases hc
    rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv
  | @tokOproj _ _ X_ _ _ t _ _ _ hv _ _ htok =>
    cases hc
    have htx : t = x := by
      rcases hread with ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hv <;> cases hv; rfl
    subst htx; have := hchain.noTok t hxS; rw [htok] at this; cases this
  | @let_ _ Γ_ X_ _ _ Γ₁ Γ₂ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
    cases hc
    have hfr_out := fresh_of_notInBinders_let hnib
    have hx_pr_f : ∀ ty0 c0, Γ_out x = some ⟨.nonref, ty0, c0⟩ → ty0.isPossibleRef = false := fun ty0 c0 hx0 => by
      by_cases exp : x = p
      · subst exp; rcases hnu_p _ hx0 rfl with h | h; cases h; exact h
      · exact (hz0 x _ hxS exp hx0).2.1 rfl
    have hlet_out_ex : ∃ Γ₁_out, LetTyped S Γ_out d.fvarId d.type d.value Γ₁_out ∧ Γ₁_out.DropsTo Γ₁ := by
      rcases hread with ⟨i, h1, hv⟩ | ⟨h1, hv⟩ | ⟨i, h1, hv⟩ | ⟨n, off, h1, hv⟩
      · rw [hv] at hlet ⊢; cases hlet with
        | @oproj _ _ _ j_ hobj hx hxr =>
          have hx_out : Γ_out x = some j_ := by
            rcases hnd x with heq | ⟨ty0, c0, hx0, hdp⟩
            · exact heq.trans hx
            · have hpr_f := hx_pr_f ty0 c0 hx0; rw [hx] at hdp; obtain ⟨-, -, hmd⟩ := hdp
              rcases j_ with ⟨mx, _, _⟩
              cases mx with
              | nonref | token => exact False.elim hxr
              | persistent => rw [hpr_f] at hmd; cases hmd
              | obj _ _ _ => rw [hpr_f] at hmd; exact False.elim (Bool.false_ne_true hmd.1)
          refine ⟨_, .oproj hobj hx_out hxr, fun w => ?_⟩
          show DropPt _ _
          by_cases e : w = d.fvarId
          · subst e; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact dropPt_refl _
          · simp only [RcCtx.bind, RcCtx.set, e, ↓reduceIte]; exact nonrefDropsTo_drops hnd w
      · rw [hv] at hlet ⊢; cases hlet with
        | unbox hnobj hx hlive hobj =>
          have hx_out_ex : ∃ j0, Γ_out x = some j0 ∧ j0.IsLive ∧ j0.IsObj := by
            rcases hnd x with heq | ⟨ty0, c0, hx0, hdp⟩
            · exact ⟨_, heq.trans hx, hlive, hobj⟩
            · rw [hx] at hdp; exact ⟨⟨.nonref, ty0, c0⟩, hx0, trivial, by simpa [VarInfo.IsObj, hdp.1] using hobj⟩
          obtain ⟨j0, hx0, hl0, ho0⟩ := hx_out_ex
          refine ⟨_, .unbox hnobj hx0 hl0 ho0, fun w => ?_⟩
          show DropPt _ _
          by_cases e : w = d.fvarId
          · subst e; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact dropPt_refl _
          · simp only [RcCtx.bind, RcCtx.set, e, ↓reduceIte]; exact nonrefDropsTo_drops hnd w
      · rw [hv] at hlet ⊢; cases hlet with
        | @uproj _ _ _ j_ hsc hx hrn =>
          have hx_out_ex : ∃ j0, Γ_out x = some j0 ∧ (j0.IsRef ∨ j0.NonPtr) := by
            rcases hnd x with heq | ⟨ty0, c0, hx0, hdp⟩
            · exact ⟨_, heq.trans hx, hrn⟩
            · have hpr_f := hx_pr_f ty0 c0 hx0; rw [hx] at hdp; obtain ⟨hty, -, hmd⟩ := hdp
              rcases hrn with hxr | ⟨hmn, hobj, hnig⟩
              · rcases j_ with ⟨mx, _, _⟩
                cases mx with
                | nonref | token => exact False.elim hxr
                | persistent => rw [hpr_f] at hmd; cases hmd
                | obj _ _ _ => rw [hpr_f] at hmd; exact False.elim (Bool.false_ne_true hmd.1)
              · exact ⟨⟨.nonref, ty0, c0⟩, hx0, .inr ⟨rfl, hty ▸ hobj, hty ▸ hnig⟩⟩
          obtain ⟨j0, hx0, hrn0⟩ := hx_out_ex
          refine ⟨_, .uproj hsc hx0 hrn0, fun w => ?_⟩
          show DropPt _ _
          by_cases e : w = d.fvarId
          · subst e; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact dropPt_refl _
          · simp only [RcCtx.bind, RcCtx.set, e, ↓reduceIte]; exact nonrefDropsTo_drops hnd w
      · rw [hv] at hlet ⊢; cases hlet with
        | @sproj _ _ _ _ j_ hnobj hx hrn =>
          have hx_out_ex : ∃ j0, Γ_out x = some j0 ∧ (j0.IsRef ∨ j0.NonPtr) := by
            rcases hnd x with heq | ⟨ty0, c0, hx0, hdp⟩
            · exact ⟨_, heq.trans hx, hrn⟩
            · have hpr_f := hx_pr_f ty0 c0 hx0; rw [hx] at hdp; obtain ⟨hty, -, hmd⟩ := hdp
              rcases hrn with hxr | ⟨hmn, hobj, hnig⟩
              · rcases j_ with ⟨mx, _, _⟩
                cases mx with
                | nonref | token => exact False.elim hxr
                | persistent => rw [hpr_f] at hmd; cases hmd
                | obj _ _ _ => rw [hpr_f] at hmd; exact False.elim (Bool.false_ne_true hmd.1)
              · exact ⟨⟨.nonref, ty0, c0⟩, hx0, .inr ⟨rfl, hty ▸ hobj, hty ▸ hnig⟩⟩
          obtain ⟨j0, hx0, hrn0⟩ := hx_out_ex
          refine ⟨_, .sproj hnobj hx0 hrn0, fun w => ?_⟩
          show DropPt _ _
          by_cases e : w = d.fvarId
          · subst e; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte]; exact dropPt_refl _
          · simp only [RcCtx.bind, RcCtx.set, e, ↓reduceIte]; exact nonrefDropsTo_drops hnd w
    obtain ⟨Γ₁_out, hlet_out, hdt1⟩ := hlet_out_ex
    obtain ⟨hdt_c, hnru_c, hwf_c, hnd_c⟩ := cleanCtx_spec (dropsTo_trans hdt1 hdt) hwf₂
    exact .let_ hfr_out.1 hfrX hlet_out hdt_c hwf_c
      (hbase hwf hdisj hnib hchain hz0 hnu_p hroot_nn hp_n0n hfr_out.1 hfrX hlet_out hdt_c hnru_c hwf_c
        (.weaken (nonrefDropsTo_drops hnd_c) hwf₂ (.refl _) hk'))
  | _ => cases hc

private theorem notInBinders_let_strip_step {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {p root x : FVarId} {S_ : List FVarId} {Γ : RcCtx} {X : TokCtx}
    {d : LetDecl .impure} {k_in k_out : Code .impure}
    (hread : IsReadOf d.value x) (hxS : x ∈ S_)
    (hwf : Γ.WF) (hdisj : Disj Γ X) (hnib : NotInBinders Γ X (.let d k_in))
    (hchain : ChainIn Γ X p S_) (hz0 : AllInnerZero Γ p S_)
    (hnu_p : NotUpgradeable Γ p false)
    (hroot_nn : ∀ i0, Γ root = some i0 → i0.mode ≠ .nonref)
    (hp_n0n : ∀ ip e, Γ p = some ip → ip.mode ≠ .obj 0 e none)
    (hk : RcTypedTok S retTy rl? J Γ X (.let d k_in))
    (hbase : ∀ {J' Γ' Γ₁ Γ₂ X'},
      Γ'.WF → Disj Γ' X' → NotInBinders Γ' X' (.let d k_in) →
      ChainIn Γ' X' p S_ → AllInnerZero Γ' p S_ → NotUpgradeable Γ' p false →
      (∀ i0, Γ' root = some i0 → i0.mode ≠ .nonref) →
      (∀ ip e, Γ' p = some ip → ip.mode ≠ .obj 0 e none) →
      Γ' d.fvarId = none → X'.toks d.fvarId = none →
      LetTyped S Γ' d.fvarId d.type d.value Γ₁ → Γ₁.DropsTo Γ₂ → NoNonrefUpgrade Γ₁ Γ₂ → Γ₂.WF →
      RcTypedTok S retTy rl? J' Γ₂ (X'.bindLet d.fvarId d.value) k_in →
      RcTypedTok S retTy rl? J' Γ₂ (X'.bindLet d.fvarId d.value) k_out) :
    RcTypedTok S retTy rl? J Γ X (.let d k_out) :=
  notInBinders_let_strip_step_aux hread hxS hwf hdisj hnib hchain hz0 hnu_p hroot_nn hp_n0n
    (nonrefDropsTo_refl Γ) hk hbase

private theorem borrowProjTail_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout}
    {root : FVarId} {dropChk : Bool} {dropObjs? : Option Nat} {parent : FVarId}
    {k k' : Code .impure}
    (htail : BorrowProjTail root dropChk dropObjs? parent k k') :
    ∀ {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx} {chk : Bool} {h2 h3},
      Γ.WF → Disj Γ X → NotInBinders Γ X k → Code.Hygienic k →
      ChainIn Γ X parent [parent] → NotUpgradeable Γ parent false →
      root ≠ parent → (∀ i0, Γ root = some i0 → i0.mode ≠ .nonref) →
      (∀ ip e, Γ parent = some ip → ip.mode ≠ .obj 0 e none) →
      RcTypedTok S retTy rl? J Γ X (.inc parent 1 chk false (.dec root 1 dropChk false dropObjs? k h3) h2) →
      RcTypedTok S retTy rl? J Γ X k' := by
  induction htail with
  | @scalarRead parent next dchk dobjs? rest h3 hv =>
    intro J Γ X chk h2 h3' hwf hdisj hnib hhyg hchain hnu_p hrootp hroot_nn hp_n0n hk
    have hfr := fresh_of_notInBinders_let hnib
    have hne_nr : next.fvarId ≠ root := ne_of_notInBinders_let hnib (in_ctx_of_inc_dec hk)
    have hne_np : next.fvarId ≠ parent := fun e => by
      subst e; exact hhyg.2 next.fvarId (.inl (by
        simp only [Code.fv]
        rcases hv with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> simp [h', LetValue.fv])) List.mem_cons_self
    have h1 := comm_let_dec_under_inc (.inr hv) hne_nr (Ne.symm hrootp) hdisj hk
    have h2' := comm_let_inc (.inr hv) hne_np hfr.1 hfr.2.1 (hchain.noTok parent List.mem_cons_self) hdisj (.inl hwf) h1
    refine notInBinders_let_strip_step (.inr hv) List.mem_cons_self hwf hdisj
      (hnib.mono fun z hz => by simpa [Code.binders] using hz)
      hchain (allInnerZero_single Γ parent) hnu_p hroot_nn hp_n0n h2'
      (fun {J' Γ' Γ₁ Γ₂ X'} hwf' hdisj' hnib' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hfrΓ' hfrX' hlet hdt hnru hwf₂ hk' => ?_)
    have hfr' := fresh_of_notInBinders_let hnib'
    have hΓ1_eq : ∀ Γ₁', LetTyped S Γ' next.fvarId next.type next.value Γ₁' →
        Γ₁' = Γ'.bind next.fvarId next.type .nonref := by
      intro Γ₁' hl; rcases hv with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> rw [h'] at hl <;> cases hl <;> rfl
    have hΓ1 := hΓ1_eq _ hlet; subst hΓ1
    have hX_fld_none : (X'.bindLet next.fvarId next.value).flds next.fvarId = none := by
      rcases hv with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> simp [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, h']
    have hchain1 : ChainIn (Γ'.bind next.fvarId next.type .nonref) (X'.bindLet next.fvarId next.value) parent [parent] :=
      ⟨List.mem_cons_self,
        fun z hz => by simpa [TokCtx.bindLet] using hchain'.noTok z hz,
        fun q j hf => by
          simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, Ne.symm hne_np, ↓reduceIte] at hf
          obtain ⟨hqS, hqnr, hqps⟩ := hchain'.p_fld q j hf
          have hqn : q ≠ next.fvarId := fun e => by subst e; exact hfr'.2.2.2 parent j hf
          exact ⟨hqS, fun iq hiq => hqnr iq (by simpa [RcCtx.bind, RcCtx.set, hqn] using hiq),
            fun ip n e ps hip him => hqps ip n e ps (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hip) him⟩,
        fun ip n e ps hip him => hchain'.p_back ip n e ps (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hip) him,
        fun z _ _ hz hzp _ => absurd (List.mem_singleton.1 hz) hzp,
        fun z _ _ _ _ hz hzp _ _ => absurd (List.mem_singleton.1 hz) hzp,
        fun w q j hw hf => by
          by_cases ewn : w = next.fvarId
          · subst ewn; rw [hX_fld_none] at hf; cases hf
          · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, ewn, ↓reduceIte] at hf
            exact hchain'.out_fld w q j hw hf,
        fun w iw nw ew ps hw hiw him => by
          by_cases ewn : w = next.fvarId
          · subst ewn; simp only [RcCtx.bind, RcCtx.set, ↓reduceIte, Option.some.injEq] at hiw; subst hiw
            split at him <;> cases him
          · exact hchain'.out_back w iw nw ew ps hw (by simpa [RcCtx.bind, RcCtx.set, ewn] using hiw) him,
        fun z _ _ _ hz _ _ => by simp only [List.mem_singleton] at hz; subst hz; exact .self⟩
    obtain ⟨hchain₂, -⟩ := chainIn_weaken hchain1 (allInnerZero_single _ parent) hdt hnru hwf₂ (.refl _)
    have hdisj₂ : Disj Γ₂ (X'.bindLet next.fvarId next.value) := disj_of_drops (fun z hz => by
      simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
      by_cases e : z = next.fvarId
      · subst e; exact hfrX'
      · exact hdisj' z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt (.refl _)
    exact cancel_inc_dec_dec hwf₂ hdisj₂ hchain₂ (by simp [hrootp])
      (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_nr] using hr))
      (not_obj_zero_none_of_drops hdt fun ip e hip => hp_n0n' ip e (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hip))
      hk'
  | @oprojLast parent next i n chk_n dchk dobjs? rest h1 h2_n h3_p hv =>
    intro J Γ X chk h2 h3' hwf hdisj hnib hhyg hchain hnu_p hrootp hroot_nn hp_n0n hk
    have hfr := fresh_of_notInBinders_let hnib
    have hne_nr : next.fvarId ≠ root := ne_of_notInBinders_let hnib (in_ctx_of_inc_dec hk)
    have hne_np : next.fvarId ≠ parent := fun e => by
      subst e; exact hhyg.2 next.fvarId (.inl (by simp [Code.fv, hv, LetValue.fv])) List.mem_cons_self
    have h1' := comm_let_dec_under_inc (.inl ⟨i, h1, hv⟩) hne_nr (Ne.symm hrootp) hdisj hk
    have h2' := comm_let_inc (.inl ⟨i, h1, hv⟩) hne_np hfr.1 hfr.2.1 (hchain.noTok parent List.mem_cons_self) hdisj (.inl hwf) h1'
    refine notInBinders_let_strip_step (.inl ⟨i, h1, hv⟩) List.mem_cons_self hwf hdisj
      (hnib.mono fun z hz => by simpa [Code.binders] using hz)
      hchain (allInnerZero_single Γ parent) hnu_p hroot_nn hp_n0n h2'
      (fun {J' Γ' Γ₁ Γ₂ X'} hwf' hdisj' hnib' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hfrΓ' hfrX' hlet hdt hnru hwf₂ hk' => ?_)
    have hfr' := fresh_of_notInBinders_let hnib'
    rw [hv] at hlet; cases hlet with
    | oproj _ hpar hpar_r =>
      obtain ⟨hchain₂, hz0₂, hlf₂, hlb₂⟩ := chainIn_extend_let_oproj hv hwf' hchain' hz0'
        List.mem_cons_self ⟨_, hpar, hpar_r⟩ (by simp [hne_np]) hfrΓ' hfrX' hfr'.2.2.2 hdt hnru hwf₂
      have hdisj₂ : Disj Γ₂ (X'.bindLet next.fvarId next.value) := disj_of_drops (fun z hz => by
        simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases e : z = next.fvarId
        · subst e; exact hfrX'
        · exact hdisj' z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt (.refl _)
      have hnu : NotUpgradeable _ next.fvarId chk_n :=
        notUpgradeable_drops (fun iy hy hmn => by
          simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hy; cases hy
          split at hmn
          · cases hmn
          · rename_i hpr; exact .inr (Bool.eq_false_iff.2 hpr)) hdt
      have hnu_p₂ : NotUpgradeable _ parent false :=
        notUpgradeable_drops (fun ip hp hmn => hnu_p' ip (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hp) hmn) hdt
      have h3'' := comm_inc_dec_under_inc hne_nr hdisj₂ hk'
      have h4'' := comm_inc_inc hne_np (by simpa [TokCtx.bindLet] using hfrX') hnu hdisj₂ (.inl hwf₂) h3''
      exact strip_inc_for_cancel hwf₂ hdisj₂ hchain₂ hz0₂ hnu_p₂
        (by simp [Ne.symm hne_nr, hrootp])
        (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_nr] using hr))
        (not_obj_zero_none_of_drops hdt fun ip e hip => hp_n0n' ip e (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hip))
        List.mem_cons_self hne_np hlf₂ hlb₂ h4''
  | @oprojChain parent next i chk_n dchk dobjs? rest tail' h1 h2_n h3_p hv htail' ih =>
    intro J Γ X chk h2 h3' hwf hdisj hnib hhyg hchain hnu_p hrootp hroot_nn hp_n0n hk
    have hfr := fresh_of_notInBinders_let hnib
    have hne_nr : next.fvarId ≠ root := ne_of_notInBinders_let hnib (in_ctx_of_inc_dec hk)
    have hne_np : next.fvarId ≠ parent := fun e => by
      subst e; exact hhyg.2 next.fvarId (.inl (by simp [Code.fv, hv, LetValue.fv])) List.mem_cons_self
    have h1' := comm_let_dec_under_inc (.inl ⟨i, h1, hv⟩) hne_nr (Ne.symm hrootp) hdisj hk
    have h2' := comm_let_inc (.inl ⟨i, h1, hv⟩) hne_np hfr.1 hfr.2.1 (hchain.noTok parent List.mem_cons_self) hdisj (.inl hwf) h1'
    refine notInBinders_let_strip_step (.inl ⟨i, h1, hv⟩) List.mem_cons_self hwf hdisj
      (hnib.mono fun z hz => by simpa [Code.binders] using hz)
      hchain (allInnerZero_single Γ parent) hnu_p hroot_nn hp_n0n h2'
      (fun {J' Γ' Γ₁ Γ₂ X'} hwf' hdisj' hnib' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hfrΓ' hfrX' hlet hdt hnru hwf₂ hk' => ?_)
    have hfr' := fresh_of_notInBinders_let hnib'
    have hlet' := hlet
    rw [hv] at hlet; cases hlet with
    | oproj _ hpar hpar_r =>
      obtain ⟨hchain₂, hz0₂, hlf₂, hlb₂⟩ := chainIn_extend_let_oproj hv hwf' hchain' hz0'
        List.mem_cons_self ⟨_, hpar, hpar_r⟩ (by simp [hne_np]) hfrΓ' hfrX' hfr'.2.2.2 hdt hnru hwf₂
      have hdisj₂ : Disj Γ₂ (X'.bindLet next.fvarId next.value) := disj_of_drops (fun z hz => by
        simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases e : z = next.fvarId
        · subst e; exact hfrX'
        · exact hdisj' z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt (.refl _)
      have hnu : NotUpgradeable _ next.fvarId chk_n :=
        notUpgradeable_drops (fun iy hy hmn => by
          simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hy; cases hy
          split at hmn
          · cases hmn
          · rename_i hpr; exact .inr (Bool.eq_false_iff.2 hpr)) hdt
      have hnu_p₂ : NotUpgradeable _ parent false :=
        notUpgradeable_drops (fun ip hp hmn => hnu_p' ip (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hp) hmn) hdt
      have h3'' := comm_inc_dec_under_inc hne_nr hdisj₂ hk'
      have h4'' := comm_inc_inc hne_np (by simpa [TokCtx.bindLet] using hfrX') hnu hdisj₂ (.inl hwf₂) h3''
      have h5'' := strip_inc_for_cancel hwf₂ hdisj₂ hchain₂ hz0₂ hnu_p₂
        (by simp [Ne.symm hne_nr, hrootp])
        (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_nr] using hr))
        (not_obj_zero_none_of_drops hdt fun ip e hip => hp_n0n' ip e (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_np] using hip))
        List.mem_cons_self hne_np hlf₂ hlb₂ h4''
      obtain ⟨hchain_next, hnext_n0n, hnu_next, -, -, -⟩ :=
        chainIn_single_let_oproj hv hwf' hfrΓ' hfrX' hfr'.2.2.1 hfr'.2.2.2 ⟨_, hpar, hpar_r⟩ hdt hnru
      have hhyg_rest : Code.Hygienic rest :=
        hhyg.let_cont.cont rfl (fun _ h => by simp only [Code.fv]; exact .inr (.inr h)) (fun _ h => h)
      have hnib_orig : NotInBinders _ _ (.let next (.inc next.fvarId 1 chk_n false (.dec parent 1 dchk false dobjs? rest h3_p) h2_n)) :=
        hnib'.mono fun z hz => by simpa [Code.binders] using hz
      have hnib_rest : NotInBinders _ _ rest :=
        ((hnib_orig.of_letTyped hhyg hlet').of_drops hdt (.refl _)).mono fun z hz => by simpa [Code.binders] using hz
      exact ih hwf₂ hdisj₂ hnib_rest hhyg_rest hchain_next hnu_next (Ne.symm hne_nr)
        (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_nr] using hr))
        hnext_n0n h5''

private theorem borrowProjStep_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {d : LetDecl .impure} {k k' : Code .impure}
    (hwf : Γ.WF) (hdisj : Disj Γ X) (hnib : NotInBinders Γ X (.let d k))
    (hhyg : Code.Hygienic (.let d k)) (hstep : BorrowProjStep d k k')
    (hk : RcTypedTok S retTy rl? J Γ X (.let d k)) :
    RcTypedTok S retTy rl? J Γ X (.let d k') := by
  cases hstep with
  | @mk root i chk dropChk dropObjs? rest _ h1 h2 h3 hv htail =>
    generalize hc : Code.let d (.inc d.fvarId 1 chk false (.dec root 1 dropChk false dropObjs? rest h3) h2) = code at hk
    induction hk with
    | weaken hd hwf₂ hX _ ih =>
      exact .weaken hd hwf₂ hX (ih hwf₂ (disj_of_drops hdisj hd hX) (hnib.of_drops hd hX) hc)
    | weakenJ hJ _ ih => exact .weakenJ hJ (ih hwf hdisj hnib hc)
    | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
      refine .convert htok hfl hgarb hgn hpr (ih (wf_set_convert hwf hgn) (fun z hz => ?_) (hnib.of_convert htok) hc)
      by_cases e : z = t
      · subst e; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
    | leak hcons hwf₂ _ ih =>
      exact .leak hcons hwf₂ (ih hwf₂ (disj_of_consumeArg hdisj hcons) (hnib.of_consumeArg hcons) hc)
    | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
      refine .cover htok hfl hfld harg hcons hwf₂
        (ih hwf₂ (fun w hw => ?_) ((hnib.of_consumeArg hcons).of_cover_X htok) hc)
      have h0 := disj_of_consumeArg hdisj hcons w hw
      have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using h0
    | reback hfld hzq hz hzm hq hqm hig _ ih =>
      exact .reback hfld hzq hz hzm hq hqm hig
        (ih (wf_set_reback hwf hz hzq hq hqm hig) (disj_of_set_some hdisj (hdisj _ (by simp [hz])))
          (hnib.of_set_same_dom (by simp [hz])) hc)
    | deadEnd hde => cases hc; exact .deadEnd hde
    | isShared hv' => cases hc; rw [hv] at hv'; cases hv'
    | isSharedCases _ _ => cases hc
    | @tokOproj _ Γ_ X_ _ _ t ti j h1' hv' hfrΓ hfrX htok hfl hng hty hk' _ =>
      cases hc
      rw [hv] at hv'; cases hv'
      have hfr := fresh_of_notInBinders_let hnib
      obtain ⟨hchain', hd_n0n, hnu', -, -, -⟩ :=
        chainIn_single_tokOproj hv hwf hdisj hfrΓ hfrX htok hty hfr.2.2.1 hfr.2.2.2
      have hne_dt : d.fvarId ≠ root := fun e => by subst e; rw [hfrX] at htok; cases htok
      have hgt : Γ_ root = none := by
        cases h : Γ_ root with
        | none => rfl
        | some _ => have := hdisj root (by simp [h]); rw [htok] at this; cases this
      have hdisj' : Disj (Γ_.bind d.fvarId d.type (.obj 1 false none))
          ((X_.bindLet d.fvarId d.value).setTok root (some { ti with garbage := i :: ti.garbage })) := by
        intro z hz; simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases ed : z = d.fvarId
        · subst ed; simp [hne_dt, hfrX]
        · have hz0 : (Γ_ z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
          have hzt : z ≠ root := fun e => by subst e; rw [hgt] at hz0; cases hz0
          simp [hzt, hdisj z hz0]
      have hhyg_rest : Code.Hygienic rest :=
        hhyg.let_cont.cont rfl (fun _ h => by simp only [Code.fv]; exact .inr (.inr h)) (fun _ h => h)
      have hnib_rest : NotInBinders _ _ rest :=
        (hnib.of_tokOproj hhyg hv htok).mono fun z hz => by simpa [Code.binders] using hz
      exact .tokOproj hv hfrΓ hfrX htok hfl hng hty
        (borrowProjTail_rcTypedTok htail (wf_bind_obj_none hwf hfrΓ) hdisj' hnib_rest hhyg_rest
          hchain' hnu' (Ne.symm hne_dt)
          (fun i0 hr => by simp [RcCtx.bind, RcCtx.set, Ne.symm hne_dt, hgt] at hr)
          hd_n0n hk')
    | @let_ _ Γ_ X_ _ _ Γ₁ Γ₂ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
      cases hc
      have hfr := fresh_of_notInBinders_let hnib
      have hlet' := hlet
      rw [hv] at hlet; cases hlet with
      | @oproj _ _ _ jr hroot_o hroot hroot_r =>
        obtain ⟨hdt_c, hnru_c, hwf_c, hnd_c⟩ := cleanCtx_spec hdt hwf₂
        obtain ⟨hchain', hd_n0n, hnu', -, -, -⟩ :=
          chainIn_single_let_oproj hv hwf hfrΓ hfrX hfr.2.2.1 hfr.2.2.2 ⟨_, hroot, hroot_r⟩ hdt_c hnru_c
        have hne_dr : d.fvarId ≠ root := fun e => by subst e; rw [hfrΓ] at hroot; cases hroot
        have hdisj_c : Disj _ (X_.bindLet d.fvarId d.value) := disj_of_drops (fun z hz => by
          simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
          by_cases e : z = d.fvarId
          · subst e; exact hfrX
          · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt_c (.refl _)
        have hroot_nn' : ∀ i0, (cleanCtx (Γ_.bind d.fvarId d.type (.obj 0 false (some [root]))) Γ₂) root = some i0 → i0.mode ≠ .nonref :=
          not_nonref_of_drops hdt_c fun i0 hr => by
            simp only [RcCtx.bind, RcCtx.set, Ne.symm hne_dr, ↓reduceIte, hroot, Option.some.injEq] at hr
            subst hr; rcases jr with ⟨mr, _, _⟩; cases mr with | nonref => exact False.elim hroot_r | _ => intro h; cases h
        have hhyg_rest : Code.Hygienic rest :=
          hhyg.let_cont.cont rfl (fun _ h => by simp only [Code.fv]; exact .inr (.inr h)) (fun _ h => h)
        have hnib_rest : NotInBinders _ _ rest :=
          ((hnib.of_letTyped hhyg hlet').of_drops hdt_c (.refl _)).mono fun z hz => by simpa [Code.binders] using hz
        exact .let_ hfrΓ hfrX hlet' hdt_c hwf_c
          (borrowProjTail_rcTypedTok htail hwf_c hdisj_c hnib_rest hhyg_rest
            hchain' hnu' (Ne.symm hne_dr) hroot_nn' hd_n0n (.weaken (nonrefDropsTo_drops hnd_c) hwf₂ (.refl _) hk'))
    | _ => cases hc

private theorem borrowDiscrProject_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout}
    {root : FVarId} {dropChk : Bool} {discr x : FVarId} {k k' : Code .impure}
    (hproj : BorrowDiscrProject root dropChk discr x k k') :
    ∀ {J : RcJCtxTok} {S_ : List FVarId} {Γ : RcCtx} {X : TokCtx} {chk : Bool} {h2 h3},
      Γ.WF → Disj Γ X → NotInBinders Γ X k → Code.Hygienic k →
      ChainIn Γ X discr S_ → AllInnerZero Γ discr S_ → NotUpgradeable Γ discr false → x ∈ S_ →
      root ∉ S_ → (∀ i0, Γ root = some i0 → i0.mode ≠ .nonref) →
      (∀ ip e, Γ discr = some ip → ip.mode ≠ .obj 0 e none) →
      (∀ z ∈ S_, z ∉ Code.binders k) →
      RcTypedTok S retTy rl? J Γ X (.inc discr 1 chk false (.dec root 1 dropChk false none k h3) h2) →
      RcTypedTok S retTy rl? J Γ X k' := by
  induction hproj with
  | @last x d i n chk_d dchk dobjs? rest h1 h2_d h3_d hv =>
    intro J S_ Γ X chk h2 h3' hwf hdisj hnib hhyg hchain hz0 hnu_p hxS hrootS hroot_nn hp_n0n hSnb hk
    have hfr := fresh_of_notInBinders_let hnib
    have hne_dr : d.fvarId ≠ root := ne_of_notInBinders_let hnib (in_ctx_of_inc_dec hk)
    have hdS : d.fvarId ∉ S_ := not_mem_of_notInBinders_let hSnb
    have hne_dp : d.fvarId ≠ discr := fun e => by subst e; exact hdS hchain.mem_p
    have hne_xr : x ≠ root := fun e => by subst e; exact hrootS hxS
    have h1' := comm_let_dec_under_inc (.inl ⟨i, h1, hv⟩) hne_dr hne_xr hdisj hk
    have h2' := comm_let_inc (.inl ⟨i, h1, hv⟩) hne_dp hfr.1 hfr.2.1 (hchain.noTok x hxS) hdisj (.inl hwf) h1'
    refine notInBinders_let_strip_step (.inl ⟨i, h1, hv⟩) hxS hwf hdisj
      (hnib.mono fun z hz => by simpa [Code.binders] using hz)
      hchain hz0 hnu_p hroot_nn hp_n0n h2'
      (fun {J' Γ' Γ₁ Γ₂ X'} hwf' hdisj' hnib' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hfrΓ' hfrX' hlet hdt hnru hwf₂ hk' => ?_)
    have hfr' := fresh_of_notInBinders_let hnib'
    rw [hv] at hlet; cases hlet with
    | oproj _ hx hx_r =>
      obtain ⟨hchain₂, hz0₂, hlf₂, hlb₂⟩ := chainIn_extend_let_oproj hv hwf' hchain' hz0'
        hxS ⟨_, hx, hx_r⟩ hdS hfrΓ' hfrX' hfr'.2.2.2 hdt hnru hwf₂
      have hdisj₂ : Disj Γ₂ (X'.bindLet d.fvarId d.value) := disj_of_drops (fun z hz => by
        simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases e : z = d.fvarId
        · subst e; exact hfrX'
        · exact hdisj' z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt (.refl _)
      have hnu : NotUpgradeable _ d.fvarId chk_d :=
        notUpgradeable_drops (fun iy hy hmn => by
          simp only [RcCtx.bind, RcCtx.set, ↓reduceIte] at hy; cases hy
          split at hmn
          · cases hmn
          · rename_i hpr; exact .inr (Bool.eq_false_iff.2 hpr)) hdt
      have hnu_p₂ : NotUpgradeable _ discr false :=
        notUpgradeable_drops (fun ip hp hmn => hnu_p' ip (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dp] using hp) hmn) hdt
      have h3'' := comm_inc_dec_under_inc hne_dr hdisj₂ hk'
      have h4'' := comm_inc_inc hne_dp (by simpa [TokCtx.bindLet] using hfrX') hnu hdisj₂ (.inl hwf₂) h3''
      exact strip_inc_for_cancel hwf₂ hdisj₂ hchain₂ hz0₂ hnu_p₂
        (fun hm => (List.mem_cons.1 hm).elim (Ne.symm hne_dr) hrootS)
        (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dr] using hr))
        (not_obj_zero_none_of_drops hdt fun ip e hip => hp_n0n' ip e (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dp] using hip))
        List.mem_cons_self hne_dp hlf₂ hlb₂ h4''
  | @step x d i k_rest k_rest' h1 hv hproj' ih =>
    intro J S_ Γ X chk h2 h3' hwf hdisj hnib hhyg hchain hz0 hnu_p hxS hrootS hroot_nn hp_n0n hSnb hk
    have hfr := fresh_of_notInBinders_let hnib
    have hne_dr : d.fvarId ≠ root := ne_of_notInBinders_let hnib (in_ctx_of_inc_dec hk)
    have hdS : d.fvarId ∉ S_ := not_mem_of_notInBinders_let hSnb
    have hne_dp : d.fvarId ≠ discr := fun e => by subst e; exact hdS hchain.mem_p
    have hne_xr : x ≠ root := fun e => by subst e; exact hrootS hxS
    have h1' := comm_let_dec_under_inc (.inl ⟨i, h1, hv⟩) hne_dr hne_xr hdisj hk
    have h2' := comm_let_inc (.inl ⟨i, h1, hv⟩) hne_dp hfr.1 hfr.2.1 (hchain.noTok x hxS) hdisj (.inl hwf) h1'
    refine notInBinders_let_strip_step (.inl ⟨i, h1, hv⟩) hxS hwf hdisj
      (hnib.mono fun z hz => by simpa [Code.binders] using hz)
      hchain hz0 hnu_p hroot_nn hp_n0n h2'
      (fun {J' Γ' Γ₁ Γ₂ X'} hwf' hdisj' hnib' hchain' hz0' hnu_p' hroot_nn' hp_n0n' hfrΓ' hfrX' hlet hdt hnru hwf₂ hk' => ?_)
    have hfr' := fresh_of_notInBinders_let hnib'
    have hlet' := hlet
    rw [hv] at hlet; cases hlet with
    | oproj _ hx hx_r =>
      obtain ⟨hchain₂, hz0₂, -, -⟩ := chainIn_extend_let_oproj hv hwf' hchain' hz0'
        hxS ⟨_, hx, hx_r⟩ hdS hfrΓ' hfrX' hfr'.2.2.2 hdt hnru hwf₂
      have hdisj₂ : Disj Γ₂ (X'.bindLet d.fvarId d.value) := disj_of_drops (fun z hz => by
        simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases e : z = d.fvarId
        · subst e; exact hfrX'
        · exact hdisj' z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt (.refl _)
      have hnu_p₂ : NotUpgradeable _ discr false :=
        notUpgradeable_drops (fun ip hp hmn => hnu_p' ip (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dp] using hp) hmn) hdt
      have hdn : d.fvarId ∉ Code.binders k_rest := by
        have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
      have hnib_orig : NotInBinders _ _ (.let d k_rest) :=
        hnib'.mono fun z hz => by simpa [Code.binders] using hz
      have hnib_rest : NotInBinders _ _ k_rest :=
        (hnib_orig.of_letTyped hhyg hlet').of_drops hdt (.refl _)
      exact ih hwf₂ hdisj₂ hnib_rest hhyg.let_cont hchain₂ hz0₂ hnu_p₂ List.mem_cons_self
        (fun hm => (List.mem_cons.1 hm).elim (Ne.symm hne_dr) hrootS)
        (not_nonref_of_drops hdt fun i0 hr => hroot_nn' i0 (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dr] using hr))
        (not_obj_zero_none_of_drops hdt fun ip e hip => hp_n0n' ip e (by simpa [RcCtx.bind, RcCtx.set, Ne.symm hne_dp] using hip))
        (fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ hdn) (fun hz' hm => hSnb z hz' (List.mem_cons_of_mem _ hm)))
        hk'

private theorem borrowDiscrAlts_lookup {root : FVarId} {dropChk : Bool} {discr : FVarId}
    {as as' : List (Alt .impure)} (h : BorrowDiscrAlts root dropChk discr as as') :
    (∀ arm', Alt.default arm' ∉ as') ∧
    (∀ arm, Alt.default arm ∉ as) ∧
    (∀ info arm' h', Alt.ctorAlt info arm' h' ∈ as' →
      ∃ arm, Alt.ctorAlt info arm h' ∈ as ∧
        ((info.isScalar = true ∧ ∃ hdec, arm' = .dec root 1 dropChk false none arm hdec) ∨
         (info.isScalar = false ∧ BorrowDiscrProject root dropChk discr discr arm arm'))) := by
  induction h with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | @scalar info arm hh hdec as as' hsc _ ih =>
    refine ⟨fun a hm => ?_, fun a hm => ?_, fun info' arm' h' hm => ?_⟩
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · exact ih.1 a h1
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · exact ih.2.1 a h1
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0; exact ⟨arm, List.mem_cons_self, .inl ⟨hsc, hdec, rfl⟩⟩
      · obtain ⟨a0, ha0, hrel⟩ := ih.2.2 info' arm' h' h1
        exact ⟨a0, List.mem_cons_of_mem _ ha0, hrel⟩
  | @heap info arm arm' hh as as' hsc harm _ ih =>
    refine ⟨fun a hm => ?_, fun a hm => ?_, fun info' arm0 h' hm => ?_⟩
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · exact ih.1 a h1
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · exact ih.2.1 a h1
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0; exact ⟨arm, List.mem_cons_self, .inr ⟨hsc, harm⟩⟩
      · obtain ⟨a0, ha0, hrel⟩ := ih.2.2 info' arm0 h' h1
        exact ⟨a0, List.mem_cons_of_mem _ ha0, hrel⟩

private theorem borrowDiscrBefore_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout}
    {root x : FVarId} {k k' : Code .impure}
    (hb : BorrowDiscrBefore root x k k') :
    ∀ {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx},
      Γ.WF → Disj Γ X → NotInBinders Γ X k → Code.Hygienic k →
      ChainIn Γ X x [x] →
      root ≠ x → root ∉ Code.binders k → (∀ i0, Γ root = some i0 → i0.mode ≠ .nonref) →
      (∀ ix e, Γ x = some ix → ix.mode ≠ .obj 0 e none) →
      NotFlag X x → NoFldParent X x →
      (∀ ix, Γ x = some ix → ix.ctor? = none) → NotUpgradeable Γ x false →
      x ∉ Code.binders k →
      RcTypedTok S retTy rl? J Γ X k →
      RcTypedTok S retTy rl? J Γ X k' := by
  induction hb with
  | @proj x d i k_rest k_rest' h1 hv hb' ih =>
    intro J Γ X hwf hdisj hnib hhyg hchain hrootx hroot_nb hroot_nn hx_n0n hnf hnp hc0 hnu hxnb hk
    have htx : X.toks x = none := hchain.noTok x List.mem_cons_self
    clear hchain hx_n0n hnf hnp hc0 hnu hxnb
    generalize hc : Code.let d k_rest = code at hk
    induction hk with
    | weaken hd hwf₂ hX _ ih' =>
      exact .weaken hd hwf₂ hX (ih' hwf₂ (disj_of_drops hdisj hd hX) (hnib.of_drops hd hX)
        (not_nonref_of_drops hd hroot_nn) (TokCtx.DropsTo.toks_none hX htx) hc)
    | weakenJ hJ _ ih' => exact .weakenJ hJ (ih' hwf hdisj hnib hroot_nn htx hc)
    | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih' =>
      have hxt : x ≠ t := fun e => by subst e; rw [htx] at htok; cases htok
      refine .convert htok hfl hgarb hgn hpr (ih' (wf_set_convert hwf hgn) (fun z hz => ?_)
        (hnib.of_convert htok) (fun i0 hr => ?_) (by simpa [TokCtx.setTok, hxt] using htx) hc)
      · by_cases e : z = t
        · subst e; simp [TokCtx.setTok]
        · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
      · by_cases e : root = t
        · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr; subst hr; intro h; cases h
        · exact hroot_nn i0 (by simpa [RcCtx.set, e] using hr)
    | leak hcons hwf₂ _ ih' =>
      exact .leak hcons hwf₂ (ih' hwf₂ (disj_of_consumeArg hdisj hcons) (hnib.of_consumeArg hcons)
        (not_nonref_of_consumeArg hcons hroot_nn) htx hc)
    | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih' =>
      have hxt : x ≠ t := fun e => by subst e; rw [htx] at htok; cases htok
      refine .cover htok hfl hfld harg hcons hwf₂ (ih' hwf₂ (fun w hw => ?_)
        ((hnib.of_consumeArg hcons).of_cover_X htok)
        (not_nonref_of_consumeArg hcons hroot_nn)
        (by simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hxt] using htx) hc)
      have h0 := disj_of_consumeArg hdisj hcons w hw
      have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using h0
    | @reback _ _ _ z _ _ _ _ _ _ _ _ _ _ hfld hzq hz hzm hq hqm hig _ ih' =>
      refine .reback hfld hzq hz hzm hq hqm hig (ih' (wf_set_reback hwf hz hzq hq hqm hig)
        (disj_of_set_some hdisj (hdisj z (by simp [hz]))) (hnib.of_set_same_dom (by simp [hz]))
        (fun i0 hr => ?_) htx hc)
      by_cases e : root = z
      · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr; subst hr; intro h; cases h
      · exact hroot_nn i0 (by simpa [RcCtx.set, e] using hr)
    | deadEnd hde => cases hc; exact .deadEnd hde
    | isShared hv' => cases hc; rw [hv] at hv'; cases hv'
    | isSharedCases _ hv' => cases hc; rw [hv] at hv'; cases hv'
    | tokOproj hv' _ _ htok => cases hc; rw [hv] at hv'; cases hv'; rw [htx] at htok; cases htok
    | @let_ _ Γ_ X_ _ _ Γ₁ Γ₂ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
      cases hc
      have hfr := fresh_of_notInBinders_let hnib
      have hlet' := hlet
      rw [hv] at hlet; cases hlet with
      | oproj _ hx hx_r =>
        obtain ⟨hdt_c, hnru_c, hwf_c, hnd_c⟩ := cleanCtx_spec hdt hwf₂
        obtain ⟨hchain₂, hd_n0n, hnu₂, hc0₂, hnf₂, hnp₂⟩ :=
          chainIn_single_let_oproj hv hwf hfrΓ hfrX hfr.2.2.1 hfr.2.2.2 ⟨_, hx, hx_r⟩ hdt_c hnru_c
        have hdisj₂ : Disj _ (X_.bindLet d.fvarId d.value) := disj_of_drops (fun z hz => by
          simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
          by_cases e : z = d.fvarId
          · subst e; exact hfrX
          · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt_c (.refl _)
        have hdn : d.fvarId ∉ Code.binders k_rest := by
          have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
        have hne_rd : root ≠ d.fvarId := fun e => by subst e; exact hroot_nb List.mem_cons_self
        have hroot_nb' : root ∉ Code.binders k_rest := fun hm => hroot_nb (List.mem_cons_of_mem _ hm)
        exact .let_ hfrΓ hfrX hlet' hdt_c hwf_c
          (ih hwf_c hdisj₂ ((hnib.of_letTyped hhyg hlet').of_drops hdt_c (.refl _)) hhyg.let_cont
            hchain₂ hne_rd hroot_nb'
            (not_nonref_of_drops hdt_c fun i0 hr => hroot_nn i0 (by simpa [RcCtx.bind, RcCtx.set, hne_rd] using hr))
            hd_n0n hnf₂ hnp₂ hc0₂ hnu₂ hdn (.weaken (nonrefDropsTo_drops hnd_c) hwf₂ (.refl _) hk'))
    | _ => cases hc
  | @split x chk dropChk cs alts' h2 h3 hdiscr halts =>
    intro J Γ X hwf hdisj hnib hhyg hchain hrootx _ hroot_nn hx_n0n hnf hnp hc0 hnu hxnb hk
    obtain ⟨hno_def', hno_def, hlookup⟩ := borrowDiscrAlts_lookup halts
    have h1 := comm_cases_dec_under_inc (hdiscr.symm ▸ Ne.symm hrootx) hdisj hk
    let decAlts := cs.alts.map fun a => a.updateCode (.dec root 1 dropChk false none a.getCode h3)
    let midAlts : Array (Alt .impure) := cs.alts.map fun a =>
      match a with
      | .ctorAlt info arm h =>
        if info.isScalar then Alt.ctorAlt info (.dec root 1 dropChk false none arm h3) h
        else Alt.ctorAlt info (.inc x 1 chk false (.dec root 1 dropChk false none arm h3) h2) h
      | other => other
    have h2' : RcTypedTok S retTy rl? J Γ X (.cases ((cs.updateAlts decAlts).updateAlts midAlts)) := by
      refine comm_cases_inc (by rcases cs with ⟨_, _, _, _⟩; exact hdiscr) ?_ ?_ hdisj (.inl hwf) hnf hnp hc0 hnu h1
      · intro info arm' h' hm'
        rw [Array.toList_map, List.mem_map] at hm'
        obtain ⟨a, ha, he⟩ := hm'
        cases a with
        | ctorAlt info0 arm0 h0 =>
          by_cases hsc : info0.isScalar = true
          · simp only [hsc, ↓reduceIte, Alt.ctorAlt.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            left; refine ⟨hsc, ?_⟩
            have hupd_a : (cs.updateAlts decAlts).alts = decAlts := by rcases cs with ⟨_, _, _, _⟩; rfl
            rw [hupd_a, Array.toList_map, List.mem_map]
            exact ⟨.ctorAlt info0 arm0 h', ha, by simp [Alt.updateCode, Alt.getCode]⟩
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte, Alt.ctorAlt.injEq] at he; obtain ⟨rfl, rfl⟩ := he
            right; refine ⟨Bool.eq_false_iff.2 hsc, .dec root 1 dropChk false none arm0 h3, rfl, ?_⟩
            have hupd_a : (cs.updateAlts decAlts).alts = decAlts := by rcases cs with ⟨_, _, _, _⟩; rfl
            rw [hupd_a, Array.toList_map, List.mem_map]
            exact ⟨.ctorAlt info0 arm0 h', ha, by simp [Alt.updateCode, Alt.getCode]⟩
        | default arm0 => exact absurd ha (hno_def arm0)
        | alt _ _ _ h0 => nomatch h0
      · intro arm' hm'
        rw [Array.toList_map, List.mem_map] at hm'
        obtain ⟨a, ha, he⟩ := hm'
        cases a with
        | ctorAlt info0 arm0 h0 => by_cases hsc : info0.isScalar = true <;> simp [hsc] at he
        | default arm0 => exact absurd ha (hno_def arm0)
        | alt _ _ _ h0 => nomatch h0
    have hupd_eq : (cs.updateAlts decAlts).updateAlts midAlts = cs.updateAlts midAlts := by
      rcases cs with ⟨_, _, _, _⟩; rfl
    rw [hupd_eq] at h2'
    have hmid_mem : ∀ info arm h', Alt.ctorAlt info arm h' ∈ cs.alts.toList →
        (info.isScalar = true → Alt.ctorAlt info (.dec root 1 dropChk false none arm h3) h' ∈ midAlts.toList) ∧
        (info.isScalar = false → Alt.ctorAlt info (.inc x 1 chk false (.dec root 1 dropChk false none arm h3) h2) h' ∈ midAlts.toList) := by
      intro info arm h' hm
      refine ⟨fun hsc => ?_, fun hsc => ?_⟩
      · rw [Array.toList_map, List.mem_map]; exact ⟨.ctorAlt info arm h', hm, by simp [hsc]⟩
      · rw [Array.toList_map, List.mem_map]; exact ⟨.ctorAlt info arm h', hm, by simp [hsc]⟩
    have hhyg_cs : Code.Hygienic (.cases cs) :=
      hhyg.cont rfl (fun _ h => by simp only [Code.fv]; exact .inr (.inr h)) (fun _ h => h)
    have hnib_cs : NotInBinders Γ X (.cases cs) := hnib.mono fun z hz => by simpa [Code.binders] using hz
    have hxnb_cs : x ∉ Code.binders (.cases cs) := by simpa [Code.binders] using hxnb
    have hsplit_aux : ∀ {Γ_out Γ_in : RcCtx} {X_ : TokCtx} {J_ : RcJCtxTok},
        Γ_out.WF → Disj Γ_out X_ → NotInBinders Γ_out X_ (.cases cs) →
        ChainIn Γ_out X_ x [x] → NotUpgradeable Γ_out x false →
        (∀ i0, Γ_out root = some i0 → i0.mode ≠ .nonref) →
        (∀ ix e, Γ_out x = some ix → ix.mode ≠ .obj 0 e none) →
        NotFlag X_ x → NonrefDropsTo Γ_out Γ_in →
        RcTypedTok S retTy rl? J_ Γ_in X_ (.cases (cs.updateAlts midAlts)) →
        RcTypedTok S retTy rl? J_ Γ_out X_ (.cases (cs.updateAlts alts')) := by
      intro Γ_out Γ_in X_ J_ hwf hdisj hnib_cs hchain hnu hroot_nn hx_n0n hnf hnd h2''
      generalize hc : Code.cases (cs.updateAlts midAlts) = code at h2''
      induction h2'' generalizing Γ_out with
      | weaken hd hwf₂ hX _ ih' =>
        obtain ⟨hdt_o, hnru_o, hwf_o, hnd_o⟩ := nonrefDrops_weaken hnd hd hwf₂
        obtain ⟨hchain', -⟩ := chainIn_weaken hchain (allInnerZero_single _ x) hdt_o hnru_o hwf_o hX
        exact .weaken hdt_o hwf_o hX
          (ih' hwf_o (disj_of_drops hdisj hdt_o hX) (hnib_cs.of_drops hdt_o hX) hchain'
            (notUpgradeable_drops hnu hdt_o)
            (not_nonref_of_drops hdt_o hroot_nn) (not_obj_zero_none_of_drops hdt_o hx_n0n)
            (fun t ti ht => by obtain ⟨ti0, ht0, -, hfl, -⟩ := hX.1 t ti ht; rw [hfl]; exact hnf t ti0 ht0)
            hnd_o hc)
      | weakenJ hJ _ ih' => exact .weakenJ hJ (ih' hwf hdisj hnib_cs hchain hnu hroot_nn hx_n0n hnf hnd hc)
      | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih' =>
        have hgt : Γ_out t = none := by
          cases h : Γ_out t with
          | none => rfl
          | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
        obtain ⟨hchain', -⟩ := chainIn_convert hchain (allInnerZero_single _ x) htok
        have hxt : x ≠ t := fun e' => by subst e'; have := hchain.noTok x List.mem_cons_self; rw [htok] at this; cases this
        have hdisj' : Disj (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) (X_.setTok t none) := fun z hz => by
          by_cases e : z = t
          · subst e; simp [TokCtx.setTok]
          · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
        have hroot_nn' : ∀ i0, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) root = some i0 → i0.mode ≠ .nonref := fun i0 hr => by
          by_cases e : root = t
          · subst e; simp only [RcCtx.set, ↓reduceIte, Option.some.injEq] at hr; subst hr; intro h; cases h
          · exact hroot_nn i0 (by simpa [RcCtx.set, e] using hr)
        have hx_n0n' : ∀ ix e, (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) x = some ix → ix.mode ≠ .obj 0 e none := fun ix e hx' =>
          hx_n0n ix e (by simpa [RcCtx.set, hxt] using hx')
        have hnu' : NotUpgradeable (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) x false := fun ix hx' hmn =>
          hnu ix (by simpa [RcCtx.set, hxt] using hx') hmn
        have hnf' : NotFlag (X_.setTok t none) x := fun u ui hu => by
          by_cases e : u = t
          · subst e; simp [TokCtx.setTok] at hu
          · exact hnf u ui (by simpa [TokCtx.setTok, e] using hu)
        have hnd' : NonrefDropsTo (Γ_out.set t (some ⟨.obj 1 true none, ti.ty, none⟩))
            (Γ_.set t (some ⟨.obj 1 true none, ti.ty, none⟩)) := fun w => by
          by_cases e : w = t
          · subst e; simp [RcCtx.set]
          · simp only [RcCtx.set, e, ↓reduceIte]; exact hnd w
        exact .convert htok hfl hgarb hgt hpr
          (ih' (wf_set_convert hwf hgt) hdisj' (hnib_cs.of_convert htok) hchain' hnu' hroot_nn' hx_n0n' hnf' hnd' hc)
      | leak hcons hwf₂ _ ih' =>
        obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, -, hcons_out, hwf_out2, hchain', -, hnu', hnd', -⟩ :=
          nonrefDrops_consumeArg hwf hchain (allInnerZero_single _ x) hnu hnd hcons hwf₂
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.leak hcons_out hwf_out2
            (ih' hwf_out2 (disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out)
              ((hnib_cs.of_drops hdt_pre (.refl _)).of_consumeArg hcons_out) hchain' hnu'
              (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
              (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hx_n0n)) hnf hnd' hc))
      | @cover _ Γ_ X_ t ti j z _ _ htok hfl hfld harg hcons hwf₂ _ ih' =>
        obtain ⟨Γ_pre, Γ_out₂, hdt_pre, hwf_pre, harg_fn, hcons_out, hwf_out2, hchain', -, hnu', hnd', -⟩ :=
          nonrefDrops_consumeArg hwf hchain (allInnerZero_single _ x) hnu hnd hcons hwf₂
        have hchain'' := chainIn_cover_X (j := j) hchain' htok
        have hdisj' : Disj Γ_out₂
            (((X_.clearFld t j).setFld t none).setTok t
              (some { ti with garbage := ti.garbage.filter (· ≠ j) })) := fun w hw => by
          have h0 := disj_of_consumeArg (disj_of_drops hdisj hdt_pre (.refl _)) hcons_out w hw
          have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
          simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt, ↓reduceIte]; exact h0
        have hnf' : NotFlag
            (((X_.clearFld t j).setFld t none).setTok t
              (some { ti with garbage := ti.garbage.filter (· ≠ j) })) x := fun u ui hu => by
          simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld] at hu
          by_cases e : u = t
          · subst e; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu; exact hnf u ti htok
          · simp only [e, ↓reduceIte] at hu; exact hnf u ui hu
        exact .weaken hdt_pre hwf_pre (.refl _)
          (.cover htok hfl hfld (harg_fn harg) hcons_out hwf_out2
            (ih' hwf_out2 hdisj' (((hnib_cs.of_drops hdt_pre (.refl _)).of_consumeArg hcons_out).of_cover_X htok)
              hchain'' hnu'
              (not_nonref_of_consumeArg hcons_out (not_nonref_of_drops hdt_pre hroot_nn))
              (not_obj_zero_none_of_consumeArg hcons_out (not_obj_zero_none_of_drops hdt_pre hx_n0n)) hnf' hnd' hc))
      | @reback _ Γ_ X_ z q j iz nz ez bz iq nq eq_ _ hfld hzq hz hzm hq hqm hig _ ih' =>
        obtain ⟨Γ_out', hwf', hdisj', hchain', -, hnu', hnd', hnn_fn, hp_fn, hnib_fn, -, hwrap⟩ :=
          nonrefDrops_reback (Sigs_ := S) (retTy := retTy) (rl? := rl?) (J := _) hwf hdisj hchain (allInnerZero_single _ x) hnu hnd hfld hzq hz hzm hq hqm hig
        exact hwrap _ (ih' hwf' hdisj' (hnib_fn _ hnib_cs) hchain' hnu' (hnn_fn root hroot_nn) (hp_fn hx_n0n) hnf hnd' hc)
      | flagCases hdiscr_f htok hfl =>
        cases hc
        have hdx : (cs.updateAlts midAlts).discr = x := by rcases cs with ⟨_, _, _, _⟩; exact hdiscr
        rw [hdx] at hdiscr_f; subst hdiscr_f; exact absurd hfl (hnf _ _ htok)
      | @cases _ Γ_ X_ _ ix hx hlive hig hwf_arms harms hdef _ _ =>
        cases hc
        have hdx1 : (cs.updateAlts midAlts).discr = x := by rcases cs with ⟨_, _, _, _⟩; exact hdiscr
        have hdx2 : (cs.updateAlts alts').discr = x := by rcases cs with ⟨_, _, _, _⟩; exact hdiscr
        have halts1 : (cs.updateAlts midAlts).alts = midAlts := by rcases cs with ⟨_, _, _, _⟩; rfl
        have halts2 : (cs.updateAlts alts').alts = alts' := by rcases cs with ⟨_, _, _, _⟩; rfl
        rw [hdx1] at hx hwf_arms harms
        rw [halts1] at hwf_arms harms
        have hwf_of_nd : ∀ {Γ_o Γ_i : RcCtx}, NonrefDropsTo Γ_o Γ_i → Γ_i.WF → Γ_o.WF := by
          intro Γ_o Γ_i hnd' hwf_i w iw nw ew ps hw hwm q hq
          rcases hnd' w with heq | ⟨_, _, hnr, -⟩
          · rw [heq] at hw
            obtain ⟨jq, hjq, hjql, hjqig⟩ := hwf_i w iw nw ew ps hw hwm q hq
            rcases hnd' q with heq' | ⟨tyq, cq, hnrq, hdpq⟩
            · exact ⟨jq, heq'.symm ▸ hjq, hjql, hjqig⟩
            · rw [hjq] at hdpq; exact ⟨⟨.nonref, tyq, cq⟩, hnrq, trivial, hdpq.1 ▸ hjqig⟩
          · rw [hnr, Option.some.injEq] at hw; subst hw; cases hwm
        rcases hnd x with heq_x | ⟨tyx, cx, hx_nr, hdp_x⟩
        · have hx_out : Γ_out x = some ix := heq_x.trans hx
          have hnd_ref : ∀ info, NonrefDropsTo (Γ_out.refine x info) (Γ_.refine x info) := fun info w => by
            by_cases e : w = x
            · subst e; left; unfold RcCtx.refine; rw [heq_x]
              cases Γ_ w with
              | none => exact heq_x
              | some i => rcases i with ⟨m, _, _⟩; cases m <;> simp [RcCtx.set, heq_x]
            · rw [refine_apply_ne e, refine_apply_ne e]; exact hnd w
          refine .cases (hdx2.symm ▸ hx_out) hlive hig ?_ ?_ ?_
          · intro info arm' h' hm' hnex
            rw [hdx2]; rw [halts2] at hm'
            obtain ⟨arm, hm_cs, hrel⟩ := hlookup info arm' h' hm'
            rcases hrel with ⟨hsc, -, -⟩ | ⟨hsc, -⟩
            · exact hwf_of_nd (hnd_ref info) (hwf_arms info _ h' ((hmid_mem info arm h' hm_cs).1 hsc) hnex)
            · exact hwf_of_nd (hnd_ref info) (hwf_arms info _ h' ((hmid_mem info arm h' hm_cs).2 hsc) hnex)
          · intro info arm' h' hm' hnex
            rw [hdx2]; rw [halts2] at hm'
            obtain ⟨arm, hm_cs, hrel⟩ := hlookup info arm' h' hm'
            rcases hrel with ⟨hsc, hdec, rfl⟩ | ⟨hsc, harm⟩
            · exact .weaken (nonrefDropsTo_drops (hnd_ref info))
                (hwf_arms info _ h' ((hmid_mem info arm h' hm_cs).1 hsc) hnex) (.refl _)
                (harms info _ h' ((hmid_mem info arm h' hm_cs).1 hsc) hnex)
            · have hwf_arm_in := hwf_arms info _ h' ((hmid_mem info arm h' hm_cs).2 hsc) hnex
              have hwf_arm := hwf_of_nd (hnd_ref info) hwf_arm_in
              have harm_t := RcTypedTok.weaken (nonrefDropsTo_drops (hnd_ref info)) hwf_arm_in (.refl _)
                (harms info _ h' ((hmid_mem info arm h' hm_cs).2 hsc) hnex)
              have hrt : info.isRef = true := by simp only [CtorInfo.isScalar, Bool.not_eq_false'] at hsc; exact hsc
              have hmode_ref : ∀ w iw, (Γ_out.refine x info) w = some iw →
                  ∃ iw0, Γ_out w = some iw0 ∧ iw.mode = iw0.mode ∧ iw.ty = iw0.ty := by
                intro w iw hw
                by_cases e : w = x
                · subst e; unfold RcCtx.refine at hw
                  cases hx0 : Γ_out w with
                  | none => simp [hx0] at hw
                  | some ix0 =>
                    rcases ix0 with ⟨mx0, tyx0, cx0⟩
                    cases mx0 with
                    | nonref =>
                      simp only [hx0, Option.some.injEq] at hw; subst hw
                      exact ⟨_, rfl, rfl, rfl⟩
                    | _ =>
                      simp only [hx0, RcCtx.set, ↓reduceIte, Option.some.injEq] at hw; subst hw
                      exact ⟨_, rfl, by simp [hrt], rfl⟩
                · rw [refine_apply_ne e] at hw; exact ⟨iw, hw, rfl, rfl⟩
              have hchain_arm : ChainIn (Γ_out.refine x info) X_ x [x] :=
                ⟨List.mem_cons_self, hchain.noTok,
                  fun q j hf => by
                    obtain ⟨hqS, hqnr, hqps⟩ := hchain.p_fld q j hf
                    exact ⟨hqS, fun iq hiq => by obtain ⟨iq0, hq0, hm0, -⟩ := hmode_ref q iq hiq; rw [hm0]; exact hqnr iq0 hq0,
                      fun ip n e ps hip him => by obtain ⟨ip0, hp0, hm0, -⟩ := hmode_ref x ip hip; exact hqps ip0 n e ps hp0 (hm0 ▸ him)⟩,
                  fun ip n e ps hip him => by obtain ⟨ip0, hp0, hm0, -⟩ := hmode_ref x ip hip; exact hchain.p_back ip0 n e ps hp0 (hm0 ▸ him),
                  fun z _ _ hz hzp _ => absurd (List.mem_singleton.1 hz) hzp,
                  fun z _ _ _ _ hz hzp _ _ => absurd (List.mem_singleton.1 hz) hzp,
                  hchain.out_fld,
                  fun w iw nw ew ps hw hiw him => by obtain ⟨iw0, hw0, hm0, -⟩ := hmode_ref w iw hiw; exact hchain.out_back w iw0 nw ew ps hw hw0 (hm0 ▸ him),
                  fun z _ _ _ hz _ _ => by simp only [List.mem_singleton] at hz; subst hz; exact .self⟩
              have hnu_arm : NotUpgradeable (Γ_out.refine x info) x false := fun ip hip hmn => by
                obtain ⟨ip0, hp0, hm0, hty0⟩ := hmode_ref x ip hip
                rw [hty0]; exact hnu ip0 hp0 (hm0 ▸ hmn)
              have hsub_arm : ∀ z, z ∈ Code.binders arm → z ∈ Code.binders (.cases cs) := fun z hz =>
                (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz
              exact borrowDiscrProject_rcTypedTok harm hwf_arm (disj_of_refine hdisj)
                (hnib_cs.of_refine.mono hsub_arm) (hyg_alt hhyg_cs hm_cs)
                hchain_arm (allInnerZero_single _ x) hnu_arm List.mem_cons_self (by simp [hrootx])
                (fun i0 hr => by rw [refine_apply_ne hrootx] at hr; exact hroot_nn i0 hr)
                (fun ip e hip => by obtain ⟨ip0, hp0, hm0, -⟩ := hmode_ref x ip hip; rw [hm0]; exact hx_n0n ip0 e hp0)
                (fun z hz hm => by simp only [List.mem_singleton] at hz; subst hz; exact hxnb_cs (hsub_arm z hm))
                harm_t
          · intro arm' hm'; rw [halts2] at hm'; exact absurd hm' (hno_def' arm')
        · -- `Γ_out x = some ⟨.nonref, tyx, cx⟩`: since `NotUpgradeable Γ_out x false`, `tyx.isPossibleRef = false`, so `ix.mode = .nonref` and all heap arms are excluded!
          have hpr_f : tyx.isPossibleRef = false := by
            rcases hnu _ hx_nr rfl with h | h; cases h; exact h
          rw [hx] at hdp_x; obtain ⟨htyx, hctx, hmdx⟩ := hdp_x
          have hix_nr : ix.mode = .nonref := by
            rcases ix with ⟨mix, _, _⟩
            cases mix with
            | nonref => rfl
            | persistent => rw [hpr_f] at hmdx; cases hmdx
            | obj _ _ _ => rw [hpr_f] at hmdx; exact False.elim (Bool.false_ne_true hmdx.1)
            | token => exact hmdx.elim
          have hnex_in : ∀ info, ¬ (⟨.nonref, tyx, cx⟩ : VarInfo).Excludes info → ¬ ix.Excludes info := by
            intro info hnex hex
            rcases hex with ⟨-, hrf⟩ | ⟨c, hc_eq, hne⟩
            · exact hnex (.inl ⟨rfl, hrf⟩)
            · rcases hctx with hn | heq
              · rw [hn] at hc_eq; cases hc_eq
              · exact hnex (.inr ⟨c, heq ▸ hc_eq, hne⟩)
          have href_out_eq : ∀ info, Γ_out.refine x info = Γ_out := fun info => by
            simp [RcCtx.refine, hx_nr]
          have href_in_eq : ∀ info, Γ_.refine x info = Γ_ := fun info => by
            simp [RcCtx.refine, hx, hix_nr]
          refine .cases (hdx2.symm ▸ hx_nr) (by simp [VarInfo.IsLive]) (by simpa [htyx] using hig) ?_ ?_ ?_
          · intro info arm' h' hm' hnex
            rw [hdx2, href_out_eq]; exact hwf
          · intro info arm' h' hm' hnex
            rw [hdx2, href_out_eq]; rw [halts2] at hm'
            obtain ⟨arm, hm_cs, hrel⟩ := hlookup info arm' h' hm'
            rcases hrel with ⟨hsc, hdec, rfl⟩ | ⟨hsc, -⟩
            · have hnex' := hnex_in info hnex
              have hwf_arm := hwf_arms info _ h' ((hmid_mem info arm h' hm_cs).1 hsc) hnex'
              have harm_t := harms info _ h' ((hmid_mem info arm h' hm_cs).1 hsc) hnex'
              rw [href_in_eq] at hwf_arm harm_t
              exact .weaken (nonrefDropsTo_drops hnd) hwf_arm (.refl _) harm_t
            · have hrt : info.isRef = true := by simp only [CtorInfo.isScalar, Bool.not_eq_false'] at hsc; exact hsc
              exact False.elim (hnex (.inl ⟨rfl, hrt⟩))
          · intro arm' hm'; rw [halts2] at hm'; exact absurd hm' (hno_def' arm')
      | _ => cases hc
    exact hsplit_aux hwf hdisj hnib_cs hchain hnu hroot_nn hx_n0n hnf (nonrefDropsTo_refl Γ) h2'

private theorem borrowDiscrStep_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok}
    {Γ : RcCtx} {X : TokCtx} {d : LetDecl .impure} {k k' : Code .impure}
    (hwf : Γ.WF) (hdisj : Disj Γ X) (hnib : NotInBinders Γ X (.let d k))
    (hhyg : Code.Hygienic (.let d k)) (hstep : BorrowDiscrStep d k k')
    (hk : RcTypedTok S retTy rl? J Γ X (.let d k)) :
    RcTypedTok S retTy rl? J Γ X (.let d k') := by
  cases hstep with
  | @mk root i _ _ h1 hv hbefore =>
    generalize hc : Code.let d k = code at hk
    induction hk with
    | weaken hd hwf₂ hX _ ih =>
      exact .weaken hd hwf₂ hX (ih hwf₂ (disj_of_drops hdisj hd hX) (hnib.of_drops hd hX) hc)
    | weakenJ hJ _ ih => exact .weakenJ hJ (ih hwf hdisj hnib hc)
    | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
      refine .convert htok hfl hgarb hgn hpr (ih (wf_set_convert hwf hgn) (fun z hz => ?_) (hnib.of_convert htok) hc)
      by_cases e : z = t
      · subst e; simp [TokCtx.setTok]
      · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz)
    | leak hcons hwf₂ _ ih =>
      exact .leak hcons hwf₂ (ih hwf₂ (disj_of_consumeArg hdisj hcons) (hnib.of_consumeArg hcons) hc)
    | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
      refine .cover htok hfl hfld harg hcons hwf₂
        (ih hwf₂ (fun w hw => ?_) ((hnib.of_consumeArg hcons).of_cover_X htok) hc)
      have h0 := disj_of_consumeArg hdisj hcons w hw
      have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
      simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using h0
    | reback hfld hzq hz hzm hq hqm hig _ ih =>
      exact .reback hfld hzq hz hzm hq hqm hig
        (ih (wf_set_reback hwf hz hzq hq hqm hig) (disj_of_set_some hdisj (hdisj _ (by simp [hz])))
          (hnib.of_set_same_dom (by simp [hz])) hc)
    | deadEnd hde => cases hc; exact .deadEnd hde
    | isShared hv' => cases hc; rw [hv] at hv'; cases hv'
    | isSharedCases _ hv' => cases hc; rw [hv] at hv'; cases hv'
    | @tokOproj _ Γ_ X_ _ _ t ti j h1' hv' hfrΓ hfrX htok hfl hng hty hk' _ =>
      cases hc; rw [hv] at hv'; cases hv'
      have hfr := fresh_of_notInBinders_let hnib
      obtain ⟨hchain', hd_n0n, hnu', hc0', hnf', hnp'⟩ :=
        chainIn_single_tokOproj hv hwf hdisj hfrΓ hfrX htok hty hfr.2.2.1 hfr.2.2.2
      have hne_dt : d.fvarId ≠ root := fun e => by subst e; rw [hfrX] at htok; cases htok
      have hgt : Γ_ root = none := by
        cases h : Γ_ root with
        | none => rfl
        | some _ => have := hdisj root (by simp [h]); rw [htok] at this; cases this
      have hdisj' : Disj (Γ_.bind d.fvarId d.type (.obj 1 false none))
          ((X_.bindLet d.fvarId d.value).setTok root (some { ti with garbage := i :: ti.garbage })) := by
        intro z hz; simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases ed : z = d.fvarId
        · subst ed; simp [hne_dt, hfrX]
        · have hz0 : (Γ_ z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
          have hzt : z ≠ root := fun e => by subst e; rw [hgt] at hz0; cases hz0
          simp [hzt, hdisj z hz0]
      have hdn : d.fvarId ∉ Code.binders k := by
        have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
      exact .tokOproj hv hfrΓ hfrX htok hfl hng hty
        (borrowDiscrBefore_rcTypedTok hbefore (wf_bind_obj_none hwf hfrΓ) hdisj'
          (hnib.of_tokOproj hhyg hv htok) hhyg.let_cont hchain' (Ne.symm hne_dt)
          (fun hm => (hnib.2.1 root ti htok).1 (List.mem_cons_of_mem _ hm))
          (fun i0 hr => by simp [RcCtx.bind, RcCtx.set, Ne.symm hne_dt, hgt] at hr)
          hd_n0n hnf' hnp' hc0' hnu' hdn hk')
    | @let_ _ Γ_ X_ _ _ Γ₁ Γ₂ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
      cases hc
      have hfr := fresh_of_notInBinders_let hnib
      have hlet' := hlet
      rw [hv] at hlet; cases hlet with
      | @oproj _ _ _ jr _ hroot hroot_r =>
        obtain ⟨hdt_c, hnru_c, hwf_c, hnd_c⟩ := cleanCtx_spec hdt hwf₂
        obtain ⟨hchain', hd_n0n, hnu', hc0', hnf', hnp'⟩ :=
          chainIn_single_let_oproj hv hwf hfrΓ hfrX hfr.2.2.1 hfr.2.2.2 ⟨_, hroot, hroot_r⟩ hdt_c hnru_c
        have hne_dr : d.fvarId ≠ root := fun e => by subst e; rw [hfrΓ] at hroot; cases hroot
        have hdisj_c : Disj _ (X_.bindLet d.fvarId d.value) := disj_of_drops (fun z hz => by
          simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
          by_cases e : z = d.fvarId
          · subst e; exact hfrX
          · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, e] using hz)) hdt_c (.refl _)
        have hroot_nn' : ∀ i0, (cleanCtx (Γ_.bind d.fvarId d.type (.obj 0 false (some [root]))) Γ₂) root = some i0 → i0.mode ≠ .nonref :=
          not_nonref_of_drops hdt_c fun i0 hr => by
            simp only [RcCtx.bind, RcCtx.set, Ne.symm hne_dr, ↓reduceIte, hroot, Option.some.injEq] at hr
            subst hr; rcases jr with ⟨mr, _, _⟩; cases mr with | nonref => exact False.elim hroot_r | _ => intro h; cases h
        have hdn : d.fvarId ∉ Code.binders k := by
          have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
        exact .let_ hfrΓ hfrX hlet' hdt_c hwf_c
          (borrowDiscrBefore_rcTypedTok hbefore hwf_c hdisj_c
            ((hnib.of_letTyped hhyg hlet').of_drops hdt_c (.refl _)) hhyg.let_cont
            hchain' (Ne.symm hne_dr)
            (fun hm => hnib.1 root (by simp [hroot]) (List.mem_cons_of_mem _ hm))
            hroot_nn' hd_n0n hnf' hnp' hc0' hnu' hdn (.weaken (nonrefDropsTo_drops hnd_c) hwf₂ (.refl _) hk'))
    | _ => cases hc

/-! ## Whole-code and whole-declaration `RcTypedTok` preservation -/

private theorem sizeOf_alt_lt_cases {cs : Cases .impure} {a : Alt .impure}
    (ha : a ∈ cs.alts.toList) : sizeOf a.getCode < sizeOf (Code.cases cs) := by
  rcases cs with ⟨tn, rt, discr, alts⟩
  have h1 : sizeOf a < sizeOf alts := by
    have hm : a ∈ alts.toList := ha
    have hlt := List.sizeOf_lt_of_mem hm
    have : sizeOf alts = 1 + sizeOf alts.toList := by cases alts; simp
    omega
  have h2 : sizeOf a.getCode < sizeOf a := by cases a <;> simp [Alt.getCode] <;> omega
  simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec]
  omega

private theorem borrowProj_cases_alts (cs : Cases .impure) :
    Code.borrowProj (.cases cs) =
      .cases (cs.updateAlts (cs.alts.map fun a => a.updateCode (Code.borrowProj a.getCode))) := by
  simp only [Code.borrowProj]
  congr 1; congr 1
  apply Array.ext_iff.2
  simp

private theorem borrowDiscr_cases_alts (cs : Cases .impure) :
    Code.borrowDiscr (.cases cs) =
      .cases (cs.updateAlts (cs.alts.map fun a => a.updateCode (Code.borrowDiscr a.getCode))) := by
  simp only [Code.borrowDiscr]
  congr 1; congr 1
  apply Array.ext_iff.2
  simp

private theorem jfilter_eq_of_jrni {J : RcJCtxTok} (hJ : JRefNotIgnored J) : JFilter J = J := by
  funext j; simp only [JFilter]
  cases h : J j with
  | none => rfl
  | some ji => simp [hJ j ji h]

private theorem cases_alt_map_lookup {cs : Cases .impure} {f : Code .impure → Code .impure} :
    (∀ info k' h', Alt.ctorAlt info k' h' ∈ (cs.updateAlts (cs.alts.map fun a => a.updateCode (f a.getCode))).alts.toList →
      ∃ arm, Alt.ctorAlt info arm h' ∈ cs.alts.toList ∧ k' = f arm) ∧
    (∀ k', Alt.default k' ∈ (cs.updateAlts (cs.alts.map fun a => a.updateCode (f a.getCode))).alts.toList →
      ∃ arm, Alt.default arm ∈ cs.alts.toList ∧ k' = f arm) := by
  refine ⟨fun info k' h' hm => ?_, fun k' hm => ?_⟩
  · rcases cs with ⟨_, _, _, alts⟩
    have hm' : Alt.ctorAlt info k' h' ∈ (alts.map fun a => a.updateCode (f a.getCode)).toList := hm
    rw [Array.toList_map, List.mem_map] at hm'
    obtain ⟨a, ha, he⟩ := hm'
    cases a with
    | ctorAlt info0 arm h0 =>
      simp only [Alt.updateCode, Alt.getCode, Alt.ctorAlt.injEq] at he
      obtain ⟨rfl, rfl⟩ := he; exact ⟨arm, ha, rfl⟩
    | default _ => simp [Alt.updateCode] at he
    | alt _ _ _ h0 => nomatch h0
  · rcases cs with ⟨_, _, _, alts⟩
    have hm' : Alt.default k' ∈ (alts.map fun a => a.updateCode (f a.getCode)).toList := hm
    rw [Array.toList_map, List.mem_map] at hm'
    obtain ⟨a, ha, he⟩ := hm'
    cases a with
    | default arm =>
      simp only [Alt.updateCode, Alt.getCode, Alt.default.injEq] at he
      exact ⟨arm, ha, he.symm⟩
    | ctorAlt _ _ _ => simp [Alt.updateCode] at he
    | alt _ _ _ h0 => nomatch h0

private theorem notInBinders_isShared_transfer {Γ : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {cs : Cases .impure} {x : FVarId} {h1} {i : VarInfo}
    {ts : List (FVarId × Nat)} {a : Alt .impure}
    (hnib : NotInBinders Γ X (.let decl (.cases cs)))
    (hhyg : Code.Hygienic (.let decl (.cases cs)))
    (hv : decl.value = .isShared x h1) (hx : Γ x = some i) (ha : a ∈ cs.alts.toList) :
    NotInBinders ((RcCtx.transfer Γ x ts).bind decl.fvarId decl.type .nonref)
      (((X.bindLet decl.fvarId decl.value).setTok x (some ⟨i.ty, none, ts.map (·.2)⟩)).setBool
        decl.fvarId (some false)) a.getCode := by
  have hdn : decl.fvarId ∉ Code.binders a.getCode := fun hm => by
    have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this
    exact this.1 ((Code.binders_sublist_of_mem (Array.mem_toList_iff.1 ha)).subset hm)
  have hsub : ∀ z, z ∈ Code.binders a.getCode → z ∈ Code.binders (.let decl (.cases cs)) := fun z hz =>
    List.mem_cons_of_mem _ ((Code.binders_sublist_of_mem (Array.mem_toList_iff.1 ha)).subset hz)
  refine ⟨fun z hz => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
  · by_cases ed : z = decl.fvarId
    · subst ed; exact hdn
    · have hz1 : (RcCtx.transfer Γ x ts z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
      have hz0 : (Γ z).isSome := by
        simp only [RcCtx.transfer] at hz1
        split at hz1
        · cases hz1
        · cases h0 : Γ z with
          | none => rw [h0] at hz1; cases hz1
          | some _ => rfl
      exact fun hm => hnib.1 z hz0 (hsub z hm)
  · simp only [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setFld] at ht
    by_cases ex : t = x
    · subst ex; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
      exact ⟨fun hm => hnib.1 t (by simp [hx]) (hsub t hm), fun _ hf => by cases hf⟩
    · simp only [ex, ↓reduceIte] at ht
      exact ⟨fun hm => (hnib.2.1 t ti ht).1 (hsub t hm), fun f hf hm => (hnib.2.1 t ti ht).2 f hf (hsub f hm)⟩
  · simp only [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setFld, hv] at hf
    split at hf
    · cases hf
    · exact ⟨fun hm => (hnib.2.2 y q j hf).1 (hsub y hm), fun hm => (hnib.2.2 y q j hf).2 (hsub q hm)⟩

private theorem notInBinders_isShared_arm {Γ : RcCtx} {X : TokCtx}
    {decl : LetDecl .impure} {cs : Cases .impure} {x : FVarId} {h1} {a : Alt .impure}
    (hnib : NotInBinders Γ X (.let decl (.cases cs)))
    (hhyg : Code.Hygienic (.let decl (.cases cs)))
    (hv : decl.value = .isShared x h1) (ha : a ∈ cs.alts.toList) :
    NotInBinders (Γ.bind decl.fvarId decl.type .nonref)
      (X.bindLet decl.fvarId decl.value) a.getCode := by
  have hdn : decl.fvarId ∉ Code.binders a.getCode := fun hm => by
    have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this
    exact this.1 ((Code.binders_sublist_of_mem (Array.mem_toList_iff.1 ha)).subset hm)
  have hsub : ∀ z, z ∈ Code.binders a.getCode → z ∈ Code.binders (.let decl (.cases cs)) := fun z hz =>
    List.mem_cons_of_mem _ ((Code.binders_sublist_of_mem (Array.mem_toList_iff.1 ha)).subset hz)
  refine ⟨fun z hz => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
  · by_cases ed : z = decl.fvarId
    · subst ed; exact hdn
    · exact fun hm => hnib.1 z (by simpa [RcCtx.bind, RcCtx.set, ed] using hz) (hsub z hm)
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at ht
    exact ⟨fun hm => (hnib.2.1 t ti ht).1 (hsub t hm), fun f hf hm => (hnib.2.1 t ti ht).2 f hf (hsub f hm)⟩
  · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hv] at hf
    split at hf
    · cases hf
    · exact ⟨fun hm => (hnib.2.2 y q j hf).1 (hsub y hm), fun hm => (hnib.2.2 y q j hf).2 (hsub q hm)⟩

private theorem disj_of_letTyped {S : Sigs} {Γ Γ' : RcCtx} {X : TokCtx}
    {x : FVarId} {ty : Expr} {v : LetValue .impure}
    (hdisj : Disj Γ X) (hfrX : X.toks x = none) (hlet : LetTyped S Γ x ty v Γ') :
    Disj Γ' (X.bindLet x v) := by
  have hconsArgs : ∀ {as : List (Arg .impure)} {Γ₀ Γ₁ : RcCtx},
      Γ₀.consumeArgs as = some Γ₁ → ∀ y, Γ₀ y = none → Γ₁ y = none := by
    intro as; induction as with
    | nil => intro _ _ hc y hy; cases hc; exact hy
    | cons a as ih =>
      intro _ _ hc y hy
      simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
      obtain ⟨Γm, h1, h2⟩ := hc; exact ih h2 y ((consumeArg_weak h1).dom hy)
  have hconsArgsW : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ₀ Γ₁ : RcCtx},
      Γ₀.consumeArgsWith ps as = some Γ₁ → ∀ y, Γ₀ y = none → Γ₁ y = none := by
    intro ps; induction ps with
    | nil => intro as _ _ hc y hy; cases as <;> (cases hc; exact hy)
    | cons p ps ih =>
      intro as _ _ hc y hy; cases as with
      | nil => cases hc; exact hy
      | cons a as =>
        simp only [RcCtx.consumeArgsWith] at hc; split at hc
        · simp only [Option.bind_eq_bind, Option.bind_some] at hc; exact ih hc y hy
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
          obtain ⟨Γm, h1, h2⟩ := hc; exact ih h2 y ((consumeArg_weak h1).dom hy)
  have hunexcl : ∀ {Γ₀ : RcCtx} {y}, Γ₀ y = none → Γ₀.unexcl y = none := fun hy => by
    simp [RcCtx.unexcl, hy]
  intro z hz
  simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
  by_cases e : z = x
  · subst e; exact hfrX
  · apply hdisj z
    cases h0 : Γ z with
    | some _ => rfl
    | none =>
      cases hlet with
      | lit _ | erased _ | unbox _ _ _ _ | uproj _ _ _ | sproj _ _ _ | oproj _ _ _ | box _ _ _ _ _ =>
        simp [RcCtx.bind, RcCtx.set, e, h0] at hz
      | const _ _ _ =>
        have := hunexcl h0; simp [RcCtx.bind, RcCtx.set, e, this] at hz
      | ctor _ _ _ _ hc | pap _ _ _ hc =>
        have := hconsArgs hc z h0; simp [RcCtx.bind, RcCtx.set, e, this] at hz
      | fap _ _ _ _ _ _ _ _ hc _ _ | fapDerived _ _ _ _ _ _ _ _ hc _ _ _ _ =>
        have := hunexcl (hconsArgsW hc z h0); simp [RcCtx.bind, RcCtx.set, e, this] at hz
      | ap _ _ _ hc1 hc2 _ =>
        have := hunexcl (hconsArgs hc2 z ((consumeN_weak hc1).dom h0)); simp [RcCtx.bind, RcCtx.set, e, this] at hz
      | reset _ _ _ hc =>
        have := (consumeN_weak hc).dom h0; simp [RcCtx.bind, RcCtx.set, e, this] at hz
      | @reuse y_ _ _ _ _ _ _ _ _ _ _ _ _ _ hc =>
        have h1 : (Γ.set y_ none) z = none := by by_cases e2 : z = y_ <;> simp [RcCtx.set, e2, h0]
        have := hconsArgs hc z h1; simp [RcCtx.bind, RcCtx.set, e, this] at hz

private theorem code_borrowProj_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} :
    ∀ (sz : Nat) {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx} {c : Code .impure},
      sizeOf c ≤ sz →
      Γ.WF → RefNotIgnored Γ → JRefNotIgnored J → Disj Γ X →
      NotInBinders Γ X c → Code.Hygienic c →
      RcTypedTok S retTy rl? J Γ X c →
      RcTypedTok S retTy rl? J Γ X (Code.borrowProj c)
  | 0, _, _, _, c, hsz, _, _, _, _, _, _, _ => by cases c <;> simp at hsz
  | sz + 1, J, Γ, X, c, hsz, hwf, hrni, hJ, hdisj, hnib, hhyg, hk => by
    by_cases hlet_c : ∃ decl k, c = .let decl k
    · obtain ⟨decl, k, rfl⟩ := hlet_c
      have hbp_eq : Code.borrowProj (.let decl k) =
          .let decl (Code.borrowProj ((borrowProjectionChain? decl k).getD k)) := by
        simp only [Code.borrowProj]
      rw [hbp_eq]
      obtain ⟨k', hk'_eq⟩ : ∃ k', k' = (borrowProjectionChain? decl k).getD k := ⟨_, rfl⟩
      rw [← hk'_eq]
      have hk'_sz : sizeOf k' ≤ sz := by
        rw [hk'_eq]
        have h1 : sizeOf ((borrowProjectionChain? decl k).getD k) ≤ sizeOf k := borrowProjectionChain?_sizeOf
        have h2 : sizeOf k < sizeOf (Code.let decl k) := by simp; omega
        omega
      have hstep_res : RcTypedTok S retTy rl? J Γ X (.let decl k') ∧
          NotInBinders Γ X (.let decl k') ∧ Code.Hygienic (.let decl k') := by
        cases hbp : borrowProjectionChain? decl k with
        | none =>
          have : k' = k := by simp [hk'_eq, hbp]
          rw [this]; exact ⟨hk, hnib, hhyg⟩
        | some out =>
          have hkeq : k' = out := by simp [hk'_eq, hbp]
          rw [hkeq]
          have hstep := borrowProjectionChain?_spec hbp
          have hhyg' : Code.Hygienic (.let decl out) :=
            hhyg.cont (by simp [Code.binders, hstep.binders])
              (fun x hx => by
                simp only [Code.fv] at hx ⊢
                exact hx.elim .inl fun ⟨hne, h⟩ => .inr ⟨hne, hstep.fv x h⟩)
              (fun x hx => hstep.jfv x hx)
          exact ⟨borrowProjStep_rcTypedTok hwf hdisj hnib hhyg hstep hk,
            hnib.mono fun z hz => by simpa [Code.binders, hstep.binders] using hz, hhyg'⟩
      obtain ⟨hk1, hnib1, hhyg1⟩ := hstep_res
      clear hk hnib hhyg hsz hk'_eq
      -- Now map `k'` to `Code.borrowProj k'` under `.let decl k'`!
      generalize hc : Code.let decl k' = code at hk1
      induction hk1 with
      | weaken hd hwf₂ hX _ ih =>
        exact .weaken hd hwf₂ hX (ih hwf₂ (rni_of_drops hrni hd) hJ (disj_of_drops hdisj hd hX) (hnib1.of_drops hd hX) hc)
      | weakenJ hJ' _ ih =>
        exact .weakenJ hJ' (ih hwf hrni (fun j ji hj => hJ j ji (hJ' j ji hj)) hdisj hnib1 hc)
      | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
        refine .convert htok hfl hgarb hgn hpr
          (ih (wf_set_convert hwf hgn) (rni_of_set_some hrni fun _ => not_ignored_of_possibleRef hpr) hJ
            (fun z hz => by
              by_cases e : z = t
              · subst e; simp [TokCtx.setTok]
              · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz))
            (hnib1.of_convert htok) hc)
      | leak hcons hwf₂ _ ih =>
        exact .leak hcons hwf₂ (ih hwf₂ (rni_of_consumeArg hrni hcons) hJ (disj_of_consumeArg hdisj hcons) (hnib1.of_consumeArg hcons) hc)
      | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
        refine .cover htok hfl hfld harg hcons hwf₂
          (ih hwf₂ (rni_of_consumeArg hrni hcons) hJ (fun w hw => by
            have h0 := disj_of_consumeArg hdisj hcons w hw
            have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
            simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt, ↓reduceIte]; exact h0)
            ((hnib1.of_consumeArg hcons).of_cover_X htok) hc)
      | @reback _ _ _ z _ _ iz _ _ _ _ _ _ _ hfld hzq hz hzm hq hqm hig _ ih =>
        exact .reback hfld hzq hz hzm hq hqm hig
          (ih (wf_set_reback hwf hz hzq hq hqm hig)
            (rni_of_set_some hrni fun _ => hrni z iz hz (by rw [VarInfo.IsRef, hzm]; trivial)) hJ
            (disj_of_set_some hdisj (hdisj z (by simp [hz])))
            (hnib1.of_set_same_dom (by simp [hz])) hc)
      | deadEnd hde => cases hc; exact .deadEnd hde
      | let_ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
        cases hc
        exact .let_ hfrΓ hfrX hlet hdt hwf₂
          (code_borrowProj_rcTypedTok sz hk'_sz hwf₂ (rni_of_drops (rni_of_letTyped hrni hlet) hdt) hJ
            (disj_of_drops (disj_of_letTyped hdisj hfrX hlet) hdt (.refl _))
            ((hnib1.of_letTyped hhyg1 hlet).of_drops hdt (.refl _)) hhyg1.let_cont hk')
      | isShared hv hfrΓ hfrX hsc hx href hig hk' _ =>
        cases hc
        exact .isShared hv hfrΓ hfrX hsc hx href hig
          (code_borrowProj_rcTypedTok sz hk'_sz (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ
            (fun z hz => by
              simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
              by_cases e : z = decl.fvarId
              · subst e; exact hfrX
              · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, e] using hz))
            (by
              have hdn : decl.fvarId ∉ Code.binders k' := by
                have := hhyg1.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
              refine ⟨fun z hz => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
              · by_cases e : z = decl.fvarId
                · subst e; exact hdn
                · exact fun hm => hnib1.1 z (by simpa [RcCtx.bind, RcCtx.set, e] using hz) (List.mem_cons_of_mem _ hm)
              · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at ht
                exact ⟨fun hm => (hnib1.2.1 t ti ht).1 (List.mem_cons_of_mem _ hm),
                  fun f hf hm => (hnib1.2.1 t ti ht).2 f hf (List.mem_cons_of_mem _ hm)⟩
              · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hv] at hf
                split at hf
                · cases hf
                · exact ⟨fun hm => (hnib1.2.2 y q j hf).1 (List.mem_cons_of_mem _ hm),
                    fun hm => (hnib1.2.2 y q j hf).2 (List.mem_cons_of_mem _ hm)⟩)
            hhyg1.let_cont hk')
      | @isSharedCases _ Γ_ X_ _ cs x h1 ix n e b ts hv hdiscr hfrΓ hfrX hsc hx hxm hpos hig hpr hts h0 h1_ hd_ _ _ _ =>
        cases hc
        rw [borrowProj_cases_alts]
        obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowProj)
        have hdisj_t : Disj ((RcCtx.transfer Γ_ x ts).bind decl.fvarId decl.type .nonref)
            (((X_.bindLet decl.fvarId decl.value).setTok x (some ⟨ix.ty, none, ts.map (·.2)⟩)).setBool decl.fvarId (some false)) := by
          intro z hz
          simp only [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setFld]
          have hne_dx : decl.fvarId ≠ x := fun e => by subst e; rw [hfrΓ] at hx; cases hx
          by_cases ed : z = decl.fvarId
          · subst ed; simp [hne_dx, hfrX]
          · have hz1 : (RcCtx.transfer Γ_ x ts z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
            have hzx : z ≠ x := fun e => by subst e; simp [RcCtx.transfer] at hz1
            simp only [hzx, ↓reduceIte]
            exact hdisj z (by
              simp only [RcCtx.transfer, hzx, ↓reduceIte] at hz1
              cases h0' : Γ_ z with | none => rw [h0'] at hz1; cases hz1 | some _ => rfl)
        have hdisj_b : Disj (Γ_.bind decl.fvarId decl.type .nonref) (X_.bindLet decl.fvarId decl.value) := by
          intro z hz; simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
          by_cases ed : z = decl.fvarId
          · subst ed; exact hfrX
          · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, ed] using hz)
        have hfr_t : RcCtx.transfer Γ_ x ts decl.fvarId = none := by
          have hne_dx : decl.fvarId ≠ x := fun e => by subst e; rw [hfrΓ] at hx; cases hx
          simp [RcCtx.transfer, hne_dx, hfrΓ]
        refine .isSharedCases ts hv (by rcases cs with ⟨_, _, _, _⟩; exact hdiscr) hfrΓ hfrX hsc hx hxm hpos hig hpr hts ?_ ?_ ?_
        · intro info arm' h' hm' hc0 hn1 hb0
          obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a (wf_bind_nonref (wf_transfer hwf (hts hn1 hb0).2.2.2) hfr_t)
            (rni_of_bind (rni_of_transfer hrni)) hJ hdisj_t
            (notInBinders_isShared_transfer hnib1 hhyg1 hv hx hm_cs)
            (hyg_alt hhyg1.let_cont hm_cs) (h0 info arm h' hm_cs hc0 hn1 hb0)
        · intro info arm' h' hm' hc0
          obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ hdisj_b
            (notInBinders_isShared_arm hnib1 hhyg1 hv hm_cs)
            (hyg_alt hhyg1.let_cont hm_cs) (h1_ info arm h' hm_cs hc0)
        · intro arm' hm'
          obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ hdisj_b
            (notInBinders_isShared_arm hnib1 hhyg1 hv hm_cs)
            (hyg_alt hhyg1.let_cont hm_cs) (hd_ arm hm_cs)
      | @tokOproj _ Γ_ X_ _ _ t ti j h1' hv hfrΓ hfrX htok hfl hng hty hk' _ =>
        cases hc
        have hne_dt : decl.fvarId ≠ t := fun e => by subst e; rw [hfrX] at htok; cases htok
        have hgt : Γ_ t = none := by
          cases h : Γ_ t with
          | none => rfl
          | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
        have hdisj' : Disj (Γ_.bind decl.fvarId decl.type (.obj 1 false none))
            ((X_.bindLet decl.fvarId decl.value).setTok t (some { ti with garbage := j :: ti.garbage })) := by
          intro z hz; simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
          by_cases ed : z = decl.fvarId
          · subst ed; simp [hne_dt, hfrX]
          · have hz0 : (Γ_ z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
            have hzt : z ≠ t := fun e => by subst e; rw [hgt] at hz0; cases hz0
            simp [hzt, hdisj z hz0]
        exact .tokOproj hv hfrΓ hfrX htok hfl hng hty
          (code_borrowProj_rcTypedTok sz hk'_sz (wf_bind_obj_none hwf hfrΓ) (rni_of_bind hrni) hJ hdisj'
            (hnib1.of_tokOproj hhyg1 hv htok) hhyg1.let_cont hk')
      | _ => cases hc
    · induction hk with
      | weaken hd hwf₂ hX _ ih =>
        exact .weaken hd hwf₂ hX (ih hsz hwf₂ (rni_of_drops hrni hd) hJ (disj_of_drops hdisj hd hX) (hnib.of_drops hd hX) hhyg hlet_c)
      | weakenJ hJ' _ ih =>
        exact .weakenJ hJ' (ih hsz hwf hrni (fun j ji hj => hJ j ji (hJ' j ji hj)) hdisj hnib hhyg hlet_c)
      | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
        refine .convert htok hfl hgarb hgn hpr
          (ih hsz (wf_set_convert hwf hgn) (rni_of_set_some hrni fun _ => not_ignored_of_possibleRef hpr) hJ
            (fun z hz => by
              by_cases e : z = t
              · subst e; simp [TokCtx.setTok]
              · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz))
            (hnib.of_convert htok) hhyg hlet_c)
      | leak hcons hwf₂ _ ih =>
        exact .leak hcons hwf₂ (ih hsz hwf₂ (rni_of_consumeArg hrni hcons) hJ (disj_of_consumeArg hdisj hcons) (hnib.of_consumeArg hcons) hhyg hlet_c)
      | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
        refine .cover htok hfl hfld harg hcons hwf₂
          (ih hsz hwf₂ (rni_of_consumeArg hrni hcons) hJ (fun w hw => by
            have h0 := disj_of_consumeArg hdisj hcons w hw
            have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
            simp only [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt, ↓reduceIte]; exact h0)
            ((hnib.of_consumeArg hcons).of_cover_X htok) hhyg hlet_c)
      | @reback _ _ _ z _ _ iz _ _ _ _ _ _ _ hfld hzq hz hzm hq hqm hig _ ih =>
        exact .reback hfld hzq hz hzm hq hqm hig
          (ih hsz (wf_set_reback hwf hz hzq hq hqm hig)
            (rni_of_set_some hrni fun _ => hrni z iz hz (by rw [VarInfo.IsRef, hzm]; trivial)) hJ
            (disj_of_set_some hdisj (hdisj z (by simp [hz])))
            (hnib.of_set_same_dom (by simp [hz])) hhyg hlet_c)
      | let_ _ _ _ _ _ _ _ | deadEnd _ | isShared _ _ _ _ _ _ _ _ _
      | isSharedCases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | tokOproj _ _ _ _ _ _ _ _ _ =>
        exact absurd ⟨_, _, rfl⟩ hlet_c
      | @letValues J_ Γ_ X_ ps f as k hh rl fps Γ₁ Γ₂ hps hnd hrl hpos hty hne hbd hfps hsz' hfit hcons hwf₁ hbl hd hwf₂ hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.letValues.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        exact .letValues hps hnd hrl hpos hty hne hbd hfps hsz' hfit hcons hwf₁ hbl hd hwf₂
          (code_borrowProj_rcTypedTok sz hszk hwf₂
            (rni_of_drops (rni_of_bindParams (rni_of_unexcl (rni_of_consumeArgsWith hrni hcons))) hd)
            hJ (disj_of_drops (disj_of_letValues hdisj hps hcons) hd (.refl _))
            ((hnib.of_letValues hhyg hcons).of_drops hd (.refl _)) hhyg.letValues_cont hk')
      | deadEndLetValues hfps hi hty ha hnp =>
        unfold Code.borrowProj; exact .deadEndLetValues hfps hi hty ha hnp
      | @oset J_ Γ_ X_ x j y k h ti Γ₁ htok hfl harg hcons hwf₁ hJ' hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.oset.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        refine .oset htok hfl harg hcons hwf₁ hJ'
          (code_borrowProj_rcTypedTok sz hszk hwf₁ (rni_of_consumeArg hrni hcons) hJ
            (fun w hw => by
              have h0 := disj_of_consumeArg hdisj hcons w hw
              have hwx : w ≠ x := fun e => by subst e; rw [h0] at htok; cases htok
              simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwx] using h0)
            ((hnib.of_consumeArg hcons).of_cover_X htok)
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @setTag J_ Γ_ X_ x cidx k h ti htok hfl hle hJ' hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.setTag.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        exact .setTag htok hfl hle hJ'
          (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @del J_ Γ_ X_ x k h ti htok hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.del.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        exact .del htok
          (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ
            (fun z hz => by
              by_cases e : z = x
              · subst e; simp [TokCtx.setTok]
              · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z hz)
            hnib.of_setTok_none
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @flagCases J_ Γ_ X_ cs t ti f hdiscr htok hfl h0 h1 hd_ _ _ _ =>
        rw [borrowProj_cases_alts]
        obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowProj)
        have hdisj0 : Disj Γ_ ((X_.setTok t (some { ti with flag := none })).setBool f (some false)) := fun z hz => by
          simp only [TokCtx.setBool, TokCtx.setTok]
          have hzt : z ≠ t := fun e => by rw [e] at hz; have := hdisj t hz; rw [htok] at this; cases this
          simp [hzt, hdisj z hz]
        have hdisj1 : Disj Γ_ ((X_.setTok t none).setBool f (some true)) := fun z hz => by
          simp only [TokCtx.setBool, TokCtx.setTok]
          by_cases e : z = t
          · simp [e]
          · simp [e, hdisj z hz]
        have hnib0 : NotInBinders Γ_ ((X_.setTok t (some { ti with flag := none })).setBool f (some false)) (.cases cs) :=
          ⟨hnib.1, fun u ui hu => by
            simp only [TokCtx.setBool, TokCtx.setTok] at hu
            by_cases e : u = t
            · subst e; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
              exact ⟨(hnib.2.1 u ti htok).1, fun _ hf => by cases hf⟩
            · simp only [e, ↓reduceIte] at hu; exact hnib.2.1 u ui hu,
          hnib.2.2⟩
        refine .flagCases (by rcases cs with ⟨_, _, _, _⟩; exact hdiscr) htok hfl ?_ ?_ ?_
        · intro info arm' h' hm' hc0
          obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a hwf hrni hJ hdisj0
            (hnib0.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
            (hyg_alt hhyg hm_cs) (h0 info arm h' hm_cs hc0)
        · intro info arm' h' hm' hc0
          obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a hwf hrni hJ hdisj1
            (hnib.of_setTok_none.of_setBool.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
            (hyg_alt hhyg hm_cs) (h1 info arm h' hm_cs hc0)
        · intro arm' hm'
          obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a hwf hrni hJ hdisj
            (hnib.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
            (hyg_alt hhyg hm_cs) (hd_ arm hm_cs)
      | @jp J_ Γ_ X_ decl k ji hJn hps hdom htok_iff htok_dom hwf_ji hfr hbody hk' _ _ =>
        have hszb : sizeOf decl.value ≤ sz := by rcases decl with ⟨_, _, _, _, _⟩; simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hsz; simp only [FunDecl.value]; omega
        have hszk : sizeOf k ≤ sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
        have hnib_k : NotInBinders Γ_ X_ k := hnib.mono fun z hz => by
          rw [binders_jp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)
        unfold Code.borrowProj
        by_cases hrni_ji : RefNotIgnored ji.ctx
        · have hJ' : JRefNotIgnored (fun i => if i = decl.fvarId then some ji else J_ i) := fun j ji' hj => by
            by_cases e : j = decl.fvarId
            · subst e; simp only [↓reduceIte, Option.some.injEq] at hj; subst hj; exact hrni_ji
            · simp only [e, ↓reduceIte] at hj; exact hJ j ji' hj
          exact .jp ji hJn hps hdom htok_iff htok_dom hwf_ji hfr
            (code_borrowProj_rcTypedTok sz hszb (wf_bodyCtx_of_rni hwf_ji hrni_ji)
              (rni_bodyCtx_of_rni hwf_ji hrni_ji) hJ (bodyDisj hwf_ji)
              (hnib.of_bodyCtx hhyg hps hdom htok_dom hwf_ji) hhyg.jp_value hbody)
            (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ' hdisj hnib_k hhyg.jp_cont hk')
        · have hk_f := rcTypedTok_jfilter hrni hk'
          have hJeq : JFilter (fun i => if i = decl.fvarId then some ji else J_ i) = J_ := by
            funext j; by_cases e : j = decl.fvarId
            · subst e; simp [JFilter, hrni_ji, hJn]
            · simp [JFilter, e]; cases h0 : J_ j with | none => rfl | some ji0 => simp [hJ j ji0 h0]
          rw [hJeq] at hk_f
          exact .jpDead hJn (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ hdisj hnib_k hhyg.jp_cont hk_f)
      | @jpDead J_ Γ_ X_ decl k hJn hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
        have hnib_k : NotInBinders Γ_ X_ k := hnib.mono fun z hz => by
          rw [binders_jp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)
        unfold Code.borrowProj
        exact .jpDead hJn (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ hdisj hnib_k hhyg.jp_cont hk')
      | jmp hj hk hsz' hfit hcons hbk hdt hX => unfold Code.borrowProj; exact .jmp hj hk hsz' hfit hcons hbk hdt hX
      | jmpReset hj hk hps hc hsc hb hf he hdt => unfold Code.borrowProj; exact .jmpReset hj hk hps hc hsc hb hf he hdt
      | jmpReuse hj hk hps ha ham hfit hdt hX => unfold Code.borrowProj; exact .jmpReuse hj hk hps ha ham hfit hdt hX
      | @cases J_ Γ_ X_ cs ix hx hlive hig hwf_arms harms hdef _ _ =>
        rw [borrowProj_cases_alts]
        obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowProj)
        have hdx : (cs.updateAlts (cs.alts.map fun a => a.updateCode (Code.borrowProj a.getCode))).discr = cs.discr := by
          rcases cs with ⟨_, _, _, _⟩; rfl
        refine .cases (hdx.symm ▸ hx) hlive hig ?_ ?_ ?_
        · intro info arm' h' hm' hnex; rw [hdx]
          obtain ⟨arm, hm_cs, -⟩ := hl_c info arm' h' hm'
          exact hwf_arms info arm h' hm_cs hnex
        · intro info arm' h' hm' hnex; rw [hdx]
          obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a (hwf_arms info arm h' hm_cs hnex) (rni_of_refine hrni) hJ
            (disj_of_refine hdisj)
            (hnib.of_refine.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
            (hyg_alt hhyg hm_cs) (harms info arm h' hm_cs hnex)
        · intro arm' hm'
          obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
          have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
          exact code_borrowProj_rcTypedTok sz hsz_a hwf hrni hJ hdisj
            (hnib.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
            (hyg_alt hhyg hm_cs) (hdef arm hm_cs)
      | ret hx hobj hcons hno => unfold Code.borrowProj; exact .ret hx hobj hcons hno
      | returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno =>
        unfold Code.borrowProj; exact .returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno
      | unreach => unfold Code.borrowProj; exact .unreach
      | @inc J_ Γ_ X_ x n chk pers k h ix m hx hm hpers hchk hobj hn hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.inc.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        refine .inc hx hm hpers hchk hobj hn
          (code_borrowProj_rcTypedTok sz hszk (wf_set_inc hwf hx hm)
            (rni_of_set_some hrni fun href => by
              rcases ix with ⟨mi, ty, ci⟩; cases mi with
              | nonref => obtain ⟨-, -, rfl⟩ := hm; exact False.elim href
              | persistent => exact hrni x ⟨.persistent, ty, ci⟩ hx trivial
              | obj n0 e0 b0 => exact hrni x ⟨.obj n0 e0 b0, ty, ci⟩ hx trivial
              | token => exact hm.elim)
            hJ (disj_of_set_some hdisj (hdisj x (by simp [hx])))
            (hnib.of_set_same_dom (by simp [hx]))
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @dec J_ Γ_ X_ x n dchk dpers dobjs k h ix Γ₁ Γ₂ hx hm hdt hwf₂ hpers hchk hobj hobjs hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.dec.sizeOf_spec] at hsz; omega
        have hrni1 : RefNotIgnored Γ₁ := by
          rcases ix with ⟨mi, _, _⟩; cases mi with
          | token => obtain ⟨-, -, -, rfl⟩ := hm; exact rni_of_set_none hrni
          | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hrni
          | persistent | obj _ _ _ => exact rni_of_consumeN hrni hm
        have hdisj1 : Disj Γ₁ X_ := by
          rcases ix with ⟨mi, _, _⟩; cases mi with
          | token => obtain ⟨-, -, -, rfl⟩ := hm; exact disj_of_set_none hdisj
          | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hdisj
          | persistent | obj _ _ _ => exact disj_of_consumeN hdisj hm
        have hnib1 : NotInBinders Γ₁ X_ k := by
          rcases ix with ⟨mi, _, _⟩; cases mi with
          | token => obtain ⟨-, -, -, rfl⟩ := hm; exact hnib.of_set_none
          | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hnib
          | persistent | obj _ _ _ => exact hnib.of_consumeN hm
        unfold Code.borrowProj
        exact .dec hx hm hdt hwf₂ hpers hchk hobj hobjs
          (code_borrowProj_rcTypedTok sz hszk hwf₂ (rni_of_drops hrni1 hdt) hJ
            (disj_of_drops hdisj1 hdt (.refl _)) (hnib1.of_drops hdt (.refl _))
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @uset J_ Γ_ X_ x i y k h ix iy hx hm hy hly hsc hJ' hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.uset.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        exact .uset hx hm hy hly hsc hJ'
          (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
      | @sset J_ Γ_ X_ x i off y ty k h ix iy hx hm hy hly hsc hty hJ' hk' _ =>
        have hszk : sizeOf k ≤ sz := by simp only [Code.sset.sizeOf_spec] at hsz; omega
        unfold Code.borrowProj
        exact .sset hx hm hy hly hsc hty hJ'
          (code_borrowProj_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
            (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')

private theorem code_borrowDiscr_rcTypedTok {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} :
    ∀ (sz : Nat) {J : RcJCtxTok} {Γ : RcCtx} {X : TokCtx} {c : Code .impure},
      sizeOf c ≤ sz →
      Γ.WF → RefNotIgnored Γ → JRefNotIgnored J → Disj Γ X →
      NotInBinders Γ X c → Code.Hygienic c →
      RcTypedTok S retTy rl? J Γ X c →
      RcTypedTok S retTy rl? J Γ X (Code.borrowDiscr c)
  | 0, _, _, _, c, hsz, _, _, _, _, _, _, _ => by cases c <;> simp at hsz
  | sz + 1, J, Γ, X, c, hsz, hwf, hrni, hJ, hdisj, hnib, hhyg, hk => by
    have happly_discr : ∀ {J_ Γ_ X_} {decl : LetDecl .impure} {k : Code .impure},
        Γ_.WF → Disj Γ_ X_ → NotInBinders Γ_ X_ (.let decl k) → Code.Hygienic (.let decl k) →
        RcTypedTok S retTy rl? J_ Γ_ X_ (.let decl (Code.borrowDiscr k)) →
        RcTypedTok S retTy rl? J_ Γ_ X_ (Code.borrowDiscr (.let decl k)) := by
      intro J_ Γ_ X_ decl k hwf_ hdisj_ hnib_ hhyg_ h1
      have hbd_eq : Code.borrowDiscr (.let decl k) =
          .let decl ((borrowDiscr? decl (Code.borrowDiscr k)).getD (Code.borrowDiscr k)) := by
        simp only [Code.borrowDiscr]
      rw [hbd_eq]
      cases hbd : borrowDiscr? decl (Code.borrowDiscr k) with
      | none => simpa [hbd] using h1
      | some k'' =>
        simp only [Option.getD_some]
        have hhyg1 : Code.Hygienic (.let decl (Code.borrowDiscr k)) :=
          hhyg_.cont (by simp [Code.binders, Code.borrowDiscr_binders])
            (fun x hx => by
              simp only [Code.fv] at hx ⊢
              exact hx.elim .inl fun ⟨hne, h⟩ => .inr ⟨hne, Code.borrowDiscr_fv k x h⟩)
            (fun x hx => Code.borrowDiscr_jfv k x hx)
        have hnib1 : NotInBinders Γ_ X_ (.let decl (Code.borrowDiscr k)) :=
          hnib_.mono fun z hz => by simpa [Code.binders, Code.borrowDiscr_binders] using hz
        exact borrowDiscrStep_rcTypedTok hwf_ hdisj_ hnib1 hhyg1 (borrowDiscr?_spec hbd) h1
    induction hk with
    | weaken hd hwf₂ hX _ ih =>
      exact .weaken hd hwf₂ hX (ih hsz hwf₂ (rni_of_drops hrni hd) hJ (disj_of_drops hdisj hd hX) (hnib.of_drops hd hX) hhyg)
    | weakenJ hJ' _ ih =>
      exact .weakenJ hJ' (ih hsz hwf hrni (fun j ji hj => hJ j ji (hJ' j ji hj)) hdisj hnib hhyg)
    | @convert _ Γ_ X_ t ti _ htok hfl hgarb hgn hpr _ ih =>
      refine .convert htok hfl hgarb hgn hpr
        (ih hsz (wf_set_convert hwf hgn) (rni_of_set_some hrni fun _ => not_ignored_of_possibleRef hpr) hJ
          (fun z hz => by
            by_cases e : z = t
            · subst e; simp [TokCtx.setTok]
            · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z (by simpa [RcCtx.set, e] using hz))
          (hnib.of_convert htok) hhyg)
    | leak hcons hwf₂ _ ih =>
      exact .leak hcons hwf₂ (ih hsz hwf₂ (rni_of_consumeArg hrni hcons) hJ (disj_of_consumeArg hdisj hcons) (hnib.of_consumeArg hcons) hhyg)
    | @cover _ Γ_ X_ t ti j y _ _ htok hfl hfld harg hcons hwf₂ _ ih =>
      refine .cover htok hfl hfld harg hcons hwf₂
        (ih hsz hwf₂ (rni_of_consumeArg hrni hcons) hJ (fun w hw => by
          have h0 := disj_of_consumeArg hdisj hcons w hw
          have hwt : w ≠ t := fun e => by subst e; rw [h0] at htok; cases htok
          simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwt] using h0)
          ((hnib.of_consumeArg hcons).of_cover_X htok) hhyg)
    | @reback _ _ _ z _ _ iz _ _ _ _ _ _ _ hfld hzq hz hzm hq hqm hig _ ih =>
      exact .reback hfld hzq hz hzm hq hqm hig
        (ih hsz (wf_set_reback hwf hz hzq hq hqm hig)
          (rni_of_set_some hrni fun _ => hrni z iz hz (by rw [VarInfo.IsRef, hzm]; trivial)) hJ
          (disj_of_set_some hdisj (hdisj z (by simp [hz])))
          (hnib.of_set_same_dom (by simp [hz])) hhyg)
    | @let_ _ Γ_ X_ decl k Γ₁ Γ₂ hfrΓ hfrX hlet hdt hwf₂ hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.«let».sizeOf_spec] at hsz; omega
      exact happly_discr hwf hdisj hnib hhyg
        (.let_ hfrΓ hfrX hlet hdt hwf₂
          (code_borrowDiscr_rcTypedTok sz hszk hwf₂ (rni_of_drops (rni_of_letTyped hrni hlet) hdt) hJ
            (disj_of_drops (disj_of_letTyped hdisj hfrX hlet) hdt (.refl _))
            ((hnib.of_letTyped hhyg hlet).of_drops hdt (.refl _)) hhyg.let_cont hk'))
    | deadEnd hde =>
      simp only [Code.borrowDiscr]
      exact .deadEnd hde
    | @letValues J_ Γ_ X_ ps f as k hh rl fps Γ₁ Γ₂ hps hnd hrl hpos hty hne hbd hfps hsz' hfit hcons hwf₁ hbl hd hwf₂ hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.letValues.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      exact .letValues hps hnd hrl hpos hty hne hbd hfps hsz' hfit hcons hwf₁ hbl hd hwf₂
        (code_borrowDiscr_rcTypedTok sz hszk hwf₂
          (rni_of_drops (rni_of_bindParams (rni_of_unexcl (rni_of_consumeArgsWith hrni hcons))) hd)
          hJ (disj_of_drops (disj_of_letValues hdisj hps hcons) hd (.refl _))
          ((hnib.of_letValues hhyg hcons).of_drops hd (.refl _)) hhyg.letValues_cont hk')
    | deadEndLetValues hfps hi hty ha hnp =>
      unfold Code.borrowDiscr; exact .deadEndLetValues hfps hi hty ha hnp
    | @isShared _ Γ_ X_ decl k x h1 ix hv hfrΓ hfrX hsc hx href hig hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.«let».sizeOf_spec] at hsz; omega
      exact happly_discr hwf hdisj hnib hhyg
        (.isShared hv hfrΓ hfrX hsc hx href hig
          (code_borrowDiscr_rcTypedTok sz hszk (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ
            (fun z hz => by
              simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
              by_cases e : z = decl.fvarId
              · subst e; exact hfrX
              · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, e] using hz))
            (by
              have hdn : decl.fvarId ∉ Code.binders k := by
                have := hhyg.1; simp only [Code.binders, List.nodup_cons] at this; exact this.1
              refine ⟨fun z hz => ?_, fun t ti ht => ?_, fun y q j hf => ?_⟩
              · by_cases e : z = decl.fvarId
                · subst e; exact hdn
                · exact fun hm => hnib.1 z (by simpa [RcCtx.bind, RcCtx.set, e] using hz) (List.mem_cons_of_mem _ hm)
              · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld] at ht
                exact ⟨fun hm => (hnib.2.1 t ti ht).1 (List.mem_cons_of_mem _ hm),
                  fun f hf hm => (hnib.2.1 t ti ht).2 f hf (List.mem_cons_of_mem _ hm)⟩
              · simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, hv] at hf
                split at hf
                · cases hf
                · exact ⟨fun hm => (hnib.2.2 y q j hf).1 (List.mem_cons_of_mem _ hm),
                    fun hm => (hnib.2.2 y q j hf).2 (List.mem_cons_of_mem _ hm)⟩)
            hhyg.let_cont hk'))
    | @isSharedCases _ Γ_ X_ decl cs x h1 ix n e b ts hv hdiscr hfrΓ hfrX hsc hx hxm hpos hig hpr hts h0 h1_ hd_ _ _ _ =>
      have hbd_eq : Code.borrowDiscr (.let decl (.cases cs)) = .let decl (Code.borrowDiscr (.cases cs)) := by
        simp only [Code.borrowDiscr, borrowDiscr?, hv]; rfl
      rw [hbd_eq, borrowDiscr_cases_alts]
      obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowDiscr)
      have hdisj_t : Disj ((RcCtx.transfer Γ_ x ts).bind decl.fvarId decl.type .nonref)
          (((X_.bindLet decl.fvarId decl.value).setTok x (some ⟨ix.ty, none, ts.map (·.2)⟩)).setBool decl.fvarId (some false)) := by
        intro z hz
        simp only [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setFld]
        have hne_dx : decl.fvarId ≠ x := fun e => by subst e; rw [hfrΓ] at hx; cases hx
        by_cases ed : z = decl.fvarId
        · subst ed; simp [hne_dx, hfrX]
        · have hz1 : (RcCtx.transfer Γ_ x ts z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
          have hzx : z ≠ x := fun e => by subst e; simp [RcCtx.transfer] at hz1
          simp only [hzx, ↓reduceIte]
          exact hdisj z (by
            simp only [RcCtx.transfer, hzx, ↓reduceIte] at hz1
            cases h0' : Γ_ z with | none => rw [h0'] at hz1; cases hz1 | some _ => rfl)
      have hdisj_b : Disj (Γ_.bind decl.fvarId decl.type .nonref) (X_.bindLet decl.fvarId decl.value) := by
        intro z hz; simp only [TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases ed : z = decl.fvarId
        · subst ed; exact hfrX
        · exact hdisj z (by simpa [RcCtx.bind, RcCtx.set, ed] using hz)
      have hfr_t : RcCtx.transfer Γ_ x ts decl.fvarId = none := by
        have hne_dx : decl.fvarId ≠ x := fun e => by subst e; rw [hfrΓ] at hx; cases hx
        simp [RcCtx.transfer, hne_dx, hfrΓ]
      refine .isSharedCases ts hv (by rcases cs with ⟨_, _, _, _⟩; exact hdiscr) hfrΓ hfrX hsc hx hxm hpos hig hpr hts ?_ ?_ ?_
      · intro info arm' h' hm' hc0 hn1 hb0
        obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; simp only [Code.«let».sizeOf_spec] at hsz; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a (wf_bind_nonref (wf_transfer hwf (hts hn1 hb0).2.2.2) hfr_t)
          (rni_of_bind (rni_of_transfer hrni)) hJ hdisj_t
          (notInBinders_isShared_transfer hnib hhyg hv hx hm_cs) (hyg_alt hhyg.let_cont hm_cs) (h0 info arm h' hm_cs hc0 hn1 hb0)
      · intro info arm' h' hm' hc0
        obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; simp only [Code.«let».sizeOf_spec] at hsz; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ hdisj_b
          (notInBinders_isShared_arm hnib hhyg hv hm_cs) (hyg_alt hhyg.let_cont hm_cs) (h1_ info arm h' hm_cs hc0)
      · intro arm' hm'
        obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; simp only [Code.«let».sizeOf_spec] at hsz; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a (wf_bind_nonref hwf hfrΓ) (rni_of_bind hrni) hJ hdisj_b
          (notInBinders_isShared_arm hnib hhyg hv hm_cs) (hyg_alt hhyg.let_cont hm_cs) (hd_ arm hm_cs)
    | @tokOproj _ Γ_ X_ decl k t ti j h1' hv hfrΓ hfrX htok hfl hng hty hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.«let».sizeOf_spec] at hsz; omega
      have hne_dt : decl.fvarId ≠ t := fun e => by subst e; rw [hfrX] at htok; cases htok
      have hgt : Γ_ t = none := by
        cases h : Γ_ t with
        | none => rfl
        | some _ => have := hdisj t (by simp [h]); rw [htok] at this; cases this
      have hdisj' : Disj (Γ_.bind decl.fvarId decl.type (.obj 1 false none))
          ((X_.bindLet decl.fvarId decl.value).setTok t (some { ti with garbage := j :: ti.garbage })) := by
        intro z hz; simp only [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld]
        by_cases ed : z = decl.fvarId
        · subst ed; simp [hne_dt, hfrX]
        · have hz0 : (Γ_ z).isSome := by simpa [RcCtx.bind, RcCtx.set, ed] using hz
          have hzt : z ≠ t := fun e => by subst e; rw [hgt] at hz0; cases hz0
          simp [hzt, hdisj z hz0]
      exact happly_discr hwf hdisj hnib hhyg
        (.tokOproj hv hfrΓ hfrX htok hfl hng hty
          (code_borrowDiscr_rcTypedTok sz hszk (wf_bind_obj_none hwf hfrΓ) (rni_of_bind hrni) hJ hdisj'
            (hnib.of_tokOproj hhyg hv htok) hhyg.let_cont hk'))
    | @oset J_ Γ_ X_ x j y k h ti Γ₁ htok hfl harg hcons hwf₁ hJ' hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.oset.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      refine .oset htok hfl harg hcons hwf₁ hJ'
        (code_borrowDiscr_rcTypedTok sz hszk hwf₁ (rni_of_consumeArg hrni hcons) hJ
          (fun w hw => by
            have h0 := disj_of_consumeArg hdisj hcons w hw
            have hwx : w ≠ x := fun e => by subst e; rw [h0] at htok; cases htok
            simpa [TokCtx.setTok, TokCtx.setFld, TokCtx.clearFld, hwx] using h0)
          ((hnib.of_consumeArg hcons).of_cover_X htok)
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @setTag J_ Γ_ X_ x cidx k h ti htok hfl hle hJ' hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.setTag.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      exact .setTag htok hfl hle hJ'
        (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @del J_ Γ_ X_ x k h ti htok hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.del.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      exact .del htok
        (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ
          (fun z hz => by
            by_cases e : z = x
            · subst e; simp [TokCtx.setTok]
            · simp only [TokCtx.setTok, e, ↓reduceIte]; exact hdisj z hz)
          hnib.of_setTok_none
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @flagCases J_ Γ_ X_ cs t ti f hdiscr htok hfl h0 h1 hd_ _ _ _ =>
      rw [borrowDiscr_cases_alts]
      obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowDiscr)
      have hdisj0 : Disj Γ_ ((X_.setTok t (some { ti with flag := none })).setBool f (some false)) := fun z hz => by
        simp only [TokCtx.setBool, TokCtx.setTok]
        have hzt : z ≠ t := fun e => by rw [e] at hz; have := hdisj t hz; rw [htok] at this; cases this
        simp [hzt, hdisj z hz]
      have hdisj1 : Disj Γ_ ((X_.setTok t none).setBool f (some true)) := fun z hz => by
        simp only [TokCtx.setBool, TokCtx.setTok]
        by_cases e : z = t
        · simp [e]
        · simp [e, hdisj z hz]
      have hnib0 : NotInBinders Γ_ ((X_.setTok t (some { ti with flag := none })).setBool f (some false)) (.cases cs) :=
        ⟨hnib.1, fun u ui hu => by
          simp only [TokCtx.setBool, TokCtx.setTok] at hu
          by_cases e : u = t
          · subst e; simp only [↓reduceIte, Option.some.injEq] at hu; subst hu
            exact ⟨(hnib.2.1 u ti htok).1, fun _ hf => by cases hf⟩
          · simp only [e, ↓reduceIte] at hu; exact hnib.2.1 u ui hu,
        hnib.2.2⟩
      refine .flagCases (by rcases cs with ⟨_, _, _, _⟩; exact hdiscr) htok hfl ?_ ?_ ?_
      · intro info arm' h' hm' hc0
        obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a hwf hrni hJ hdisj0
          (hnib0.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
          (hyg_alt hhyg hm_cs) (h0 info arm h' hm_cs hc0)
      · intro info arm' h' hm' hc0
        obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a hwf hrni hJ hdisj1
          (hnib.of_setTok_none.of_setBool.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
          (hyg_alt hhyg hm_cs) (h1 info arm h' hm_cs hc0)
      · intro arm' hm'
        obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a hwf hrni hJ hdisj
          (hnib.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
          (hyg_alt hhyg hm_cs) (hd_ arm hm_cs)
    | @jp J_ Γ_ X_ decl k ji hJn hps hdom htok_iff htok_dom hwf_ji hfr hbody hk' _ _ =>
      have hszb : sizeOf decl.value ≤ sz := by rcases decl with ⟨_, _, _, _, _⟩; simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hsz; simp only [FunDecl.value]; omega
      have hszk : sizeOf k ≤ sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hnib_k : NotInBinders Γ_ X_ k := hnib.mono fun z hz => by
        rw [binders_jp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)
      unfold Code.borrowDiscr
      by_cases hrni_ji : RefNotIgnored ji.ctx
      · have hJ' : JRefNotIgnored (fun i => if i = decl.fvarId then some ji else J_ i) := fun j ji' hj => by
          by_cases e : j = decl.fvarId
          · subst e; simp only [↓reduceIte, Option.some.injEq] at hj; subst hj; exact hrni_ji
          · simp only [e, ↓reduceIte] at hj; exact hJ j ji' hj
        exact .jp ji hJn hps hdom htok_iff htok_dom hwf_ji hfr
          (code_borrowDiscr_rcTypedTok sz hszb (wf_bodyCtx_of_rni hwf_ji hrni_ji)
            (rni_bodyCtx_of_rni hwf_ji hrni_ji) hJ (bodyDisj hwf_ji)
            (hnib.of_bodyCtx hhyg hps hdom htok_dom hwf_ji) hhyg.jp_value hbody)
          (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ' hdisj hnib_k hhyg.jp_cont hk')
      · have hk_f := rcTypedTok_jfilter hrni hk'
        have hJeq : JFilter (fun i => if i = decl.fvarId then some ji else J_ i) = J_ := by
          funext j; by_cases e : j = decl.fvarId
          · subst e; simp [JFilter, hrni_ji, hJn]
          · simp [JFilter, e]; cases h0 : J_ j with | none => rfl | some ji0 => simp [hJ j ji0 h0]
        rw [hJeq] at hk_f
        exact .jpDead hJn (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ hdisj hnib_k hhyg.jp_cont hk_f)
    | @jpDead J_ Γ_ X_ decl k hJn hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.jp.sizeOf_spec] at hsz; omega
      have hnib_k : NotInBinders Γ_ X_ k := hnib.mono fun z hz => by
        rw [binders_jp]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)
      unfold Code.borrowDiscr
      exact .jpDead hJn (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ hdisj hnib_k hhyg.jp_cont hk')
    | jmp hj hk hsz' hfit hcons hbk hdt hX => unfold Code.borrowDiscr; exact .jmp hj hk hsz' hfit hcons hbk hdt hX
    | jmpReset hj hk hps hc hsc hb hf he hdt => unfold Code.borrowDiscr; exact .jmpReset hj hk hps hc hsc hb hf he hdt
    | jmpReuse hj hk hps ha ham hfit hdt hX => unfold Code.borrowDiscr; exact .jmpReuse hj hk hps ha ham hfit hdt hX
    | @cases J_ Γ_ X_ cs ix hx hlive hig hwf_arms harms hdef _ _ =>
      rw [borrowDiscr_cases_alts]
      obtain ⟨hl_c, hl_d⟩ := cases_alt_map_lookup (cs := cs) (f := Code.borrowDiscr)
      have hdx : (cs.updateAlts (cs.alts.map fun a => a.updateCode (Code.borrowDiscr a.getCode))).discr = cs.discr := by
        rcases cs with ⟨_, _, _, _⟩; rfl
      refine .cases (hdx.symm ▸ hx) hlive hig ?_ ?_ ?_
      · intro info arm' h' hm' hnex; rw [hdx]
        obtain ⟨arm, hm_cs, -⟩ := hl_c info arm' h' hm'
        exact hwf_arms info arm h' hm_cs hnex
      · intro info arm' h' hm' hnex; rw [hdx]
        obtain ⟨arm, hm_cs, rfl⟩ := hl_c info arm' h' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a (hwf_arms info arm h' hm_cs hnex) (rni_of_refine hrni) hJ
          (disj_of_refine hdisj)
          (hnib.of_refine.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
          (hyg_alt hhyg hm_cs) (harms info arm h' hm_cs hnex)
      · intro arm' hm'
        obtain ⟨arm, hm_cs, rfl⟩ := hl_d arm' hm'
        have hsz_a : sizeOf arm ≤ sz := by have := sizeOf_alt_lt_cases hm_cs; simp only [Alt.getCode] at this; omega
        exact code_borrowDiscr_rcTypedTok sz hsz_a hwf hrni hJ hdisj
          (hnib.mono fun z hz => (Code.binders_sublist_of_mem (Array.mem_toList_iff.1 hm_cs)).subset hz)
          (hyg_alt hhyg hm_cs) (hdef arm hm_cs)
    | ret hx hobj hcons hno => unfold Code.borrowDiscr; exact .ret hx hobj hcons hno
    | returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno =>
      unfold Code.borrowDiscr; exact .returnValues hrl hpos has hlen hobjs ht hlt hty hcons hno
    | unreach => unfold Code.borrowDiscr; exact .unreach
    | @inc J_ Γ_ X_ x n chk pers k h ix m hx hm hpers hchk hobj hn hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.inc.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      refine .inc hx hm hpers hchk hobj hn
        (code_borrowDiscr_rcTypedTok sz hszk (wf_set_inc hwf hx hm)
          (rni_of_set_some hrni fun href => by
            rcases ix with ⟨mi, ty, ci⟩; cases mi with
            | nonref => obtain ⟨-, -, rfl⟩ := hm; exact False.elim href
            | persistent => exact hrni x ⟨.persistent, ty, ci⟩ hx trivial
            | obj n0 e0 b0 => exact hrni x ⟨.obj n0 e0 b0, ty, ci⟩ hx trivial
            | token => exact hm.elim)
          hJ (disj_of_set_some hdisj (hdisj x (by simp [hx])))
          (hnib.of_set_same_dom (by simp [hx]))
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @dec J_ Γ_ X_ x n dchk dpers dobjs k h ix Γ₁ Γ₂ hx hm hdt hwf₂ hpers hchk hobj hobjs hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.dec.sizeOf_spec] at hsz; omega
      have hrni1 : RefNotIgnored Γ₁ := by
        rcases ix with ⟨mi, _, _⟩; cases mi with
        | token => obtain ⟨-, -, -, rfl⟩ := hm; exact rni_of_set_none hrni
        | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hrni
        | persistent | obj _ _ _ => exact rni_of_consumeN hrni hm
      have hdisj1 : Disj Γ₁ X_ := by
        rcases ix with ⟨mi, _, _⟩; cases mi with
        | token => obtain ⟨-, -, -, rfl⟩ := hm; exact disj_of_set_none hdisj
        | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hdisj
        | persistent | obj _ _ _ => exact disj_of_consumeN hdisj hm
      have hnib1 : NotInBinders Γ₁ X_ k := by
        rcases ix with ⟨mi, _, _⟩; cases mi with
        | token => obtain ⟨-, -, -, rfl⟩ := hm; exact hnib.of_set_none
        | nonref => obtain ⟨-, -, -, rfl⟩ := hm; exact hnib
        | persistent | obj _ _ _ => exact hnib.of_consumeN hm
      unfold Code.borrowDiscr
      exact .dec hx hm hdt hwf₂ hpers hchk hobj hobjs
        (code_borrowDiscr_rcTypedTok sz hszk hwf₂ (rni_of_drops hrni1 hdt) hJ
          (disj_of_drops hdisj1 hdt (.refl _)) (hnib1.of_drops hdt (.refl _))
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @uset J_ Γ_ X_ x i y k h ix iy hx hm hy hly hsc hJ' hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.uset.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      exact .uset hx hm hy hly hsc hJ'
        (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')
    | @sset J_ Γ_ X_ x i off y ty k h ix iy hx hm hy hly hsc hty hJ' hk' _ =>
      have hszk : sizeOf k ≤ sz := by simp only [Code.sset.sizeOf_spec] at hsz; omega
      unfold Code.borrowDiscr
      exact .sset hx hm hy hly hsc hty hJ'
        (code_borrowDiscr_rcTypedTok sz hszk hwf hrni hJ hdisj hnib.of_setFld_none
          (hhyg.cont rfl (fun _ h => by simp [Code.fv, h]) fun _ h => h) hk')

private theorem notInBinders_paramsCtx {decl : Decl .impure} {c : Code .impure}
    (hwf : Decl.WF decl) (hv : decl.value = .code c) :
    NotInBinders (paramsCtx decl.params) {} c := by
  have hu := hwf.uniqueBinders
  simp only [Decl.UniqueBinders, hv, List.nodup_append] at hu
  refine ⟨(fun x hx hm => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  rcases bindParams_apply_local (backs := fun _ => []) (ps := decl.params.toList) (Γ := fun _ => none) x with h | ⟨p, hp, rfl, -⟩
  · simp [paramsCtx, h] at hx
  · exact hu.2.2 p.fvarId (List.mem_map_of_mem hp) p.fvarId hm rfl

theorem Decl.borrowProj_rcTypedTok {S : Sigs} {decl : Decl .impure}
    (hwf : Decl.WF decl) (h : Decl.RcTypedTok S decl) :
    Decl.RcTypedTok S (Decl.borrowProj decl) := by
  unfold Decl.RcTypedTok at h ⊢
  unfold Decl.borrowProj
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at h; simp only [DeclValue.mapCode]
    exact code_borrowProj_rcTypedTok (sizeOf c) (Nat.le_refl _) (wf_paramsCtx decl.params)
      (rni_paramsCtx decl.params) (fun _ _ h => by cases h) (fun _ _ => rfl)
      (notInBinders_paramsCtx hwf hv) (hwf.hygienic hv) h

theorem Decl.borrowDiscr_rcTypedTok {S : Sigs} {decl : Decl .impure}
    (hwf : Decl.WF decl) (h : Decl.RcTypedTok S decl) :
    Decl.RcTypedTok S (Decl.borrowDiscr decl) := by
  unfold Decl.RcTypedTok at h ⊢
  unfold Decl.borrowDiscr
  cases hv : decl.value with
  | extern e => simp [DeclValue.mapCode]
  | code c =>
    rw [hv] at h; simp only [DeclValue.mapCode]
    exact code_borrowDiscr_rcTypedTok (sizeOf c) (Nat.le_refl _) (wf_paramsCtx decl.params)
      (rni_paramsCtx decl.params) (fun _ _ h => by cases h) (fun _ _ => rfl)
      (notInBinders_paramsCtx hwf hv) (hwf.hygienic hv) h

end Lean.Compiler.LCNF.CoalSpec
