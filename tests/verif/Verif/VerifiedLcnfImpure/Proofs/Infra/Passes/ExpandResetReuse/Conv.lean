module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic

/-!
The contexts of the output of `expandResetReuse`, computed from those of the input: the pending
tokens leave the context `Γ` and become tokens of `X` whose flags are in `Γ`, the reuse results
forget their shape, and the field facts are those of the `let`s in `L` (`factsOf`), where the
parent of a field that is no longer in scope is replaced by the token of its `reset` (`ρ`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

/-! ## Basics of `RcCtx`, `TTMap`, and `TokCtx` -/

@[simp]
theorem rcCtx_set_ne {Γ : RcCtx} {x y : FVarId} {o : Option VarInfo} (h : y ≠ x)
    : Γ.set x o y = Γ y := by
  simp [RcCtx.set, h]

@[simp]
theorem rcCtx_bind_same (Γ : RcCtx) (x : FVarId) (ty : Expr) (m : Mode) (c : Option CtorInfo)
    : Γ.bind x ty m c x = some ⟨if ty.isPossibleRef then m else .nonref, ty, c⟩ := by
  simp [RcCtx.bind, RcCtx.set]

@[simp]
theorem rcCtx_bind_ne (Γ : RcCtx) {x y : FVarId} (ty : Expr) (m : Mode) (c : Option CtorInfo)
    (h : y ≠ x)
    : Γ.bind x ty m c y = Γ y := by
  simp [RcCtx.bind, RcCtx.set, h]

@[simp] theorem tokCtx_setTok_same (X : TokCtx) (t : FVarId) (i : Option TokInfo)
    : (X.setTok t i).toks t = i := by simp [TokCtx.setTok]
@[simp] theorem tokCtx_setTok_ne (X : TokCtx) {t y : FVarId} (i : Option TokInfo) (h : y ≠ t)
    : (X.setTok t i).toks y = X.toks y := by simp [TokCtx.setTok, h]
@[simp] theorem tokCtx_setTok_flds (X : TokCtx) (t : FVarId) (i : Option TokInfo)
    : (X.setTok t i).flds = X.flds := rfl
@[simp] theorem tokCtx_setTok_bools (X : TokCtx) (t : FVarId) (i : Option TokInfo)
    : (X.setTok t i).bools = X.bools := rfl
@[simp] theorem tokCtx_setTok_ptrs (X : TokCtx) (t : FVarId) (i : Option TokInfo)
    : (X.setTok t i).ptrs = X.ptrs := rfl

@[simp] theorem tokCtx_setBool_toks (X : TokCtx) (y : FVarId) (b : Option Bool)
    : (X.setBool y b).toks = X.toks := rfl
@[simp] theorem tokCtx_setBool_flds (X : TokCtx) (y : FVarId) (b : Option Bool)
    : (X.setBool y b).flds = X.flds := rfl
@[simp] theorem tokCtx_setBool_ptrs (X : TokCtx) (y : FVarId) (b : Option Bool)
    : (X.setBool y b).ptrs = X.ptrs := rfl
@[simp] theorem tokCtx_setBool_same (X : TokCtx) (y : FVarId) (b : Option Bool)
    : (X.setBool y b).bools y = b := by simp [TokCtx.setBool]
@[simp] theorem tokCtx_setBool_ne (X : TokCtx) {y z : FVarId} (b : Option Bool) (h : z ≠ y)
    : (X.setBool y b).bools z = X.bools z := by simp [TokCtx.setBool, h]

@[simp] theorem tokCtx_setPtr_toks (X : TokCtx) (y : FVarId) (b : Bool)
    : (X.setPtr y b).toks = X.toks := rfl
@[simp] theorem tokCtx_setPtr_flds (X : TokCtx) (y : FVarId) (b : Bool)
    : (X.setPtr y b).flds = X.flds := rfl
@[simp] theorem tokCtx_setPtr_bools (X : TokCtx) (y : FVarId) (b : Bool)
    : (X.setPtr y b).bools = X.bools := rfl
@[simp] theorem tokCtx_setPtr_same (X : TokCtx) (y : FVarId) (b : Bool)
    : (X.setPtr y b).ptrs y = b := by simp [TokCtx.setPtr]
@[simp] theorem tokCtx_setPtr_ne (X : TokCtx) {y z : FVarId} (b : Bool) (h : z ≠ y)
    : (X.setPtr y b).ptrs z = X.ptrs z := by simp [TokCtx.setPtr, h]

@[simp] theorem tokCtx_setFld_toks (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat))
    : (X.setFld y f).toks = X.toks := rfl
@[simp] theorem tokCtx_setFld_bools (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat))
    : (X.setFld y f).bools = X.bools := rfl
@[simp] theorem tokCtx_setFld_ptrs (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat))
    : (X.setFld y f).ptrs = X.ptrs := rfl
@[simp] theorem tokCtx_setFld_same (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat))
    : (X.setFld y f).flds y = f := by simp [TokCtx.setFld]
@[simp] theorem tokCtx_setFld_ne (X : TokCtx) {y z : FVarId} (f : Option (FVarId × Nat)) (h : z ≠ y)
    : (X.setFld y f).flds z = X.flds z := by simp [TokCtx.setFld, h]

def _root_.Lean.Compiler.LCNF.Sem.Mode.isTok : Mode → Bool
  | .token => true
  | _ => false

def IsTok (Γ : RcCtx) (t : FVarId) : Prop := ∃ i, Γ t = some i ∧ i.mode = .token

theorem tok_of_tokMode
    {Γ : RcCtx} {x : FVarId} {i : VarInfo} (hx : Γ x = some i) (ht : i.mode.isTok = true)
    : IsTok Γ x :=
  ⟨i, hx, by rcases i with ⟨m, _, _⟩; cases m <;> simp_all [Mode.isTok]⟩

theorem dt_tok {Γ Γ' : RcCtx} (h : Γ.DropsTo Γ') (t : FVarId) : IsTok Γ t ↔ IsTok Γ' t := by
  have := h t
  constructor <;> grind [IsTok]

/-! ## The conversion -/

/-- A pending token: the `reset` of `p`, the flag `f`, the garbage `G` and the size `n`. -/
structure TokR where
  p : FVarId
  f : FVarId
  G : List Nat
  n : Nat

abbrev TTMap := FVarId → Option TokR

def TTMap.toT (TT : TTMap) : TMap := fun t => (TT t).map fun r => (r.p, r.f)

def TTMap.set (TT : TTMap) (t : FVarId) (v : Option TokR) : TTMap := fun x =>
  if x = t then v else TT x

@[simp]
theorem TTMap.set_same (TT : TTMap) (t : FVarId) (v : Option TokR) : TT.set t v t = v := by
  simp [TTMap.set]

@[simp]
theorem TTMap.set_ne (TT : TTMap) {t x : FVarId} (v : Option TokR) (h : x ≠ t)
    : TT.set t v x = TT x := by
  simp [TTMap.set, h]

theorem TTMap.toT_set (TT : TTMap) (t : FVarId) (v : Option TokR)
    : (TT.set t v).toT = TT.toT.set t (v.map fun r => (r.p, r.f)) := by
  funext x; by_cases hx : x = t <;> simp [TTMap.toT, TTMap.set, TMap.set, hx]

/-- The flags of the pending tokens in scope. -/
def FlagOf (TT : TTMap) (Γ : RcCtx) (y : FVarId) : Prop :=
  ∃ t r, IsTok Γ t ∧ TT t = some r ∧ r.f = y

def flagInfo : VarInfo := ⟨.nonref, uint8, none⟩

@[simp]
def _root_.Lean.Compiler.LCNF.Sem.Mode.isNonref : Mode → Bool
  | .nonref => true
  | _ => false

/--
A `nonref` variable keeps its shape: it holds no pointer, and a `cases` refines it in neither
context.
-/
def fgt (rs : List FVarId) (y : FVarId) (i : VarInfo) : VarInfo :=
  if y ∈ rs ∧ i.mode.isNonref = false then { i with ctor? := none } else i

/--
The output context: tokens leave, the flags `F` enter, and the reuse results `rs` that may hold a
pointer forget their shape.
-/
noncomputable def cΓ (F : FVarId → Prop) (rs : List FVarId) (Γ : RcCtx) : RcCtx := fun y =>
  match Γ y with
  | some i => if i.mode.isTok then none else some (fgt rs y i)
  | none => if F y then some flagInfo else none

/-- The field facts of the `let`s in scope. -/
noncomputable def factsOf (L : LetVals) (ρ : FVarId → Option FVarId) (Γ : RcCtx) (y : FVarId)
    : Option (FVarId × Nat) :=
  if (Γ y).isSome then
    match L y with
    | some (.oproj j q _) =>
      if (Γ q).isSome then
        some (q, j)
      else
        match ρ q with
        | some t => if IsTok Γ t then some (t, j) else none
        | none => none
    | _ => none
  else
    none

noncomputable def cX (L : LetVals) (ρ : FVarId → Option FVarId) (TT : TTMap) (Γ : RcCtx)
    : TokCtx where
  toks := fun t => if IsTok Γ t then (TT t).map fun r => ⟨tobject, some r.f, r.G⟩ else none
  flds := factsOf L ρ Γ
  bools := fun _ => none

noncomputable def convJI
    (L : LetVals) (ρ : FVarId → Option FVarId) (TT : TTMap) (rs : List FVarId) (ji : JInfo)
    : JInfoTok where
  params := ji.params
  ctx := cΓ (FlagOf TT ji.ctx) rs ji.ctx
  backs := ji.backs
  toks := (cX L ρ TT ji.ctx).toks
  flds := factsOf L ρ ji.ctx
  kind := .normal

/-- The contexts that live code is typed in. -/
structure Cons (L : LetVals) (rs ns : List FVarId) (Γ : RcCtx) : Prop where
  excl : ∀ y i, Γ y = some i → i.IsExcl → ∀ j q h, L y ≠ some (.oproj j q h)
  ref : ∀ y i, Γ y = some i → i.IsRef → i.ty.isPossibleRef = true
  rsty : ∀ y i, Γ y = some i → y ∈ rs → y ∉ ns → i.ty = ImpureType.object
  noSelf : ∀ y i, Γ y = some i → ∀ j h, L y ≠ some (.oproj j y h)

/-! ## `cΓ` and the operations on contexts -/

section
variable {F : FVarId → Prop} {rs : List FVarId}

theorem cΓ_some
    {Γ : RcCtx} {y : FVarId} {i : VarInfo} (h : Γ y = some i) (ht : i.mode.isTok = false)
    : cΓ F rs Γ y = some (fgt rs y i) := by
  simp [cΓ, h, ht]

theorem cΓ_nonPtr {Γ : RcCtx} {y : FVarId} (h : Γ.NonPtr y) : (cΓ F rs Γ).NonPtr y := by
  obtain ⟨j, hj, hm, hty, hig⟩ := h
  exact ⟨
    fgt rs y j,
    cΓ_some hj (by simp [hm, Mode.isTok]),
    by simp [fgt, hm, Mode.isNonref],
    by simp [fgt, hm, Mode.isNonref, hty],
    by simp [fgt, hm, Mode.isNonref, hig]
  ⟩

theorem LetValue.DeadEnd.cΓ
    {S : Sigs} {Γ : RcCtx} {v : LetValue .impure} (h : LetValue.DeadEnd S Γ v)
    : LetValue.DeadEnd S (cΓ F rs Γ) v :=
  h.mono fun _ => cΓ_nonPtr

theorem cΓ_tok {Γ : RcCtx} {y : FVarId} {i : VarInfo} (h : Γ y = some i) (ht : i.mode.isTok = true)
    : cΓ F rs Γ y = none := by
  simp [cΓ, h, ht]

theorem cΓ_none {Γ : RcCtx} {y : FVarId} (h : Γ y = none) (hF : ¬ F y) : cΓ F rs Γ y = none := by
  simp [cΓ, h, hF]

theorem cΓ_flag {Γ : RcCtx} {y : FVarId} (h : Γ y = none) (hF : F y)
    : cΓ F rs Γ y = some flagInfo := by
  simp [cΓ, h, hF]

@[simp]
theorem fgt_mode (y : FVarId) (i : VarInfo) : (fgt rs y i).mode = i.mode := by
  unfold fgt; split <;> rfl

@[simp]
theorem fgt_ty (y : FVarId) (i : VarInfo) : (fgt rs y i).ty = i.ty := by unfold fgt; split <;> rfl

@[simp]
theorem fgt_isLive (y : FVarId) (i : VarInfo) : (fgt rs y i).IsLive = i.IsLive := by
  simp [VarInfo.IsLive]

@[simp]
theorem fgt_isRef (y : FVarId) (i : VarInfo) : (fgt rs y i).IsRef = i.IsRef := by
  simp [VarInfo.IsRef]

@[simp]
theorem fgt_isExcl (y : FVarId) (i : VarInfo) : (fgt rs y i).IsExcl = i.IsExcl := by
  simp [VarInfo.IsExcl]

@[simp]
theorem fgt_isObj (y : FVarId) (i : VarInfo) : (fgt rs y i).IsObj = i.IsObj := by
  simp [VarInfo.IsObj]

theorem fgt_ctor (y : FVarId) (i : VarInfo)
    : (fgt rs y i).ctor? = if y ∈ rs ∧ i.mode.isNonref = false then none else i.ctor? := by
  unfold fgt; split <;> rfl

/-- `cΓ` at a variable that is not a flag. -/
theorem cΓ_nf {Γ : RcCtx} {y : FVarId} (hF : ¬ F y)
    : cΓ F rs Γ y = (Γ y).bind fun i => if i.mode.isTok then none else some (fgt rs y i) := by
  cases h : Γ y with
  | none => simp [cΓ, h, hF]
  | some i => simp [cΓ, h]

theorem cΓ_set {Γ : RcCtx} {x : FVarId} {o : Option VarInfo} (hx : ¬ F x)
    : cΓ F rs (Γ.set x o)
      = (cΓ F rs Γ).set x (o.bind fun i => if i.mode.isTok then none else some (fgt rs x i)) := by
  funext y
  by_cases hy : y = x
  · subst hy; rw [cΓ_nf hx]; simp [RcCtx.set]
  · simp only [cΓ, RcCtx.set, hy, ↓ reduceIte]

theorem cΓ_bind
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo}
    (hx : ¬ F x) (hm : m.isTok = false)
    : cΓ F rs (Γ.bind x ty m c)
      = (cΓ F rs Γ).bind x ty m
        (if x ∈ rs ∧ (if ty.isPossibleRef then m else .nonref).isNonref = false then
           none
         else
           c) := by
  unfold RcCtx.bind
  rw [cΓ_set hx]
  congr 1
  have : (if ty.isPossibleRef = true then m else Mode.nonref).isTok = false := by
    split <;> simp_all [Mode.isTok]
  simp only [Option.bind_some, this, Bool.false_eq_true, ↓ reduceIte, fgt]
  split <;> split <;> simp_all

theorem consumeN_some {Γ Γ₁ : RcCtx} {x : FVarId} {k : Nat} (h : Γ.consumeN x k = some Γ₁)
    : ∃ i, Γ x = some i ∧ i.mode.isTok = false := by
  unfold RcCtx.consumeN at h
  split at h <;> first
    | exact ⟨_, by assumption, rfl⟩
    | (split at h <;> first | exact ⟨_, by assumption, rfl⟩ | cases h)
    | cases h

theorem consumeN_tok
    {Γ Γ₁ : RcCtx} {x : FVarId} {k : Nat} (h : Γ.consumeN x k = some Γ₁) (t : FVarId)
    : IsTok Γ₁ t ↔ IsTok Γ t := by
  obtain ⟨i, hx, ht, hoth, hnp, hobj⟩ := consumeN_spec h
  by_cases e : t = x
  · subst e
    rcases i with ⟨m, ty, c⟩
    cases m <;> grind [IsTok, Mode.obj?]
  · simp [IsTok, hoth t e]

theorem fgt_eq (y : FVarId) (m : Mode) (ty : Expr) (c : Option CtorInfo)
    : fgt rs y ⟨m, ty, c⟩ = ⟨m, ty, if y ∈ rs ∧ m.isNonref = false then none else c⟩ := by
  unfold fgt; split <;> simp_all

theorem cΓ_consumeN
    {Γ Γ₁ : RcCtx} {x : FVarId} {k : Nat}
    (h : Γ.consumeN x k = some Γ₁) (hF : ∀ y, F y → Γ y = none)
    : (cΓ F rs Γ).consumeN x k = some (cΓ F rs Γ₁) := by
  obtain ⟨i, hx, ht⟩ := consumeN_some h
  have hfx : ¬ F x := fun h' => by rw [hF x h'] at hx; cases hx
  unfold RcCtx.consumeN at h ⊢
  rw [cΓ_some hx ht]
  rcases i with ⟨m, ty, c⟩
  rw [fgt_eq]
  simp only [hx] at h
  cases m with
  | nonref => cases h; rfl
  | persistent => cases h; rfl
  | token => cases h
  | obj n e b =>
    simp only at h ⊢
    split at h
    · cases h
      rename_i hk
      simp only [hk, ↓ reduceIte, Option.some.injEq]
      rw [cΓ_set hfx]
      congr 1
      cases hm : Mode.obj? (n - k) b with
      | none => simp
      | some m' =>
        unfold Mode.obj? at hm
        split at hm <;> simp at hm
        subst hm
        simp [Mode.isTok, fgt_eq]
    · cases h

theorem cΓ_consumeArg
    {Γ Γ₁ : RcCtx} {a : Arg .impure} (h : Γ.consumeArg a = some Γ₁) (hF : ∀ y, F y → Γ y = none)
    : (cΓ F rs Γ).consumeArg a = some (cΓ F rs Γ₁) := by
  cases a with
  | fvar x => exact cΓ_consumeN h hF
  | _ => cases h; rfl

theorem consumeArg_tok {Γ Γ₁ : RcCtx} {a : Arg .impure} (h : Γ.consumeArg a = some Γ₁) (t : FVarId)
    : IsTok Γ₁ t ↔ IsTok Γ t := by
  cases a with
  | fvar x => exact consumeN_tok h t
  | _ => cases h; rfl

theorem cΓ_consumeArgs
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ → (∀ y, F y → Γ y = none)
        → (cΓ F rs Γ).consumeArgs as = some (cΓ F rs Γ₁)
  | _, _, [], h, _ => by cases h; rfl
  | Γ, _, a :: as, h, hF => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨Γ', h1, h2⟩ := h
    exact ⟨_, cΓ_consumeArg h1 hF, cΓ_consumeArgs h2 fun y hy => (consumeArg_weak h1).dom (hF y hy)⟩

theorem consumeArgs_tok
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ → ∀ t, IsTok Γ₁ t ↔ IsTok Γ t
  | _, _, [], h, _ => by cases h; rfl
  | _, _, a :: as, h, t => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    exact (consumeArgs_tok h2 t).trans (consumeArg_tok h1 t)

theorem cΓ_consumeArgsWith
    : ∀ {Γ Γ₁ : RcCtx} {ps : List (Param .impure)} {as : List (Arg .impure)},
      Γ.consumeArgsWith ps as = some Γ₁ → (∀ y, F y → Γ y = none)
        → (cΓ F rs Γ).consumeArgsWith ps as = some (cΓ F rs Γ₁) := fun h hF => by
  rw [RcCtx.consumeArgsWith_eq] at h ⊢; exact cΓ_consumeArgs h hF

theorem consumeArgsWith_tok
    : ∀ {Γ Γ₁ : RcCtx} {ps : List (Param .impure)} {as : List (Arg .impure)},
      Γ.consumeArgsWith ps as = some Γ₁ → ∀ t, IsTok Γ₁ t ↔ IsTok Γ t := fun h =>
  consumeArgs_tok (RcCtx.consumeArgsWith_eq _ _ _ ▸ h)

theorem cΓ_unexcl (Γ : RcCtx) : cΓ F rs Γ.unexcl = (cΓ F rs Γ).unexcl := by
  funext y
  simp only [cΓ, RcCtx.unexcl]
  cases h : Γ y with
  | none => simp only [Option.map_none]; split <;> simp [flagInfo]
  | some i =>
    rcases i with ⟨m, ty, c⟩
    cases m <;> simp [Mode.isTok, fgt] <;> split <;> rfl

theorem unexcl_tok (Γ : RcCtx) (t : FVarId) : IsTok Γ.unexcl t ↔ IsTok Γ t := by
  simp only [IsTok, RcCtx.unexcl]
  cases h : Γ t with
  | none => simp
  | some i => rcases i with ⟨m, ty, c⟩; cases m <;> simp

theorem cΓ_refine
    {Γ : RcCtx} {x : FVarId} {info : CtorInfo}
    (hx : x ∉ rs) (hF : ¬ F x) (ht : ∀ i, Γ x = some i → i.mode.isTok = false)
    : cΓ F rs (Γ.refine x info) = (cΓ F rs Γ).refine x info := by
  unfold RcCtx.refine
  cases h : Γ x with
  | none => rw [cΓ_none h hF]
  | some i =>
    rw [cΓ_some h (ht i h)]
    simp only [fgt_mode]
    split
    · rfl
    · rw [cΓ_set hF]
      have hi := ht i h
      rename_i hm
      have : (if info.isRef = true then i.mode else Mode.nonref).isTok = false := by
        split
        · exact hi
        · rfl
      simp [this, fgt, hx]

/-- In the alternatives of a `cases` on `x`, the discriminant is no longer forgotten. -/
theorem cΓ_refine_filter
    {Γ : RcCtx} {x : FVarId} {info : CtorInfo}
    (hF : ¬ F x) (ht : ∀ i, Γ x = some i → i.mode.isTok = false)
    (hns : x ∈ rs → ∀ i, Γ x = some i → i.ctor? = none)
    : cΓ F (rs.filter (· ≠ x)) (Γ.refine x info) = (cΓ F rs Γ).refine x info := by
  have hmem : ∀ y, y ≠ x → (y ∈ rs.filter (· ≠ x) ↔ y ∈ rs) := fun y hy => by simp [hy]
  have hx : x ∉ rs.filter (· ≠ x) := by simp
  have hoff : ∀ y, y ≠ x → cΓ F (rs.filter (· ≠ x)) Γ y = cΓ F rs Γ y := fun y hy => by
    simp only [cΓ, fgt, hmem y hy]
  unfold RcCtx.refine
  cases h : Γ x with
  | none =>
    rw [cΓ_none h hF]
    funext y
    by_cases hy : y = x
    · subst hy; rw [cΓ_none h hF]; exact (cΓ_none h hF).symm
    · exact hoff y hy
  | some i =>
    rw [cΓ_some h (ht i h)]
    simp only [fgt_mode]
    split
    · rename_i hm
      funext y
      by_cases hy : y = x
      · subst hy; rw [cΓ_some h (ht i h), cΓ_some h (ht i h)]; simp [fgt, hm]
      · exact hoff y hy
    · rw [cΓ_set hF]
      have hi := ht i h
      have : (if info.isRef = true then i.mode else Mode.nonref).isTok = false := by
        split
        · exact hi
        · rfl
      funext y
      by_cases hy : y = x
      · subst hy
        by_cases hm : y ∈ rs
        · simp [RcCtx.set, this, fgt, hm, hns hm i h]
        · simp [RcCtx.set, this, fgt, hm]
      · simp only [RcCtx.set, hy, ↓ reduceIte]; exact hoff y hy

theorem refine_tok
    {Γ : RcCtx} {x : FVarId} {info : CtorInfo} (ht : ∀ i, Γ x = some i → i.mode.isTok = false)
    (t : FVarId)
    : IsTok (Γ.refine x info) t ↔ IsTok Γ t := by
  unfold RcCtx.refine
  cases h : Γ x with
  | none => rfl
  | some i =>
    have hi := ht i h
    simp only
    split
    · rfl
    · by_cases htx : t = x
      · subst htx
        simp only [IsTok, RcCtx.set, ↓ reduceIte, Option.some.injEq, exists_eq_left', h]
        constructor
        · grind
        · intro hm; rw [hm] at hi; cases hi
      · simp [IsTok, RcCtx.set, htx]

theorem cΓ_dropsTo {Γ Γ' : RcCtx} (hd : Γ.DropsTo Γ') (hF : ∀ y, F y → Γ y = none)
    : (cΓ F rs Γ).DropsTo (cΓ F rs Γ') := by
  intro y
  have := hd y
  cases h : Γ y with
  | none =>
    have h' : Γ' y = none := hd.weak.dom h
    by_cases hf : F y
    · rw [cΓ_flag h hf, cΓ_flag h' hf]; exact ⟨rfl, .inr rfl, trivial⟩
    · rw [cΓ_none h hf, cΓ_none h' hf]; trivial
  | some i =>
    have hfy : ¬ F y := fun h' => by rw [hF y h'] at h; cases h
    rw [h] at this
    rcases i with ⟨m, ty, c⟩
    cases h' : Γ' y with
    | none =>
      rw [h'] at this
      rw [cΓ_none h' hfy]
      cases ht : m.isTok
      · rw [cΓ_some h ht, fgt_eq]; cases m <;> simp_all [Mode.isTok]
      · rw [cΓ_tok h ht]; trivial
    | some i' =>
      rw [h'] at this
      obtain ⟨hty, hc, hm⟩ := this
      rcases i' with ⟨m', ty', c'⟩
      simp only at hty hc hm
      subst hty
      cases ht : m.isTok
      · have ht' : m'.isTok = false := by cases m <;> cases m' <;> simp_all [Mode.isTok]
        rw [cΓ_some h ht, cΓ_some h' ht', fgt_eq, fgt_eq]
        refine ⟨rfl, ?_, by simpa using hm⟩
        by_cases h1 : y ∈ rs ∧ m'.isNonref = false
        · exact .inl (by rw [ite_eq_left_iff]; intro hn; exact absurd h1 hn)
        · have h2 : ¬(y ∈ rs ∧ m.isNonref = false) := by
            rintro ⟨hy, hm₀⟩; apply h1; refine ⟨hy, ?_⟩; cases m <;> cases m' <;> simp_all
          simp only [h1, h2, ↓ reduceIte]
          simpa using hc
      · have ht' : m'.isTok = true := by cases m <;> cases m' <;> simp_all [Mode.isTok]
        rw [cΓ_tok h ht, cΓ_tok h' ht']
        trivial

/-- Forgetting the shape of more variables is a weakening. -/
theorem cΓ_mono {rs' : List FVarId} {Γ : RcCtx} (h : ∀ y ∈ rs, y ∈ rs')
    : (cΓ F rs Γ).DropsTo (cΓ F rs' Γ) := by
  intro y
  cases hy : Γ y with
  | none =>
    by_cases hf : F y
    · rw [cΓ_flag hy hf, cΓ_flag hy hf]; exact ⟨rfl, .inr rfl, trivial⟩
    · rw [cΓ_none hy hf, cΓ_none hy hf]; trivial
  | some i =>
    rcases i with ⟨m, ty, c⟩
    cases ht : m.isTok
    · rw [cΓ_some hy ht, cΓ_some hy ht, fgt_eq, fgt_eq]
      refine ⟨rfl, ?_, ?_⟩
      · grind
      · cases m <;> simp_all [Mode.isTok]
    · rw [cΓ_tok hy ht, cΓ_tok hy ht]; trivial

theorem cΓ_wf {Γ : RcCtx} (hwf : Γ.WF) : (cΓ F rs Γ).WF := by
  intro x i n e ps hx hm p hp
  cases h : Γ x with
  | none =>
    simp only [cΓ, h] at hx
    split at hx
    · cases hx; simp [flagInfo] at hm
    · cases hx
  | some j =>
    simp only [cΓ, h] at hx
    split at hx
    · cases hx
    · cases hx
      simp only [fgt_mode] at hm
      obtain ⟨q, hq, hql, hqi⟩ := hwf x j n e ps h hm p hp
      have hqt : q.mode.isTok = false := by
        unfold VarInfo.IsLive at hql; rcases q with ⟨m, ty, c⟩; cases m <;> simp_all [Mode.isTok]
      refine ⟨_, cΓ_some hq hqt, ?_, by simpa using hqi⟩
      unfold VarInfo.IsLive at hql ⊢
      simpa using hql

theorem cΓ_noOwned {Γ : RcCtx} (h : Γ.NoOwned) : (cΓ F rs Γ).NoOwned := by
  intro x i hx
  simp only [cΓ] at hx
  split at hx
  · split at hx
    · cases hx
    · cases hx; rename_i j hj _; have := h x j hj; simpa using this
  · grind [flagInfo]

/-- `x` is in `Γ` and not a token. -/
def NT (Γ : RcCtx) (x : FVarId) : Prop := ∃ i, Γ x = some i ∧ i.mode.isTok = false

theorem nt_of_live {Γ : RcCtx} {x : FVarId} {i : VarInfo} (h : Γ x = some i) (hl : i.IsLive)
    : NT Γ x := by
  refine ⟨i, h, ?_⟩
  unfold VarInfo.IsLive at hl
  rcases i with ⟨m, ty, c⟩
  cases m <;> simp_all [Mode.isTok]

theorem cΓ_live {Γ : RcCtx} {x : FVarId} (h : Γ.Live x) : (cΓ F rs Γ).Live x := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨i', hi', ht⟩ := nt_of_live hi hl
  rw [hi] at hi'
  cases hi'
  refine ⟨_, cΓ_some hi ht, ?_⟩
  unfold VarInfo.IsLive at hl ⊢
  simpa using hl

theorem cΓ_argLive {Γ : RcCtx} {a : Arg .impure} (h : Γ.ArgLive a) : (cΓ F rs Γ).ArgLive a := by
  cases a with
  | fvar x => exact cΓ_live h
  | _ => trivial

theorem consumeArg_nt {Γ Γ₁ : RcCtx} {x : FVarId} (h : Γ.consumeArg (.fvar x) = some Γ₁) : NT Γ x :=
  consumeN_some h

theorem cΓ_argObj {Γ : RcCtx} {a : Arg .impure} (h : Γ.ArgObj a) (hnt : ∀ x, a = .fvar x → NT Γ x)
    : (cΓ F rs Γ).ArgObj a := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, ho⟩ := h
    obtain ⟨i', hi', ht⟩ := hnt x rfl
    rw [hi] at hi'
    cases hi'
    exact ⟨_, cΓ_some hi ht, by unfold VarInfo.IsObj at ho ⊢; simpa using ho⟩
  | _ => trivial

theorem cΓ_argFits
    {Γ : RcCtx} {a : Arg .impure} {ty : Expr} (h : ArgFits Γ a ty) (hnt : ∀ x, a = .fvar x → NT Γ x)
    : ArgFits (cΓ F rs Γ) a ty := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, h1, h2⟩ := h
    obtain ⟨i', hi', ht⟩ := hnt x rfl
    rw [hi] at hi'
    cases hi'
    exact ⟨_, cΓ_some hi ht, by simpa using h1, by simpa using h2⟩
  | _ => exact h

theorem cΓ_argsFit {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      ArgsFit Γ ps as → (∀ x, .fvar x ∈ as → NT Γ x) → ArgsFit (cΓ F rs Γ) ps as
  | [], _, _, _
  | _ :: _, [], _, _ =>
    trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, hnt => ⟨
    cΓ_argFits h1 fun x hx => hnt x (hx ▸ List.mem_cons_self),
    cΓ_argsFit h2 fun x hx => hnt x (List.mem_cons_of_mem _ hx)
  ⟩

theorem cΓ_borrowArgsLive {Γ : RcCtx}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsLive Γ ps as → BorrowArgsLive (cΓ F rs Γ) ps as
  | [], _, _
  | _ :: _, [], _ =>
    trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun hb => cΓ_argLive (h1 hb), cΓ_borrowArgsLive h2⟩

theorem cΓ_backedBy {Γ : RcCtx} {ps : List FVarId} {x : FVarId} (h : Γ.BackedBy ps x)
    : (cΓ F rs Γ).BackedBy ps x := by
  induction h with
  | mem hx => exact .mem hx
  | nonref hx hm => exact .nonref (cΓ_some hx (by rw [hm]; rfl)) (by simpa using hm)
  | persistent hx hm => exact .persistent (cΓ_some hx (by rw [hm]; rfl)) (by simpa using hm)
  | obj hx hm _ ih => exact .obj (cΓ_some hx (by rw [hm]; rfl)) (by simpa using hm) ih

theorem cΓ_borrowArgsBacked {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsBacked Γ backs ps as → BorrowArgsBacked (cΓ F rs Γ) backs ps as
  | [], _, _
  | _ :: _, [], _ =>
    trivial
  | _ :: _, a :: _, ⟨h1, h2⟩ => ⟨
    fun hb => by
      have := h1 hb
      cases a with
      | fvar x => exact cΓ_backedBy this
      | _ => trivial,
    cΓ_borrowArgsBacked h2
  ⟩

theorem cΓ_bindParams {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)},
      (∀ p ∈ ps, ¬ F p.fvarId) → cΓ F rs (Γ.bindParams backs ps) = (cΓ F rs Γ).bindParams backs ps
  | [], _ => rfl
  | p :: ps, h => by
    simp only [RcCtx.bindParams]
    rw [cΓ_bindParams (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      cΓ_bind (h p List.mem_cons_self)]
    · rw [ite_self]
    · split <;> rfl

theorem bindParams_tok {Γ : RcCtx} {backs : FVarId → List FVarId}
    : ∀ {ps : List (Param .impure)} (t : FVarId), IsTok (Γ.bindParams backs ps) t → IsTok Γ t
  | [], _, h => h
  | p :: ps, t, h => by
    simp only [RcCtx.bindParams] at h
    have := bindParams_tok t h
    obtain ⟨i, hi, hm⟩ := this
    simp only [RcCtx.bind, RcCtx.set] at hi
    split at hi
    · cases hi; revert hm; simp only; split <;> (try split) <;> simp
    · exact ⟨i, hi, hm⟩

theorem bind_tok
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo} (hm : m.isTok = false)
    (t : FVarId)
    : IsTok (Γ.bind x ty m c) t ↔ IsTok (Γ.set x none) t := by
  simp only [IsTok, RcCtx.bind, RcCtx.set]
  split
  · simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, iff_false]
    intro h'
    split at h'
    · subst h'; simp [Mode.isTok] at hm
    · cases h'
  · rfl

theorem nt_of_tok_iff
    {Γ Γ₁ : RcCtx} (htok : ∀ t, IsTok Γ₁ t ↔ IsTok Γ t) (hdom : ∀ {y}, Γ y = none → Γ₁ y = none)
    {x : FVarId} (h : NT Γ₁ x)
    : NT Γ x := by
  obtain ⟨i, hi, ht⟩ := h
  cases h' : Γ x with
  | none => rw [hdom h'] at hi; cases hi
  | some j =>
    refine ⟨j, h', ?_⟩
    cases hj : j.mode.isTok
    · rfl
    · exfalso
      have : IsTok Γ x := ⟨j, h', by rcases j with ⟨m, _, _⟩; cases m <;> simp_all [Mode.isTok]⟩
      obtain ⟨i', hi', hm⟩ := (htok x).2 this
      rw [hi] at hi'
      cases hi'
      rw [hm] at ht
      cases ht

theorem consumeArgs_nt
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)},
      Γ.consumeArgs as = some Γ₁ → ∀ x, .fvar x ∈ as → NT Γ x
  | _, _, [], _, _, hx => by cases hx
  | _, _, a :: as, h, x, hx => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact consumeArg_nt h1
    · exact nt_of_tok_iff (consumeArg_tok h1) ((consumeArg_weak h1).dom) (consumeArgs_nt h2 x hx)

theorem consumeArgsWith_nt
    : ∀ {Γ Γ₁ : RcCtx} {ps : List (Param .impure)} {as : List (Arg .impure)},
      ps.length = as.length → Γ.consumeArgsWith ps as = some Γ₁ → BorrowArgsLive Γ₁ ps as
        → ∀ x, .fvar x ∈ as → NT Γ x
  | _, _, [], [], _, _, _, _, hx => by cases hx
  | _, _, [], _ :: _, hl, _, _, _, _
  | _, _, _ :: _, [], hl, _, _, _, _ => by
    simp at hl
  | Γ, Γ₁, p :: ps, a :: as, hl, h, hb, x, hx => by
    simp only [RcCtx.consumeArgsWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    obtain ⟨hb1, hb2⟩ := hb
    have ih := consumeArgsWith_nt (by simpa using hl) h2 hb2
    have back : ∀ y, NT Γ' y → NT Γ y := by
      split at h1
      · cases h1; exact fun y h => h
      · exact fun y h => nt_of_tok_iff (consumeArg_tok h1) ((consumeArg_weak h1).dom) h
    rcases List.mem_cons.1 hx with rfl | hx
    · split at h1
      · rename_i hpb
        cases h1
        obtain ⟨i, hi, hli⟩ := hb1 hpb
        exact nt_of_tok_iff (consumeArgsWith_tok h2) ((consumeArgsWith_weak h2).dom)
          (nt_of_live hi hli)
      · exact consumeArg_nt h1
    · exact back x (ih x hx)

theorem isTok_of_ref {j : VarInfo} (h : j.IsRef) : j.mode.isTok = false := by
  unfold VarInfo.IsRef at h; rcases j with ⟨m, _, _⟩; cases m <;> simp_all [Mode.isTok]

theorem isTok_of_live {j : VarInfo} (h : j.IsLive) : j.mode.isTok = false := by
  unfold VarInfo.IsLive at h; rcases j with ⟨m, _, _⟩; cases m <;> simp_all [Mode.isTok]

theorem isTok_of_refOrNonPtr {j : VarInfo} (h : j.IsRef ∨ j.NonPtr) : j.mode.isTok = false :=
  h.elim isTok_of_ref fun h => by simp [h.1, Mode.isTok]

@[simp]
theorem fgt_nonPtr {j : VarInfo} {y : FVarId} : (fgt rs y j).NonPtr ↔ j.NonPtr := by
  unfold fgt; split <;> rfl

theorem fgt_refOrNonPtr {j : VarInfo} (y : FVarId) (h : j.IsRef ∨ j.NonPtr)
    : (fgt rs y j).IsRef ∨ (fgt rs y j).NonPtr := by
  unfold VarInfo.IsRef VarInfo.NonPtr at h ⊢; simpa using h

theorem cΓ_letTyped
    {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure}
    (h : LetTyped S Γ x ty v Γ') (hF : ∀ y, F y → Γ y = none) (hx : ¬ F x) (hxr : x ∉ rs)
    (hnr : ∀ n p h, v ≠ .reset n p h) (hnu : ∀ y info u xs h, v ≠ .reuse y info u xs h)
    : LetTyped S (cΓ F rs Γ) x ty v (cΓ F rs Γ') := by
  have hb
      : ∀ {Γ₀ : RcCtx} {m : Mode} {c : Option CtorInfo},
        m.isTok = false → cΓ F rs (Γ₀.bind x ty m c) = (cΓ F rs Γ₀).bind x ty m c := fun hm => by
    rw [cΓ_bind hx hm]; simp [hxr]
  have nt := fun {y} {j : VarInfo} (hy : Γ y = some j) (hl : j.mode.isTok = false) =>
    cΓ_some (F := F) (rs := rs) hy hl
  cases h with
  | lit hl => rw [hb rfl]; exact .lit hl
  | erased hty => rw [hb rfl]; exact .erased hty
  | ctor hty hargs hcidx hsize hcons =>
    rw [hb rfl]
    exact .ctor hty
      (fun a ha => cΓ_argObj (hargs a ha) fun y e => consumeArgs_nt hcons y (e ▸ ha))
      hcidx hsize (cΓ_consumeArgs hcons hF)
  | oproj hty hy hj =>
    rw [hb rfl]
    exact .oproj hty (nt hy (isTok_of_ref hj)) (by unfold VarInfo.IsRef at hj ⊢; simpa using hj)
  | uproj hty hy hj =>
    rw [hb rfl]
    exact .uproj hty (nt hy (isTok_of_refOrNonPtr hj)) (fgt_refOrNonPtr _ hj)
  | sproj hty hy hj =>
    rw [hb rfl]
    exact .sproj hty (nt hy (isTok_of_refOrNonPtr hj)) (fgt_refOrNonPtr _ hj)
  | unbox hty hy hl ho =>
    rw [hb rfl]
    exact .unbox hty (nt hy (isTok_of_live hl)) (by unfold VarInfo.IsLive at hl ⊢; simpa using hl)
      (by unfold VarInfo.IsObj at ho ⊢; simpa using ho)
  | box hty hty' hy hl he =>
    rw [hb rfl]
    exact .box hty hty' (nt hy (isTok_of_live hl))
      (by unfold VarInfo.IsLive at hl ⊢; simpa using hl) (by simpa using he)
  | const hr h1 h2 =>
    rw [hb rfl, cΓ_unexcl]; exact .const hr h1 h2
  | fap hne hd hps hr h1 h2 hlen hfit hcons hwf hbl =>
    rw [hb rfl, cΓ_unexcl]
    have hnt := consumeArgsWith_nt (by simpa using hlen) hcons hbl
    exact .fap hne hd hps hr h1 h2 hlen (cΓ_argsFit hfit hnt) (cΓ_consumeArgsWith hcons hF)
      (cΓ_wf hwf) (cΓ_borrowArgsLive hbl)
  | fapDerived hne hd hps hr h1 h2 hlen hfit hcons hwf hbl hq1 hq2 =>
    rw [hb rfl, cΓ_unexcl]
    have hnt := consumeArgsWith_nt (by simpa using hlen) hcons hbl
    refine .fapDerived hne hd hps hr h1 h2 hlen (cΓ_argsFit hfit hnt) (cΓ_consumeArgsWith hcons hF)
      (cΓ_wf hwf) (cΓ_borrowArgsLive hbl)
      (fun q hq => ?_)
      (fun i hi q hq => ?_)
    · obtain ⟨i, hi, hai, j, hj, hjr⟩ := hq1 q hq
      exact ⟨
        i,
        hi,
        hai,
        _,
        cΓ_some hj (isTok_of_ref hjr),
        by unfold VarInfo.IsRef at hjr ⊢; simpa using hjr
      ⟩
    · rcases hq2 i hi q hq with h | ⟨j, hj, hm⟩
      · exact .inl h
      · exact .inr ⟨_, cΓ_some hj (by rw [hm]; rfl), by simpa using hm⟩
  | pap hty hconv hargs hcons =>
    rw [hb rfl]
    exact .pap hty hconv
      (fun a ha => cΓ_argObj (hargs a ha) fun y e => consumeArgs_nt hcons y (e ▸ ha))
      (cΓ_consumeArgs hcons hF)
  | ap hty hf hargs h0 hcons hwf =>
    rw [hb rfl, cΓ_unexcl]
    obtain ⟨i, hi, ho⟩ := hf
    have hnt0 : NT Γ _ := consumeN_some h0
    obtain ⟨i', hi', ht⟩ := hnt0
    rw [hi] at hi'
    cases hi'
    exact .ap hty ⟨_, cΓ_some hi ht, by unfold VarInfo.IsObj at ho ⊢; simpa using ho⟩
      (fun a ha =>
        cΓ_argObj (hargs a ha) fun y e =>
          nt_of_tok_iff (consumeN_tok h0) ((consumeN_weak h0).dom)
            (consumeArgs_nt hcons y (e ▸ ha)))
      (cΓ_consumeN h0 hF) (cΓ_consumeArgs hcons fun y hy => (consumeN_weak h0).dom (hF y hy))
      (cΓ_wf hwf)
  | reset => exact absurd rfl (hnr _ _ _)
  | reuse => exact absurd rfl (hnu _ _ _ _ _)

end

/-! ## `cX` -/

section
variable {L : LetVals} {ρ : FVarId → Option FVarId} {TT : TTMap}

/-- A fact of `Γ'` about `y` is a fact of `Γ`. -/
theorem factsOf_sub_pt
    {Γ Γ' : RcCtx} {y : FVarId}
    (ha : ∀ j q h, (Γ' y).isSome → L y = some (.oproj j q h) → (Γ y).isSome)
    (hb : ∀ j q h, (Γ' y).isSome → L y = some (.oproj j q h) → (Γ' q).isSome → (Γ q).isSome)
    (hc : ∀ j q h,
      (Γ' y).isSome → L y = some (.oproj j q h) → (Γ' q).isSome = false → (ρ q).isSome
        → (Γ q).isSome = false)
    (hd : ∀ t, IsTok Γ' t → IsTok Γ t)
    : ∀ f, factsOf L ρ Γ' y = some f → factsOf L ρ Γ y = some f := by
  intro f h
  unfold factsOf at h ⊢
  split at h
  · rename_i hy'
    split at h
    · rename_i j q hh hL
      have hy := ha j q hh hy' hL
      simp only [hy, ↓ reduceIte]
      split at h
      · rename_i hq'
        simp only [hb j q hh hy' hL hq', ↓ reduceIte]
        exact h
      · rename_i hq'
        have hq' : (Γ' q).isSome = false := by simpa using hq'
        split at h
        · rename_i t hρ
          simp only [hc j q hh hy' hL hq' (by simp [hρ]), Bool.false_eq_true, ↓ reduceIte]
          split at h
          · simp only [hd t (by assumption), ↓ reduceIte]; exact h
          · cases h
        · cases h
    · cases h
  · cases h

/-- The facts of `Γ'` are facts of `Γ`. -/
theorem factsOf_sub
    {Γ Γ' : RcCtx} (ha : ∀ y j q h, (Γ' y).isSome → L y = some (.oproj j q h) → (Γ y).isSome)
    (hb : ∀ y j q h, (Γ' y).isSome → L y = some (.oproj j q h) → (Γ' q).isSome → (Γ q).isSome)
    (hc : ∀ y j q h,
      (Γ' y).isSome → L y = some (.oproj j q h) → (Γ' q).isSome = false → (ρ q).isSome
        → (Γ q).isSome = false)
    (hd : ∀ t, IsTok Γ' t → IsTok Γ t)
    : ∀ y f, factsOf L ρ Γ' y = some f → factsOf L ρ Γ y = some f := fun y =>
  factsOf_sub_pt (ha y) (hb y) (hc y) hd

theorem cX_dropsTo_of
    {Γ Γ' : RcCtx} (hd : ∀ t, IsTok Γ' t → IsTok Γ t)
    (hf : ∀ y f, factsOf L ρ Γ' y = some f → factsOf L ρ Γ y = some f)
    : (cX L ρ TT Γ).DropsTo (cX L ρ TT Γ') := by
  refine ⟨fun t ti' h => ⟨ti', ?_, rfl, rfl, fun _ h => h⟩, hf,
    fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  simp only [cX] at h ⊢
  split at h
  · simp only [hd t (by assumption), ↓ reduceIte]; exact h
  · cases h

theorem cX_dropsTo {Γ Γ' : RcCtx} (h : Γ.DropsTo Γ') (hri : ∀ q t, ρ q = some t → Γ q = none)
    : (cX L ρ TT Γ).DropsTo (cX L ρ TT Γ') := by
  have hdom : ∀ y, (Γ' y).isSome → (Γ y).isSome := fun y hy => by
    cases e : Γ y with
    | none => rw [h.weak.dom e] at hy; cases hy
    | some _ => rfl
  refine cX_dropsTo_of
    (fun t ht => (dt_tok h t).2 ht)
    (factsOf_sub
      (fun y _ _ _ hy _ => hdom y hy)
      (fun _ _ q _ _ _ hq => hdom q hq)
      (fun _ _ q _ _ _ _ hρ => ?_)
      (fun t ht => (dt_tok h t).2 ht))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hρ
  simp [hri q t ht]

theorem cX_toks_eq {Γ : RcCtx} {t : FVarId} {r : TokR} (ht : IsTok Γ t) (hr : TT t = some r)
    : (cX L ρ TT Γ).toks t = some ⟨tobject, some r.f, r.G⟩ := by
  simp [cX, ht, hr]

theorem cX_toks_none {Γ : RcCtx} {t : FVarId} (ht : ¬ IsTok Γ t) : (cX L ρ TT Γ).toks t = none := by
  simp [cX, ht]

theorem factsOf_cases
    {Γ : RcCtx} {y q : FVarId} {j : Nat} (h : factsOf L ρ Γ y = some (q, j))
    : (Γ y).isSome
      ∧ ∃ q₀ h',
        L y = some (.oproj j q₀ h') ∧ ((q = q₀ ∧ (Γ q₀).isSome) ∨ (ρ q₀ = some q ∧ IsTok Γ q)) := by
  unfold factsOf at h
  split at h
  · rename_i hy
    split at h
    · rename_i j' q₀ h' hL
      split at h
      · cases h; exact ⟨hy, q, h', hL, .inl ⟨rfl, by assumption⟩⟩
      · split at h
        · split at h
          · cases h; rename_i t hρ ht; exact ⟨hy, q₀, h', hL, .inr ⟨hρ, ht⟩⟩
          · cases h
        · cases h
    · cases h
  · cases h

theorem factsOf_some {Γ : RcCtx} {y q : FVarId} {j : Nat} (h : factsOf L ρ Γ y = some (q, j))
    : (Γ y).isSome ∧ (∃ q₀ h', L y = some (.oproj j q₀ h')) ∧ (Γ q).isSome := by
  obtain ⟨hy, q₀, h', hL, ⟨rfl, hq⟩ | ⟨-, ⟨i, hi, -⟩⟩⟩ := factsOf_cases h
  · exact ⟨hy, ⟨q, h', hL⟩, hq⟩
  · exact ⟨hy, ⟨q₀, h', hL⟩, by simp [hi]⟩

/--
Establishes `JInfoTok.WF` for a join point whose context is `cΓ F fs Γc`, whose tokens come from
`(cX L ρt TTt Γt).toks`, and whose field facts come from `factsOf L ρf Γf`.
-/
theorem JInfoTok.wf_of_cΓ
    {ρt ρf : FVarId → Option FVarId} {TTt : TTMap} {F : FVarId → Prop} {fs : List FVarId}
    {Γc Γt Γf : RcCtx} {ps : Array (Param .impure)} {backs : FVarId → List FVarId} {kind : JKind}
    (hwf : Γc.WF)
    (hparam : ∀ p ∈ ps.toList,
      cΓ F fs Γc p.fvarId = none ∧ (cX L ρt TTt Γt).toks p.fvarId = none)
    (hbacks : ∀ p ∈ ps.toList, p.borrow → ∀ q ∈ backs p.fvarId,
      ∃ j, cΓ F fs Γc q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
    (hkind : (JInfoTok.mk ps (cΓ F fs Γc) backs (cX L ρt TTt Γt).toks (factsOf L ρf Γf) kind).KindOk)
    (htok_c : ∀ t r, IsTok Γt t → TTt t = some r → IsTok Γc t ∧ Γc r.f = none ∧ F r.f)
    (hfld_y : ∀ y j q₀ h', (Γf y).isSome → L y = some (.oproj j q₀ h') →
      ∃ iy, Γc y = some iy ∧ iy.mode.isTok = false)
    (hfld_q : ∀ q, (Γf q).isSome → q ∉ ps.toList.map (·.fvarId) →
      ∃ iq, Γc q = some iq ∧ (iq.mode.isTok = true → IsTok Γt q ∧ (TTt q).isSome))
    (hfld_p : ∀ y q j, factsOf L ρf Γf y = some (q, j) → q ∈ ps.toList.map (·.fvarId) →
      ∃ G t f, kind = .reset G ∧ ps.toList = [t, f] ∧ q = t.fvarId)
    : (JInfoTok.mk ps (cΓ F fs Γc) backs (cX L ρt TTt Γt).toks (factsOf L ρf Γf) kind).WF := by
  refine ⟨cΓ_wf hwf, hparam, hbacks, hkind, fun t ti h => ?_, fun y q j h => ?_, hfld_p⟩
  · simp only [cX] at h
    split at h
    · rename_i ht
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨⟨ic, hic, hmc⟩, hfn, hFf⟩ := htok_c t r ht hr
      refine ⟨cΓ_tok hic (by rw [hmc]; rfl), fun f hf => ?_⟩
      cases hf
      simp [cΓ_flag hfn hFf]
    · cases h
  · obtain ⟨hy, ⟨q₀, h', hL⟩, hq⟩ := factsOf_some h
    obtain ⟨iy, hiy, hnty⟩ := hfld_y y j q₀ h' hy hL
    refine ⟨by simp [cΓ_some hiy hnty], ?_⟩
    by_cases hqp : q ∈ ps.toList.map (·.fvarId)
    · exact .inr (.inr hqp)
    · obtain ⟨iq, hiq, hqt⟩ := hfld_q q hq hqp
      cases e : iq.mode.isTok
      · exact .inl (by simp [cΓ_some hiq e])
      · obtain ⟨htq, hTq⟩ := hqt e
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hTq
        exact .inr (.inl (by simp [cX_toks_eq htq hr]))

end

end Lean.Compiler.LCNF.ERSpec
