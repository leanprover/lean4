module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Extra
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic

/-!
The output of `coalesceRC` is `RcTypedTok`. Within a block, the output holds `Code.extra I D c x`
more references of `x` than the input: the `inc`s of `x` after an emitted coalesced `inc`, and the
`dec`s of `x` before the coalesced `dec`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem

/-- The extra references of `x` in the output, before the rest `c` of a block. -/
def Code.extra (I D : FVarId → Nat) (c : Code .impure) (x : FVarId) : Nat :=
  (if 0 < I x then Code.incsB x c else 0) + (if Code.hasDecB x c then D x else 0)

@[simp]
theorem TokCtx.setTok_toks (X : TokCtx) (t : FVarId) (i : Option TokInfo) (y : FVarId)
    : (X.setTok t i).toks y = if y = t then i else X.toks y :=
  rfl

@[simp]
theorem TokCtx.setFld_toks (X : TokCtx) (y : FVarId) (f : Option (FVarId × Nat))
    : (X.setFld y f).toks = X.toks :=
  rfl

@[simp]
theorem TokCtx.setBool_toks (X : TokCtx) (y : FVarId) (b : Option Bool)
    : (X.setBool y b).toks = X.toks :=
  rfl

@[simp]
theorem TokCtx.setPtr_toks (X : TokCtx) (y : FVarId) (b : Bool)
    : (X.setPtr y b).toks = X.toks :=
  rfl

@[simp]
theorem TokCtx.clearFld_toks (X : TokCtx) (t : FVarId) (j : Nat) : (X.clearFld t j).toks = X.toks :=
  rfl

theorem binders_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.binders (.jp decl k)
      = decl.fvarId :: decl.params.toList.map (·.fvarId) ++ Code.binders decl.value
        ++ Code.binders k := by
  cases decl; rfl

theorem ne_of_tok
    {X : TokCtx} {t x : FVarId} {ti : TokInfo} (hto : X.toks t = some ti) (ht : X.toks x = none)
    : x ≠ t := fun e => by
  subst e; rw [ht] at hto; cases hto

theorem TokCtx.DropsTo.toks_none
    {X X' : TokCtx} (hX : X.DropsTo X') {x : FVarId} (ht : X.toks x = none)
    : X'.toks x = none := by
  cases h' : X'.toks x with
  | none => rfl
  | some ti' => obtain ⟨ti, h1, -⟩ := hX.1 x ti' h'; rw [ht] at h1; cases h1

/-! ## The invariant -/

/-- The variables that had an `inc` or a `dec` earlier in the block. -/
def Touched (I D : FVarId → Nat) (x : FVarId) : Prop := 0 < I x ∨ 0 < D x

/-- The context of a variable outside `B` may only lose exclusivity and never becomes a token. -/
def Keeps (Γ Γ₁ : RcCtx) (B : FVarId → Prop) : Prop :=
  ∀ x i₁,
    ¬ B x → Γ₁ x = some i₁
      → ∃ i, Γ x = some i ∧ (¬i.IsExcl → ¬i₁.IsExcl) ∧ (i.mode ≠ .token → i₁.mode ≠ .token)

structure SimInv (Γ : RcCtx) (X : TokCtx) (c : Code .impure) (I D : FVarId → Nat) : Prop where
  disj : ∀ x, (Γ x).isSome → X.toks x = none
  hyg : Code.Hygienic c
  touched
    : ∀ x,
      Touched I D x
        → X.toks x = none ∧ x ∉ Code.binders c ∧ ∀ i, Γ x = some i → ¬i.IsExcl ∧ i.mode ≠ .token

theorem keeps_refl (Γ : RcCtx) (B : FVarId → Prop) : Keeps Γ Γ B := fun _ i₁ _ h => ⟨i₁, h, id, id⟩

theorem keeps_trans {Γ Γ₁ Γ₂ : RcCtx} {B : FVarId → Prop} (h₁ : Keeps Γ Γ₁ B) (h₂ : Keeps Γ₁ Γ₂ B)
    : Keeps Γ Γ₂ B := fun x i₂ hb h => by
  obtain ⟨i₁, h1, e1, t1⟩ := h₂ x i₂ hb h
  obtain ⟨i, h0, e0, t0⟩ := h₁ x i₁ hb h1
  exact ⟨i, h0, e1 ∘ e0, t1 ∘ t0⟩

theorem keeps_dropsTo {Γ Γ₁ : RcCtx} (h : Γ.DropsTo Γ₁) (B : FVarId → Prop) : Keeps Γ Γ₁ B := by
  intro x i₁ _ hx
  have hd := h x
  rw [hx] at hd
  cases h0 : Γ x with
  | none => rw [h0] at hd; exact hd.elim
  | some i =>
    rw [h0] at hd
    refine ⟨i, rfl, ?_, ?_⟩
    · grind [VarInfo.IsExcl]
    · grind

theorem keeps_set {Γ : RcCtx} {x : FVarId} {o : Option VarInfo} {B : FVarId → Prop} (hx : B x)
    : Keeps Γ (Γ.set x o) B := fun y i hb hy => by
  grind [RcCtx.set]

theorem keeps_set_none {Γ : RcCtx} {y : FVarId} {B : FVarId → Prop} : Keeps Γ (Γ.set y none) B := by
  intro z i₁ _ hz
  by_cases e : z = y
  · subst e; simp [RcCtx.set] at hz
  · exact ⟨i₁, by simpa [RcCtx.set, e] using hz, id, id⟩

theorem keeps_consumeN
    {Γ Γ₁ : RcCtx} {y : FVarId} {k : Nat} (h : Γ.consumeN y k = some Γ₁) (B : FVarId → Prop)
    : Keeps Γ Γ₁ B := by
  intro x i₁ _ hx
  unfold RcCtx.consumeN at h
  split at h
  · cases h; exact ⟨i₁, hx, id, id⟩
  · cases h; exact ⟨i₁, hx, id, id⟩
  · rename_i n e b ty c hy
    split at h
    · cases h
      by_cases hxy : x = y
      · subst hxy
        simp only [RcCtx.set, ↓ reduceIte, Option.map_eq_some_iff, obj?_eq] at hx
        obtain ⟨m, hm, rfl⟩ := hx
        split at hm
        · cases hm
        · cases hm; exact ⟨_, hy, fun _ => by simp [VarInfo.IsExcl], fun _ => by simp⟩
      · exact ⟨i₁, by simpa [RcCtx.set, hxy] using hx, id, id⟩
    · cases h
  · cases h

theorem keeps_consumeArg
    {Γ Γ₁ : RcCtx} {a : Arg .impure} (h : Γ.consumeArg a = some Γ₁) (B : FVarId → Prop)
    : Keeps Γ Γ₁ B := by
  cases a with
  | fvar y => exact keeps_consumeN h B
  | _ => cases h; exact keeps_refl _ _

theorem keeps_consumeArgs {B : FVarId → Prop}
    : ∀ {Γ Γ₁ : RcCtx} {as : List (Arg .impure)}, Γ.consumeArgs as = some Γ₁ → Keeps Γ Γ₁ B
  | _, _, [], h => by cases h; exact keeps_refl _ _
  | _, _, a :: as, h => by
    simp only [RcCtx.consumeArgs, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Γ', h1, h2⟩ := h
    exact keeps_trans (keeps_consumeArg h1 B) (keeps_consumeArgs h2)

theorem keeps_consumeArgsWith {B : FVarId → Prop}
    : ∀ {Γ Γ₁ : RcCtx} {ps : List (Param .impure)} {as : List (Arg .impure)},
      Γ.consumeArgsWith ps as = some Γ₁ → Keeps Γ Γ₁ B := fun h =>
  keeps_consumeArgs (RcCtx.consumeArgsWith_eq _ _ _ ▸ h)

theorem keeps_unexcl (Γ : RcCtx) (B : FVarId → Prop) : Keeps Γ Γ.unexcl B := by
  intro x i₁ _ hx
  simp only [RcCtx.unexcl, Option.map_eq_some_iff] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  refine ⟨i, hi, ?_, ?_⟩ <;> rcases i with ⟨m, ty, c⟩ <;> cases m <;> simp [VarInfo.IsExcl]

theorem keeps_bind
    {Γ : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} {c : Option CtorInfo} {B : FVarId → Prop}
    (hx : B x)
    : Keeps Γ (Γ.bind x ty m c) B :=
  keeps_set hx

theorem keeps_bindParams {backs : FVarId → List FVarId} {B : FVarId → Prop}
    : ∀ {Γ : RcCtx} {ps : List (Param .impure)},
      (∀ p ∈ ps, B p.fvarId) → Keeps Γ (Γ.bindParams backs ps) B
  | _, [], _ => keeps_refl _ _
  | _, p :: ps, hps => by
    simp only [RcCtx.bindParams]
    exact keeps_trans (keeps_bind (hps p List.mem_cons_self))
      (keeps_bindParams fun q hq => hps q (List.mem_cons_of_mem _ hq))

theorem keeps_letTyped
    {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure} {B : FVarId → Prop}
    (h : LetTyped S Γ x ty v Γ') (hx : B x)
    : Keeps Γ Γ' B := by
  cases h with
  | lit | erased | oproj | uproj | sproj | unbox | box => exact keeps_bind hx
  | ctor _ _ _ _ hc | pap _ _ _ hc => exact keeps_trans (keeps_consumeArgs hc) (keeps_bind hx)
  | const => exact keeps_trans (keeps_unexcl _ _) (keeps_bind hx)
  | fap _ _ _ _ _ _ _ _ hc | fapDerived _ _ _ _ _ _ _ _ hc =>
    exact keeps_trans (keeps_consumeArgsWith hc) (keeps_trans (keeps_unexcl _ _) (keeps_bind hx))
  | ap _ _ _ h0 hc =>
    exact keeps_trans (keeps_consumeN h0 B)
      (keeps_trans (keeps_consumeArgs hc) (keeps_trans (keeps_unexcl _ _) (keeps_bind hx)))
  | reset _ _ _ hc =>
    exact keeps_trans (keeps_consumeN hc B) (keeps_bind hx)
  | reuse _ _ _ _ _ _ _ hc =>
    exact keeps_trans keeps_set_none (keeps_trans (keeps_consumeArgs hc) (keeps_bind hx))

theorem SimInv.step
    {Γ Γ₁ : RcCtx} {X X₁ : TokCtx} {c c₁ : Code .impure} {I D : FVarId → Nat}
    (hI : SimInv Γ X c I D) (hyg : Code.Hygienic c₁)
    (hb : ∀ x, x ∈ Code.binders c₁ → x ∈ Code.binders c)
    (hd : ∀ x, (Γ₁ x).isSome → X₁.toks x = none) (ht : ∀ x, X.toks x = none → X₁.toks x = none)
    (hk : Keeps Γ Γ₁ (fun x => x ∈ Code.binders c ∨ ¬ Touched I D x))
    : SimInv Γ₁ X₁ c₁ I D := by
  refine ⟨hd, hyg, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hI.touched x hx
  refine ⟨ht x h1, fun h => h2 (hb x h), fun i₁ hi₁ => ?_⟩
  obtain ⟨i, hi, he, htk⟩ := hk x i₁ (fun h => h.elim h2 (· hx)) hi₁
  exact ⟨he (h3 i hi).1, htk (h3 i hi).2⟩

theorem disj_of_sub
    {Γ Γ₁ : RcCtx} {X X₁ : TokCtx} (hd : ∀ x, (Γ x).isSome → X.toks x = none)
    (hs : ∀ x, Γ x = none → Γ₁ x = none) (ht : ∀ x, X.toks x = none → X₁.toks x = none)
    : ∀ x, (Γ₁ x).isSome → X₁.toks x = none := fun x hx => by
  cases h : Γ x with
  | none => rw [hs x h] at hx; cases hx
  | some _ => exact ht x (hd x (by simp [h]))

theorem extra_zero
    {I D : FVarId → Nat} {c : Code .impure}
    (hi : ∀ x, Code.incsB x c = 0) (hd : ∀ x, Code.hasDecB x c = false)
    : Code.extra I D c = fun _ => 0 := by
  funext x; simp [Code.extra, hi, hd]

theorem extra_fresh {I D : FVarId → Nat} {c : Code .impure} {x : FVarId} (h : ¬ Touched I D x)
    : Code.extra I D c x = 0 := by
  grind [Code.extra, Touched]

def coalAlts (alts : Array (Alt .impure)) : Array (Alt .impure) :=
  alts.map fun alt => alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)

theorem coal_cases (I D : FVarId → Nat) (c : Cases .impure)
    : Code.coal I D (.cases c) = .cases ⟨c.typeName, c.resultType, c.discr, coalAlts c.alts⟩ := by
  rw [Code.coal]
  rcases c with ⟨tn, rt, d, alts⟩
  simp [Cases.updateAlts, coalAlts] <;> exact ⟨rfl, rfl, rfl⟩

theorem mem_coalAlts_ctor
    {alts : Array (Alt .impure)} {info : CtorInfo} {k : Code .impure} {h : Purity.impure = .impure}
    (hm : Alt.ctorAlt info k h ∈ (coalAlts alts).toList)
    : ∃ k₀, Alt.ctorAlt info k₀ h ∈ alts.toList ∧ k = Code.coal (fun _ => 0) (fun _ => 0) k₀ := by
  simp only [coalAlts, Array.toList_map, List.mem_map] at hm
  obtain ⟨a, ha, he⟩ := hm
  cases a with
  | ctorAlt info' k' h' =>
    simp only [Alt.updateCode, Alt.getCode, Alt.ctorAlt.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k', ha, rfl⟩
  | default k' => simp [Alt.updateCode] at he
  | alt _ _ _ h' => nomatch h'

theorem mem_coalAlts_default
    {alts : Array (Alt .impure)} {k : Code .impure} (hm : Alt.default k ∈ (coalAlts alts).toList)
    : ∃ k₀, Alt.default k₀ ∈ alts.toList ∧ k = Code.coal (fun _ => 0) (fun _ => 0) k₀ := by
  simp only [coalAlts, Array.toList_map, List.mem_map] at hm
  obtain ⟨a, ha, he⟩ := hm
  cases a with
  | ctorAlt info' k' h' => simp [Alt.updateCode] at he
  | default k' =>
    simp only [Alt.updateCode, Alt.getCode, Alt.default.injEq] at he
    subst he
    exact ⟨k', ha, rfl⟩
  | alt _ _ _ h' => nomatch h'

theorem hyg_alt
    {c : Cases .impure} (h : Code.Hygienic (.cases c)) {a : Alt .impure} (ha : a ∈ c.alts.toList)
    : Code.Hygienic a.getCode :=
  h.alt (Array.mem_toList_iff.1 ha)

/-- The body of a join point has disjoint contexts. -/
theorem bodyDisj {ji : JInfoTok} (hwf : ji.WF)
    : ∀ y, (ji.bodyCtx y).isSome → ji.bodyTokCtx.toks y = none := by
  obtain ⟨-, hps, -, hk, htk, -, -⟩ := hwf
  have hctx : ∀ y, (ji.ctx y).isSome → ji.toks y = none := fun y hy => by
    cases h : ji.toks y with
    | none => rfl
    | some ti => rw [(htk y ti h).1] at hy; cases hy
  have hbp
      : ∀ y,
        (ji.ctx.bindParams ji.backs ji.params.toList y).isSome → ji.toks y = none := fun y hy => by
    grind [RcCtx.bindParams_not_mem]
  intro y hy
  cases hK : ji.kind with
  | normal => simp only [JInfoTok.bodyCtx, JInfoTok.bodyTokCtx, hK] at hy ⊢; exact hbp y hy
  | reset G =>
    simp only [JInfoTok.KindOk, hK] at hk
    obtain ⟨t, f, hp, hne, -⟩ := hk
    simp only [JInfoTok.bodyCtx, JInfoTok.bodyTokCtx, hK, hp] at hy ⊢
    have ht := hps t (by simp [hp])
    have hf := hps f (by simp [hp])
    by_cases e : y = f.fvarId
    · subst e; simp [Ne.symm hne, hf.2]
    · have hy' : (ji.ctx y).isSome := by simpa [RcCtx.bind, RcCtx.set, e] using hy
      have hyt : y ≠ t.fvarId := fun e' => by rw [e', ht.1] at hy'; cases hy'
      simp [hyt, hctx y hy']
  | reuse =>
    simp only [JInfoTok.KindOk, hK] at hk
    obtain ⟨r, hp, -⟩ := hk
    simp only [JInfoTok.bodyCtx, JInfoTok.bodyTokCtx, hK, hp] at hy ⊢
    by_cases e : y = r.fvarId
    · subst e; exact (hps r (by simp [hp])).2
    · exact hctx y (by simpa [RcCtx.bind, RcCtx.set, e] using hy)

theorem SimInv.fresh
    {Γ : RcCtx} {X : TokCtx} {c : Code .impure}
    (hd : ∀ x, (Γ x).isSome → X.toks x = none) (hyg : Code.Hygienic c)
    : SimInv Γ X c (fun _ => 0) (fun _ => 0) :=
  ⟨hd, hyg, fun x hx => by simp [Touched] at hx⟩

@[simp]
theorem extra_zero_zero (c : Code .impure)
    : Code.extra (fun _ => 0) (fun _ => 0) c = fun _ => 0 := by
  funext x; simp [Code.extra]

/-- The premise of the `inc` rule on the mode. -/
def IncMode (i : VarInfo) (n : Nat) (check : Bool) (m : Mode) : Prop :=
  match i.mode with
  | .obj n' _ b => m = .obj (n' + n) false b
  | .persistent => m = .persistent
  | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
  | .token => False

theorem incMode_skip
    {i : VarInfo} {n a d : Nat} {chk : Bool} {m : Mode} (hm : IncMode i n chk m) (hn : 0 < n)
    : addI (n + a + d) i = addI (a + d) { i with mode := m } := by
  rcases i with ⟨mi, ty, c⟩
  cases mi <;> simp only [IncMode] at hm
  · obtain ⟨-, -, rfl⟩ := hm; simp [addI, addInfo]
  · grind [addI, addInfo]
  · subst hm; simp [addI, addInfo]

theorem incMode_emit {i : VarInfo} {n a d : Nat} {chk : Bool} {m : Mode} (hm : IncMode i n chk m)
    : ∃ m',
      IncMode (addI d i) (n + a) chk m'
        ∧ { addI d i with mode := m' } = addI (a + d) { i with mode := m } := by
  rcases i with ⟨mi, ty, c⟩
  cases mi <;> simp only [IncMode] at hm
  · grind [addI, addInfo, IncMode]
  · grind [IncMode, addI, addInfo]
  · grind [addI, addInfo, IncMode]

theorem incMode_props {i : VarInfo} {n : Nat} {chk : Bool} {m : Mode} (hm : IncMode i n chk m)
    : ¬({ i with mode := m } : VarInfo).IsExcl ∧ m ≠ .token := by
  grind [IncMode, VarInfo.IsExcl]

section
variable {I D : FVarId → Nat} {k : Code .impure}
@[simp]
theorem extra_let (decl : LetDecl .impure) : Code.extra I D (.let decl k) = Code.extra I D k := rfl
@[simp]
theorem extra_letValues (rs : Array (Param .impure)) (f : Name) (as : Array (Arg .impure))
    (h : Purity.impure = .impure)
    : Code.extra I D (.letValues rs f as k h) = Code.extra I D k := rfl
@[simp]
theorem extra_jp (decl : FunDecl .impure) : Code.extra I D (.jp decl k) = Code.extra I D k := rfl
@[simp]
theorem extra_oset (x : FVarId) (j : Nat) (y : Arg .impure) (h : Purity.impure = .impure)
    : Code.extra I D (.oset x j y k h) = Code.extra I D k :=
  rfl
@[simp]
theorem extra_uset (x : FVarId) (j : Nat) (y : FVarId) (h : Purity.impure = .impure)
    : Code.extra I D (.uset x j y k h) = Code.extra I D k :=
  rfl
@[simp]
theorem extra_sset (x : FVarId) (j o : Nat) (y : FVarId) (ty : Expr) (h : Purity.impure = .impure)
    : Code.extra I D (.sset x j o y ty k h) = Code.extra I D k :=
  rfl
@[simp]
theorem extra_setTag (x : FVarId) (j : Nat) (h : Purity.impure = .impure)
    : Code.extra I D (.setTag x j k h) = Code.extra I D k :=
  rfl
@[simp]
theorem extra_del (x : FVarId) (h : Purity.impure = .impure)
    : Code.extra I D (.del x k h) = Code.extra I D k :=
  rfl
@[simp]
theorem extra_cases (c : Cases .impure) : Code.extra I D (.cases c) = fun _ => 0 :=
  extra_zero (fun _ => rfl) (fun _ => rfl)
@[simp]
theorem extra_jmp (j : FVarId) (as : Array (Arg .impure))
    : Code.extra I D (.jmp j as) = fun _ => 0 :=
  extra_zero (fun _ => rfl) (fun _ => rfl)
@[simp]
theorem extra_return (x : FVarId) : Code.extra I D (.return x) = fun _ => 0 :=
  extra_zero (fun _ => rfl) (fun _ => rfl)
@[simp]
theorem extra_returnValues (as : Array (Arg .impure)) (h : Purity.impure = .impure)
    : Code.extra I D (.returnValues as h) = fun _ => 0 :=
  extra_zero (fun _ => rfl) (fun _ => rfl)
@[simp]
theorem extra_unreach (ty : Expr) : Code.extra I D (.unreach ty) = fun _ => 0 :=
  extra_zero (fun _ => rfl) (fun _ => rfl)
end

end Lean.Compiler.LCNF.CoalSpec
