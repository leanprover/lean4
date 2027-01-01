module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CasesTypes
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.WpTypesEq
import all Lean.Compiler.LCNF.Basic

/-!
Structural facts about `Code.ImpureTypedInv`: liveness is monotone in the liveness of the join points,
and before `inferBorrow` the typing is monotone in its contexts (`Code.ImpureTypedInv.mono`). A context
`K'` is weaker than `K` (`KCtx.Le`) if it agrees with `K` except that it may forget the refinement
of a discriminant by a constructor and may forget variables that the code does not read. The
ownership of variables (`KInfo.unowned`) only matters from `inferBorrow` on.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-! ## Liveness -/

/--
The join point step of the read sets: the reads of the join points after a join point declaration,
for reads `R` of join points and bodies that are included in each other.
-/
theorem jpReads_le
    {R : (FVarId → FVarId → Prop) → Code .impure → FVarId → Prop} {JL JL' : FVarId → FVarId → Prop}
    {j : FVarId} {ps : Array (Param .impure)} {b b' : Code .impure}
    (hJ : ∀ j y, JL' j y → JL j y) (hb : ∀ y, R JL' b' y → R JL b y)
    (j' y : FVarId)
    : (if j' = j then R JL' b' y ∧ y ∉ ps.toList.map (·.fvarId) else JL' j' y)
      → if j' = j then R JL b y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y := by
  grind

mutual

/-- A variable that code reads is free in it or read by a join point that it jumps to. -/
theorem Code.LiveIn.fv_or {JL : FVarId → FVarId → Prop}
    : ∀ (c : Code .impure) (y : FVarId),
      Code.LiveIn JL c y → Code.fv c y ∨ ∃ j, Code.jfv c j ∧ JL j y
  | .let decl k, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | ⟨hne, h⟩
    · exact .inl (.inl h)
    · exact (Code.LiveIn.fv_or k y h).imp (fun h => .inr ⟨hne, h⟩) id
  | .letValues ps _ args k _, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | ⟨hnp, h⟩
    · exact .inl (.inl h)
    · exact (Code.LiveIn.fv_or k y h).imp (fun h => .inr ⟨hnp, h⟩) id
  | .jp ⟨j, _, ps, _, b⟩ k, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases Code.LiveIn.fv_or k y h with h | ⟨j', hj', h⟩
    · exact .inl (.inr h)
    · by_cases hj : j' = j
      · simp only [hj, ↓ reduceIte] at h
        rcases Code.LiveIn.fv_or b y h.1 with h' | ⟨j'', hj'', h'⟩
        · exact .inl (.inl ⟨h.2, h'⟩)
        · exact .inr ⟨j'', .inl hj'', h'⟩
      · simp only [hj, ↓ reduceIte] at h
        exact .inr ⟨j', .inr ⟨hj, hj'⟩, h⟩
  | .jmp j as, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h
    · exact .inr ⟨j, rfl, h⟩
    · exact .inl h
  | .cases ⟨_, _, d, ⟨alts⟩⟩, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (Alts.LiveIn.fv_or alts y h).imp .inr id
  | .return x, y, h =>
    .inl h
  | .returnValues args _, y, h =>
    .inl h
  | .unreach _, _, h =>
    h.elim
  | .sset x _ _ z _ k _, y, h
  | .uset x _ z k _, y, h => by
    simp only [Code.LiveIn] at h
    simp only [Code.fv, Code.jfv]
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (Code.LiveIn.fv_or k y h).imp (fun h => .inr (.inr h)) id
  | .oset .., _, h
  | .setTag .., _, h
  | .inc .., _, h
  | .dec .., _, h
  | .del .., _, h
  | .fun .., _, h => by
    simp only [Code.LiveIn] at h

theorem Alts.LiveIn.fv_or {JL : FVarId → FVarId → Prop}
    : ∀ (alts : List (Alt .impure)) (y : FVarId),
      Alts.LiveIn JL alts y → Alts.fv alts y ∨ ∃ j, Alts.jfv alts j ∧ JL j y
  | [], _, h => h.elim
  | .ctorAlt _ k _ :: alts, y, h
  | .default k :: alts, y, h
  | .alt _ _ k _ :: alts, y, h => by
    simp only [Alts.LiveIn] at h
    simp only [Alts.fv, Alts.jfv]
    rcases h with h | h
    · exact (Code.LiveIn.fv_or k y h).imp .inl fun ⟨j, hj, h⟩ => ⟨j, .inl hj, h⟩
    · exact (Alts.LiveIn.fv_or alts y h).imp .inr fun ⟨j, hj, h⟩ => ⟨j, .inr hj, h⟩

end

mutual

/-- Liveness only depends on the join points that the code jumps to. -/
theorem Code.LiveIn.congr {JL JL' : FVarId → FVarId → Prop}
    : ∀ (c : Code .impure),
      (∀ j, Code.jfv c j → ∀ z, JL j z → JL' j z) → ∀ y, Code.LiveIn JL c y → Code.LiveIn JL' c y
  | .let decl k, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.LiveIn.congr k (fun j hj => hJ j hj) y))
  | .letValues ps _ args k _, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.LiveIn.congr k (fun j hj => hJ j hj) y))
  | .jp ⟨j, _, ps, _, b⟩ k, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    refine Code.LiveIn.congr k (fun j' hj' z hz => ?_) y h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.LiveIn.congr b (fun j'' hj'' => hJ j'' (.inl hj'')) z hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' (.inr ⟨hj, hj'⟩) z hz
  | .jmp j as, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    exact h.imp_left (hJ j rfl y)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    exact h.imp_right (Alts.LiveIn.congr alts hJ y)
  | .return x, _, y, h =>
    h
  | .returnValues _ _, _, _, h =>
    h
  | .unreach _, _, _, h =>
    h
  | .sset x _ _ _ _ k _, hJ, y, h
  | .uset x _ _ k _, hJ, y, h => by
    simp only [Code.LiveIn] at h ⊢
    exact h.imp_right (Code.LiveIn.congr k hJ y)
  | .oset .., _, _, h
  | .setTag .., _, _, h
  | .inc .., _, _, h
  | .dec .., _, _, h
  | .del .., _, _, h
  | .fun .., _, _, h => by
    simp only [Code.LiveIn] at h

theorem Alts.LiveIn.congr {JL JL' : FVarId → FVarId → Prop}
    : ∀ (alts : List (Alt .impure)),
      (∀ j, Alts.jfv alts j → ∀ z, JL j z → JL' j z)
        → ∀ y, Alts.LiveIn JL alts y → Alts.LiveIn JL' alts y
  | [], _, _, h => h
  | .ctorAlt _ k _ :: alts, hJ, y, h
  | .default k :: alts, hJ, y, h
  | .alt _ _ k _ :: alts, hJ, y, h => by
    simp only [Alts.LiveIn] at h ⊢
    exact h.imp (Code.LiveIn.congr k (fun j hj => hJ j (.inl hj)) y)
      (Alts.LiveIn.congr alts (fun j hj => hJ j (.inr hj)) y)

end

theorem Code.LiveIn.mono {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL' j y → JL j y)
    (c : Code .impure) (y : FVarId) : Code.LiveIn JL' c y → Code.LiveIn JL c y :=
  Code.LiveIn.congr c (fun j _ z => hJ j z) y

theorem Alts.LiveIn.mono {JL JL' : FVarId → FVarId → Prop} (hJ : ∀ j y, JL' j y → JL j y)
    (alts : List (Alt .impure)) (y : FVarId) : Alts.LiveIn JL' alts y → Alts.LiveIn JL alts y :=
  Alts.LiveIn.congr alts (fun j _ z => hJ j z) y

theorem Code.liveIn_cases (JL : FVarId → FVarId → Prop) (cs : Cases .impure) (y : FVarId)
    : Code.LiveIn JL (.cases cs) y ↔ y = cs.discr ∨ ∃ a ∈ cs.alts, Code.LiveIn JL a.getCode y := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.LiveIn, Alts.liveIn_iff, Cases.alts, Cases.discr, List.mem_toArray]

theorem Alts.hasLet_iff (p : LetValue .impure → Prop) (alts : List (Alt .impure))
    : Alts.HasLet p alts ↔ ∃ a ∈ alts, Code.HasLet p a.getCode := by
  induction alts with
  | nil => simp [Alts.HasLet]
  | cons a alts ih => cases a <;> simp [Alts.HasLet, Alt.getCode, ih]

theorem Code.hasLet_cases (p : LetValue .impure → Prop) (cs : Cases .impure)
    : Code.HasLet p (.cases cs) ↔ ∃ a ∈ cs.alts, Code.HasLet p a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.HasLet, Alts.hasLet_iff, Cases.alts, List.mem_toArray]

theorem Code.hasLet_jp (p : LetValue .impure → Prop) (decl : FunDecl .impure) (k : Code .impure)
    : Code.HasLet p (.jp decl k) ↔ Code.HasLet p decl.value ∨ Code.HasLet p k := by
  cases decl; exact Iff.rfl

mutual

theorem Code.resetTarget_iff_hasLet
    : ∀ (c : Code .impure) (x : FVarId),
      Code.ResetTarget c x ↔ Code.HasLet (fun v => ∃ n h, v = .reset n x h) c
  | .let _ k, x => by simp only [Code.ResetTarget, Code.HasLet, Code.resetTarget_iff_hasLet k x]
  | .jp ⟨_, _, _, _, b⟩ k, x => by
    simp only [Code.ResetTarget, Code.HasLet, Code.resetTarget_iff_hasLet b x,
      Code.resetTarget_iff_hasLet k x]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => by
    simp only [Code.ResetTarget, Code.HasLet, Alts.resetTarget_iff_hasLet alts x]
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x
  | .letValues _ _ _ k _, x => by
    simp only [Code.ResetTarget, Code.HasLet, Code.resetTarget_iff_hasLet k x]
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    simp only [Code.ResetTarget, Code.HasLet]

theorem Alts.resetTarget_iff_hasLet
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      Alts.ResetTarget alts x ↔ Alts.HasLet (fun v => ∃ n h, v = .reset n x h) alts
  | [], _ => by simp only [Alts.ResetTarget, Alts.HasLet]
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x => by
    simp only [Alts.ResetTarget, Alts.HasLet, Code.resetTarget_iff_hasLet k x,
      Alts.resetTarget_iff_hasLet alts x]

end

mutual

/-- Code whose instructions satisfy `H` has no `let` value satisfying `p` that `H` excludes. -/
theorem Code.AllH.not_hasLet
    {H : Head → Prop} {p : LetValue .impure → Prop}
    (hp : ∀ d : LetDecl .impure, H (.let d) → ¬ p d.value)
    : ∀ {c : Code .impure}, Code.AllH H c → ¬ Code.HasLet p c
  | .let _ _, h, hl => hl.elim (hp _ h.1) (Code.AllH.not_hasLet hp h.2)
  | .jp ⟨_, _, _, _, _⟩ _, h, hl =>
    hl.elim (Code.AllH.not_hasLet hp h.2.1) (Code.AllH.not_hasLet hp h.2.2)
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, hl =>
    Alts.AllH.not_hasLet hp h.2 hl
  | .oset .., h, hl
  | .uset .., h, hl
  | .sset .., h, hl
  | .setTag .., h, hl
  | .inc .., h, hl
  | .dec .., h, hl
  | .del .., h, hl
  | .letValues .., h, hl =>
    Code.AllH.not_hasLet hp h.2 hl
  | .jmp .., _, hl
  | .return .., _, hl
  | .returnValues .., _, hl
  | .unreach .., _, hl
  | .fun .., _, hl =>
    hl

theorem Alts.AllH.not_hasLet
    {H : Head → Prop} {p : LetValue .impure → Prop}
    (hp : ∀ d : LetDecl .impure, H (.let d) → ¬ p d.value)
    : ∀ {alts : List (Alt .impure)}, Alts.All (Head.lift H) alts → ¬ Alts.HasLet p alts
  | [], _, hl => hl
  | .ctorAlt .. :: _, h, hl
  | .default _ :: _, h, hl
  | .alt .. :: _, h, hl =>
    hl.elim (Code.AllH.not_hasLet hp h.1) (Alts.AllH.not_hasLet hp h.2)

end

/-- Code without `reset`s has no `reset` targets. -/
theorem Code.LetValuesNoMemory.not_resetTarget
    {c : Code .impure} (h : Code.LetValuesNoMemory c) (y : FVarId)
    : ¬ Code.ResetTarget c y := by
  rw [Code.resetTarget_iff_hasLet]
  exact Code.AllH.not_hasLet
    (fun d hd ⟨_, _, he⟩ => by simp only [Head.LetValuesNoMemory, he, LetValue.NoMemory] at hd)
    h

/-! ## The typing of alternatives -/

/-- The typing of a single alternative of a `cases` on `d`, as in `Alts.ImpureTypedInv`. -/
def Alt.ImpureTypedInv
    (st : ImpureStage) (S : Sigs) (R : FVarId → Prop) (retTy : Expr) (rl? : Option ResultLayout)
    (JK : JPreCtx) (K : KCtx) (E : FVarId → Prop) (d : FVarId) (rf : Bool)
    : Alt .impure → Prop
  | .ctorAlt info k _ =>
    Code.ImpureTypedInv st S R retTy rl? JK (if rf then K.refine d info else K) E k
  | .default k => Code.ImpureTypedInv st S R retTy rl? JK K E k
  | .alt .. => False

theorem Alts.impureTypedInv_iff
    {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
    (alts : List (Alt .impure))
    : Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts
      ↔ ∀ a ∈ alts, Alt.ImpureTypedInv st S R retTy rl? JK K E d rf a := by
  induction alts with
  | nil => simp [Alts.ImpureTypedInv]
  | cons a alts ih => cases a <;> simp [Alts.ImpureTypedInv, Alt.ImpureTypedInv, ih]

theorem Code.impureTypedInv_cases
    {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
    (cs : Cases .impure)
    : Code.ImpureTypedInv st S R retTy rl? JK K E (.cases cs)
      ↔ (st.casesNonempty → cs.alts.toList ≠ [])
        ∧ ∃ i,
          K cs.discr = some i ∧ i.kind ≠ .token ∧ ¬ IsIgnoredTy i.ty
            ∧ CasesTyAgree i.ty (mkConst cs.typeName) ∧ ¬ IsIgnoredTy (mkConst cs.typeName)
            ∧ ∀ a ∈ cs.alts,
              Alt.ImpureTypedInv st S R retTy rl? JK K
                (fun _ => False)
                cs.discr (! CastsDiscr i.ty cs.typeName) a := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.ImpureTypedInv, Alts.impureTypedInv_iff, Cases.alts, Cases.discr, Cases.typeName,
    List.mem_toArray]

/-! ## Types -/

theorem Code.impureTypesKnown_cases (cs : Cases .impure)
    : Code.ImpureTypesKnown (.cases cs)
      ↔ KnownImpureTy cs.resultType ∧ ∀ a ∈ cs.alts, Code.ImpureTypesKnown a.getCode :=
  Code.all_cases cs

/-! ## Resets and reuses -/

/-- The condition of `Alts.ResetsRef` on one alternative. -/
def Alt.ResetsRef (A : FVarId → CtorInfo → Prop) (d : FVarId) : Alt .impure → Prop
  | .ctorAlt info k _ => Code.ResetsRef (fun y i => (y = d ∧ i = info) ∨ A y i) k
  | .default k | .alt _ _ k _ => Code.ResetsRef A k

theorem Alts.resetsRef_iff {A : FVarId → CtorInfo → Prop} {d : FVarId} (alts : List (Alt .impure))
    : Alts.ResetsRef A d alts ↔ ∀ a ∈ alts, Alt.ResetsRef A d a := by
  induction alts with
  | nil => simp [Alts.ResetsRef]
  | cons a alts ih => cases a <;> simp [Alts.ResetsRef, Alt.ResetsRef, ih]

theorem Code.resetsRef_cases {A : FVarId → CtorInfo → Prop} (cs : Cases .impure)
    : Code.ResetsRef A (.cases cs) ↔ ∀ a ∈ cs.alts, Alt.ResetsRef A cs.discr a := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.ResetsRef, Alts.resetsRef_iff, Cases.alts, List.mem_toArray]
  rfl

theorem Alts.reuseSizes_iff {T : FVarId → Nat → Prop} (alts : List (Alt .impure))
    : Alts.ReuseSizes T alts ↔ ∀ a ∈ alts, Code.ReuseSizes T a.getCode := by
  induction alts with
  | nil => simp [Alts.ReuseSizes]
  | cons a alts ih => cases a <;> simp [Alts.ReuseSizes, ih, Alt.getCode]

theorem Code.reuseSizes_cases {T : FVarId → Nat → Prop} (cs : Cases .impure)
    : Code.ReuseSizes T (.cases cs) ↔ ∀ a ∈ cs.alts, Code.ReuseSizes T a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.ReuseSizes, Alts.reuseSizes_iff, Cases.alts, List.mem_toArray]

mutual

theorem Code.ReuseSizes.mono {T T' : FVarId → Nat → Prop} (hT : ∀ y n, T' y n → T y n)
    : ∀ {c : Code .impure}, Code.ReuseSizes T c → Code.ReuseSizes T' c
  | .let decl k, h => by
    refine ⟨
      fun w info u as h' hv n hn => h.1 w info u as h' hv n (hT w n hn),
      Code.ReuseSizes.mono (c := k) ?_ h.2
    ⟩
    intro y n
    cases hv : decl.value <;> simp only [LetValue.addToken]
      <;> first | exact hT y n | exact Or.imp_right (hT y n)
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.ReuseSizes.mono (c := b) hT h.1, Code.ReuseSizes.mono (c := k) hT h.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.ReuseSizes.mono hT h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.ReuseSizes.mono (c := k) hT h
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.ReuseSizes.mono {T T' : FVarId → Nat → Prop} (hT : ∀ y n, T' y n → T y n)
    : ∀ {alts : List (Alt .impure)}, Alts.ReuseSizes T alts → Alts.ReuseSizes T' alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h =>
    ⟨Code.ReuseSizes.mono (c := k) hT h.1, Alts.ReuseSizes.mono (alts := alts) hT h.2⟩

end

mutual

/-- Code without `reuse`s has the sizes of its `reuse`s. -/
theorem Code.reuseSizes_of_letValuesNoMemory {T : FVarId → Nat → Prop}
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ReuseSizes T c
  | .let decl k, h => ⟨
    fun _ _ _ _ _ hv => by
      have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.reuseSizes_of_letValuesNoMemory (c := k) h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h => ⟨
    Code.reuseSizes_of_letValuesNoMemory (c := b) h.2.1,
    Code.reuseSizes_of_letValuesNoMemory (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.reuseSizes_of_letValuesNoMemory (alts := alts) h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.reuseSizes_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.reuseSizes_of_letValuesNoMemory {T : FVarId → Nat → Prop}
    : ∀ {alts : List (Alt .impure)}, Alts.LetValuesNoMemory alts → Alts.ReuseSizes T alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.reuseSizes_of_letValuesNoMemory (c := k) h.1,
    Alts.reuseSizes_of_letValuesNoMemory (alts := alts) h.2
  ⟩

end

/-! ## Weaker contexts -/

/--
`i'` agrees with `i` up to ownership and the known constructor. If `u` holds, `i'` may forget that
a refinement by a constructor without fields made `i` a non-pointer (`KCtx.refine`).
-/
def KInfo.Le (i i' : KInfo) (u : Bool := false) : Prop :=
  i'.ty = i.ty ∧ (i'.kind = i.kind ∨ u ∧ i.kind = .nonref ∧ i'.kind ≠ .nonref ∧ i'.kind ≠ .token)

/-- `K'` is weaker than `K`: it may forget the variables `Z` and weakens the others. -/
def KCtx.Le (Z : FVarId → Prop) (K K' : KCtx) (u : Bool := false) : Prop :=
  ∀ x,
    (K x = none → K' x = none) ∧ (∀ i', K' x = some i' → ∃ i, K x = some i ∧ KInfo.Le i i' u)
      ∧ (∀ i, K x = some i → K' x = none → Z x)

/-- `JK'` knows the same join points as `JK`, whose bodies read fewer variables. -/
def JPreCtx.Le (JK JK' : JPreCtx) : Prop :=
  ∀ j,
    (JK j = none ↔ JK' j = none)
      ∧ ∀ jp jp',
        JK j = some jp → JK' j = some jp' → jp'.params = jp.params ∧ ∀ y, jp'.live y → jp.live y

section
variable {u : Bool}

theorem KInfo.Le.refl (i : KInfo) : KInfo.Le i i u := ⟨rfl, .inl rfl⟩

theorem KInfo.Le.kind_ne_token {i i' : KInfo} (h : KInfo.Le i i' u) (hi : i.kind ≠ .token)
    : i'.kind ≠ .token := by
  rcases h.2 with hk | ⟨-, -, -, hk⟩
  · rw [hk]; exact hi
  · exact hk

theorem KInfo.Le.kind_of_ne_nonref {i i' : KInfo} (h : KInfo.Le i i' u) (hi : i.kind ≠ .nonref)
    : i'.kind = i.kind := by
  rcases h.2 with hk | ⟨-, hk, -⟩
  · exact hk
  · exact absurd hk hi

theorem KInfo.Le.nonref_of_nonref {i i' : KInfo} (h : KInfo.Le i i' u) (hi : i'.kind = .nonref)
    : i.kind = .nonref := by
  rcases h.2 with hk | ⟨-, -, hk, -⟩
  · rw [← hk]; exact hi
  · exact absurd hi hk

theorem KInfo.Le.token_of_token {i i' : KInfo} (h : KInfo.Le i i' u) (hi : i.kind = .token)
    : i'.kind = .token :=
  (h.kind_of_ne_nonref (by rw [hi]; decide)).trans hi

/-- A non-pointer stays one, or becomes a possible pointer if a refinement is forgotten. -/
theorem KInfo.Le.nonPtr {i i' : KInfo} (h : KInfo.Le i i' u) (hi : i.kind = .nonref)
    : i'.kind = .nonref ∨ i'.kind = .obj ∨ i'.kind = .persistent := by
  rcases h.2 with hk | ⟨-, -, hk, hk'⟩
  · exact .inl (hk.trans hi)
  · cases h' : i'.kind <;> simp_all

theorem KCtx.Le.refl (Z : FVarId → Prop) (K : KCtx) : KCtx.Le Z K K u := fun x =>
  ⟨id, fun i' h => ⟨i', h, KInfo.Le.refl i'⟩, fun i h h' => by rw [h] at h'; cases h'⟩

theorem KCtx.Le.get
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    {x : FVarId} {i : KInfo} (hx : K x = some i) (hz : ¬ Z x)
    : ∃ i', K' x = some i' ∧ KInfo.Le i i' u := by
  cases h' : K' x with
  | none => exact absurd ((h x).2.2 i hx h') hz
  | some i' =>
    obtain ⟨i₀, h₀, hle⟩ := (h x).2.1 i' h'
    rw [hx] at h₀
    cases h₀
    exact ⟨i', rfl, hle⟩

theorem KCtx.Le.get_none
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u) {x : FVarId} (hx : K x = none)
    : K' x = none :=
  (h x).1 hx

theorem KCtx.set_apply (K : KCtx) (x : FVarId) (o : Option KInfo) (y : FVarId)
    : K.set x o y = if y = x then o else K y :=
  rfl

theorem KCtx.set_self {K : KCtx} {x : FVarId} {i : KInfo} (h : K x = some i)
    : K.set x (some i) = K := by
  funext y
  by_cases hy : y = x <;> simp [KCtx.set_apply, hy, h]

theorem KCtx.Le.set
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    (x : FVarId)
    {i i' : KInfo} (hi : KInfo.Le i i' u)
    : KCtx.Le (fun y => Z y ∧ y ≠ x) (K.set x (some i)) (K'.set x (some i')) u := by
  intro y
  by_cases hy : y = x
  · subst hy
    refine ⟨fun h => ?_, fun j hj => ?_, fun j _ hn => ?_⟩
      <;> simp only [KCtx.set_apply, ↓ reduceIte] at *
    · cases h
    · cases hj; exact ⟨i, rfl, hi⟩
    · cases hn
  · simp only [KCtx.set_apply, hy, ↓ reduceIte]
    exact ⟨(h y).1, (h y).2.1, fun i hy' hn => ⟨(h y).2.2 i hy' hn, hy⟩⟩

theorem KCtx.Le.mono_Z
    {Z Z' : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u) (hZ : ∀ x, Z x → Z' x)
    : KCtx.Le Z' K K' u := fun x =>
  ⟨(h x).1, (h x).2.1, fun i hx hn => hZ x ((h x).2.2 i hx hn)⟩

theorem KCtx.Le.set'
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    (x : FVarId)
    {i i' : KInfo} (hi : KInfo.Le i i' u)
    : KCtx.Le Z (K.set x (some i)) (K'.set x (some i')) u :=
  (h.set x hi).mono_Z fun _ hx => hx.1

theorem KCtx.Le.bind
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    (x : FVarId) (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (o o' : Prop)
    : KCtx.Le (fun y => Z y ∧ y ≠ x) (K.bind x ty kind ctor? o) (K'.bind x ty kind ctor? o') u :=
  h.set x ⟨rfl, .inl rfl⟩

theorem KCtx.Le.bindParams {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    : ∀ ps : List (Param .impure),
      KCtx.Le (fun y => Z y ∧ y ∉ ps.map (·.fvarId)) (K.bindParams ps) (K'.bindParams ps) u
  | [] => h.mono_Z fun x hx => ⟨hx, by simp⟩
  | p :: ps => by
    simp only [KCtx.bindParams]
    exact ((h.bind p.fvarId p.type .obj none p.borrow p.borrow).bindParams ps).mono_Z fun x hx =>
      ⟨hx.1.1, by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hx.1.2, hx.2⟩⟩

/-- The info of `d` after refining it by `info`, if its kind is not `nonref`. -/
def KInfo.refine (i : KInfo) (info : CtorInfo) : KInfo := {
  i with
  kind := if info.isRef then i.kind else .nonref
  ctor? := i.ctor?.or (some info)
}

theorem KCtx.refine_eq (K : KCtx) (d : FVarId) (info : CtorInfo)
    : K.refine d info
      = match K d with
        | some i => if i.kind = .nonref then K else K.set d (some (i.refine info))
        | none => K := by
  cases hK : K d with
  | none => simp only [KCtx.refine, hK]
  | some i => cases hk : i.kind <;> simp [KCtx.refine, KInfo.refine, hK, hk]

theorem KCtx.Projectable.bind
    {K : KCtx} {y x : FVarId} (h : K.Projectable y) (hx : K x = none)
    (ty : Expr) (kind : RcKind) (ctor? : Option CtorInfo) (u : Prop)
    : (K.bind x ty kind ctor? u).Projectable y := by
  obtain ⟨i, hi, hk⟩ := h
  have hne : y ≠ x := by rintro rfl; rw [hi] at hx; cases hx
  exact ⟨i, by simp [KCtx.bind, KCtx.set_apply, hne, hi], hk⟩

theorem KCtx.Projectable.refine {K : KCtx} {y d : FVarId} (h : K.Projectable y) (info : CtorInfo)
    : (K.refine d info).Projectable y := by
  obtain ⟨i, hi, hk, ho, hig⟩ := h
  rw [KCtx.refine_eq]
  cases hK : K d with
  | none => exact ⟨i, hi, hk, ho, hig⟩
  | some i' =>
    simp only
    split
    · exact ⟨i, hi, hk, ho, hig⟩
    · by_cases hy : y = d
      · subst hy
        rw [hi] at hK
        cases hK
        refine ⟨i.refine info, by simp [KCtx.set_apply], ?_, ho, hig⟩
        simp only [KInfo.refine]
        split <;> simp [hk]
      · exact ⟨i, by simp [KCtx.set_apply, hy, hi], hk, ho, hig⟩

theorem KCtx.Le.refine
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u) (d : FVarId) (info : CtorInfo)
    : KCtx.Le Z (K.refine d info) (K'.refine d info) u := by
  rw [KCtx.refine_eq, KCtx.refine_eq]
  cases hd : K d with
  | none => simp only [h.get_none hd]; exact h
  | some i =>
    cases hd' : K' d with
    | none =>
      have hz := (h d).2.2 i hd hd'
      simp only
      split
      · exact h
      · intro y
        by_cases hy : y = d
        · subst hy
          simp only [KCtx.set_apply, ↓ reduceIte, hd', reduceCtorEq, false_implies, forall_const,
            true_and, implies_true]
          exact fun _ _ => hz
        · simp only [KCtx.set_apply, hy, ↓ reduceIte]; exact h y
    | some i' =>
      obtain ⟨i₀, h₀, hle⟩ := (h d).2.1 i' hd'
      rw [hd] at h₀
      cases h₀
      simp only
      by_cases hk : i.kind = .nonref <;> by_cases hk' : i'.kind = .nonref
        <;> simp only [hk, hk', ↓ reduceIte]
      · exact h
      · rw [← KCtx.set_self hd]
        refine h.set' d ⟨hle.1, ?_⟩
        rcases hle.2 with hk'' | ⟨hu, -, -, ht⟩
        · exact absurd (hk''.trans hk) hk'
        · simp only [KInfo.refine]
          split
          · exact .inr ⟨hu, hk, hk', ht⟩
          · exact .inl (hk.symm ▸ rfl)
      · exact absurd (hle.nonref_of_nonref hk') hk
      · have hkk := hle.kind_of_ne_nonref hk
        exact h.set' d ⟨hle.1, .inl (by simp only [KInfo.refine, hkk])⟩

/-- Forgetting the refinement of `d` by `info` weakens the context. -/
theorem KCtx.Le.refine_left
    (Z : FVarId → Prop)
    (K : KCtx) (d : FVarId)
    (info : CtorInfo) (hd : ∀ i, K d = some i → i.kind ≠ .token)
    : KCtx.Le Z (K.refine d info) K true := by
  rw [KCtx.refine_eq]
  cases hk : K d with
  | none => exact KCtx.Le.refl Z K
  | some i =>
    simp only
    split
    · exact KCtx.Le.refl Z K
    · rename_i hkn
      have :=
        (KCtx.Le.refl Z K (u := true)).set' d (i := i.refine info) (i' := i) ⟨
          rfl,
          by
            simp only [KInfo.refine]
            split
            · exact .inl rfl
            · exact .inr ⟨by decide, rfl, hkn, hd i hk⟩
        ⟩
      rwa [KCtx.set_self hk] at this

theorem JPreCtx.Le.refl (JK : JPreCtx) : JPreCtx.Le JK JK := fun j =>
  ⟨Iff.rfl, fun jp jp' h h' => by rw [h] at h'; cases h'; exact ⟨rfl, fun _ => id⟩⟩

theorem JPreCtx.Le.live
    {JK JK' : JPreCtx} (h : JPreCtx.Le JK JK') (j y : FVarId) (hl : JK'.live j y)
    : JK.live j y := by
  obtain ⟨jp', hj', hy⟩ := hl
  cases hj : JK j with
  | none => rw [(h j).1.1 hj] at hj'; cases hj'
  | some jp => exact ⟨jp, hj, ((h j).2 jp jp' hj hj').2 y hy⟩

theorem JPreCtx.Le.get
    {JK JK' : JPreCtx} (h : JPreCtx.Le JK JK') {j : FVarId} {jp : JPre} (hj : JK j = some jp)
    : ∃ jp', JK' j = some jp' ∧ jp'.params = jp.params := by
  cases hj' : JK' j with
  | none => rw [(h j).1.2 hj'] at hj; cases hj
  | some jp' => exact ⟨jp', rfl, ((h j).2 jp jp' hj hj').1⟩

theorem JPreCtx.Le.set
    {JK JK' : JPreCtx} (h : JPreCtx.Le JK JK')
    (j : FVarId)
    {jp jp' : JPre} (hp : jp'.params = jp.params) (hl : ∀ y, jp'.live y → jp.live y)
    : JPreCtx.Le (JK.set j jp) (JK'.set j jp') := by
  intro j'
  by_cases hj : j' = j
  · simp only [JPreCtx.set, hj, ↓ reduceIte, reduceCtorEq, Option.some.injEq, iff_self, true_and]
    rintro _ _ rfl rfl
    exact ⟨hp, hl⟩
  · simp only [JPreCtx.set, hj, ↓ reduceIte]; exact h j'

end

/-! ## Monotonicity of the typing -/

section Mono

variable {st : ImpureStage} {S S' : Sigs} {R R' : FVarId → Prop} {retTy : Expr}
  {rl? : Option ResultLayout} {u : Bool}

theorem KCtx.ArgOk.mono
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    {a : Arg .impure} (ha : K.ArgOk a) (hz : ∀ x, a = .fvar x → ¬ Z x)
    : K'.ArgOk a := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hk, hig⟩ := ha
    obtain ⟨i', hi', hle⟩ := h.get hi (hz x rfl)
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig⟩
  | _ => trivial

theorem KCtx.ArgFits.mono
    {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    {a : Arg .impure} {ty : Expr} (ha : K.ArgFits a ty) (hz : ∀ x, a = .fvar x → ¬ Z x)
    : K'.ArgFits a ty := by
  cases a with
  | fvar x =>
    obtain ⟨i, hi, hk, hig, hsc, hobj⟩ := ha
    obtain ⟨i', hi', hle⟩ := h.get hi (hz x rfl)
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc, hle.1 ▸ hobj⟩
  | _ => exact ha

theorem KCtx.ArgsFit.mono {Z : FVarId → Prop} {K K' : KCtx} (h : KCtx.Le Z K K' u)
    : ∀ {ps ps' : List (Param .impure)} {as : List (Arg .impure)},
      K.ArgsFit ps as → ps'.map (·.type) = ps.map (·.type) → (∀ x, .fvar x ∈ as → ¬ Z x)
        → K'.ArgsFit ps' as
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, _, hps, _ => by simp at hps
  | _ :: _, [], _, _, hps, _ => by simp at hps
  | _ :: _, _ :: _, [], _, _, _ => trivial
  | p :: ps, p' :: ps', a :: as, ha, hps, hz => by
    simp only [List.map_cons, List.cons.injEq] at hps
    simp only [KCtx.ArgsFit] at ha ⊢
    refine ⟨
      hps.1 ▸ ha.1.mono h fun x hx => hz x (hx ▸ List.mem_cons_self ..),
      KCtx.ArgsFit.mono h ha.2 hps.2 fun x hx => hz x (List.mem_cons_of_mem _ hx)
    ⟩

theorem LetValue.effTy_congr {S S' : Sigs} (h : S.SameTypes S') (ty : Expr) (v : LetValue .impure)
    : LetValue.effTy S' ty v = LetValue.effTy S ty v := by
  cases v <;> simp [LetValue.effTy, h.ret]

/-- A variable that is a non-pointer in `K` but a constant in `K'`. -/
def KCtx.Unrefined (K K' : KCtx) (y : FVarId) : Prop :=
  ∃ i i', K y = some i ∧ K' y = some i' ∧ i.kind = .nonref ∧ i'.kind = .persistent

theorem KCtx.Le.not_unrefined {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K') (y : FVarId)
    : ¬ KCtx.Unrefined K K' y := by
  rintro ⟨i, i', hi, hi', hk, hk'⟩
  obtain ⟨i₀, h₀, hle⟩ := (hK y).2.1 i' hi'
  rw [hi] at h₀
  cases h₀
  rcases hle.2 with h | ⟨h, -⟩
  · rw [hk, hk'] at h; cases h
  · cases h

theorem KCtx.Le.projectable
    {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K' u)
    {y : FVarId} (h : K.Projectable y) (hy : ¬ Z y)
    : K'.Projectable y := by
  obtain ⟨i, hi, hk, ho, hig⟩ := h
  obtain ⟨i', hi', hle⟩ := hK.get hi hy
  exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ ho, hle.1 ▸ hig⟩

/--
Before `inferBorrow`, a `let` value is typed in weaker contexts, unless it resets a variable whose
refinement to a non-pointer the weaker context forgets for a constant.
-/
theorem LetValue.ImpureTypedInv.monoU'
    {st' : ImpureStage} (hb : st'.borrows = false)
    (hS : S.SameTypes S')
    {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K' u)
    {ty : Expr} {v : LetValue .impure} (h : LetValue.ImpureTypedInv st S K ty v)
    (hz : ∀ x, LetValue.fv v x → ¬ Z x) (hr : ∀ n y h, v = .reset n y h → ¬ KCtx.Unrefined K K' y)
    : LetValue.ImpureTypedInv st' S' K' ty v := by
  have argOk
      : ∀ as : Array (Arg .impure),
        (∀ x, .fvar x ∈ as → ¬ Z x) → (∀ a ∈ as.toList, K.ArgOk a) → ∀ a ∈ as.toList, K'.ArgOk a :=
    fun as hz h a ha => (h a ha).mono hK fun x hx => hz x (hx ▸ Array.mem_def.2 ha)
  cases v with
  | lit l => exact h
  | erased => exact h
  | ctor info as _ => exact ⟨h.1, argOk as hz h.2.1, h.2.2⟩
  | oproj _ y _ => exact ⟨h.1, hK.projectable h.2.1 (hz y rfl), h.2.2⟩
  | uproj _ y _ => exact ⟨h.1, hK.projectable h.2.1 (hz y rfl), h.2.2⟩
  | sproj _ _ y _ => exact ⟨h.1, hK.projectable h.2.1 (hz y rfl), h.2.2⟩
  | fap f as _ =>
    obtain ⟨hd, hret, hnil, hdv, ps, hps', hsz, hfit⟩ := h
    obtain ⟨ps', hps'', he⟩ := hS.symm.exists_params hps'
    exact ⟨
      hd,
      hS.ret f ▸ hret,
      hnil,
      hdv,
      ps',
      hps'',
      (paramTypes_size he).trans hsz,
      hfit.mono hK he fun x hx => hz x (Array.mem_def.2 hx)
    ⟩
  | pap _ as _ =>
    exact argOk as hz h
  | fvar f as =>
    obtain ⟨hf, ⟨i, hi, hobj⟩, has⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (hz f (.inl rfl))
    exact ⟨
      hf.mono hK fun x hx => by cases hx; exact hz f (.inl rfl),
      ⟨i', hi', hle.1 ▸ hobj⟩,
      argOk as (fun x hx => hz x (.inr hx)) has
    ⟩
  | reset n y _ =>
    obtain ⟨hty, ⟨i, hi, hk, -⟩ | hn⟩ := h
    · obtain ⟨i', hi', hle⟩ := hK.get hi (hz y rfl)
      exact
        ⟨hty, .inl ⟨i', hi', (hle.kind_of_ne_nonref (by rw [hk]; decide)).trans hk, by simp [hb]⟩⟩
    · obtain ⟨i, hi, hk, ho, hig⟩ := hn
      obtain ⟨i', hi', hle⟩ := hK.get hi (hz y rfl)
      refine ⟨hty, ?_⟩
      rcases hle.nonPtr hk with hk' | hk' | hk'
      · exact .inr ⟨i', hi', hk', hle.1 ▸ ho, hle.1 ▸ hig⟩
      · exact .inl ⟨i', hi', hk', by simp [hb]⟩
      · exact absurd ⟨i, i', hi, hi', hk, hk'⟩ (hr n y _ rfl)
  | reuse w info _ as _ =>
    obtain ⟨hobj, ⟨i, hi, hk⟩, h₁, h₂, h₃, has⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (hz w (.inl rfl))
    exact
      ⟨hobj, ⟨i', hi', hle.token_of_token hk⟩, h₁, h₂, h₃, argOk as (fun x hx => hz x (.inr hx)) has⟩
  | box => simp only [LetValue.ImpureTypedInv] at h
  | unbox => simp only [LetValue.ImpureTypedInv] at h
  | isShared => simp only [LetValue.ImpureTypedInv] at h
  | proj => simp only [LetValue.ImpureTypedInv] at h
  | const => simp only [LetValue.ImpureTypedInv] at h

theorem LetValue.ImpureTypedInv.mono'
    {st' : ImpureStage} (hb : st'.borrows = false)
    (hS : S.SameTypes S')
    {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K')
    {ty : Expr} {v : LetValue .impure}
    (h : LetValue.ImpureTypedInv st S K ty v) (hz : ∀ x, LetValue.fv v x → ¬ Z x)
    : LetValue.ImpureTypedInv st' S' K' ty v :=
  h.monoU' hb hS hK hz fun _ y _ _ => hK.not_unrefined y

theorem LetValue.nextExclImpure_mono
    {E E' : FVarId → Prop} (hE : ∀ x, E x → E' x)
    {x : FVarId} {v : LetValue .impure} {y : FVarId} (h : LetValue.nextExclImpure E x v y)
    : LetValue.nextExclImpure E' x v y :=
  h.imp_right fun ⟨n, z, hh, hv, hy, hne⟩ => ⟨n, z, hh, hv, hE y hy, hne⟩

theorem kind_obj_mono
    {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K' u)
    {x : FVarId} (h : ∃ i, K x = some i ∧ i.kind = .obj) (hz : ¬ Z x)
    : ∃ i, K' x = some i ∧ i.kind = .obj := by
  obtain ⟨i, hi, hk⟩ := h
  obtain ⟨i', hi', hle⟩ := hK.get hi hz
  exact ⟨i', hi', (hle.kind_of_ne_nonref (by rw [hk]; decide)).trans hk⟩

theorem scalarsAgree_mono
    {Z : FVarId → Prop} {K K' : KCtx} (hK : KCtx.Le Z K K' u)
    {x : FVarId} {ty : Expr} (h : ∃ i, K x = some i ∧ ScalarsAgree i.ty ty) (hz : ¬ Z x)
    : ∃ i, K' x = some i ∧ ScalarsAgree i.ty ty := by
  obtain ⟨i, hi, hsc⟩ := h
  obtain ⟨i', hi', hle⟩ := hK.get hi hz
  exact ⟨i', hi', hle.1 ▸ hsc⟩

theorem KCtx.unrefined_bind
    {K K' : KCtx} {x y : FVarId} {ty : Expr} {k : RcKind} {c : Option CtorInfo} {o o' : Prop}
    (h : KCtx.Unrefined (K.bind x ty k c o) (K'.bind x ty k c o') y)
    : y ≠ x ∧ KCtx.Unrefined K K' y := by
  obtain ⟨i, i', hi, hi', hk, hk'⟩ := h
  by_cases hy : y = x
  · subst hy
    simp only [KCtx.bind, KCtx.set, ↓ reduceIte, Option.some.injEq] at hi hi'
    subst hi hi'
    simp only at hk hk'
    rw [hk] at hk'
    cases hk'
  · simp only [KCtx.bind, KCtx.set, hy, ↓ reduceIte] at hi hi'
    exact ⟨hy, i, i', hi, hi', hk, hk'⟩

theorem KCtx.unrefined_bindParams {K K' : KCtx} {y : FVarId}
    : ∀ {ps : List (Param .impure)},
      KCtx.Unrefined (K.bindParams ps) (K'.bindParams ps) y → KCtx.Unrefined K K' y
  | [], h => h
  | _ :: _, h => (KCtx.unrefined_bind (KCtx.unrefined_bindParams h)).2

theorem KCtx.unrefined_refine
    {K K' : KCtx} {d y : FVarId} {info : CtorInfo}
    (h : KCtx.Unrefined (K.refine d info) (K'.refine d info) y)
    : KCtx.Unrefined K K' y := by
  obtain ⟨i, i', hi, hi', hk, hk'⟩ := h
  by_cases hy : y = d
  · subst hy
    rw [KCtx.refine_eq] at hi hi'
    cases hd : K y with
    | none => simp [hd] at hi
    | some j =>
      cases hd' : K' y with
      | none => simp [hd'] at hi'
      | some j' =>
        simp only [hd, hd'] at hi hi'
        have hj' : j'.kind = .persistent ∧ info.isRef := by
          split at hi'
          · rw [hd'] at hi'; cases hi'; simp_all
          · simp only [KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at hi'
            subst hi'
            simp only [KInfo.refine] at hk'
            split at hk' <;> simp_all
        refine ⟨j, j', hd, hd', ?_, hj'.1⟩
        split at hi
        · rw [hd] at hi; cases hi; exact hk
        · simp only [KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at hi
          subst hi
          simp only [KInfo.refine, hj'.2, ↓ reduceIte] at hk
          contradiction
  · rw [KCtx.refine_ne info hy] at hi hi'
    exact ⟨i, i', hi, hi', hk, hk'⟩

theorem KCtx.persistent_of_bind
    {K : KCtx} {x y : FVarId} {ty : Expr} {k : RcKind} {c : Option CtorInfo} {o : Prop} {i : KInfo}
    (h : K.bind x ty k c o y = some i) (hp : i.kind = .persistent)
    : (y = x ∧ k = .persistent) ∨ (y ≠ x ∧ K y = some i) := by
  by_cases hy : y = x
  · subst hy
    simp only [KCtx.bind, KCtx.set, ↓ reduceIte, Option.some.injEq] at h
    subst h
    simp only at hp
    split at hp
    · exact .inl ⟨rfl, hp⟩
    · cases hp
  · simp only [KCtx.bind, KCtx.set, hy, ↓ reduceIte] at h
    exact .inr ⟨hy, h⟩

theorem KCtx.persistent_of_bindParams {K : KCtx} {y : FVarId} {i : KInfo}
    : ∀ {ps : List (Param .impure)},
      K.bindParams ps y = some i → i.kind = .persistent → K y = some i
  | [], h, _ => h
  | _ :: _, h, hp => by
    rcases KCtx.persistent_of_bind (KCtx.persistent_of_bindParams h hp) hp with ⟨-, h'⟩ | ⟨-, h'⟩
    · cases h'
    · exact h'

theorem KCtx.persistent_of_refine
    {K : KCtx} {d y : FVarId} {info : CtorInfo} {i : KInfo}
    (h : K.refine d info y = some i) (hp : i.kind = .persistent)
    : ∃ j, K y = some j ∧ j.kind = .persistent := by
  by_cases hy : y = d
  · subst hy
    rw [KCtx.refine_eq] at h
    cases hd : K y with
    | none => simp [hd] at h
    | some j =>
      simp only [hd] at h
      split at h
      · rw [hd] at h; cases h; exact ⟨i, rfl, hp⟩
      · simp only [KCtx.set_apply, ↓ reduceIte, Option.some.injEq] at h
        subst h
        simp only [KInfo.refine] at hp
        split at hp
        · exact ⟨j, rfl, hp⟩
        · cases hp
  · rw [KCtx.refine_ne info hy] at h
    exact ⟨i, h, hp⟩

mutual

/--
Before `inferBorrow`, the typing holds in weaker contexts, with fewer exclusive variables, join
points that read fewer variables, and other `reset` targets. A forgotten refinement of a constant to
a non-pointer must not be reset.
-/
theorem Code.ImpureTypedInv.monoU (hb : st.borrows = false) (hS : S.SameTypes S')
    : ∀ (c : Code .impure) {JK JK' : JPreCtx} {K K' : KCtx} {E E' Z : FVarId → Prop},
      Code.ImpureTypedInv st S R retTy rl? JK K E c → KCtx.Le Z K K' u → JPreCtx.Le JK JK'
        → (∀ x, E x → E' x) → (∀ x, Z x → ¬ Code.fv c x)
        → (∀ y, KCtx.Unrefined K K' y → ¬ Code.ResetTarget c y)
        → Code.ImpureTypedInv st S' R' retTy rl? JK' K' E' c
  | .let decl k, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hx, hty, hv, hres, hreu, hcst, hk⟩ := h
    refine ⟨
      hK.get_none hx,
      hty,
      hv.monoU' hb hS hK
        (fun x hx hzx => hz x hzx (.inl hx))
        fun n y hh he hu => hr y hu (.inl ⟨n, hh, he⟩),
      fun n y hh he hl => hres n y hh he (Code.LiveIn.mono hJ.live k y hl),
      fun w info u as hh he hl => hreu w info u as hh he (Code.LiveIn.mono hJ.live k w hl),
      hcst,
      ?_
    ⟩
    rw [LetValue.effTy_congr hS]
    exact Code.ImpureTypedInv.monoU hb hS k hk (hK.bind _ _ _ _ _ _) hJ
      (fun _ => LetValue.nextExclImpure_mono hE)
      (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
      fun y hu hrt => hr y (KCtx.unrefined_bind hu).2 (.inr hrt)
  | .letValues ps f as k _, JK, JK', K, K', E, E', Z, h, hK, hJ, _, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hps, hnd, ⟨rl, hrl, hpos, hts⟩, hbd, hne, ⟨fps, hfps, hsz, hfit⟩, hk⟩ := h
    obtain ⟨fps', hfps', he⟩ := hS.symm.exists_params hfps
    refine ⟨
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      ⟨rl, hS.resultLayout f ▸ hrl, hpos, hts⟩,
      hbd,
      hne,
      ⟨fps', hfps', (paramTypes_size he).trans hsz,
        hfit.mono hK he fun x hx hzx => hz x hzx (.inl (Array.mem_def.2 hx))⟩,
      Code.ImpureTypedInv.monoU hb hS k hk (hK.bindParams ps.toList) hJ (fun _ => id)
        (fun y hy hf => hz y hy.1 (.inr ⟨hy.2, hf⟩))
        fun y hu hrt => hr y (KCtx.unrefined_bindParams hu) hrt
    ⟩
  | .jp ⟨j, n, ps, t, b⟩ k, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hj, hps, hnd, hb', hk⟩ := h
    refine ⟨
      (hJ j).1.1 hj,
      fun p hp => ⟨hK.get_none (hps p hp).1, (hps p hp).2⟩,
      hnd,
      Code.ImpureTypedInv.monoU hb hS b hb' (hK.bindParams ps.toList) hJ
        (fun _ => id)
        (fun y hy hf => hz y hy.1 (.inl ⟨hy.2, hf⟩))
        fun y hu hrt => hr y (KCtx.unrefined_bindParams hu) (.inl hrt),
      Code.ImpureTypedInv.monoU hb hS k hk hK
        (hJ.set j rfl fun y hy => ⟨Code.LiveIn.mono hJ.live b y hy.1, hy.2⟩)
        (fun _ => id)
        (fun y hy hf => hz y hy (.inr hf))
        fun y hu hrt => hr y hu (.inr hrt)
    ⟩
  | .jmp j as, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, _ => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨jp, hjp, hsz, hfit, -⟩ := h
    obtain ⟨jp', hjp', hps⟩ := hJ.get hjp
    exact ⟨
      jp',
      hjp',
      hps ▸ hsz,
      hfit.mono hK (by rw [hps]) fun x hx hzx => hz x hzx (Array.mem_def.2 hx),
      by simp [hb]
    ⟩
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hne, i, hi, hk, hig, hsc, hte, halts⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (fun hzd => hz d hzd (.inl rfl))
    refine ⟨hne, i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc, hte, ?_⟩
    rw [hle.1]
    exact Alts.ImpureTypedInv.monoU hb hS alts halts hK hJ
      (fun _ => id)
      (fun y hy hf => hz y hy (.inr hf))
      hr
  | .return x, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, _ => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨i, hi, hk, hig, hsc⟩ := h
    obtain ⟨i', hi', hle⟩ := hK.get hi (fun hzx => hz x hzx rfl)
    exact ⟨i', hi', hle.kind_ne_token hk, hle.1 ▸ hig, hle.1 ▸ hsc⟩
  | .returnValues as _, JK, JK', K, K', E, E', Z, h, hK, _, _, hz, _ => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hkt, htyt⟩ := h
    have ht_mem : Arg.fvar t ∈ as := Array.mem_def.2 (by rw [has]; simp)
    obtain ⟨it', hit', hle⟩ := hK.get hit (fun hzt => hz t hzt ht_mem)
    exact ⟨
      rl, objs, t, hrl, hpos, has, hlen,
      fun a ha => (hobjs a ha).mono hK fun x hx hzx =>
        hz x hzx (Array.mem_def.2 (by rw [has, ← hx]; exact List.mem_append_left _ ha)),
      it', hit', hle.kind_ne_token hkt, hle.1 ▸ htyt
    ⟩
  | .unreach _, _, _, _, _, _, _, _, h, _, _, _, _, _ =>
    h
  | .sset x _ _ y ty k _, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hty, hi, ho, hk⟩ := h
    exact ⟨
      hE x hex,
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hty, hi, ho,
      Code.ImpureTypedInv.monoU hb hS k hk hK hJ hE (fun z hz' hf => hz z hz' (.inr (.inr hf))) hr
    ⟩
  | .uset x _ y k _, JK, JK', K, K', E, E', Z, h, hK, hJ, hE, hz, hr => by
    simp only [Code.ImpureTypedInv] at h ⊢
    obtain ⟨hex, hne, hx, hy, hsc, hi, hk⟩ := h
    exact ⟨
      hE x hex,
      hne,
      kind_obj_mono hK hx (fun h => hz x h (.inl rfl)),
      hy.mono hK (fun z hz' => by cases hz'; exact fun h => hz y h (.inr (.inl rfl))),
      scalarsAgree_mono hK hsc (fun h => hz y h (.inr (.inl rfl))),
      hi,
      Code.ImpureTypedInv.monoU hb hS k hk hK hJ hE (fun z hz' hf => hz z hz' (.inr (.inr hf))) hr
    ⟩
  | .oset .., _, _, _, _, _, _, _, h, _, _, _, _, _
  | .setTag .., _, _, _, _, _, _, _, h, _, _, _, _, _
  | .inc .., _, _, _, _, _, _, _, h, _, _, _, _, _
  | .dec .., _, _, _, _, _, _, _, h, _, _, _, _, _
  | .del .., _, _, _, _, _, _, _, h, _, _, _, _, _
  | .fun .., _, _, _, _, _, _, _, h, _, _, _, _, _ => by
    simp only [Code.ImpureTypedInv] at h

theorem Alts.ImpureTypedInv.monoU (hb : st.borrows = false) (hS : S.SameTypes S')
    : ∀ (alts : List (Alt .impure)) {JK JK' : JPreCtx} {K K' : KCtx} {E E' Z : FVarId → Prop}
        {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts → KCtx.Le Z K K' u → JPreCtx.Le JK JK'
        → (∀ x, E x → E' x) → (∀ x, Z x → ¬ Alts.fv alts x)
        → (∀ y, KCtx.Unrefined K K' y → ¬ Alts.ResetTarget alts y)
        → Alts.ImpureTypedInv st S' R' retTy rl? JK' K' E' d rf alts
  | [], _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => h
  | .ctorAlt info k _ :: alts, JK, JK', K, K', E, E', Z, d, rf, h, hK, hJ, hE, hz, hr => by
    simp only [Alts.ImpureTypedInv] at h ⊢
    refine ⟨
      Code.ImpureTypedInv.monoU hb hS k h.1 ?_ hJ hE (fun y hy hf => hz y hy (.inl hf)) ?_,
      Alts.ImpureTypedInv.monoU hb hS alts h.2 hK hJ hE
        (fun y hy hf => hz y hy (.inr hf))
        fun y hu hrt => hr y hu (.inr hrt)
    ⟩
    · cases rf
      · exact hK
      · exact hK.refine d info
    · intro y hu hrt
      cases rf
      · exact hr y hu (.inl hrt)
      · exact hr y (KCtx.unrefined_refine hu) (.inl hrt)
  | .default k :: alts, JK, JK', K, K', E, E', Z, d, rf, h, hK, hJ, hE, hz, hr => by
    simp only [Alts.ImpureTypedInv] at h ⊢
    exact ⟨
      Code.ImpureTypedInv.monoU hb hS k h.1 hK hJ hE
        (fun y hy hf => hz y hy (.inl hf))
        fun y hu hrt => hr y hu (.inl hrt),
      Alts.ImpureTypedInv.monoU hb hS alts h.2 hK hJ hE
        (fun y hy hf => hz y hy (.inr hf))
        fun y hu hrt => hr y hu (.inr hrt)
    ⟩
  | .alt .. :: _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by
    simp only [Alts.ImpureTypedInv] at h

end

/--
Before `inferBorrow`, the typing holds in weaker contexts, with fewer exclusive variables, join
points that read fewer variables, and other `reset` targets.
-/
theorem Code.ImpureTypedInv.mono
    (hb : st.borrows = false) (hS : S.SameTypes S')
    (c : Code .impure)
    {JK JK' : JPreCtx} {K K' : KCtx} {E E' Z : FVarId → Prop}
    (h : Code.ImpureTypedInv st S R retTy rl? JK K E c) (hK : KCtx.Le Z K K') (hJ : JPreCtx.Le JK JK')
    (hE : ∀ x, E x → E' x) (hz : ∀ x, Z x → ¬ Code.fv c x)
    : Code.ImpureTypedInv st S' R' retTy rl? JK' K' E' c :=
  Code.ImpureTypedInv.monoU hb hS c h hK hJ hE hz fun y hu _ => hK.not_unrefined y hu

/-- Before `inferBorrow`, code typed in an alternative is typed outside of it. -/
theorem Code.ImpureTypedInv.unrefine
    (hb : st.borrows = false)
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {info : CtorInfo} {k : Code .impure}
    (h : Code.ImpureTypedInv st S R retTy rl? JK (K.refine d info) E k)
    (hd : ∀ i, K d = some i → i.kind ≠ .token)
    (hr : ∀ i, K d = some i → i.kind = .persistent → ¬ Code.ResetTarget k d)
    : Code.ImpureTypedInv st S R retTy rl? JK K E k :=
  Code.ImpureTypedInv.monoU hb (Sigs.SameTypes.refl S) k h
    (KCtx.Le.refine_left (fun _ => False) K d info hd) (JPreCtx.Le.refl JK)
    (fun _ => id)
    (fun _ h => h.elim)
    fun y ⟨i, i', hi, hi', hk, hk'⟩ => by
      by_cases hy : y = d
      · subst hy; exact hr i' hi' hk'
      · rw [KCtx.refine_ne info hy, hi'] at hi
        cases hi
        rw [hk] at hk'
        cases hk'

/-- The code of an alternative is typed outside of the alternative. -/
theorem Alt.ImpureTypedInv.getCode
    (hb : st.borrows = false)
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool} {a : Alt .impure}
    (h : Alt.ImpureTypedInv st S R retTy rl? JK K E d rf a) (hd : K d = some i)
    (hk : i.kind ≠ .token) (hr : i.kind = .persistent → ¬ Code.ResetTarget a.getCode d)
    : Code.ImpureTypedInv st S R retTy rl? JK K E a.getCode := by
  cases a with
  | ctorAlt info k =>
    cases rf
    · exact h
    · exact Code.ImpureTypedInv.unrefine hb h
        (fun i' hi' => by rw [hd] at hi'; cases hi'; exact hk)
        fun i' hi' => by rw [hd] at hi'; cases hi'; exact hr
  | default k => exact h
  | alt _ _ _ h' => nomatch h'

end Mono

/-! ## Index bounds from `ImpureTypedInv` -/

section Bounds

variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

theorem LetValue.ImpureTypedInv.indicesInBounds
    {K : KCtx} {decl : LetDecl .impure}
    (hv : LetValue.ImpureTypedInv st S K decl.type decl.value)
    : Head.IndicesInBounds (.let decl) := by
  obtain ⟨_, _, _, v⟩ := decl
  cases v with
  | oproj _ _ _ => exact hv.2.2
  | uproj _ _ _ => exact hv.2.2
  | sproj _ _ _ _ => exact hv.2.2
  | _ => trivial

mutual

theorem Code.ImpureTypedInv.indicesInBounds
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTypedInv st S R retTy rl? JK K E c → Code.IndicesInBounds c
  | _, _, _, .let _ _, h =>
    ⟨LetValue.ImpureTypedInv.indicesInBounds h.2.2.1, Code.ImpureTypedInv.indicesInBounds h.2.2.2.2.2.2⟩
  | _, _, _, .letValues .., h =>
    ⟨trivial, Code.ImpureTypedInv.indicesInBounds h.2.2.2.2.2.2⟩
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, h =>
    ⟨trivial, Code.ImpureTypedInv.indicesInBounds h.2.2.2.1, Code.ImpureTypedInv.indicesInBounds h.2.2.2.2⟩
  | _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, h => by
    obtain ⟨-, _, -, -, -, -, -, ha⟩ := h
    exact ⟨trivial, Alts.ImpureTypedInv.indicesInBounds ha⟩
  | _, _, _, .sset .., h =>
    ⟨⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩, Code.ImpureTypedInv.indicesInBounds h.2.2.2.2.2.2.2.2⟩
  | _, _, _, .uset .., h =>
    ⟨h.2.2.2.2.2.1, Code.ImpureTypedInv.indicesInBounds h.2.2.2.2.2.2⟩
  | _, _, _, .return _, _
  | _, _, _, .returnValues .., _
  | _, _, _, .jmp .., _
  | _, _, _, .unreach _, _ =>
    trivial
  | _, _, _, .oset .., h
  | _, _, _, .setTag .., h
  | _, _, _, .inc .., h
  | _, _, _, .dec .., h
  | _, _, _, .del .., h
  | _, _, _, .fun .., h =>
    h.elim

theorem Alts.ImpureTypedInv.indicesInBounds
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
        {alts : List (Alt .impure)},
      Alts.ImpureTypedInv st S R retTy rl? JK K E d rf alts → Alts.IndicesInBounds alts
  | _, _, _, _, _, [], _ => trivial
  | _, _, _, _, _, .ctorAlt .. :: _, h =>
    ⟨Code.ImpureTypedInv.indicesInBounds h.1, Alts.ImpureTypedInv.indicesInBounds h.2⟩
  | _, _, _, _, _, .default _ :: _, h =>
    ⟨Code.ImpureTypedInv.indicesInBounds h.1, Alts.ImpureTypedInv.indicesInBounds h.2⟩
  | _, _, _, _, _, .alt .. :: _, h => h.elim

end

theorem Decl.ImpureTypedInv.indicesInBounds {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.IndicesInBounds decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ImpureTypedInv at h
  rw [hv] at h
  exact Code.ImpureTypedInv.indicesInBounds h.2

end Bounds

end Lean.Compiler.LCNF.Sem
