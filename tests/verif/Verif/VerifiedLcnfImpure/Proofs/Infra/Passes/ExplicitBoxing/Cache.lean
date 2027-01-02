module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.Internalize
import all Verif.VerifiedLcnfImpure.Base.AuxDeclCache
import all Init.Meta.Defs
import all Lean.Compiler.LCNF.Types

/-!
The auxiliary declaration cache: a cache hit for the normalized key of an auxiliary declaration
boxing a constant `v` from the scalar type `t₁` to `t₂` names a cached declaration boxing `v` at
types `==` to `t₁` and `t₂` (`cachedBoxConst_of_lookup`, which needs the axioms `exprBEq_symm`
and `exprBEq_const`), and `cacheAuxDecl` on such a declaration only reads or extends
the cache (`cacheAuxDecl_spec`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open InternalizeSpec Internalize

/-! ## Cache hits -/

/-- `BoxConstCode v t₁ t₂ c` with the binder types `t₁ t₂` themselves. -/
def BoxConstCodeEx (v : LetValue .impure) (t₁ t₂ : Expr) (c : Code .impure) : Prop :=
  ∃ x₁ n₁ x₂ n₂, x₂ ≠ x₁ ∧ c = .let ⟨x₁, n₁, t₁, v⟩ (.let ⟨x₂, n₂, t₂, .box t₁ x₁⟩ (.return x₂))

/-- `BoxConstDecl v t₁ t₂ d` with the types `t₁ t₂` themselves. -/
def BoxConstDeclEx (v : LetValue .impure) (t₁ t₂ : Expr) (d : Decl .impure) : Prop :=
  d.params = #[] ∧ d.type = t₂ ∧ ∃ c, d.value = .code c ∧ BoxConstCodeEx v t₁ t₂ c

theorem BoxConstDeclEx.boxConstDecl
    {v : LetValue .impure} {t₁ t₂ : Expr} {d : Decl .impure} (h : BoxConstDeclEx v t₁ t₂ d)
    : BoxConstDecl v t₁ t₂ d := by
  obtain ⟨hp, ht, c, hc, x₁, n₁, x₂, n₂, hne, rfl⟩ := h
  exact ⟨hp, ht ▸ exprBEq_refl _, _, hc, rfl, rfl, rfl, hne, exprBEq_refl _, exprBEq_refl _, rfl⟩

theorem BoxConstDeclEx.unique
    {v v' : LetValue .impure} {t₁ t₂ t₁' t₂' : Expr} {d : Decl .impure}
    (h : BoxConstDeclEx v t₁ t₂ d) (h' : BoxConstDeclEx v' t₁' t₂' d)
    : v' = v ∧ t₁' = t₁ ∧ t₂' = t₂ := by
  obtain ⟨-, -, c, hc, x₁, n₁, x₂, n₂, -, rfl⟩ := h
  obtain ⟨-, -, c', hc', y₁, m₁, y₂, m₂, -, rfl⟩ := h'
  rw [hc] at hc'
  simp only [DeclValue.code.injEq, Code.let.injEq, LetDecl.mk.injEq] at hc'
  exact ⟨hc'.1.2.2.2.symm, hc'.1.2.2.1.symm, hc'.2.1.2.2.1.symm⟩

/-- Declarations with the same types box a constant to the same types. -/
theorem BoxConstDeclEx.transfer
    {v : LetValue .impure} {t₁ t₂ u₁ u₂ : Expr} {d a : Decl .impure}
    (hd : BoxConstDeclEx v t₁ t₂ d) (ha : BoxConstDeclEx v t₁ t₂ a) (h : BoxConstDecl v u₁ u₂ d)
    : BoxConstDecl v u₁ u₂ a := by
  obtain ⟨-, hdt, c, hc, x₁, n₁, x₂, n₂, -, rfl⟩ := hd
  obtain ⟨-, -, c', hc', hcode⟩ := h
  rw [hc] at hc'
  cases hc'
  obtain ⟨-, -, -, -, h₁, h₂, -⟩ := hcode
  obtain ⟨hp, hat, c, hc, y₁, m₁, y₂, m₂, hne, rfl⟩ := ha
  exact ⟨hp, hat ▸ h₂, _, hc, rfl, rfl, rfl, hne, h₁, h₂, rfl⟩

theorem LetDecl.type_of_beq {d₁ d₂ : LetDecl .impure} (h : (d₁ == d₂) = true)
    : (d₂.type == d₁.type) = true := by
  rcases d₁ with ⟨_, _, _, _⟩
  rcases d₂ with ⟨_, _, _, _⟩
  simp only [BEq.beq, instBEqLetDecl.beq, Bool.and_eq_true] at h
  rw [exprBEq_symm]
  exact h.2.2.1

theorem Decl.type_of_beq {d d' : Decl .impure} (h : (d == d') = true)
    : (d'.type == d.type) = true := by
  rcases d with ⟨⟨⟩, _, _⟩
  rcases d' with ⟨⟨⟩, _, _⟩
  simp only [BEq.beq, instBEqDecl.beq, instBEqSignature.beq, Bool.and_eq_true] at h
  rw [exprBEq_symm]
  exact h.1.2.2.1

theorem IsConst.eq_of_beq {w v : LetValue .impure} (h : (v == w) = true) (hv : IsConst v)
    : w = v := by
  cases v <;> simp only [IsConst] at hv
  all_goals cases w
  all_goals first | exact Bool.noConfusion (h.symm.trans (rfl : _ = false)) | skip
  · have h' : (_ == _) = true := (h : instBEqLitValue.beq _ _ = true)
    rw [LitValue.eq_of_beq h']
  · subst hv
    rename_i f _ f' as _
    have h' : (_ && _) = true := (h : (Name.beq _ _ && Array.isEqv _ _ instBEqArg.beq) = true)
    simp only [Bool.and_eq_true] at h'
    obtain ⟨h₁, h₂⟩ := h'
    have h₁' : (f == f') = true := h₁
    cases LawfulBEq.eq_of_beq h₁'
    cases Array.eq_empty_of_beq_empty h₂
    rfl

/-- A type `==` to a scalar type is that type. -/
theorem eq_of_isScalar_beq
    {t e : Expr} (hs : ImpureType.Lean.Expr.isScalar t = true) (h : (t == e) = true)
    : e = t := by
  unfold ImpureType.Lean.Expr.isScalar at hs
  split at hs <;> first | exact exprBEq_const _ _ _ h | cases hs

theorem boxConstCode_of_beq
    {c : Code .impure} {v : LetValue .impure} {a b : FVarId} {n n' : Name} {t t' : Expr}
    (hv : IsConst v) (hsc : ImpureType.Lean.Expr.isScalar t = true) (hab : b ≠ a)
    (h : Code.beq (.let ⟨a, n, t, v⟩ (.let ⟨b, n', t', .box t a⟩ (.return b))) c = true)
    : BoxConstCode v t t' c := by
  cases c <;> rw [Code.beq.eq_def] at h
    <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
  rename_i d₁ k
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨ha, hv'⟩ := LetDecl.fvarId_value_of_beq h₁
  have ht₁ := LetDecl.type_of_beq h₁
  cases k <;> rw [Code.beq.eq_def] at h₂
    <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h₂
  rename_i d₂ k
  obtain ⟨h₃, h₄⟩ := h₂
  obtain ⟨hb, hw⟩ := LetDecl.fvarId_value_of_beq h₃
  have ht₂ := LetDecl.type_of_beq h₃
  cases k <;> rw [Code.beq.eq_def] at h₄ <;> simp only [Bool.false_eq_true] at h₄
  rename_i r
  rcases d₁ with ⟨x₁, _, _, w₁⟩
  rcases d₂ with ⟨x₂, _, _, w₂⟩
  simp only at ha hb hv' hw ht₁ ht₂
  subst ha hb
  have hr : b = r := LawfulBEq.eq_of_beq h₄
  cases w₂ <;> first | exact Bool.noConfusion (hw.symm.trans (rfl : _ = false)) | skip
  rename_i ty' y _
  have hw' : (_ && _) = true := (hw : (Expr.eqv _ _ && instBEqFVarId.beq _ _) = true)
  simp only [Bool.and_eq_true] at hw'
  have hy : (a == y) = true := hw'.2
  have hty : ty' = t := eq_of_isScalar_beq hsc hw'.1
  have ht : _ = t := eq_of_isScalar_beq hsc (by rw [exprBEq_symm]; exact ht₁)
  exact ⟨hv.eq_of_beq hv', (LawfulBEq.eq_of_beq hy).symm, hr.symm, hab, ht₁, ht₂, hty.trans ht.symm⟩

theorem boxConstDecl_of_beq
    {d₀ d : Decl .impure} {v : LetValue .impure} {t₁ t₂ : Expr}
    (hv : IsConst v) (hsc : ImpureType.Lean.Expr.isScalar t₁ = true)
    (h₀ : BoxConstDeclEx v t₁ t₂ d₀) (h : (d₀ == d) = true)
    : BoxConstDecl v t₁ t₂ d := by
  obtain ⟨hp, ht, c₀, hc₀, x₁, n₁, x₂, n₂, hne, rfl⟩ := h₀
  obtain ⟨h₁, h₂⟩ := Decl.params_value_of_beq h
  rw [hp] at h₁
  rw [hc₀] at h₂
  obtain ⟨c, hc, h₃⟩ := DeclValue.code_of_beq h₂
  exact ⟨
    Array.eq_empty_of_beq_empty h₁,
    ht ▸ Decl.type_of_beq h,
    c,
    hc,
    boxConstCode_of_beq hv hsc hne h₃
  ⟩

theorem cachedBoxConst_of_lookup
    {cache : List (AuxDeclCacheKey × Name)} {d₀ : Decl .impure} {a : Name} {v : LetValue .impure}
    {t₁ t₂ : Expr} (hv : IsConst v) (hsc : ImpureType.Lean.Expr.isScalar t₁ = true)
    (h₀ : BoxConstDeclEx v t₁ t₂ d₀) (h : cache.lookup ⟨.impure, d₀⟩ = some a)
    : CachedBoxConst cache a v t₁ t₂ := by
  obtain ⟨k, hmem, hbeq⟩ := List.exists_of_lookup h
  obtain ⟨d, rfl, hd⟩ := AuxDeclCacheKey.impure_of_beq hbeq
  exact ⟨d, hmem, boxConstDecl_of_beq hv hsc h₀ hd⟩

theorem BoxConstDecl.const_unique
    {v v' : LetValue .impure} {t₁ t₂ t₁' t₂' : Expr} {d : Decl .impure}
    (h : BoxConstDecl v t₁ t₂ d) (h' : BoxConstDecl v' t₁' t₂' d)
    : v = v' := by
  obtain ⟨_, _, c, hc, hb⟩ := h
  obtain ⟨_, _, c', hc', hb'⟩ := h'
  rw [hc] at hc'
  cases hc'
  match c, hb, hb' with
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .box _ _⟩ (.return _)), ⟨h₁, _⟩, ⟨h₂, _⟩ =>
    exact h₁.symm.trans h₂

/-! ## Normalizing auxiliary declarations -/

theorem internalizeLetDecl_frame
    (d : LetDecl .impure) {post : LetDecl .impure → Assn} {epost : Exception → Prop}
    : ⦃fun r S c st =>
      r.uniqueIdents = false ∧ AllFVar S
        ∧ ∀ bn k l,
          BinderName d.binderName bn
            → post ⟨⟨st.ngen.curr⟩, bn, d.type, LetValue.rename (lookup S) d.value⟩ r
              (S.insert d.fvarId (.fvar ⟨st.ngen.curr⟩)) c
              { st with ngen := st.ngen.next, nextIdx := k, lctx := l }⦄
      internalizeLetDecl d
      ⦃post; epost⦄ := by
  vcgen [internalizeLetDecl, -InternalizeSpec.refreshBinderName_spec, refreshBinderName_frame] with
    finish

theorem IsConst.rename {v : LetValue .impure} (hv : IsConst v) (σ : Ren)
    : LetValue.rename σ v = v := by
  cases v <;> simp only [IsConst] at hv
  · rfl
  · subst hv; simp [LetValue.rename]

theorem internalizeCode_box
    (x₁ x₂ : FVarId) (n₁ n₂ : Name) (t₁ t₂ : Expr)
    (v : LetValue .impure) (hv : IsConst v)
    {post : Code .impure → Assn} {epost : Exception → Prop}
    : ⦃fun r S c st =>
      r.uniqueIdents = false ∧ AllFVar S
        ∧ ∀ c' S' k g l,
          BoxConstCodeEx v t₁ t₂ c' → post c' r S' c { st with nextIdx := k, ngen := g, lctx := l }⦄
      internalizeCode (.let ⟨x₁, n₁, t₁, v⟩ (.let ⟨x₂, n₂, t₂, .box t₁ x₁⟩ (.return x₂)))
      ⦃post; epost⦄ := by
  vcgen [internalizeCode, -InternalizeSpec.internalizeLetDecl_spec, internalizeLetDecl_frame,
    withNormFVarResult]
  all_goals try assumption
  all_goals try exact AllFVar.insert (by assumption) _ _
  all_goals try exact (AllFVar.insert (by assumption) _ _).insert _ _
  rename_i hr _ _ _ _ _ _ _ _
  apply hr
  refine ⟨?x₁, ?n₁, ?x₂, ?n₂, ?ne, ?eq⟩
  case eq =>
    simp only [hv.rename]
    simp only [LetValue.rename, lookup_insert, Ren.set, ↓ reduceIte]
    rfl
  case ne => simp [NameGenerator.next, NameGenerator.curr]

theorem internalize_go_box
    (d : Decl .impure) (v : LetValue .impure)
    {t₁ t₂ : Expr}
    (hv : IsConst v) (hd : BoxConstDeclEx v t₁ t₂ d)
    {post : Decl .impure → Assn} {epost : Exception → Prop}
    : ⦃fun r S c st =>
      r.uniqueIdents = false ∧ AllFVar S
        ∧ ∀ d' S' k g l,
          BoxConstDeclEx v t₁ t₂ d' → post d' r S' c { st with nextIdx := k, ngen := g, lctx := l }⦄
      Decl.internalize.go d
      ⦃post; epost⦄ := by
  obtain ⟨hp, ht, c, hc, x₁, n₁, x₂, n₂, -, rfl⟩ := hd
  rcases d with ⟨⟨name, lps, type, params, safe⟩, value, rc, inl⟩
  simp only at hp ht hc
  subst hp ht hc
  rw [Decl.internalize.go]
  simp only [Array.mapM_empty, DeclValue.mapCodeM]
  vcgen [internalizeCode_box x₁ x₂ n₁ n₂ t₁ type v hv]
  all_goals try assumption
  rename_i hr c' S' k g l hc'
  exact hr _ _ _ _ _ ⟨rfl, rfl, c', rfl, hc'⟩

theorem Decl.internalize_box
    (d : Decl .impure) (v : LetValue .impure)
    {t₁ t₂ : Expr}
    (hv : IsConst v) (hd : BoxConstDeclEx v t₁ t₂ d)
    {post : Decl .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c st =>
      ∀ d' k g l,
        BoxConstDeclEx v t₁ t₂ d' → post d' c { st with nextIdx := k, ngen := g, lctx := l }⦄
      d.internalize
      ⦃post; epost⦄ := by
  have h :=
    readerT_run_triple (Decl.internalize.go d) { uniqueIdents := false }
      (internalize_go_box d v hv hd (post := fun d' _ _ c st' => post d' c st') (epost := epost))
  unfold LCNF.Decl.internalize InternalizeM.run'
  exact StateTCompilerM.run'_of_triple h {}
    (fun _ _ h => ⟨rfl, AllFVar.empty, fun d' _ k g l hd' => h d' k g l hd'⟩)
    (fun _ _ _ _ h => h)

theorem runInCore_internalize_box
    (d : Decl .impure) (v : LetValue .impure)
    {t₁ t₂ : Expr}
    (hv : IsConst v) (hd : BoxConstDeclEx v t₁ t₂ d)
    {post : Decl .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c st => ∀ d' g, BoxConstDeclEx v t₁ t₂ d' → post d' c { st with ngen := g }⦄
      CompilerM.runInCore d.internalize
      ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]
  intro c st h
  have :=
    CompilerM.triple_iff.1
      (Decl.internalize_box d v hv hd
        (post := fun d' _ st' => post d' c { st' with nextIdx := st.nextIdx, lctx := st.lctx })
        (epost := epost))
      { c with phase := .base } { st with lctx := {}, nextIdx := 1 }
      (fun d' k g l hd' => h d' g hd')
  simp only [CompilerM.runInCore, withPhase, withReader, bind, ReaderT.bind, StateT.bind, get,
    getThe, MonadStateOf.get, StateT.get, set, StateT.set, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, ReaderT.pure, StateT.pure, liftM, monadLift,
    MonadLift.monadLift, withTheReader, MonadWithReaderOf.withReader, Except.bind, Except.pure]
  split at this <;> simp_all

theorem tryFinally_setNGen {α} (x : CompilerM α) (g : NameGenerator)
    : tryFinally x (setNGen g : CompilerM Unit) = (do let a ← x; setNGen g; pure a) := by
  funext c st
  cases hx : x c st <;> simp [tryFinally, tryFinally', bind, ReaderT.bind, StateT.bind, pure,
    ReaderT.pure, StateT.pure, Except.bind, Except.pure, setNGen, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, Functor.map, StateT.map, hx, monadLift,
    MonadLift.monadLift, throw, throwThe, MonadExceptOf.throw]

theorem normalizeFVarIds_box
    (d : Decl .impure) (v : LetValue .impure)
    {t₁ t₂ : Expr}
    (hv : IsConst v) (hd : BoxConstDeclEx v t₁ t₂ d)
    {post : Decl .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c st => ∀ d', BoxConstDeclEx v t₁ t₂ d' → post d' c st⦄
      normalizeFVarIds d
      ⦃post; epost⦄ := by
  unfold normalizeFVarIds
  simp only [tryFinally_setNGen]
  vcgen [getNGen, setNGen, runInCore_internalize_box d v hv hd]
  rename_i h _ ha
  exact h _ ha

theorem normalizeFVarIds_box'
    (d : Decl .impure)
    (v : LetValue .impure)
    (t₁ t₂ : Expr) (hv : IsConst v)
    {post : Decl .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c st => BoxConstDeclEx v t₁ t₂ d ∧ ∀ d', BoxConstDeclEx v t₁ t₂ d' → post d' c st⦄
      normalizeFVarIds d
      ⦃post; epost⦄ :=
  ⟨fun c st h => (normalizeFVarIds_box d v hv h.1).le_wp c st h.2⟩

theorem cacheAuxDecl_spec
    (d : Decl .impure) (v : LetValue .impure)
    {t₁ t₂ : Expr}
    (hv : IsConst v) (hsc : ImpureType.Lean.Expr.isScalar t₁ = true) (hd : BoxConstDeclEx v t₁ t₂ d)
    {post : CacheAuxDeclResult → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun c st =>
      (∀ a, CachedBoxConst st.auxDeclCache a v t₁ t₂ → post (.alreadyCached a) c st)
        ∧ ∀ k,
          BoxConstDeclEx v t₁ t₂ k
            → post .new c { st with auxDeclCache := (⟨.impure, k⟩, d.name) :: st.auxDeclCache }⦄
      cacheAuxDecl d
      ⦃post; epost⦄ := by
  have hd' : BoxConstDeclEx v t₁ t₂ { d with name := .anonymous } := hd
  unfold cacheAuxDecl
  vcgen [normalizeFVarIds_box' _ v t₁ t₂ hv, CacheExtension.find?, CacheExtension.insert,
    auxDeclCacheExt]
  · exact hd'
  · rename_i h _ _ k hk _ hl
    exact h _ (cachedBoxConst_of_lookup hv hsc hk hl)
  · rename_i h _ k hk _
    exact h k hk

end Lean.Compiler.LCNF.ExplicitBoxingSpec
