module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Init.Meta.Defs
import all Lean.Expr
import all Lean.Compiler.LCNF.Types

/-!
`Code.explicitBoxing` relates its input to its output by `Code.Box`, adds only fresh binders and
closed types, only changes the local context at the binders of its input and fresh variables, and
records its output and the auxiliary declarations it creates in the local context
(`explicitBoxing_spec_all`).
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec ImpureType

/-! ## Static facts about the processed code -/

mutual

/-- The result parameters of the `letValues` instructions of `c`. -/
def Code.letValuesParams : Code .impure → List (Param .impure)
  | .letValues ps _ _ k _ => ps.toList ++ Code.letValuesParams k
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.letValuesParams k
  | .jp ⟨_, _, _, _, b⟩ k => Code.letValuesParams b ++ Code.letValuesParams k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.letValuesParams alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.letValuesParams : List (Alt .impure) → List (Param .impure)
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.letValuesParams k ++ Alts.letValuesParams alts

end

/--
The facts about the code `c` of the processed declaration that do not depend on the state: `V` are
the variables of the declaration, `P` its parameters, join point parameters, and `letValues`
results.
-/
structure Static (G : Glob) (P V : List FVarId) (c : Code .impure) : Prop where
  noRC : Code.NoRC c
  pre : Code.LetValuesPreBoxing c
  hyg : Code.Hygienic c
  binders : ∀ x ∈ Code.binders c, x ∈ V
  fv : ∀ x, Code.fv c x → x ∈ V
  jpParams : ∀ p ∈ Code.jpParams c, p.fvarId ∈ P
  lvParams : ∀ p ∈ Code.letValuesParams c, p.fvarId ∈ P
  lets : ∀ d ∈ Code.letDecls c, d.fvarId ∉ P
  letsIn
    : ∀ d ∈ Code.letDecls c, ∃ src ∈ G.input.toList, ∃ c₀,
      src.value = .code c₀ ∧ d ∈ Code.letDecls c₀
  refs : ∀ f, Code.Refs c f → (G.sigs[f]?).isSome ∧ ¬ BoxingNameForm f
  types : Code.TypesClosed c
  ssetTypes : Code.SsetTypesClosed c

variable
  {G : Glob} {V P : List FVarId} {k : Code .impure} {x : FVarId} {n : Name} {t : Expr}
  {Λ : JpParams} {prev : List (Decl .impure)} {Γ : Binds} {Θ : TyCtx} {ctx : Ctx} {st : State}
  {s : CompilerM.State}

theorem Alts.jpParams_iff (alts : List (Alt .impure)) (p : Param .impure)
    : p ∈ Alts.jpParams alts ↔ ∃ a ∈ alts, p ∈ Code.jpParams a.getCode := by
  induction alts with
  | nil => simp [Alts.jpParams]
  | cons a as ih => cases a <;> simp [Alts.jpParams, ih, Alt.getCode]

theorem Alts.letValuesParams_iff (alts : List (Alt .impure)) (p : Param .impure)
    : p ∈ Alts.letValuesParams alts ↔ ∃ a ∈ alts, p ∈ Code.letValuesParams a.getCode := by
  induction alts with
  | nil => simp [Alts.letValuesParams]
  | cons a as ih => cases a <;> simp [Alts.letValuesParams, ih, Alt.getCode]

theorem Alts.letDecls_iff (alts : List (Alt .impure)) (d : LetDecl .impure)
    : d ∈ Alts.letDecls alts ↔ ∃ a ∈ alts, d ∈ Code.letDecls a.getCode := by
  induction alts with
  | nil => simp [Alts.letDecls]
  | cons a as ih => cases a <;> simp [Alts.letDecls, ih, Alt.getCode]

theorem Alts.refs_iff (alts : List (Alt .impure)) (f : Name)
    : Alts.Refs alts f ↔ ∃ a ∈ alts, Code.Refs a.getCode f := by
  induction alts with
  | nil => simp [Alts.Refs]
  | cons a as ih => cases a <;> simp [Alts.Refs, ih, Alt.getCode]

theorem Static.letK {decl : LetDecl .impure} (h : Static G P V (.let decl k)) : Static G P V k where
  noRC := h.noRC.2
  pre := h.pre.2
  hyg := h.hyg.let_cont
  binders x hx := h.binders x (by simp [Code.binders, hx])
  fv x hx := by
    by_cases he : x = decl.fvarId
    · exact h.binders x (by simp [Code.binders, he])
    · exact h.fv x (.inr ⟨he, hx⟩)
  jpParams p hp := h.jpParams p hp
  lvParams p hp := h.lvParams p hp
  lets d hd := h.lets d (by simp [Code.letDecls, hd])
  letsIn d hd := h.letsIn d (by simp [Code.letDecls, hd])
  refs f hf := h.refs f (.inr hf)
  types := h.types.2
  ssetTypes := h.ssetTypes.2

/-- The variable of a `let` is a variable of the declaration and not bound in its continuation. -/
theorem Static.let_binder {v : LetValue .impure} (h : Static G P V (.let ⟨x, n, t, v⟩ k))
    : x ∈ V ∧ x ∉ Code.binders k := by
  refine ⟨h.binders x (by simp [Code.binders]), ?_⟩
  have := h.hyg.1
  simp only [Code.binders, List.nodup_cons] at this
  exact this.1

theorem Static.jpValue {decl : FunDecl .impure} (h : Static G P V (.jp decl k))
    : Static G P V decl.value := by
  rcases decl with ⟨j, n, ps, t, b⟩
  simp only [FunDecl.value]
  exact {
    noRC := h.noRC.2.1
    pre := h.pre.2.1
    hyg := h.hyg.jp_value
    binders := fun x hx => h.binders x (by simp [Code.binders, hx])
    fv := fun x hx => by
      by_cases hp : x ∈ ps.toList.map (·.fvarId)
      · exact h.binders x (by simp [Code.binders] at hp ⊢; exact Or.inr (Or.inl hp))
      · exact h.fv x (.inl ⟨hp, hx⟩)
    jpParams := fun p hp => h.jpParams p (by simp [Code.jpParams, hp])
    lvParams := fun p hp => h.lvParams p (by simp [Code.letValuesParams, hp])
    lets := fun d hd => h.lets d (by simp [Code.letDecls, hd])
    letsIn := fun d hd => h.letsIn d (by simp [Code.letDecls, hd])
    refs := fun f hf => h.refs f (.inl hf)
    types := h.types.2.1
    ssetTypes := h.ssetTypes.2.1
  }

theorem Static.jpK {decl : FunDecl .impure} (h : Static G P V (.jp decl k)) : Static G P V k := by
  rcases decl with ⟨j, n, ps, t, b⟩
  exact {
    noRC := h.noRC.2.2
    pre := h.pre.2.2
    hyg := h.hyg.jp_cont
    binders := fun x hx => h.binders x (by simp [Code.binders, hx])
    fv := fun x hx => h.fv x (.inr hx)
    jpParams := fun p hp => h.jpParams p (by simp [Code.jpParams, hp])
    lvParams := fun p hp => h.lvParams p (by simp [Code.letValuesParams, hp])
    lets := fun d hd => h.lets d (by simp [Code.letDecls, hd])
    letsIn := fun d hd => h.letsIn d (by simp [Code.letDecls, hd])
    refs := fun f hf => h.refs f (.inr hf)
    types := h.types.2.2
    ssetTypes := h.ssetTypes.2.2
  }

theorem Static.letValuesK {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {hh}
    (h : Static G P V (.letValues ps f args k hh)) : Static G P V k where
  noRC := h.noRC.2
  pre := h.pre.2
  hyg := h.hyg.letValues_cont
  binders x hx := h.binders x (by simp [Code.binders, hx])
  fv x hx := by
    by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · exact h.binders x (by simp [Code.binders, hp])
    · exact h.fv x (.inr ⟨hp, hx⟩)
  jpParams p hp := h.jpParams p hp
  lvParams p hp := h.lvParams p (by simp [Code.letValuesParams, hp])
  lets d hd := h.lets d hd
  letsIn d hd := h.letsIn d hd
  refs f' hf := h.refs f' (.inr hf)
  types := h.types.2
  ssetTypes := h.ssetTypes.2

theorem Static.alt
    {cs : Cases .impure} {a : Alt .impure} (h : Static G P V (.cases cs)) (ha : a ∈ cs.alts)
    : Static G P V a.getCode := by
  have hb := Code.binders_sublist_of_mem ha
  rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
  have ha' : a ∈ alts := by simpa [Cases.alts] using ha
  exact {
    noRC := (Code.noRC_cases _).1 h.noRC a ha
    pre := Alts.all_iff.1 h.pre.2 a ha'
    hyg := h.hyg.alt ha
    binders := fun x hx => h.binders x (hb.subset hx)
    fv := fun x hx => h.fv x (.inr ((Alts.fv_iff alts x).2 ⟨a, ha', hx⟩))
    jpParams := fun p hp => h.jpParams p ((Alts.jpParams_iff alts p).2 ⟨a, ha', hp⟩)
    lvParams := fun p hp => h.lvParams p ((Alts.letValuesParams_iff alts p).2 ⟨a, ha', hp⟩)
    lets := fun d hd => h.lets d ((Alts.letDecls_iff alts d).2 ⟨a, ha', hd⟩)
    letsIn := fun d hd => h.letsIn d ((Alts.letDecls_iff alts d).2 ⟨a, ha', hd⟩)
    refs := fun f hf => h.refs f ((Alts.refs_iff alts f).2 ⟨a, ha', hf⟩)
    types := Alts.all_iff.1 h.types.2 a ha'
    ssetTypes := Alts.all_iff.1 h.ssetTypes.2 a ha'
  }

private theorem Static.storeK {c : Code .impure}
    (h : Static G P V c) (hn : Code.NoRC k) (hp : Code.LetValuesPreBoxing k)
    (hb : Code.binders k = Code.binders c) (hfv : ∀ z, Code.fv k z → Code.fv c z)
    (hj : ∀ z, Code.jfv k z → Code.jfv c z) (hjp : Code.jpParams k = Code.jpParams c)
    (hlv : Code.letValuesParams k = Code.letValuesParams c)
    (hl : Code.letDecls k = Code.letDecls c) (hr : ∀ f, Code.Refs k f → Code.Refs c f)
    (ht : Code.TypesClosed k) (hs : Code.SsetTypesClosed k) : Static G P V k where
  noRC := hn
  pre := hp
  hyg := h.hyg.cont hb hfv hj
  binders z hz := h.binders z (hb ▸ hz)
  fv z hz := h.fv z (hfv z hz)
  jpParams p hp := h.jpParams p (hjp ▸ hp)
  lvParams p hp := h.lvParams p (hlv ▸ hp)
  lets d hd := h.lets d (hl ▸ hd)
  letsIn d hd := h.letsIn d (hl ▸ hd)
  refs f hf := h.refs f (hr f hf)
  types := ht
  ssetTypes := hs

theorem Static.ssetK {i o : Nat} {y : FVarId} {hh} (h : Static G P V (.sset x i o y t k hh))
    : Static G P V k :=
  h.storeK h.noRC.2 h.pre.2 rfl (fun _ => .inr ∘ .inr) (fun _ => id) rfl rfl rfl (fun _ => id)
    h.types.2 h.ssetTypes.2

theorem Static.usetK {i : Nat} {y : FVarId} {hh} (h : Static G P V (.uset x i y k hh))
    : Static G P V k :=
  h.storeK h.noRC.2 h.pre.2 rfl (fun _ => .inr ∘ .inr) (fun _ => id) rfl rfl rfl (fun _ => id)
    h.types.2 h.ssetTypes.2

/-! ## `castVarIfNeeded` -/

theorem castVarIfNeeded_spec
    (G : Glob) (prev : List (Decl .impure)) (Γ : Binds) (x : FVarId) (et : Expr)
    (k : FVarId → BoxM (Code .impure)) (f : Expr → FVarId → Code .impure)
    (hk : ∀ y (Q : Code .impure → BAssn) (E : Exception → Prop),
      ⦃fun ctx st cc s => Q (f ctx.currDeclResultType y) ctx st cc s⦄ k y ⦃Q; E⦄)
    {post : Code .impure → BAssn} {epost : Exception → Prop}
    : ⦃fun ctx st cc s =>
      cc.phase = .impure ∧ Inv G prev ctx st s ∧ et.hasFVar = false ∧ (GKnown G → KnownImpureTy et)
        ∧ CastableVars G Γ (· = x) s
        ∧ ∀ r st' s',
          ((r = f ctx.currDeclResultType x ∧ st' = st ∧ s' = s
                ∧ ∃ tx, lctxType s.lctx x = some tx ∧ TypesEqv tx et = true)
              ∨ ∃ y n w,
                r = .let ⟨y, n, et, w⟩ (f ctx.currDeclResultType y)
                  ∧ (∀ Θ : TyCtx,
                    Θ x = lctxType s.lctx x → Cast (CachedBoxConst s'.auxDeclCache) Γ Θ x et w)
                  ∧ FreshAux st st' s.ngen s' [y]
                  ∧ (s'.lctx.letDecls .impure)[y]? = some ⟨y, n, et, w⟩)
            → LFrame (fun _ => False) s s' → Inv G prev ctx st' s'
            → post r ctx st' cc s'⦄
      castVarIfNeeded x et k
      ⦃post; epost⦄ := by
  unfold castVarIfNeeded
  vcgen [mkCast_spec G prev, hk]
  all_goals try assumption
  all_goals try (exact ‹GKnown G → KnownImpureTy et› ‹_›)
  all_goals have hc : CastableVars G Γ (fun y => y = x) _ := ‹_›
  case vc2 => exact ‹Inv G prev _ _ _›.lctxTypes
  case vc3 => exact (hc x rfl).1
  case vc4 =>
    rename_i hpost ht _ heq
    exact hpost _ _ _ (Or.inl ⟨rfl, rfl, rfl, _, ht, heq⟩) (LFrame.refl _ _) ‹Inv G prev _ _ _›
  all_goals try (exact Bool.eq_false_iff.2 (by assumption))
  all_goals try (exact ((hc x rfl).2.1 _ ‹_›).2.1 _ ‹_›)
  all_goals try (exact (hc.letFacts rfl ‹_›).2 _ ‹_›)
  case vc12 =>
    rename_i hpost _ _ _ _ s₃ hcast hfr hfa hinv'
    have ht := ‹lctxType _ x = some _›
    refine hpost _ _ _
      (Or.inr ⟨
        _,
        _,
        _,
        rfl,
        fun Θ hΘ => hcast Γ Θ (fun d hd => ((hc x rfl).2.1 d hd).1) (hΘ.trans ht),
        ?_,
        ?_
      ⟩)
      ?_ ?_
    · exact hfa.trans (FreshAux.of_fresh (Fresh.next _)) (lframe_addLetDecl _ rfl rfl rfl rfl)
        (fun _ h => h.elim)
    · simp (config := { zetaDelta := true })
    · refine LFrame.trans hfr ?_ (fun _ h => h) (fun _ h => h)
      exact lframe_addLetDecl _ rfl rfl rfl rfl
    · exact Inv.of_eq hinv' rfl rfl rfl rfl rfl (hinv'.lctxTypes.addLetDecl ‹et.hasFVar = false›)
        (NGLe.next _)

/-! ## The traversal -/

/-- The callees whose partial applications may be retargeted. -/
abbrev BR (G : Glob) : Name → Prop := BoxedRequired G.env (mkSigs G.sigs G.rls)

/--
The precondition of processing `c` with the constant bindings `Γ`, the join point parameters `Λ`
and the types `Θ`, which agree with the local context on the free variables and the join points of
`c`.
-/
structure Pre
    (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (Γ : Binds) (Λ : JpParams)
    (Θ : TyCtx) (c : Code .impure) (ctx : Ctx) (st : State) (cc : CompilerM.Context)
    (s : CompilerM.State)
    : Prop where
  phase : cc.phase = .impure
  inv : Inv G prev ctx st s
  rt : ctx.currDeclResultType.hasFVar = false
  pinv : PInv P s.lctx
  linv : LInv Γ c s.lctx
  vfresh : NGFresh s.ngen V
  goodΓ : ∀ x v, Γ x = some v → ∀ f, v = .fap f #[] → ¬ BoxingNameForm f
  letTypes
    : ∀ x, Code.fv c x → ∀ d, (s.lctx.letDecls .impure)[x]? = some d → ConstTyped G d.value d.type
  types : ∀ x, Code.fv c x → Θ x = lctxType s.lctx x
  jps : ∀ j, Code.jfv c j → ∃ d, (s.lctx.funDecls .impure)[j]? = some d ∧ Λ j = some d.params
  inLCtx : Code.InLCtx s.lctx c
  expects : GKnown G → Code.ExpectsKnown G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ c
  rlKnown : Code.All (fun | .returnValues .. => (G.rls[ctx.currDecl]?).isSome | _ => True) c

/-- The postcondition of processing `c`, as a precondition for `post`. -/
def Post
    (G : Glob) (prev : List (Decl .impure)) (P : List FVarId) (Γ : Binds) (Λ : JpParams) (Θ : TyCtx)
    (c : Code .impure) (post : Code .impure → BAssn)
    : BAssn := fun ctx st cc s =>
  ∀ c' st' s',
    Code.Box (BR G) (CachedBoxConst s'.auxDeclCache) G.sigs ctx.currDeclResultType
        G.rls[ctx.currDecl]? Γ (fun _ => none) Λ Θ c c'
      → (∃ ts, FreshAux st st' s.ngen s' ts ∧ (Code.binders c').Perm (Code.binders c ++ ts))
      → Code.TypesClosed c' → LFrame (fun x => x ∈ Code.binders c) s s' → PInv P s'.lctx
      → Code.InLCtx s'.lctx c' → Inv G prev ctx st' s'
      → post c' ctx st' cc s'

theorem Pre.castable
    {c : Code .impure} {cc : CompilerM.Context}
    (h : Pre G prev P V Γ Λ Θ c ctx st cc s) (hs : Static G P V c)
    {Q : FVarId → Prop} (hQ : ∀ x, Q x → Code.fv c x)
    : CastableVars G Γ Q s := by
  intro x hx
  have hfv := hQ x hx
  refine
    ⟨h.linv.1 x hfv, fun d hd => ⟨h.linv.2.1 x hfv d hd, fun f hf => ?_, h.letTypes x hfv d hd⟩, ?_⟩
  · exact h.goodΓ x _ (h.linv.2.1 x hfv d hd) f hf
  · intro i hi; exact h.vfresh x (hs.fv x hfv) i hi

theorem PInv.of_frame
    {S : FVarId → Prop} {s' : CompilerM.State}
    (h : PInv P s.lctx) (hf : LFrame S s s') (hv : NGFresh s.ngen V) (hPV : ∀ p ∈ P, p ∈ V)
    (hS : ∀ p ∈ P, ¬ S p)
    : PInv P s'.lctx :=
  h.frame hf fun p hp => ⟨hS p hp, hv.not_gen (hPV p hp)⟩

theorem getElem!_type_closed
    {ps : Array (Param .impure)} (h : ∀ p ∈ ps.toList, p.type.hasFVar = false) (i : Nat)
    : (ps[i]!).type.hasFVar = false := by
  by_cases hi : i < ps.size
  · rw [getElem!_pos ps i hi]; exact h _ (by simp)
  · rw [getElem!_neg ps i hi]; exact Expr.hasFVar_const _ _

theorem Pre.castable_after
    {c : Code .impure} {cc : CompilerM.Context} {s₁ : CompilerM.State}
    (h : Pre G prev P V Γ Λ Θ c ctx st cc s) (hs : Static G P V c)
    {S : FVarId → Prop} (hfr : LFrame S s s₁)
    {Q : FVarId → Prop} (hQ : ∀ x, Q x → Code.fv c x) (hS : ∀ x, Q x → ¬ S x)
    : CastableVars G Γ Q s₁ := by
  intro x hx
  have hc := h.castable hs hQ x hx
  have hV := hs.fv x (hQ x hx)
  have hl := hfr.lets x (hS x hx) (h.vfresh.not_gen hV)
  refine ⟨by rw [hl, hfr.params]; exact hc.1, by rw [hl]; exact hc.2.1, fun i hi => ?_⟩
  exact (h.vfresh.mono hfr.ngen) x hV i hi

theorem Pre.not_binder
    {c : Code .impure} {cc : CompilerM.Context}
    (_h : Pre G prev P V Γ Λ Θ c ctx st cc s) (hs : Static G P V c) (hx : Code.fv c x)
    : x ∉ Code.binders c :=
  hs.hyg.2 x (.inl hx)

/-- The type of a free variable of the processed code after a step that does not bind it. -/
theorem Pre.type_after
    {c : Code .impure} {cc : CompilerM.Context} {s₁ : CompilerM.State}
    (h : Pre G prev P V Γ Λ Θ c ctx st cc s) (hs : Static G P V c)
    {S : FVarId → Prop} (hfr : LFrame S s s₁)
    (hx : Code.fv c x) (hS : ¬ S x)
    : Θ x = lctxType s₁.lctx x := by
  rw [h.types x hx, hfr.lctxType hS (h.vfresh.not_gen (hs.fv x hx))]

theorem perm_snoc_fresh
    {c k k' : List FVarId} {ts ts' : List FVarId} (h : k'.Perm (k ++ ts)) (hc : k = c)
    : (ts' ++ k').Perm (c ++ (ts ++ ts')) := by
  grind

theorem not_mem_fresh
    {g g₁ g₂ : NameGenerator} {ts : List FVarId}
    (hv : NGFresh g V) (hle : NGLe g g₁) (hf : Fresh g₁ g₂ ts)
    {z : FVarId} (hz : z ∈ V)
    : z ∉ ts := fun h =>
  (hv.mono hle).not_gen hz (Fresh.genRange hf h)

theorem ne_curr
    {g g₁ : NameGenerator} (hv : NGFresh g V) (hle : NGLe g g₁) {z : FVarId} (hz : z ∈ V)
    : z ≠ ⟨g₁.curr⟩ := fun h =>
  (hv.mono hle).not_gen hz (h ▸ GenRange.curr g₁)

/--
A later step that only changes the entries of the variables `S` among the variables `V` of the
declaration, none of them among `bs`, and of the variables it generates does not change the entries
of the binders `bs'` of the output of an earlier step with input binders `bs`.
-/
theorem out_binders_kept
    {g g₁ g₂ : NameGenerator} {ts bs bs' : List FVarId} {S : FVarId → Prop}
    (hv : NGFresh g V) (hf : Fresh g g₁ ts) (hp : bs'.Perm (bs ++ ts)) (hV : ∀ x ∈ bs, x ∈ V)
    (hS : ∀ x, S x → x ∈ V ∧ x ∉ bs)
    : ∀ x ∈ bs', ¬ S x ∧ ¬ GenRange g₁ g₂ x := by
  intro x hx
  rcases List.mem_append.1 (hp.mem_iff.1 hx) with h | h
  · exact ⟨fun hs => (hS x hs).2 h, (hv.mono (Fresh.ngle hf)).not_gen (hV x h)⟩
  · exact ⟨fun hs => hv.not_gen (hS x hs).1 (Fresh.genRange hf h), (Fresh.genRange hf h).not_gen⟩

theorem ExpectVar.self {σ : CastVars} {T tx : Expr} (h : Θ x = some tx) (he : TypesEqv tx T = true)
    : ExpectVar Θ σ T x x :=
  .inl ⟨rfl, tx, h, he⟩

theorem ExpectVar.cast {Θ : TyCtx} {σ : CastVars} {T : Expr} {x y : FVarId}
    : ExpectVar (Θ.set y T) (σ.set y x) T x y :=
  .inr ⟨by simp [CastVars.set], by simp [TyCtx.set]⟩

/-- A relation of code without casts in scope holds in the scope of casts. -/
theorem Code.Box.lift
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)} {rt : Expr}
    {rl? : Option ResultLayout}
    {σ : CastVars} {Θ' : TyCtx} {c₁ c₂ : Code .impure} (hA : AuxLe Aux Aux')
    (hΘ : ∀ z, Code.fv c₁ z → Θ' z = Θ z) (h : Code.Box B Aux S rt rl? Γ (fun _ => none) Λ Θ c₁ c₂)
    : Code.Box B Aux' S rt rl? Γ σ Λ Θ' c₁ c₂ :=
  Code.Box.mono hA (none_le _) (fun z hz => hΘ z (hz.resolve_right fun h => h rfl)) h

theorem Alts.Box.lift
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)} {rt : Expr}
    {rl? : Option ResultLayout}
    {σ : CastVars} {Θ' : TyCtx} {alts₁ alts₂ : List (Alt .impure)}
    (hA : AuxLe Aux Aux') (hΘ : ∀ z, Alts.fv alts₁ z → Θ' z = Θ z)
    (h : Alts.Box B Aux S rt rl? Γ (fun _ => none) Λ Θ alts₁ alts₂)
    : Alts.Box B Aux' S rt rl? Γ σ Λ Θ' alts₁ alts₂ :=
  Alts.Box.mono hA (none_le _) (fun z hz => hΘ z (hz.resolve_right fun h => h rfl)) h

theorem Code.Box.aux_mono
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)} {rt : Expr}
    {rl? : Option ResultLayout}
    {σ : CastVars} {c₁ c₂ : Code .impure}
    (hA : AuxLe Aux Aux') (h : Code.Box B Aux S rt rl? Γ σ Λ Θ c₁ c₂)
    : Code.Box B Aux' S rt rl? Γ σ Λ Θ c₁ c₂ :=
  Code.Box.mono hA (fun _ _ h => h) (fun _ _ => rfl) h

/-- The arguments of `castArgsIfNeededAux` read the input arguments or their casts. -/
theorem ArgCast.argsExpect
    {l : LCtx} {ps : List (FVarId × FVarId × Expr)} {tf : Nat → Expr}
    {args args' : Array (Arg .impure)} (hsz : args'.size = args.size)
    (h : ∀ i (h₁ : i < args.size) (h₂ : i < args'.size), ArgCast l ps (tf i) args[i] args'[i])
    (hnd : (ps.map (·.1)).Nodup) (hΘ : ∀ z, Arg.fvar z ∈ args → Θ z = lctxType l z)
    (hx : ∀ z, Arg.fvar z ∈ args → z ∉ ps.map (·.1))
    : ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps) tf args args' := by
  refine ⟨hsz, fun i h₁ h₂ => ?_⟩
  have hi := h i h₁ h₂
  have hm : args[i] ∈ args := Array.getElem_mem h₁
  revert hi hm
  cases args[i] <;> cases args'[i] <;> simp only [ArgCast, ExpectArg] <;> try exact fun h _ => h
  rename_i z y
  rintro (⟨rfl, tx, htx, he⟩ | hmem) hm
  · exact .inl ⟨rfl, tx, by rw [TyCtx.setCasts_of_not_mem _ _ _ (hx _ hm), hΘ _ hm, htx], he⟩
  · exact .inr (setCasts_of_mem _ _ ps hnd hmem)

theorem LInv.frame_sub
    {c c' : Code .impure} {s₀ : CompilerM.State} (h : LInv Γ c s₀.lctx)
    (hfr : LFrame (fun x => x ∈ Code.binders c) s₀ s) (hv : NGFresh s₀.ngen V)
    (hfv : ∀ x, Code.fv c' x → Code.fv c x) (hj : ∀ j, Code.JumpsTo c' j → Code.JumpsTo c j)
    (hb : ∀ x, Code.fv c x → x ∉ Code.binders c) (hV : ∀ x, Code.fv c x → x ∈ V)
    : LInv Γ c' s.lctx := by
  refine ⟨fun x hx => ?_, fun x hx d hd => ?_, fun j hj' => hfr.funs j (h.2.2 j (hj j hj'))⟩
  · have hl := hfr.lets x (hb x (hfv x hx)) (hv.not_gen (hV x (hfv x hx)))
    rw [hl, hfr.params]
    exact h.1 x (hfv x hx)
  · have hl := hfr.lets x (hb x (hfv x hx)) (hv.not_gen (hV x (hfv x hx)))
    rw [hl] at hd
    exact h.2.1 x (hfv x hx) d hd

theorem LInv.addFunDecl {c : Code .impure} {l : LCtx} (h : LInv Γ c l) (d : FunDecl .impure)
    : LInv Γ c (l.addFunDecl d) := ⟨
  by simpa using h.1,
  by simpa using h.2.1,
  fun j hj => by simp [Std.HashMap.mem_insert, h.2.2 j hj]
⟩

theorem lframe_addFunDecl
    (s : CompilerM.State) (d : FunDecl .impure)
    (hp : ∀ d₀, (s.lctx.funDecls .impure)[d.fvarId]? = some d₀ → d₀.params = d.params)
    : LFrame (fun x => x = d.fvarId) s { s with lctx := s.lctx.addFunDecl d } where
  ngen := NGLe.refl _
  lets _ _ _ := by simp
  params := by simp
  funsEq j hj := by simp [Std.HashMap.getElem?_insert, Ne.symm hj]
  funsKept j e h := by
    by_cases hj : d.fvarId = j
    · subst hj
      exact ⟨d, by simp, (hp e h).symm⟩
    · exact ⟨e, by simp [Std.HashMap.getElem?_insert, hj, h], rfl⟩
  cache := ⟨[], rfl⟩

theorem Pre.jpValue
    {j : FVarId} {ps : Array (Param .impure)} {b : Code .impure} {cc : CompilerM.Context}
    (h : Pre G prev P V Γ Λ Θ (.jp ⟨j, n, ps, t, b⟩ k) ctx st cc s)
    (hs : Static G P V (.jp ⟨j, n, ps, t, b⟩ k))
    : Pre G prev P V Γ (Λ.set j ps) (Θ.bindParams ps.toList) b ctx st cc s := by
  have hP : ∀ x ∈ ps.toList.map (·.fvarId), x ∈ P := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hs.jpParams p (by simp [Code.jpParams, hp])
  have hin := h.inLCtx
  simp only [Code.inLCtx_jp, FunDecl.fvarId, FunDecl.params, FunDecl.value] at hin
  obtain ⟨hj, hps, hb, -⟩ := hin
  refine ⟨
    h.phase,
    h.inv,
    h.rt,
    h.pinv,
    ⟨fun x hx => ?_, fun x hx d hd => ?_, fun j' hj' => ?_⟩,
    h.vfresh,
    h.goodΓ,
    fun x hx d hd => ?_,
    fun x hx => ?_,
    fun j' hj' => ?_,
    hb,
    fun hg => (h.expects hg).1,
    h.rlKnown.2.1
  ⟩
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · exact .inr (h.pinv x (hP x hp)).2
    · exact h.linv.1 x (.inl ⟨hp, hx⟩)
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · rw [(h.pinv x (hP x hp)).1] at hd; cases hd
    · exact h.linv.2.1 x (.inl ⟨hp, hx⟩) d hd
  · exact h.linv.2.2 j' (.inl hj')
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · rw [(h.pinv x (hP x hp)).1] at hd; cases hd
    · exact h.letTypes x (.inl ⟨hp, hx⟩) d hd
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · refine TyCtx.bindParams_of_mem (lctxType s.lctx) Θ ps.toList (fun q hq => ?_) x hp
      exact lctxType_param (h.pinv q.fvarId (hP _ (List.mem_map_of_mem hq))).1 (hps q hq).1
    · rw [TyCtx.bindParams_of_not_mem _ _ _ hp]; exact h.types x (.inl ⟨hp, hx⟩)
  · obtain ⟨d, hd, hΛ⟩ := h.jps j' (.inl hj')
    refine ⟨d, hd, ?_⟩
    unfold JpParams.set
    split
    · rename_i he; subst he; rw [hj] at hd; cases hd; rfl
    · exact hΛ

theorem Pre.letValuesK
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {hh}
    {cc : CompilerM.Context}
    (h : Pre G prev P V Γ Λ Θ (.letValues ps f args k hh) ctx st cc s)
    (hs : Static G P V (.letValues ps f args k hh))
    : Pre G prev P V Γ Λ (Θ.bindParams ps.toList) k ctx st cc s := by
  have hP : ∀ x ∈ ps.toList.map (·.fvarId), x ∈ P := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hs.lvParams p (by simp [Code.letValuesParams, hp])
  obtain ⟨hps, hink⟩ := h.inLCtx
  refine ⟨
    h.phase,
    h.inv,
    h.rt,
    h.pinv,
    ⟨fun x hx => ?_, fun x hx d hd => ?_, h.linv.2.2⟩,
    h.vfresh,
    h.goodΓ,
    fun x hx d hd => ?_,
    fun x hx => ?_,
    h.jps,
    hink,
    fun hg => (h.expects hg).2,
    h.rlKnown.2
  ⟩
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · exact .inr (h.pinv x (hP x hp)).2
    · exact h.linv.1 x (.inr ⟨hp, hx⟩)
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · rw [(h.pinv x (hP x hp)).1] at hd; cases hd
    · exact h.linv.2.1 x (.inr ⟨hp, hx⟩) d hd
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · rw [(h.pinv x (hP x hp)).1] at hd; cases hd
    · exact h.letTypes x (.inr ⟨hp, hx⟩) d hd
  · by_cases hp : x ∈ ps.toList.map (·.fvarId)
    · refine TyCtx.bindParams_of_mem (lctxType s.lctx) Θ ps.toList (fun q hq => ?_) x hp
      exact lctxType_param (h.pinv q.fvarId (hP _ (List.mem_map_of_mem hq))).1 (hps q hq).1
    · rw [TyCtx.bindParams_of_not_mem _ _ _ hp]; exact h.types x (.inr ⟨hp, hx⟩)

def CodeSpec (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (c : Code .impure)
    : Prop :=
  ∀ (Γ : Binds) (Λ : JpParams) (Θ : TyCtx) (post : Code .impure → BAssn) (epost : Exception → Prop),
    Static G P V c
      → ⦃fun ctx st cc s =>
        Pre G prev P V Γ Λ Θ c ctx st cc s ∧ Post G prev P Γ Λ Θ c post ctx st cc s⦄
        c.explicitBoxing
        ⦃post; epost⦄

/-- `Pre` holds for a part `c'` of `c` after a step that only changes the binders of `c`. -/
theorem Pre.frame
    {c c' : Code .impure} {cc : CompilerM.Context} {ctx' : Ctx} {st' : State}
    {cc' : CompilerM.Context} {s' : CompilerM.State} (h : Pre G prev P V Γ Λ Θ c ctx st cc s)
    (hs : Static G P V c) (hfr : LFrame (fun x => x ∈ Code.binders c) s s')
    (hfv : ∀ z, Code.fv c' z → Code.fv c z) (hj : ∀ j, Code.JumpsTo c' j → Code.JumpsTo c j)
    (hjfv : ∀ j, Code.jfv c' j → Code.jfv c j) (hph : cc'.phase = .impure)
    (hinv : Inv G prev ctx' st' s') (hrt : ctx'.currDeclResultType.hasFVar = false)
    (hpinv : PInv P s'.lctx) (hin : Code.InLCtx s'.lctx c')
    (hex : GKnown G → Code.ExpectsKnown G.sigs ctx'.currDeclResultType G.rls[ctx'.currDecl]? Λ c')
    (hrl : Code.All (fun | .returnValues .. => (G.rls[ctx'.currDecl]?).isSome | _ => True) c')
    : Pre G prev P V Γ Λ Θ c' ctx' st' cc' s' := by
  have hl := fun z hz =>
    hfr.lets z (hs.hyg.2 z (.inl (hfv z hz))) (h.vfresh.not_gen (hs.fv z (hfv z hz)))
  refine ⟨
    hph,
    hinv,
    hrt,
    hpinv,
    h.linv.frame_sub hfr h.vfresh hfv hj (fun x hx => hs.hyg.2 x (.inl hx)) hs.fv,
    h.vfresh.mono hfr.ngen,
    h.goodΓ,
    fun z hz d hd => ?_,
    fun z hz => ?_,
    fun j hj' => ?_,
    hin,
    hex,
    hrl
  ⟩
  · exact h.letTypes z (hfv z hz) d (hl z hz ▸ hd)
  · rw [hfr.lctxType (hs.hyg.2 z (.inl (hfv z hz))) (h.vfresh.not_gen (hs.fv z (hfv z hz)))]
    exact h.types z (hfv z hz)
  · rw [hfr.funsEq j (hs.hyg.2 j (.inr (hjfv j hj')))]
    exact h.jps j (hjfv j hj')

theorem fv_of_mem_alts
    {cs : Cases .impure} {a : Alt .impure} (ha : a ∈ cs.alts) (hx : Code.fv a.getCode x)
    : Code.fv (.cases cs) x := by
  rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
  exact .inr ((Alts.fv_iff alts x).2 ⟨a, by simpa [Cases.alts] using ha, hx⟩)

theorem alts_mapM_spec
    (G : Glob) (prev : List (Decl .impure))
    (P V : List FVarId) (hPV : ∀ p ∈ P, p ∈ V)
    (Γ : Binds) (Λ : JpParams) (Θ : TyCtx)
    (cs : Cases .impure)
    (hs : Static G P V (.cases cs)) (ih : ∀ a ∈ cs.alts, CodeSpec G prev P V a.getCode)
    {ctx₀ : Ctx} {st₀ : State} {cc₀ : CompilerM.Context} {s₀ : CompilerM.State}
    (hpre₀ : Pre G prev P V Γ Λ Θ (.cases cs) ctx₀ st₀ cc₀ s₀)
    : ∀ (suff : List (Alt .impure)),
      (∀ a ∈ suff, a ∈ cs.alts) → (Alts.binders suff).Nodup
        → ∀ (post : List (Alt .impure) → BAssn) (epost : Exception → Prop),
          ⦃fun ctx st cc s =>
            cc.phase = .impure ∧ Inv G prev ctx st s ∧ ctx.currDeclResultType.hasFVar = false
              ∧ PInv P s.lctx ∧ LFrame (fun x => x ∈ Code.binders (.cases cs)) s₀ s
              ∧ Alts.InLCtx s.lctx suff
              ∧ (GKnown G → Alts.ExpectsKnown G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ suff)
              ∧ Alts.All (fun | .returnValues .. => (G.rls[ctx.currDecl]?).isSome | _ => True) suff
              ∧ ∀ alts' st' s',
                Alts.Box (BR G) (CachedBoxConst s'.auxDeclCache) G.sigs ctx.currDeclResultType
                    G.rls[ctx.currDecl]? Γ (fun _ => none) Λ Θ suff alts'
                  → (∃ ts,
                    FreshAux st st' s.ngen s' ts
                      ∧ (Alts.binders alts').Perm (Alts.binders suff ++ ts))
                  → Alts.TypesClosed alts' → LFrame (fun x => x ∈ Alts.binders suff) s s'
                  → PInv P s'.lctx → Alts.InLCtx s'.lctx alts' → Inv G prev ctx st' s'
                  → post alts' ctx st' cc s'⦄
          suff.mapM (fun a => do return a.updateCode (← a.getCode.explicitBoxing))
          ⦃post; epost⦄
  | [], _, _, post, epost => by
    rw [List.mapM_nil]
    vcgen
    rename_i _ hinv _ hpinv _ _ _ _ hpost
    exact hpost [] _ _ .nil ⟨[], FreshAux.of_fresh (Fresh.refl _), by simp⟩ trivial
      (LFrame.refl _ _) hpinv trivial hinv
  | a :: as, hmem, hnd, post, epost => by
    have ha := hmem a (by simp)
    have hnd' : (Code.binders a.getCode ++ Alts.binders as).Nodup := by simpa using hnd
    have has :=
      alts_mapM_spec G prev P V hPV Γ Λ Θ cs hs ih hpre₀ as
        (fun b hb => hmem b (by simp [hb]))
        (List.nodup_append.1 hnd').2.1
    have hsa := hs.alt ha
    have hca := ih a ha Γ Λ Θ
    rw [List.mapM_cons]
    vcgen [hca]
    case vc3 => exact hsa
    case vc1 =>
      rename_i hph hinv hrt hpinv hfr hin hex hrl _
      exact hpre₀.frame hs hfr
        (fun _ => fv_of_mem_alts ha)
        (fun _ => Code.jumpsTo_of_mem_alts ha)
        (fun j hj => (Code.jfv_cases _ _).2 ⟨a, ha, hj⟩)
        hph hinv hrt hpinv ((Alts.all_cons ..).1 hin).1
        (fun hg => (Alts.ExpectsKnown.cons (hex hg)).1)
        ((Alts.all_cons ..).1 hrl).1
    case vc2 =>
      rename_i hph hinv hrt hpinv hfr hin hex hrl hpost
      intro k' st₁ s₁ hbox hfresh htc hfr₁ hpinv₁ hin₁ hinv₁
      simp only [binderNameHint]
      have hb : ∀ x, x ∈ Code.binders a.getCode → x ∈ Code.binders (.cases cs) := fun x hx =>
        (Code.binders_sublist_of_mem ha).subset hx
      have hbs : ∀ x, x ∈ Alts.binders as → x ∈ V ∧ x ∉ Code.binders a.getCode := fun x hx => by
        obtain ⟨b, hb, hxb⟩ := Alts.exists_of_mem_binders hx
        exact ⟨
          hs.binders x
            ((Code.binders_sublist_of_mem (hmem b (List.mem_cons_of_mem _ hb))).subset hxb),
          fun h => (List.nodup_append.1 hnd').2.2 x h x hx rfl
        ⟩
      have hv₀ := hpre₀.vfresh
      have hv₁ : NGFresh _ V := hv₀.mono hfr.ngen
      vcgen [has]
      all_goals try assumption
      all_goals try (exact (Alts.ExpectsKnown.cons (hex ‹_›)).2)
      all_goals try (exact ((Alts.all_cons ..).1 hrl).2)
      case vc5 => exact hfr.trans hfr₁ (fun _ h => h) hb
      case vc6 =>
        refine Alts.InLCtx.congr as (fun z hz => ?_) ((Alts.all_cons ..).1 hin).2
        have hza : z ∉ Code.binders a.getCode := fun h =>
          (List.nodup_append.1 hnd').2.2 z h z hz rfl
        have hzV : z ∈ V := by grind
        exact ⟨
          hfr₁.lets z hza ((hv₀.mono hfr.ngen).not_gen hzV),
          hfr₁.funsEq z hza,
          by rw [hfr₁.params]
        ⟩
      case vc9 =>
        rename_i as' st₂ s₂ hbox' hfresh' htc' hfr₂ hpinv₂ hin₂ hinv₂
        obtain ⟨ts₁, hts₁, hp₁⟩ := hfresh
        obtain ⟨ts₂, hts₂, hp₂⟩ := hfresh'
        have hA := hfr₂.auxLe
        have hin₁' :=
          Code.InLCtx.lframe hin₁ hfr₂
            (out_binders_kept hv₁ hts₁.fresh hp₁ (fun x hx => hs.binders x (hb x hx)) hbs)
        rcases a with _ | ⟨info, k⟩ | ⟨k⟩
        · rename_i hh; cases hh
        all_goals
          simp only [Alt.updateCode, Alt.getCode] at hp₁ hbox htc hin₁' ⊢
          refine hpost _ _ _ ?_
            ⟨ts₁ ++ ts₂, hts₁.trans hts₂ hfr₂ (fun x hx => hv₁.not_gen (hbs x hx).1), ?_⟩
            ⟨htc, htc'⟩
            (hfr₁.trans hfr₂
              (fun x hx => by rw [Alts.binders_cons]; exact List.mem_append_left _ hx)
              fun x hx => by rw [Alts.binders_cons]; exact List.mem_append_right _ hx)
            hpinv₂ ⟨hin₁', hin₂⟩ hinv₂
        · exact .ctorAlt info (Code.Box.aux_mono hA hbox) hbox'
        · simp only [Alts.binders_cons, Alt.getCode]
          grind
        · exact .default (Code.Box.aux_mono hA hbox) hbox'
        · simp only [Alts.binders_cons, Alt.getCode]
          grind

theorem PInv.update {l : LCtx} (h : PInv P l) {d : LetDecl .impure} (hd : d.fvarId ∉ P)
    : PInv P (l.addLetDecl d) := by
  intro p hp
  have hne : d.fvarId ≠ p := fun he => hd (he ▸ hp)
  simp only [LCtx.letDecls_addLetDecl, LCtx.params_addLetDecl]
  rw [Std.HashMap.getElem?_insert_of_ne _ _ hne]
  exact h p hp

theorem Inv.addLet (h : Inv G prev ctx st s) {v : LetValue .impure} (ht : t.hasFVar = false)
    : Inv G prev ctx st { s with lctx := s.lctx.addLetDecl ⟨x, n, t, v⟩ } :=
  Inv.of_eq h rfl rfl rfl rfl rfl (h.lctxTypes.addLetDecl ht) (NGLe.refl _)

theorem Pre.letK
    {t' : Expr} {v : LetValue .impure} {cc : CompilerM.Context}
    (h : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k)) (ht' : t'.hasFVar = false)
    (hΘ : correctType G.sigs t v = t')
    : Pre G prev P V (Binds.set Γ x v) Λ (Θ.set x (correctType G.sigs t v)) k ctx st cc {
      s with
      lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩
    } := by
  have hfr :=
    lframe_update (s := s) (s' := { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ }) _ rfl rfl rfl
  refine ⟨
    h.phase,
    h.inv.addLet ht',
    h.rt,
    h.pinv.update (d := ⟨x, n, t', v⟩) (hs.lets ⟨x, n, t, v⟩ (List.mem_cons_self ..)),
    ⟨fun y hy => ?_, fun y hy d hd => ?_, fun j hj => by simpa using h.linv.2.2 j hj⟩,
    h.vfresh,
    ?_,
    fun y hy d hd => ?_,
    fun y hy => ?_,
    fun j hj => by simpa using h.jps j hj,
    Code.InLCtx.lframe h.inLCtx.2 hfr fun z hz =>
      ⟨fun he => hs.let_binder.2 (by subst he; exact hz), GenRange.irrefl _ _⟩,
    fun hg => (h.expects hg).2,
    h.rlKnown.2
  ⟩
  all_goals try by_cases he : y = x
  · subst he; simp
  · simpa [Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm he)] using h.linv.1 y (.inr ⟨he, hy⟩)
  · subst he; simp at hd; subst hd; simp [Binds.set]
  · simp only [LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm he)] at hd
    simpa [Binds.set, he] using h.linv.2.1 y (.inr ⟨he, hy⟩) d hd
  · intro y w hy f hf
    simp only [Binds.set] at hy
    split at hy
    · cases hy
      subst hf
      exact (hs.refs f (.inl ⟨#[], .inl rfl⟩)).2
    · exact h.goodΓ y w hy f hf
  · subst he
    simp only [LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert_self, Option.some.injEq] at hd
    subst hd
    obtain ⟨src, hsrc, c₀, hc₀, hmem⟩ := hs.letsIn ⟨y, n, t, v⟩ (List.mem_cons_self ..)
    exact ⟨src, hsrc, c₀, ⟨y, n, t, v⟩, hc₀, hmem, rfl, hΘ.symm⟩
  · simp only [LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert_of_ne _ _ (Ne.symm he)] at hd
    exact h.letTypes y (.inr ⟨he, hy⟩) d hd
  · subst he; simp [lctxType_addLetDecl, TyCtx.set, hΘ]
  · simpa [lctxType_addLetDecl, TyCtx.set, he] using h.types y (.inr ⟨he, hy⟩)

theorem frame_let
    {s₁ s₂ : CompilerM.State} {t' : Expr} {v : LetValue .impure} {S : FVarId → Prop}
    (hfr
      : LFrame (fun y => y ∈ Code.binders k) { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ } s₁)
    (hfr₂ : LFrame S s₁ s₂) (hS : ∀ y, S y → y ∈ Code.binders (.let ⟨x, n, t, v⟩ k))
    : LFrame (fun y => y ∈ Code.binders (.let ⟨x, n, t, v⟩ k)) s s₂ :=
  ((lframe_update (s' := { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ }) _ rfl rfl rfl).trans
    hfr
    (T := fun y => y ∈ Code.binders (.let ⟨x, n, t, v⟩ k))
    (fun y h => by simp [Code.binders, h])
    (fun y h => by simp [Code.binders, h])).trans hfr₂ (fun _ h => h) hS

theorem Static.correctType_eq
    {v : LetValue .impure} (hs : Static G P V (.let ⟨x, n, t, v⟩ k)) (hinv : Inv G prev ctx st s)
    : correctType s.impureSigs t v = correctType G.sigs t v :=
  correctType_congr fun f args hv => hinv.sigsFrame f (hs.refs f (.inl ⟨args, .inl hv⟩)).2

theorem finish_simple
    {t' : Expr} {v : LetValue .impure} {k' : Code .impure} {post : Code .impure → BAssn}
    {st₁ : State} {cc : CompilerM.Context} {s₁ : CompilerM.State}
    (hpost : Post G prev P Γ Λ Θ (.let ⟨x, n, t, v⟩ k) post ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    (hv : LetValue.Box (BR G) G.sigs Θ (fun _ => none) v v) (ht : t' = correctType G.sigs t v)
    (hsc : ∀ f as, v = .fvar f as → (correctType G.sigs t v).isScalar = false)
    (ht' : t'.hasFVar = false)
    (hbox : Code.Box (BR G) (CachedBoxConst s₁.auxDeclCache) G.sigs ctx.currDeclResultType
      G.rls[ctx.currDecl]?
      (Binds.set Γ x v)
      (fun _ => none)
      Λ (Θ.set x (correctType G.sigs t v)) k k')
    (hfresh : ∃ ts, FreshAux st st₁ s.ngen s₁ ts ∧ (Code.binders k').Perm (Code.binders k ++ ts))
    (htc : Code.TypesClosed k')
    (hfr
      : LFrame (fun y => y ∈ Code.binders k) { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ } s₁)
    (hpinv : PInv P s₁.lctx) (hink : Code.InLCtx s₁.lctx k')
    (hvf : NGFresh s.ngen V) (hinv : Inv G prev ctx st₁ s₁)
    : post (.let ⟨x, n, t', v⟩ k') ctx st₁ cc {
      s₁ with
      lctx := s₁.lctx.addLetDecl ⟨x, n, t', v⟩
    } := by
  subst ht
  have hxP : x ∉ P := hs.lets _ (List.mem_cons_self ..)
  obtain ⟨ts, hts, hperm⟩ := hfresh
  have hx := hs.let_binder
  have hfrx :=
    lframe_update (s := s₁)
      (s' := { s₁ with lctx := s₁.lctx.addLetDecl ⟨x, n, correctType G.sigs t v, v⟩ })
      ⟨x, n, correctType G.sigs t v, v⟩ rfl rfl rfl
  refine hpost _ _ _ (.let x n t _ v v hv rfl hsc hbox)
    ⟨ts, hts.lframe hfrx (fun y hy => hy ▸ hvf.not_gen hx.1), ?_⟩ ⟨ht', htc⟩
    (frame_let hfr (lframe_update _ rfl rfl rfl) (fun y h => by simp [Code.binders, h]))
    (hpinv.update hxP) ?_
    (Inv.of_eq hinv rfl rfl rfl rfl rfl (hinv.lctxTypes.addLetDecl ht') (NGLe.refl _))
  · grind [Code.binders]
  · exact Code.inLCtx_let.2 ⟨
      by simp,
      Code.InLCtx.lframe hink hfrx
        (out_binders_kept hvf hts.fresh hperm hs.letK.binders fun y hy => hy ▸ hx)
    ⟩

theorem Inv.boxedRequired
    (h : Inv G prev ctx st s)
    {f : Name} (hf : ¬ BoxingNameForm f) {sig : Signature .impure}
    (hsig : s.impureSigs[f]? = some sig)
    (hreq : RequiresBoxedVersion s.env ⟨sig, s.resultLayouts[sig.name]?⟩ = true)
    : BR G f := by
  rw [h.sigsFrame f hf] at hsig
  rw [h.sigNames f sig hsig, h.store.env, h.store.rls] at hreq
  exact ⟨⟨sig, G.rls[f]?⟩, by simp [mkSigs, hsig], hreq⟩

theorem Inv.not_boxedRequired
    (h : Inv G prev ctx st s)
    {f : Name} (hf : ¬ BoxingNameForm f)
    {sig : Signature .impure}
    (hsig : s.impureSigs[f]? = some sig)
    (hreq : ¬ RequiresBoxedVersion s.env ⟨sig, s.resultLayouts[sig.name]?⟩ = true)
    : ¬ BR G f := by
  rintro ⟨sig', hsig', hreq'⟩
  simp only [mkSigs] at hsig'
  rw [← h.sigsFrame f hf, hsig] at hsig'
  cases hsig'
  rw [h.sigNames f sig ((h.sigsFrame f hf).symm.trans hsig), h.store.env, h.store.rls] at hreq
  exact hreq hreq'

/-- The arguments of a `let` read the input arguments or their casts (`castArgsIfNeededAux`). -/
theorem Pre.argsExpect_let
    {t' : Expr} {v : LetValue .impure} {cc : CompilerM.Context} {s₁ s₂ : CompilerM.State}
    {args args' : Array (Arg .impure)} {tf : Nat → Expr} {ps : List (FVarId × FVarId × Expr)}
    (hpre : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    (hfr
      : LFrame (fun y => y ∈ Code.binders k) { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ } s₁)
    (hP : ∀ y, Arg.fvar y ∈ args → LetValue.fv v y) (hsz : args'.size = args.size)
    (hrel
      : ∀ i (h₁ : i < args.size) (h₂ : i < args'.size), ArgCast s₁.lctx ps (tf i) args[i] args'[i])
    (hfresh₂ : Fresh s₁.ngen s₂.ngen (ps.map (·.1)))
    : ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps) tf args args' :=
  ArgCast.argsExpect hsz hrel hfresh₂.2.2.1
    (fun z hz =>
      hpre.type_after hs (frame_let hfr (LFrame.refl (fun _ => False) s₁) (fun _ h => h.elim))
        (.inl (hP z hz)) (hs.hyg.2 z (.inl (.inl (hP z hz)))))
    (fun z hz => not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv z (.inl (hP z hz))))

/-- The casts of the arguments of a `let` are casts of variables of the input. -/
theorem Pre.attachHyp
    {t' : Expr} {v : LetValue .impure} {cc : CompilerM.Context} {s₁ s₂ : CompilerM.State}
    {Q : FVarId → Expr → Prop} {ps : List (FVarId × FVarId × Expr)}
    (hpre : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    (hfr
      : LFrame (fun y => y ∈ Code.binders k) { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ } s₁)
    (hP : ∀ y T, Q y T
      → Code.HeadExpects G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ (.let ⟨x, n, t, v⟩ k)
        y T)
    (hfresh₂ : Fresh s₁.ngen s₂.ngen (ps.map (·.1)))
    : ∀ y T, Q y T → Θ y = lctxType s₁.lctx y ∧ y ∉ ps.map (·.1) := by
  intro y T hy
  have hv : LetValue.fv v y := (hP y T hy).headReads
  exact ⟨
    hpre.type_after hs (frame_let hfr (LFrame.refl (fun _ => False) s₁) (fun _ h => h.elim))
      (.inl hv) (hs.hyg.2 y (.inl (.inl hv))),
    not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv y (.inl hv))
  ⟩

theorem finish_casts
    (hPV : ∀ p ∈ P, p ∈ V)
    {v v' : LetValue .impure} {k' : Code .impure} {post : Code .impure → BAssn} {st₁ st₂ : State}
    {cc : CompilerM.Context} {s₁ s₂ : CompilerM.State} {args args' : Array (Arg .impure)}
    {tf : Nat → Expr} {cs : Array (CodeDecl .impure)}
    (hpre : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s)
    (hpost : Post G prev P Γ Λ Θ (.let ⟨x, n, t, v⟩ k) post ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    (hP : ∀ y T,
      ArgCastOf args tf y T
        → Code.HeadExpects G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ
          (.let ⟨x, n, t, v⟩ k) y T)
    (hfv : ∀ y, Arg.fvar y ∈ args → LetValue.fv v y)
    (hv : ∀ ps,
      ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps) tf args args'
        → LetValue.Box (BR G) G.sigs (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps) v
          v')
    (hsc : ∀ f as, v = .fvar f as → (correctType G.sigs t v).isScalar = false)
    (hbox : Code.Box (BR G) (CachedBoxConst s₁.auxDeclCache) G.sigs ctx.currDeclResultType
      G.rls[ctx.currDecl]?
      (Binds.set Γ x v)
      (fun _ => none)
      Λ (Θ.set x (correctType G.sigs t v)) k k')
    (hfresh : ∃ ts, FreshAux st st₁ s.ngen s₁ ts ∧ (Code.binders k').Perm (Code.binders k ++ ts))
    (hres : CastsResult Γ args tf st₁ s₁ st₂ s₂ args' cs) (htc : Code.TypesClosed k')
    (hfr : LFrame
      (fun y => y ∈ Code.binders k)
      { s with lctx := s.lctx.addLetDecl ⟨x, n, correctType s.impureSigs t v, v⟩ } s₁)
    (hfr₂ : LFrame (fun _ => False) s₁ s₂) (hpinv : PInv P s₁.lctx) (hink : Code.InLCtx s₁.lctx k')
    (hinv : Inv G prev ctx st₂ s₂)
    : post (cs.toList.foldr attachCodeDecl (.let ⟨x, n, correctType s.impureSigs t v, v'⟩ k')) ctx
      st₂ cc { s₂ with lctx := s₂.lctx.addLetDecl ⟨x, n, correctType s.impureSigs t v, v'⟩ } := by
  obtain ⟨ps, hcd, hsz, hrel, hfa₂, hlr⟩ := hres
  have hv := hv ps (hpre.argsExpect_let hs hfr hfv hsz hrel hfa₂.fresh)
  have ht' := correctType_hasFVar hpre.inv.sigsTypes hs.types.1 v
  rw [hs.correctType_eq hpre.inv] at hfr ht' ⊢
  have hxP : x ∉ P := hs.lets _ (List.mem_cons_self ..)
  obtain ⟨ts, hts, hperm⟩ := hfresh
  have hfresh₂ := hfa₂.fresh
  have hx := hs.let_binder
  have hvf := hpre.vfresh
  have hfrx :=
    lframe_update (s := s₂)
      (s' := { s₂ with lctx := s₂.lctx.addLetDecl ⟨x, n, correctType G.sigs t v, v'⟩ })
      ⟨x, n, correctType G.sigs t v, v'⟩ rfl rfl rfl
  have hpinv₂ := hpinv.of_frame hfr₂ ((hpre.vfresh).mono hfr.ngen) hPV fun _ _ h => h
  have hΘ
      : ∀ z,
        Code.fv k z
          → ((TyCtx.setCasts Θ ps).set x (correctType G.sigs t v)) z
            = (Θ.set x (correctType G.sigs t v)) z := by
    intro z hz
    by_cases he : z = x
    · subst he; simp [TyCtx.set]
    · rw [TyCtx.set_ne _ he, TyCtx.set_ne _ he]
      exact TyCtx.setCasts_of_not_mem _ _ _
        (not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv z (.inr ⟨he, hz⟩)))
  refine hpost _ _ _
    (hcd.attach hP (hpre.attachHyp hs hfr hP hfresh₂)
      (.let x n t _ v v' hv rfl hsc (Code.Box.lift hfr₂.auxLe hΘ hbox)))
    ⟨
      ts ++ ps.map (·.1),
      (hts.trans hfa₂ hfr₂ (fun _ h => h.elim)).lframe hfrx (fun y hy => hy ▸ hvf.not_gen hx.1),
      ?_
    ⟩
    (hcd.typesClosed ⟨ht', htc⟩)
    (frame_let hfr
      ((hfr₂.trans (lframe_update _ rfl rfl rfl)
        (T := fun y => y = x)
        (fun _ h => h.elim)
        (fun _ h => h)))
      (fun y h => by simp [Code.binders, h]))
    (hpinv₂.update hxP) ?_
    (Inv.of_eq hinv rfl rfl rfl rfl rfl (hinv.lctxTypes.addLetDecl ht') (NGLe.refl _))
  · rw [hcd.binders]
    simp only [Code.binders]
    grind
  · refine (hlr.lframe hfrx fun y hy => hy ▸ (hvf.mono hfr.ngen).not_gen hx.1).attach ?_
    exact Code.inLCtx_let.2 ⟨
      by simp,
      Code.InLCtx.lframe hink
        (hfr₂.trans hfrx (T := fun y => y = x) (fun _ h => h.elim) (fun _ h => h))
        (out_binders_kept hvf hts.fresh hperm hs.letK.binders fun y hy => hy ▸ hx)
    ⟩

theorem finish_result
    (hPV : ∀ p ∈ P, p ∈ V)
    {t' : Expr} {f : FVarId} {args args' : Array (Arg .impure)} {k' r : Code .impure}
    {post : Code .impure → BAssn} {st₁ st₃ : State} {cc : CompilerM.Context}
    {s₁ s₂ s₃ : CompilerM.State} {tf : Nat → Expr} {cs : List (CodeDecl .impure)}
    {ps : List (FVarId × FVarId × Expr)}
    (hpre : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, .fvar f args⟩ k) ctx st cc s)
    (hpost : Post G prev P Γ Λ Θ (.let ⟨x, n, t, .fvar f args⟩ k) post ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, .fvar f args⟩ k))
    (hP : ∀ y T,
      ArgCastOf args tf y T
        → Code.HeadExpects G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ
          (.let ⟨x, n, t, .fvar f args⟩ k) y T)
    (hcd
      : CastDecls (CachedBoxConst s₂.auxDeclCache) Γ (lctxType s₁.lctx) (ArgCastOf args tf) cs ps)
    (hv : LetValue.Box (BR G) G.sigs (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps)
      (.fvar f args) (.fvar f args'))
    (ht : t' = correctType G.sigs t (.fvar f args)) (ht' : t'.hasFVar = false)
    (hbox : Code.Box (BR G) (CachedBoxConst s₁.auxDeclCache) G.sigs ctx.currDeclResultType
      G.rls[ctx.currDecl]?
      (Binds.set Γ x (.fvar f args))
      (fun _ => none)
      Λ (Θ.set x (correctType G.sigs t (.fvar f args))) k k')
    (hfresh : ∃ ts, FreshAux st st₁ s.ngen s₁ ts ∧ (Code.binders k').Perm (Code.binders k ++ ts))
    (hfa₂ : FreshAux st₁ st₃ s₁.ngen s₂ (ps.map (·.1))) (hlr : LetsRec s₁.ngen s₂ cs)
    (htc : Code.TypesClosed k')
    (hfr : LFrame
      (fun y => y ∈ Code.binders k)
      { s with lctx := s.lctx.addLetDecl ⟨x, n, t', .fvar f args⟩ } s₁)
    (hfr₂ : LFrame (fun _ => False) s₁ s₂) (hpinv : PInv P s₁.lctx) (hink : Code.InLCtx s₁.lctx k')
    (hr : ResultCast (.let ⟨x, n, t, .fvar f args⟩ k) ⟨x, n, t', .fvar f args'⟩ k' r
      { s₂ with lctx := s₂.lctx.addLetDecl ⟨x, n, t', .fvar f args'⟩ } s₃)
    (hfr₃
      : LFrame (fun y => y = x) { s₂ with lctx := s₂.lctx.addLetDecl ⟨x, n, t', .fvar f args'⟩ } s₃)
    (hinv : Inv G prev ctx st₃ s₃)
    : post (cs.foldr attachCodeDecl r) ctx st₃ cc s₃ := by
  subst t'
  have hxP : x ∉ P := hs.lets _ (List.mem_cons_self ..)
  replace hfr₃ :=
    (lframe_update (s' := { s₂ with lctx := s₂.lctx.addLetDecl ⟨x, n, _, .fvar f args'⟩ }) _ rfl rfl
      rfl).trans hfr₃ (T := fun y => y = x) (fun _ h => h) (fun _ h => h)
  obtain ⟨ts, hts, hperm⟩ := hfresh
  have hfresh₂ := hfa₂.fresh
  have hx := hs.let_binder
  have hvf := hpre.vfresh
  have hfa₁₂ := hts.trans hfa₂ hfr₂ (fun _ h => h.elim)
  have hlr₃ := hlr.lframe hfr₃ fun y hy => hy ▸ (hvf.mono hfr.ngen).not_gen hx.1
  have hfr₂₃ := hfr₂.trans hfr₃ (T := fun y => y = x) (fun _ h => h.elim) (fun _ h => h)
  have hink₃ :=
    Code.InLCtx.lframe hink hfr₂₃
      (out_binders_kept hvf hts.fresh hperm hs.letK.binders fun y hy => hy ▸ hx)
  have hA := hfr₂₃.auxLe
  have hA₂ := hfr₃.auxLe
  have hpinv₃ :=
    (hpinv.of_frame hfr₂ ((hpre.vfresh).mono hfr.ngen) hPV fun _ _ h => h).of_frame hfr₃
      ((hpre.vfresh).mono (hfr.ngen.trans hfr₂.ngen)) hPV fun p hp h => hxP (h ▸ hp)
  have hfrc := frame_let (t := t) hfr hfr₂₃ (fun y h => by simp [Code.binders, h])
  have hnp : ∀ z, Code.fv k z → z ≠ x → z ∉ ps.map (·.1) := fun z hz he =>
    not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv z (.inr ⟨he, hz⟩))
  rcases hr with ⟨rfl, hsc, hs₃⟩ | ⟨n₂, rfl, hsc, hng, hl₃⟩
  · have hΘ
        : ∀ z,
          Code.fv k z
            → ((TyCtx.setCasts Θ ps).set x (correctType G.sigs t (.fvar f args))) z
              = (Θ.set x (correctType G.sigs t (.fvar f args))) z := by
      intro z hz
      by_cases he : z = x
      · subst he; simp [TyCtx.set]
      · grind [TyCtx.set_ne, TyCtx.setCasts_of_not_mem]
    refine hpost _ _ _
      (hcd.mono hA₂
        |>.attach hP (hpre.attachHyp hs hfr hP hfresh₂)
          (.let x n t _ _ _ hv rfl (fun _ _ _ => hsc) (Code.Box.lift hA hΘ hbox)))
      ⟨ts ++ ps.map (·.1), hfa₁₂.lframe hfr₃ (fun y hy => hy ▸ hvf.not_gen hx.1), ?_⟩
      ((hcd.mono hA₂).typesClosed ⟨ht', htc⟩) hfrc hpinv₃ ?_ hinv
    · rw [(hcd.mono hA₂).binders]
      simp only [Code.updateLet!, Code.binders]
      grind
    · refine hlr₃.attach ?_
      simp only [Code.updateLet!, Code.inLCtx_let]
      exact ⟨by rw [hs₃]; simp, hink₃⟩
  · have hΘ
        : ∀ z,
          Code.fv k z
            → (((TyCtx.setCasts Θ ps).set ⟨s₂.ngen.curr⟩ ImpureType.tobject).set x
                  (correctType G.sigs t (.fvar f args)))
                z
              = (Θ.set x (correctType G.sigs t (.fvar f args))) z := by
      intro z hz
      by_cases he : z = x
      · subst he; simp [TyCtx.set]
      · have hzV := hs.fv z (.inr ⟨he, hz⟩)
        rw [TyCtx.set_ne _ he, TyCtx.set_ne _ he,
          TyCtx.set_ne _ (ne_curr hpre.vfresh (hfr.ngen.trans hfr₂.ngen) hzV)]
        exact TyCtx.setCasts_of_not_mem _ _ _ (hnp z hz he)
    refine hpost _ _ _
      (hcd.mono hA₂
        |>.attach hP (hpre.attachHyp hs hfr hP hfresh₂)
          (.letCast x n t _ f args _ n₂ _ hv rfl hsc (Code.Box.lift hA hΘ hbox)))
      ⟨
        ts ++ ps.map (·.1) ++ [⟨s₂.ngen.curr⟩],
        hfa₁₂.trans (FreshAux.of_fresh (by simpa using (Fresh.next _).trans (Fresh.nil hng))) hfr₃
          (fun y hy => hy ▸ hvf.not_gen hx.1),
        ?_
      ⟩
      ((hcd.mono hA₂).typesClosed ⟨Expr.hasFVar_const _ _, ht', htc⟩) hfrc hpinv₃ ?_ hinv
    · rw [(hcd.mono hA₂).binders]
      simp only [Code.binders]
      grind
    · refine hlr₃.attach ?_
      have hne : (⟨s₂.ngen.curr⟩ : FVarId) ≠ x := (ne_curr hvf (hfr.ngen.trans hfr₂.ngen) hx.1).symm
      simp only [Code.inLCtx_let]
      refine ⟨?_, ?_, hink₃⟩
      · rw [hl₃]
        simp [Std.HashMap.getElem_insert, Ne.symm hne]
      · rw [hl₃]; simp

theorem CtorInfo.type_isScalar (i : CtorInfo) : ImpureType.Lean.Expr.isScalar i.type = false := by
  grind [ImpureType.Lean.Expr.isScalar, ImpureType.object, ImpureType.tagged, CtorInfo.type]

theorem Pre.castable_let
    {t' : Expr} {v : LetValue .impure} {cc : CompilerM.Context} {s₁ : CompilerM.State}
    {args : Array (Arg .impure)} (hpre : Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s)
    (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    (hfr
      : LFrame (fun y => y ∈ Code.binders k) { s with lctx := s.lctx.addLetDecl ⟨x, n, t', v⟩ } s₁)
    (hP : ∀ y, Arg.fvar y ∈ args → LetValue.fv v y)
    : CastableVars G Γ (fun y => Arg.fvar y ∈ args) s₁ :=
  hpre.castable_after hs (frame_let hfr (LFrame.refl (fun _ => False) s₁) (fun _ h => h.elim))
    (fun y hy => .inl (hP y hy))
    (fun y hy => hs.hyg.2 y (.inl (.inl (hP y hy))))

def LetSpec
    (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (code : Code .impure)
    (decl : LetDecl .impure) (k : Code .impure)
    : Prop :=
  code = .let decl k
    → ∀ (Γ : Binds) (Λ : JpParams) (Θ : TyCtx) (post : Code .impure → BAssn)
        (epost : Exception → Prop),
      Static G P V code
        → ⦃fun ctx st cc s =>
          Pre G prev P V Γ Λ Θ code ctx st cc s ∧ Post G prev P Γ Λ Θ code post ctx st cc s⦄
          Code.explicitBoxing.visitLet code decl k
          ⦃post; epost⦄

def VisitLetSpec
    (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (x : FVarId) (n : Name) (t : Expr)
    (v : LetValue .impure) (k : Code .impure)
    : Prop :=
  ∀ (Γ : Binds) (Λ : JpParams) (Θ : TyCtx) (post : Code .impure → BAssn) (epost : Exception → Prop),
    Static G P V (.let ⟨x, n, t, v⟩ k)
      → ⦃fun ctx st cc s =>
        Pre G prev P V Γ Λ Θ (.let ⟨x, n, t, v⟩ k) ctx st cc s
          ∧ Post G prev P Γ Λ Θ (.let ⟨x, n, t, v⟩ k) post ctx st cc s⦄
        Code.explicitBoxing.visitLet (.let ⟨x, n, t, v⟩ k) ⟨x, n, t, v⟩ k
        ⦃post; epost⦄

theorem Static.sigs_isSome {v : LetValue .impure} (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    : ∀ f args,
      v = .fap f args
        → ∀ (s : CompilerM.State) ctx st, Inv G prev ctx st s → (s.impureSigs[f]?).isSome := by
  intro f args hv s ctx st hinv
  rw [hinv.store.sigs]
  exact saveSigs_isSome _ _ _ (hs.refs f (.inl ⟨args, .inl hv⟩)).1

theorem Static.sigs_isSome_pap {v : LetValue .impure} (hs : Static G P V (.let ⟨x, n, t, v⟩ k))
    : ∀ f args,
      v = .pap f args
        → ∀ (s : CompilerM.State) ctx st, Inv G prev ctx st s → (s.impureSigs[f]?).isSome := by
  intro f args hv s ctx st hinv
  rw [hinv.store.sigs]
  exact saveSigs_isSome _ _ _ (hs.refs f (.inl ⟨args, .inr hv⟩)).1

/-- The let values that `visitLet` only retypes. -/
def LetValue.Simple : LetValue .impure → Prop
  | .erased | .lit .. | .oproj .. | .uproj .. | .sproj .. | .reset .. => True
  | _ => False

set_option hygiene false in
/-- The common part of the proofs of the cases of `visitLet`. -/
macro "letPrefix" : tactic =>
  `(tactic| (
    rw [Code.explicitBoxing.visitLet]
    vcgen [hk]
    all_goals first
      | exact hs.letK
      | (rename_i hpre _; exact hpre.letK hs (correctType_hasFVar hpre.inv.sigsTypes hs.types.1 _)
          (hs.correctType_eq hpre.inv).symm)
      | exact hs.pre.1
      | (rename_i hpre _ f args hv; exact hsigs f args hv _ _ _ hpre.inv)
      | exact hs.pre.1.elim
      | skip
    rename_i hpre hpost
    intro k' st₁ s₁ hbox hfresh htc hfr hpinv hink hinv
    simp only [binderNameHint]))

set_option hygiene false in
/-- The side conditions of casting the arguments of a `let` (`castArgsIfNeededAux_spec`). -/
macro "letArgs" : tactic =>
  `(tactic| all_goals try first
    | exact Expr.hasFVar_const _ _
    | exact hpre.phase
    | exact hinv
    | (intros; exact Code.ExpectsKnown.head (hpre.expects ‹_›) _ _ ⟨Array.mem_of_getElem? ‹_›, rfl⟩)
    | exact hpre.castable_let hs hfr fun y hy => by first | exact hy | exact .inr hy)

theorem visitLet_simple
    (ihk : CodeSpec G prev P V k) {v : LetValue .impure} (hv : LetValue.Simple v)
    : VisitLetSpec G prev P V x n t v k := by
  intro Γ Λ Θ post epost hs
  have hk := ihk (Binds.set Γ x v) Λ (Θ.set x (correctType G.sigs t v))
  have hsigs := hs.sigs_isSome (prev := prev)
  cases v <;> simp only [LetValue.Simple] at hv
  all_goals
    letPrefix
    vcgen
    refine finish_simple hpost hs ?_ (hs.correctType_eq hpre.inv)
      (fun _ _ h => nomatch h)
      (correctType_hasFVar hpre.inv.sigsTypes hs.types.1 _) hbox hfresh htc hfr hpinv hink
      hpre.vfresh hinv
    constructor

theorem visitLet_ctor
    (hPV : ∀ p ∈ P, p ∈ V) (ihk : CodeSpec G prev P V k) {i : CtorInfo} {args : Array (Arg .impure)}
    : VisitLetSpec G prev P V x n t (.ctor i args) k := by
  intro Γ Λ Θ post epost hs
  have hk := ihk (Binds.set Γ x (.ctor i args)) Λ (Θ.set x (correctType G.sigs t (.ctor i args)))
  have hsigs := hs.sigs_isSome (prev := prev)
  letPrefix
  vcgen [boxArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
  letArgs
  case vc1 => simp [correctType, CtorInfo.type_isScalar] at *
  rename_i hres hfr₂ hinv₂
  rw [attachCodeDecls_eq_foldr]
  simp only [Code.updateLet!, LetValue.updateArgs!]
  exact finish_casts hPV hpre hpost hs
    (fun y T ⟨_, hj, hT⟩ => ⟨Array.mem_of_getElem? hj, hT⟩)
    (fun _ h => h)
    (fun _ => .ctor _)
    (fun _ _ h => nomatch h)
    hbox hfresh hres htc hfr hfr₂ hpinv hink hinv₂

theorem visitLet_reuse
    (hPV : ∀ p ∈ P, p ∈ V) (ihk : CodeSpec G prev P V k)
    {y : FVarId} {i : CtorInfo} {u : Bool} {args : Array (Arg .impure)}
    : VisitLetSpec G prev P V x n t (.reuse y i u args) k := by
  intro Γ Λ Θ post epost hs
  have hk :=
    ihk (Binds.set Γ x (.reuse y i u args)) Λ (Θ.set x (correctType G.sigs t (.reuse y i u args)))
  have hsigs := hs.sigs_isSome (prev := prev)
  letPrefix
  vcgen [boxArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
  letArgs
  rename_i hres hfr₂ hinv₂
  rw [attachCodeDecls_eq_foldr]
  simp only [Code.updateLet!, LetValue.updateArgs!]
  exact finish_casts hPV hpre hpost hs
    (fun y T ⟨_, hj, hT⟩ => ⟨Array.mem_of_getElem? hj, hT⟩)
    (fun _ h => .inr h)
    (fun _ => .reuse _ _ _)
    (fun _ _ h => nomatch h)
    hbox hfresh hres htc hfr hfr₂ hpinv hink hinv₂

theorem visitLet_fvar
    (hPV : ∀ p ∈ P, p ∈ V) (ihk : CodeSpec G prev P V k) {f : FVarId} {args : Array (Arg .impure)}
    : VisitLetSpec G prev P V x n t (.fvar f args) k := by
  intro Γ Λ Θ post epost hs
  have hk := ihk (Binds.set Γ x (.fvar f args)) Λ (Θ.set x (correctType G.sigs t (.fvar f args)))
  have hsigs := hs.sigs_isSome (prev := prev)
  letPrefix
  vcgen [boxArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ, unboxResultIfNeeded_spec G prev]
  case vc6 => exact ‹Inv G prev _ _ _›.addLet (correctType_hasFVar hpre.inv.sigsTypes hs.types.1 _)
  case vc7 => exact correctType_hasFVar hpre.inv.sigsTypes hs.types.1 _
  letArgs
  rename_i _ _ hres hfr₂ _ _ hr hfr₃ hinv₃
  obtain ⟨ps, hcd, hsz, hrel, hfa₂, hlr⟩ := hres
  rw [attachCodeDecls_eq_foldr]
  simp only [LetValue.updateArgs!] at hr hfr₃
  exact finish_result hPV hpre hpost hs
    (fun y T ⟨_, hj, hT⟩ => ⟨Array.mem_of_getElem? hj, hT⟩)
    hcd (.fvar _ (hpre.argsExpect_let hs hfr (fun y hy => .inr hy) hsz hrel hfa₂.fresh))
    (hs.correctType_eq hpre.inv) (correctType_hasFVar hpre.inv.sigsTypes hs.types.1 _) hbox hfresh
    hfa₂ hlr htc hfr hfr₂ hpinv hink hr hfr₃ hinv₃

theorem visitLet_fap
    (hPV : ∀ p ∈ P, p ∈ V) (ihk : CodeSpec G prev P V k) {f : Name} {args : Array (Arg .impure)}
    : VisitLetSpec G prev P V x n t (.fap f args) k := by
  intro Γ Λ Θ post epost hs
  have hk := ihk (Binds.set Γ x (.fap f args)) Λ (Θ.set x (correctType G.sigs t (.fap f args)))
  have hsigs := hs.sigs_isSome (prev := prev)
  have hf : ¬ BoxingNameForm f := (hs.refs f (.inl ⟨args, .inl rfl⟩)).2
  letPrefix
  vcgen [castArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
  case vc3 => rename_i hsig i; exact getElem!_type_closed (hinv.sigsTypes f _ hsig).2 i
  letArgs
  case vc8 =>
    rename_i o hn ho
    exact hn _ (ho.symm.trans (Option.some_get (hsigs f _ rfl s₁ _ _ hinv)).symm)
  case vc4 =>
    intros
    rename_i sig hsig _ _ _ _
    exact Code.ExpectsKnown.head (hpre.expects ‹_›) _ _
      ⟨sig, _, (hinv.sigsFrame f hf).symm.trans hsig, ‹_›, rfl⟩
  case vc6 =>
    rename_i sig hsig _ _ _ _ _
    rw [hs.correctType_eq hpre.inv]
    simp only [correctType, (hinv.sigsFrame f hf).symm.trans hsig]
    exact TypesEqv.refl _
  rename_i sig hsig _ _ hres hfr₂ hinv₂
  have hsig' : G.sigs[f]? = some sig := (hinv.sigsFrame f hf).symm.trans hsig
  rw [attachCodeDecls_eq_foldr]
  simp only [Code.updateLet!, LetValue.updateArgs!]
  exact finish_casts hPV hpre hpost hs
    (fun y T ⟨j, hj, hT⟩ => ⟨sig, j, hsig', hj, hT⟩)
    (fun _ h => h)
    (fun _ => .fap _ sig hsig')
    (fun _ _ h => nomatch h)
    hbox hfresh hres htc hfr hfr₂ hpinv hink hinv₂

theorem visitLet_pap
    (hPV : ∀ p ∈ P, p ∈ V) (ihk : CodeSpec G prev P V k) {f : Name} {args : Array (Arg .impure)}
    : VisitLetSpec G prev P V x n t (.pap f args) k := by
  intro Γ Λ Θ post epost hs
  have hf : ¬ BoxingNameForm f := (hs.refs f (.inl ⟨args, .inr rfl⟩)).2
  have hk := ihk (Binds.set Γ x (.pap f args)) Λ (Θ.set x (correctType G.sigs t (.pap f args)))
  have hsigs := hs.sigs_isSome (prev := prev)
  letPrefix
  vcgen [boxArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
  letArgs
  case vc7 =>
    rename_i o hn ho
    exact hn _
      (ho.symm.trans (Option.some_get (hs.sigs_isSome_pap (prev := prev) f _ rfl s₁ _ _ hinv)).symm)
  rename_i sig hsig _ _ hres hfr₂ hinv₂
  rw [attachCodeDecls_eq_foldr]
  simp only [Code.updateLet!, LetValue.updatePap!]
  split <;>
    exact finish_casts hPV hpre hpost hs
      (fun y T ⟨_, hj, hT⟩ => ⟨Array.mem_of_getElem? hj, hT⟩)
      (fun _ h => h)
      (fun _ => by first | exact .papBoxed f (hinv.boxedRequired hf hsig ‹_›)
                         | exact .pap f (hinv.not_boxedRequired hf hsig ‹_›))
      (fun _ _ h => nomatch h)
      hbox hfresh hres htc hfr hfr₂ hpinv hink hinv₂

private theorem finish_castVar
    (hPV : ∀ p ∈ P, p ∈ V)
    {c : Code .impure} {y : FVarId} {et : Expr} {k : FVarId → BoxM (Code .impure)}
    {wrap : Expr → FVarId → Code .impure} {post : Code .impure → BAssn} {epost : Exception → Prop}
    {st₁ : State} {cc : CompilerM.Context} {s₁ : CompilerM.State}
    (hpre : Pre G prev P V Γ Λ Θ c ctx st cc s)
    (hpost : Post G prev P Γ Λ Θ c post ctx st cc s)
    (hs : Static G P V c) (het : et.hasFVar = false)
    (hyfv : Code.fv c y)
    (hhead : Code.HeadExpects G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? Λ c y et)
    (hfr : LFrame (fun z => z ∈ Code.binders c) s s₁)
    (hpinv : PInv P s₁.lctx) (hinv : Inv G prev ctx st₁ s₁)
    {ts : List FVarId} (hts : FreshAux st st₁ s.ngen s₁ ts)
    (hperm : ∀ y', (Code.binders (wrap ctx.currDeclResultType y')).Perm (Code.binders c ++ ts))
    (htc : ∀ y', Code.TypesClosed (wrap ctx.currDeclResultType y'))
    (hin : ∀ y' s₂, LFrame (fun _ => False) s₁ s₂ →
      Code.InLCtx s₂.lctx (wrap ctx.currDeclResultType y'))
    (hbox : ∀ (s₂ : CompilerM.State) (σ : CastVars) (Θ' : TyCtx) (y' : FVarId),
      LFrame (fun _ => False) s₁ s₂ →
      ExpectVar Θ' σ et y y' →
      (∀ z, z ∈ V → Θ' z = Θ z) →
      Code.Box (BR G) (CachedBoxConst s₂.auxDeclCache) G.sigs ctx.currDeclResultType
        G.rls[ctx.currDecl]? Γ σ Λ Θ' c (wrap ctx.currDeclResultType y'))
    (hkk : ∀ y' (Q : Code .impure → BAssn) (E : Exception → Prop),
      ⦃fun ctx st cc s => Q (wrap ctx.currDeclResultType y') ctx st cc s⦄ k y' ⦃Q; E⦄)
    : ⦃fun ctx' st' cc' s' => ctx = ctx' ∧ st₁ = st' ∧ cc = cc' ∧ s₁ = s'⦄
        castVarIfNeeded y et k
      ⦃post; epost⦄ := by
  refine ⟨fun ctx' st' cc' s' h => ?_⟩
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  refine (castVarIfNeeded_spec G prev Γ y et k wrap hkk).le_wp ctx st₁ cc s₁ ⟨
    hpre.phase, hinv, het,
    fun hg => Code.ExpectsKnown.head (hpre.expects hg) _ _ hhead,
    hpre.castable_after hs hfr (Q := (· = y)) (fun z hz => hz ▸ hyfv)
      (fun z hz => hz ▸ hpre.not_binder hs hyfv),
    fun r st₂ s₂ hr hfr₂ hinv₂ => ?_⟩
  have hpinv₂ := hpinv.of_frame hfr₂ (hpre.vfresh.mono hfr.ngen) hPV fun _ _ h => h
  have hfr₃ : LFrame (fun z => z ∈ Code.binders c) s s₂ :=
    hfr.trans hfr₂ (fun _ h => h) (fun _ h => h.elim)
  have hy := hpre.type_after hs hfr hyfv (hpre.not_binder hs hyfv)
  rcases hr with ⟨rfl, rfl, rfl, tx, htx, heq⟩ | ⟨y', n, w, rfl, hw, hf, hy'⟩
  · exact hpost _ _ _
      (hbox _ (fun _ => none) Θ y hfr₂ (ExpectVar.self (hy.trans htx) heq) (fun _ _ => rfl))
      ⟨ts, hts, hperm y⟩ (htc y) hfr₃ hpinv₂ (hin y _ hfr₂) hinv₂
  · exact hpost _ _ _
      (.cast y' n et y w hhead (hw Θ hy)
        (hbox s₂ (CastVars.set (fun _ => none) y' y) (Θ.set y' et) y' hfr₂ ExpectVar.cast
          (fun z hz => TyCtx.set_ne _ fun he =>
            not_mem_fresh hpre.vfresh hfr.ngen hf.fresh hz (by simp [he]))))
      ⟨ts ++ [y'], hts.trans hf hfr₂ (fun _ h => h.elim),
        by simpa [Code.binders] using perm_snoc_fresh (ts' := [y']) (hperm y') rfl⟩
      ⟨het, htc y'⟩ hfr₃ hpinv₂ ⟨hy', hin y' s₂ hfr₂⟩ hinv₂

theorem ResultLayout.types_hasFVar (rl : ResultLayout) (i : Nat)
    : (rl.types[i]!).hasFVar = false := by
  by_cases hi : i < rl.types.size
  · rw [getElem!_pos rl.types i hi]
    have hi' : i < ((Array.replicate rl.numObjs tobject).push uint8).size := hi
    change ((Array.replicate rl.numObjs tobject).push uint8)[i].hasFVar = false
    rw [Array.getElem_push]
    split
    · rw [Array.getElem_replicate]; exact Expr.hasFVar_const _ _
    · exact Expr.hasFVar_const _ _
  · rw [getElem!_neg rl.types i hi]; exact Expr.hasFVar_const _ _

theorem explicitBoxing_spec_all
    (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (hPV : ∀ p ∈ P, p ∈ V)
    : ∀ c, CodeSpec G prev P V c := by
  apply Code.explicitBoxing.induct (motive1 := LetSpec G prev P V) (motive2 := CodeSpec G prev P V)
  case case1 =>
    intro code decl k ihk hcode Γ Λ Θ post epost hs
    subst hcode
    rcases decl with ⟨x, n, t, v⟩
    cases v
    case erased | lit | oproj | uproj | sproj | reset =>
      exact visitLet_simple ihk (by simp only [LetValue.Simple]) Γ Λ Θ post epost hs
    case ctor => exact visitLet_ctor hPV ihk Γ Λ Θ post epost hs
    case reuse => exact visitLet_reuse hPV ihk Γ Λ Θ post epost hs
    case fvar => exact visitLet_fvar hPV ihk Γ Λ Θ post epost hs
    case fap => exact visitLet_fap hPV ihk Γ Λ Θ post epost hs
    case pap => exact visitLet_pap hPV ihk Γ Λ Θ post epost hs
    case box | unbox | isShared => exact absurd hs.pre.1 id
    all_goals rename_i h; cases h
  case case2 =>
    intro decl k ih Γ Λ Θ post epost hs
    have := ih rfl Γ Λ Θ post epost hs
    rw [Code.explicitBoxing]
    exact this
  case case3 =>
    intro results f as k ihk Γ Λ Θ post epost hs
    have hf : ¬ BoxingNameForm f := (hs.refs f (.inl rfl)).2
    have hk := ihk Γ Λ (Θ.bindParams results.toList)
    rw [Code.explicitBoxing]
    vcgen [hk, castArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
    case vc1 =>
      rename_i hpre _ _ _
      exact hpre.letValuesK hs
    case vc3 => exact hs.letValuesK
    case vc2 =>
      rename_i s hpre hpost sig hsig
      have hsig' : G.sigs[f]? = some sig := (hpre.inv.sigsFrame f hf).symm.trans hsig
      intro k' st₁ s₁ hbox hfresh htc hfr hpinv hink hinv
      simp only [binderNameHint]
      vcgen [castArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
      case vc1 => exact hpre.phase
      case vc2 => exact hinv
      case vc3 => rename_i i; exact getElem!_type_closed (hpre.inv.sigsTypes f _ hsig).2 i
      case vc4 =>
        rename_i hg i y hy
        exact Code.ExpectsKnown.head (hpre.expects hg) y _ ⟨sig, i, hsig', hy, rfl⟩
      case vc5 =>
        exact hpre.castable_after hs
          (hfr.mono fun z hz => by simp [Code.binders, hz])
          (fun y hy => .inl hy)
          (fun y hy => hs.hyg.2 y (.inl (.inl hy)))
      case vc6 =>
        rename_i _ _ s₂ hres hfr₂ hinv₂
        obtain ⟨ps, hcd, hsz, hrel, hfa₂, hlr⟩ := hres
        obtain ⟨ts, hts, hperm⟩ := hfresh
        have hfresh₂ := hfa₂.fresh
        have hfr12 : LFrame (fun z => z ∈ Code.binders (.letValues results f as k)) s s₂ :=
          (hfr.mono fun z hz => by simp [Code.binders, hz]).trans hfr₂ (fun _ h => h) (fun _ h => h.elim)
        have hpinv₂ := hpinv.of_frame hfr₂ (hpre.vfresh.mono hfr.ngen) hPV fun _ _ h => h
        have hArgs : ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps)
            (fun i => sig.params[i]!.type) as _ :=
          ArgCast.argsExpect hsz hrel hfresh₂.2.2.1
            (fun z hz => hpre.type_after hs (hfr.mono fun z hz => by simp [Code.binders, hz])
              (.inl hz) (hs.hyg.2 z (.inl (.inl hz))))
            (fun z hz => not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv z (.inl hz)))
        have hΘ : ∀ z, Code.fv k z
            → TyCtx.bindParams (TyCtx.setCasts Θ ps) results.toList z
              = TyCtx.bindParams Θ results.toList z := by
          intro z hz
          refine TyCtx.bindParams_agree results.toList z ?_
          by_cases hp : z ∈ results.toList.map (·.fvarId)
          · exact .inl hp
          · exact .inr (TyCtx.setCasts_of_not_mem _ _ _
              (not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv z (.inr ⟨hp, hz⟩))))
        rw [attachCodeDecls_eq_foldr]
        refine hpost _ _ _
          (hcd.attach
            (fun y T ⟨i, hi, hT⟩ => ⟨sig, i, hsig', hi, hT⟩)
            (fun y T ⟨_, hi, _⟩ => ⟨
              hpre.type_after hs (hfr.mono fun z hz => by simp [Code.binders, hz])
                (.inl (Array.mem_of_getElem? hi))
                (hs.hyg.2 y (.inl (.inl (Array.mem_of_getElem? hi)))),
              not_mem_fresh hpre.vfresh hfr.ngen hfresh₂ (hs.fv y (.inl (Array.mem_of_getElem? hi)))
            ⟩)
            (.letValues results f sig hsig' hArgs (Code.Box.lift hfr₂.auxLe hΘ hbox)))
          ⟨ts ++ ps.map (·.1), hts.trans hfa₂ hfr₂ (fun _ h => h.elim), ?_⟩
          (hcd.typesClosed ⟨hs.types.1, htc⟩) hfr12 hpinv₂ ?_ hinv₂
        · rw [hcd.binders]
          simp only [Code.binders]
          grind
        · refine hlr.attach ⟨fun p hp => ?_, ?_⟩
          · have hpP : p.fvarId ∈ P := hs.lvParams p (by simp [Code.letValuesParams, hp])
            refine ⟨?_, (hpinv₂ p.fvarId hpP).1⟩
            rw [hfr₂.params, hfr.params]
            exact (hpre.inLCtx.1 p hp).1
          · exact Code.InLCtx.lframe hink hfr₂
              (out_binders_kept hpre.vfresh hts.fresh hperm hs.letValuesK.binders fun _ h => h.elim)
    case vc4 =>
      rename_i s hpre _ o hn ho
      have hsome : (s.impureSigs[f]?).isSome := by
        rw [hpre.inv.store.sigs]
        exact saveSigs_isSome _ _ _ (hs.refs f (.inl rfl)).1
      exact hn _ (ho.symm.trans (Option.some_get hsome).symm)
  case case4 =>
    intro as Γ Λ Θ post epost hs
    rw [Code.explicitBoxing]
    vcgen [getResultLayout?_spec, castArgsIfNeededAux_spec G prev Γ]
    case vc1 => rename_i hpre _ _ _; exact hpre.phase
    case vc2 => rename_i hpre _ _ _; exact hpre.inv
    case vc3 => rename_i i; exact ResultLayout.types_hasFVar _ i
    case vc4 =>
      rename_i ctx _ _ _ hpre _ rl hrl hg i y hy
      have hrl' : G.rls[ctx.currDecl]? = some rl := hpre.inv.store.rls ▸ hrl
      exact Code.ExpectsKnown.head (hpre.expects hg) y _ ⟨rl, i, hrl', hy, rfl⟩
    case vc5 =>
      rename_i hpre _ _ _
      exact hpre.castable hs fun y hy => hy
    case vc6 =>
      rename_i ctx _ _ _ hpre hpost rl hrl _ _ hres hfr hinv
      have hrl' : G.rls[ctx.currDecl]? = some rl := hpre.inv.store.rls ▸ hrl
      obtain ⟨ps, hcd, hsz, hrel, hfa, hlr⟩ := hres
      have hfresh := hfa.fresh
      have hv : ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps)
          (fun i => rl.types[i]!) as _ :=
        ArgCast.argsExpect hsz hrel hfresh.2.2.1
          (fun z hz => hpre.types z hz)
          (fun z hz => not_mem_fresh hpre.vfresh (NGLe.refl _) hfresh (hs.fv z hz))
      rw [attachCodeDecls_eq_foldr]
      refine hpost _ _ _
        (hcd.attach
          (fun y T ⟨i, hi, hT⟩ => ⟨rl, i, hrl', hi, hT⟩)
          (fun y T ⟨_, hi, _⟩ => ⟨
            hpre.types y (Array.mem_of_getElem? hi),
            not_mem_fresh hpre.vfresh (NGLe.refl _) hfresh (hs.fv y (Array.mem_of_getElem? hi))
          ⟩)
          (.returnValues rl hrl' hv))
        ⟨ps.map (·.1), hfa, by rw [hcd.binders]; simp [Code.binders]⟩
        (hcd.typesClosed trivial) (hfr.mono fun _ h => h.elim)
        (hpre.pinv.of_frame hfr hpre.vfresh hPV fun _ _ h => h) (hlr.attach trivial) hinv
    case vc7 =>
      rename_i ctx _ _ s hpre _ o hn ho
      have hsome : (s.resultLayouts[ctx.currDecl]?).isSome := by
        rw [hpre.inv.store.rls]; exact hpre.rlKnown
      exact hn _ (ho.symm.trans (Option.some_get hsome).symm)
  case case5 =>
    intro decl k ihv ihk Γ Λ Θ post epost hs
    rcases decl with ⟨j, n, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hv := ihv Γ (Λ.set j ps) (Θ.bindParams ps.toList)
    have hk := ihk Γ (Λ.set j ps) Θ
    rw [Code.explicitBoxing]
    simp only [FunDecl.value]
    vcgen [hv, getResultType]
    case vc3 => exact hs.jpValue
    case vc1 => rename_i hpre _; exact hpre.jpValue hs
    case vc2 =>
      rename_i hpre hpost
      intro v' st₁ s₁ hbox hfresh htc hfr hpinv hinb hinv
      simp only [binderNameHint]
      have htj := (Code.typesClosed_jp _ _).1 hs.types
      have hfk : ∀ x, Code.fv k x → Code.fv (.jp ⟨j, n, ps, t, b⟩ k) x := fun x hx =>
        (Code.fv_jp _ _ x).2 (.inr hx)
      have hbk : ∀ x, Code.fv k x → x ∉ Code.binders b := fun x hx h =>
        hs.hyg.2 x (.inl (hfk x hx)) (by simp [Code.binders, h])
      have hlk := fun x hx => hfr.lets x (hbk x hx) (hpre.vfresh.not_gen (hs.fv x (hfk x hx)))
      have hin := hpre.inLCtx
      simp only [Code.inLCtx_jp, FunDecl.fvarId, FunDecl.params, FunDecl.value] at hin
      have hnd := hs.hyg.1
      simp only [Code.binders, List.nodup_cons, List.nodup_append, List.mem_append] at hnd
      have hjb : j ∉ Code.binders b := fun h => hnd.1.2.2 j (List.mem_cons_self ..) j h rfl
      have hjV : j ∈ V := hs.binders j (by simp [Code.binders])
      have hfrj := fun rt =>
        lframe_addFunDecl s₁ ⟨j, n, ps, rt, v'⟩ fun d₀ hd₀ => by
          simp only [FunDecl.fvarId] at hd₀
          rw [hfr.funsEq j hjb, hin.1] at hd₀
          cases hd₀
          rfl
      have hfrb := fun rt =>
        hfr.trans (hfrj rt)
          (T := fun x => x ∈ Code.binders b ∨ x = j)
          (fun _ => .inl)
          (fun _ => .inr)
      vcgen [hk, getResultType]
      case vc3 => exact hs.jpK
      case vc1 =>
        refine ⟨
          hpre.phase,
          ?_,
          hpre.rt,
          ?_,
          ?_,
          hpre.vfresh.mono hfr.ngen,
          hpre.goodΓ,
          ?_,
          ?_,
          ?_,
          ?_,
          fun hg => (hpre.expects hg).2,
          hpre.rlKnown.2.2
        ⟩
        · exact Inv.of_eq hinv rfl rfl rfl rfl rfl (hinv.lctxTypes.addFunDecl htj.2.1) (NGLe.refl _)
        · intro p hp; simpa using hpinv p hp
        · exact (hpre.linv.frame_sub (hfr.mono fun x hx => by simp [Code.binders, hx]) hpre.vfresh
            hfk
            (fun j hj => (Code.jumpsTo_jp _ _ j).2 (.inr hj))
            (fun x hx => hs.hyg.2 x (.inl hx))
            hs.fv).addFunDecl _
        · intro x hx d hd
          simp only [LCtx.letDecls_addFunDecl, hlk x hx] at hd
          exact hpre.letTypes x (hfk x hx) d hd
        · intro x hx
          rw [lctxType_addFunDecl,
            hfr.lctxType (hbk x hx) (hpre.vfresh.not_gen (hs.fv x (hfk x hx)))]
          exact hpre.types x (hfk x hx)
        · intro j' hj'
          by_cases he : j' = j
          · subst he
            exact ⟨_, Std.HashMap.getElem?_insert_self, by simp [JpParams.set, FunDecl.params]⟩
          · obtain ⟨d, hd, hΛ⟩ := hpre.jps j' (.inr ⟨he, hj'⟩)
            refine ⟨
              d,
              hd ▸ (hfrb _).funsEq j' fun h =>
                h.elim
                  (fun h => hs.hyg.2 j' (.inr (.inr ⟨he, hj'⟩)) (by simp [Code.binders, h]))
                  he,
              by simp [JpParams.set, he, hΛ]
            ⟩
        · refine Code.InLCtx.lframe hin.2.2.2 (hfrb _) fun z hz =>
            ⟨?_, hpre.vfresh.not_gen (hs.binders z (by simp [Code.binders, hz]))⟩
          rintro (h | h)
          · exact hnd.2.2 z (.inr h) z hz rfl
          · exact hnd.2.2 j (.inl (List.mem_cons_self ..)) z hz h.symm
      case vc2 =>
        intro k' st₂ s₂ hbox' hfresh' htc' hfr' hpinv' hink' hinv'
        simp only [binderNameHint]
        vcgen
        simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName, FunDecl.params]
        obtain ⟨ts₁, hts₁, hp₁⟩ := hfresh
        obtain ⟨ts₂, hts₂, hp₂⟩ := hfresh'
        have hkV : ∀ x, x ∈ Code.binders k → x ∈ V ∧ x ∉ Code.binders b := fun x hx =>
          ⟨hs.binders x (by simp [Code.binders, hx]), fun h => hnd.2.2 x (.inr h) x hx rfl⟩
        have hfrjk : LFrame (fun x => x = j ∨ x ∈ Code.binders k) s₁ s₂ :=
          (hfrj _).trans hfr' (fun x hx => .inl hx) (fun x hx => .inr hx)
        have hjk : j ∉ Code.binders k := fun h => hnd.2.2 j (.inl (List.mem_cons_self ..)) j h rfl
        refine hpost _ _ _ (.jp j n ps t (Code.Box.aux_mono hfr'.auxLe hbox) hbox')
          ⟨
            ts₁ ++ ts₂,
            (hts₁.lframe (hfrj _) fun x hx => hx ▸ hpre.vfresh.not_gen hjV).trans hts₂ hfr'
              (fun x hx => hpre.vfresh.not_gen (hkV x hx).1),
            ?_
          ⟩
          ((Code.typesClosed_jp _ _).2 ⟨hpre.rt, htj.2.1, htc, htc'⟩) ?_ hpinv' ?_ hinv'
        · simp only [Code.binders]
          grind
        rotate_left
        · simp only [Code.inLCtx_jp, FunDecl.fvarId, FunDecl.params, FunDecl.value]
          refine ⟨?_, fun p hp => ?_, ?_, hink'⟩
          · rw [hfr'.funsEq j hjk]
            simp [FunDecl.fvarId, FunDecl.binderName, FunDecl.params]
          · have hpP : p.fvarId ∈ P := hs.jpParams p (by simp [Code.jpParams, hp])
            refine ⟨?_, (hpinv' _ hpP).1⟩
            rw [hfr'.params, LCtx.params_addFunDecl, hfr.params]
            exact (hin.2.1 p hp).1
          · refine Code.InLCtx.lframe hinb hfrjk
              (out_binders_kept hpre.vfresh hts₁.fresh hp₁
                (fun x hx => hs.binders x (by simp [Code.binders, hx]))
                fun x hx => ?_)
            rcases hx with rfl | hx
            · exact ⟨hjV, hjb⟩
            · exact hkV x hx
        · exact (hfrb _).trans hfr'
            (fun x hx =>
              hx.elim (fun h => by simp [Code.binders, h]) fun h => by simp [Code.binders, h])
            fun x hx => by simp [Code.binders, hx]
  case case6 =>
    intro x i y k hh ih Γ Λ Θ post epost hs
    have hk := ih Γ Λ Θ
    rw [Code.explicitBoxing]
    vcgen [hk]
    case vc3 => exact hs.usetK
    case vc1 =>
      rename_i hpre _
      exact hpre.frame hs (LFrame.refl _ _) (fun _ => .inr ∘ .inr) (fun _ => id) (fun _ => id)
        hpre.phase hpre.inv hpre.rt hpre.pinv hpre.inLCtx.2 (fun hg => (hpre.expects hg).2)
        hpre.rlKnown.2
    case vc2 =>
      rename_i hpre hpost
      intro k' st₁ s₁ hbox ⟨ts, hts, hperm⟩ htc hfr hpinv hink hinv
      simp only [binderNameHint]
      refine (finish_castVar hPV hpre hpost hs (Expr.hasFVar_const _ _) (.inr (.inl rfl))
        ⟨rfl, rfl⟩ (wrap := fun _ y' => Code.uset x i y' k' hh)
        hfr hpinv hinv hts (fun _ => hperm) (fun _ => ⟨trivial, htc⟩)
        (fun _ _ hfr₂ => ⟨trivial, Code.InLCtx.lframe hink hfr₂
          (out_binders_kept hpre.vfresh hts.fresh hperm hs.usetK.binders fun _ h => h.elim)⟩)
        (fun _ _ _ _ hfr₂ hexp hΘ => .uset x i y _ hexp
          (Code.Box.lift hfr₂.auxLe (fun z hz => hΘ z (hs.fv z (.inr (.inr hz)))) hbox)) ?_).le_wp
        _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
      intro y' Q E; vcgen; simpa [Code.updateUset!] using ‹_›
  case case7 =>
    intro x i o y ty k hh ih Γ Λ Θ post epost hs
    have hk := ih Γ Λ Θ
    rw [Code.explicitBoxing]
    vcgen [hk]
    case vc3 => exact hs.ssetK
    case vc1 =>
      rename_i hpre _
      exact hpre.frame hs (LFrame.refl _ _) (fun _ => .inr ∘ .inr) (fun _ => id) (fun _ => id)
        hpre.phase hpre.inv hpre.rt hpre.pinv hpre.inLCtx.2 (fun hg => (hpre.expects hg).2)
        hpre.rlKnown.2
    case vc2 =>
      rename_i hpre hpost
      intro k' st₁ s₁ hbox ⟨ts, hts, hperm⟩ htc hfr hpinv hink hinv
      simp only [binderNameHint]
      refine (finish_castVar hPV hpre hpost hs hs.ssetTypes.1 (.inr (.inl rfl))
        ⟨rfl, rfl⟩ (wrap := fun _ y' => Code.sset x i o y' ty k' hh)
        hfr hpinv hinv hts (fun _ => hperm) (fun _ => ⟨trivial, htc⟩)
        (fun _ _ hfr₂ => ⟨trivial, Code.InLCtx.lframe hink hfr₂
          (out_binders_kept hpre.vfresh hts.fresh hperm hs.ssetK.binders fun _ h => h.elim)⟩)
        (fun _ _ _ _ hfr₂ hexp hΘ => .sset x i o y _ ty hexp
          (Code.Box.lift hfr₂.auxLe (fun z hz => hΘ z (hs.fv z (.inr (.inr hz)))) hbox)) ?_).le_wp
        _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
      intro y' Q E; vcgen; simpa [Code.updateSset!] using ‹_›
  case case8 =>
    intro cs ih Γ Λ Θ post epost hs
    refine ⟨fun ctx st cc s ⟨hpre, hpost⟩ => ?_⟩
    have hnd : (Alts.binders cs.alts.toList).Nodup := by
      have := hs.hyg.1; rwa [Code.binders_cases] at this
    have hal :=
      alts_mapM_spec G prev P V hPV Γ Λ Θ cs hs ih hpre cs.alts.toList
        (fun a ha => by simpa using ha)
        hnd
    rw [Code.explicitBoxing]
    simp only [Array.mapMonoM_eq_mapM, Array.mapM_eq_mapM_toList, Alt.mapCodeM_eq]
    refine MonadicWP.wp_wp_le_wp_bind _ _ post epost ctx st cc s ?_
    refine (MonadicWP.wp_le_wp_map (m := BoxM) List.toArray _ _ epost) ctx st cc s ?_
    have hin : Alts.InLCtx s.lctx cs.alts.toList := by
      have := hpre.inLCtx; rcases cs with ⟨_, _, _, ⟨alts⟩⟩; exact this.2
    have hrlA : Alts.All (fun | .returnValues .. => (G.rls[ctx.currDecl]?).isSome | _ => True)
        cs.alts.toList := by
      have := hpre.rlKnown; rcases cs with ⟨_, _, _, ⟨alts⟩⟩; exact this.2
    refine (hal _ epost).le_wp ctx st cc s ⟨
      hpre.phase, hpre.inv, hpre.rt, hpre.pinv, LFrame.refl _ _, hin,
      fun hg => Code.ExpectsKnown.cases_alts (hpre.expects hg), hrlA, ?_⟩
    intro alts' st₁ s₁ hbox ⟨ts, hts, hperm⟩ htc hfr hpinv hina hinv
    replace hfr : LFrame (fun x => x ∈ Code.binders (.cases cs)) s s₁ :=
      hfr.mono fun x hx => by rw [Code.binders_cases]; exact hx
    have hbV : ∀ x ∈ Alts.binders cs.alts.toList, x ∈ V := fun x hx =>
      hs.binders x (by rw [Code.binders_cases]; exact hx)
    rcases cs with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts, Cases.discr, Cases.typeName, List.toList_toArray] at *
    refine (finish_castVar hPV hpre hpost hs (Expr.hasFVar_const _ _) (.inl rfl) ⟨rfl, rfl⟩
      (wrap := fun rt y => Code.cases ⟨tn, rt, y, alts'.toArray⟩)
      hfr hpinv hinv hts
      (fun _ => by simpa [Code.binders] using hperm)
      (fun _ => ⟨hpre.rt, by simpa using htc⟩)
      (fun _ _ hfr₂ => ⟨trivial, Alts.InLCtx.lframe hina hfr₂
        (out_binders_kept hpre.vfresh hts.fresh hperm hbV fun _ h => h.elim)⟩)
      (fun _ _ _ _ hfr₂ hexp hΘ => .cases tn rt d _ hexp
        (Alts.Box.lift hfr₂.auxLe (fun z hz => hΘ z (hs.fv z (.inr hz))) hbox)) ?_).le_wp
      ctx st₁ cc s₁ ⟨rfl, rfl, rfl, rfl⟩
    intro y Q E; vcgen [getResultType]; simpa [Code.updateCases!] using ‹_›
  case case9 =>
    intro x Γ Λ Θ post epost hs
    rw [Code.explicitBoxing]
    refine ⟨fun ctx st cc s ⟨hpre, hpost⟩ => ?_⟩
    refine MonadicWP.wp_wp_le_wp_bind _ _ post epost ctx st cc s ?_
    have hrt : ∀ Q : Expr → BAssn,
        ⦃fun ctx st cc s => Q ctx.currDeclResultType ctx st cc s⦄ getResultType ⦃Q; epost⦄ :=
      fun _ => by vcgen [getResultType]
    refine (hrt _).le_wp ctx st cc s ?_
    refine (finish_castVar hPV hpre hpost hs hpre.rt rfl ⟨rfl, rfl⟩
      (wrap := fun _ y => Code.return y) (LFrame.refl _ _) hpre.pinv hpre.inv
      (FreshAux.of_fresh (Fresh.refl _)) (fun _ => by simp [Code.binders]) (fun _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ _ _ hexp _ => .return x _ hexp) ?_).le_wp
      ctx st cc s ⟨rfl, rfl, rfl, rfl⟩
    intro y Q E; vcgen; grind [Code.updateReturn!]
  case case10 =>
    intro j args Γ Λ Θ post epost hs
    rw [Code.explicitBoxing]
    vcgen [castArgsIfNeeded, castArgsIfNeededAux_spec G prev Γ]
    case vc1 => rename_i hpre _ _ _; exact hpre.phase
    case vc2 => rename_i hpre _ _ _; exact hpre.inv
    case vc3 =>
      rename_i hpre _ _ hd i
      exact getElem!_type_closed (hpre.inv.lctxTypes.2.2 j _ hd) i
    case vc4 =>
      intros
      rename_i hpre _ _ hd _ i y hy
      obtain ⟨d', hd', hΛ⟩ := hpre.jps j rfl
      rw [hd] at hd'
      cases hd'
      exact Code.ExpectsKnown.head (hpre.expects ‹GKnown G›) _ _ ⟨_, i, hΛ, hy, rfl⟩
    case vc5 => rename_i hpre _ _ _; exact hpre.castable hs fun y hy => hy
    case vc6 =>
      rename_i as₁ _ _ _ _ hpre hpost d hd _ _ hres hfr hinv
      obtain ⟨ps, hcd, hsz, hrel, hfa, hlr⟩ := hres
      have hfresh := hfa.fresh
      have hΛ : Λ j = some d.params := by
        obtain ⟨d', hd', hΛ⟩ := hpre.jps j rfl
        rw [hd] at hd'
        cases hd'
        exact hΛ
      have hv : ArgsExpect (TyCtx.setCasts Θ ps) (CastVars.setCasts (fun _ => none) ps)
          (fun i => d.params[i]!.type)
          as₁ args :=
        ArgCast.argsExpect hsz hrel hfresh.2.2.1
          (fun z hz => hpre.types z hz)
          (fun z hz => not_mem_fresh hpre.vfresh (NGLe.refl _) hfresh (hs.fv z hz))
      rw [attachCodeDecls_eq_foldr]
      refine hpost _ _ _
        (hcd.attach
          (fun y T ⟨i, hi, hT⟩ => ⟨d.params, i, hΛ, hi, hT⟩)
          (fun y T ⟨_, hi, _⟩ => ⟨
            hpre.types y (Array.mem_of_getElem? hi),
            not_mem_fresh hpre.vfresh (NGLe.refl _) hfresh (hs.fv y (Array.mem_of_getElem? hi))
          ⟩)
          (.jmp j d.params hΛ hv))
        ⟨ps.map (·.1), hfa, by rw [hcd.binders]; simp [Code.binders, Code.updateJmp!]⟩
        (hcd.typesClosed trivial) (hfr.mono fun _ h => h.elim)
        (hpre.pinv.of_frame hfr hpre.vfresh hPV fun _ _ h => h) (hlr.attach trivial) hinv
    case vc7 =>
      rename_i hpre _ o hn ho
      exact hn _
        (ho.symm.trans (Option.some_get (Std.HashMap.mem_iff_isSome_getElem?.1 (hpre.linv.2.2 j
          rfl))).symm)
  case case11 =>
    intro t Γ Λ Θ post epost hs
    rw [Code.explicitBoxing]
    vcgen [getResultType]
    rename_i hpre hpost
    exact hpost _ _ _ (.unreach t)
      ⟨[], FreshAux.of_fresh (Fresh.refl _), by simp [Code.updateUnreach!, Code.binders]⟩ hpre.rt
      (LFrame.refl _ _) hpre.pinv trivial hpre.inv
  all_goals (intros; unfold CodeSpec; intro _ _ _ _ _ hs; exact nomatch hs.noRC.root)

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof
