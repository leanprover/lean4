module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.DeadS
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs
import all Init.Data.Stream
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Stream
import all Verif.VerifiedLcnfImpure.Base.DependsOn

/-!
`D x` only inserts `reset x` where `x` is dead (`D_dead`). `D.go x` returns `false` only if its
result does not read `x`, and its result reads `x` only where its input does as `isFVarLiveIn`
sees it (`LReads`). The `classifyUse` of a call relies on the call having at most as many arguments
as its signature has parameters (`Code.FapArity`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-- The call of `instr` has at most as many arguments as its signature in `sigs` has parameters. -/
def FapArityI (sigs : Std.HashMap Name (Signature .impure)) (instr : CodeDecl .impure) : Prop :=
  (∀ decl f args sig,
    instr = .let decl → decl.value = .fap f args → sigs[f]? = some sig → args.size ≤ sig.params.size)
  ∧ (∀ ps f args sig,
    instr = .letValues ps f args → sigs[f]? = some sig → args.size ≤ sig.params.size)

/-- `instr` reads `x`, as `Code.ReadIn` counts it. -/
def CodeDecl.ReadsX (instr : CodeDecl .impure) (x : FVarId) : Prop :=
  match instr with
  | .let decl => LetValue.fv decl.value x
  | .letValues _ _ args _ => .fvar x ∈ args
  | .sset y _ _ z _ _ | .uset y _ z _ => x = y ∨ x = z
  | _ => False

theorem args_dependsOn_of_mem {args : Array (Arg .impure)} {x : FVarId} (h : Arg.fvar x ∈ args)
    : args.any (·.dependsOn {x}) = true := by
  have h1 : (LetValue.fap (pu := .impure) .anonymous args).dependsOn {x} = true :=
    LetValue.fv_dependsOn (v := .fap .anonymous args) (by simpa [LetValue.fv] using h)
  simpa [LetValue.dependsOn, letValueDepOn, anyM_app, Array.any_eq_true, Arg.dependsOn] using h1

theorem classifyUse_dead
    (instr : CodeDecl .impure) (x : FVarId)
    {post : UseClassification → RAssn} {epost : Exception → Prop}
    : ⦃fun r c s =>
      FapArityI s.impureSigs instr
        ∧ ∀ u,
          (u = .none → ¬ CodeDecl.ReadsX instr x) → (u = .other → instr.dependsOn {x} = true)
            → post u r c s⦄
      classifyUse instr x
      ⦃post; epost⦄ := by
  unfold classifyUse
  split
  next fv bn ty f args h =>
    vcgen [getImpureSignature?] invariants
      · fun pref _ (st : UseClassification × Subarray (Param .impure)) r c s =>
          (∃ sig,
              s.impureSigs[f]? = some sig ∧ args.size ≤ sig.params.size ∧ st.2.array = sig.params
                ∧ st.2.stop = sig.params.size)
            ∧ st.2.start = pref.length ∧ (st.1 = .none → Arg.fvar x ∉ pref)
            ∧ (st.1 = .other → Arg.fvar x ∈ pref)
            ∧ ∀ u,
              (u = .none → ¬ CodeDecl.ReadsX (.let ⟨fv, bn, ty, .fap f args h⟩) x)
                → (u = .other → (CodeDecl.let ⟨fv, bn, ty, .fap f args h⟩).dependsOn {x} = true)
                → post u r c s
    all_goals (try obtain ⟨sig', hsig', har, harr, hstop⟩ := ‹∃ sig, _›)
    all_goals
      (
        try
          obtain ⟨_, rfl, harr', hst', hsp'⟩ :=
            Subarray.next?_some _ ‹Std.Stream.next? (_ : Subarray (Param .impure)) = some _›
      )
    all_goals
      (
        try
          have hnone :=
            Subarray.next?_none _ ‹Std.Stream.next? (_ : Subarray (Param .impure)) = none›
      )
    case vc1 =>
      exact ⟨
        _,
        ‹_›,
        (‹FapArityI _ _›).1 _ f args _ rfl rfl ‹_›,
        (Array.toStream_subarray _).1,
        (Array.toStream_subarray _).2.2
      ⟩
    case vc2 => exact (Array.toStream_subarray _).2.1
    case vc3 => simp
    case vc4 => exact absurd ‹UseClassification.none = UseClassification.other› nofun
    case vc6 =>
      rename_i hst hn ho hpost
      exact hpost _
        (fun h0 hr => hn h0 (by simpa [CodeDecl.ReadsX, LetValue.fv] using hr))
        (fun h0 => by
          simp only [CodeDecl.dependsOn]
          exact LetDecl.fv_dependsOn (decl := ⟨fv, bn, ty, .fap f args h⟩)
            (by simpa [LetValue.fv] using ho h0))
    case vc7 | vc8 | vc9 | vc10 | vc11 =>
      exfalso
      have := congrArg List.length ‹args.toList = _›
      simp at this
      omega
    case vc12 | vc17 | vc22 => exact ⟨sig', hsig', har, harr'.trans harr, hsp'.trans hstop⟩
    case vc13 | vc18 | vc23 => rw [hst']; simp; omega
    case vc14 =>
      exfalso
      rename_i hres
      simp only [result] at hres
      split at hres <;> cases hres
    case vc15 =>
      have := eq_of_beq ‹(_ == x) = true›
      subst_vars
      simp
    case vc19 =>
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨‹_ = UseClassification.none → ¬ Arg.fvar x ∈ _› ‹_ = UseClassification.none›, ?_⟩
      intro he
      simp_all
    case vc24 =>
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨‹_ = UseClassification.none → ¬ Arg.fvar x ∈ _› ‹_ = UseClassification.none›, ?_⟩
      intro he
      subst he
      subst_vars
      exact ‹∀ y, Arg.fvar x = Arg.fvar y → False› x rfl
    case vc20 | vc25 =>
      exact List.mem_append_left _
        (‹_ = UseClassification.other → Arg.fvar x ∈ _› ‹_ = UseClassification.other›)
    case vc5 | vc16 | vc21 | vc26 => solve_by_elim
    case vc27 => rename_i hpost _ _ _ _; exact hpost _ nofun nofun
    case vc28 =>
      rename_i hpost _ _ _ hd
      exact hpost _ (fun _ hr => hd (args_dependsOn_of_mem (by simpa [CodeDecl.ReadsX, LetValue.fv] using hr))) nofun
  next ps f args =>
    vcgen [getImpureSignature?] invariants
      · fun pref _ (st : UseClassification × Subarray (Param .impure)) r c s =>
          (∃ sig,
              s.impureSigs[f]? = some sig ∧ args.size ≤ sig.params.size ∧ st.2.array = sig.params
                ∧ st.2.stop = sig.params.size)
            ∧ st.2.start = pref.length ∧ (st.1 = .none → Arg.fvar x ∉ pref)
            ∧ (st.1 = .other → Arg.fvar x ∈ pref)
            ∧ ∀ u,
              (u = .none → ¬ CodeDecl.ReadsX (.letValues ps f args) x)
                → (u = .other → (CodeDecl.letValues ps f args).dependsOn {x} = true)
                → post u r c s
    all_goals (try obtain ⟨sig', hsig', har, harr, hstop⟩ := ‹∃ sig, _›)
    all_goals
      (
        try
          obtain ⟨_, rfl, harr', hst', hsp'⟩ :=
            Subarray.next?_some _ ‹Std.Stream.next? (_ : Subarray (Param .impure)) = some _›
      )
    all_goals
      (
        try
          have hnone :=
            Subarray.next?_none _ ‹Std.Stream.next? (_ : Subarray (Param .impure)) = none›
      )
    case vc1 =>
      exact ⟨
        _,
        ‹_›,
        (‹FapArityI _ _›).2 ps f args _ rfl ‹_›,
        (Array.toStream_subarray _).1,
        (Array.toStream_subarray _).2.2
      ⟩
    case vc2 => exact (Array.toStream_subarray _).2.1
    case vc3 => simp
    case vc4 => exact absurd ‹UseClassification.none = UseClassification.other› nofun
    case vc6 =>
      rename_i hst hn ho hpost
      exact hpost _
        (fun h0 hr => hn h0 (by simpa [CodeDecl.ReadsX] using hr))
        (fun h0 => by
          simp only [CodeDecl.dependsOn]
          exact args_dependsOn_of_mem (Array.mem_toList_iff.1 (ho h0)))
    case vc7 | vc8 | vc9 | vc10 | vc11 =>
      exfalso
      have := congrArg List.length ‹args.toList = _›
      simp at this
      omega
    case vc12 | vc17 | vc22 => exact ⟨sig', hsig', har, harr'.trans harr, hsp'.trans hstop⟩
    case vc13 | vc18 | vc23 => rw [hst']; simp; omega
    case vc14 =>
      exfalso
      rename_i hres
      simp only [result] at hres
      split at hres <;> cases hres
    case vc15 =>
      have := eq_of_beq ‹(_ == x) = true›
      subst_vars
      simp
    case vc19 =>
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨‹_ = UseClassification.none → ¬ Arg.fvar x ∈ _› ‹_ = UseClassification.none›, ?_⟩
      intro he
      simp_all
    case vc24 =>
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨‹_ = UseClassification.none → ¬ Arg.fvar x ∈ _› ‹_ = UseClassification.none›, ?_⟩
      intro he
      subst he
      subst_vars
      exact ‹∀ y, Arg.fvar x = Arg.fvar y → False› x rfl
    case vc20 | vc25 =>
      exact List.mem_append_left _
        (‹_ = UseClassification.other → Arg.fvar x ∈ _› ‹_ = UseClassification.other›)
    case vc5 | vc16 | vc21 | vc26 => solve_by_elim
    case vc27 => rename_i hpost _ _ _ _; exact hpost _ nofun nofun
    case vc28 =>
      rename_i hpost _ _ _ hd
      exact hpost _ (fun _ hr => hd (args_dependsOn_of_mem hr)) nofun
  all_goals vcgen
  case vc1 | vc1 => rename_i hpost _; exact hpost _ nofun nofun
  case vc2 | vc2 =>
    rename_i hpost hd
    exact
      hpost _ (fun _ hr => hd (LetValue.fv_dependsOn (by simpa [CodeDecl.ReadsX] using hr))) nofun
  case vc1 => rename_i hpost hd; exact hpost _ nofun (fun _ => hd)
  case vc2 =>
    rename_i hpost hd
    refine hpost _ (fun _ hr => hd ?_) nofun
    cases instr with
    | «let» decl => exact LetDecl.fv_dependsOn hr
    | letValues _ _ args => exact args_dependsOn_of_mem hr
    | sset y i o z ty | uset y i z =>
      simp only [CodeDecl.ReadsX] at hr
      rcases hr with rfl | rfl <;> simp [CodeDecl.dependsOn, contains_singleton]
    | _ => simp [CodeDecl.ReadsX] at hr

/-! ## Pure helpers -/

/-- The call of a `let` or `letValues` has at most as many arguments as its signature in `sigs` has parameters. -/
def Head.FapArity (sigs : Std.HashMap Name (Signature .impure)) : Head → Prop
  | .let decl => FapArityI sigs (.let decl)
  | .letValues ps f args => FapArityI sigs (.letValues ps f args)
  | _ => True

/-- The calls of `c` have at most as many arguments as their signatures in `sigs` have. -/
abbrev Code.FapArity (sigs : Std.HashMap Name (Signature .impure)) : Code .impure → Prop :=
  Code.AllH (Head.FapArity sigs)

abbrev Alts.FapArity (sigs : Std.HashMap Name (Signature .impure)) : List (Alt .impure) → Prop :=
  Alts.AllH (Head.FapArity sigs)

theorem Code.RRDeadCore.fapArity
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet}
    {sigs : Std.HashMap Name (Signature .impure)} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    : Code.FapArity sigs c₁ → Code.FapArity sigs c₂ :=
  h.allH
    (fun _ _ _ _ _ => ⟨(fun _ _ _ _ he hv => by cases he; cases hv), (fun _ _ _ _ he => by cases he)⟩)
    (fun _ _ _ _ _ _ _ => ⟨(fun _ _ _ _ he hv => by cases he; cases hv), (fun _ _ _ _ he => by cases he)⟩)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ => trivial)

theorem CodeOk.letValues {l : LCtx} {env : JEnv} {ps : Array (Param .impure)} {f : Name}
    {args : Array (Arg .impure)} {k : Code .impure} {hh}
    (h : CodeOk l env (.letValues ps f args k hh)) : CodeOk l env k where
  noRC := h.noRC.2
  jps := h.jps.2
  inScope y hy := h.inScope y hy
  nodup := by
    have hn := h.nodup
    simp only [Code.binders] at hn
    exact List.Nodup.sublist ((List.sublist_append_right _ _).append_right _) hn

theorem JEnv.Ok.congr {l l' : LCtx}
    : ∀ {env : JEnv}, FAgree env.vars l l' → JEnv.Ok l env → JEnv.Ok l' env
  | [], _, _ => trivial
  | (i, b) :: E, h, ⟨⟨d, hd, hv⟩, hc, hi, he⟩ => ⟨
    ⟨d, (h i (by simp [JEnv.vars])).trans hd, hv⟩,
    ⟨
      hc.noRC,
      Code.JpsIn.congr b (fun j hj => h j (by simp [JEnv.vars, Code.jps_sub b hj])) hc.jps,
      hc.inScope,
      hc.nodup
    ⟩,
    hi,
    JEnv.Ok.congr (fun j hj => h j (by simp [JEnv.vars, hj])) he
  ⟩

/-! ## `D` -/

/-- The free variables and binders of `c` are not generated from `g` on. -/
def DFresh (c : Code .impure) (g : NameGenerator) : Prop :=
  (∀ y, Code.fv c y → ¬ GenFrom g y) ∧ ∀ y ∈ Code.binders c, ¬ GenFrom g y

theorem DFresh.mono {c : Code .impure} {g g' : NameGenerator} (h : DFresh c g) (hle : NGLe g g')
    : DFresh c g' :=
  ⟨fun y hy h' => h.1 y hy (GenFrom.mono hle h'), fun y hy h' => h.2 y hy (GenFrom.mono hle h')⟩

theorem DFresh.sub
    {c c' : Code .impure} {g : NameGenerator}
    (h : DFresh c g) (hfv : ∀ y, Code.fv c' y → Code.fv c y ∨ y ∈ Code.binders c)
    (hb : ∀ y ∈ Code.binders c', y ∈ Code.binders c)
    : DFresh c' g :=
  ⟨fun y hy => (hfv y hy).elim (h.1 y) (h.2 y), fun y hy => h.2 y (hb y hy)⟩

theorem DFresh.let
    {decl : LetDecl .impure} {k : Code .impure} {g : NameGenerator} (h : DFresh (.let decl k) g)
    : DFresh k g :=
  h.sub
    (fun y hy => by
      by_cases he : y = decl.fvarId
      · exact .inr (by simp [Code.binders, he])
      · exact .inl (by simp only [Code.fv]; exact .inr ⟨he, hy⟩))
    (fun y hy => by simp [Code.binders, hy])

theorem DFresh.letValues
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k : Code .impure}
    {g : NameGenerator} (h : DFresh (.letValues ps f args k) g)
    : DFresh k g :=
  h.sub
    (fun y hy => by
      by_cases he : y ∈ ps.toList.map (·.fvarId)
      · exact .inr (by simp [Code.binders, he])
      · exact .inl (by simp only [Code.fv]; exact .inr ⟨he, hy⟩))
    (fun y hy => by simp [Code.binders, hy])

theorem DFresh.sset
    {x : FVarId} {i o : Nat} {y : FVarId} {ty : Expr} {k : Code .impure} {g : NameGenerator}
    (h : DFresh (.sset x i o y ty k) g)
    : DFresh k g :=
  h.sub
    (fun z hz => .inl (by simp only [Code.fv]; exact .inr (.inr hz)))
    (fun z hz => by simpa [Code.binders] using hz)

theorem DFresh.uset
    {x : FVarId} {i : Nat} {y : FVarId} {k : Code .impure} {g : NameGenerator}
    (h : DFresh (.uset x i y k) g)
    : DFresh k g :=
  h.sub
    (fun z hz => .inl (by simp only [Code.fv]; exact .inr (.inr hz)))
    (fun z hz => by simpa [Code.binders] using hz)

theorem DFresh.jp_value
    {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {g : NameGenerator} (h : DFresh (.jp ⟨j, bn, ps, t, b⟩ k) g)
    : DFresh b g :=
  h.sub
    (fun y hy => by
      by_cases he : y ∈ ps.toList.map (·.fvarId)
      · exact .inr (by simp only [Code.binders]; simp [he])
      · exact .inl (by simp only [Code.fv]; exact .inl ⟨he, hy⟩))
    (fun y hy => by simp only [Code.binders]; simp [hy])

theorem DFresh.jp_cont
    {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {g : NameGenerator} (h : DFresh (.jp ⟨j, bn, ps, t, b⟩ k) g)
    : DFresh k g :=
  h.sub
    (fun y hy => .inl (by simp only [Code.fv]; exact .inr hy))
    (fun y hy => by simp only [Code.binders]; simp [hy])

theorem DFresh.alt
    {cs : Cases .impure} {a : Alt .impure} (ha : a ∈ cs.alts)
    {g : NameGenerator} (h : DFresh (.cases cs) g)
    : DFresh a.getCode g :=
  h.sub
    (fun _ hy => .inl ((Code.fv_cases _ _).2 (.inr ⟨a, ha, hy⟩)))
    (fun _ hy => (Code.binders_sublist_of_mem ha).subset hy)

/-- After a step that resets `x` and generates its tokens from `g` until `g'`, `c'` is fresh. -/
theorem DFresh.out
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {c c' : Code .impure}
    {g g' : NameGenerator}
    (h : DFresh c g) (hrr : Code.RRDeadCore b X T JL (fun _ => False) c c')
    (hfp : FreshPerm c c' g g')
    (hX : ∀ y, X y → ¬ GenFrom g' y)
    : DFresh c' g' := by
  obtain ⟨ts, hts, dr, hp⟩ := hfp
  have hle := Fresh.ngle hts
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases hrr.fv hy with hy | hy | hy
    · exact fun h' => h.1 y hy (GenFrom.mono hle h')
    · exact hX y hy
    · exact hy.elim
  · rcases List.mem_append.1 (hp.mem_iff.1 (List.mem_append_left dr hy)) with hy | hy
    · exact fun h' => h.2 y hy (GenFrom.mono hle h')
    · obtain ⟨i, _, hi, rfl⟩ := hts.2.2.2 y hy
      rintro ⟨j, hj, he⟩
      rw [hle.1] at he
      simp only [FVarId.mk.injEq, Name.num.injEq] at he
      omega

/--
The facts that `D.go x` and `D x` need of `c` in `s` besides `LPre`, with the join points `env`
in scope.
-/
structure DPre (g₀ : NameGenerator) (env : JEnv) (c : Code .impure) (s : CompilerM.State)
    : Prop where
  ngle : NGLe g₀ s.ngen
  envOk : JEnv.Ok s.lctx env
  scope : ∀ y, Code.jfv c y → y ∈ env.map (·.1)
  nodup : (Code.binders c ++ env.vars).Nodup
  envFresh : NGFresh s.ngen env.vars
  fap : Code.FapArity s.impureSigs c
  fresh : DFresh c s.ngen

section
variable {g₀ : NameGenerator} {env : JEnv} {c : Code .impure} {s : CompilerM.State}

theorem DPre.codeOk (hp : DPre g₀ env c s) (hl : LPre c s) : CodeOk s.lctx env c :=
  ⟨hl.norc, Code.InLCtx.jpsIn hl.inl, hp.scope, hp.nodup⟩

/-- A step of a part `k` of `c` keeps `DPre` of `c`. -/
theorem DPre.frame
    {k k' : Code .impure} {s' : CompilerM.State}
    (hp : DPre g₀ env c s) (ho : LOut k k' s s') (hk : ∀ y ∈ Code.binders k, y ∈ Code.binders c)
    : DPre g₀ env c s' where
  ngle := hp.ngle.trans ho.ngle
  envOk :=
    JEnv.Ok.congr
      (ho.fr.agree fun j hj h =>
        h.elim
          (fun hb => (List.nodup_append.1 hp.nodup).2.2 j (hk j hb) j hj rfl)
          (hp.envFresh.not_genRange (NGLe.refl _) hj))
      hp.envOk
  scope := hp.scope
  nodup := hp.nodup
  envFresh := hp.envFresh.mono ho.ngle
  fap := by rw [ho.st.2.1]; exact hp.fap
  fresh := hp.fresh.mono ho.ngle

/-- `DPre` of the output `c'` of a step that relates `c` to `c'` by `Code.RRDeadCore`. -/
theorem DPre.out
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {c' : Code .impure}
    {s' : CompilerM.State}
    (hp : DPre g₀ env c s) (hl : LPre c s) (ho : LOut c c' s s')
    (hrr : Code.RRDeadCore b X T JL (fun _ => False) c c') (hX : ∀ y, X y → ¬ GenFrom s'.ngen y)
    : DPre g₀ env c' s' where
  ngle := hp.ngle.trans ho.ngle
  envOk := (hp.frame ho fun _ h => h).envOk
  scope y hy := hp.scope y (hrr.jfv hy)
  nodup :=
    FreshPerm.nodup ho.fp hp.nodup fun y hy =>
      (List.mem_append.1 hy).elim (hl.fresh y) (hp.envFresh y)
  envFresh := hp.envFresh.mono ho.ngle
  fap := by rw [ho.st.2.1]; exact hrr.fapArity hp.fap
  fresh := hp.fresh.out hrr ho.fp hX

/-- `DPre` of a part `k` of `c` with the same join points in scope; `hok` holds in any context. -/
theorem DPre.sub
    {k : Code .impure} {l : LCtx}
    (hp : DPre g₀ env c s) (hok : CodeOk l env k) (hfap : Code.FapArity s.impureSigs k)
    (hfr : DFresh k s.ngen)
    : DPre g₀ env k s :=
  ⟨hp.ngle, hp.envOk, hok.inScope, hok.nodup, hp.envFresh, hfap, hfr⟩

theorem DPre.alt
    {cs : Cases .impure} {a : Alt .impure} (hp : DPre g₀ env (.cases cs) s) (ha : a ∈ cs.alts)
    : DPre g₀ env a.getCode s := ⟨
  hp.ngle,
  hp.envOk,
  fun y hy => hp.scope y ((Code.jfv_cases cs y).2 ⟨a, ha, hy⟩),
  List.Nodup.sublist ((Code.binders_sublist_of_mem ha).append_right _) hp.nodup,
  hp.envFresh,
  (Code.all_cases cs).1 hp.fap |>.2 a ha,
  DFresh.alt ha hp.fresh
⟩

theorem DPre.jp_cont
    {j : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    (hp : DPre g₀ env (.jp ⟨j, bn, ps, t, b⟩ k) s) (hl : LPre (.jp ⟨j, bn, ps, t, b⟩ k) s)
    : DPre g₀ ((j, b) :: env) k s := by
  have hpush := CodeOk.jp_push (hp.codeOk hl) hp.envOk
  refine
    ⟨hp.ngle, hpush.1, hpush.2.inScope, hpush.2.nodup, fun y hy => ?_, hp.fap.2.2, hp.fresh.jp_cont⟩
  simp only [JEnv.vars, List.mem_cons, List.mem_append] at hy
  rcases hy with rfl | hy | hy
  · exact hl.fresh _ (by simp [Code.binders])
  · exact hl.fresh _ (by simp [Code.binders, hy])
  · exact hp.envFresh _ hy

end

/--
`D.go x` resets only `x`, and only where it is dead; if it returns `false`, `x` is not read by
`c'`, and `c'` reads `x` only where `c` does.
-/
def DGoOut (x : FVarId) (env : JEnv) (g g' : NameGenerator) (c c' : Code .impure) (b : Bool)
    : Prop :=
  ∀ JL,
    JLEnv x JL env → (∀ j y, JL j y → ¬ GenRange g g' y)
      → Code.RRDeadCore false (· = x) (GenRange g g') JL (fun _ => False) c c'
        ∧ (b = false → ¬ Code.ReadIn JL c' x) ∧ (Code.ReadIn JL c' x → LReads x env c)

/-- `D x` resets only `x`, and only where it is dead. -/
def DRel (x : FVarId) (env : JEnv) (g g' : NameGenerator) (c c' : Code .impure) : Prop :=
  ∀ JL,
    JLEnv x JL env → (∀ j y, JL j y → ¬ GenRange g g' y)
      → Code.RRDeadCore false (· = x) (GenRange g g') JL (fun _ => False) c c'

theorem DRel.mono
    {x : FVarId} {env : JEnv} {g₁ g₂ G₁ G₂ : NameGenerator} {c c' : Code .impure}
    (h : DRel x env g₁ g₂ c c') (h₁ : NGLe G₁ g₁) (h₂ : NGLe g₂ G₂)
    : DRel x env G₁ G₂ c c' := fun JL hJ hA =>
  (h JL hJ fun j y hj hy => hA j y hj (GenRange.of_le h₁ h₂.2 hy)).monoT fun _ hy =>
    GenRange.of_le h₁ h₂.2 hy

theorem DGoOut.refl
    {x : FVarId} {env : JEnv} {g g' : NameGenerator} {c : Code .impure} {b : Bool}
    (hrc : Code.NoRC c) (hb : b = false → ¬ LReads x env c)
    : DGoOut x env g g' c c b := fun _ hJ _ =>
  ⟨Code.RRDeadCore.refl c hrc, fun h0 hr => hb h0 (Code.ReadIn.lreads c hJ hr),
    Code.ReadIn.lreads c hJ⟩

section
variable {x : FVarId} {env : JEnv} {g g₁ g₂ : NameGenerator}

theorem DGoOut.let_found
    {decl : LetDecl .impure} {k k' : Code .impure} {b : Bool} (h : DGoOut x env g g₁ k k' b)
    : DGoOut x env g g₁ (.let decl k) (.let decl k') true := fun JL hJ hA => ⟨
  .let decl (h JL hJ hA).1,
  nofun,
  fun hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | ⟨-, hr⟩
    · exact .let_dep (LetDecl.fv_dependsOn hr)
    · exact .let_k ((h JL hJ hA).2.2 hr)
⟩

theorem DGoOut.let_none
    {decl : LetDecl .impure} {k k' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hn : ¬ LetValue.fv decl.value x)
    : DGoOut x env g g₁ (.let decl k) (.let decl k') false := fun JL hJ hA => ⟨
  .let decl (h JL hJ hA).1,
  fun _ hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | ⟨-, hr⟩
    · exact hn hr
    · exact (h JL hJ hA).2.1 rfl hr,
  (h.let_found JL hJ hA).2.2
⟩

theorem DGoOut.let_other
    {decl : LetDecl .impure} {k k' k'' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hS : SOut x g₁ g₂ k' k'')
    (hle : NGLe g g₁) (hle₂ : g₁.idx ≤ g₂.idx) (hd : decl.dependsOn {x} = true)
    : DGoOut x env g g₂ (.let decl k) (.let decl k'') true := fun JL hJ hA =>
  have hA₁ : ∀ j y, JL j y → ¬ GenRange g g₁ y := fun j y hj hy =>
    hA j y hj (GenRange.of_le (NGLe.refl _) hle₂ hy)
  ⟨
    .let decl
      (hS JL k g hle
        (fun j y hj hy => hA j y hj (GenRange.of_le hle (Nat.le_refl _) hy))
        ((h JL hJ hA₁).2.1 rfl) (h JL hJ hA₁).1),
    nofun,
    fun _ => .let_dep hd
  ⟩

theorem DGoOut.letValues_found
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k k' : Code .impure}
    {b : Bool} (h : DGoOut x env g g₁ k k' b)
    : DGoOut x env g g₁ (.letValues ps f args k) (.letValues ps f args k') true := fun JL hJ hA => ⟨
  .letValues ps f args (h JL hJ hA).1,
  nofun,
  fun hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | ⟨-, hr⟩
    · exact .letValues_arg (args_dependsOn_of_mem hr)
    · exact .letValues_k ((h JL hJ hA).2.2 hr)
⟩

theorem DGoOut.letValues_none
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k k' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hn : ¬ Arg.fvar x ∈ args)
    : DGoOut x env g g₁ (.letValues ps f args k) (.letValues ps f args k') false := fun JL hJ hA => ⟨
  .letValues ps f args (h JL hJ hA).1,
  fun _ hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | ⟨-, hr⟩
    · exact hn hr
    · exact (h JL hJ hA).2.1 rfl hr,
  (h.letValues_found JL hJ hA).2.2
⟩

theorem DGoOut.letValues_other
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k k' k'' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hS : SOut x g₁ g₂ k' k'')
    (hle : NGLe g g₁) (hle₂ : g₁.idx ≤ g₂.idx)
    (hd : (CodeDecl.letValues ps f args).dependsOn {x} = true)
    : DGoOut x env g g₂ (.letValues ps f args k) (.letValues ps f args k'') true := fun JL hJ hA =>
  have hA₁ : ∀ j y, JL j y → ¬ GenRange g g₁ y := fun j y hj hy =>
    hA j y hj (GenRange.of_le (NGLe.refl _) hle₂ hy)
  ⟨
    .letValues ps f args
      (hS JL k g hle
        (fun j y hj hy => hA j y hj (GenRange.of_le hle (Nat.le_refl _) hy))
        ((h JL hJ hA₁).2.1 rfl) (h JL hJ hA₁).1),
    nofun,
    fun _ => .letValues_arg hd
  ⟩

theorem DGoOut.sset_found
    {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k k' : Code .impure} {b : Bool}
    (h : DGoOut x env g g₁ k k' b)
    : DGoOut x env g g₁ (.sset y i o z ty k) (.sset y i o z ty k') true := fun JL hJ hA => ⟨
  .sset y i o z ty (h JL hJ hA).1,
  nofun,
  fun hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with rfl | rfl | hr
    · exact .sset_x
    · exact .sset_z
    · exact .sset_k ((h JL hJ hA).2.2 hr)
⟩

theorem DGoOut.sset_none
    {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k k' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hn : ¬(x = y ∨ x = z))
    : DGoOut x env g g₁ (.sset y i o z ty k) (.sset y i o z ty k') false := fun JL hJ hA => ⟨
  .sset y i o z ty (h JL hJ hA).1,
  fun _ hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | hr | hr
    · exact hn (.inl hr)
    · exact hn (.inr hr)
    · exact (h JL hJ hA).2.1 rfl hr,
  (h.sset_found JL hJ hA).2.2
⟩

theorem DGoOut.sset_other
    {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k k' k'' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hS : SOut x g₁ g₂ k' k'')
    (hle : NGLe g g₁) (hle₂ : g₁.idx ≤ g₂.idx) (hd : x = y ∨ x = z)
    : DGoOut x env g g₂ (.sset y i o z ty k) (.sset y i o z ty k'') true := fun JL hJ hA =>
  have hA₁ : ∀ j y, JL j y → ¬ GenRange g g₁ y := fun j y hj hy =>
    hA j y hj (GenRange.of_le (NGLe.refl _) hle₂ hy)
  ⟨
    .sset y i o z ty
      (hS JL k g hle
        (fun j y hj hy => hA j y hj (GenRange.of_le hle (Nat.le_refl _) hy))
        ((h JL hJ hA₁).2.1 rfl) (h JL hJ hA₁).1),
    nofun,
    fun _ => by
      rcases hd with rfl | rfl
      · exact .sset_x
      · exact .sset_z
  ⟩

theorem DGoOut.uset_found
    {y : FVarId} {i : Nat} {z : FVarId} {k k' : Code .impure} {b : Bool}
    (h : DGoOut x env g g₁ k k' b)
    : DGoOut x env g g₁ (.uset y i z k) (.uset y i z k') true := fun JL hJ hA => ⟨
  .uset y i z (h JL hJ hA).1,
  nofun,
  fun hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with rfl | rfl | hr
    · exact .uset_x
    · exact .uset_z
    · exact .uset_k ((h JL hJ hA).2.2 hr)
⟩

theorem DGoOut.uset_none
    {y : FVarId} {i : Nat} {z : FVarId} {k k' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hn : ¬(x = y ∨ x = z))
    : DGoOut x env g g₁ (.uset y i z k) (.uset y i z k') false := fun JL hJ hA => ⟨
  .uset y i z (h JL hJ hA).1,
  fun _ hr => by
    simp only [Code.ReadIn] at hr
    rcases hr with hr | hr | hr
    · exact hn (.inl hr)
    · exact hn (.inr hr)
    · exact (h JL hJ hA).2.1 rfl hr,
  (h.uset_found JL hJ hA).2.2
⟩

theorem DGoOut.uset_other
    {y : FVarId} {i : Nat} {z : FVarId} {k k' k'' : Code .impure}
    (h : DGoOut x env g g₁ k k' false) (hS : SOut x g₁ g₂ k' k'')
    (hle : NGLe g g₁) (hle₂ : g₁.idx ≤ g₂.idx) (hd : x = y ∨ x = z)
    : DGoOut x env g g₂ (.uset y i z k) (.uset y i z k'') true := fun JL hJ hA =>
  have hA₁ : ∀ j y, JL j y → ¬ GenRange g g₁ y := fun j y hj hy =>
    hA j y hj (GenRange.of_le (NGLe.refl _) hle₂ hy)
  ⟨
    .uset y i z
      (hS JL k g hle
        (fun j y hj hy => hA j y hj (GenRange.of_le hle (Nat.le_refl _) hy))
        ((h JL hJ hA₁).2.1 rfl) (h JL hJ hA₁).1),
    nofun,
    fun _ => by
      rcases hd with rfl | rfl
      · exact .uset_x
      · exact .uset_z
  ⟩

end

theorem JLEnv.bot {x : FVarId} {env : JEnv} : JLEnv x (fun _ _ => False) env := fun _ h => h.elim

theorem JLEnv.ext
    {x : FVarId} {JL : FVarId → FVarId → Prop} {env : JEnv} {j : FVarId}
    {ps : Array (Param .impure)} {b b' : Code .impure}
    (hJ : JLEnv x JL env) (hb : Code.ReadIn JL b' x → LReads x env b)
    : JLEnv x (JLExt JL j ps b') ((j, b) :: env) := by
  intro j' hj'
  simp only [JLExt] at hj'
  by_cases h : j' = j
  · subst h
    simp only [↓ reduceIte] at hj'
    exact ⟨b, env, by simp [JEnv.find?_cons], hb hj'.1⟩
  · simp only [h, ↓ reduceIte] at hj'
    obtain ⟨b'', E, hf, hr⟩ := hJ j' hj'
    exact ⟨b'', E, by simp [JEnv.find?_cons, Ne.symm h, hf], hr⟩

/-- `D x` on `c` from a specification of `D.go x` on `c`. -/
theorem D_of_go
    (g₀ : NameGenerator) (x : FVarId) (hx : ∀ g, NGLe g₀ g → ¬ GenFrom g x)
    (info : CtorInfo) (c : Code .impure) (env : JEnv)
    (hgo' : ∀ post : Code .impure × Bool → RAssn,
      ⦃fun r ctx s =>
        (LPre c s ∧ DPre g₀ env c s)
          ∧ ∀ c' b s', DGoOut x env s.ngen s'.ngen c c' b → post (c', b) r ctx s'⦄
      D.go x info c
      ⦃post; fun _ => True⦄)
    (post : Code .impure → RAssn)
    : ⦃fun r ctx s =>
      (LPre c s ∧ DPre g₀ env c s) ∧ ∀ c' s', DRel x env s.ngen s'.ngen c c' → post c' r ctx s'⦄
      D x info c
      ⦃post; fun _ => True⦄ := by
  have hS := fun c => triple_conj (S_lctx x info c) (S_dead x info c)
  have hgo := triple_conj₂ (D_go_lctx x info c) hgo'
  clear hgo'
  rw [D]
  vcgen
  all_goals
    first
    | assumption
    | exact ‹LOut _ _ _ _›.toPre ‹LPre _ _›
    | exact hx _ (‹DPre _ _ _ _›.ngle.trans ‹LOut _ _ _ _›.ngle)
    | skip
  · rename_i h s₁ ho hd _; exact h _ _ fun JL hJ hA => (hd JL hJ hA).1
  · rename_i _ hp _ s₁ ho hd _ y hy
    exact (hp.fresh.out (hd _ JLEnv.bot nofun).1 ho.fp
      (fun y hy => hy ▸ hx _ (hp.ngle.trans ho.ngle))).1 y hy
  · rename_i _ hp h s₁ ho hd hb c'' s₂ hoS hS'
    exact h _ _ fun JL hJ hA =>
      hS' JL _ _ ho.ngle
        (fun j y hj hy => hA j y hj (GenRange.of_le ho.ngle (Nat.le_refl _) hy))
        ((hd JL hJ (fun j y hj hy => hA j y hj (GenRange.of_le (NGLe.refl _) hoS.ngle.2 hy))).2.1
          (Bool.eq_false_iff.2 hb))
        (hd JL hJ (fun j y hj hy => hA j y hj (GenRange.of_le (NGLe.refl _) hoS.ngle.2 hy))).1

theorem D_go_dead
    (g₀ : NameGenerator) (x : FVarId) (hx : ∀ g, NGLe g₀ g → ¬ GenFrom g x) (info : CtorInfo)
    : ∀ c env (post : Code .impure × Bool → RAssn),
      ⦃fun r ctx s =>
        (LPre c s ∧ DPre g₀ env c s)
          ∧ ∀ c' b s', DGoOut x env s.ngen s'.ngen c c' b → post (c', b) r ctx s'⦄
      D.go x info c
      ⦃post; fun _ => True⦄ := by
  have hS := fun c => triple_conj (S_lctx x info c) (S_dead x info c)
  apply D.go.induct x
    (motive2 := fun c =>
      ∀ env (post : Code .impure → RAssn),
        ⦃fun r ctx s =>
          (LPre c s ∧ DPre g₀ env c s) ∧ ∀ c' s', DRel x env s.ngen s'.ngen c c' → post c' r ctx s'⦄
        D x info c
        ⦃post; fun _ => True⦄)
  case case11 | case12 | case13 | case14 =>
    intros
    rename_i env post
    have hl := fun (y : Code .impure) post => Code.isFVarLiveIn_sound y x env (post := post)
    rw [D.go]
    vcgen [hl]
    · exact ‹DPre _ _ _ _›.envOk
    · exact ‹DPre _ _ _ _›.codeOk ‹LPre _ _›
    · rename_i hl _ h b hb
      exact h _ _ _ (DGoOut.refl hl.norc fun h0 hr => by subst h0; exact absurd (hb.2 hr) (by simp))
  case case3 | case5 | case7 | case9 =>
    intros
    rename_i hcu env post
    rw [D.go]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcu)]
    vcgen
    rename_i hl _ h
    exact h _ _ _ (DGoOut.refl hl.norc nofun)
  case case15 | case16 | case17 | case18 | case19 =>
    intros
    exact ⟨fun _ _ _ h => nomatch h.1.1.norc.root⟩
  case case20 =>
    intro c ih env post
    exact D_of_go g₀ x hx info c env (ih env) post
  case case4 | case6 | case8 | case10 =>
    intros
    rename_i hcu ih env post
    have hk := triple_conj₂ (D_go_lctx x info _) (ih env)
    clear ih
    rw [D.go]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcu)]
    vcgen [classifyUse_dead]
    all_goals
      first
      | (first | exact ‹LPre _ _›.let | exact ‹LPre _ _›.letValues | exact ‹LPre _ _›.sset | exact ‹LPre _ _›.uset)
      | (
          have hl := ‹LPre _ _›
          have ho := ‹LOut _ _ _ _›
          first | exact ho.toPre hl.let | exact ho.toPre hl.letValues | exact ho.toPre hl.sset | exact ho.toPre hl.uset
        )
      | exact hx _ (‹DPre _ _ _ _›.ngle.trans ‹LOut _ _ _ _›.ngle)
      | skip
    case vc3 =>
      have hp := ‹DPre _ _ _ _›
      first
      | refine hp.sub (CodeOk.letValues (hp.codeOk ‹LPre _ _›)) ?_ ?_
      | refine hp.sub (CodeOk.cont (hp.codeOk ‹LPre _ _›) (fun _ h => h.2) (fun _ h => h) (.inr ⟨_, rfl⟩)) ?_ ?_
      | refine hp.sub (CodeOk.cont (hp.codeOk ‹LPre _ _›) (fun _ h => h.2) (fun _ h => h) (.inl rfl)) ?_ ?_
      · first | exact hp.fap.2 | exact hp.fap
      · first | exact hp.fresh.let | exact hp.fresh.letValues | exact hp.fresh.sset | exact hp.fresh.uset
    case vc5 =>
      have hp := ‹DPre _ _ _ _›
      rw [‹LOut _ _ _ _›.st.2.1]
      first
      | exact hp.fap.1
      | exact ⟨(fun _ _ _ _ he => by cases he), (fun _ _ _ _ he => by cases he)⟩
    case vc10 =>
      have hp := ‹DPre _ _ _ _›
      have ho := ‹LOut _ _ _ _›
      have hd := ‹DGoOut _ _ _ _ _ _ _›
      have hX : ∀ y, y = x → ¬ GenFrom _ y := fun y hy => hy ▸ hx _ (hp.ngle.trans ho.ngle)
      rename_i y hy
      first
      | exact (hp.fresh.let.out (hd _ JLEnv.bot nofun).1 ho.fp hX).1 y hy
      | exact (hp.fresh.letValues.out (hd _ JLEnv.bot nofun).1 ho.fp hX).1 y hy
      | exact (hp.fresh.sset.out (hd _ JLEnv.bot nofun).1 ho.fp hX).1 y hy
      | exact (hp.fresh.uset.out (hd _ JLEnv.bot nofun).1 ho.fp hX).1 y hy
    case vc4 | vc6 =>
      simp only [Code.updateCont!]
      have h := ‹∀ c' b s', DGoOut _ _ _ _ _ c' b → post (c', b) _ _ s'›
      have hd := ‹DGoOut _ _ _ _ _ _ _›
      first
      | exact h _ _ _ hd.let_found
      | exact h _ _ _ hd.letValues_found
      | exact h _ _ _ hd.sset_found
      | exact h _ _ _ hd.uset_found
    case vc11 =>
      simp only [Code.updateCont!]
      rename_i hl hp h k' b s₁ ho hd hb _ hoth hot s₂ hoS hS'
      have hb := Bool.eq_false_iff.2 hb
      subst hb
      have hdep := hoth hot
      first
      | exact h _ _ _ (hd.let_other hS' ho.ngle hoS.ngle.2 hdep)
      | exact h _ _ _ (hd.letValues_other hS' ho.ngle hoS.ngle.2 hdep)
      | exact h _ _ _ (hd.sset_other hS' ho.ngle hoS.ngle.2 (sset_dependsOn hdep))
      | exact h _ _ _ (hd.uset_other hS' ho.ngle hoS.ngle.2 (uset_dependsOn hdep))
    case vc12 =>
      simp only [Code.updateCont!]
      have h := ‹∀ c' b s', DGoOut _ _ _ _ _ c' b → post (c', b) _ _ s'›
      have hd := ‹DGoOut _ _ _ _ _ _ _›
      have hb := Bool.eq_false_iff.2 ‹¬ _ = true›
      subst hb
      have hn := ‹_ = UseClassification.none → _› ‹_ = UseClassification.none›
      first
      | exact h _ _ _ (hd.let_none hn)
      | exact h _ _ _ (hd.letValues_none hn)
      | exact h _ _ _ (hd.sset_none hn)
      | exact h _ _ _ (hd.uset_none hn)
  case case2 =>
    intro decl k ihk ihv env post
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hk := triple_conj₂ (D_go_lctx x info k) (ihk ((j, b) :: env))
    have hv := triple_conj₂ (D_go_lctx x info b) (ihv env)
    clear ihk ihv
    rw [D.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    all_goals
      first
      | exact ‹LPre _ _›.jp.pk
      | exact ‹DPre _ _ _ _›.jp_cont ‹LPre _ _›
      | exact ‹LPre _ _›.jp_b_k ‹LOut _ _ _ _›
      | skip
    · rename_i hl hp _ k' f s₁ hok _
      have hp₁ := hp.frame hok fun y hy => by simp [Code.binders, hy]
      exact hp₁.sub (hp.codeOk hl).jp_value hp₁.fap.2.1 hp₁.fresh.jp_value
    · rename_i s hl hp h k' f s₁ hok hdk b' f' s₂ hob hdb
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      refine h _ _ _ fun JL hJ hA => ?_
      have hAb : ∀ j y, JL j y → ¬ GenRange s₁.ngen s₂.ngen y := fun j y hj hy =>
        hA j y hj (GenRange.of_le hok.ngle (Nat.le_refl _) hy)
      have hJ' := JLEnv.ext (j := j) (ps := ps) hJ (hdb JL hJ hAb).2.2
      have hAk : ∀ j' y, JLExt JL j ps b' j' y → ¬ GenRange s.ngen s₁.ngen y := by
        intro j' y hj' hy
        have hA' : ∀ j'', JL j'' y → False := fun j'' hj'' =>
          hA j'' y hj'' (GenRange.of_le (NGLe.refl _) hob.ngle.2 hy)
        unfold JLExt at hj'
        split at hj'
        · rcases Code.ReadIn.fv_or b' y hj'.1 with hf | ⟨j'', -, hj''⟩
          · rcases (hdb JL hJ hAb).1.fv hf with hf | rfl | hf
            · exact hp.fresh.jp_value.1 y hf hy.genFrom
            · exact hx _ hp.ngle hy.genFrom
            · exact hf
          · exact hA' j'' hj''
        · exact hA' j' hj'
      exact ⟨
        .jp j bn ps ps t (Params.BorrowEq.refl ps)
          ((hdb JL hJ hAb).1.monoT fun _ hy => GenRange.of_le hok.ngle (Nat.le_refl _) hy)
          ((hdk _ hJ' hAk).1.monoT fun _ hy => GenRange.of_le (NGLe.refl _) hob.ngle.2 hy),
        (hdk _ hJ' hAk).2.1,
        fun hr => .jp_k ((hdk _ hJ' hAk).2.2 hr)
      ⟩
  case case1 =>
    intro cs ih env post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hl := fun (y : Code .impure) post => Code.isFVarLiveIn_sound y x env (post := post)
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure → Context → CompilerM.Assn,
        ⦃fun r ctx s =>
          (LPre a.getCode s ∧ DPre g₀ env (.cases ⟨tn, rt, d, alts⟩) s)
            ∧ ∀ b s', LOut a.getCode b.getCode s s' → AltX (DRel x env s.ngen s'.ngen) a b
                → post' b r ctx s'⦄
          a.mapCodeM (D x info)
          ⦃post'; fun _ => True⦄ := by
      intro a ha post'
      have iha := triple_conj (D_lctx x info a.getCode) (ih a ha env)
      have hpa := fun s (hp : DPre g₀ env (.cases ⟨tn, rt, d, alts⟩) s) =>
        hp.alt (cs := ⟨tn, rt, d, alts⟩) ha
      clear ih
      rw [Alt.mapCodeM_eq]
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt _ k _ | default k =>
        simp only [Alt.getCode] at iha hpa ⊢
        vcgen
        all_goals first | assumption | exact hpa _ ‹_› | skip
        rename_i h k' s' ho hr
        simp only [Alt.updateCode]
        first | exact h _ _ ho ⟨rfl, hr⟩ | exact h _ _ ho hr
    clear ih
    have hm : ∀ post' : Array (Alt .impure) → Context → CompilerM.Assn,
        ⦃fun r ctx s =>
          (LPre (.cases ⟨tn, rt, d, alts⟩) s ∧ DPre g₀ env (.cases ⟨tn, rt, d, alts⟩) s)
            ∧ ∀ bs s',
              LOut (.cases ⟨tn, rt, d, alts⟩) (.cases ⟨tn, rt, d, bs.map id⟩) s s'
                → AlphaEqv.ListRel (fun a b => AltX (DRel x env s.ngen s'.ngen) a b) alts.toList
                    bs.toList
                → post' bs r ctx s'⦄
          (alts.mapM (·.mapCodeM (D x info)))
          ⦃post'; fun _ => True⦄ := fun post' =>
      ⟨fun r ctx s ⟨⟨hlp, hdp⟩, h⟩ =>
        (alts_mapM_loutR
          (E := fun _ => True)
          (·.mapCodeM (D x info)) id
          (fun a b g g' => AltX (DRel x env g g') a b)
          (fun _ s => DPre g₀ env (.cases ⟨tn, rt, d, alts⟩) s)
          tn rt d
          (fun _ _ _ _ _ _ h h₁ h₂ => AltX.imp (fun _ _ h => h.mono h₁ h₂) h)
          alts
          (fun a ha _ _ _ _ hI ho =>
            hI.frame ho fun y hy =>
              (Code.binders_sublist_of_mem (c := ⟨tn, rt, d, alts⟩) ha).subset hy)
          post').le_wp r ctx s ⟨⟨hstep, hlp, hdp⟩, h⟩⟩
    rw [D.go]
    dsimp only [Cases.alts]
    vcgen [hl, Array.mapMonoM_eq_mapM, hm]
    all_goals
      first
      | assumption
      | exact ‹DPre _ _ _ _›.envOk
      | exact ‹DPre _ _ _ _›.codeOk ‹LPre _ _›
      | skip
    · rename_i hl _ h b hb hbt s' _ hq
      simp only [Code.updateAlts!, Cases.updateAlts]
      exact h _ _ _ fun JL hJ hA => ⟨
        .cases tn rt d (Alts.rrx_of_forall₂_core (fun _ _ h => h JL hJ hA) hq),
        nofun,
        fun _ => hb.1 hbt
      ⟩
    · rename_i hl _ h b hb hbf
      exact h _ _ _ (DGoOut.refl hl.norc fun _ hr => hbf (hb.2 hr))

theorem D_dead
    (g₀ : NameGenerator) (x : FVarId) (hx : ∀ g, NGLe g₀ g → ¬ GenFrom g x)
    (info : CtorInfo) (c : Code .impure) (env : JEnv) (post : Code .impure → RAssn)
    : ⦃fun r ctx s =>
      (LPre c s ∧ DPre g₀ env c s) ∧ ∀ c' s', DRel x env s.ngen s'.ngen c c' → post c' r ctx s'⦄
      D x info c
      ⦃post; fun _ => True⦄ :=
  D_of_go g₀ x hx info c env (D_go_dead g₀ x hx info c env) post

end Lean.Compiler.LCNF.ResetReuseSpec
