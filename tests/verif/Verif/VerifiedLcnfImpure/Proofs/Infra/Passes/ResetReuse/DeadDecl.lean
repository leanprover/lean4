module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.DeadCore
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.PropagateBorrow
import all Init.Meta.Defs

/-! `Decl.insertResetReuse` only resets dead variables (`decl_dead`). -/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## Pure lemmas -/

mutual

theorem Code.RRDeadCore.binders_eq
    {T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore false (fun _ => False) T JL W c₁ c₂)
    : Code.binders c₂ = Code.binders c₁ :=
  match h with
  | .reset _ _ _ _ _ hx _ _ _ => hx.elim
  | .let _ h | .reuse _ _ _ _ _ _ _ _ h => by simp only [Code.binders, h.binders_eq]
  | .letValues _ _ _ h => by simp only [Code.binders, h.binders_eq]
  | .jp _ _ _ _ _ hp hb hk => by simp only [Code.binders, hb.binders_eq, hk.binders_eq, hp.fvarIds]
  | .cases _ _ _ h => by simp only [Code.binders, h.binders_eq]
  | .sset _ _ _ _ _ h | .uset _ _ _ h => by simp only [Code.binders, h.binders_eq]
  | .return _ | .returnValues _ | .jmp _ _ | .unreach _ => rfl

theorem Alts.RRDeadCore.binders_eq
    {T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RRDeadCore false (fun _ => False) T JL W alts₁ alts₂)
    : Alts.binders alts₂ = Alts.binders alts₁ :=
  match h with
  | .nil => rfl
  | .ctorAlt _ hk ha | .default hk ha => by simp only [Alts.binders, hk.binders_eq, ha.binders_eq]

end

mutual

theorem Code.resetsDead_of_resetsIn_bot {JL : FVarId → FVarId → Prop}
    : ∀ {c : Code .impure}, Code.ResetsIn (fun _ => False) c → Code.ResetsDead JL c
  | .let _ k, h =>
    ⟨fun n y hh hv => (h.1 n y hh hv).elim, Code.resetsDead_of_resetsIn_bot (c := k) h.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.resetsDead_of_resetsIn_bot (c := b) h.1, Code.resetsDead_of_resetsIn_bot (c := k) h.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsDead_of_resetsIn_bot (alts := alts) h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.resetsDead_of_resetsIn_bot (c := k) h
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.resetsDead_of_resetsIn_bot {JL : FVarId → FVarId → Prop}
    : ∀ {alts : List (Alt .impure)}, Alts.ResetsIn (fun _ => False) alts → Alts.ResetsDead JL alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.resetsDead_of_resetsIn_bot (c := k) h.1,
    Alts.resetsDead_of_resetsIn_bot (alts := alts) h.2
  ⟩

end

mutual

theorem Code.reusesIn_bot_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ReusesIn (fun _ => False) c
  | .let decl k, h => ⟨
    fun _ _ _ _ _ hv => by
      have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.reusesIn_bot_of_letValuesNoMemory (c := k) h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h => ⟨
    Code.reusesIn_bot_of_letValuesNoMemory (c := b) h.2.1,
    Code.reusesIn_bot_of_letValuesNoMemory (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.reusesIn_bot_of_letValuesNoMemory (alts := alts) h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.reusesIn_bot_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.reusesIn_bot_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)},
      Alts.LetValuesNoMemory alts → Alts.ReusesIn (fun _ => False) alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.reusesIn_bot_of_letValuesNoMemory (c := k) h.1,
    Alts.reusesIn_bot_of_letValuesNoMemory (alts := alts) h.2
  ⟩

end

mutual

theorem Code.reusesDead_of_reusesIn_bot {JL : FVarId → FVarId → Prop}
    : ∀ {c : Code .impure}, Code.ReusesIn (fun _ => False) c → Code.ReusesDead JL c
  | .let _ k, h =>
    ⟨fun w i u as hh hv => (h.1 w i u as hh hv).elim, Code.reusesDead_of_reusesIn_bot (c := k) h.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.reusesDead_of_reusesIn_bot (c := b) h.1, Code.reusesDead_of_reusesIn_bot (c := k) h.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.reusesDead_of_reusesIn_bot (alts := alts) h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.reusesDead_of_reusesIn_bot (c := k) h
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.reusesDead_of_reusesIn_bot {JL : FVarId → FVarId → Prop}
    : ∀ {alts : List (Alt .impure)}, Alts.ReusesIn (fun _ => False) alts → Alts.ReusesDead JL alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.reusesDead_of_reusesIn_bot (c := k) h.1,
    Alts.reusesDead_of_reusesIn_bot (alts := alts) h.2
  ⟩

end

mutual

theorem Code.DiscrsIn.mono {P Q : VarSet} (h : ∀ y, P y → Q y)
    : ∀ c : Code .impure, Code.DiscrsIn P c → Code.DiscrsIn Q c
  | .let _ k, hr
  | .oset _ _ _ k _, hr
  | .uset _ _ _ k _, hr
  | .sset _ _ _ _ _ k _, hr
  | .setTag _ _ k _, hr
  | .inc _ _ _ _ k _, hr
  | .dec _ _ _ _ _ k _, hr
  | .del _ k _, hr
  | .letValues _ _ _ k _, hr =>
    Code.DiscrsIn.mono h k hr
  | .jp ⟨_, _, _, _, b⟩ k, hr =>
    ⟨Code.DiscrsIn.mono h b hr.1, Code.DiscrsIn.mono h k hr.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hr =>
    ⟨h _ hr.1, Alts.DiscrsIn.mono h alts hr.2⟩
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.DiscrsIn.mono {P Q : VarSet} (h : ∀ y, P y → Q y)
    : ∀ alts : List (Alt .impure), Alts.DiscrsIn P alts → Alts.DiscrsIn Q alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, hr
  | .default k :: alts, hr
  | .alt _ _ k _ :: alts, hr =>
    ⟨Code.DiscrsIn.mono h k hr.1, Alts.DiscrsIn.mono h alts hr.2⟩

end

mutual

theorem Code.discrsIn_vars
    : ∀ c : Code .impure, Code.DiscrsIn (fun y => Code.fv c y ∨ y ∈ Code.binders c) c
  | .let decl k => by
    refine Code.DiscrsIn.mono (fun y hy => ?_) k (Code.discrsIn_vars k)
    simp only [Code.fv, Code.binders, List.mem_cons]
    by_cases he : y = decl.fvarId
    · exact .inr (.inl he)
    · rcases hy with hy | hy
      · exact .inl (.inr ⟨he, hy⟩)
      · exact .inr (.inr hy)
  | .letValues ps _ _ k _ => by
    refine Code.DiscrsIn.mono (fun y hy => ?_) k (Code.discrsIn_vars k)
    simp only [Code.fv, Code.binders, List.mem_append]
    by_cases he : y ∈ ps.toList.map (·.fvarId)
    · exact .inr (.inl he)
    · rcases hy with hy | hy
      · exact .inl (.inr ⟨he, hy⟩)
      · exact .inr (.inr hy)
  | .jp ⟨j, bn, ps, t, b⟩ k => by
    refine ⟨
      Code.DiscrsIn.mono (fun y hy => ?_) b (Code.discrsIn_vars b),
      Code.DiscrsIn.mono (fun y hy => ?_) k (Code.discrsIn_vars k)
    ⟩
    · simp only [Code.fv, Code.binders, List.mem_cons, List.mem_append]
      by_cases hp : y ∈ ps.toList.map (·.fvarId)
      · simp [hp]
      · rcases hy with hy | hy <;> simp [hp, hy]
    · simp only [Code.fv, Code.binders, List.mem_cons, List.mem_append]
      rcases hy with hy | hy <;> simp [hy]
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => by
    refine ⟨.inl (.inl rfl), Alts.DiscrsIn.mono (fun y hy => ?_) alts (Alts.discrsIn_vars alts)⟩
    simp only [Code.fv, Code.binders]
    rcases hy with hy | hy
    · exact .inl (.inr hy)
    · exact .inr hy
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ => by
    refine Code.DiscrsIn.mono (fun y hy => ?_) k (Code.discrsIn_vars k)
    simp only [Code.fv, Code.binders]
    rcases hy with hy | hy
    · exact .inl (by simp [hy])
    · exact .inr hy
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => trivial

theorem Alts.discrsIn_vars
    : ∀ alts : List (Alt .impure),
      Alts.DiscrsIn (fun y => Alts.fv alts y ∨ y ∈ Alts.binders alts) alts
  | [] => trivial
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts => by
    refine ⟨
        Code.DiscrsIn.mono (fun y hy => ?_) k (Code.discrsIn_vars k),
        Alts.DiscrsIn.mono (fun y hy => ?_) alts (Alts.discrsIn_vars alts)
      ⟩
      <;> · simp only [Alts.fv, Alts.binders, List.mem_append]
            rcases hy with hy | hy <;> simp [hy]

end

/-! ## Declarations -/

/-- The calls of the body of `decl` have at most as many arguments as their signatures. -/
abbrev Decl.FapArity (sigs : Std.HashMap Name (Signature .impure)) : Decl .impure → Prop :=
  Decl.AllH (Head.FapArity sigs)

/-- The precondition of a run of `insertResetReuseCore` on `d` in `s`. -/
def CorePre (relaxed : Bool) (d : Decl .impure) (s : CompilerM.State) : Prop :=
  ∃ c U,
    d.value = .code c ∧ (∀ y, GenFrom s.ngen y → U y) ∧ LPre c s ∧ RPre s.ngen U [] c s
      ∧ Code.ResetsIn (fun y => ¬ GenFrom s.ngen y) c ∧ Code.ResetsDead (fun _ _ => False) c
      ∧ (relaxed = false → Code.ResetsIn (fun _ => False) c)
      ∧ Code.ReusesIn (fun y => U y ∧ ¬ GenFrom s.ngen y) c ∧ Code.ReusesDead (fun _ _ => False) c

theorem core_dead' (d : Decl .impure) (ctx : Context) (post : Decl .impure → CompilerM.Assn)
    : ⦃fun c s =>
      CorePre ctx.relaxedReuse d s
        ∧ ∀ U,
          (∀ y, GenFrom s.ngen y → U y)
            → ∀ c₀ c' s',
              d.value = .code c₀ → LOut c₀ c' s s' → CoreOut U ctx.ownedness c₀ c' s.ngen s'.ngen
                → post { d with value := .code c' } c s'⦄
      (Decl.insertResetReuseCore d ctx : CompilerM _)
      ⦃post; fun _ => True⦄ := by
  refine ⟨fun c s h => ?_⟩
  obtain ⟨⟨c₀, U, hv, hU, hl, hr, hri, hrd, hrel, hui, hud⟩, hp⟩ := h
  exact (readerT_run_triple _ ctx
      (core_dead (GenFrom s.ngen) U hU s.ngen
        (fun i hi => ⟨i, hi, rfl⟩)
        d c₀ hv
        fun d' _ => post d')).le_wp c s
    ⟨hl, hr, hri, hrd, hrel, hui, hud, fun c' s' ho hc => hp U hU c₀ c' s' hv ho hc⟩

/-- The facts of a run of `insertResetReuseCore` on code without resets. -/
structure BotOk (c : Code .impure) (s : CompilerM.State) : Prop where
  lpre : LPre c s
  dpre : DPre s.ngen [] c s
  discrs : Code.DiscrsIn (fun y => ¬ GenFrom s.ngen y) c
  resets : Code.ResetsIn (fun _ => False) c
  reuses : Code.ReusesIn (fun _ => False) c

theorem BotOk.corePre
    {c : Code .impure} {s : CompilerM.State} (h : BotOk c s)
    (relaxed : Bool)
    {d : Decl .impure} (hv : d.value = .code c)
    : CorePre relaxed d s := ⟨
  c,
  GenFrom s.ngen,
  hv,
  fun _ h => h,
  h.lpre,
  ⟨h.dpre, h.discrs⟩,
  Code.ResetsIn.mono (fun _ h => h.elim) c h.resets,
  Code.resetsDead_of_resetsIn_bot h.resets,
  fun _ => h.resets,
  Code.ReusesIn.mono (fun _ h => h.elim) c h.reuses,
  Code.reusesDead_of_reusesIn_bot h.reuses
⟩

/-- The input of the second run of `insertResetReuseCore`. -/
theorem BotOk.corePre_next
    {c c' : Code .impure} {s s' : CompilerM.State} (h : BotOk c s)
    {own : Std.HashMap FVarId Ownedness} {U : VarSet} (hU : ∀ y, GenFrom s.ngen y → U y)
    (ho : LOut c c' s s') (hc : CoreOut U own c c' s.ngen s'.ngen)
    {d : Decl .impure} (hv : d.value = .code c')
    : CorePre true d s' := by
  obtain ⟨hrd, hud, hrr⟩ := hc
  have hT : ∀ y, ¬ GenFrom s.ngen y → ¬ GenFrom s'.ngen y := fun y hy h =>
    hy (GenFrom.mono ho.ngle h)
  refine ⟨
    c',
    GenFrom s.ngen,
    hv,
    fun _ h => GenFrom.mono ho.ngle h,
    ho.toPre h.lpre,
    ⟨
      {
        h.dpre.out h.lpre ho hrr fun y hy hg => hy.1 (hU y (GenFrom.mono ho.ngle hg)) with
        ngle := NGLe.refl _
      },
      hrr.discrsIn h.discrs
    ⟩,
    hrr.resetsIn
      (fun y hy => hT y fun hg => hy.1 (hU y hg))
      (Code.ResetsIn.mono (fun _ h => h.elim) c h.resets),
    hrd,
    nofun,
    hrr.reusesIn
      (fun y hy => ⟨hy.genFrom, fun hg => GenRange.not_genFrom hy hg (Nat.le_refl _)⟩)
      (fun _ h => h.elim)
      (Code.ReusesIn.mono (fun _ h => h.elim) c h.reuses),
    hud
  ⟩

/--
The output of `applyOwnedness` on the body of a declaration before the memory management passes.
-/
theorem BotOk.of_applyOwnedness
    {decl : Decl .impure} {c c' : Code .impure} {s s' : CompilerM.State}
    (hv : decl.value = .code c) (hwf : Decl.WF decl) (hpre : Decl.PreRC decl)
    (hng : NGenFresh s.ngen decl) (hfa : Decl.FapArity s.impureSigs decl) (hl : LPre c' s')
    (hle : NGLe s.ngen s'.ngen) (hst : StoreEq s s')
    (hrr : ∀ X T JL W, Code.RRDeadCore false X T JL W c c')
    : BotOk c' s' := by
  have hrr := hrr (fun _ => False) (fun _ => False) (fun _ _ => False) (fun _ => False)
  have hb := hrr.binders_eq
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  rw [Decl.preRC_iff] at hpre
  replace hfa := hfa.code hv
  replace hng := NGenFresh.mono hng hle
  unfold NGenFresh Decl.vars at hng
  rw [hv] at hu hcl hpre hng
  have hfresh : ∀ y, y ∈ Decl.paramIds decl ∨ y ∈ Code.binders c → ¬ GenFrom s'.ngen y := by
    rintro y hy ⟨i, hi, rfl⟩
    exact hng _ (List.mem_append.2 hy) i hi rfl
  refine ⟨
    hl,
    ⟨
      NGLe.refl _,
      trivial,
      fun y hy => absurd (hrr.jfv hy) (hcl.2 y),
      by simpa [JEnv.vars] using hl.nodup,
      nofun,
      by rw [hst.2.1]; exact hrr.fapArity hfa,
      fun y hy => ?_,
      fun y hy => hfresh y (.inr (hb ▸ hy))
    ⟩,
    ?_,
    hrr.resetsIn (fun _ h => h) (Code.resetsIn_bot_of_letValuesNoMemory hpre.2),
    hrr.reusesIn (fun _ h => h) (fun _ h => h) (Code.reusesIn_bot_of_letValuesNoMemory hpre.2)
  ⟩
  · rcases hrr.fv hy with hy | hy | hy
    · exact hfresh y (.inl (hcl.1 y hy))
    · exact hy.elim
    · exact hy.elim
  · refine hrr.discrsIn (Code.DiscrsIn.mono (fun y hy => hfresh y ?_) c (Code.discrsIn_vars c))
    rcases hy with hy | hy
    · exact .inl (hcl.1 y hy)
    · exact .inr hy

/-- The targets of the `reset`s of the body of `decl` are in `X`. -/
def Decl.ResetsIn (X : VarSet) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ResetsIn X c
  | .extern .. => True

mutual

theorem Code.jumpsTo_jfv_or_jps {j : FVarId}
    : ∀ {c : Code .impure}, Code.JumpsTo c j → Code.jfv c j ∨ j ∈ Code.jps c
  | .let _ k, h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.jumpsTo_jfv_or_jps (c := k) h
  | .jp ⟨i, _, _, _, b⟩ k, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.jps, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Code.jumpsTo_jfv_or_jps h with h | h
      · exact .inl (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases Code.jumpsTo_jfv_or_jps h with h | h
      · by_cases he : j = i
        · exact .inr (.inl he)
        · exact .inl (.inr ⟨he, h⟩)
      · exact .inr (.inr (.inr h))
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.jumpsTo_jfv_or_jps (alts := alts) h
  | .jmp _ _, h =>
    .inl h
  | .return .., h
  | .returnValues .., h
  | .unreach .., h
  | .fun .., h =>
    h.elim

theorem Alts.jumpsTo_jfv_or_jps {j : FVarId}
    : ∀ {alts : List (Alt .impure)}, Alts.JumpsTo alts j → Alts.jfv alts j ∨ j ∈ Alts.jps alts
  | [], h => h.elim
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => by
    simp only [Alts.JumpsTo, Alts.jfv, Alts.jps, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Code.jumpsTo_jfv_or_jps h with h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
    · rcases Alts.jumpsTo_jfv_or_jps h with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

end

/-! ## Constants -/

mutual

/-- The join points of `c` and their parameters. -/
def Code.jpVars : Code .impure → List FVarId
  | .let _ k => Code.jpVars k
  | .letValues ps _ _ k _ => ps.toList.map (·.fvarId) ++ Code.jpVars k
  | .jp ⟨j, _, ps, _, b⟩ k => j :: ps.toList.map (·.fvarId) ++ Code.jpVars b ++ Code.jpVars k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.jpVars alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.jpVars k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.jpVars : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.jpVars k ++ Alts.jpVars alts

end

mutual

/-- A condition on the `let`s of `c` holds of the `let`s of every code inside of `c`. -/
theorem Code.all_letDecls {L : LetDecl .impure → Prop}
    : ∀ {c : Code .impure},
      (∀ d ∈ Code.letDecls c, L d) → Code.All (fun s => ∀ d ∈ Code.letDecls s, L d) c
  | .let _ _, h => ⟨h, Code.all_letDecls fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
  | .oset .., h
  | .uset .., h
  | .sset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h
  | .letValues .., h =>
    ⟨h, Code.all_letDecls h⟩
  | .jp ⟨_, _, _, _, _⟩ _, h => ⟨
    h,
    Code.all_letDecls fun d hd => h d (List.mem_append_left _ hd),
    Code.all_letDecls fun d hd => h d (List.mem_append_right _ hd)
  ⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, h =>
    ⟨h, Alts.all_letDecls h⟩
  | .jmp .., h
  | .return _, h
  | .returnValues .., h
  | .unreach _, h
  | .fun .., h =>
    h

theorem Alts.all_letDecls {L : LetDecl .impure → Prop}
    : ∀ {alts : List (Alt .impure)},
      (∀ d ∈ Alts.letDecls alts, L d) → Alts.All (fun s => ∀ d ∈ Code.letDecls s, L d) alts
  | [], _ => trivial
  | .ctorAlt .. :: _, h
  | .default _ :: _, h
  | .alt .. :: _, h => ⟨
    Code.all_letDecls fun d hd => h d (List.mem_append_left _ hd),
    Alts.all_letDecls fun d hd => h d (List.mem_append_right _ hd)
  ⟩

end

mutual

/-- A condition on the join point variables of `c` holds of those of every code inside of `c`. -/
theorem Code.all_jpVars {S : FVarId → Prop}
    : ∀ {c : Code .impure},
      (∀ y ∈ Code.jpVars c, S y) → Code.All (fun s => ∀ y ∈ Code.jpVars s, S y) c
  | .let _ _, h
  | .oset .., h
  | .uset .., h
  | .sset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h =>
    ⟨h, Code.all_jpVars h⟩
  | .letValues .., h =>
    ⟨h, Code.all_jpVars fun y hy => h y (by simp [Code.jpVars, hy])⟩
  | .jp ⟨_, _, _, _, _⟩ _, h => ⟨
    h,
    Code.all_jpVars fun y hy => h y (by simp [Code.jpVars, hy]),
    Code.all_jpVars fun y hy => h y (by simp [Code.jpVars, hy])
  ⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, h =>
    ⟨h, Alts.all_jpVars h⟩
  | .jmp .., h
  | .return _, h
  | .returnValues .., h
  | .unreach _, h
  | .fun .., h =>
    h

theorem Alts.all_jpVars {S : FVarId → Prop}
    : ∀ {alts : List (Alt .impure)},
      (∀ y ∈ Alts.jpVars alts, S y) → Alts.All (fun s => ∀ y ∈ Code.jpVars s, S y) alts
  | [], _ => trivial
  | .ctorAlt .. :: _, h
  | .default _ :: _, h
  | .alt .. :: _, h => ⟨
    Code.all_jpVars fun y hy => h y (List.mem_append_left _ hy),
    Alts.all_jpVars fun y hy => h y (List.mem_append_right _ hy)
  ⟩

end

mutual

theorem Code.binders_perm
    : ∀ c : Code .impure, (Code.binders c).Perm ((Code.letDecls c).map (·.fvarId) ++ Code.jpVars c)
  | .let d k => by
    simp only [Code.binders, Code.letDecls, Code.jpVars, List.map_cons, List.cons_append]
    exact (Code.binders_perm k).cons _
  | .letValues ps _ _ k _ => by
    have hk := Code.binders_perm k
    simp only [Code.binders, Code.letDecls, Code.jpVars]
    grind
  | .jp ⟨j, _, ps, _, b⟩ k => by
    have hb := Code.binders_perm b
    have hk := Code.binders_perm k
    simp only [Code.binders, Code.letDecls, Code.jpVars, List.map_append]
    grind
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.binders_perm alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.binders_perm k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => by
    simp [Code.binders, Code.letDecls, Code.jpVars]

theorem Alts.binders_perm
    : ∀ alts : List (Alt .impure),
      (Alts.binders alts).Perm ((Alts.letDecls alts).map (·.fvarId) ++ Alts.jpVars alts)
  | [] => by simp [Alts.binders, Alts.letDecls, Alts.jpVars]
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts => by
    have hk := Code.binders_perm k
    have ha := Alts.binders_perm alts
    simp only [Alts.binders, Alts.letDecls, Alts.jpVars, List.map_append]
    grind

end

/-- `z` is bound by a `let` of a constant in `c`. -/
def Code.ConstBinder (c : Code .impure) (z : FVarId) : Prop :=
  ∃ d ∈ Code.letDecls c, d.fvarId = z ∧ LetValue.IsConstCall d.value

theorem Code.constLets_of_nodup
    {c : Code .impure} (hn : ((Code.letDecls c).map (·.fvarId) ++ Code.jpVars c).Nodup)
    : Code.ConstLets (Code.ConstBinder c) c := by
  refine (Code.all_and.2 ⟨
    Code.all_letDecls (L := (· ∈ Code.letDecls c)) fun _ h => h,
    Code.all_jpVars (S := (· ∈ Code.jpVars c)) fun _ h => h
  ⟩).mono fun s => ?_
  cases s <;> rintro ⟨hl, hj⟩ <;> try trivial
  case «let» d _ =>
    exact fun ⟨d', hd', he, hc⟩ =>
      List.eq_of_nodup_map (List.nodup_append.1 hn).1 hd' (hl d List.mem_cons_self) he ▸ hc
  case letValues ps _ _ _ _ =>
    refine fun p hp ⟨d', hd', he, _⟩ =>
      (List.nodup_append.1 hn).2.2 _ (List.mem_map.2 ⟨d', hd', rfl⟩) _ (hj _ ?_) he
    simp only [Code.jpVars, List.mem_append]
    exact .inl (List.mem_map_of_mem hp)
  case jp decl _ =>
    rcases decl with ⟨j, n, ps, t, b⟩
    refine fun p hp ⟨d', hd', he, _⟩ =>
      (List.nodup_append.1 hn).2.2 _ (List.mem_map.2 ⟨d', hd', rfl⟩) _ (hj _ ?_) he
    simp only [Code.jpVars, List.mem_cons, List.mem_append]
    exact .inl (.inl (.inr (List.mem_map_of_mem hp)))

mutual

theorem Code.JpsIn.params_jpVars {l : LCtx}
    : ∀ {c : Code .impure},
      Code.JpsIn l c
        → ∀ j ∈ Code.jps c, ∀ d,
          (l.funDecls .impure)[j]? = some d → ∀ q ∈ d.params.toList, q.fvarId ∈ Code.jpVars c
  | .let _ k, h, j, hj, d, hd, q, hq
  | .oset _ _ _ k _, h, j, hj, d, hd, q, hq
  | .uset _ _ _ k _, h, j, hj, d, hd, q, hq
  | .sset _ _ _ _ _ k _, h, j, hj, d, hd, q, hq
  | .setTag _ _ k _, h, j, hj, d, hd, q, hq
  | .inc _ _ _ _ k _, h, j, hj, d, hd, q, hq
  | .dec _ _ _ _ _ k _, h, j, hj, d, hd, q, hq
  | .del _ k _, h, j, hj, d, hd, q, hq =>
    Code.JpsIn.params_jpVars (c := k) h.2 j hj d hd q hq
  | .letValues _ _ _ k _, h, j, hj, d, hd, q, hq => by
    have := Code.JpsIn.params_jpVars (c := k) h.2 j hj d hd q hq
    simp [Code.jpVars, this]
  | .jp ⟨i, n, ps, t, b⟩ k, h, j, hj, d, hd, q, hq => by
    simp only [Code.jps, List.mem_cons, List.mem_append] at hj
    rcases hj with rfl | hj | hj
    · rw [show (l.funDecls .impure)[j]? = some ⟨j, n, ps, t, b⟩ from h.1] at hd
      cases hd
      have : q.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map.2 ⟨q, hq, rfl⟩
      simp [Code.jpVars, this]
    · have := Code.JpsIn.params_jpVars h.2.1 j hj d hd q hq
      simp [Code.jpVars, this]
    · have := Code.JpsIn.params_jpVars h.2.2 j hj d hd q hq
      simp [Code.jpVars, this]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h, j, hj, d, hd, q, hq =>
    Alts.JpsIn.params_jpVars (alts := alts) h.2 j hj d hd q hq
  | .jmp .., _, _, hj, _, _, _, _
  | .return .., _, _, hj, _, _, _, _
  | .returnValues .., _, _, hj, _, _, _, _
  | .unreach .., _, _, hj, _, _, _, _
  | .fun .., _, _, hj, _, _, _, _ =>
    nomatch hj

theorem Alts.JpsIn.params_jpVars {l : LCtx}
    : ∀ {alts : List (Alt .impure)},
      Alts.JpsIn l alts
        → ∀ j ∈ Alts.jps alts, ∀ d,
          (l.funDecls .impure)[j]? = some d → ∀ q ∈ d.params.toList, q.fvarId ∈ Alts.jpVars alts
  | [], _, _, hj, _, _, _, _ => nomatch hj
  | .ctorAlt _ k _ :: alts, h, j, hj, d, hd, q, hq
  | .default k :: alts, h, j, hj, d, hd, q, hq
  | .alt _ _ k _ :: alts, h, j, hj, d, hd, q, hq => by
    simp only [Alts.jps, List.mem_append] at hj
    simp only [Alts.jpVars, List.mem_append]
    rcases hj with hj | hj
    · exact .inl (Code.JpsIn.params_jpVars h.1 j hj d hd q hq)
    · exact .inr (Alts.JpsIn.params_jpVars h.2 j hj d hd q hq)

end

/-- The variables of the body of `decl` bound by constants. -/
def Decl.ConstBinder (decl : Decl .impure) : FVarId → Prop :=
  match decl.value with
  | .code c => Code.ConstBinder c
  | .extern .. => fun _ => False

theorem Decl.ConstsBorrowed.toCode
    {decl : Decl .impure} {V : Std.HashMap FVarId Ownedness}
    (h : Decl.ConstsBorrowed (Decl.ConstBinder decl) V decl)
    : ∀ c,
      decl.value = .code c
        → Code.ConstsBorrowed (Code.ConstBinder c) (fun y => ¬ V.getD y .bot ≠ .borrow) c := by
  intro c hc
  have := h c hc
  unfold Decl.ConstBinder at this
  rw [hc] at this
  exact Code.ConstsBorrowed.mono (fun _ _ hb hx => hx hb) this

/-- The join points of the body of `decl` are recorded in `lctx` as they are. -/
def Decl.JpsRecorded (lctx : LCtx) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.JpsIn lctx c
  | .extern .. => True

theorem Decl.constHyps_of
    {decl : Decl .impure} {lctx : LCtx} (hwf : Decl.WF decl) (hj : Decl.JpsRecorded lctx decl)
    : Decl.ConstHyps (Decl.ConstBinder decl) lctx decl := by
  have hu := hwf.uniqueBinders
  have hcl := hwf.closed
  unfold Decl.UniqueBinders at hu
  unfold Decl.Closed at hcl
  unfold Decl.ConstHyps Decl.ConstBinder Decl.JpsRecorded at *
  rcases hv : decl.value with c | e
  · rw [hv] at hu hcl hj
    simp only
    have hn : ((Code.letDecls c).map (·.fvarId) ++ Code.jpVars c).Nodup :=
      (Code.binders_perm c).nodup_iff.1 (List.nodup_append.1 hu).2.1
    refine ⟨
      fun p hp ⟨d, hd, he, _⟩ => ?_,
      Code.constLets_of_nodup hn,
      fun j hjc d hd q hq ⟨d', hd', he, _⟩ => ?_
    ⟩
    · refine (List.nodup_append.1 hu).2.2 p.fvarId (List.mem_map.2 ⟨p, hp, rfl⟩) _ ?_ rfl
      exact (Code.binders_perm c).mem_iff.2 (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, he⟩))
    · have hjj : j ∈ Code.jps c := by
        rcases Code.jumpsTo_jfv_or_jps hjc with h | h
        · exact absurd h (hcl.2 j)
        · exact h
      exact (List.nodup_append.1 hn).2.2 _ (List.mem_map.2 ⟨d', hd', rfl⟩) _
        (Code.JpsIn.params_jpVars hj j hjj d hd q hq) he
  · simp only
    exact ⟨fun _ _ h => h, trivial⟩

theorem Decl.InLCtx.jpsRecorded {l : LCtx} {d : Decl .impure} (h : Decl.InLCtx l d)
    : Decl.JpsRecorded l d := by
  unfold Decl.JpsRecorded
  split
  · rename_i c hv; exact Code.InLCtx.jpsIn (h.2.code hv)
  · trivial

/-- The facts about the output `d'` of `Decl.insertResetReuse` on `d`. -/
def DeclOut (d d' : Decl .impure) : Prop :=
  Decl.ResetsDead d'
    ∧ (∃ X : VarSet,
      Decl.ResetsIn X d'
        ∧ ∀ c, d.value = .code c → Code.ConstsBorrowed (Code.ConstBinder c) (fun y => ¬ X y) c)
    ∧ Decl.ReusesDead d'

theorem decl_dead
    (decl : Decl .impure) (hwf : Decl.WF decl) (hpre : Decl.PreRC decl)
    (post : Decl .impure → CompilerM.Assn)
    : ⦃fun ctx s =>
      (DPreL decl s ∧ Decl.FapArity s.impureSigs decl) ∧ ∀ d' s', DeclOut decl d' → post d' ctx s'⦄
      LCNF.Decl.insertResetReuse decl
      ⦃post; fun _ => True⦄ := by
  have hcore := core_dead'
  have han := fun post =>
    ResetReuseProof.Decl.analyzePropagatedBorrows_consts decl (Decl.ConstBinder decl) (post := post)
  unfold LCNF.Decl.insertResetReuse
  rcases hv : decl.value with c | e
  · have hpre' := hpre
    rw [Decl.preRC_iff] at hpre'
    rw [hv] at hpre'
    have hu := hwf.uniqueBinders
    have hu' := hu
    unfold Decl.UniqueBinders at hu'
    rw [hv] at hu'
    have hd : ∀ x ∈ decl.params.toList.map (·.fvarId), x ∉ Code.binders c := fun x hx hb =>
      (List.nodup_append.1 hu').2.2 x hx x hb rfl
    have hao := fun values post => applyOwnedness_lctx decl c hv values post
    have hbot
        : ∀ {s s₁ s₂ : CompilerM.State} {ps' : Array (Param .impure)} {c₁ : Code .impure},
          DPreL decl s → Decl.FapArity s.impureSigs decl → UPOut decl.params.toList ps'.toList s s₁
            → LOut c c₁ s₁ s₂ → (∀ X T JL W, Code.RRDeadCore false X T JL W c c₁)
            → BotOk c₁ s₂ := fun hp hfa hup ho hrr =>
      BotOk.of_applyOwnedness hv hwf hpre hp.fresh hfa
        (ho.toPre ((hp.lpre hv hu hpre'.1).of_upout hup hd))
        ((show NGLe _ _ from hup.ngen ▸ NGLe.refl _).trans ho.ngle) (hup.sfr.trans ho.st) hrr
    vcgen [han]
    case vc1 => exact hpre
    case vc2 => exact Decl.constHyps_of hwf (Decl.InLCtx.jpsRecorded ‹DPreL decl _›.inl)
    case vc3 => rename_i hp _ _ _ _ q hq; exact (((Decl.inLCtx_code hv).1 hp.inl).1 q hq).1
    case vc4 => exact (List.nodup_append.1 hu').1
    case vc5 => rename_i x hx; exact hd x hx
    case vc6 => exact ‹DPreL decl _›.lpre hv hu hpre'.1
    case vc7 =>
      rename_i hp hfa _ _ _ _ _ _ _ hup ho hrr
      exact (hbot hp hfa hup ho hrr).corePre false rfl
    case vc8 =>
      rename_i hp hfa _ _ _ _ _ _ _ hup ho hrr U₁ hU₁ _ _ _ he ho₂ hc₂
      cases he
      exact (hbot hp hfa hup ho hrr).corePre_next hU₁ ho₂ hc₂ rfl
    case vc9 =>
      rename_i hp hfa h _ hcb _ _ _ _ hup ho hrr _ _ _ _ _ he ho₂ hc₂ _ _ _ _ _ he₂ _ hc₃
      cases he
      cases he₂
      refine h _ _ ⟨
        hc₃.1,
        ⟨
          fun y => ownedness.getD y .bot ≠ .borrow,
          ?_,
          fun c' hc' => Decl.ConstsBorrowed.toCode hcb c' hc'
        ⟩,
        hc₃.2.1
      ⟩
      exact hc₃.2.2.resetsIn
        (fun _ h => h.2)
        (hc₂.2.2.resetsIn
          (fun _ h => h.2)
          (Code.ResetsIn.mono (fun _ h => h.elim) _ (hbot hp hfa hup ho hrr).resets))
    case vc10 =>
      rename_i _ _ h _
      refine h _ _ ⟨
        Decl.resetsDead_of_preRC hpre,
        ⟨
          fun _ => False,
          ?_,
          fun c' _ => Code.ConstsBorrowed.mono (fun _ _ _ h => h) (Code.ConstsBorrowed.top _ c')
        ⟩,
        ?_
      ⟩
      · unfold Decl.ResetsIn
        rw [hv]
        exact Code.resetsIn_bot_of_letValuesNoMemory hpre'.2
      · unfold Decl.ReusesDead
        rw [hv]
        exact Code.reusesDead_of_reusesIn_bot (Code.reusesIn_bot_of_letValuesNoMemory hpre'.2)
  · have hao := fun values post => applyOwnedness_extern decl e hv values post
    have hce
        : ∀ (d : Decl .impure),
          d.value = .extern e
            → ∀ ctx (post : Decl .impure → CompilerM.Assn),
              ⦃fun c s => post { d with value := .extern e } c s⦄
              (Decl.insertResetReuseCore d ctx : CompilerM _)
              ⦃post⦄ := fun d he ctx post =>
      readerT_run_triple _ ctx (core_extern d e he fun d' _ => post d')
    have hce₁ := hce decl hv
    have hce₂ := hce { decl with value := .extern e } rfl
    clear hce hcore
    vcgen [han]
    case vc1 => exact hpre
    case vc2 => exact Decl.constHyps_of hwf (Decl.InLCtx.jpsRecorded ‹DPreL decl _›.inl)
    all_goals
      try clear ‹Decl.ConstsBorrowed _ _ _› ‹Std.HashMap _ _›
      rename_i hpost _
      exact hpost _ _ ⟨
        by simp [Decl.ResetsDead, hv],
        ⟨
          fun _ => False,
          by simp [Decl.ResetsIn, hv],
          fun c' hc' => by first | (rw [hv] at hc'; cases hc') | cases hc'
        ⟩,
        by simp [Decl.ReusesDead, hv]
      ⟩

/-! ## The pass -/

mutual

private theorem Code.ImpureTypedInv.fapArity
    {st : ImpureStage} {s : CompilerM.State} {R : FVarId → Prop} {retTy : Expr}
    {rl? : Option ResultLayout}
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTypedInv st s.sigs R retTy rl? JK K E c → Code.FapArity s.impureSigs c
  | _, _, _, .let decl k, h => by
    refine ⟨⟨(fun d f args sig he hf hs => ?_), (fun _ _ _ _ he => by cases he)⟩,
      Code.ImpureTypedInv.fapArity h.2.2.2.2.2.2⟩
    cases he
    have hv := h.2.2.1
    rw [hf] at hv
    obtain ⟨-, -, -, -, ps, hps, hsz, -⟩ := hv
    simp only [Sigs.params, CompilerM.StateModel.sigs, hs, Option.map_some, Option.some.injEq] at hps
    subst hps
    omega
  | _, _, _, .letValues ps f args k _, h => by
    refine ⟨⟨(fun _ _ _ _ he => by cases he), (fun ps' f' args' sig he hs => ?_)⟩,
      Code.ImpureTypedInv.fapArity h.2.2.2.2.2.2⟩
    cases he
    obtain ⟨fps, hfps, hsz, -⟩ := h.2.2.2.2.2.1
    simp only [Sigs.params, CompilerM.StateModel.sigs, hs, Option.map_some, Option.some.injEq] at hfps
    subst hfps
    omega
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, h =>
    ⟨trivial, Code.ImpureTypedInv.fapArity h.2.2.2.1, Code.ImpureTypedInv.fapArity h.2.2.2.2⟩
  | _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, h => by
    obtain ⟨-, _, -, -, -, -, -, ha⟩ := h
    exact ⟨trivial, Alts.ImpureTypedInv.fapArity ha⟩
  | _, _, _, .sset .., h => ⟨trivial, Code.ImpureTypedInv.fapArity h.2.2.2.2.2.2.2.2⟩
  | _, _, _, .uset .., h => ⟨trivial, Code.ImpureTypedInv.fapArity h.2.2.2.2.2.2⟩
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

private theorem Alts.ImpureTypedInv.fapArity
    {st : ImpureStage} {s : CompilerM.State} {R : FVarId → Prop} {retTy : Expr}
    {rl? : Option ResultLayout}
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
        {alts : List (Alt .impure)},
      Alts.ImpureTypedInv st s.sigs R retTy rl? JK K E d rf alts
        → Alts.FapArity s.impureSigs alts
  | _, _, _, _, _, [], _ => trivial
  | _, _, _, _, _, .ctorAlt .. :: _, h =>
    ⟨Code.ImpureTypedInv.fapArity h.1, Alts.ImpureTypedInv.fapArity h.2⟩
  | _, _, _, _, _, .default _ :: _, h =>
    ⟨Code.ImpureTypedInv.fapArity h.1, Alts.ImpureTypedInv.fapArity h.2⟩
  | _, _, _, _, _, .alt .. :: _, h => h.elim

end

/-- Typed code calls functions with at most as many arguments as their signatures have. -/
theorem Decl.ImpureTypedInv.fapArity
    {st : ImpureStage} {s : CompilerM.State} {decl : Decl .impure}
    (h : Decl.ImpureTypedInv st s.sigs decl)
    : Decl.FapArity s.impureSigs decl := by
  refine Decl.all_iff.2 fun c hv => ?_
  unfold Decl.ImpureTypedInv at h
  rw [hv] at h
  exact Code.ImpureTypedInv.fapArity h.2

theorem pass_list_dead
    : ∀ ds : List (Decl .impure),
      (∀ d ∈ ds, Decl.WF d ∧ Decl.PreRC d)
        → (ds.map Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys)
        → ∀ post : List (Decl .impure) → CompilerM.Assn,
          ⦃fun c s =>
            (∀ d ∈ ds, DPreL d s ∧ Decl.FapArity s.impureSigs d)
              ∧ ∀ ds' s', AlphaEqv.ListRel DeclOut ds ds' → post ds' c s'⦄
          ds.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
          ⦃post; fun _ => True⦄
  | [], _, _, post => by
    rw [List.mapM_nil]
    vcgen
    rename_i _ h
    exact h [] _ trivial
  | d :: ds, hds, hdisj, post => by
    obtain ⟨hwf, hpre⟩ := hds d (by simp)
    rw [List.map_cons, List.pairwise_cons] at hdisj
    have hd := CompilerM.triple_conj (decl_lctx d hwf hpre) (decl_dead d hwf hpre)
    have hrest := pass_list_dead ds (fun d' hd' => hds d' (by simp [hd'])) hdisj.2
    rw [List.mapM_cons]
    vcgen
    · rename_i hp _; exact (hp d (by simp)).1
    · rename_i hp _; exact (hp d (by simp)).1
    · rename_i hp _; exact (hp d (by simp)).2
    · rename_i hp _ d' s₁ ho _ d₂ hd₂
      exact (hp d₂ (by simp [hd₂])).1.step ho fun x h' hx =>
        hdisj.1 _ (List.mem_map_of_mem hd₂) x h' hx
    · rename_i hp _ d' s₁ ho _ d₂ hd₂
      rw [ho.st.2.1]
      exact (hp d₂ (by simp [hd₂])).2
    · rename_i h d' s₁ _ hd' ds' s₂ hds'
      exact h _ _ ⟨hd', hds'⟩

theorem pass_array_dead
    (decls : Array (Decl .impure)) (hds : ∀ d ∈ decls, Decl.WF d ∧ Decl.PreRC d)
    (hdisj : (decls.toList.map Decl.vars).Pairwise (fun xs ys => ∀ x ∈ xs, x ∉ ys))
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      (∀ d ∈ decls, DPreL d s ∧ Decl.FapArity s.impureSigs d)
        ∧ ∀ ds' s', AlphaEqv.ListRel DeclOut decls.toList ds'.toList → post ds' c s'⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.insertResetReuse decl)
      ⦃post; fun _ => True⦄ := by
  have :=
    pass_list_dead decls.toList
      (fun d hd => hds d (Array.mem_toList_iff.1 hd))
      hdisj
      (fun ds => post ds.toArray)
  rw [Array.mapM_eq_mapM_toList]
  vcgen
  all_goals
    first
    | (rename_i hp _ d hd; exact (hp d (Array.mem_toList_iff.1 hd)).1)
    | (rename_i hp _ d hd; exact (hp d (Array.mem_toList_iff.1 hd)).2)
    | (rename_i _ h ds' s' ho; exact h _ _ (by simpa using ho))

theorem ListRel.forall_right {α : Type} {R : α → α → Prop} {P : α → Prop} (hR : ∀ a b, R a b → P b)
    : ∀ {xs ys : List α}, AlphaEqv.ListRel R xs ys → ∀ y ∈ ys, P y
  | [], [], _, _, hy => by simp at hy
  | _ :: _, _ :: _, ⟨hr, hs⟩, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hR _ _ hr
    · exact ListRel.forall_right hR hs y hy
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    h.elim

/-- The facts that the passes before `explicitBoxing` maintain give the precondition `Pre`. -/
theorem ImpureOk.resetReusePre
    {st : ImpureStage} {decls : Array (Decl .impure)} {s : CompilerM.State} (hok : ImpureOk st decls s)
    : ∀ d ∈ decls, Pre d s :=
  hok.ngen

/--
After `insertResetReuse`, on input without resets satisfying the facts that the passes before
`explicitBoxing` maintain, every output declaration only resets dead variables, and the reset
targets avoid the constants of the corresponding input declaration.
-/
theorem ImpureOk.resetReuse_out
    {st : ImpureStage} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : AlphaEqv.ListRel DeclOut decls.toList decls'.toList := by
  have ht : ⦃fun _ s₀ => s₀ = s⦄
      insertResetReuse.run decls
      ⦃fun r _ _ => AlphaEqv.ListRel DeclOut decls.toList r.toList; fun _ => True⦄ := by
    unfold LCNF.insertResetReuse
    rw [Pass.mkPerDeclaration_run]
    refine ⟨fun c s₀ h₀ => ?_⟩
    subst h₀
    exact (pass_array_dead decls
        (fun d hd => ⟨hok.wf.decls d hd, hpre d hd⟩)
        hok.vars
        (fun r _ _ => AlphaEqv.ListRel DeclOut decls.toList r.toList)).le_wp c s₀ ⟨
      fun d hd => ⟨⟨hok.lctx d hd, hok.ngen d hd⟩, Decl.ImpureTypedInv.fapArity (hok.typed d hd)⟩,
      fun _ _ hd => hd
    ⟩
  have := CompilerM.triple_iff.1 ht ctx s rfl
  rw [h] at this
  exact this

/-- `insertResetReuse` keeps the signatures, the environment and the auxiliary declaration cache. -/
theorem ImpureOk.resetReuse_frame
    {st : ImpureStage} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : StoreEq s s' :=
  (resetReuse_run_lctx h hok.wf hpre hok.vars fun d hd => ⟨hok.lctx d hd, hok.ngen d hd⟩).st

/--
`ImpureOk.resetsDead` after `insertResetReuse`: on input without resets satisfying the facts that the
passes before `explicitBoxing` maintain, the output only resets dead variables.
-/
theorem ImpureOk.resetReuse_resetsDead
    {st : ImpureStage} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (hok : ImpureOk st decls s) (hpre : ∀ decl ∈ decls, Decl.PreRC decl)
    (h : insertResetReuse.run decls ctx s = .ok (decls', s'))
    : ∀ decl ∈ decls', Decl.ResetsDead decl := fun d hd =>
  ListRel.forall_right
    (fun _ _ h => h.1)
    (ImpureOk.resetReuse_out hok hpre h) d (Array.mem_toList_iff.2 hd)

end Lean.Compiler.LCNF.ResetReuseSpec
