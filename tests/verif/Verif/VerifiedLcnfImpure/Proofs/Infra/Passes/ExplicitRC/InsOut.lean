module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Jp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap

/-!
The syntactic facts about the output of `explicitRc` that `expandResetReuse` relies on, derived from
the inserted instructions (`Code.RcInsLive`) and the precondition `Code.RcPre` of the input:
positive `inc`s, `dec`s of count one, closedness, and the token discipline `Code.TokOk`.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ERSpec

/-! ## Counts and scope -/

mutual

theorem Code.RcInsLive.incsPos
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure}
    : Code.RcInsLive JL B c c' → Code.IncsPos c'
  | .inc hn _ h => ⟨hn, Code.RcInsLive.incsPos h⟩
  | .dec _ _ h | .let_ _ h | .letValues h | .uset h | .sset h => (Code.RcInsLive.incsPos h :)
  | .jp _ hb hk => ⟨Code.RcInsLive.incsPos hb, Code.RcInsLive.incsPos hk⟩
  | .cases h => Alts.RcInsLive.incsPos h
  | .jmp | .ret | .returnValues | .unreach => trivial

theorem Alts.RcInsLive.incsPos
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    : Alts.RcInsLive JL B as as' → Alts.IncsPos as'
  | .nil => trivial
  | .ctor hk ha | .default hk ha => ⟨Code.RcInsLive.incsPos hk, Alts.RcInsLive.incsPos ha⟩

end

mutual

theorem Code.RcInsLive.decsOne
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure} (R : List FVarId)
    : Code.RcInsLive JL B c c' → Code.DecsOne R c'
  | .dec _ _ h => ⟨fun _ => rfl, Code.RcInsLive.decsOne R h⟩
  | .inc _ _ h | .let_ _ h | .letValues h | .uset h | .sset h => (Code.RcInsLive.decsOne R h :)
  | .jp _ hb hk => ⟨Code.RcInsLive.decsOne R hb, Code.RcInsLive.decsOne R hk⟩
  | .cases h => Alts.RcInsLive.decsOne R h
  | .jmp | .ret | .returnValues | .unreach => trivial

theorem Alts.RcInsLive.decsOne
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    (R : List FVarId)
    : Alts.RcInsLive JL B as as' → Alts.DecsOne R as'
  | .nil => trivial
  | .ctor hk ha | .default hk ha => ⟨Code.RcInsLive.decsOne R hk, Alts.RcInsLive.decsOne R ha⟩

end

mutual

theorem Code.RcInsLive.fv
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure}
    (h : Code.RcInsLive JL B c c') (hc : ∀ y, Code.fv c y → B y)
    : ∀ y, Code.fv c' y → B y :=
  match h with
  | .inc _ hx h | .dec hx _ h => fun y hy => hy.elim (fun he => he ▸ hx) (Code.RcInsLive.fv h hc y)
  | .let_ (x := x) hr h => fun y hy => by
    rcases hy with hy | ⟨hne, hy⟩
    · exact hc y (.inl ((hr.fv_iff y).1 hy))
    · refine (Code.RcInsLive.fv h (fun z hz => ?_) y hy).resolve_left hne
      by_cases hzx : z = x
      · exact .inl hzx
      · exact .inr (hc z (.inr ⟨hzx, hz⟩))
  | .letValues (ps := ps) h => fun y hy => by
    rcases hy with hy | ⟨hnp, hy⟩
    · exact hc y (.inl hy)
    · refine (Code.RcInsLive.fv h (fun z hz => ?_) y hy).resolve_left hnp
      by_cases hzp : z ∈ ps.toList.map (·.fvarId)
      · exact .inl hzp
      · exact .inr (hc z (.inr ⟨hzp, hz⟩))
  | .jp (ps := ps) hids hb hk => fun y hy => by
    rcases hy with ⟨hnp, hy⟩ | hy
    · rw [hids] at hnp
      refine (Code.RcInsLive.fv hb (fun z hz => ?_) y hy).resolve_left hnp
      by_cases hzp : z ∈ ps.toList.map (·.fvarId)
      · exact .inl hzp
      · exact .inr (hc z (.inl ⟨hzp, hz⟩))
    · exact Code.RcInsLive.fv hk (fun z hz => hc z (.inr hz)) y hy
  | .cases h => fun y hy => by
    rcases hy with rfl | hy
    · exact hc y (.inl rfl)
    · exact Alts.RcInsLive.fv h (fun z hz => hc z (.inr hz)) y hy
  | .jmp | .ret | .returnValues | .unreach =>
    hc
  | .uset h | .sset h => fun y hy => by
    rcases hy with rfl | rfl | hy
    · exact hc y (.inl rfl)
    · exact hc y (.inr (.inl rfl))
    · exact Code.RcInsLive.fv h (fun z hz => hc z (.inr (.inr hz))) y hy

theorem Alts.RcInsLive.fv
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    (h : Alts.RcInsLive JL B as as') (hc : ∀ y, Alts.fv as y → B y)
    : ∀ y, Alts.fv as' y → B y :=
  match h with
  | .nil => hc
  | .ctor hk ha | .default hk ha => fun y hy =>
    hy.elim (Code.RcInsLive.fv hk (fun z hz => hc z (.inl hz)) y)
      (Alts.RcInsLive.fv ha (fun z hz => hc z (.inr hz)) y)

end

mutual

theorem Code.RcInsLive.jfv
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure} {j : FVarId}
    : Code.RcInsLive JL B c c' → Code.jfv c' j → Code.jfv c j
  | .inc _ _ h, hj
  | .dec _ _ h, hj
  | .let_ _ h, hj
  | .letValues h, hj
  | .uset h, hj
  | .sset h, hj =>
    (Code.RcInsLive.jfv h hj :)
  | .jp _ hb hk, hj =>
    hj.imp (Code.RcInsLive.jfv hb) fun ⟨hne, hj⟩ => ⟨hne, Code.RcInsLive.jfv hk hj⟩
  | .cases h, hj =>
    Alts.RcInsLive.jfv h hj
  | .jmp, hj
  | .ret, hj
  | .returnValues, hj
  | .unreach, hj =>
    hj

theorem Alts.RcInsLive.jfv
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)} {j : FVarId}
    : Alts.RcInsLive JL B as as' → Alts.jfv as' j → Alts.jfv as j
  | .nil, hj => hj
  | .ctor hk ha, hj
  | .default hk ha, hj =>
    hj.imp (Code.RcInsLive.jfv hk) (Alts.RcInsLive.jfv ha)

end

mutual

theorem Code.RcInsLive.lj
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure} {j : FVarId}
    : Code.RcInsLive JL B c c' → Code.LJ c' j → Code.LJ c j
  | .inc _ _ h, hj
  | .dec _ _ h, hj
  | .let_ _ h, hj
  | .letValues h, hj
  | .uset h, hj
  | .sset h, hj =>
    (Code.RcInsLive.lj h hj :)
  | .jp _ hb hk, hj =>
    hj.imp
      (fun ⟨h1, h2⟩ => ⟨Code.RcInsLive.lj hk h1, Code.RcInsLive.lj hb h2⟩)
      fun ⟨hne, hj⟩ => ⟨hne, Code.RcInsLive.lj hk hj⟩
  | .cases h, hj =>
    Alts.RcInsLive.lj h hj
  | .jmp, hj
  | .ret, hj
  | .returnValues, hj
  | .unreach, hj =>
    hj

theorem Alts.RcInsLive.lj
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)} {j : FVarId}
    : Alts.RcInsLive JL B as as' → Alts.LJ as' j → Alts.LJ as j
  | .nil, hj => hj
  | .ctor hk ha, hj
  | .default hk ha, hj =>
    hj.imp (Code.RcInsLive.lj hk) (Alts.RcInsLive.lj ha)

end

/-! ## The token discipline -/

variable {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

/-- A variable in scope that is live in a join point that `k` jumps to is live in `k`. -/
theorem Code.liveIn_of_lj
    : ∀ {k : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {j y : FVarId},
      Code.RcPre S R retTy rl? JK K E k → (K y).isSome → Code.LJ k j → JK.live j y
        → Code.LiveIn JK.live k y
  | .let ⟨x, _, _, _⟩ k, JK, K, E, j, y, hpre, hy, hl, hjy => by
    have hne : y ≠ x := fun he => by rw [he, hpre.1] at hy; cases hy
    exact .inr ⟨hne, Code.liveIn_of_lj hpre.2.2.2.2 (KCtx.bind_isSome hy) hl hjy⟩
  | .letValues ps _ _ k _, JK, K, E, j, y, hpre, hy, hl, hjy => by
    have hyp : y ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      rw [(hpre.1 p hp).1] at hy
      cases hy
    exact .inr ⟨hyp, Code.liveIn_of_lj hpre.2.2.2.2.2.2 (KCtx.bindParams_isSome hy) hl hjy⟩
  | .jp ⟨j₂, _, ps, _, b⟩ k, JK, K, E, j, y, hpre, hy, hl, hjy => by
    obtain ⟨-, hfr, -, -, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j₂ (jpPre JK ps b)) K (fun _ => False) k := hpk
    have hyp : y ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      rw [hfr p hp] at hy
      cases hy
    show Code.LiveIn (jpLive JK.live j₂ ps b) k y
    rw [← jpPre_live]
    rcases hl with ⟨hl₀, hlb⟩ | ⟨hne, hlk⟩
    · refine Code.liveIn_of_lj hpk' hy hl₀ ?_
      rw [jpPre_live]
      simp only [jpLive, ite_true]
      exact ⟨Code.liveIn_of_lj hpb (KCtx.bindParams_isSome hy) hlb hjy, hyp⟩
    · refine Code.liveIn_of_lj hpk' hy hlk ?_
      rw [jpPre_live]
      simp only [jpLive, hne, ite_false]
      exact hjy
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, K, E, j, y, hpre, hy, hl, hjy => by
    obtain ⟨-, i, hd, -, -, halts, -⟩ := hpre
    refine .inr (Alts.liveIn_iff.2 ?_)
    obtain ⟨a, ha, hl⟩ : ∃ a ∈ alts, Code.LJ a.getCode j := by
      rcases Alts.lj_mem hl with ⟨_, _, _, hm, hl⟩ | ⟨_, hm, hl⟩ <;> exact ⟨_, hm, hl⟩
    have hap := alts_rcPre_mem halts a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
        (Array.mem_toList_iff.1 ha)
    match a, ha, hap, hlt, hl with
    | .ctorAlt info k h, ha, hap, hlt, hl =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      exact ⟨_, ha, Code.liveIn_of_lj hap (KCtx.refine_isSome hy) hl hjy⟩
    | .default k, ha, hap, hlt, hl =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      exact ⟨_, ha, Code.liveIn_of_lj hap hy hl hjy⟩
  | .jmp _ _, _, _, _, _, _, _, _, hl, hjy =>
    .inl (hl ▸ hjy)
  | .uset _ _ _ k _, _, _, _, _, _, hpre, hy, hl, hjy =>
    .inr (Code.liveIn_of_lj hpre.2.2.2.2 hy hl hjy)
  | .sset _ _ _ _ _ k _, _, _, _, _, _, hpre, hy, hl, hjy =>
    .inr (Code.liveIn_of_lj hpre.2.2.2.2.2 hy hl hjy)
  | .return _, _, _, _, _, _, _, _, hl, _
  | .returnValues .., _, _, _, _, _, _, _, hl, _
  | .unreach _, _, _, _, _, _, _, _, hl, _ =>
    hl.elim
  | .oset .., _, _, _, _, _, hpre, _, _, _
  | .setTag .., _, _, _, _, _, hpre, _, _, _
  | .inc .., _, _, _, _, _, hpre, _, _, _
  | .dec .., _, _, _, _, _, hpre, _, _, _
  | .del .., _, _, _, _, _, hpre, _, _, _
  | .fun .., _, _, _, _, _, hpre, _, _, _ =>
    hpre.elim
termination_by k => sizeOf k
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

/-- RcPre-typed `let`s read no tokens. -/
theorem LetValue.RcPre.rd_nt
    {K : KCtx} {ty : Expr} {v : LetValue .impure} (hv : LetValue.RcPre S K ty v)
    {y : FVarId} (hy : ERSpec.LetValue.rd v y)
    : ∃ i, K y = some i ∧ i.kind ≠ .token := by
  have argT
      : ∀ {args : Array (Arg .impure)},
        (∀ a ∈ args.toList, K.toRc.ArgLive a) → Arg.fvar y ∈ args
          → ∃ i, K y = some i ∧ i.kind ≠ .token := fun hl hy =>
    toRc_live (hl _ (Array.mem_toList_iff.2 hy))
  have refT : K.IsRef y ∨ K.NonPtr y → ∃ i, K y = some i ∧ i.kind ≠ .token := by
    rintro (⟨i, hi, hk⟩ | ⟨i, hi, hk, -⟩)
    · exact ⟨i, hi, by rcases hk with hk | hk <;> rw [hk] <;> simp⟩
    · exact ⟨i, hi, by rw [hk]; simp⟩
  cases v with
  | lit | erased => cases hy
  | ctor _ _ _ => exact argT (fun a ha => (hv.2.1 a ha).2) hy
  | pap _ _ _ => exact argT (fun a ha => (hv.2.2 a ha).2) hy
  | oproj _ _ _ | uproj _ _ _ | sproj _ _ _ _ => cases hy; exact refT hv.2
  | unbox _ _ => cases hy; exact toRc_live hv.2.1
  | box _ _ _ => cases hy; obtain ⟨i, hi, hk, -⟩ := hv.2.2; exact ⟨i, hi, hk⟩
  | reset _ _ _ =>
    cases hy
    rcases hv.2 with ⟨i, hi, hk, -⟩ | h
    · exact ⟨i, hi, by rw [hk]; simp⟩
    · exact refT (.inr h)
  | fap f as _ =>
    obtain ⟨-, -, -, -, -, -, hps⟩ := hv
    have hne : as ≠ #[] := by rintro rfl; simp [ERSpec.LetValue.rd, LetValue.fv] at hy
    obtain ⟨-, -, -, -, hl⟩ := hps hne
    exact argT hl hy
  | fvar f as =>
    rcases hy with rfl | hy
    · exact toRc_live hv.2.2.1
    · exact argT (fun a ha => (hv.2.2.2 a ha).2) hy
  | reuse w _ _ as _ => exact argT (fun a ha => (hv.2.2.2.2.2 a ha).2) hy
  | isShared | proj | const => exact hv.elim

theorem RenameOk.rd_iff {v v' : LetValue .impure} (h : RenameOk v v') (y : FVarId)
    : ERSpec.LetValue.rd v' y ↔ ERSpec.LetValue.rd v y := by
  rcases h with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> exact Iff.rfl

theorem RenameOk.tokArg_iff {v v' : LetValue .impure} (h : RenameOk v v') (Kl : List FVarId)
    : tokArg Kl v' ↔ tokArg Kl v := by
  rcases h with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> exact Iff.rfl

theorem RenameOk.nextK_eq
    {v v' : LetValue .impure} (h : RenameOk v v') (x : FVarId) (Kl : List FVarId)
    : nextK x v' Kl = nextK x v Kl := by
  rcases h with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl

theorem KCtx.bind_token
    {K : KCtx} {x : FVarId} {ty : Expr} {kd : RcKind} {c : Option CtorInfo} {u : Prop} {y : FVarId}
    {i : KInfo} (h : K.bind x ty kd c u y = some i) (ht : i.kind = .token)
    : (y = x ∧ kd = .token) ∨ (y ≠ x ∧ K y = some i) := by
  by_cases hyx : y = x
  · subst hyx
    rw [KCtx.bind_self] at h
    cases h
    refine .inl ⟨rfl, ?_⟩
    simp only at ht
    split at ht
    · exact ht
    · cases ht
  · rw [KCtx.bind_ne _ _ _ _ _ hyx] at h; exact .inr ⟨hyx, h⟩

theorem KCtx.bindParams_token
    : ∀ {ps : List (Param .impure)} {K : KCtx} {y : FVarId} {i : KInfo},
      K.bindParams ps y = some i → i.kind = .token → y ∉ ps.map (·.fvarId) ∧ K y = some i
  | [], _, _, _, h, _ => ⟨by simp, h⟩
  | p :: ps, K, y, i, h, ht => by
    obtain ⟨hn, h'⟩ := KCtx.bindParams_token (ps := ps) h ht
    rcases KCtx.bind_token h' ht with ⟨-, hk⟩ | ⟨hne, h''⟩
    · cases hk
    · exact ⟨by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hne, hn⟩, h''⟩

theorem KCtx.refine_token
    {K : KCtx} {d : FVarId} {info : CtorInfo} {y : FVarId} {i : KInfo}
    (hd : ∀ i₀, K d = some i₀ → i₀.kind ≠ .token) (h : K.refine d info y = some i)
    (ht : i.kind = .token)
    : K y = some i := by
  by_cases hyd : y = d
  · subst hyd
    unfold KCtx.refine at h
    cases hk : K y with
    | none => simp [hk] at h
    | some i₀ =>
      simp only [hk] at h
      cases hki : i₀.kind <;> simp only [hki, KCtx.set, ite_true, Option.some.injEq] at h
      all_goals first | exact h | (subst h; split at ht <;> simp_all) | simp_all
  · rwa [KCtx.refine_ne _ hyd] at h

theorem LetValue.rcKind_eq_token {v : LetValue .impure} (h : LetValue.rcKind v = .token)
    : ∃ n z h, v = .reset n z h := by
  unfold LetValue.rcKind at h; split at h <;> simp_all

mutual

/-- The output of `explicitRc` satisfies the token discipline of `expandResetReuse`. -/
theorem Code.RcInsLive.tokOk
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure}
    (h : Code.RcInsLive JL B c c')
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {Rs OP Kl : List FVarId} (hJL : JK.live = JL)
    (hpre : Code.RcPre S R retTy rl? JK K E c) (hR : ∀ y ∈ Rs, ∀ i, K y = some i → i.kind = .token)
    (hnr : ∀ y ∈ Rs, y ∉ Code.nonResetBinders c) (hO : ∀ y ∈ OP, ¬ E y)
    (hno : ∀ y ∈ OP, y ∉ Code.nonOprojBinders c)
    (hK : ∀ y i, K y = some i → i.kind = .token → Code.LiveIn JL c y → y ∈ Kl)
    : Code.TokOk Rs OP Kl c' :=
  match h with
  | .inc _ _ h => (Code.RcInsLive.tokOk h hJL hpre hR hnr hO hno hK :)
  | .dec (x := x) _ hd h =>
    Code.RcInsLive.tokOk h hJL hpre hR hnr hO hno fun y i hy ht hl =>
      List.mem_filter.2 ⟨hK y i hy ht hl, by simp only [bne_iff_ne, ne_eq]; rintro rfl; exact hd hl⟩
  | .let_ (x := x) (ty := ty) (v := v) (k := k) hr h => by
    subst hJL
    obtain ⟨hx, hv, -, hreuse, hk⟩ := hpre
    refine ⟨fun y hy hm => ?_, ?_, ?_⟩
    · obtain ⟨i, hi, hnt⟩ := LetValue.RcPre.rd_nt hv ((hr.rd_iff y).1 hy)
      exact hnt (hR y hm i hi)
    · rw [hr.tokArg_iff]
      cases v with
      | reuse w _ _ _ _ =>
        obtain ⟨i, hi, hk⟩ := hv.2.1
        exact hK w i hi hk (.inl (.inl rfl))
      | _ => trivial
    · rw [hr.nextK_eq]
      refine Code.RcInsLive.tokOk h rfl hk
        (fun y hy i hi => ?_)
        (fun y hy hk => hnr y hy (by simp [Code.nonResetBinders, hk]))
        (fun y hy he => ?_)
        (fun y hy hk => hno y hy (by simp [Code.nonOprojBinders, hk]))
        (fun y i hi ht hl => ?_)
      · by_cases hyx : y = x
        · subst hyx
          have hrs : ∃ n z h, v = .reset n z h := by
            have := hnr y hy; revert this; cases v <;> simp [Code.nonResetBinders]
          obtain ⟨n, z, h, rfl⟩ := hrs
          rw [KCtx.bind_self] at hi
          cases hi
          have hty : ty = ImpureType.tobject := hv.1
          simp only [LetValue.rcKind, hty]
          rfl
        · rw [KCtx.bind_ne _ _ _ _ _ hyx] at hi; exact hR y hy i hi
      · rcases he with ⟨-, he, -⟩ | ⟨rfl, hc⟩
        · exact hO y hy he
        · have := hno y hy
          revert this
          rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> simp [Code.nonOprojBinders]
      · rcases KCtx.bind_token hi ht with ⟨rfl, hkd⟩ | ⟨hne, hi'⟩
        · obtain ⟨n, z, h, rfl⟩ := LetValue.rcKind_eq_token hkd
          exact List.mem_cons_self
        · have hm := hK y i hi' ht (.inr ⟨hne, hl⟩)
          cases v with
          | reuse w _ _ _ _ =>
            refine List.mem_filter.2 ⟨hm, ?_⟩
            simp only [bne_iff_ne, ne_eq]
            rintro rfl
            exact hreuse _ _ _ _ _ rfl hl
          | reset => exact List.mem_cons_of_mem _ hm
          | _ => exact hm
  | .letValues (ps := ps) h => by
    subst hJL
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, hlive⟩, hk⟩ := hpre
    refine ⟨fun y hy hm => ?_, ?_⟩
    · obtain ⟨i, hi, hnt⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hy))
      exact hnt (hR y hm i hi)
    · refine Code.RcInsLive.tokOk h rfl hk
        (fun y hy i hi => ?_)
        (fun y hy hk => hnr y hy (by simp [Code.nonResetBinders, hk]))
        (fun _ _ h => h)
        (fun y hy hk => hno y hy (by simp [Code.nonOprojBinders, hk]))
        (fun y i hi ht hl => ?_)
      · have hyp : y ∉ ps.toList.map (·.fvarId) := fun hp =>
          hnr y hy (by simp only [Code.nonResetBinders]; simp_all)
        rw [KCtx.bindParams_not_mem hyp] at hi
        exact hR y hy i hi
      · obtain ⟨hyp, hi'⟩ := KCtx.bindParams_token hi ht
        exact hK y i hi' ht (.inr ⟨hyp, hl⟩)
  | .jp (j := j) (ps := ps) (b := b) (k := k) _ hb hkk => by
    subst hJL
    obtain ⟨-, -, -, -, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    refine ⟨fun hl => ?_, ?_⟩
    · refine Code.RcInsLive.tokOk hb rfl hpb
        (fun y hy i hi => ?_)
        (fun y hy hb => hnr y hy (by simp [Code.nonResetBinders, hb]))
        (fun _ _ h => h)
        (fun y hy hb => hno y hy (by simp [Code.nonOprojBinders, hb]))
        (fun y i hi ht hly => ?_)
      · have hyp : y ∉ ps.toList.map (·.fvarId) := fun hp =>
          hnr y hy (by simp only [Code.nonResetBinders]; simp_all)
        rw [KCtx.bindParams_not_mem hyp] at hi
        exact hR y hy i hi
      · obtain ⟨hyp, hi'⟩ := KCtx.bindParams_token hi ht
        refine hK y i hi' ht ?_
        show Code.LiveIn (jpLive JK.live j ps b) _ y
        rw [← jpPre_live]
        exact Code.liveIn_of_lj hpk' (by simp [hi']) (hkk.lj hl)
          ⟨jpPre JK ps b, by simp [JPreCtx.set], hly, hyp⟩
    · exact Code.RcInsLive.tokOk hkk (jpPre_live JK j ps b) hpk' hR
        (fun y hy hk => hnr y hy (by simp [Code.nonResetBinders, hk]))
        (fun _ _ h => h)
        (fun y hy hk => hno y hy (by simp [Code.nonOprojBinders, hk]))
        hK
  | .cases h => by
    subst hJL
    obtain ⟨-, i, hd, hnt, -, halts, -⟩ := hpre
    exact ⟨
      fun hm => hnt (hR _ hm i hd),
      Alts.RcInsLive.tokOk h rfl halts hd hnt hR hnr hO hno fun y i hi ht hl =>
        hK y i hi ht (.inr hl)
    ⟩
  | .jmp => by
    obtain ⟨-, -, -, -, hl, -⟩ := hpre
    intro y hy hm
    obtain ⟨i, hi, hnt⟩ := toRc_live (hl _ (Array.mem_toList_iff.2 hy))
    exact hnt (hR y hm i hi)
  | .ret => by
    obtain ⟨i, hi, hnt, -⟩ := hpre
    exact fun hm => hnt (hR _ hm i hi)
  | .returnValues => by
    obtain ⟨rl, objs, t, -, -, has, -, hobjs, it, hit, hkt, -⟩ := hpre
    intro y hy hm
    have hmem : Arg.fvar y ∈ objs ++ [.fvar t] := has ▸ Array.mem_toList_iff.2 hy
    rcases List.mem_append.1 hmem with ho | ht
    · obtain ⟨i, hi, hnt⟩ := toRc_live (hobjs _ ho).2
      exact hnt (hR y hm i hi)
    · simp only [List.mem_singleton, Arg.fvar.injEq] at ht
      subst ht
      exact hkt (hR y hm it hit)
  | .unreach =>
    trivial
  | .uset h => by
    obtain ⟨hE, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, -⟩, -, hk⟩ := hpre
    exact ⟨
      fun hm => (by have := hR _ hm ix hix; rw [hkx] at this; cases this),
      fun hm => hky (hR _ hm iy hiy),
      fun hm => hO _ hm hE,
      Code.RcInsLive.tokOk h hJL hk hR hnr hO hno fun y i hi ht hl => hK y i hi ht (.inr hl)
    ⟩
  | .sset h => by
    obtain ⟨hE, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, -⟩, -, -, hk⟩ := hpre
    exact ⟨
      fun hm => (by have := hR _ hm ix hix; rw [hkx] at this; cases this),
      fun hm => hky (hR _ hm iy hiy),
      fun hm => hO _ hm hE,
      Code.RcInsLive.tokOk h hJL hk hR hnr hO hno fun y i hi ht hl => hK y i hi ht (.inr hl)
    ⟩

theorem Alts.RcInsLive.tokOk
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    (h : Alts.RcInsLive JL B as as')
    {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {Rs OP Kl : List FVarId} {d : FVarId} {i : KInfo}
    (hJL : JK.live = JL) (hpre : Alts.RcPre S R retTy rl? JK K E d i as) (hd : K d = some i)
    (hnt : i.kind ≠ .token) (hR : ∀ y ∈ Rs, ∀ i, K y = some i → i.kind = .token)
    (hnr : ∀ y ∈ Rs, y ∉ Alts.nonResetBinders as) (hO : ∀ y ∈ OP, ¬ E y)
    (hno : ∀ y ∈ OP, y ∉ Alts.nonOprojBinders as)
    (hK : ∀ y i, K y = some i → i.kind = .token → Alts.LiveIn JL as y → y ∈ Kl)
    : Alts.TokOk Rs OP Kl as' :=
  match h with
  | .nil => trivial
  | .ctor (info := info) hk ha => by
    simp only [Alts.nonResetBinders, Alts.nonOprojBinders, List.mem_append, not_or] at hnr hno
    have hnd : ∀ i₀, K d = some i₀ → i₀.kind ≠ .token := fun i₀ h₀ => by
      rw [hd] at h₀; cases h₀; exact hnt
    refine ⟨
      Code.RcInsLive.tokOk hk hJL hpre.1
        (fun y hy i' hi' => ?_)
        (fun y hy => (hnr y hy).1)
        hO
        (fun y hy => (hno y hy).1)
        (fun y i' hi' ht hl => hK y i' (KCtx.refine_token hnd hi' ht) ht (.inl hl)),
      Alts.RcInsLive.tokOk ha hJL hpre.2 hd hnt hR
        (fun y hy => (hnr y hy).2)
        hO
        (fun y hy => (hno y hy).2)
        fun y i' hi' ht hl => hK y i' hi' ht (.inr hl)
    ⟩
    have hyd : y ≠ d := by rintro rfl; exact hnt (hR _ hy i hd)
    rw [KCtx.refine_ne _ hyd] at hi'
    exact hR y hy i' hi'
  | .default hk ha => by
    simp only [Alts.nonResetBinders, Alts.nonOprojBinders, List.mem_append, not_or] at hnr hno
    exact ⟨
      Code.RcInsLive.tokOk hk hJL hpre.1 hR
        (fun y hy => (hnr y hy).1)
        hO
        (fun y hy => (hno y hy).1)
        (fun y i' hi' ht hl => hK y i' hi' ht (.inl hl)),
      Alts.RcInsLive.tokOk ha hJL hpre.2 hd hnt hR
        (fun y hy => (hnr y hy).2)
        hO
        (fun y hy => (hno y hy).2)
        fun y i' hi' ht hl => hK y i' hi' ht (.inr hl)
    ⟩

end

mutual

theorem Code.RcInsLive.resetVars
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure}
    : Code.RcInsLive JL B c c' → Code.resetVars c' = Code.resetVars c
  | .inc _ _ h | .dec _ _ h | .letValues h | .uset h | .sset h => (Code.RcInsLive.resetVars h :)
  | .let_ hr h => by
    simp only [Code.resetVars, Code.RcInsLive.resetVars h]
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl
  | .jp _ hb hk => by
    simp only [Code.resetVars, Code.RcInsLive.resetVars hb, Code.RcInsLive.resetVars hk]
  | .cases h => (Alts.RcInsLive.resetVars h :)
  | .jmp | .ret | .returnValues | .unreach => rfl

theorem Alts.RcInsLive.resetVars
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    : Alts.RcInsLive JL B as as' → Alts.resetVars as' = Alts.resetVars as
  | .nil => rfl
  | .ctor hk ha | .default hk ha => by
    simp only [Alts.resetVars, Code.RcInsLive.resetVars hk, Alts.RcInsLive.resetVars ha]

end

mutual

theorem Code.RcInsLive.oprojVars
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {c c' : Code .impure}
    : Code.RcInsLive JL B c c' → Code.oprojVars c' = Code.oprojVars c
  | .inc _ _ h | .dec _ _ h | .letValues h | .uset h | .sset h => (Code.RcInsLive.oprojVars h :)
  | .let_ hr h => by
    simp only [Code.oprojVars, Code.RcInsLive.oprojVars h]
    rcases hr with rfl | ⟨_, _, _, _, _, _, rfl, rfl⟩ <;> rfl
  | .jp _ hb hk => by
    simp only [Code.oprojVars, Code.RcInsLive.oprojVars hb, Code.RcInsLive.oprojVars hk]
  | .cases h => (Alts.RcInsLive.oprojVars h :)
  | .jmp | .ret | .returnValues | .unreach => rfl

theorem Alts.RcInsLive.oprojVars
    {JL : FVarId → FVarId → Prop} {B : FVarId → Prop} {as as' : List (Alt .impure)}
    : Alts.RcInsLive JL B as as' → Alts.oprojVars as' = Alts.oprojVars as
  | .nil => rfl
  | .ctor hk ha | .default hk ha => by
    simp only [Alts.oprojVars, Code.RcInsLive.oprojVars hk, Alts.RcInsLive.oprojVars ha]

end

/-! ## Declarations -/

/--
The facts about the output of `explicitRc` on `decl` that `Decls.WF` and `expandResetReuse` need:
it is closed, every `inc` has a positive count, every `dec` of a token has count one, and the
tokens and projections are used as `Code.TokOk` requires.
-/
theorem declF_out
    (sp : Name → Array (Param .impure)) (jpp : FVarId → Array (Param .impure))
    {decl : Decl .impure}
    (hpre : Decl.RcPre S decl) (hu : Decl.UniqueBinders decl) (hcl : Decl.Closed decl)
    : Decl.Closed (declF sp jpp decl) ∧ Decl.IncsPos (declF sp jpp decl)
      ∧ Decl.ResetDecsOne (declF sp jpp decl) ∧ Decl.TokOk (declF sp jpp decl) := by
  cases hv : decl.value with
  | extern e =>
    simp [declF, hv, DeclValue.mapCode, Decl.Closed, Decl.IncsPos, Decl.ResetDecsOne, Decl.TokOk]
  | code c =>
    unfold Decl.RcPre at hpre
    unfold Decl.UniqueBinders at hu
    unfold Decl.Closed at hcl
    rw [hv] at hpre hu hcl
    have hnd := (List.nodup_append.1 hu).1
    have hJ := JLOf.paramsCtx_empty (collectResetTargets c) decl.params
    have hJK
        : ∀ j y,
          JPreCtx.live (fun _ => none) j y
            → (KCtx.bindParams
              (fun _ => none)
              decl.params.toList y).isSome := fun j y ⟨_, h, _⟩ => by
      cases h
    have hB
        : ∀ y,
          (KCtx.bindParams (fun _ => none) decl.params.toList y).isSome
            → y ∈ Decl.paramIds decl := fun y hy =>
      (bindParams_scope (B := fun _ => False) (fun y h => by simp at h) y hy).resolve_right id
    have hins :=
      ins_deadSteps (codeF_rcInsLive sp jpp c _ hpre hJ hJK hB)
        (paramsCtx { resetTargets := collectResetTargets c } decl.params) decl.params.toList
        (codeF_live sp jpp c _ hpre hJ)
        (fun p hp => List.mem_map_of_mem hp)
        hnd
    rw [← addDecForDeadParamsF_eq] at hins
    simp only [declF, hv, DeclValue.mapCode, Decl.Closed, Decl.IncsPos, Decl.ResetDecsOne,
      Decl.TokOk]
    refine ⟨⟨hins.fv hcl.1, fun x hx => hcl.2 x (hins.jfv hx)⟩, hins.incsPos, hins.decsOne _, ?_⟩
    rw [hins.resetVars, hins.oprojVars]
    have hbin : ∀ y, y ∈ Code.binders c → y ∉ Decl.paramIds decl := fun y hy hp =>
      (List.nodup_append.1 hu).2.2 y hp y hy rfl
    have hnb := (List.nodup_append.1 hu).2.1
    refine hins.tokOk rfl hpre
      (fun y hy i hi => ?_)
      (fun y hy hn => ?_)
      (fun _ _ h => h)
      (fun y hy hn => ?_)
      (fun y i hi ht _ => ?_)
    · have h1 := Code.count_resetVars c y
      have h2 := List.count_pos_iff.2 hy
      have h3 := List.nodup_iff_count.1 hnb y
      exact absurd (hB y (by simp [hi])) (hbin y (List.count_pos_iff.1 (by omega)))
    · have h1 := Code.count_resetVars c y
      have h2 := List.count_pos_iff.2 hy
      have h3 := List.nodup_iff_count.1 hnb y
      have := List.count_pos_iff.2 hn
      omega
    · have h1 := Code.count_oprojVars c y
      have h2 := List.count_pos_iff.2 hy
      have h3 := List.nodup_iff_count.1 hnb y
      have := List.count_pos_iff.2 hn
      omega
    · obtain ⟨-, h⟩ := KCtx.bindParams_token hi ht; cases h

end Lean.Compiler.LCNF.ExplicitRcModel
