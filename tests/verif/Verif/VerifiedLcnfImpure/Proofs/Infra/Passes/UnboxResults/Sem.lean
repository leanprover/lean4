module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.UnboxResults.Typed
public import Lean.Compiler.LCNF.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureRefines
import all Lean.Compiler.LCNF.Basic
import all Lean.Expr

/-!
Impure-level semantic refinement for `unboxResults`: from `Code.UR` / `Decl.UR` and
`Impure.Code.Wp`, proves `Impure.ModuleOk sig Δ d → Impure.ModuleOk sig Δ d'`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem Sem.Impure InternalizeSpec ImpureType

/-! ## Helper lemmas on `Val`, `ValEnv`, `Alts`, and `selectAlt` -/

theorem toUInt8_toBitVec (n : Nat) : n.toUInt8.toBitVec = BitVec.ofNat 8 n := by
  rfl

theorem bitVec8_toNat_of_le_maxCtorTag {n : Nat} (h : n ≤ Sem.maxCtorTag)
    : (BitVec.ofNat 8 n).toNat = n := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold Sem.maxCtorTag at h; omega)

theorem mkUnboxedRetCtor_eq {objs : List Val} {tag : Nat}
    (hlen : 0 < objs.length) (htag : tag ≤ Sem.maxCtorTag)
    : Val.mkUnboxedRetCtor (objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩])
        = some (.ctor ⟨tag, objs, [], .empty 0⟩) := by
  unfold Val.mkUnboxedRetCtor
  have h1 : 1 < (objs ++ [Val.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩]).length := by simp; omega
  rw [dite_eq_left h1]
  have hlast : (objs ++ [Val.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩]).getLast (by grind)
      = Val.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩ := by
    simp
  rw [hlast]
  dsimp only
  have hto : (BitVec.ofNat 8 tag).toNat = tag := bitVec8_toNat_of_le_maxCtorTag htag
  have hle : BitVec.ofNat 8 tag ≤ BitVec.ofNat 8 Sem.maxCtorTag := by
    rw [BitVec.le_def, hto, bitVec8_toNat_of_le_maxCtorTag (Nat.le_refl _)]
    exact htag
  have hdrop : (objs ++ [Val.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩]).dropLast = objs := by
    simp
  split
  · simp [Val.mkCtor, hdrop]
    exact ⟨fun _ => by change (BitVec.ofNat 8 tag).toNat ≤ Sem.maxCtorTag; rw [hto]; exact htag,
      by change (BitVec.ofNat 8 tag).toNat = tag; exact hto⟩
  · next hneg => exact absurd hle hneg

theorem val_hasTy_uint8 (bv : BitVec 8) : Val.HasTy ImpureType.uint8 (.scalar ⟨.uint8, bv⟩) := by
  simp only [Val.HasTy, ImpureType.uint8, ScalarTy.ofExpr?]
  exact ⟨bv, rfl⟩

theorem val_hasTy_mkConst_uint8 (bv : BitVec 8)
    : Val.HasTy (mkConst ``UInt8) (.scalar ⟨.uint8, bv⟩) := by
  simpa [mkConst, ImpureType.uint8] using val_hasTy_uint8 bv

private theorem val_hasTys_unboxed_aux {tag : Nat} : ∀ {n : Nat} {ps : List (Param .impure)} {objs : List Val},
    ps.map (·.type) = List.replicate n ImpureType.tobject ++ [ImpureType.uint8] →
    objs.length = n →
    Val.HasTys ps (objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩])
  | 0, ps, [], htys, _ => by
    cases ps with
    | nil => simp at htys
    | cons p ps' =>
      simp only [List.map_cons, List.replicate_zero, List.nil_append, List.cons.injEq,
        List.map_eq_nil_iff] at htys
      obtain ⟨hpt, rfl⟩ := htys
      exact ⟨hpt ▸ val_hasTy_uint8 _, trivial⟩
  | 0, _, _ :: _, _, hlen => by simp at hlen
  | _ + 1, _, [], _, hlen => by simp at hlen
  | n + 1, ps, v :: vs, htys, hlen => by
    cases ps with
    | nil => simp at htys
    | cons p ps' =>
      simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at htys
      obtain ⟨hpt, hrest⟩ := htys
      exact ⟨by rw [hpt]; trivial, val_hasTys_unboxed_aux hrest (by simpa using hlen)⟩

theorem val_hasTys_unboxed {ps : List (Param .impure)} {objs : List Val} {tag : Nat}
    {rl : ResultLayout}
    (htys : ps.map (·.type) = rl.types.toList)
    (hlen : objs.length = rl.numObjs)
    : Val.HasTys ps (objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 tag⟩]) :=
  val_hasTys_unboxed_aux (by simpa [ResultLayout.types] using htys) hlen

theorem ValEnv.bindAll_none {ρ : ValEnv} {ps : List (Param .impure)} {vs : List Val} {x : FVarId}
    (hx : x ∉ ps.map (·.fvarId)) : ρ.bindAll ps vs x = ρ x := by
  induction ps generalizing ρ vs with
  | nil => rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [ValEnv.bindAll, ih hx.2]
      simp [ValEnv.set, hx.1]

theorem ValEnv.bindAll_getElem {ρ : ValEnv} {ps : List (Param .impure)} {vs : List Val}
    (hnd : (ps.map (·.fvarId)).Nodup) (hlen : vs.length = ps.length)
    {i : Nat} (hi : i < ps.length)
    : ρ.bindAll ps vs (ps[i]'hi).fvarId = some (vs[i]'(by omega)) := by
  induction ps generalizing ρ vs i with
  | nil => simp at hi
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [ValEnv.bindAll, ValEnv.bindAll_none hnd.1]
        simp [ValEnv.set]
      | succ i =>
        exact ih hnd.2 (by simpa using hlen) (by simpa using hi)

theorem ValEnv.evalArgs_eq_of_eq {ρ ρ' : ValEnv} {args : Array (Arg .impure)} {σ : FVarId → FVarId}
    (h : ∀ x, Arg.fvar x ∈ args → ρ' (σ x) = ρ x)
    : ρ'.evalArgs (args.map (substArg σ)) = ρ.evalArgs args := by
  unfold ValEnv.evalArgs
  rw [Array.toList_map]
  have : ∀ l : List (Arg .impure), (∀ x, Arg.fvar x ∈ l → ρ' (σ x) = ρ x) →
      (l.map (substArg σ)).mapM ρ'.evalArg = l.mapM ρ.evalArg := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.mapM_cons]
      have ha : ρ'.evalArg (substArg σ a) = ρ.evalArg a := by
        cases a with
        | erased => rfl
        | type _ hh => nomatch hh
        | fvar x => exact hl x List.mem_cons_self
      rw [ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  exact this args.toList fun x hx => h x (Array.mem_def.2 hx)

theorem list_mapM_evalArg_eq {ρ : ValEnv}
    : ∀ {L : List (Param .impure)} {R : List Val}
      (hlen : L.length = R.length),
      (∀ (j : Nat) (hj : j < L.length), ρ.evalArg (L[j]'hj).toArg = some (R[j]'(by omega))) →
      (L.map Param.toArg).mapM ρ.evalArg = some R
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ | [], _ :: _, hlen, _ => by simp at hlen
  | p :: L, v :: R, hlen, hget => by
    simp only [List.map_cons, List.mapM_cons]
    have h0 := hget 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0]
    have hrest := list_mapM_evalArg_eq (L := L) (R := R) (by simpa using hlen)
      (fun j hj => by
        have h := hget (j + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ] using h)
    simp [hrest]

theorem findCtorAlt_zeroCtorSizes (tag : Nat)
    : ∀ alts : List (Alt .impure), findCtorAlt tag (zeroCtorSizes alts) = findCtorAlt tag alts
  | [] => rfl
  | .ctorAlt info k hh :: alts => by
    simp only [zeroCtorSizes, findCtorAlt]
    split
    · rfl
    · exact findCtorAlt_zeroCtorSizes tag alts
  | .default _ :: alts => findCtorAlt_zeroCtorSizes tag alts
  | .alt _ _ _ hh :: _ => nomatch hh

theorem findDefaultAlt_zeroCtorSizes
    : ∀ alts : List (Alt .impure), findDefaultAlt (zeroCtorSizes alts) = findDefaultAlt alts
  | [] => rfl
  | .ctorAlt _ _ _ :: alts => findDefaultAlt_zeroCtorSizes alts
  | .default _ :: _ => rfl
  | .alt _ _ _ hh :: _ => nomatch hh

theorem selectAlt_zeroCtorSizes (tag : Nat) (alts : List (Alt .impure))
    : selectAlt tag (zeroCtorSizes alts) = selectAlt tag alts := by
  simp [selectAlt, findCtorAlt_zeroCtorSizes, findDefaultAlt_zeroCtorSizes]

theorem shapeClaim_zeroCtorSizes {dv : Val} {tag : Nat}
    (hscalar : ∃ sv, dv = .scalar sv)
    : ∀ {alts : List (Alt .impure)},
      (∀ info k hh, Alt.ctorAlt info k hh ∈ alts → info.usize = 0 ∧ info.ssize = 0) →
      Alts.ShapeClaim dv tag (zeroCtorSizes alts)
  | [], _ => trivial
  | .ctorAlt info k hh :: rest, hok => by
    simp only [zeroCtorSizes, Alts.ShapeClaim]
    split
    · obtain ⟨sv, rfl⟩ := hscalar
      obtain ⟨hus, hss⟩ := hok info k hh List.mem_cons_self
      exact ⟨rfl, hus, hss⟩
    · exact shapeClaim_zeroCtorSizes hscalar (alts := rest) fun i k' hh' hm =>
        hok i k' hh' (List.mem_cons_of_mem _ hm)
  | .default _ :: rest, hok =>
    shapeClaim_zeroCtorSizes hscalar (alts := rest) fun i k' hh' hm =>
      hok i k' hh' (List.mem_cons_of_mem _ hm)
  | .alt _ _ _ hh :: _, _ => nomatch hh

theorem Alts.UR.shapeClaim_iff
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as') (dv : Val) (tag : Nat)
    : Alts.ShapeClaim dv tag as' ↔ Alts.ShapeClaim dv tag as := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => exact Iff.rfl
  | ctor _ _ _ iha =>
    simp only [Alts.ShapeClaim]
    split
    · exact Iff.rfl
    · exact iha
  | default _ _ _ iha => exact iha
  | _ => trivial

theorem Alts.UR.findCtorAlt_none
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as') (tag : Nat)
    (hnone : findCtorAlt tag as = none) : findCtorAlt tag as' = none := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => rfl
  | ctor _ _ _ iha =>
    simp only [findCtorAlt] at hnone ⊢
    split at hnone
    · cases hnone
    · next hne => simp only [hne, ↓reduceIte]; exact iha hnone
  | default _ _ _ iha => exact iha hnone
  | _ => trivial

theorem Alts.UR.info_mem_right
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as')
    {info : CtorInfo} {k' : Code .impure} {hh}
    (hm : Alt.ctorAlt info k' hh ∈ as')
    : ∃ k, Alt.ctorAlt info k hh ∈ as := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ _ _ _ _ _ => True) with
  | nil => cases hm
  | @ctor _ _ _ _ _ info₀ k₀ _ hh₀ _ _ _ _ _ iha =>
    rcases List.mem_cons.1 hm with heq | hrest
    · cases heq; exact ⟨k₀, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := iha hrest; exact ⟨k, List.mem_cons_of_mem _ hk⟩
  | default _ _ _ iha =>
    rcases List.mem_cons.1 hm with heq | hrest
    · cases heq
    · obtain ⟨k, hk⟩ := iha hrest; exact ⟨k, List.mem_cons_of_mem _ hk⟩
  | _ => trivial

/-! ## Environment relation `EnvRel` -/

/--
Runtime environment relation between `ρ` (original) and `ρ'` (transformed) at generator state `g`:
- Every unboxed call result `res r = some (rl, ps)` holds a constructor `c` matching `rl`, whose
  object fields live in `ρ' ps[i].fvarId` and whose `uint8` tag lives in `ρ' ps.back!.fvarId`,
  with all `ps` generated in `GenRange g₀ g`.
- Every non-unboxed variable `x` with `res x = none`:
  - if `σ x = x` and `¬ GenFrom g₀ x`, `ρ' x = ρ x`;
  - if `σ x ≠ x`, `σ x ∈ GenRange g₀ g` and `ρ' (σ x) = ρ x`.
-/
structure EnvRel (g₀ g : NameGenerator) (res : ResMap) (σ : FVarId → FVarId) (ρ ρ' : ValEnv) : Prop where
  resOk : ∀ r rl ps, res r = some (rl, ps) →
    ps.size = rl.numObjs + 1
    ∧ (∀ p ∈ ps.toList, GenRange g₀ g p.fvarId)
    ∧ ∃ c, ρ r = some (.ctor c)
      ∧ c.tag ≤ Sem.maxCtorTag ∧ c.objs ≠ [] ∧ c.objs.length = rl.numObjs
      ∧ c.usizes = [] ∧ c.scalars = .empty 0
      ∧ (∀ i, i < rl.numObjs → ∃ hp : i < ps.size, ∃ ho : i < c.objs.length,
          ρ' (ps[i]'hp).fvarId = some (c.objs[i]'ho))
      ∧ ρ' ps.back!.fvarId = some (.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩)
  varEq : ∀ x, res x = none → σ x = x → ¬ GenFrom g₀ x → ρ' x = ρ x
  varSub : ∀ x, res x = none → σ x ≠ x → GenRange g₀ g (σ x) ∧ ρ' (σ x) = ρ x

theorem EnvRel.mono {g₀ g₁ g₂ : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {ρ ρ' : ValEnv}
    (h : EnvRel g₀ g₁ res σ ρ ρ') (hle : g₁.idx ≤ g₂.idx) : EnvRel g₀ g₂ res σ ρ ρ' where
  resOk r rl ps hr := by
    obtain ⟨hsz, hgr, c, hc⟩ := h.resOk r rl ps hr
    exact ⟨hsz, fun p hp => (hgr p hp).le hle, c, hc⟩
  varEq := h.varEq
  varSub x hr hne := let ⟨hgr, heq⟩ := h.varSub x hr hne; ⟨hgr.le hle, heq⟩

theorem EnvRel.eval_var {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {ρ ρ' : ValEnv}
    (h : EnvRel g₀ g res σ ρ ρ') {x : FVarId} (hno : res x = none) (hng : ¬ GenFrom g₀ x)
    : ρ' (σ x) = ρ x := by
  by_cases hσ : σ x = x
  · rw [hσ]; exact h.varEq x hno hσ hng
  · exact (h.varSub x hno hσ).2

theorem EnvRel.evalArgs {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {ρ ρ' : ValEnv}
    (h : EnvRel g₀ g res σ ρ ρ') {args : Array (Arg .impure)}
    (hno : ∀ x, Arg.fvar x ∈ args → res x = none)
    (hng : ∀ x, Arg.fvar x ∈ args → ¬ GenFrom g₀ x)
    : ρ'.evalArgs (args.map (substArg σ)) = ρ.evalArgs args :=
  ValEnv.evalArgs_eq_of_eq fun x hx => h.eval_var (hno x hx) (hng x hx)

theorem EnvRel.set_both {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {ρ ρ' : ValEnv}
    (h : EnvRel g₀ g res σ ρ ρ') {x : FVarId}
    (hres : res x = none) (hσ : σ x = x) (hng : ¬ GenFrom g₀ x) (v : Val)
    : EnvRel g₀ g res σ (ρ.set x v) (ρ'.set x v) where
  resOk r rl ps hr := by
    have hne_r : r ≠ x := fun he => by rw [he, hres] at hr; cases hr
    obtain ⟨hsz, hgr, c, hρr, ht, hne_o, hlen, hus, hsc, hi, hback⟩ := h.resOk r rl ps hr
    refine ⟨hsz, hgr, c, by simp [ValEnv.set, hne_r, hρr], ht, hne_o, hlen, hus, hsc, fun i hilt => ?_, ?_⟩
    · obtain ⟨hp, ho, hpi⟩ := hi i hilt
      have hne_p : (ps[i]'hp).fvarId ≠ x := fun he =>
        hng (he ▸ (hgr _ (Array.getElem_mem_toList hp)).genFrom)
      exact ⟨hp, ho, by simp [ValEnv.set, hne_p, hpi]⟩
    · have hb_mem : ps.back! ∈ ps.toList := by
        simp [Array.back!, getElem!_pos ps (ps.size - 1) (by omega)]
      have hne_b : ps.back!.fvarId ≠ x := fun he => hng (he ▸ (hgr _ hb_mem).genFrom)
      simp [ValEnv.set, hne_b, hback]
  varEq y hry hσy hngy := by
    by_cases he : y = x
    · subst he; simp [ValEnv.set]
    · simp [ValEnv.set, he, h.varEq y hry hσy hngy]
  varSub y hry hσy := by
    obtain ⟨hgr, heq⟩ := h.varSub y hry hσy
    have hne_y : y ≠ x := fun he => hσy (he ▸ hσ)
    have hne_σy : σ y ≠ x := fun he => hng (he ▸ hgr.genFrom)
    exact ⟨hgr, by simp [ValEnv.set, hne_y, hne_σy, heq]⟩

theorem EnvRel.bindAll_both {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId} {ρ ρ' : ValEnv}
    (h : EnvRel g₀ g res σ ρ ρ')
    : ∀ {ps : List (Param .impure)} {vs : List Val},
      (∀ p ∈ ps, res p.fvarId = none) →
      (∀ p ∈ ps, σ p.fvarId = p.fvarId) →
      (∀ p ∈ ps, ¬ GenFrom g₀ p.fvarId) →
      EnvRel g₀ g res σ (ρ.bindAll ps vs) (ρ'.bindAll ps vs)
  | [], _, _, _, _ => h
  | _ :: _, [], _, _, _ => h
  | p :: _, v :: _, hres, hσ, hng =>
    (h.set_both (hres p List.mem_cons_self) (hσ p List.mem_cons_self) (hng p List.mem_cons_self) v).bindAll_both
      (fun q hq => hres q (List.mem_cons_of_mem _ hq))
      (fun q hq => hσ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hng q (List.mem_cons_of_mem _ hq))

theorem EnvRel.letValue_wp {g₀ g : NameGenerator} {res : ResMap} {σ : FVarId → FVarId}
    {sig : Sigs} {Δ : Env} {ρ ρ' : ValEnv} (h : EnvRel g₀ g res σ ρ ρ')
    {ty : Expr} {v : LetValue .impure} {t : Trace} {K : Impure.Post}
    (hno : ∀ x, LetValue.fv v x → res x = none)
    (hng : ∀ x, LetValue.fv v x → ¬ GenFrom g₀ x)
    (hwp : LetValue.wp sig Δ ρ ty v t K)
    : LetValue.wp sig Δ ρ' ty (substLetValue σ v) t K := by
  cases v with
  | lit _ | erased => exact hwp
  | fvar f as =>
    simp only [substLetValue, LetValue.wp] at hwp ⊢
    rw [h.eval_var (hno f (.inl rfl)) (hng f (.inl rfl)),
        h.evalArgs (fun x hx => hno x (.inr hx)) (fun x hx => hng x (.inr hx))]
    exact hwp
  | ctor info as hh =>
    simp only [substLetValue, LetValue.wp] at hwp ⊢
    rw [h.evalArgs (fun x hx => hno x hx) (fun x hx => hng x hx)]
    exact hwp
  | oproj i x hh | uproj i x hh | sproj i _ x hh | reset i x hh | box _ x hh | unbox x hh | isShared x hh =>
    simp only [substLetValue, LetValue.wp] at hwp ⊢
    rw [h.eval_var (hno x rfl) (hng x rfl)]
    exact hwp
  | fap f as hh | pap f as hh =>
    simp only [substLetValue, LetValue.wp] at hwp ⊢
    rw [h.evalArgs (fun x hx => hno x hx) (fun x hx => hng x hx)]
    exact hwp
  | reuse x info u as hh =>
    simp only [substLetValue, LetValue.wp] at hwp ⊢
    rw [h.eval_var (hno x (.inl rfl)) (hng x (.inl rfl)),
        h.evalArgs (fun y hy => hno y (.inr hy)) (fun y hy => hng y (.inr hy))]
    exact hwp
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh

private theorem wpJp_of_body_refines
    {sig : Sigs} {Δ : Env} {J : JEnv} {ρ ρ' : ValEnv} {Q : Impure.Post}
    {j : FVarId} {ps : Array (Param .impure)} {b b' : Code .impure}
    (hb : ∀ (J' : JEnv) (t' : Trace) (vs : List Val),
      Code.Wp sig Δ J' (ρ.bindAll ps.toList vs) t' Q b →
      Code.Wp sig Δ J' (ρ'.bindAll ps.toList vs) t' Q b')
    {t : Trace} {vs : List Val}
    (h : Code.WpJp sig Δ J ρ Q j ps b t vs)
    : Code.WpJp sig Δ J ρ' Q j ps b' t vs := by
  induction h using Code.WpJp.rec (motive_1 := fun _ _ _ _ _ _ => True) with
  | intro Jj' _ hlen hty hb_wp ih_rec _ =>
    exact Code.WpJp.intro Jj' (fun t' ws h => ih_rec t' ws h hb) hlen hty (hb _ _ _ hb_wp)
  | _ => trivial

/-! ## Main semantic refinement theorem -/

theorem Code.UR.wp
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g₀ g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c')
    {sig : Sigs} {Δ : Env} {Q : Impure.Post}
    (hpos : ∀ (f : Name) (rl : ResultLayout), rls[f]? = some rl → 0 < rl.numObjs)
    (hres_opt : ∀ rl, result? = some rl → ∃ (f : Name), rls[f]? = some rl)
    (hsigs_rl : ∀ f, Code.Refs c f → sig.resultLayout f = rls[f]?)
    (hle₀ : NGLe g₀ g)
    (hnd : (Code.binders c).Nodup)
    (hng_c : NGFresh g₀ (Code.binders c))
    (hng_fv : ∀ x, Code.fv c x → ¬ GenFrom g₀ x)
    (hσ_bind : ∀ x ∈ Code.binders c, σ x = x)
    (hres_bind : ∀ x ∈ Code.binders c, res x = none)
    (hres_rls : ∀ r rl ps, res r = some (rl, ps) → ∃ (f : Name), rls[f]? = some rl)
    (hctorOk : Code.AllH (Head.ResultLayoutsCtorOk rls) c)
    {o : Option FVarId}
    (hsf : Code.SetsFollow o c)
    (ho : ∀ r, o = some r → σ r = r ∧ res r = none ∧ ¬ GenFrom g₀ r)
    {J : JEnv} {ρ ρ' : ValEnv} {t : Trace}
    (hEnv : EnvRel g₀ g res σ ρ ρ')
    (hw : Code.Wp sig Δ J ρ t Q c)
    : Code.Wp sig Δ J ρ' t Q c' := by
  induction h using Code.UR.rec
      (motive_2 := fun res σ g g' as as' _ =>
        (∀ f, Alts.Refs as f → sig.resultLayout f = rls[f]?) →
        NGLe g₀ g →
        (Alts.binders as).Nodup →
        NGFresh g₀ (Alts.binders as) →
        (∀ x, Alts.fv as x → ¬ GenFrom g₀ x) →
        (∀ x ∈ Alts.binders as, σ x = x) →
        (∀ x ∈ Alts.binders as, res x = none) →
        (∀ r rl ps, res r = some (rl, ps) → ∃ (f : Name), rls[f]? = some rl) →
        Alts.AllH (Head.ResultLayoutsCtorOk rls) as →
        Alts.SetsFollow as →
        ∀ {J : JEnv} {ρ ρ' : ValEnv} {t : Trace},
          EnvRel g₀ g res σ ρ ρ' →
          (∀ tag k, findCtorAlt tag as = some k → Code.Wp sig Δ J ρ t Q k →
            ∃ k', findCtorAlt tag as' = some k' ∧ Code.Wp sig Δ J ρ' t Q k')
          ∧ (∀ k, findDefaultAlt as = some k → Code.Wp sig Δ J ρ t Q k →
            ∃ k', findDefaultAlt as' = some k' ∧ Code.Wp sig Δ J ρ' t Q k'))
      generalizing o J ρ ρ' t with
  | @ctorRet res σ g g' decl i args k layout tag hh hv hres_eq hret hctor htag_ty htag_val hfr hno =>
    let .let K hK _ hk := hw
    rw [hv] at hK
    simp only [LetValue.wp, Option.Holds, Option.bind_eq_bind, Option.pure_def] at hK
    cases hev : ρ.evalArgs args with
    | none => rw [hev] at hK; cases hK
    | some vs =>
      rw [hev, Option.bind_some] at hK
      cases hmk : Val.mkCtor i vs with
      | none => rw [hmk] at hK; cases hK
      | some r =>
        rw [hmk, Option.bind_some] at hK
        have hret_wp := hk t r hK
        rw [hret] at hret_wp
        cases hret_wp with
        | ret hρx hQt =>
          simp only [ValEnv.set, ↓reduceIte, Option.some.injEq] at hρx
          subst hρx
          obtain ⟨f, hrf⟩ := hres_opt layout hres_eq
          obtain ⟨hsz_i, hus_i, hss_i⟩ := hctorOk.1 i args hh hv f layout hrf hctor
          have hpos_rl : 0 < layout.numObjs := hpos f layout hrf
          unfold Val.mkCtor at hmk
          split at hmk
          · next hcond =>
            cases hmk
            have hisRef : i.isRef = true := by simp [CtorInfo.isRef, hsz_i]; omega
            have hicidx : i.cidx ≤ Sem.maxCtorTag := hcond.2 hisRef
            have hvs_len : 0 < vs.length := by omega
            have htag_gr : GenRange g g' tag.fvarId := hfr.genRange List.mem_cons_self
            refine Code.Wp.let (fun t' v => t' = t ∧ v = .scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩) ?_ ?_ ?_
            · simp [LetValue.wp, htag_val, Val.ofLit, toUInt8_toBitVec]
            · rintro _ _ ⟨rfl, rfl⟩; rw [htag_ty]; exact val_hasTy_uint8 _
            · rintro _ _ ⟨rfl, rfl⟩
              have hev' : (ρ'.set tag.fvarId (.scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩)).evalArgs
                  ((args.map (substArg σ)).push (.fvar tag.fvarId))
                  = some (vs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩]) := by
                unfold ValEnv.evalArgs
                rw [Array.toList_push, List.mapM_append]
                have h1 : (args.map (substArg σ)).toList.mapM
                    (ρ'.set tag.fvarId (.scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩)).evalArg = some vs := by
                  rw [← hev]
                  have := ValEnv.evalArgs_eq_of_eq (ρ := ρ)
                    (ρ' := ρ'.set tag.fvarId (.scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩))
                    (args := args) (σ := σ) (fun x hx => by
                      have hrx := hno x hx
                      have hngx : ¬ GenFrom g₀ x := hng_fv x (.inl (by rw [hv]; exact hx))
                      have hne_tag : σ x ≠ tag.fvarId := by
                        by_cases hσ : σ x = x
                        · rw [hσ]; exact fun he => hngx (he ▸ htag_gr.genFrom.mono hle₀)
                        · exact fun he => (hEnv.varSub x hrx hσ).1.not_genFrom (he ▸ htag_gr.genFrom) (Nat.le_refl _)
                      simp [ValEnv.set, hne_tag, hEnv.eval_var hrx hngx])
                  simpa [ValEnv.evalArgs] using this
                rw [h1]
                simp [ValEnv.evalArg, ValEnv.set]
              have hmk' : Val.mkUnboxedRetCtor (vs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 i.cidx⟩])
                  = some (.ctor ⟨i.cidx, vs, List.replicate i.usize none, .empty i.ssize⟩) := by
                rw [hus_i, hss_i, List.replicate_zero]
                exact mkUnboxedRetCtor_eq hvs_len hicidx
              exact Code.Wp.returnValues hev' hmk' hQt
          · cases hmk
  | @fapUnbox res σ g g₁ g' decl f args k layout ps k' hh hv hcall hrl hne hobj hps_ty hps_bor hfr hno hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    let .let K hK _ hk_wp := hw
    rw [hv] at hK
    simp only [LetValue.wp, Option.Holds, Option.bind_eq_bind, Option.pure_def] at hK
    cases hev : ρ.evalArgs args with
    | none => rw [hev] at hK; cases hK
    | some vs =>
      rw [hev, Option.bind_some] at hK
      have hev' : ρ'.evalArgs (args.map (substArg σ)) = some vs := by
        rw [hEnv.evalArgs hno (fun x hx => hng_fv x (.inl (by rw [hv]; exact hx))), hev]
      have hps_sz : ps.size = layout.numObjs + 1 := by
        have := congrArg List.length hps_ty
        simp only [List.length_map, Array.length_toList] at this
        rw [this, resultLayout_types_size]
      let K' : Trace → List Val → Prop := fun t' rvs =>
        ∃ c, K t' (.ctor c) ∧ c.tag ≤ Sem.maxCtorTag ∧ c.objs ≠ [] ∧ c.objs.length = layout.numObjs
          ∧ c.usizes = [] ∧ c.scalars = .empty 0
          ∧ rvs = c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩]
      refine Code.Wp.letValues K' hev' ?_ ?_
      · obtain ⟨hpar, P, hP, hpost⟩ := hK
        refine ⟨hpar, P, hP, fun t' r hPt hrt hrl_post => ?_⟩
        have hlay : r.HasResultLayout layout := hrl_post layout (by rw [hsigs_rl f (.inl ⟨args, .inl hv⟩), hrl])
        cases r with
        | ctor c =>
          obtain ⟨htag, hne_o, hlen, hus, hsc⟩ := hlay
          have hunpack : Val.unpackUnboxedRet (.ctor c) = some (c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩]) := by
            unfold Val.unpackUnboxedRet
            simp [htag, hne_o, hus, hsc, ScalarTy.width]
          simp only [Option.Holds, Option.bind_eq_bind, Option.pure_def, hunpack, Option.bind_some]
          exact ⟨by simp [hlen, hps_sz], val_hasTys_unboxed hps_ty hlen,
            c, hpost t' (.ctor c) hPt hrt hrl_post, htag, hne_o, hlen, hus, hsc, rfl⟩
        | _ => cases hlay
      · rintro t' rvs ⟨c, hKc, htag, hne_o, hlen, hus, hsc, rfl⟩
        have hps_not_g : ∀ y, GenRange g₀ g y → y ∉ ps.toList.map (·.fvarId) := fun y hgr hm =>
          hgr.not_genFrom (hfr.genRange hm).genFrom (Nat.le_refl _)
        have hps_not_ng : ∀ y, ¬ GenFrom g₀ y → y ∉ ps.toList.map (·.fvarId) := fun y hng hm =>
          hng ((hfr.genRange hm).genFrom.mono hle₀)
        have hEnv' : EnvRel g₀ g₁ (fun z => if z = decl.fvarId then some (layout, ps) else res z) σ
            (ρ.set decl.fvarId (.ctor c))
            (ρ'.bindAll ps.toList (c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩])) := by
          refine ⟨?_, ?_, ?_⟩
          · intro r rl ps' hr
            by_cases he : r = decl.fvarId
            · subst he
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl⟩ := hr
              have hrvs_len : (c.objs ++ [Val.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩]).length = ps.toList.length := by
                simp [hlen, hps_sz]
              refine ⟨hps_sz, fun p hp => (hfr.genRange (List.mem_map_of_mem hp)).of_le hle₀ (Nat.le_refl _),
                c, by simp [ValEnv.set], htag, hne_o, hlen, hus, hsc, fun i hi => ?_, ?_⟩
              · have hp : i < ps.size := by omega
                have hget := ValEnv.bindAll_getElem (ρ := ρ') hfr.2.2.1 hrvs_len (i := i) (by simp; omega)
                simp only [Array.getElem_toList, List.getElem_append_left (by omega : i < c.objs.length)] at hget
                exact ⟨hp, by omega, hget⟩
              · have hget := ValEnv.bindAll_getElem (ρ := ρ') hfr.2.2.1 hrvs_len (i := layout.numObjs) (by simp; omega)
                have hba : ps.back! = ps[layout.numObjs]'(by omega) := by simp [Array.back!, hps_sz]
                rw [hba]
                simpa [Array.getElem_toList, List.getElem_append_right (by omega : c.objs.length ≤ layout.numObjs), hlen] using hget
            · simp only [he, ↓reduceIte] at hr
              obtain ⟨hsz, hgr, c₀, hρr, ht₀, hne₀, hlen₀, hus₀, hsc₀, hi₀, hb₀⟩ := hEnv.resOk r rl ps' hr
              refine ⟨hsz, fun p hp => (hgr p hp).le hfr.ngle.2,
                c₀, by simp [ValEnv.set, he, hρr], ht₀, hne₀, hlen₀, hus₀, hsc₀, fun i hilt => ?_, ?_⟩
              · obtain ⟨hp, ho, hpi⟩ := hi₀ i hilt
                exact ⟨hp, ho, by rw [ValEnv.bindAll_none (hps_not_g _ (hgr _ (Array.getElem_mem_toList hp)))]; exact hpi⟩
              · have hb_mem : ps'.back! ∈ ps'.toList := by
                  simp [Array.back!, getElem!_pos ps' (ps'.size - 1) (by omega)]
                rw [ValEnv.bindAll_none (hps_not_g _ (hgr _ hb_mem))]; exact hb₀
          · intro x hrx hσx hngx
            have hne_d : x ≠ decl.fvarId := fun he => by simp [he] at hrx
            simp only [hne_d, ↓reduceIte] at hrx
            rw [ValEnv.bindAll_none (hps_not_ng x hngx)]
            simp [ValEnv.set, hne_d, hEnv.varEq x hrx hσx hngx]
          · intro x hrx hσx
            have hne_d : x ≠ decl.fvarId := fun he => by simp [he] at hrx
            simp only [hne_d, ↓reduceIte] at hrx
            obtain ⟨hgr, heq⟩ := hEnv.varSub x hrx hσx
            exact ⟨hgr.le hfr.ngle.2, by rw [ValEnv.bindAll_none (hps_not_g _ hgr)]; simp [ValEnv.set, hne_d, heq]⟩
        have hng_fv_k : ∀ x, Code.fv k x → ¬ GenFrom g₀ x := fun x hx => by
          by_cases he : x = decl.fvarId
          · exact he ▸ hng_c.not_genFrom List.mem_cons_self
          · exact hng_fv x (.inr ⟨he, hx⟩)
        have hres_bind_k : ∀ x ∈ Code.binders k, (if x = decl.fvarId then some (layout, ps) else res x) = none := by
          intro x hx
          have hne_d : x ≠ decl.fvarId := fun he => hnd.1 (he ▸ hx)
          simp [hne_d, hres_bind x (List.mem_cons_of_mem _ hx)]
        have hres_rls_k : ∀ r rl ps', (if r = decl.fvarId then some (layout, ps) else res r) = some (rl, ps') → ∃ (f' : Name), rls[f']? = some rl := by
          intro r rl ps' hr
          by_cases he : r = decl.fvarId
          · subst he; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; exact ⟨f, hr.1 ▸ hrl⟩
          · simp only [he, ↓reduceIte] at hr; exact hres_rls r rl ps' hr
        have hsf_k : Code.SetsFollow none k := by
          simpa [Code.SetsFollow, hv, LetValue.setsTarget] using hsf
        exact ih (fun g hg => hsigs_rl g (.inr hg)) (hle₀.trans hfr.ngle) hnd.2 (hng_c.sub fun _ hz => List.mem_cons_of_mem _ hz)
          hng_fv_k (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz)) hres_bind_k hres_rls_k
          hctorOk.2 hsf_k (fun _ h => by cases h) hEnv' (hk_wp t' (.ctor c) hKc)
  | @oprojDrop res σ g g' decl i x k layout ps k' hh hv hres_x hi hsize hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_d : ¬ GenFrom g₀ decl.fvarId := hng_c.not_genFrom List.mem_cons_self
    have hres_d : res decl.fvarId = none := hres_bind decl.fvarId List.mem_cons_self
    let .let K hK _ hk_wp := hw
    rw [hv] at hK
    obtain ⟨_, hgr_ps, c, hρx, ht, hne_o, hlen, hus, hsc, hi_ps, _⟩ := hEnv.resOk x layout ps hres_x
    obtain ⟨hp, ho, hpi⟩ := hi_ps i hi
    simp only [LetValue.wp, Option.Holds, Option.bind_eq_bind, Option.pure_def, hρx, Option.bind_some,
      Val.getObj?, List.getElem?_eq_getElem ho] at hK
    have hpos_i : ps[i]! = ps[i]'hp := getElem!_pos ps i hp
    have hgr_i : GenRange g₀ g (ps[i]'hp).fvarId := hgr_ps _ (Array.getElem_mem_toList hp)
    have hEnv' : EnvRel g₀ g res (fun z => if z = decl.fvarId then ps[i]!.fvarId else σ z)
        (ρ.set decl.fvarId (c.objs[i]'ho)) ρ' := by
      refine ⟨?_, ?_, ?_⟩
      · intro r rl ps' hr
        have hne_r : r ≠ decl.fvarId := fun he => by rw [he, hres_d] at hr; cases hr
        obtain ⟨hsz', hgr', c', hρr, hrest⟩ := hEnv.resOk r rl ps' hr
        exact ⟨hsz', hgr', c', by simp [ValEnv.set, hne_r, hρr], hrest⟩
      · intro y hry hσy hngy
        by_cases he : y = decl.fvarId
        · subst he; simp only [↓reduceIte, hpos_i] at hσy
          exact absurd (hσy ▸ hgr_i.genFrom) hng_d
        · simp only [he, ↓reduceIte] at hσy
          simp [ValEnv.set, he, hEnv.varEq y hry hσy hngy]
      · intro y hry hσy
        by_cases he : y = decl.fvarId
        · subst he; simp only [↓reduceIte, hpos_i, ValEnv.set]
          exact ⟨hgr_i, hpi⟩
        · simp only [he, ↓reduceIte] at hσy ⊢
          obtain ⟨hgr, heq⟩ := hEnv.varSub y hry hσy
          exact ⟨hgr, by simp [ValEnv.set, he, heq]⟩
    have hng_fv_k : ∀ z, Code.fv k z → ¬ GenFrom g₀ z := fun z hz => by
      by_cases he : z = decl.fvarId
      · exact he ▸ hng_d
      · exact hng_fv z (.inr ⟨he, hz⟩)
    have hsf_k : Code.SetsFollow none k := by
      simpa [Code.SetsFollow, hv, LetValue.setsTarget] using hsf
    exact ih (fun g hg => hsigs_rl g (.inr hg)) hle₀ hnd.2 (hng_c.sub fun _ hz => List.mem_cons_of_mem _ hz)
      hng_fv_k (fun z hz => by
        have hne : z ≠ decl.fvarId := fun he => hnd.1 (he ▸ hz)
        simp [hne, hσ_bind z (List.mem_cons_of_mem _ hz)])
      (fun z hz => hres_bind z (List.mem_cons_of_mem _ hz)) hres_rls hctorOk.2
      hsf_k (fun _ h => by cases h) hEnv' (hk_wp t (c.objs[i]'ho) hK)
  | @letKeep res σ g g' decl k k' hnc hno hk ih =>
    simp only [Code.binders, List.nodup_cons] at hnd
    have hng_d : ¬ GenFrom g₀ decl.fvarId := hng_c.not_genFrom List.mem_cons_self
    have hres_d : res decl.fvarId = none := hres_bind decl.fvarId List.mem_cons_self
    have hσ_d : σ decl.fvarId = decl.fvarId := hσ_bind decl.fvarId List.mem_cons_self
    let .let K hK hty hk_wp := hw
    have hng_fv_k : ∀ z, Code.fv k z → ¬ GenFrom g₀ z := fun z hz => by
      by_cases he : z = decl.fvarId
      · exact he ▸ hng_d
      · exact hng_fv z (.inr ⟨he, hz⟩)
    refine Code.Wp.let K (hEnv.letValue_wp hno (fun x hx => hng_fv x (.inl hx)) hK) hty fun t' r hKr => ?_
    refine ih (fun g hg => hsigs_rl g (.inr hg)) hle₀ hnd.2 (hng_c.sub fun _ hz => List.mem_cons_of_mem _ hz) hng_fv_k
      (fun z hz => hσ_bind z (List.mem_cons_of_mem _ hz))
      (fun z hz => hres_bind z (List.mem_cons_of_mem _ hz)) hres_rls hctorOk.2
      (o := LetValue.setsTarget o decl.fvarId decl.value) hsf
      (fun r' hr' => ?_) (hEnv.set_both hres_d hσ_d hng_d r) (hk_wp t' r hKr)
    cases hv : decl.value <;>
      simp only [hv, LetValue.setsTarget, Option.some.injEq, reduceCtorEq] at hr'
    case reset => split at hr' <;> first | exact ho r' hr' | cases hr'
    all_goals (subst hr'; exact ⟨hσ_d, hres_d, hng_d⟩)
  | @retUnbox res σ g x layout ps hres_x hret =>
    cases hw with
    | ret hρx hQt =>
      obtain ⟨hsz, _, c, hρx', htag, hne_o, hlen, hus, hsc, hi_ps, hback⟩ := hEnv.resOk x layout ps hres_x
      rw [hρx'] at hρx; cases hρx
      have hev' : ρ'.evalArgs (ps.map Param.toArg) = some (c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩]) := by
        unfold ValEnv.evalArgs
        rw [Array.toList_map]
        refine list_mapM_evalArg_eq (by simp [hsz, hlen]) fun j hj => ?_
        have hj_sz : j < ps.size := by simpa using hj
        simp only [Param.toArg, ValEnv.evalArg, Array.getElem_toList]
        by_cases hlt : j < layout.numObjs
        · obtain ⟨hp, ho, hpi⟩ := hi_ps j hlt
          rw [List.getElem_append_left (by omega : j < c.objs.length)]
          exact hpi
        · have hjeq : j = layout.numObjs := by omega
          have hba : ps.back! = ps[j]'hj_sz := by simp [Array.back!, hsz, hjeq]
          rw [← hba, hback, List.getElem_append_right (by omega : c.objs.length ≤ j)]
          simp [hjeq, hlen]
      have hpos_o : 0 < c.objs.length := by
        cases hc : c.objs with
        | nil => exact absurd hc hne_o
        | cons _ _ => simp
      have hmk' : Val.mkUnboxedRetCtor (c.objs ++ [.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩]) = some (.ctor c) := by
        rw [mkUnboxedRetCtor_eq hpos_o htag]
        congr 2; ext <;> simp [hus, hsc]
      exact Code.Wp.returnValues hev' hmk' hQt
  | @retKeep res σ g x hno =>
    cases hw with
    | ret hρx hQt =>
      exact Code.Wp.ret (by rw [hEnv.eval_var hno (hng_fv x rfl)]; exact hρx) hQt
  | @casesUnbox res σ g g' tn rt d alts alts' layout ps hres_d hctors halts ih =>
    cases hw with
    | cases hρd hdiscr hshape hsel hwk =>
      obtain ⟨_, _, c, hρd', htag, _, _, _, _, _, hback⟩ := hEnv.resOk d layout ps hres_d
      rw [hρd'] at hρd; cases hρd
      obtain ⟨_, htag_eq, _⟩ := hdiscr
      simp only [Val.tag?, Option.some.injEq] at htag_eq
      subst htag_eq
      obtain ⟨hfc_ih, hfd_ih⟩ := ih hsigs_rl hle₀ hnd hng_c (fun x hx => hng_fv x (.inr hx))
        hσ_bind hres_bind hres_rls hctorOk.2 hsf hEnv
      have ⟨k', hsel', hwk'⟩ : ∃ k', selectAlt c.tag alts' = some k' ∧ Code.Wp sig Δ J ρ' t Q k' := by
        unfold selectAlt at hsel ⊢
        cases hfc : findCtorAlt c.tag alts with
        | some k₀ =>
          rw [hfc] at hsel; cases hsel
          obtain ⟨k', hfc', hwk'⟩ := hfc_ih c.tag _ hfc hwk
          exact ⟨k', by rw [hfc'], hwk'⟩
        | none =>
          rw [hfc] at hsel
          obtain ⟨k', hfd', hwk'⟩ := hfd_ih _ hsel hwk
          exact ⟨k', by rw [halts.findCtorAlt_none c.tag hfc, hfd'], hwk'⟩
      have hdiscr' : (Val.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩).DiscrOk ``UInt8 c.tag :=
        ⟨val_hasTy_mkConst_uint8 _,
         by simp only [Val.tag?, Option.some.injEq]; exact bitVec8_toNat_of_le_maxCtorTag htag,
         by simp [Val.IsPtrKind]⟩
      have hshape' : Alts.ShapeClaim (.scalar ⟨.uint8, BitVec.ofNat 8 c.tag⟩) c.tag (zeroCtorSizes alts') := by
        refine shapeClaim_zeroCtorSizes ⟨_, rfl⟩ fun info k₀ hh hm => ?_
        obtain ⟨k₁, hm₁⟩ := halts.info_mem_right hm
        obtain ⟨f, hrf⟩ := hres_rls d layout ps hres_d
        have hmem_info : some info ∈ alts.map Alt.info? :=
          List.mem_map.2 ⟨.ctorAlt info k₁ hh, hm₁, rfl⟩
        obtain ⟨_, hus, hss⟩ := hctorOk.1 info hmem_info f layout hrf (hctors info k₁ hh hm₁)
        exact ⟨hus, hss⟩
      exact Code.Wp.cases hback hdiscr' hshape' (by rw [selectAlt_zeroCtorSizes]; exact hsel') hwk'
  | @casesKeep res σ g g' tn rt d alts alts' hno halts ih =>
    cases hw with
    | @cases _ _ _ _ _ _ _ _ _ tag _ hρd hdiscr hshape hsel hwk =>
      obtain ⟨hfc_ih, hfd_ih⟩ := ih hsigs_rl hle₀ hnd hng_c (fun x hx => hng_fv x (.inr hx))
        hσ_bind hres_bind hres_rls hctorOk.2 hsf hEnv
      have ⟨k', hsel', hwk'⟩ : ∃ k', selectAlt tag alts' = some k' ∧ Code.Wp sig Δ J ρ' t Q k' := by
        unfold selectAlt at hsel ⊢
        cases hfc : findCtorAlt tag alts with
        | some k₀ =>
          rw [hfc] at hsel; cases hsel
          obtain ⟨k', hfc', hwk'⟩ := hfc_ih tag _ hfc hwk
          exact ⟨k', by rw [hfc'], hwk'⟩
        | none =>
          rw [hfc] at hsel
          obtain ⟨k', hfd', hwk'⟩ := hfd_ih _ hsel hwk
          exact ⟨k', by rw [halts.findCtorAlt_none tag hfc, hfd'], hwk'⟩
      exact Code.Wp.cases (by rw [hEnv.eval_var hno (hng_fv d (.inl rfl))]; exact hρd)
        hdiscr ((halts.shapeClaim_iff _ _).2 hshape) hsel' hwk'
  | @jp res σ g g₁ g' j bn ps ty b b' k k' hb hk ihb ihk =>
    simp only [Code.binders, List.nodup_append, List.nodup_cons] at hnd
    have hng_ps : ∀ p ∈ ps.toList, ¬ GenFrom g₀ p.fvarId := fun p hp =>
      hng_c.not_genFrom (by simp [Code.binders, List.mem_map_of_mem hp])
    have hσ_ps : ∀ p ∈ ps.toList, σ p.fvarId = p.fvarId := fun p hp =>
      hσ_bind p.fvarId (by simp [Code.binders, List.mem_map_of_mem hp])
    have hres_ps : ∀ p ∈ ps.toList, res p.fvarId = none := fun p hp =>
      hres_bind p.fvarId (by simp [Code.binders, List.mem_map_of_mem hp])
    have hng_fv_b : ∀ x, Code.fv b x → ¬ GenFrom g₀ x := fun x hx => by
      by_cases hp : x ∈ ps.toList.map (·.fvarId)
      · exact hng_c.not_genFrom (by simp [Code.binders, hp])
      · exact hng_fv x (.inl ⟨hp, hx⟩)
    let .jp Jj hjp hk_wp := hw
    refine Code.Wp.jp Jj (fun t' vs hJj => wpJp_of_body_refines (fun J' t'' vs' hb_wp =>
      ihb (fun g hg => hsigs_rl g (.inl hg)) hle₀ hnd.1.2.1 (hng_c.sub fun _ hz => by simp [Code.binders, hz])
        hng_fv_b (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
        (fun z hz => hres_bind z (by simp [Code.binders, hz])) hres_rls hctorOk.2.1
        hsf.1 (fun _ h => by cases h) (hEnv.bindAll_both hres_ps hσ_ps hng_ps) hb_wp) (hjp t' vs hJj)) ?_
    exact ihk (fun g hg => hsigs_rl g (.inr hg)) (hle₀.trans hb.ngle) hnd.2.1 (hng_c.sub fun _ hz => by simp [Code.binders, hz])
      (fun x hx => hng_fv x (.inr hx))
      (fun z hz => hσ_bind z (by simp [Code.binders, hz]))
      (fun z hz => hres_bind z (by simp [Code.binders, hz])) hres_rls hctorOk.2.2
      hsf.2 (fun _ h => by cases h) (hEnv.mono hb.ngle.2) hk_wp
  | @uset res σ g g' x i y k k' hh hx hy hk ih =>
    cases o with
    | none => cases hsf.1
    | some r =>
      obtain ⟨heq, hsf_k⟩ := hsf
      cases heq
      obtain ⟨hσx, hresx, hngx⟩ := ho x rfl
      cases hw with
      | uset hρx hρy hset hwk =>
        exact Code.Wp.uset
          (by rw [hσx, hEnv.varEq x hresx hσx hngx]; exact hρx)
          (by rw [hEnv.eval_var hy (hng_fv y (.inr (.inl rfl)))]; exact hρy)
          hset
          (by
            rw [hσx]
            exact ih hsigs_rl hle₀ hnd hng_c (fun z hz => hng_fv z (.inr (.inr hz)))
              hσ_bind hres_bind hres_rls hctorOk.2 hsf_k ho
              (hEnv.set_both hresx hσx hngx _) hwk)
  | @sset res σ g g' x i o' y ty k k' hh hx hy hk ih =>
    cases o with
    | none => cases hsf.1
    | some r =>
      obtain ⟨heq, hsf_k⟩ := hsf
      cases heq
      obtain ⟨hσx, hresx, hngx⟩ := ho x rfl
      cases hw with
      | sset hρx hρy hst hset hwk =>
        exact Code.Wp.sset
          (by rw [hσx, hEnv.varEq x hresx hσx hngx]; exact hρx)
          (by rw [hEnv.eval_var hy (hng_fv y (.inr (.inl rfl)))]; exact hρy)
          hst hset
          (by
            rw [hσx]
            exact ih hsigs_rl hle₀ hnd hng_c (fun z hz => hng_fv z (.inr (.inr hz)))
              hσ_bind hres_bind hres_rls hctorOk.2 hsf_k ho
              (hEnv.set_both hresx hσx hngx _) hwk)
  | @jmp res σ g j args hno =>
    cases hw with
    | jmp hev hJ =>
      exact Code.Wp.jmp (by rw [hEnv.evalArgs hno (fun x hx => hng_fv x hx)]; exact hev) hJ
  | unreach => nomatch hw
  | nil => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
  | @ctor res σ g g₁ g' info k k' hh as as' hk has ihk iha =>
    rename_i hsigsA hleA hndA hngA hfvA hσA hrbA hrrA hcoA hsfA J ρ ρ' t hEnvA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    obtain ⟨hfcA, hfdA⟩ := iha (fun f hf => hsigsA f (.inr hf)) (hleA.trans hk.ngle) hndA.2.1
      (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
      (fun x hx => hfvA x (.inr hx))
      (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      (fun z hz => hrbA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      hrrA hcoA.2 hsfA.2 (hEnvA.mono hk.ngle.2)
    refine ⟨fun tag k₀ hfc hwk => ?_, fun k₀ hfd hwk => hfdA k₀ hfd hwk⟩
    simp only [findCtorAlt] at hfc ⊢
    by_cases htag : info.cidx = tag
    · simp only [htag, ↓reduceIte, Option.some.injEq] at hfc ⊢
      subst hfc
      exact ⟨k', rfl, ihk (fun f hf => hsigsA f (.inl hf)) hleA hndA.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
        (fun x hx => hfvA x (.inl hx))
        (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        (fun z hz => hrbA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
        hrrA hcoA.1 hsfA.1 (fun _ h => by cases h) hEnvA hwk⟩
    · simp only [htag, ↓reduceIte] at hfc ⊢
      exact hfcA tag k₀ hfc hwk
  | @default res σ g g₁ g' k k' as as' hk has ihk iha =>
    rename_i hsigsA hleA hndA hngA hfvA hσA hrbA hrrA hcoA hsfA J ρ ρ' t hEnvA
    rw [Alts.binders_cons, Alt.getCode, List.nodup_append] at hndA
    obtain ⟨hfcA, _⟩ := iha (fun f hf => hsigsA f (.inr hf)) (hleA.trans hk.ngle) hndA.2.1
      (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
      (fun x hx => hfvA x (.inr hx))
      (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      (fun z hz => hrbA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      hrrA hcoA.2 hsfA.2 (hEnvA.mono hk.ngle.2)
    refine ⟨fun tag k₀ hfc hwk => hfcA tag k₀ hfc hwk, fun k₀ hfd hwk => ?_⟩
    simp only [findDefaultAlt, Option.some.injEq] at hfd ⊢
    subst hfd
    exact ⟨k', rfl, ihk (fun f hf => hsigsA f (.inl hf)) hleA hndA.1 (hngA.sub fun _ hz => by simp [Alts.binders_cons, Alt.getCode, hz])
      (fun x hx => hfvA x (.inl hx))
      (fun z hz => hσA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      (fun z hz => hrbA z (by simp [Alts.binders_cons, Alt.getCode, hz]))
      hrrA hcoA.1 hsfA.1 (fun _ h => by cases h) hEnvA hwk⟩

/-! ## Declaration-level and module-level refinement -/

theorem Decl.UR.wp
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d')
    {sig : Sigs} {Δ : Env} {args : List Val} {t : Trace} {Q : Impure.Post}
    (hsigs_rl : ∀ c, d.value = .code c → ∀ f, Code.Refs c f → sig.resultLayout f = rls[f]?)
    (hpos : ∀ (f : Name) (rl : ResultLayout), rls[f]? = some rl → 0 < rl.numObjs)
    (hwf : Decl.WF d) (hng : NGenFresh g d)
    (hsf : Decl.SetsFollow d) (hco : Decl.ResultLayoutsCtorOk rls d)
    (hw : Impure.Decl.wp sig Δ d args t Q)
    : Impure.Decl.wp sig Δ d' args t Q := by
  refine ⟨h.params_eq ▸ hw.1, ?_⟩
  rcases hd' : d'.value with c' | e'
  · obtain ⟨c, calls, g₁, g₂, hd, hle₁, _, hur⟩ := h.code_right hd'
    have hwc := hw.2
    rw [hd] at hwc
    rw [h.params_eq, h.type_eq, h.name_eq]
    have hnd := (hwf.hygienic hd).1
    have hng_c : NGFresh g₁ (Code.binders c) :=
      (NGFresh.sub (L := Decl.vars d) hng fun x hx => by simp [Decl.vars, hd, hx]).mono hle₁
    have hng_fv : ∀ x, Code.fv c x → ¬ GenFrom g₁ x := fun x hx hgf => by
      have hcl := hwf.closed; unfold Decl.Closed at hcl; rw [hd] at hcl
      exact NGFresh.not_genFrom (L := Decl.vars d) hng (by simp [Decl.vars, hcl.1 x hx]) (hgf.mono hle₁)
    have hsf_c : Code.SetsFollow none c := by unfold Decl.SetsFollow at hsf; rw [hd] at hsf; exact hsf
    have hco_c : Code.AllH (Head.ResultLayoutsCtorOk rls) c := by
      unfold Decl.ResultLayoutsCtorOk Decl.AllH Decl.All at hco; rw [hd] at hco; exact hco
    have hEnv₀ : EnvRel g₁ g₁ (fun _ => none) id
        (ValEnv.empty.bindAll d.params.toList args)
        (ValEnv.empty.bindAll d.params.toList args) :=
      ⟨by simp, fun _ _ _ _ => rfl, fun _ _ hne => absurd rfl hne⟩
    rcases hur with hr | hr
    · exact hr.wp hpos (fun rl hrl => ⟨d.name, hrl⟩) (hsigs_rl c hd) (NGLe.refl g₁)
        hnd hng_c hng_fv (fun _ _ => rfl) (fun _ _ => rfl) (by simp) hco_c hsf_c
        (fun _ h => by cases h) hEnv₀ hwc
    · exact hr.wp hpos (fun _ hrl => by cases hrl) (hsigs_rl c hd) (NGLe.refl g₁)
        hnd hng_c hng_fv (fun _ _ => rfl) (fun _ _ => rfl) (by simp) hco_c hsf_c
        (fun _ h => by cases h) hEnv₀ hwc
  · rcases hd : d.value with c | e
    · obtain ⟨c', _, _, _, hv', _⟩ := h.code c hd
      rw [hd'] at hv'; cases hv'
    · have hwe := hw.2
      rw [hd] at hwe
      rwa [h.name_eq, h.type_eq]

theorem impureModuleOk_unboxResults
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator}
    {ds ds' : Array (Decl .impure)}
    {sig : Sigs} {Δ : Env}
    (hsigs_rl : ∀ d ∈ ds, ∀ c, d.value = .code c → ∀ f, Code.Refs c f → sig.resultLayout f = rls[f]?)
    (hpos : ∀ (f : Name) (rl : ResultLayout), rls[f]? = some rl → 0 < rl.numObjs)
    (hwf : Decls.WF ds) (hng : ∀ d ∈ ds, NGenFresh g d)
    (hsf : ∀ d ∈ ds, Decl.SetsFollow d)
    (hco : ∀ d ∈ ds, Decl.ResultLayoutsCtorOk rls d)
    (hrel : AlphaEqv.ListRel (fun d d' => Decl.UR rls g g' d d') ds.toList ds'.toList)
    (hm : Impure.ModuleOk sig Δ ds)
    : Impure.ModuleOk sig Δ ds' := by
  refine ⟨fun d' hd' args t Q hc' => ?_, fun d' hd' => ?_⟩
  · obtain ⟨d, hd, hr⟩ := AlphaEqv.ListRel.exists_of_mem_right hrel (Array.mem_toList_iff.2 hd')
    have hd_arr : d ∈ ds := Array.mem_toList_iff.1 hd
    exact hr.wp (hsigs_rl d hd_arr) hpos (hwf.decls d hd_arr) (hng d hd_arr) (hsf d hd_arr) (hco d hd_arr)
      (hm.1 d hd_arr args t Q (hr.name_eq ▸ hc'))
  · obtain ⟨d, hd, hr⟩ := AlphaEqv.ListRel.exists_of_mem_right hrel (Array.mem_toList_iff.2 hd')
    have hd_arr : d ∈ ds := Array.mem_toList_iff.1 hd
    obtain ⟨s, hs, hag⟩ := hm.2 d hd_arr
    exact ⟨s, hr.name_eq ▸ hs, hr.type_eq ▸ hag.1, hr.params_eq ▸ hag.2⟩

end Lean.Compiler.LCNF.UnboxResultsSpec
