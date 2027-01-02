module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSim
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Basic
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSets
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Impure.Base
import all Lean.Compiler.LCNF.Semantics.Impure.Value
import all Lean.Compiler.LCNF.Basic

/-!
The `reset` case of the Impure-level refinement proof of `expandResetReuse`: the cold path passes
`erased` and the hot path the reset object to the join point for the continuation, whose flag
records which one it was. The `inc`s that `eraseF` removes in front of the `reset` have no effect at
the Impure level.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

section
variable {sig : Sigs} {Δ : Env} {L : LetVals} {R OP : List FVarId}

theorem sim_inc_l
    {T : TMap} {x : FVarId} {n : Nat} {c p : Bool} {h : Purity.impure = Purity.impure}
    {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T (.inc x n c p k h) k' := fun _ _ _ _ _ _ _ _ hi (.inc hw) =>
  ih _ _ _ _ _ _ _ _
    (hi.cont hi.tok hi.kdom (fun _ _ h => h) hi.sets hi.lets.2 hi.cov (WinSub.inc _ _ _ _ _ _)) hw

theorem sim_inc_r
    {T : TMap} {x : FVarId} {n : Nat} {c p : Bool} {h : Purity.impure = Purity.impure}
    {k k' : Code .impure} (ih : SimGoal sig Δ L R OP T k k')
    : SimGoal sig Δ L R OP T k (.inc x n c p k' h) := fun _ _ _ _ _ _ _ _ hi hw =>
  .inc <| ih _ _ _ _ _ _ _ _
    (hi.cont hi.tok hi.kdom (fun _ _ h => h) hi.sets hi.lets hi.cov (.refl _)) hw

/-- The declarations in front of a `reset` whose `inc`s `eraseF` changes. -/
theorem sim_esuf {T : TMap} {p : FVarId} {X X' : Code .impure} (hX : SimGoal sig Δ L R OP T X X')
    : ∀ {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId × Bool × Bool)},
      ESuf L p suf suf' zs
        → SimGoal sig Δ L R OP T (suf.foldr attachCodeDecl X) (suf'.foldr attachCodeDecl X')
  | _, _, _, .nil => hX
  | _, _, _, @ESuf.proj _ _ d _ _ _ hd hs => by
    have ih := sim_esuf hX hs
    cases d with
    | «let» decl =>
      obtain ⟨x, bn, ty, v⟩ := decl
      simp only [List.foldr_cons, attachCodeDecl]
      refine sim_let (fun n q h he => ?_) (fun t i u xs h he => ?_) ih
      · simp only at he; subst he; simp [IsProj] at hd
      · simp only at he; subst he; simp [IsProj] at hd
    | _ => exact hd.elim
  | _, _, _, @ESuf.keep _ _ z i h n c pe _ _ _ _ hs => by
    have ih := sim_esuf hX hs
    simp only [List.foldr_cons, attachCodeDecl]
    exact sim_inc ih
  | _, _, _, @ESuf.erase _ _ z i h n c pe _ _ _ _ _ hs => by
    have ih := sim_esuf hX hs
    simp only [List.foldr_cons, attachCodeDecl]
    refine sim_inc_l ?_
    split
    · simpa using ih
    · simpa [attachCodeDecl] using sim_inc_r ih

section
variable {sig : Sigs} {Δ : Env} {J : JEnv} {tr : Impure.Trace} {Q : Impure.Post}

theorem wp_slowFold {ρ : ValEnv}
    : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      Code.Wp sig Δ J ρ tr Q code
        → Code.Wp sig Δ J ρ tr Q
          (l.foldl
            (fun code field? =>
              match field? with
              | some (fvarId, check, persistent) => .inc fvarId 1 check persistent code
              | none => code)
            code)
  | [], _, h => h
  | none :: l, code, h => wp_slowFold l code h
  | some (_, _, _) :: l, _, h => wp_slowFold l _ (.inc h)

theorem wp_resetSlowF
    {ρ : ValEnv} {p : FVarId} {mask : Mask} {rj c : FVarId}
    (h : Code.Wp sig Δ J ρ tr Q (.jmp rj #[.erased, .fvar c]))
    : Code.Wp sig Δ J ρ tr Q (resetSlowF p mask rj c) := by
  unfold resetSlowF
  rw [← Array.foldl_toList]
  exact wp_slowFold _ _ (.dec h)

theorem wp_resetFastF
    {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name} {pv cv : Val}
    : ∀ n ≤ mask.size, ∀ ρ : ValEnv,
      ρ p = some pv → ρ c = some cv
        → (∀ idx < n,
          mask[idx]!.isSome = false → (pv.getObj? idx).isSome ∧ (us idx).1 ≠ p ∧ (us idx).1 ≠ c)
        → J rj tr [pv, cv]
        → Code.Wp sig Δ J ρ tr Q
          ((List.range n).foldl (init := .jmp rj #[.fvar p, .fvar c]) fun code idx =>
            if mask[idx]!.isSome then
              code
            else
              .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩
                (.dec (us idx).1 1 true false none code))
  | 0, _, ρ, hp, hc, _, hJ => by simp [impureWp_unfold, ValEnv.evalArgs, ValEnv.evalArg, hp, hc, hJ]
  | n + 1, hn, ρ, hp, hc, hidx, hJ => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih :=
      wp_resetFastF (p := p) (mask := mask) (rj := rj) (c := c) (us := us) (pv := pv) (cv := cv) n
        (by omega)
    split
    · exact ih ρ hp hc (fun idx hi => hidx idx (by omega)) hJ
    · rename_i hm
      obtain ⟨hob, hup, huc⟩ := hidx n (by omega) (by simpa using hm)
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hob
      simp only [impureWp_unfold, LetValue.wp, hp, Option.bind_eq_bind, Option.bind_some, ho]
      refine ⟨Val.hasTy_tobject o, ?_⟩
      exact ih _ (by rw [ValEnv.set_ne _ _ (Ne.symm hup)]; exact hp)
        (by rw [ValEnv.set_ne _ _ (Ne.symm huc)]; exact hc)
        (fun idx hi => hidx idx (by omega))
        hJ

end

theorem fastFold_binders {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name}
    : ∀ n idx,
      idx < n → mask[idx]!.isSome = false
        → (us idx).1
          ∈ Code.binders ((List.range n).foldl (init := .jmp rj #[.fvar p, .fvar c]) fun code idx =>
            if mask[idx]!.isSome then
              code
            else
              .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩
                (.dec (us idx).1 1 true false none code))
  | 0, _, h, _ => by omega
  | n + 1, idx, h, hm => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hin : idx = n
    · subst hin
      simp only [hm, Bool.false_eq_true, ite_false, Code.binders]
      exact List.mem_cons_self
    · have ih :=
        fastFold_binders (p := p) (mask := mask) (rj := rj) (c := c) (us := us) n idx (by omega) hm
      split
      · exact ih
      · simp only [Code.binders]; exact List.mem_cons_of_mem _ ih

end

section
variable
  {L : LetVals} {R OP : List FVarId} {T : TMap} {K ps : List FVarId} {J J' : JEnv} {ρ ρ' : ValEnv}

/-- The invariant for the continuation of a `reset` in the body of its join point. -/
theorem ImpureInv.reset
    {decl : LetDecl .impure} {n : Nat} {p : FVarId} {h : Purity.impure = Purity.impure}
    {k k₂ c' : Code .impure}
    (hi : ImpureInv L R OP T K ps J J' ρ ρ' (.let decl k) c') (hv : decl.value = .reset n p h)
    {f rj : FVarId} {Jj' : Impure.Trace → List Val → Prop} {vt : Val} {b : Bool} {c : Ctor}
    (hρp : ρ p = some (.ctor c)) (hcf : ¬(c.objs = [] ∧ c.usizes = [] ∧ c.scalars.size = 0))
    (hvt0 : b = false → vt = .ctor c) (hvt1 : b = true → vt = .erased)
    (hk₂ : ∀ z ∈ Code.binders k₂, z ∈ Code.binders c') (hnd₂ : (Code.binders k₂).Nodup)
    (hbs : ∀ z ∈ Code.binders k, z ∈ Code.binders k₂) (hfc : f ∈ Code.binders c')
    (hfk₂ : f ∉ Code.binders k₂) (htk₂ : decl.fvarId ∉ Code.binders k₂) (hft : f ≠ decl.fvarId)
    (hrj : rj ∈ Code.binders c')
    : ImpureInv L R OP (T.set decl.fvarId (some (p, f))) (decl.fvarId :: K) (p :: ps) J (J'.set rj Jj')
      (ρ.set decl.fvarId (.token c)) ((ρ'.set decl.fvarId vt).set f (.bool b)) k k₂ := by
  have htok := hi.tok
  simp only [Code.TokOk, hv, nextK] at htok
  have hsets := hi.sets
  simp only [Code.SetsUnprojected, hv, LetValue.fieldsOf?, Option.toList, List.cons_append,
      List.nil_append]
    at hsets
  have hlets := Code.letsIn_let.1 hi.lets
  have hcov := hi.cov
  simp only [Code.ReuseCoveredW] at hcov
  have hndi := hi.ndi
  simp only [Code.binders, List.nodup_cons] at hndi
  have htc₀ : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
  have htc' := hi.bsub _ htc₀
  have hρt : ρ decl.fvarId = none := hi.bfresh _ htc₀
  have htR : decl.fvarId ∈ R := hi.rsub _ (by simp [Code.resetVars, hv])
  have hne : ∀ {y}, (ρ y).isSome → y ≠ decl.fvarId := fun hy he => by rw [he, hρt] at hy; cases hy
  have hρf : ρ f = none := by
    cases e : ρ f with
    | none => rfl
    | some _ => exact absurd hfc (hi.ofresh f (by rw [e]; rfl))
  have hneo : ∀ {y}, (ρ y).isSome → y ≠ f := fun hy he => hi.ofresh _ hy (he ▸ hfc)
  have hpt : p ≠ decl.fvarId := hne (by rw [hρp]; rfl)
  have hT'
      : ∀ t' p' f',
        (T.set decl.fvarId (some (p, f))) t' = some (p', f')
          → (t' = decl.fvarId ∧ p' = p ∧ f' = f) ∨ (t' ≠ decl.fvarId ∧ T t' = some (p', f')) := by
    intro t' p' f' h'
    simp only [TMap.set] at h'
    split at h'
    · cases h'; exact .inl ⟨‹_›, rfl, rfl⟩
    · exact .inr ⟨‹_›, h'⟩
  have hTo
      : ∀ t' p' f',
        T t' = some (p', f') → t' ≠ decl.fvarId ∧ f' ≠ decl.fvarId ∧ f' ≠ f ∧ t' ≠ f := by
    intro t' p' f' h'
    obtain ⟨g1, g2, g3, g4⟩ := hi.tdom t' p' f' h'
    exact ⟨hne g2, fun he => g4 (he ▸ htc'), fun he => g4 (he ▸ hfc), hneo g2⟩
  exact {
    tok := htok.2.2
    kdom := fun t' ht' => by
      simp only [TMap.set]
      split
      · rfl
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · contradiction
        · exact hi.kdom t' ht'
    sets := hsets
    pscope := fun y v q h1 h2 => by
      by_cases hyt : y = decl.fvarId
      · subst hyt
        rw [hlets.1, hv] at h2
        simp [LetValue.fieldsOf?] at h2
        subst h2
        exact List.mem_cons_self
      · rw [ValEnv.set_ne _ _ hyt] at h1; exact List.mem_cons_of_mem _ (hi.pscope y v q h1 h2)
    lets := hlets.2
    cov := hcov.2
    ndi := hndi.2
    nd := hnd₂
    bsub := hbs
    rsub := fun z hz => hi.rsub z (by simp [Code.resetVars, hv, hz])
    osub := fun z hz => hi.osub z (by simp [Code.oprojVars, hv, hz])
    bfresh := fun z hz => by
      have : z ≠ decl.fvarId := fun he => hndi.1 (he ▸ hz)
      rw [ValEnv.set_ne _ _ this]
      exact hi.bfresh z (by simp [Code.binders, hz])
    ofresh := fun z hz hz' => by
      by_cases hzt : z = decl.fvarId
      · subst hzt; exact htk₂ hz'
      · rw [ValEnv.set_ne _ _ hzt] at hz; exact hi.ofresh z hz (hk₂ z hz')
    jfresh := fun j tr vs h' hj => hi.jfresh j tr vs h' (hk₂ j hj)
    r1 := fun z v hz h' => by
      have hzt : z ≠ decl.fvarId := fun he => hz (he ▸ htR)
      rw [ValEnv.set_ne _ _ hzt] at h'
      have hzf := hneo (by rw [h']; rfl)
      rw [ValEnv.set_ne _ _ hzf, ValEnv.set_ne _ _ hzt]
      obtain ⟨w, h1, h2⟩ := hi.r1 z v hz h'
      exact ⟨w, h1, h2.winSub (WinSub.let_ _ _)⟩
    rJ := fun j tr vs hl h' => by
      have hjr : j ≠ rj := fun he => hi.jfresh j tr vs h' (he ▸ hrj)
      simp only [JEnv.set, hjr, ite_false]
      exact hi.rJ j tr vs (by simpa [Code.LJ] using hl) h'
    tflag := fun t' p' f' h' => by
      rcases hT' t' p' f' h' with ⟨rfl, rfl, rfl⟩ | ⟨hne', hT⟩
      · refine ⟨b, by simp, fun hb => ?_, fun hb => ?_⟩
        · rw [ValEnv.set_ne _ _ (Ne.symm hft), ValEnv.set_same, hvt0 hb]; simp [tokenObj]
        · rw [ValEnv.set_ne _ _ (Ne.symm hft), ValEnv.set_same, hvt1 hb]
      · obtain ⟨b', h1, h2, h3⟩ := hi.tflag t' p' f' hT
        obtain ⟨-, g2, g3, g4⟩ := hTo t' p' f' hT
        refine ⟨
          b',
          by rw [ValEnv.set_ne _ _ g3, ValEnv.set_ne _ _ g2]; exact h1,
          fun hb => ?_,
          fun hb => ?_
        ⟩
        · rw [ValEnv.set_ne _ _ g4, ValEnv.set_ne _ _ hne', h2 hb, tokenObj_set_ne _ hne']
        · rw [ValEnv.set_ne _ _ g4, ValEnv.set_ne _ _ hne', h3 hb]
    tctor := fun t' p' f' h' => by
      rcases hT' t' p' f' h' with ⟨rfl, rfl, rfl⟩ | ⟨hne', hT⟩
      · exact ⟨c, by simp [tokenObj], hcf⟩
      · rw [tokenObj_set_ne _ hne']; exact hi.tctor t' p' f' hT
    treset := fun t' p' f' h' => by
      rcases hT' t' p' f' h' with ⟨rfl, rfl, rfl⟩ | ⟨hne', hT⟩
      · rw [ValEnv.set_ne _ _ hpt, hρp]; simp [tokenObj]
      · rw [tokenObj_set_ne _ hne']
        have hp' : (ρ p').isSome := by
          obtain ⟨c, h1, -⟩ := hi.tctor t' p' f' hT
          rw [← hi.treset t' p' f' hT, h1]
          rfl
        rw [ValEnv.set_ne _ _ (hne hp')]
        exact hi.treset t' p' f' hT
    tlet := fun t' p' f' h' => by
      rcases hT' t' p' f' h' with ⟨rfl, rfl, rfl⟩ | ⟨hne', hT⟩
      · exact ⟨n, h, by rw [hlets.1, hv]⟩
      · exact hi.tlet t' p' f' hT
    tdom := fun t' p' f' h' => by
      rcases hT' t' p' f' h' with ⟨rfl, rfl, rfl⟩ | ⟨hne', hT⟩
      · exact ⟨htR, by simp, by rw [ValEnv.set_ne _ _ hft]; exact hρf, hfk₂⟩
      · obtain ⟨g1, g2, g3, g4⟩ := hi.tdom t' p' f' hT
        obtain ⟨-, h2, -, -⟩ := hTo t' p' f' hT
        exact ⟨
          g1,
          by rw [ValEnv.set_ne _ _ hne']; exact g2,
          by rw [ValEnv.set_ne _ _ h2]; exact g3,
          fun hf => g4 (hk₂ f' hf)
        ⟩
    piO := fun y v i q h' h1 h2 => by
      by_cases hyt : y = decl.fvarId
      · subst hyt; rw [hlets.1, hv] at h2; cases h2
      · rw [ValEnv.set_ne _ _ hyt] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piO y v i q h' h1 h2
        exact ⟨qv, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    piU := fun y v i q h' h1 h2 => by
      by_cases hyt : y = decl.fvarId
      · subst hyt; rw [hlets.1, hv] at h2; cases h2
      · rw [ValEnv.set_ne _ _ hyt] at h1
        obtain ⟨qv, hq, hg⟩ := hi.piU y v i q h' h1 h2
        exact ⟨qv, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    piS := fun y v n' off q h' h1 h2 => by
      by_cases hyt : y = decl.fvarId
      · subst hyt; rw [hlets.1, hv] at h2; cases h2
      · rw [ValEnv.set_ne _ _ hyt] at h1
        obtain ⟨qv, t, hq, hg⟩ := hi.piS y v n' off q h' h1 h2
        exact ⟨qv, t, by rw [ValEnv.set_ne _ _ (hne (by rw [hq]; rfl))]; exact hq, hg⟩
    opi := fun y i q h' h1 h2 => by
      by_cases hyt : y = decl.fvarId
      · subst hyt; rw [hlets.1, hv] at h2; cases h2
      · rw [ValEnv.set_ne _ _ hyt] at h1; exact hi.opi y i q h' h1 h2
  }

end

section
variable {sig : Sigs} {Δ : Env} {L : LetVals} {R OP : List FVarId}

theorem sim_reset_core
    {T : TMap} {rt : Expr} {decl : LetDecl .impure} {n : Nat} {p : FVarId}
    {h : Purity.impure = Purity.impure} {k k₂ : Code .impure} {mask : Mask} {rj f c : FVarId}
    {rjbn fbn cbn : Name} {us : Nat → FVarId × Name} (hv : decl.value = .reset n p h)
    (hmask : mask.size = n) (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k₂)
    (ih : SimGoal sig Δ L R OP (T.set decl.fvarId (some (p, f))) k k₂)
    : SimGoal sig Δ L R OP T (.let decl k)
      (.jp
        ⟨
          rj,
          rjbn,
          #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
          rt,
          k₂
        ⟩
        (.let ⟨c, cbn, uint8, .isShared p⟩
          (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)))) := by
  intro K ps J J' ρ ρ' tr Q hi hw
  have hbd
      : Code.binders (.jp
          ⟨
            rj,
            rjbn,
            #[
              ⟨decl.fvarId, decl.binderName, tobject, false⟩,
              ⟨f, fbn, uint8, false⟩
            ],
            rt,
            k₂
          ⟩
          (.let ⟨c, cbn, uint8, .isShared p⟩
            (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us))))
        = rj :: decl.fvarId :: f
          :: (Code.binders k₂
            ++ c
              :: (Code.binders (resetFastF p mask rj c us)
                ++ Code.binders (resetSlowF p mask rj c))) := by
    simp [Code.binders, mkIfF, Alts.binders]
  have hnd := hi.nd
  rw [hbd] at hnd
  have h1 := List.nodup_cons.1 hnd
  have h2 := List.nodup_cons.1 h1.2
  have h3 := List.nodup_cons.1 h2.2
  have h4 := List.nodup_append.1 h3.2
  have h5 := List.nodup_cons.1 h4.2.1
  have hout
      : ∀ z,
        z = rj ∨ z = decl.fvarId ∨ z = f ∨ z ∈ Code.binders k₂ ∨ z = c
            ∨ z ∈ Code.binders (resetFastF p mask rj c us)
          → z ∈ Code.binders (.jp
            ⟨
              rj,
              rjbn,
              #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
              rt,
              k₂
            ⟩
            (.let ⟨c, cbn, uint8, .isShared p⟩
              (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)))) := by
    intro z hz; rw [hbd]; rcases hz with h | h | h | h | h | h <;> simp [h]
  -- the input semantics
  simp only [impureWp_unfold] at hw
  rw [hv, LetValue.wp_reset] at hw
  obtain ⟨pc, hρp, ⟨hne, hn⟩, -, hk⟩ := hw
  have hpR : p ∉ R := hi.tok.1 p (by simp [hv, LetValue.rd, LetValue.fv])
  have hρ'p := hi.r1_eq (setsAfterW_let_fv (by simp [hv, LetValue.fv])) hpR hρp
  have hpc'
      : ∀ z
          ∈ Code.binders (.jp
            ⟨
              rj,
              rjbn,
              #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
              rt,
              k₂
            ⟩
            (.let ⟨c, cbn, uint8, .isShared p⟩
              (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)))),
        z ≠ p := fun z hz he =>
    hi.ofresh p (by rw [hρp]; rfl) (he ▸ hz)
  simp only [impureWp_unfold]
  intro Jj' hJj'
  have hcont
      : ∀ vt b, (b = false → vt = .ctor pc) → (b = true → vt = .erased) → Jj' tr [vt, .bool b] := by
    intro vt b h0 h1
    refine hJj' tr [vt, .bool b] rfl ⟨Val.hasTy_tobject vt, ⟨_, rfl⟩, trivial⟩ ?_
    simp only [ValEnv.bindAll_cons, ValEnv.bindAll_nil_left]
    refine ih _ _ J (J'.set rj Jj') _ _ tr Q
      (ImpureInv.reset hi hv hρp hne h0 h1
        (fun z hz => hout z (.inr (.inr (.inr (.inl hz)))))
        h4.1 hbk (hout f (.inr (.inr (.inl rfl))))
        (fun hf => h3.1 (List.mem_append_left _ hf))
        (fun ht => h2.1 (List.mem_cons_of_mem _ (List.mem_append_left _ ht)))
        (fun he => h2.1 (he ▸ List.mem_cons_self))
        (hout rj (.inl rfl)))
      hk
  rw [LetValue.wp_isShared]
  refine ⟨pc, hρ'p, hne, fun b => ⟨⟨_, rfl⟩, ?_⟩⟩
  refine wp_mkIf (b := b) (by simp) (fun hb => ?_) (fun hb => ?_)
  · apply wp_resetSlowF
    simp only [impureWp_unfold, ValEnv.evalArgs, List.mapM_cons, List.mapM_nil, ValEnv.evalArg,
      ValEnv.set_same, Option.bind_eq_bind, Option.bind_some, Option.pure_def, JEnv.set, ite_true]
    exact hcont .erased b (fun h => by simp [hb] at h) (fun _ => rfl)
  · have hpc : p ≠ c := fun he => hpc' c (hout c (.inr (.inr (.inr (.inr (.inl rfl)))))) he.symm
    refine wp_resetFastF (pv := .ctor pc) (cv := .bool b) mask.size (Nat.le_refl _) _
      (by rw [ValEnv.set_ne _ _ hpc]; exact hρ'p) (by simp)
      (fun idx hidx hm => ⟨?_, ?_, ?_⟩)
      ?_
    · simp only [Val.getObj?]; rw [List.getElem?_eq_getElem (by omega)]; rfl
    · exact hpc' _ (hout _ (.inr (.inr (.inr (.inr (.inr (fastFold_binders _ idx hidx hm)))))))
    · exact fun he => h5.1 (List.mem_append_left _ (he ▸ fastFold_binders _ idx hidx hm))
    · simp only [JEnv.set, ite_true]
      exact hcont _ b (fun _ => rfl) (fun h => by simp [hb] at h)

/-- The `reset` rule. -/
theorem sim_reset
    {T : TMap} {rt : Expr} {suf suf' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    {mask : Mask} {decl : LetDecl .impure} {n : Nat} {p : FVarId}
    {h : Purity.impure = Purity.impure} {k k₂ : Code .impure} {rj f c : FVarId}
    {rjbn fbn cbn : Name} {us : Nat → FVarId × Name}
    (hs : ESuf L p suf suf' zs) (hmask : MaskOk n mask zs) (hv : decl.value = .reset n p h)
    (hbk : ∀ z ∈ Code.binders k, z ∈ Code.binders k₂)
    (ih : SimGoal sig Δ L R OP (T.set decl.fvarId (some (p, f))) k k₂)
    : SimGoal sig Δ L R OP T (suf.foldr attachCodeDecl (.let decl k))
      (suf'.foldr attachCodeDecl
        (.jp
          ⟨
            rj,
            rjbn,
            #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
            rt,
            k₂
          ⟩
          (.let ⟨c, cbn, uint8, .isShared p⟩
            (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us))))) :=
  sim_esuf (sim_reset_core hv hmask.1 hbk ih) hs

end

end Lean.Compiler.LCNF.ERSpec
