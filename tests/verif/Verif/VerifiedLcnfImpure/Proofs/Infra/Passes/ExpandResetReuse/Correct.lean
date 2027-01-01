module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureMain
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Main
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.ImpureSimReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedMain
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.WF
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Syn
import all Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
The instructions that `expandResetReuse` inserts keep the calls without arguments, the output
keeps the names, parameters and types of the declarations (`listRel_declOut_map`), and
`expandResetReuse` preserves `Decl.IndicesInBounds` (when resets have `n ≤ UInt32.size`) and
`CoalSpec.Decl.DecsDead`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem

/-! ## Nullary calls -/

/-- The instructions that `expandResetReuse` inserts are not calls. -/
theorem inserted_nullaryIn (P : Name → Prop) : Inserted (fun _ => True) (Head.NullaryIn P) where
  jpTy _ := trivial
  casesTy _ := trivial
  mkIf _ _ _ _ := trivial
  reuse _ _ := ⟨fun _ _ _ _ _ hv => (nomatch hv), fun _ _ _ => trivial⟩
  reset _ _ _ _ _ _ _ _ := trivial
  isShared _ _ _ _ _ _ hv := nomatch hv
  oproj _ _ _ _ _ _ _ hv := nomatch hv
  sset _ _ := trivial

/-! ## Preservation of `IndicesInBounds` -/

private theorem reuseFastF_indicesInBounds
    (L : LetVals) (t : FVarId) (info : CtorInfo) (u : Bool) (xs : Array (Arg .impure))
    (rjp p : FVarId)
    : Code.IndicesInBounds (reuseFastF L t info u xs rjp p) := by
  have : ∀ n,
      Code.IndicesInBounds
        ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
          if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ⟨trivial, ih⟩
      · exact ih
  simp only [ERSpec.reuseFastF]
  split
  · exact ⟨trivial, this _⟩
  · exact this _

private theorem resetSlowF_indicesInBounds (p : FVarId) (mask : Mask) (rj c : FVarId)
    : Code.IndicesInBounds (resetSlowF p mask rj c) := by
  have : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      Code.IndicesInBounds code → Code.IndicesInBounds (l.foldl resetSlowStep code) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih =>
      intro code h
      apply ih
      cases a with
      | none => exact h
      | some f => exact ⟨trivial, h⟩
  unfold ERSpec.resetSlowF
  rw [← Array.foldl_toList]
  exact this _ _ ⟨trivial, trivial⟩

private theorem resetFastF_indicesInBounds
    (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name)
    (hsz : mask.size ≤ UInt32.size)
    : Code.IndicesInBounds (resetFastF p mask rj c us) := by
  have : ∀ n, n ≤ mask.size →
      Code.IndicesInBounds
        ((List.range n).foldl (resetFastStep p mask us) (.jmp rj #[.fvar p, .fvar c])) := by
    intro n hn
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [range_foldl_succ]
      unfold resetFastStep
      split
      · exact ih (by omega)
      · exact ⟨by simp [Head.IndicesInBounds]; omega, trivial, ih (by omega)⟩
  exact this mask.size (Nat.le_refl _)

private theorem esuf_indicesInBounds
    {L : LetVals} {p : FVarId} {ds ds' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p ds ds' zs) (hd : ∀ d ∈ ds, DeclAllH Head.IndicesInBounds d)
    : ∀ d ∈ ds', DeclAllH Head.IndicesInBounds d := by
  induction h with
  | nil => exact hd
  | proj _ _ ih | keep _ _ ih =>
    intro d hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hd _ List.mem_cons_self
    · exact ih (fun d h => hd d (List.mem_cons_of_mem _ h)) d hd'
  | erase _ _ _ ih =>
    intro d hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · split at hd'
      · simp at hd'
      · simp only [List.mem_singleton] at hd'
        subst hd'
        exact ⟨trivial, fun _ he => nomatch he⟩
    · exact ih (fun d h => hd d (List.mem_cons_of_mem _ h)) d hd'

theorem Code.ERT.indicesInBounds
    {L : LetVals} {T : TMap} {rt : Expr} {c c' : Code .impure} (h : Code.ERT L T rt c c')
    : Code.IndicesInBounds c → Code.ResetsInBounds c → Code.IndicesInBounds c' := by
  induction h using
    Code.ERT.rec
      (motive_2 := fun _ _ as as' _ =>
        Alts.IndicesInBounds as → Alts.ResetsInBounds as → Alts.IndicesInBounds as') with
  | decT _ _ _ ih => exact fun hib hrb => ⟨trivial, ih hib.2 hrb.2⟩
  | @reuseT T rt t p f decl info u xs h k sets k₀ b' rjp bn a abn hv _ hcol _ ihb =>
    intro hib hrb
    obtain ⟨hk, hsets⟩ := collectF_props decl.fvarId k
    rw [hcol] at hk hsets
    simp only at hk hsets
    subst hk
    obtain ⟨-, hkib⟩ := hib
    obtain ⟨-, hkrb⟩ := hrb
    rw [attachCodeDecls_eq_foldr] at hkib hkrb
    replace hkib := (allH_attach _ _).1 hkib
    replace hkrb := (allH_attach _ _).1 hkrb
    refine (Code.all_jp _ _).2
      ⟨trivial, ?_, (allH_mkIfF ..).2 ⟨trivial, ⟨trivial, ?_⟩, reuseFastF_indicesInBounds ..⟩⟩
    · apply ihb
      · rw [attachCodeDecls_eq_foldr]
        refine (allH_attach _ _).2 ⟨fun d hd => hkib.1 d ?_, hkib.2⟩
        simp only [partitionF, Array.toList_filter, List.mem_filter] at hd
        exact hd.1
      · rw [attachCodeDecls_eq_foldr]
        refine (allH_attach _ _).2 ⟨fun d hd => hkrb.1 d ?_, hkrb.2⟩
        simp only [partitionF, Array.toList_filter, List.mem_filter] at hd
        exact hd.1
    · rw [attachCodeDecls_eq_foldr]
      refine (allH_attach _ _).2 ⟨fun d hd => ?_, trivial⟩
      simp only [remapSetsF, partitionF, Array.toList_map, Array.toList_filter, List.mem_map,
          List.mem_filter]
        at hd
      obtain ⟨d₀, ⟨hd₀, -⟩, rfl⟩ := hd
      have hH := (hkib.1 d₀ hd₀).1
      have := hsets d₀ hd₀
      cases d₀ with
      | oset => exact ⟨trivial, fun _ he => nomatch he⟩
      | uset => exact ⟨hH, fun _ he => nomatch he⟩
      | sset => exact ⟨hH, fun _ he => nomatch he⟩
      | _ => simp [IsSet] at this
  | @reset _ _ _ _ _ _ _ n _ _ _ _ _ _ _ _ _ _ _ hsuf hmask hv _ ihk =>
    intro hib hrb
    obtain ⟨hds, -, hkib⟩ := (allH_attach _ _).1 hib
    obtain ⟨-, hlet, hkrb⟩ := (allH_attach _ _).1 hrb
    have hn : n ≤ UInt32.size := by
      simp only [Head.lift_let, Head.ResetsInBounds, hv] at hlet
      exact hlet
    exact (allH_attach _ _).2 ⟨
      esuf_indicesInBounds hsuf hds,
      (Code.all_jp _ _).2 ⟨
        trivial,
        ihk hkib hkrb,
        trivial,
        (allH_mkIfF ..).2 ⟨trivial, resetSlowF_indicesInBounds ..,
          resetFastF_indicesInBounds _ _ _ _ _ (hmask.1 ▸ hn)⟩
      ⟩
    ⟩
  | jp _ _ ihb ihk => exact fun hib hrb => ⟨trivial, ihb hib.2.1 hrb.2.1, ihk hib.2.2 hrb.2.2⟩
  | cases _ ih => exact fun hib hrb => ⟨trivial, ih hib.2 hrb.2⟩
  | ctorAlt _ _ ihk iha hib hrb | default _ _ ihk iha hib hrb =>
    exact ⟨ihk hib.1 hrb.1, iha hib.2 hrb.2⟩
  | nil => trivial
  | jmp | ret | retValues | unreach => exact fun _ _ => trivial
  | _ => rename_i ih; exact fun hib hrb => ⟨hib.1, ih hib.2 hrb.2⟩

theorem DeclOut.indicesInBounds
    {L : LetVals} {decl decl' : Decl .impure} (h : DeclOut L decl decl')
    (hib : Decl.IndicesInBounds decl) (hrb : Decl.ResetsInBounds decl)
    : Decl.IndicesInBounds decl' := by
  obtain ⟨v, rfl, hv⟩ := h
  refine Decl.All.of_value (fun c' hc' => ?_) hib
  simp only at hc'
  subst hc'
  cases hc : decl.value with
  | extern e => rw [hc] at hv; cases hv
  | code c =>
    rw [hc] at hv
    obtain ⟨c'', he, hc', -⟩ := hv
    cases he
    refine ⟨c, rfl, fun hibc => ?_⟩
    rcases hc' with rfl | hc'
    · exact hibc
    · exact hc'.indicesInBounds hibc (Decl.all_iff.1 hrb c hc)

/-! ## Preservation of `CoalSpec.Decl.DecsDead` -/

private theorem decsDead_attach_noDec {k : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, (∀ y n c pe o h, d ≠ .dec y n c pe o h) ∧ ∀ fd, d ≠ .jp fd)
        → (CoalSpec.Code.DecsDead (ds.foldr attachCodeDecl k) ↔ CoalSpec.Code.DecsDead k)
  | [], _ => Iff.rfl
  | d :: ds, h => by
    have ih := decsDead_attach_noDec (k := k) (ds := ds) fun d' hd' => h d' (.tail _ hd')
    obtain ⟨hndec, hnjp⟩ := h d (.head _)
    cases d with
    | dec => exact absurd rfl (hndec _ _ _ _ _ _)
    | jp => exact absurd rfl (hnjp _)
    | «fun» _ hf => cases hf
    | _ => simp only [List.foldr_cons, attachCodeDecl, CoalSpec.Code.DecsDead, ih]

private theorem esuf_noDec_src
    {L : LetVals} {p : FVarId} {suf suf' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)} (h : ESuf L p suf suf' zs)
    : ∀ d ∈ suf, (∀ y n c pe o hh, d ≠ .dec y n c pe o hh) ∧ ∀ fd, d ≠ .jp fd := fun d hd => by
  rcases h.mem d hd with ⟨decl, rfl⟩ | ⟨z, n, c, pe, rfl⟩ <;> simp

private theorem esuf_noDec_dst
    {L : LetVals} {p : FVarId} {suf suf' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)} (h : ESuf L p suf suf' zs)
    : ∀ d ∈ suf', (∀ y n c pe o hh, d ≠ .dec y n c pe o hh) ∧ ∀ fd, d ≠ .jp fd := by
  induction h with
  | nil => simp
  | proj hP _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · cases d <;> simp_all [IsProj]
    · exact ih d hd
  | keep _ _ ih =>
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · simp
    · exact ih d hd
  | erase _ _ _ ih =>
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · split at hd
      · simp at hd
      · simp only [List.mem_singleton] at hd; subst hd; simp
    · exact ih d hd

private theorem isSet_noDec {d : CodeDecl .impure} (h : IsSet d)
    : (∀ y n c pe o hh, d ≠ .dec y n c pe o hh) ∧ ∀ fd, d ≠ .jp fd := by
  cases d <;> simp_all [IsSet]

private theorem reuseSlowF_decsDead
    (decl : LetDecl .impure) (info : CtorInfo) (xs : Array (Arg .impure)) (rjp a : FVarId)
    (abn : Name) {sets : Array (CodeDecl .impure)} (hs : ∀ d ∈ sets.toList, IsSet d)
    : CoalSpec.Code.DecsDead (reuseSlowF decl info xs rjp a abn sets) := by
  unfold reuseSlowF
  simp only [CoalSpec.Code.DecsDead]
  rw [attachCodeDecls_eq_foldr,
    decsDead_attach_noDec (fun d hd => isSet_noDec (remapSetsF_isSet hs d hd))]
  trivial

private theorem reuseFastF_decsDead
    (L : LetVals) (t : FVarId) (info : CtorInfo) (u : Bool) (xs : Array (Arg .impure))
    (rjp p : FVarId)
    : CoalSpec.Code.DecsDead (reuseFastF L t info u xs rjp p) := by
  have : ∀ n,
      CoalSpec.Code.DecsDead
        ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
          if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ih
      · exact ih
  unfold ERSpec.reuseFastF
  split
  · exact this _
  · exact this _

private theorem resetSlowF_decsDead
    (p : FVarId) (mask : Mask) (rj c : FVarId) (hpc : p ≠ c)
    : CoalSpec.Code.DecsDead (resetSlowF p mask rj c) := by
  have : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      CoalSpec.Code.DecsDead code → CoalSpec.Code.DecsDead (l.foldl resetSlowStep code) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih =>
      intro code h
      apply ih
      cases a with
      | none => exact h
      | some f => exact h
  unfold ERSpec.resetSlowF
  rw [← Array.foldl_toList]
  refine this _ _ ⟨fun hfv => ?_, trivial⟩
  simp [Code.fv] at hfv
  exact hpc hfv

private theorem resetFastStep_loop_props
    (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name)
    : ∀ n,
      let code := (List.range n).foldl (resetFastStep p mask us) (.jmp rj #[.fvar p, .fvar c])
      (∀ x, Code.fv code x → x = p ∨ x = c)
        ∧ (∀ idx < n, mask[idx]!.isSome = false → (us idx).1 ∈ Code.binders code)
        ∧ ((∀ idx < n, mask[idx]!.isSome = false → (us idx).1 ≠ p ∧ (us idx).1 ≠ c)
            → CoalSpec.Code.DecsDead code)
  | 0 => ⟨
      fun x hx => by
        simp [Code.fv] at hx
        rcases hx with rfl | rfl <;> simp,
      fun _ h => by omega,
      fun _ => trivial
    ⟩
  | n + 1 => by
    obtain ⟨hfv, hb, hdd⟩ := resetFastStep_loop_props p mask rj c us n
    dsimp only at hfv hb hdd ⊢
    rw [range_foldl_succ]
    generalize (List.range n).foldl (resetFastStep p mask us) _ = code at hfv hb hdd ⊢
    unfold resetFastStep
    by_cases hm : mask[n]!.isSome = true
    · simp only [hm, ↓ reduceIte]
      refine ⟨hfv, fun idx hidx hmn => ?_, fun hu => hdd fun idx hidx => hu idx (by omega)⟩
      have hne : idx ≠ n := by rintro rfl; rw [hm] at hmn; cases hmn
      exact hb idx (by omega) hmn
    · have hmn : mask[n]!.isSome = false := Bool.eq_false_iff.2 hm
      simp only [hmn, Bool.false_eq_true, ↓ reduceIte]
      refine ⟨fun x hx => ?_, fun idx hidx hmi => ?_, fun hu => ?_⟩
      · grind [Code.fv, LetValue.fv]
      · simp only [Code.binders, List.mem_cons]
        by_cases he : idx = n
        · exact .inl (by subst he; rfl)
        · exact .inr (hb idx (by omega) hmi)
      · obtain ⟨hup, huc⟩ := hu n (Nat.lt_succ_self n) hmn
        refine ⟨fun h => ?_, hdd fun idx hidx => hu idx (by omega)⟩
        rcases hfv _ h with h1 | h1
        · exact hup h1
        · exact huc h1

private theorem fv_attach_sub {X : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, declVB d = declB d)
        → ∀ x, Code.fv X x → x ∈ ds.flatMap declB ∨ Code.fv (ds.foldr attachCodeDecl X) x
  | [], _, _, hx => .inr hx
  | d :: ds, h, x, hx => by
    rcases fv_attach_sub (fun d' hd' => h d' (.tail _ hd')) x hx with hm | hfv
    · exact .inl (List.mem_append_right _ hm)
    · by_cases hxd : x ∈ declVB d
      · rw [h d (.head _)] at hxd
        exact .inl (List.mem_append_left _ hxd)
      · exact .inr ((fv_attach1 d _ x).2 (.inr ⟨hxd, hfv⟩))

private theorem nodup_swap_append {α : Type} {a b c : List α}
    (h : (a ++ (b ++ c)).Nodup) : ((b ++ a) ++ c).Nodup := by
  have hp : ((b ++ a) ++ c).Perm (a ++ (b ++ c)) := by
    rw [← List.append_assoc]
    exact (List.perm_append_comm (l₁ := b) (l₂ := a)).append_right c
  exact hp.nodup_iff.2 h

theorem Code.ERT.decsDead
    {L : LetVals} {T : TMap} {rt : Expr} {c c' : Code .impure} (h : Code.ERT L T rt c c')
    : ∀ B : List FVarId,
      Code.ReuseNP L c
        → (∀ x, Code.fv c x → x ∈ B)
        → (B ++ Code.binders c').Nodup
        → (∀ t p f, T t = some (p, f) → f ∉ B ∧ f ∉ Code.binders c)
        → CoalSpec.Code.DecsDead c
        → CoalSpec.Code.DecsDead c' := by
  induction h using
    Code.ERT.rec
      (motive_2 := fun T _ as as' _ =>
        ∀ B : List FVarId,
          Alts.ReuseNP L as
            → (∀ x, Alts.fv as x → x ∈ B)
            → (B ++ Alts.binders as').Nodup
            → (∀ t p f, T t = some (p, f) → f ∉ B ∧ f ∉ Alts.binders as)
            → CoalSpec.Alts.DecsDead as
            → CoalSpec.Alts.DecsDead as') with
  | decT _ _ _ ih =>
    intro B hok hB hnd hF hdd
    refine ih B hok.2 (fun x hx => hB x (.inr hx)) hnd (fun t' p' f' hT' => ?_) hdd.2
    simp only [TMap.set] at hT'
    split at hT'
    · cases hT'
    · exact hF t' p' f' hT'
  | @dec T rt y n ch pe o k k' hh hTy hk ih =>
    intro B hok hB hnd hF hdd
    refine ⟨fun hfv => ?_, ih B hok.2 (fun x hx => hB x (.inr hx)) hnd hF hdd.2⟩
    rcases (hk.free hok.2).1 y hfv with hfv0 | ⟨t, p, hT⟩
    · exact hdd.1 hfv0
    · exact (hF t p y hT).1 (hB y (.inl rfl))
  | @reuseT T rt t p f decl info u xs hh k sets k₀ b' rjp bn a abn hv hT hcol hb ihb =>
    intro B hok hB hnd hF hdd
    obtain ⟨hk, hsets⟩ := collectF_props decl.fvarId k
    rw [hcol] at hk hsets
    simp only at hk hsets
    subst hk
    have hnec : ∀ d ∈ (partitionF L p sets).2.toList, d ∈ sets.toList := by
      intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact hd.1
    have hself : ∀ d ∈ (partitionF L p sets).1.toList, d ∈ sets.toList := by
      intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact hd.1
    have hsets_nd : ∀ d ∈ sets.toList, (∀ y n c pe o h', d ≠ .dec y n c pe o h') ∧ ∀ fd, d ≠ .jp fd :=
      fun d hd => isSet_noDec (hsets d hd)
    have hnec_nd : ∀ d ∈ (partitionF L p sets).2.toList,
        (∀ y n c pe o h', d ≠ .dec y n c pe o h') ∧ ∀ fd, d ≠ .jp fd :=
      fun d hd => hsets_nd d (hnec d hd)
    have hdd_k₀ : CoalSpec.Code.DecsDead k₀ := by
      rw [CoalSpec.Code.DecsDead, attachCodeDecls_eq_foldr, decsDead_attach_noDec hsets_nd] at hdd
      exact hdd
    have hdd_nec : CoalSpec.Code.DecsDead (attachCodeDecls (partitionF L p sets).2 k₀) := by
      rw [attachCodeDecls_eq_foldr, decsDead_attach_noDec hnec_nd]
      exact hdd_k₀
    have hok_nec : Code.ReuseNP L (attachCodeDecls (partitionF L p sets).2 k₀) := by
      have hk' := hok.2
      rw [attachCodeDecls_eq_foldr] at hk' ⊢
      obtain ⟨hds, hk₀⟩ := (allH_attach _ _).1 hk'
      exact (allH_attach _ _).2 ⟨fun d hd => hds d (hnec d hd), hk₀⟩
    have hB_nec : ∀ x, Code.fv (attachCodeDecls (partitionF L p sets).2 k₀) x → x ∈ decl.fvarId :: B := by
      intro x hx
      by_cases he : x = decl.fvarId
      · exact he ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (hB x (.inr ⟨he, ?_⟩))
        rw [attachCodeDecls_eq_foldr,
            fv_attach_nobind _ (fun d hd => (hsets d (hnec d hd)).binds.1)] at hx
        rw [attachCodeDecls_eq_foldr,
            fv_attach_nobind _ (fun d hd => (hsets d hd).binds.1)]
        exact hx.imp (fun ⟨d, hd, h⟩ => ⟨d, hnec d hd, h⟩) id
    have hnd_b : ((decl.fvarId :: B) ++ Code.binders b').Nodup := by
      simp only [Code.binders, List.cons_append, List.append_assoc] at hnd
      have hsub : (B ++ (decl.fvarId :: Code.binders b')).Sublist
          (B ++ rjp :: decl.fvarId :: (Code.binders b' ++ Code.binders (mkIfF f uint8 rt
            (reuseSlowF decl info xs rjp a abn (partitionF L p sets).1)
            (reuseFastF L t info u xs rjp p)))) := by
        refine List.Sublist.append_left ?_ B
        exact List.Sublist.cons rjp (List.Sublist.cons_cons decl.fvarId (List.sublist_append_left _ _))
      exact (List.perm_middle.nodup_iff).1 (hsub.nodup hnd)
    have hF_nec : ∀ t' p' f', T.set t none t' = some (p', f') →
        f' ∉ decl.fvarId :: B ∧ f' ∉ Code.binders (attachCodeDecls (partitionF L p sets).2 k₀) := by
      intro t' p' f' hT'
      simp only [TMap.set] at hT'
      split at hT'
      · cases hT'
      · obtain ⟨h1, h2⟩ := hF t' p' f' hT'
        simp only [Code.binders, List.mem_cons, not_or] at h2
        rw [(sets_props hsets k₀).1] at h2
        rw [(sets_props (fun d hd => hsets d (hnec d hd)) k₀).1]
        exact ⟨by simp [h1, h2.1], h2.2⟩
    refine ⟨ihb (decl.fvarId :: B) hok_nec hB_nec hnd_b hF_nec hdd_nec, ?_⟩
    simp only [mkIfF, CoalSpec.Code.DecsDead, CoalSpec.Alts.DecsDead]
    exact ⟨reuseFastF_decsDead .., reuseSlowF_decsDead _ _ _ _ _ _ (fun d hd => hsets d (hself d hd)), trivial⟩
  | @let_ _ _ decl k k' _ _ _ ih =>
    intro B hok hB hnd hF hdd
    have hnd' : ((decl.fvarId :: B) ++ Code.binders k').Nodup := by
      simp only [Code.binders] at hnd
      exact (List.perm_middle.nodup_iff).1 hnd
    exact ih (decl.fvarId :: B) hok.2
      (fun x hx => by
        by_cases he : x = decl.fvarId
        · exact he ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hB x (.inr ⟨he, hx⟩)))
      hnd'
      (fun t p f hT => by
        obtain ⟨h1, h2⟩ := hF t p f hT
        simp only [Code.binders, List.mem_cons, not_or] at h2
        exact ⟨by simp [h1, h2.1], h2.2⟩)
      hdd
  | @letValues _ _ ps f as k k' _ _ ih =>
    intro B hok hB hnd hF hdd
    have hnd' : ((ps.toList.map (·.fvarId) ++ B) ++ Code.binders k').Nodup := by
      simp only [Code.binders] at hnd
      exact nodup_swap_append hnd
    exact ih (ps.toList.map (·.fvarId) ++ B) hok.2
      (fun x hx => by
        by_cases hm : x ∈ ps.toList.map (·.fvarId)
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (hB x (.inr ⟨hm, hx⟩)))
      hnd'
      (fun t p f' hT => by
        obtain ⟨h1, h2⟩ := hF t p f' hT
        simp only [Code.binders, List.mem_append, not_or] at h2
        exact ⟨by simp [h1, h2.1], h2.2⟩)
      hdd
  | @reset T rt suf suf' zs mask decl n p hh k k₂ rj rjbn f fbn c cbn us hsuf hmask hv hk ihk =>
    intro B hok hB hnd hF hdd
    have hsuf_nd := esuf_noDec_src hsuf
    have hsuf'_nd := esuf_noDec_dst hsuf
    have hdd_k : CoalSpec.Code.DecsDead k := by
      rw [decsDead_attach_noDec hsuf_nd] at hdd
      exact hdd
    have hok_k : Code.ReuseNP L k := ((allH_attach _ _).1 hok).2.2
    have hsuf_vb : ∀ d ∈ suf, declVB d = declB d := fun d hd => by
      rcases hsuf.mem d hd with ⟨ld, rfl⟩ | ⟨z, m, ch, pe, rfl⟩ <;> rfl
    let B_suf := suf.flatMap declB ++ B
    have hB_let : ∀ x, Code.fv (.let decl k) x → x ∈ B_suf := fun x hx => by
      rcases fv_attach_sub hsuf_vb x hx with hm | hfv
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (hB x hfv)
    have hpB : p ∈ B_suf := hB_let p (by simp [Code.fv, hv, LetValue.fv])
    have hnd_all : (B_suf ++ (rj :: decl.fvarId :: f :: Code.binders k₂
        ++ c :: Code.binders (resetFastF p mask rj c us))).Nodup := by
      rw [binders_attach, hsuf.declB] at hnd
      simp only [Code.binders, binders_mkIfF, resetSlowF_binders, List.append_nil,
        List.map_cons, List.map_nil, List.cons_append, List.append_assoc] at hnd ⊢
      exact nodup_swap_append hnd
    have hpc : p ≠ c := by
      rintro rfl
      have := (List.nodup_append.1 hnd_all).2.2 p hpB p (by simp)
      exact this rfl
    obtain ⟨-, hfb_fast, hdd_fast⟩ := resetFastStep_loop_props p mask rj c us mask.size
    have hfast : CoalSpec.Code.DecsDead (resetFastF p mask rj c us) := by
      apply hdd_fast
      intro idx hidx hmn
      have hum : (us idx).1 ∈ Code.binders (resetFastF p mask rj c us) := hfb_fast idx hidx hmn
      refine ⟨?_, ?_⟩
      · rintro he
        have := (List.nodup_append.1 hnd_all).2.2 p hpB (us idx).1 (by simp [hum])
        exact this he.symm
      · have hnd_c : (c :: Code.binders (resetFastF p mask rj c us)).Nodup := by
          have hsub : (c :: Code.binders (resetFastF p mask rj c us)).Sublist
              (B_suf ++ (rj :: decl.fvarId :: f :: Code.binders k₂
                ++ c :: Code.binders (resetFastF p mask rj c us))) := by
            refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
            exact List.sublist_append_right _ _
          exact hsub.nodup hnd_all
        rintro he
        exact (List.nodup_cons.1 hnd_c).1 (he ▸ hum)
    have hnd_k₂ : ((decl.fvarId :: B_suf) ++ Code.binders k₂).Nodup := by
      have hsub : (B_suf ++ (decl.fvarId :: Code.binders k₂)).Sublist
          (B_suf ++ (rj :: decl.fvarId :: f :: Code.binders k₂
            ++ c :: Code.binders (resetFastF p mask rj c us))) := by
        refine List.Sublist.append_left ?_ B_suf
        simp only [List.cons_append]
        exact List.Sublist.cons rj (List.Sublist.cons_cons decl.fvarId
          (List.Sublist.cons f (List.sublist_append_left _ _)))
      exact (List.perm_middle.nodup_iff).1 (hsub.nodup hnd_all)
    have hf_not : f ∉ decl.fvarId :: B_suf ∧ f ∉ Code.binders k₂ := by
      have hsub : (B_suf ++ (decl.fvarId :: f :: Code.binders k₂)).Sublist
          (B_suf ++ (rj :: decl.fvarId :: f :: Code.binders k₂
            ++ c :: Code.binders (resetFastF p mask rj c us))) := by
        refine List.Sublist.append_left ?_ B_suf
        simp only [List.cons_append]
        exact List.Sublist.cons rj (List.Sublist.cons_cons decl.fvarId
          (List.Sublist.cons_cons f (List.sublist_append_left _ _)))
      have hnd_f := hsub.nodup hnd_all
      obtain ⟨-, hnd_r, hdisj⟩ := List.nodup_append.1 hnd_f
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_r
      refine ⟨?_, hnd_r.2.1⟩
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hnd_r.1.1, fun hm => hdisj f hm f (by simp) rfl⟩
    have hdd_k₂ : CoalSpec.Code.DecsDead k₂ := by
      refine ihk (decl.fvarId :: B_suf) hok_k
        (fun x hx => by
          by_cases he : x = decl.fvarId
          · exact he ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hB_let x (.inr ⟨he, hx⟩)))
        hnd_k₂ (fun t' p' f' hT' => ?_) hdd_k
      simp only [TMap.set] at hT'
      split at hT'
      · cases hT'
        exact ⟨hf_not.1, fun hm => hf_not.2 (hk.binders_sub f hm)⟩
      · obtain ⟨h1, h2⟩ := hF t' p' f' hT'
        rw [binders_attach] at h2
        simp only [Code.binders, List.mem_append, List.mem_cons, not_or] at h2
        exact ⟨by simp [B_suf, h1, h2.1, h2.2.1], h2.2.2⟩
    rw [decsDead_attach_noDec hsuf'_nd]
    simp only [CoalSpec.Code.DecsDead, mkIfF, CoalSpec.Alts.DecsDead]
    exact ⟨hdd_k₂, hfast, resetSlowF_decsDead p mask rj c hpc, trivial⟩
  | @jp _ _ j bn ps ty b b' k k' _ _ ihb ihk =>
    intro B hok hB hnd hF hdd
    have hnd_b : ((ps.toList.map (·.fvarId) ++ B) ++ Code.binders b').Nodup := by
      simp only [Code.binders, List.cons_append, List.append_assoc] at hnd
      have hsub : (B ++ (ps.toList.map (·.fvarId) ++ Code.binders b')).Sublist
          (B ++ j :: (ps.toList.map (·.fvarId) ++ (Code.binders b' ++ Code.binders k'))) := by
        refine List.Sublist.append_left ?_ B
        exact List.Sublist.cons j (List.Sublist.append_left (List.sublist_append_left _ _) _)
      exact nodup_swap_append (hsub.nodup hnd)
    have hnd_k : (B ++ Code.binders k').Nodup := by
      simp only [Code.binders, List.cons_append, List.append_assoc] at hnd
      have hsub : (B ++ Code.binders k').Sublist
          (B ++ j :: (ps.toList.map (·.fvarId) ++ (Code.binders b' ++ Code.binders k'))) := by
        refine List.Sublist.append_left ?_ B
        exact List.Sublist.cons j (List.Sublist.trans (List.sublist_append_right _ _)
          (List.sublist_append_right _ _))
      exact hsub.nodup hnd
    refine ⟨ihb (ps.toList.map (·.fvarId) ++ B) hok.2.1
        (fun x hx => by
          by_cases hm : x ∈ ps.toList.map (·.fvarId)
          · exact List.mem_append_left _ hm
          · exact List.mem_append_right _ (hB x (.inl ⟨hm, hx⟩)))
        hnd_b (fun t p f hT => by
          obtain ⟨h1, h2⟩ := hF t p f hT
          simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append, not_or] at h2
          exact ⟨by simp [h1, h2.2.1.1], h2.2.1.2⟩) hdd.1,
      ihk B hok.2.2 (fun x hx => hB x (.inr hx)) hnd_k (fun t p f hT => by
        obtain ⟨h1, h2⟩ := hF t p f hT
        simp only [Code.binders, List.cons_append, List.mem_cons, List.mem_append, not_or] at h2
        exact ⟨h1, h2.2.2⟩) hdd.2⟩
  | cases _ ih =>
    intro B hok hB hnd hF hdd
    exact ih B hok.2 (fun x hx => hB x (.inr hx)) hnd hF hdd
  | ctorAlt _ _ ihk iha B hok hB hnd hF hdd | default _ _ ihk iha B hok hB hnd hF hdd =>
    simp only [Alts.binders] at hnd
    have hnd1 : (B ++ Code.binders _).Nodup :=
      (List.Sublist.append_left (List.sublist_append_left _ _) B).nodup hnd
    have hnd2 : (B ++ Alts.binders _).Nodup :=
      (List.Sublist.append_left (List.sublist_append_right _ _) B).nodup hnd
    exact ⟨
      ihk B hok.1 (fun x hx => hB x (.inl hx)) hnd1 (fun t p f hT => by
        obtain ⟨h1, h2⟩ := hF t p f hT
        simp only [Alts.binders, List.mem_append, not_or] at h2
        exact ⟨h1, h2.1⟩) hdd.1,
      iha B hok.2 (fun x hx => hB x (.inr hx)) hnd2 (fun t p f hT => by
        obtain ⟨h1, h2⟩ := hF t p f hT
        simp only [Alts.binders, List.mem_append, not_or] at h2
        exact ⟨h1, h2.2⟩) hdd.2
    ⟩
  | nil => intros; trivial
  | jmp | ret | retValues | unreach => intros; trivial
  | oset _ ih | uset _ ih | sset _ ih =>
    intro B hok hB hnd hF hdd
    exact ih B hok.2 (fun x hx => hB x (.inr (.inr hx))) hnd hF hdd
  | setTag _ ih | inc _ ih | del _ ih =>
    intro B hok hB hnd hF hdd
    exact ih B hok.2 (fun x hx => hB x (.inr hx)) hnd hF hdd

theorem DeclOut.decsDead
    {L : LetVals} {decl decl' : Decl .impure} (h : DeclOut L decl decl') (hwf : Decl.WF decl)
    (hl : ∀ c, decl.value = .code c → Code.LetsIn L c) (hdd : CoalSpec.Decl.DecsDead decl)
    : CoalSpec.Decl.DecsDead decl' := by
  obtain ⟨v, rfl, hv⟩ := h
  unfold CoalSpec.Decl.DecsDead at hdd ⊢
  cases hc : decl.value with
  | extern e => rw [hc] at hv; subst hv; trivial
  | code c =>
    rw [hc] at hv hdd
    obtain ⟨c', rfl, hc', hub⟩ := hv
    rcases hc' with rfl | hc'
    · exact hdd
    · have hcl := hwf.closed
      unfold Decl.Closed at hcl
      rw [hc] at hcl
      exact hc'.decsDead (Decl.paramIds decl) (Code.reuseNP_of_letsIn (hl c hc))
        hcl.1 (hub hwf.uniqueBinders) (fun _ _ _ h => by cases h) hdd

/-! ## Correctness -/

theorem listRel_declOut_map
    {L : LetVals} {β : Type}
    (g : Decl .impure → β) (hg : ∀ (d : Decl .impure) v, g { d with value := v } = g d)
    : ∀ {ds ds' : List (Decl .impure)}, AlphaEqv.ListRel (DeclOut L) ds ds' → ds'.map g = ds.map g
  | [], [], _ => rfl
  | d :: ds, d' :: ds', ⟨⟨v, he, _⟩, h⟩ => by
    simp only [List.map_cons, he, hg, listRel_declOut_map g hg h]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

end Lean.Compiler.LCNF.ERSpec
