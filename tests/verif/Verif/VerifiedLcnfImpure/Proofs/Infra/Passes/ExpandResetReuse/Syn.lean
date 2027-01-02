module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Basic

/-!
`expandResetReuse` preserves a condition on the instructions that holds of the instructions it
inserts (`Inserted`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem

section
variable {H : Head → Prop}

/-- `H` holds of the instruction `d` and of all instructions of its body, if it is a join point. -/
def DeclAllH (H : Head → Prop) (d : CodeDecl .impure) : Prop :=
  Head.lift H (attachCodeDecl d (.unreach default)) ∧ ∀ decl, d = .jp decl → Code.AllH H decl.value

theorem allH_attach1 (d : CodeDecl .impure) (k : Code .impure)
    : Code.AllH H (attachCodeDecl d k) ↔ DeclAllH H d ∧ Code.AllH H k := by
  cases d with
  | «fun» _ h => cases h
  | jp decl => simp [DeclAllH, attachCodeDecl, and_assoc]
  | _ => simp [DeclAllH, attachCodeDecl]

theorem allH_attach (k : Code .impure)
    : ∀ ds : List (CodeDecl .impure),
      Code.AllH H (ds.foldr attachCodeDecl k) ↔ (∀ d ∈ ds, DeclAllH H d) ∧ Code.AllH H k
  | [] => by simp
  | d :: ds => by
    simp only [List.foldr_cons, allH_attach1, allH_attach k ds, List.mem_cons, forall_eq_or_imp,
      and_assoc]

theorem allH_mkIfF (d : FVarId) (dt rt : Expr) (t e : Code .impure)
    : Code.AllH H (mkIfF d dt rt t e)
      ↔ Head.lift H (mkIfF d dt rt t e) ∧ Code.AllH H t ∧ Code.AllH H e := by
  simp [mkIfF, Cases.alts, Alt.getCode, and_comm]

end

/--
The condition `H` holds of the instructions that `expandResetReuse` inserts into code whose result
type satisfies `R`.
-/
structure Inserted (R : Expr → Prop) (H : Head → Prop) : Prop where
  jpTy : ∀ {j bn ps ty}, H (.jp j bn ps ty) → R ty
  casesTy : ∀ {tn rt d cs}, H (.cases tn rt d cs) → R rt
  mkIf : ∀ {rt}, R rt → ∀ d t e, Head.lift H (mkIfF d uint8 rt t e)
  /-- The allocation on the cold path of a `reuse`, and the join point for the code after it. -/
  reuse
    : ∀ {decl : LetDecl .impure} {t info u xs h},
      decl.value = .reuse t info u xs h → H (.let decl)
        → (∀ a abn, H (.let ⟨a, abn, decl.type, .ctor info xs⟩))
          ∧ ∀ {rt},
            R rt → ∀ j bn, H (.jp j bn #[⟨decl.fvarId, decl.binderName, decl.type, false⟩] rt)
  /-- The join point for the code after a `reset`. -/
  reset
    : ∀ {decl : LetDecl .impure} {n p h},
      decl.value = .reset n p h → H (.let decl)
        → ∀ {rt},
          R rt
            → ∀ j bn f fbn,
              H (.jp j bn #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩]
                rt)
  isShared : ∀ c cbn p, H (.let ⟨c, cbn, uint8, .isShared p⟩)
  oproj : ∀ u ubn i p, H (.let ⟨u, ubn, tobject, .oproj i p⟩)
  sset : ∀ {x i o y ty}, H (.sset x i o y ty) → ∀ a, H (.sset a i o y ty)
  oset : ∀ x i y, H (.oset x i y) := by intros; trivial
  uset : ∀ x i y, H (.uset x i y) := by intros; trivial
  setTag : ∀ x i, H (.setTag x i) := by intros; trivial
  inc : ∀ x n c p, H (.inc x n c p) := by intros; trivial
  dec : ∀ x n c p o, H (.dec x n c p o) := by intros; trivial
  del : ∀ x, H (.del x) := by intros; trivial
  jmp : ∀ j as, H (.jmp j as) := by intros; trivial

section
variable {R : Expr → Prop} {H : Head → Prop} {L : LetVals}

theorem Inserted.reuseFastF
    (I : Inserted R H) (t : FVarId) (info : CtorInfo) (u : Bool) (xs : Array (Arg .impure))
    (rjp p : FVarId)
    : Code.AllH H (reuseFastF L t info u xs rjp p) := by
  have : ∀ n,
      Code.AllH H
        ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
          if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code) := by
    intro n
    induction n with
    | zero => exact I.jmp _ _
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ⟨I.oset _ _ _, ih⟩
      · exact ih
  simp only [ERSpec.reuseFastF]
  split
  · exact ⟨I.setTag _ _, this _⟩
  · exact this _

theorem Inserted.resetFastF
    (I : Inserted R H) (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name)
    : Code.AllH H (resetFastF p mask rj c us) := by
  have : ∀ n,
      Code.AllH H
        ((List.range n).foldl (init := .jmp rj #[.fvar p, .fvar c]) fun code idx =>
          if mask[idx]!.isSome then
            code
          else
            .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩
              (.dec (us idx).1 1 true false none code)) := by
    intro n
    induction n with
    | zero => exact I.jmp _ _
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split
      · exact ih
      · exact ⟨I.oproj _ _ _ _, I.dec _ _ _ _ _, ih⟩
  exact this _

theorem Inserted.resetSlowF (I : Inserted R H) (p : FVarId) (mask : Mask) (rj c : FVarId)
    : Code.AllH H (resetSlowF p mask rj c) := by
  have : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      Code.AllH H code
        → Code.AllH H
          (l.foldl
            (fun code field? =>
              match field? with
              | some (fvarId, check, persistent) => .inc fvarId 1 check persistent code
              | none => code)
            code) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons z l ih =>
      intro code h
      cases z with
      | none => exact ih _ h
      | some f => exact ih _ ⟨I.inc _ _ _ _, h⟩
  unfold ERSpec.resetSlowF
  rw [← Array.foldl_toList]
  exact this _ _ ⟨I.dec _ _ _ _ _, I.jmp _ _⟩

theorem ESuf.allH
    (I : Inserted R H)
    {L : LetVals} {p : FVarId} {ds ds' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p ds ds' zs) (hd : ∀ d ∈ ds, DeclAllH H d)
    : ∀ d ∈ ds', DeclAllH H d := by
  induction h with
  | nil => exact hd
  | proj _ _ ih =>
    intro d hd'
    rcases List.mem_cons.1 hd' with rfl | hd'
    · exact hd _ List.mem_cons_self
    · exact ih (fun d h => hd d (List.mem_cons_of_mem _ h)) d hd'
  | keep _ _ ih =>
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
        exact ⟨I.inc _ _ _ _, fun _ he => nomatch he⟩
    · exact ih (fun d h => hd d (List.mem_cons_of_mem _ h)) d hd'

theorem Alts.ERT.infos {T : TMap} {rt : Expr}
    : ∀ {alts alts' : List (Alt .impure)},
      Alts.ERT L T rt alts alts' → alts'.map Alt.info? = alts.map Alt.info?
  | _, _, .nil => rfl
  | _, _, .ctorAlt _ h
  | _, _, .default _ h => by
    simp [Alt.info?, h.infos]

/-- `Code.ERT` preserves any instruction predicate satisfied by the inserted instructions. -/
theorem Code.ERT.allH
    (I : Inserted R H) {T : TMap} {rt : Expr} {c c' : Code .impure} (h : Code.ERT L T rt c c')
    : R rt → Code.AllH H c → Code.AllH H c' := by
  induction h using
    Code.ERT.rec (motive_2 := fun _ rt as as' _ => R rt → Alts.AllH H as → Alts.AllH H as') with
  | decT _ _ _ ih => exact fun hr hc => ⟨I.del _, ih hr hc.2⟩
  | @reuseT T rt t p f decl info u xs h k sets k₀ b' rjp bn a abn hv _ hcol _ ihb =>
    intro hr hc
    obtain ⟨hk, hsets⟩ := collectF_props decl.fvarId k
    rw [hcol] at hk hsets
    simp only at hk hsets
    subst hk
    obtain ⟨hlet, hk⟩ := hc
    rw [attachCodeDecls_eq_foldr] at hk
    replace hk := (allH_attach _ _).1 hk
    obtain ⟨hctor, hjp⟩ := I.reuse hv hlet
    refine (Code.all_jp _ _).2
      ⟨hjp hr _ _, ?_, (allH_mkIfF ..).2 ⟨I.mkIf hr .., ⟨hctor _ _, ?_⟩, I.reuseFastF ..⟩⟩
    · apply ihb hr
      rw [attachCodeDecls_eq_foldr]
      refine (allH_attach _ _).2 ⟨fun d hd => hk.1 d ?_, hk.2⟩
      simp only [partitionF, Array.toList_filter, List.mem_filter] at hd
      exact hd.1
    · rw [attachCodeDecls_eq_foldr]
      refine (allH_attach _ _).2 ⟨fun d hd => ?_, I.jmp _ _⟩
      simp only [remapSetsF, partitionF, Array.toList_map, Array.toList_filter, List.mem_map,
          List.mem_filter]
        at hd
      obtain ⟨d₀, ⟨hd₀, -⟩, rfl⟩ := hd
      have hH := (hk.1 d₀ hd₀).1
      have := hsets d₀ hd₀
      cases d₀ with
      | oset => exact ⟨I.oset _ _ _, fun _ he => nomatch he⟩
      | uset => exact ⟨I.uset _ _ _, fun _ he => nomatch he⟩
      | sset => exact ⟨I.sset hH _, fun _ he => nomatch he⟩
      | _ => simp [IsSet] at this
  | reset hsuf _ hv _ ihk =>
    intro hr hc
    obtain ⟨hds, hlet, hk⟩ := (allH_attach _ _).1 hc
    exact (allH_attach _ _).2 ⟨
      hsuf.allH I hds,
      (Code.all_jp _ _).2 ⟨
        I.reset hv hlet hr _ _ _ _,
        ihk hr hk,
        I.isShared _ _ _,
        (allH_mkIfF ..).2 ⟨I.mkIf hr .., I.resetSlowF .., I.resetFastF ..⟩
      ⟩
    ⟩
  | jp _ _ ihb ihk =>
    exact fun hr hc => ⟨hc.1, ihb (I.jpTy hc.1) hc.2.1, ihk hr hc.2.2⟩
  | cases h ih =>
    refine fun _ hc => ⟨?_, ih (I.casesTy hc.1) hc.2⟩
    simpa only [Head.lift_cases, Cases.alts, Cases.typeName, Cases.resultType, Cases.discr, h.infos]
      using hc.1
  | ctorAlt _ _ ihk iha hr hc | default _ _ ihk iha hr hc => exact ⟨ihk hr hc.1, iha hr hc.2⟩
  | nil => trivial
  | jmp | ret | retValues | unreach => exact fun _ => id
  | _ => rename_i ih; exact fun hr hc => ⟨hc.1, ih hr hc.2⟩

/-- `expandResetReuse` preserves a condition on the instructions that holds of the inserted ones. -/
theorem DeclOut.allH
    (I : Inserted R H) {decl decl' : Decl .impure} (h : DeclOut L decl decl') (hr : R decl.type)
    : Decl.AllH H decl → Decl.AllH H decl' := by
  obtain ⟨v, rfl, hv⟩ := h
  refine Decl.All.of_value fun c' hc' => ?_
  simp only at hc'
  subst hc'
  cases hc : decl.value with
  | extern e => rw [hc] at hv; cases hv
  | code c =>
    rw [hc] at hv
    obtain ⟨c'', he, hc', -⟩ := hv
    cases he
    refine ⟨c, rfl, ?_⟩
    rcases hc' with rfl | hc'
    · exact id
    · exact hc'.allH I hr

end

end Lean.Compiler.LCNF.ERSpec
