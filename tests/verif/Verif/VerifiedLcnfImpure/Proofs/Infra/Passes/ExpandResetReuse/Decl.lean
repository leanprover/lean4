module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Lean.Compiler.LCNF.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv

/-!
`expandResetReuse` on declarations: the body of each output declaration is related to the input body
by the one-pass relation `Code.ERT` (reading `let` values from the local context before the pass)
and preserves binder uniqueness. The preconditions of `eRR_spec` follow from declaration
well-formedness, local-context agreement, and freshness of the name generator.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem InternalizeSpec

variable {σ : CompilerM.State}

/-! ## The preconditions of `eRR_spec` -/

mutual

theorem Code.ePre_of {L : LetVals} {V R : List FVarId}
    : ∀ (c : Code .impure),
      (∀ x, Code.fv c x → x ∈ V) → (∀ x ∈ Code.binders c, x ∈ V) → Code.LetsIn L c → Code.IncsPos c
        → Code.DecsOne R c → (∀ x ∈ Code.resetVars c, x ∈ R)
        → Code.EPre L V R c
  | .let decl k, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, List.mem_cons, Code.IncsPos, Code.DecsOne, Code.resetVars,
        List.mem_append, Code.EPre]
      at *
    refine ⟨
      ?_,
      Code.ePre_of k
        (fun x hx => ?_)
        (fun x hx => hb x (.inr hx))
        hl.2 hi hd
        (fun x hx => hr x (.inr hx))
    ⟩
    · unfold LetEPre
      split
      · rename_i xs _ hv
        refine ⟨fun y hy => hfv y (.inl ?_), by rw [hl.1, hv]; rfl⟩
        rw [hv]
        exact .inr (Array.mem_toList_iff.1 hy)
      · rename_i hv
        exact ⟨by rw [hl.1, hv]; rfl, hr _ (.inl (by simp [hv]))⟩
      · trivial
    · by_cases hxd : x = decl.fvarId
      · exact hb x (.inl hxd)
      · exact hfv x (.inr ⟨hxd, hx⟩)
  | .jp ⟨j, bn, ps, ty, b⟩ k, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, List.cons_append, List.mem_cons, List.mem_append,
        Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre]
      at *
    refine ⟨
      Code.ePre_of b
        (fun x hx => ?_)
        (fun x hx => hb x (.inr (.inl (.inr hx))))
        hl.2.1 hi.1 hd.1
        (fun x hx => hr x (.inl hx)),
      Code.ePre_of k
        (fun x hx => hfv x (.inr hx))
        (fun x hx => hb x (.inr (.inr hx)))
        hl.2.2 hi.2 hd.2
        (fun x hx => hr x (.inr hx))
    ⟩
    by_cases hxp : x ∈ ps.toList.map (·.fvarId)
    · exact hb x (.inr (.inl (.inl hxp)))
    · exact hfv x (.inl ⟨hxp, hx⟩)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact Alts.ePre_of alts (fun x hx => hfv x (.inr hx)) hb hl.2 hi hd hr
  | .oset x i y k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact ⟨
      fun z hz => hfv z (.inr (.inl hz)),
      Code.ePre_of k (fun z hz => hfv z (.inr (.inr hz))) hb hl.2 hi hd hr
    ⟩
  | .uset x i y k h, hfv, hb, hl, hi, hd, hr
  | .sset x i _ y _ k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact ⟨
      hfv y (.inr (.inl rfl)),
      Code.ePre_of k (fun z hz => hfv z (.inr (.inr hz))) hb hl.2 hi hd hr
    ⟩
  | .setTag x _ k h, hfv, hb, hl, hi, hd, hr
  | .del x k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact Code.ePre_of k (fun z hz => hfv z (.inr hz)) hb hl.2 hi hd hr
  | .inc x n _ _ k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact ⟨⟨hi.1, hfv x (.inl rfl)⟩, Code.ePre_of k (fun z hz => hfv z (.inr hz)) hb hl.2 hi.2 hd hr⟩
  | .dec x n _ _ _ k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, Code.IncsPos, Code.DecsOne, Code.resetVars, Code.EPre] at *
    exact ⟨hd.1, Code.ePre_of k (fun z hz => hfv z (.inr hz)) hb hl.2 hi hd.2 hr⟩
  | .letValues ps _ _ k h, hfv, hb, hl, hi, hd, hr => by
    simp only [Code.fv, Code.binders, List.mem_append, Code.IncsPos, Code.DecsOne, Code.resetVars,
        Code.EPre]
      at *
    exact Code.ePre_of k
      (fun x hx => by
        by_cases hxp : x ∈ ps.toList.map (·.fvarId)
        · exact hb x (.inl hxp)
        · exact hfv x (.inr ⟨hxp, hx⟩))
      (fun x hx => hb x (.inr hx))
      hl.2 hi hd hr
  | .jmp .., _, _, _, _, _, _
  | .return .., _, _, _, _, _, _
  | .returnValues .., _, _, _, _, _, _
  | .unreach .., _, _, _, _, _, _
  | .fun .., _, _, _, _, _, _ => by
    simp [Code.EPre]

theorem Alts.ePre_of {L : LetVals} {V R : List FVarId}
    : ∀ (alts : List (Alt .impure)),
      (∀ x, Alts.fv alts x → x ∈ V) → (∀ x ∈ Alts.binders alts, x ∈ V) → Alts.LetsIn L alts
        → Alts.IncsPos alts → Alts.DecsOne R alts → (∀ x ∈ Alts.resetVars alts, x ∈ R)
        → Alts.EPre L V R alts
  | [], _, _, _, _, _, _ => by simp [Alts.EPre]
  | .ctorAlt _ k _ :: alts, hfv, hb, hl, hi, hd, hr
  | .default k :: alts, hfv, hb, hl, hi, hd, hr
  | .alt _ _ k _ :: alts, hfv, hb, hl, hi, hd, hr => by
    simp only [Alts.fv, Alts.binders, List.mem_append, Alts.IncsPos, Alts.DecsOne, Alts.resetVars,
        Alts.EPre]
      at *
    exact ⟨
      Code.ePre_of k
        (fun x hx => hfv x (.inl hx))
        (fun x hx => hb x (.inl hx))
        hl.1 hi.1 hd.1
        (fun x hx => hr x (.inl hx)),
      Alts.ePre_of alts
        (fun x hx => hfv x (.inr hx))
        (fun x hx => hb x (.inr hx))
        hl.2 hi.2 hd.2
        (fun x hx => hr x (.inr hx))
    ⟩

end

/-! ## Declarations -/

/--
Relates an input declaration `decl` to its output `decl'` after `expandResetReuse`: only the code
body may change, the new body is either unchanged or related to the input by `Code.ERT` with no
pending tokens, and unique binders are preserved.
-/
def DeclOut (L : LetVals) (decl decl' : Decl .impure) : Prop :=
  ∃ v,
    decl' = { decl with value := v } ∧ match decl.value with
      | .code c =>
        ∃ c',
          v = .code c' ∧ (c' = c ∨ Code.ERT L (fun _ => none) decl.type c c')
            ∧ (Decl.UniqueBinders decl → (Decl.paramIds decl ++ Code.binders c').Nodup)
      | .extern e => v = .extern e

theorem DeclOut.refl (L : LetVals) (decl : Decl .impure) : DeclOut L decl decl := by
  refine ⟨decl.value, by cases decl; rfl, ?_⟩
  split
  · rename_i c hv
    exact ⟨c, hv, .inl rfl, fun hu => by unfold Decl.UniqueBinders at hu; rw [hv] at hu; exact hu⟩
  · rename_i hv; exact hv

theorem uniqueBinders_of_fresh
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (hsi : SI L V σ s)
    {decl : Decl .impure} {c c' : Code .impure}
    (hv : decl.value = .code c) (hV : ∀ x ∈ Decl.vars decl, x ∈ V)
    {g' : NameGenerator} {ts : List FVarId}
    (hfr : Fresh s.ngen g' ts) (hb : (Code.binders c').Perm (Code.binders c ++ ts))
    (hu : Decl.UniqueBinders decl)
    : (Decl.paramIds decl ++ Code.binders c').Nodup := by
  unfold Decl.UniqueBinders at hu
  rw [hv] at hu
  have hp
      : (Decl.paramIds decl ++ Code.binders c').Perm
        ((Decl.paramIds decl ++ Code.binders c) ++ ts) := by
    rw [List.append_assoc]; exact hb.append_left _
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨hu, hfr.2.2.1, fun x hx y hy hxy => ?_⟩)
  subst hxy
  obtain ⟨i, hi, -, rfl⟩ := hfr.2.2.2 x hy
  exact hsi.2 _ (hV _ (by unfold Decl.vars; rw [hv]; exact hx)) i hi rfl

theorem decl_spec
    (L : LetVals) (V : List FVarId) (decl : Decl .impure)
    (hpre : ∀ c, decl.value = .code c → Code.EPre L V (Code.resetVars c) c)
    (hnd : ∀ c, decl.value = .code c → (Code.binders c).Nodup)
    (hV : ∀ x ∈ Decl.vars decl, x ∈ V)
    (post : Decl .impure → CompilerM.Assn) (epost : Exception → Prop)
    : ⦃fun ctx s =>
      SI L V σ s
        ∧ ∀ decl' s',
          DeclOut L decl decl' → SI L V σ s'
            → s'.ngen.namePrefix = s.ngen.namePrefix ∧ s.ngen.idx ≤ s'.ngen.idx
            → NGenFresh s'.ngen decl' → post decl' ctx s'⦄
      LCNF.Decl.expandResetReuse decl
      ⦃post; epost⦄ := by
  have hng_refl : ∀ {s : CompilerM.State}, SI L V σ s → NGenFresh s.ngen decl :=
    fun hsi x hx i hi => hsi.fresh x (hV x hx) i hi
  unfold LCNF.Decl.expandResetReuse
  cases hv : decl.value with
  | extern e =>
    rw [DeclValue.mapCodeM_extern]
    vcgen
    · rename_i _ _ hsi hpost _
      refine hpost _ _ ⟨.extern e, rfl, ?_⟩ hsi ⟨rfl, Nat.le_refl _⟩
        (fun x hx i hi => hsi.fresh x (hV x (by unfold Decl.vars at hx ⊢; rw [hv]; exact hx)) i hi)
      rw [hv]
    · rename_i hsi hpost _
      exact hpost _ _ (DeclOut.refl L decl) hsi ⟨rfl, Nat.le_refl _⟩ (hng_refl hsi)
  | code c =>
    have ih := fun post epost =>
      eRR_spec (σ := σ) L V (Code.resetVars c) c.resetCount c
        (T₀ := fun _ => none) (T := fun _ => none) (c₀ := c) #[] [] [] decl.type post epost
    rw [DeclValue.mapCodeM_code]
    vcgen [ih]
    · rename_i ctx s hsi hpost _
      refine ⟨
        Nat.le_refl _,
        hpre c hv,
        by simp [IncsOk],
        .nil,
        Code.PRT.refl L decl.type c,
        by simpa [attachCodeDecls_empty] using hnd c hv,
        fun _ _ => rfl,
        hsi,
        s.ngen,
        [],
        Fresh.refl _,
        by simp,
        fun c' s' hc hf hs => ?_
      ⟩
      simp only [attachCodeDecls_empty, List.nil_append] at hc hf
      obtain ⟨ts, hfr, hb⟩ := hf
      simp only [binderNameHint]
      apply wp_of_triple
      vcgen
      rename_i h
      obtain ⟨rfl, rfl⟩ := h
      refine hpost _ _ ⟨.code c', rfl, ?_⟩ hs ⟨hfr.1, hfr.2.1⟩ ?_
      · rw [hv]
        exact ⟨c', rfl, .inr hc, uniqueBinders_of_fresh hsi hv hV hfr hb⟩
      · intro x hx i hi
        unfold Decl.vars at hx
        simp only [Decl.paramIds] at hx
        rcases List.mem_append.1 hx with hp | hb'
        · exact hs.fresh x (hV x (by unfold Decl.vars; exact List.mem_append_left _ hp)) i hi
        · rcases List.mem_append.1 (hb.mem_iff.1 hb') with hb₀ | hts
          · exact hs.fresh x (hV x (by unfold Decl.vars; rw [hv]; exact List.mem_append_right _ hb₀)) i hi
          · obtain ⟨j, -, hlt, rfl⟩ := hfr.2.2.2 x hts
            intro heq
            rw [hfr.1] at heq
            injection heq with hname
            injection hname with _ hij
            omega
    · rename_i hsi hpost _
      exact hpost _ _ (DeclOut.refl L decl) hsi ⟨rfl, Nat.le_refl _⟩ (hng_refl hsi)

theorem pass_list_spec (L : LetVals) (V : List FVarId)
    : ∀ ds : List (Decl .impure),
      (∀ d ∈ ds,
          (∀ c, d.value = .code c → Code.EPre L V (Code.resetVars c) c)
            ∧ (∀ c, d.value = .code c → (Code.binders c).Nodup)
            ∧ ∀ x ∈ Decl.vars d, x ∈ V)
        → ∀ post : List (Decl .impure) → CompilerM.Assn,
          ⦃fun ctx s =>
            SI L V σ s
              ∧ ∀ ds' s',
                AlphaEqv.ListRel (DeclOut L) ds ds' → SI L V σ s'
                  → s'.ngen.namePrefix = s.ngen.namePrefix ∧ s.ngen.idx ≤ s'.ngen.idx
                  → (∀ d' ∈ ds', NGenFresh s'.ngen d') → post ds' ctx s'⦄
          ds.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.expandResetReuse decl)
          ⦃post⦄
  | [], _, post => by
    rw [List.mapM_nil]
    vcgen
    rename_i hsi h
    exact h _ _ (by simp) hsi ⟨rfl, Nat.le_refl _⟩ (fun _ h => nomatch h)
  | d :: ds, hds, post => by
    obtain ⟨hpre, hnd, hV⟩ := hds d (by simp)
    have hd := fun post epost => decl_spec (σ := σ) L V d hpre hnd hV post epost
    have hrest := pass_list_spec L V ds (fun d' hd' => hds d' (by simp [hd']))
    rw [List.mapM_cons]
    vcgen [hd]
    all_goals
      first
      | assumption
      | (
          rename_i hpost d' _ hout _ hp₁ hi₁ hng₁ ds' _ hr hs hp₂ hi₂ hng₂
          refine hpost _ _ ⟨hout, hr⟩ hs ⟨hp₂.trans hp₁, Nat.le_trans hi₁ hi₂⟩ fun x hx => ?_
          rcases List.mem_cons.1 hx with rfl | hx
          · intro v hv i hi
            rw [hp₂]
            exact hng₁ v hv i (Nat.le_trans hi₂ hi)
          · exact hng₂ x hx
        )

theorem pass_array_spec
    (L : LetVals) (V : List FVarId) (decls : Array (Decl .impure))
    (hds : ∀ d ∈ decls.toList,
      (∀ c, d.value = .code c → Code.EPre L V (Code.resetVars c) c)
        ∧ (∀ c, d.value = .code c → (Code.binders c).Nodup)
        ∧ ∀ x ∈ Decl.vars d, x ∈ V)
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun ctx s =>
      SI L V σ s
        ∧ ∀ ds' s',
          AlphaEqv.ListRel (DeclOut L) decls.toList ds'.toList → SI L V σ s'
            → (∀ d' ∈ ds', NGenFresh s'.ngen d') → post ds' ctx s'⦄
      decls.mapM (fun decl => do checkSystem "LCNF compiler"; LCNF.Decl.expandResetReuse decl)
      ⦃post⦄ := by
  have := pass_list_spec (σ := σ) L V decls.toList hds (fun ds => post ds.toArray)
  rw [Array.mapM_eq_mapM_toList]
  vcgen with finish
  all_goals
    first
    | assumption
    | (
        rename_i hpost _ _ hr hs _ hng
        exact hpost _ _ (by simpa using hr) hs fun d' hd' => hng d' (by simpa using hd')
      )

/--
A successful run of `expandResetReuse` relates each input declaration to its output by `DeclOut`,
with the values of `let`s read from the local context before the pass, keeps the store, and leaves
the name generator fresh for all output declarations.
-/
theorem expandResetReuse_run_rel_ngen
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hlets : ∀ decl ∈ decls, Decl.LetsInLCtx s.lctx decl)
    (hng : ∀ decl ∈ decls, NGenFresh s.ngen decl) (hinc : ∀ decl ∈ decls, Decl.IncsPos decl)
    (hdec : ∀ decl ∈ decls, Decl.ResetDecsOne decl)
    : AlphaEqv.ListRel (DeclOut (lvOf s.lctx)) decls.toList decls'.toList ∧ StoreEq s s'
      ∧ ∀ decl' ∈ decls', NGenFresh s'.ngen decl' := by
  let V := decls.toList.flatMap Decl.vars
  have hV : ∀ d ∈ decls, ∀ x ∈ Decl.vars d, x ∈ V := fun d hd x hx =>
    List.mem_flatMap.2 ⟨d, Array.mem_toList_iff.2 hd, hx⟩
  have hsi : SI (lvOf s.lctx) V s s := by
    refine ⟨fun y _ => rfl, fun x hx i hi => ?_, .refl s⟩
    obtain ⟨d, hd, hx⟩ := List.mem_flatMap.1 hx
    exact hng d (Array.mem_toList_iff.1 hd) x hx i hi
  have hpre
      : ∀ d ∈ decls.toList,
        (∀ c, d.value = .code c → Code.EPre (lvOf s.lctx) V (Code.resetVars c) c)
          ∧ (∀ c, d.value = .code c → (Code.binders c).Nodup)
          ∧ ∀ x ∈ Decl.vars d, x ∈ V := by
    intro d hd
    have hd := Array.mem_toList_iff.1 hd
    refine ⟨fun c hv => ?_, fun c hv => ?_, hV d hd⟩
    · have hcl := (hwf.decls d hd).closed
      have hl := hlets d hd
      have hi := hinc d hd
      have hdc := hdec d hd
      unfold Decl.Closed at hcl
      unfold Decl.LetsInLCtx at hl
      unfold Decl.IncsPos at hi
      unfold Decl.ResetDecsOne at hdc
      rw [hv] at hcl hl hi hdc
      refine Code.ePre_of c
        (fun x hx => hV d hd x ?_)
        (fun x hx => hV d hd x ?_)
        hl.2 hi hdc
        (fun x hx => hx)
      · unfold Decl.vars; exact List.mem_append_left _ (hcl.1 x hx)
      · unfold Decl.vars; rw [hv]; exact List.mem_append_right _ hx
    · have hu := (hwf.decls d hd).uniqueBinders
      unfold Decl.UniqueBinders at hu
      rw [hv] at hu
      exact (List.nodup_append.1 hu).2.1
  have hspec : ⦃fun c s₀ => c = ctx ∧ s₀ = s⦄
      expandResetReuse.run decls
      ⦃fun r _ s' =>
        AlphaEqv.ListRel (DeclOut (lvOf s.lctx)) decls.toList r.toList ∧ StoreEq s s'
          ∧ ∀ decl' ∈ r, NGenFresh s'.ngen decl'⦄ := by
    unfold LCNF.expandResetReuse
    rw [Pass.mkPerDeclaration_run, CompilerM.triple_iff]
    intro c s₀ ⟨_, hs⟩
    rw [hs]
    exact CompilerM.triple_iff.1
      (pass_array_spec (lvOf s.lctx) V decls hpre (fun r _ s' =>
        AlphaEqv.ListRel (DeclOut (lvOf s.lctx)) decls.toList r.toList ∧ StoreEq s s'
          ∧ ∀ decl' ∈ r, NGenFresh s'.ngen decl'))
      c s ⟨hsi, fun _ _ hr hs' hng' => ⟨hr, hs'.store, hng'⟩⟩
  have := CompilerM.triple_iff.1 hspec ctx s ⟨rfl, rfl⟩
  rw [h] at this
  exact this

/--
A successful run of `expandResetReuse` relates each input declaration to its output by `DeclOut`,
with the values of `let`s read from the local context before the pass, and keeps the store.
-/
theorem expandResetReuse_run_rel
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (hlets : ∀ decl ∈ decls, Decl.LetsInLCtx s.lctx decl)
    (hng : ∀ decl ∈ decls, NGenFresh s.ngen decl) (hinc : ∀ decl ∈ decls, Decl.IncsPos decl)
    (hdec : ∀ decl ∈ decls, Decl.ResetDecsOne decl)
    : AlphaEqv.ListRel (DeclOut (lvOf s.lctx)) decls.toList decls'.toList ∧ StoreEq s s' :=
  let ⟨hr, hs, _⟩ := expandResetReuse_run_rel_ngen h hwf hlets hng hinc hdec
  ⟨hr, hs⟩

end Lean.Compiler.LCNF.ERSpec
