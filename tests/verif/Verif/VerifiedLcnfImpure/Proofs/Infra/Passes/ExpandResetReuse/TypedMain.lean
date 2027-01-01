module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedResetCore
public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.SimJump
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedResetCore
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReset
import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReuse
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedCases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Consume
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Typed
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Conv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Fact
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Frame
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Ctx

/-!
The typing proof of the output of `expandResetReuse`: every output of the one-pass relation
`Code.ERT` of an `RcTyped` body is `RcTypedTok`, and so is the output of the pass for a declaration.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

section
variable {L : LetVals} {rs ns : List FVarId}

/-- The erased projections are projections of the reset object. -/
theorem esuf_L {p : FVarId}
    : ∀ {suf suf' : List (CodeDecl .impure)} {zs : List (Nat × FVarId × Bool × Bool)},
      ESuf L p suf suf' zs
        → ∀ i z ch pe, (i, z, ch, pe) ∈ zs → ∃ h', L z = some (.oproj i p h')
  | _, _, _, .nil, _, _, _, _, h => by cases h
  | _, _, _, .proj _ hs, i, z, ch, pe, h => esuf_L hs i z ch pe h
  | _, _, _, .keep _ hs, i, z, ch, pe, h => esuf_L hs i z ch pe h
  | _, _, _, .erase hL _ hs, i, z, ch, pe, h => by
    rcases List.mem_cons.1 h with he | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨_, hL⟩
    · exact esuf_L hs i z ch pe h

variable {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx} {J' : RcJCtxTok}

/-- Input code without a typing rule of `RcTyped`. -/
theorem typed_absent
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {c₀ c' : Code .impure}
    (h : ∀ Γ₀, ¬ RcTypedH S rt rl? J Γ₀ c₀)
    : Goal S rt rl? L rs ns fs TT ρ J J' c₀ c' := by
  intro Γ _ ht
  obtain ⟨Γ₀, -, -, hh⟩ := rcTyped_inv ht
  exact absurd hh (h Γ₀)

theorem typed_reset
    {S : Sigs} {rt rt' : Expr} {rl? : Option ResultLayout} {suf suf' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    {mask : Mask} {decl : LetDecl .impure} {n : Nat} {p : FVarId}
    {h : Purity.impure = Purity.impure} {k k₂ : Code .impure} {rj : FVarId} {rjbn : Name}
    {f : FVarId} {fbn : Name} {c : FVarId} {cbn : Name} {us : Nat → FVarId × Name}
    (hs : ESuf L p suf suf' zs) (hmask : MaskOk n mask zs) (hv : decl.value = .reset n p h)
    (ih : ∀ (TT' : TTMap) (ρ' : FVarId → Option FVarId),
      TT'.toT = TT.toT.set decl.fvarId (some (p, f)) → Goal S rt rl? L rs ns fs TT' ρ' J J' k k₂)
    : Goal S rt rl? L rs ns fs TT ρ J J' (suf.foldr attachCodeDecl (.let decl k))
      (suf'.foldr attachCodeDecl
        (.jp
          ⟨
            rj,
            rjbn,
            #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
            rt',
            k₂
          ⟩
          (.let ⟨c, cbn, uint8, .isShared p⟩
            (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))))) := by
  intro Γ hi ht
  have hzL := esuf_L hs
  exact walk hs
    (fun _ => none)
    (fun _ h => by cases h)
    (fun E' h1 =>
      typed_reset_core hv hmask
        (fun z ch pe => (h1 z ch pe).trans (or_iff_right (by simp)))
        hzL ih)
    Γ (oΓ TT fs Γ) hi ht
    {
      wf := cΓ_wf hi.wf
      notTok := fun _ _ h => cΓ_notTok h
      fresh := fun x hx => cΓ_none (hi.fresh x hx).1 (hi.notFlag hx)
      noB := fun _ h => by cases h
      noneE := fun _ _ => dropPt_refl _
      someE := fun _ _ _ h => by cases h
    }

theorem toT_some {t p f : FVarId} (h : TT.toT t = some (p, f))
    : ∃ r, TT t = some r ∧ r.p = p ∧ r.f = f := by
  grind [TTMap.toT, Option.map_eq_some_iff, Prod.mk.injEq]

mutual

/-- The output of `Code.ERT` of a typed body is typed. -/
theorem Code.ERT.typed {S : Sigs} {rt : Expr} {rl? : Option ResultLayout}
    : ∀ {T : TMap} {rt' : Expr} {c₀ c' : Code .impure},
      Code.ERT L T rt' c₀ c'
        → ∀ (fs : List FVarId) (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx)
            (J' : RcJCtxTok),
          TT.toT = T → Goal S rt rl? L rs ns fs TT ρ J J' c₀ c'
  | _, _, _, _, @Code.ERT.decT _ _ _ t _ _ _ _ _ _ _ _ _ _ hT _ hk, fs, TT, ρ, J, J', hTT => by
    have ih := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk
    obtain ⟨r, hr, -, -⟩ := toT_some (hTT ▸ hT)
    exact typed_decT hr (ih fs (TT.set t none) ρ J J' (by rw [TTMap.toT_set, hTT]; rfl))
  | _, _, _, _, .dec hT hk, fs, TT, ρ, J, J', hTT => by
    have ih := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk
    exact typed_dec (by rw [hTT]; exact hT) (ih fs TT ρ J J' hTT)
  | _, _, _, _, @Code.ERT.reuseT _ _ _ t p f _ _ _ _ _ _ _ _ _ _ _ _ _ hv hT hcol hb, fs, TT, ρ, J,
      J', hTT => by
    have ih := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hb
    obtain ⟨r, hr, rfl, rfl⟩ := toT_some (hTT ▸ hT)
    exact typed_reuse hv hr hcol (ih fs (TT.set t none) ρ J J' (by rw [TTMap.toT_set, hTT]; rfl))
  | _, _, _, _, .let_ hnr hnu hk, fs, TT, ρ, J, J', hTT => by
    have ih := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk
    exact typed_let hnr
      (fun t info u xs h hv => by rw [hTT]; exact hnu t info u xs h hv)
      (ih fs TT ρ J J' hTT)
  | _, _, _, _, .letValues hk, fs, TT, ρ, J, J', hTT =>
    typed_letValues (Code.ERT.typed hk fs TT ρ J J' hTT)
  | _, _, _, _, .reset hs hmask hv hk, fs, TT, ρ, J, J', hTT => by
    have ih := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk
    exact typed_reset hs hmask hv fun TT' ρ' hTT' => ih fs TT' ρ' J J' (by rw [hTT', hTT])
  | _, _, _, _, .jp hb hk, fs, TT, ρ, J, J', hTT => by
    have ihb := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hb
    have ihk := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk
    exact typed_jp (ihb fs TT ρ J J' hTT) fun J₁ J'₁ => ihk fs TT ρ J₁ J'₁ hTT
  | _, _, _, _, .cases ha, fs, TT, ρ, J, J', hTT => by
    have ih := Alts.ERT.typed (S := S) (rt := rt) (rl? := rl?) ha
    exact typed_cases (ih fs _ TT ρ J J' hTT)
  | _, _, _, _, .oset _, _, _, _, _, _, _ => typed_absent fun _ h => by cases h
  | _, _, _, _, .uset hk, fs, TT, ρ, J, J', hTT => typed_uset (Code.ERT.typed hk fs TT ρ J J' hTT)
  | _, _, _, _, .sset hk, fs, TT, ρ, J, J', hTT => typed_sset (Code.ERT.typed hk fs TT ρ J J' hTT)
  | _, _, _, _, .setTag _, _, _, _, _, _, _ => typed_absent fun _ h => by cases h
  | _, _, _, _, .inc hk, fs, TT, ρ, J, J', hTT => typed_inc (Code.ERT.typed hk fs TT ρ J J' hTT)
  | _, _, _, _, .del _, _, _, _, _, _, _ => typed_absent fun _ h => by cases h
  | _, _, _, _, .jmp, _, _, _, _, _, _ => typed_jmp
  | _, _, _, _, .ret, _, _, _, _, _, _ => typed_ret
  | _, _, _, _, .retValues, _, _, _, _, _, _ => typed_returnValues
  | _, _, _, _, .unreach, _, _, _, _, _, _ => typed_unreach

theorem Alts.ERT.typed {S : Sigs} {rt : Expr} {rl? : Option ResultLayout}
    : ∀ {T : TMap} {rt' : Expr} {as₀ as' : List (Alt .impure)},
      Alts.ERT L T rt' as₀ as'
        → ∀ (fs : List FVarId) (d : FVarId) (TT : TTMap) (ρ : FVarId → Option FVarId) (J : RcJCtx)
            (J' : RcJCtxTok),
          TT.toT = T → AltsGoal S rt rl? L rs ns fs d TT ρ J J' as₀ as'
  | _, _, _, _, .nil, _, _, _, _, _, _, _ => ⟨fun _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | _, _, _, _, .ctorAlt hk ha, fs, d, TT, ρ, J, J', hTT => by
    have ihk := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk (fs.filter (· ≠ d)) TT ρ J J' hTT
    have iha := Alts.ERT.typed (S := S) (rt := rt) (rl? := rl?) ha fs d TT ρ J J' hTT
    refine ⟨fun info k' h hm => ?_, fun k' hm => ?_⟩
    · rcases List.mem_cons.1 hm with he | hm
      · cases he; exact ⟨_, List.mem_cons_self, ihk⟩
      · obtain ⟨k, h1, h2⟩ := iha.1 info k' h hm; exact ⟨k, List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 hm with he | hm
      · cases he
      · obtain ⟨k, h1, h2⟩ := iha.2 k' hm; exact ⟨k, List.mem_cons_of_mem _ h1, h2⟩
  | _, _, _, _, .default hk ha, fs, d, TT, ρ, J, J', hTT => by
    have ihk := Code.ERT.typed (S := S) (rt := rt) (rl? := rl?) hk fs TT ρ J J' hTT
    have iha := Alts.ERT.typed (S := S) (rt := rt) (rl? := rl?) ha fs d TT ρ J J' hTT
    refine ⟨fun info k' h hm => ?_, fun k' hm => ?_⟩
    · rcases List.mem_cons.1 hm with he | hm
      · cases he
      · obtain ⟨k, h1, h2⟩ := iha.1 info k' h hm; exact ⟨k, List.mem_cons_of_mem _ h1, h2⟩
    · rcases List.mem_cons.1 hm with he | hm
      · cases he; exact ⟨_, List.mem_cons_self, ihk⟩
      · obtain ⟨k, h1, h2⟩ := iha.2 k' hm; exact ⟨k, List.mem_cons_of_mem _ h1, h2⟩

end

end

/-! ## Declarations -/

mutual

theorem Code.reuseVars_sub : ∀ (c : Code .impure), ∀ x ∈ Code.reuseVars c, x ∈ Code.binders c
  | .let decl k, x, hx => by
    simp only [Code.reuseVars, List.mem_append] at hx
    simp only [Code.binders, List.mem_cons]
    rcases hx with hx | hx
    · left; split at hx <;> simp_all
    · exact .inr (Code.reuseVars_sub k x hx)
  | .letValues _ _ _ k _, x, hx => by
    have := Code.reuseVars_sub k x hx; simp [Code.binders, this]
  | .jp ⟨_, _, _, _, b⟩ k, x, hx => by
    simp only [Code.reuseVars, List.mem_append] at hx
    rcases hx with hx | hx
    · have := Code.reuseVars_sub b x hx; simp [Code.binders, this]
    · have := Code.reuseVars_sub k x hx; simp [Code.binders, this]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x, hx =>
    Alts.reuseVars_sub alts x hx
  | .oset _ _ _ k _, x, hx
  | .uset _ _ _ k _, x, hx
  | .sset _ _ _ _ _ k _, x, hx
  | .setTag _ _ k _, x, hx
  | .inc _ _ _ _ k _, x, hx
  | .dec _ _ _ _ _ k _, x, hx
  | .del _ k _, x, hx =>
    Code.reuseVars_sub k x hx
  | .jmp .., _, hx
  | .return .., _, hx
  | .returnValues .., _, hx
  | .unreach .., _, hx
  | .fun .., _, hx => by
    simp [Code.reuseVars] at hx

theorem Alts.reuseVars_sub
    : ∀ (alts : List (Alt .impure)), ∀ x ∈ Alts.reuseVars alts, x ∈ Alts.binders alts
  | [], _, hx => by simp [Alts.reuseVars] at hx
  | .ctorAlt _ k _ :: alts, x, hx
  | .default k :: alts, x, hx
  | .alt _ _ k _ :: alts, x, hx => by
    simp only [Alts.reuseVars, List.mem_append] at hx
    simp only [Alts.binders, List.mem_append]
    exact hx.imp (Code.reuseVars_sub k x) (Alts.reuseVars_sub alts x)

end

section
variable {rs ns : List FVarId}

mutual

/-- The `reuse`s of unique binders are the variables of `rs` that `c` binds. -/
theorem Code.rsOk_of
    : ∀ (c : Code .impure),
      (Code.binders c).Nodup → (∀ x ∈ Code.reuseVars c, x ∈ rs)
        → (∀ x ∈ Code.reuseVarsNonObj c, x ∈ ns)
        → (∀ x ∈ Code.binders c, x ∈ rs → x ∈ Code.reuseVars c) → Code.ReusesObject c
        → Code.RsOk rs ns c
  | .let ⟨x, bn, ty, v⟩ k, hnd, hR, hN, hD, hO => by
    simp only [Code.binders, List.nodup_cons] at hnd
    have hk :=
      Code.rsOk_of k hnd.2
        (fun y hy => hR y (by simp [Code.reuseVars, hy]))
        (fun y hy => hN y (by simp [Code.reuseVarsNonObj, hy]))
        fun y hy hyr => by
          have := hD y (by simp [Code.binders, hy]) hyr
          simp only [Code.reuseVars, List.mem_append] at this
          rcases this with h | h
          · split at h <;> simp at h; subst h; exact absurd hy hnd.1
          · exact h
        hO.2
    refine ⟨?_, hk⟩
    cases v with
    | reuse =>
      have hty : ty = ImpureType.object := hO.1 _ _ _ _ _ rfl
      refine ⟨hR x (by simp [Code.reuseVars]), by rw [hty]; rfl, fun hxn => isDefiniteRef_object ?_⟩
      cases e : ty.isDefiniteRef
      · exact absurd (hN x (by simp [Code.reuseVarsNonObj, e])) hxn
      · rfl
    | _ =>
      exact fun hx =>
        hnd.1 (Code.reuseVars_sub k x
          (by simpa [Code.reuseVars] using hD x (by simp [Code.binders]) hx))
  | .letValues ps _ _ k _, hnd, hR, hN, hD, hO => by
    simp only [Code.binders, List.nodup_append] at hnd
    refine ⟨fun p hp hpr => ?_, Code.rsOk_of k hnd.2.1 hR hN
      (fun y hy hyr => hD y (by simp [Code.binders, hy]) hyr) hO.2⟩
    have hpm : p.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hp
    exact hnd.2.2 p.fvarId hpm p.fvarId
      (Code.reuseVars_sub k p.fvarId (hD p.fvarId (by simp [Code.binders, hpm]) hpr)) rfl
  | .jp ⟨j, bn, ps, ty, b⟩ k, hnd, hR, hN, hD, hO => by
    simp only [Code.binders, List.nodup_cons, List.nodup_append, List.mem_append] at hnd
    have hdis : ∀ y ∈ Code.binders b, y ∉ Code.binders k := fun y hy hk =>
      hnd.2.2 y (.inr hy) y hk rfl
    have hDb : ∀ y ∈ Code.binders b, y ∈ rs → y ∈ Code.reuseVars b := fun y hy hyr => by
      have := hD y (by simp [Code.binders, hy]) hyr
      simp only [Code.reuseVars, List.mem_append] at this
      exact this.resolve_right fun h => hdis y hy (Code.reuseVars_sub k y h)
    have hDk : ∀ y ∈ Code.binders k, y ∈ rs → y ∈ Code.reuseVars k := fun y hy hyr => by
      have := hD y (by simp [Code.binders, hy]) hyr
      simp only [Code.reuseVars, List.mem_append] at this
      exact this.resolve_left fun h => hdis y (Code.reuseVars_sub b y h) hy
    refine ⟨
      fun p hp hpr => ?_,
      Code.rsOk_of b hnd.1.2.1
        (fun y hy => hR y (by simp [Code.reuseVars, hy]))
        (fun y hy => hN y (by simp [Code.reuseVarsNonObj, hy]))
        hDb hO.2.1,
      Code.rsOk_of k hnd.2.1
        (fun y hy => hR y (by simp [Code.reuseVars, hy]))
        (fun y hy => hN y (by simp [Code.reuseVarsNonObj, hy]))
        hDk hO.2.2
    ⟩
    have hpm : p.fvarId ∈ ps.toList.map (·.fvarId) := List.mem_map_of_mem hp
    have :=
      hD p.fvarId
        (by simp only [Code.binders, List.mem_append, List.mem_cons]; exact .inl (.inl (.inr hpm)))
        hpr
    simp only [Code.reuseVars, List.mem_append] at this
    rcases this with h | h
    · exact hnd.1.2.2 _ (List.mem_cons_of_mem _ hpm) _ (Code.reuseVars_sub b _ h) rfl
    · exact hnd.2.2 _ (.inl (List.mem_cons_of_mem _ hpm)) _ (Code.reuseVars_sub k _ h) rfl
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hnd, hR, hN, hD, hO =>
    Alts.rsOk_of alts hnd hR hN hD hO.2
  | .oset _ _ _ k _, hnd, hR, hN, hD, hO
  | .uset _ _ _ k _, hnd, hR, hN, hD, hO
  | .sset _ _ _ _ _ k _, hnd, hR, hN, hD, hO
  | .setTag _ _ k _, hnd, hR, hN, hD, hO
  | .inc _ _ _ _ k _, hnd, hR, hN, hD, hO
  | .dec _ _ _ _ _ k _, hnd, hR, hN, hD, hO
  | .del _ k _, hnd, hR, hN, hD, hO =>
    Code.rsOk_of k hnd hR hN hD hO.2
  | .jmp .., _, _, _, _, _
  | .return .., _, _, _, _, _
  | .returnValues .., _, _, _, _, _
  | .unreach .., _, _, _, _, _
  | .fun .., _, _, _, _, _ =>
    trivial

theorem Alts.rsOk_of
    : ∀ (alts : List (Alt .impure)),
      (Alts.binders alts).Nodup → (∀ x ∈ Alts.reuseVars alts, x ∈ rs)
        → (∀ x ∈ Alts.reuseVarsNonObj alts, x ∈ ns)
        → (∀ x ∈ Alts.binders alts, x ∈ rs → x ∈ Alts.reuseVars alts) → Alts.ReusesObject alts
        → Alts.RsOk rs ns alts
  | [], _, _, _, _, _ => trivial
  | .ctorAlt _ k _ :: alts, hnd, hR, hN, hD, hO
  | .default k :: alts, hnd, hR, hN, hD, hO
  | .alt _ _ k _ :: alts, hnd, hR, hN, hD, hO => by
    simp only [Alts.binders, List.nodup_append] at hnd
    simp only [Alts.reuseVars, Alts.reuseVarsNonObj, Alts.binders, List.mem_append] at hR hN hD
    refine ⟨
      Code.rsOk_of k hnd.1
        (fun y hy => hR y (.inl hy))
        (fun y hy => hN y (.inl hy))
        (fun y hy hyr => ?_)
        hO.1,
      Alts.rsOk_of alts hnd.2.1
        (fun y hy => hR y (.inr hy))
        (fun y hy => hN y (.inr hy))
        (fun y hy hyr => ?_)
        hO.2
    ⟩
    · exact (hD y (.inl hy) hyr).resolve_right fun h =>
        hnd.2.2 y hy y (Alts.reuseVars_sub alts y h) rfl
    · exact (hD y (.inr hy) hyr).resolve_left fun h => hnd.2.2 y (Code.reuseVars_sub k y h) y hy rfl

end

end

theorem paramsCtx_cases
    {ps : Array (Param .impure)} {y : FVarId} {i : VarInfo} (h : paramsCtx ps y = some i)
    : ∃ p ∈ ps.toList, y = p.fvarId ∧ i = RcCtx.paramInfo (fun _ => []) p := by
  unfold paramsCtx at h
  rcases RcCtx.bindParams_apply (backs := fun _ => []) (Γ := fun _ => none) (ps := ps.toList) y with
    h' | h'
  · rw [h'] at h; cases h
  · obtain ⟨p, hp, rfl, h''⟩ := h'; rw [h''] at h; cases h; exact ⟨p, hp, rfl, rfl⟩

/--
The output of `expandResetReuse` for an `RcTyped` declaration with unique binders, the `let`s of the
local context, no annotation on reuse results, reuse results of type `object` and sized resets is
`RcTypedTok`.
-/
theorem Decl.rcTypedTok_of_out
    {S : Sigs} {lctx : LCtx} {decl decl' : Decl .impure} (hout : DeclOut (lvOf lctx) decl decl')
    (hty : Decl.RcTyped S decl) (hu : Decl.UniqueBinders decl) (hl : Decl.LetsInLCtx lctx decl)
    (hra : Decl.ReuseUnannotated decl) (hrs : Decl.ResetsSized decl) (hro : Decl.ReusesObject decl)
    : Decl.RcTypedTok S decl' := by
  obtain ⟨v, rfl, hv⟩ := hout
  unfold Decl.RcTypedTok
  cases hc : decl.value with
  | extern e => rw [hc] at hv; subst hv; trivial
  | code c =>
    rw [hc] at hv
    obtain ⟨c', rfl, hc', hnd'⟩ := hv
    have hty' : RcTyped S decl.type (S.resultLayout decl.name) (fun _ => none) (paramsCtx decl.params) c := by
      unfold Decl.RcTyped at hty; rw [hc] at hty; exact hty
    have hu' : (Decl.paramIds decl ++ Code.binders c).Nodup := by
      have hu₀ := hu; unfold Decl.UniqueBinders at hu₀; rw [hc] at hu₀; exact hu₀
    have hl'
        : (∀ p ∈ decl.params.toList, lvOf lctx p.fvarId = none) ∧ Code.LetsIn (lvOf lctx) c := by
      unfold Decl.LetsInLCtx at hl; rw [hc] at hl; exact hl
    have hra' : Code.NoReuseAnnot (Code.reuseVars c) (Code.reuseVarsNonObj c) c := by
      unfold Decl.ReuseUnannotated at hra; rw [hc] at hra; exact hra
    have hrs' : Code.ResetsSized c := by unfold Decl.ResetsSized at hrs; rw [hc] at hrs; exact hrs
    have hro' : Code.ReusesObject c := by exact hro.code hc
    show RcTypedTok S decl.type (S.resultLayout decl.name) (fun _ => none) (paramsCtx decl.params) {} c'
    rcases hc' with rfl | hc'
    · have := Sem.RcTyped.toTok hty' {} fun _ => rfl
      have hJ : RcJCtx.toTok (fun _ => none) = fun _ => none := by funext j; rfl
      rwa [hJ] at this
    have hnd := (List.nodup_append.1 hu').2.1
    have hnd₁ := hnd' hu
    have hpar : ∀ y, y ∉ Decl.paramIds decl → paramsCtx decl.params y = none := fun y hy => by
      unfold paramsCtx; rw [RcCtx.bindParams_not_mem hy]
    have hpc
        : ∀ y i,
          paramsCtx decl.params y = some i
            → y ∈ Decl.paramIds decl ∧ i.mode ≠ .token ∧ i.ctor? = none
              ∧ (i.IsRef → i.ty.isPossibleRef = true) ∧ ¬i.IsExcl := by
      intro y i h
      obtain ⟨p, hp, rfl, rfl⟩ := paramsCtx_cases h
      refine ⟨List.mem_map_of_mem hp, ?_, rfl, ?_, ?_⟩
      · simp only [RcCtx.paramInfo, RcCtx.paramMode]
        split
        · split <;> simp
        · simp
      · intro hr
        simp only [VarInfo.IsRef, RcCtx.paramInfo, RcCtx.paramMode] at hr ⊢
        by_cases h1 : p.type.isPossibleRef = true
        · exact h1
        · simp [h1] at hr
      · rintro ⟨n', b', h'⟩
        simp only [RcCtx.paramInfo, RcCtx.paramMode] at h'
        split at h'
        · split at h' <;> simp at h'
        · simp at h'
    have hbc : ∀ x ∈ Code.binders c, x ∉ Decl.paramIds decl := fun x hx hp =>
      (List.nodup_append.1 hu').2.2 x hp x hx rfl
    have hbc' : ∀ x ∈ Code.binders c', x ∉ Decl.paramIds decl := fun x hx hp =>
      (List.nodup_append.1 hnd₁).2.2 x hp x hx rfl
    have hnt : ∀ t, ¬ IsTok (paramsCtx decl.params) t := fun t ⟨i, h1, h2⟩ => (hpc t i h1).2.1 h2
    have hLp : ∀ y, (paramsCtx decl.params y).isSome → lvOf lctx y = none := fun y hy => by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hpc y i hi).1
      exact hl'.1 p hp
    have hinv : Inv (lvOf lctx) (Code.reuseVars c) (Code.reuseVarsNonObj c) (Code.reuseVars c)
        (fun _ => none)
        (fun _ => none)
        (fun _ => none)
        (fun _ => none)
        (paramsCtx decl.params) c c' := {
      lets := hl'.2
      annot := hra'
      rsok := Code.rsOk_of c hnd (fun _ h => h) (fun _ h => h) (fun _ _ h => h) hro'
      fsub := fun _ h => h
      fbind := fun _ _ h => h
      sized := fun t _ ht _ => absurd ht (hnt t)
      wf :=
        wf_bindParams (fun _ _ _ _ _ h => by cases h) (fun _ _ => rfl) fun _ _ _ q hq => by cases hq
      cons := ⟨
        fun y i h he _ _ _ _ => (hpc y i h).2.2.2.2 he,
        fun y i h hr => (hpc y i h).2.2.2.1 hr,
        fun y i h hy => absurd (hpc y i h).1 (hbc y (Code.reuseVars_sub c y hy)),
        fun y i h _ _ e => by rw [hLp y (by simp [h])] at e; cases e
      ⟩
      toks := fun t ht => absurd ht (hnt t)
      tokL := fun t ht => absurd ht (hnt t)
      ab := fun t _ ht => absurd ht (hnt t)
      ri := fun _ _ h => by cases h
      pe := fun y i j q h' hy hL => by rw [hLp y (by simp [hy])] at hL; cases hL
      flag := fun _ _ h => by cases h
      nd := (List.nodup_append.1 hnd₁).2.1
      ndi := hnd
      bfresh := fun x hx => hpar x (hbc x hx)
      fresh := fun x hx => ⟨hpar x (hbc' x hx), rfl, fun _ _ h => by cases h⟩
      jrel := fun _ _ h => by cases h
      jbacks := fun _ _ h => by cases h
      jdom := fun _ _ h => by cases h
      ttok := fun _ _ h => by cases h
      jsub := fun _ _ h => by cases h
      rsz := hrs'
      rng := fun _ _ h => by cases h
      noShape := fun y _ i h => (hpc y i h).2.2.1
    }
    have hres :=
      Code.ERT.typed (S := S) (rt := decl.type) (rl? := S.resultLayout decl.name) hc' (Code.reuseVars c)
        (fun _ => none)
        (fun _ => none)
        (fun _ => none)
        (fun _ => none)
        (by funext t; rfl) _ hinv hty'
    have hΓ
        : oΓ (fun _ => none) (Code.reuseVars c) (paramsCtx decl.params)
          = paramsCtx decl.params := by
      funext y
      cases e : paramsCtx decl.params y with
      | none => exact cΓ_none e fun ⟨_, _, _, h, _⟩ => by cases h
      | some i =>
        obtain ⟨-, h1, h2, -⟩ := hpc y i e
        show cΓ (FlagOf (fun _ => none) (paramsCtx decl.params)) (Code.reuseVars c)
            (paramsCtx decl.params) y
          = some i
        rw [cΓ_some e (by revert h1; cases i.mode <;> simp [Mode.isTok])]
        unfold fgt
        split
        · rcases i with ⟨im, ity, ic⟩; simp only at h2 ⊢; rw [h2]
        · rfl
    rw [hΓ] at hres
    refine .weaken (RcCtx.DropsTo.refl _) (by rw [← hΓ]; exact cΓ_wf hinv.wf)
      ⟨fun t ti h => ?_, fun y f h => ?_, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩ hres
    · simp only [cX, hnt t, ↓ reduceIte] at h; cases h
    · exfalso
      have h' : factsOf (lvOf lctx) (fun _ => none) (paramsCtx decl.params) y = some f := h
      unfold factsOf at h'
      split at h'
      · rename_i hy; rw [hLp y hy] at h'; cases h'
      · cases h'

theorem listRel_mem {α β : Type} {R : α → β → Prop}
    : ∀ {as : List α} {bs : List β}, AlphaEqv.ListRel R as bs → ∀ b ∈ bs, ∃ a ∈ as, R a b
  | [], [], _, _, hb => by cases hb
  | a :: as, b' :: bs, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, h.1⟩
    · obtain ⟨a', h1, h2⟩ := listRel_mem h.2 b hb; exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    h.elim

/--
Every declaration that a successful run of `expandResetReuse` produces from RC-typed ones is
`RcTypedTok`.
-/
theorem expandResetReuse_rcTypedTok
    {S : Sigs} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : expandResetReuse.run decls ctx s = .ok (decls', s'))
    (hwf : Decls.WF decls) (hlets : ∀ decl ∈ decls, Decl.LetsInLCtx s.lctx decl)
    (hng : ∀ decl ∈ decls, NGenFresh s.ngen decl) (hty : ∀ decl ∈ decls, Sem.Decl.RcTyped S decl)
    (hra : ∀ decl ∈ decls, Decl.ReuseUnannotated decl) (hrs : ∀ decl ∈ decls, Decl.ResetsSized decl)
    (hro : ∀ decl ∈ decls, Decl.ReusesObject decl) (hinc : ∀ decl ∈ decls, Decl.IncsPos decl)
    (hdec : ∀ decl ∈ decls, Decl.ResetDecsOne decl)
    : ∀ decl' ∈ decls', Decl.RcTypedTok S decl' := by
  have hrel := (expandResetReuse_run_rel h hwf hlets hng hinc hdec).1
  intro decl' hd'
  obtain ⟨decl, hd, hout⟩ := listRel_mem hrel decl' (Array.mem_toList_iff.2 hd')
  have hd := Array.mem_toList_iff.1 hd
  exact Decl.rcTypedTok_of_out hout (hty decl hd) (hwf.decls decl hd).uniqueBinders (hlets decl hd)
    (hra decl hd) (hrs decl hd) (hro decl hd)

end Lean.Compiler.LCNF.ERSpec
