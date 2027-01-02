module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import all Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Calls without arguments in the output of `explicitBoxing` (`Shape.nullaryIn`): the calls of the
input stay, the casts of constants call auxiliary declarations, the auxiliary declarations call
constants that the input calls, and the boxed versions call declarations with parameters.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

theorem LetValue.Box.fap_size
    {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)} {Θ : TyCtx} {σ : CastVars}
    {v v' : LetValue .impure} (hv : LetValue.Box B S Θ σ v v')
    {f : Name} {as : Array (Arg .impure)} {h : Purity.impure = .impure} (he : v' = .fap f as h)
    : ∃ as₁, v = .fap f as₁ h ∧ as₁.size = as.size := by
  cases hv <;> cases he
  rename_i ha
  exact ⟨_, rfl, ha.1.symm⟩

section
variable
  {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout} {P : Name → Prop}

theorem Code.Box.nullaryIn
    (hA : ∀ a v t₁ t₂, Aux a v t₁ t₂ → P a)
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.NullaryIn P c₁ → Code.NullaryIn P c₂ := by
  refine h.allH_let
    (fun i hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)
    (fun _ _ _ _ _ hc f as hh hv has => ?_)
    (fun _ _ _ _ _ hv _ h f as hh he has => ?_)
    (fun _ _ _ _ _ _ _ _ hv _ => ⟨fun f as hh he has => ?_, fun _ _ _ he => nomatch he⟩)
  · cases hc with
    | box => nomatch hv
    | unbox => nomatch hv
    | aux a _ _ _ _ _ ha => cases hv; exact hA _ _ _ _ ha
  · obtain ⟨as₁, rfl, hsz⟩ := hv.fap_size he
    exact h _ _ _ rfl (hsz.trans has)
  · cases hv; cases he

end

theorem BoxConstCode.nullaryIn
    {P : Name → Prop} {v : LetValue .impure} {t₁ t₂ : Expr} {c : Code .impure}
    (h : BoxConstCode v t₁ t₂ c) (hv : ∀ f as hh, v = .fap f as hh → as.size = 0 → P f)
    : Code.NullaryIn P c := by
  unfold BoxConstCode at h
  split at h
  · obtain ⟨rfl, -⟩ := h
    exact ⟨hv, fun _ _ _ he => (nomatch he), trivial⟩
  · exact h.elim

theorem BoxedTail.nullaryIn
    {P : Name → Prop} {rt : Expr} {res : FVarId} {c : Code .impure} (h : BoxedTail rt res c)
    : Code.NullaryIn P c := by
  unfold BoxedTail at h
  split at h
  · trivial
  · exact ⟨fun _ _ _ he => (nomatch he), trivial⟩
  · exact h.elim

theorem BoxedCode.nullaryIn
    {P : Name → Prop} {f : Name} {ps qs : Array (Param .impure)} {rt : Expr} (hps : ps.size ≠ 0)
    : ∀ {σ : CastVars} {c : Code .impure}, BoxedCode f ps qs rt σ c → Code.NullaryIn P c
  | _, _, .unbox _ _ _ _ _ hk => ⟨fun _ _ _ he => (nomatch he), BoxedCode.nullaryIn hps hk⟩
  | _, _, .call _ _ _ _ hsz _ _ _ ht =>
    ⟨fun _ _ _ he has => by cases he; exact absurd (hsz.symm.trans has) hps, ht.nullaryIn⟩

/--
The calls without arguments in the output of the pass satisfy `P` if those in the input do and if
`P` holds for the auxiliary declarations that casts may call.
-/
theorem Shape.nullaryIn
    {env : Environment} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {cache : List (AuxDeclCacheKey × Name)} {decls : Array (Decl .impure)}
    {auxs : List (List (Decl .impure))} {outs boxeds : List (Decl .impure)}
    {decls' : Array (Decl .impure)} {P : Name → Prop}
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    (hfr : NamesFresh decls auxs boxeds)
    (hunsavedRL : ∀ d ∈ decls, ∀ i, R[d.name ++ (`_boxed_const).appendIndexAfter i]? = none)
    (hnullRL : ∀ d ∈ decls, d.params = #[] → R[d.name]? = none)
    (hin : ∀ d ∈ decls, ∀ c, d.value = .code c → Code.NullaryIn P c)
    (hA : ∀ a v t₁ t₂,
      ((∃ as ∈ auxs, ∃ d ∈ as, d.name = a ∧ BoxConstDecl v t₁ t₂ d)
          ∨ CachedBoxConst cache a v t₁ t₂)
        → P a)
    : ∀ d ∈ decls', ∀ c, d.value = .code c → Code.NullaryIn P c := by
  obtain ⟨Aux, hrel, hlen, hauxs, hAux, hboxv, hdecls'⟩ := hshape
  intro d hd c hc
  have hd'' : d ∈ decls'.toList := by simpa using hd
  rw [hdecls'] at hd''
  rcases List.mem_append.1 hd'' with hpre | hb
  · rcases (perm_pre hlen).mem_iff.1 hpre |> List.mem_append.1 with hda | hout'
    · obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hda
      obtain ⟨v, t₁, t₂, -, ⟨-, -, c', hv, hcode⟩, -, -, -, src, hsrc, cs, ld, hcs, hld, hldv, -⟩ :=
        hauxs as has d hda
      rw [hc] at hv
      cases hv
      exact hcode.nullaryIn fun f as' hh he has' =>
        Code.AllH.letDecls (hin src (by simpa using hsrc) cs hcs) ld hld f as' hh (hldv.trans he)
          has'
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
      exact hr.prop (Pc := Code.NullaryIn P) (Qc := Code.NullaryIn P)
        (fun hb hq => hb.nullaryIn (fun a v t₁ t₂ ha => hA a v t₁ t₂ (hAux a v t₁ t₂ ha)) hq)
        (fun c s hc => (ElimDeadSpec.Code.ed_elimDead c s).allH hc)
        (hin d₁ (by simpa using hd₁)) c hc
  · obtain ⟨d₀, hd₀, hbv⟩ := hboxv.exists_of_mem_right hb
    obtain ⟨c', hv, hcode | ⟨_, _, _, _, rfl⟩⟩ := hbv.body
    · rw [hc] at hv
      cases hv
      obtain ⟨hd₀pre, hreq⟩ := List.mem_filter.1 hd₀
      refine hcode.nullaryIn (by
        rw [hbv.params]
        intro h0
        have hp : d₀.params = #[] := Array.eq_empty_of_size_eq_zero h0
        have hrl : R[d₀.name]? = none := by
          rcases (perm_pre hlen).mem_iff.1 hd₀pre |> List.mem_append.1 with hda | hout'
          · obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hda
            obtain ⟨src, hsrc, i, hn⟩ := hfr.auxNames as has d₀ hda
            rw [hn]; exact hunsavedRL src (by simpa using hsrc) i
          · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
            obtain ⟨hn, hps, -⟩ := hr.name_params_code
            rw [hn]; exact hnullRL d₁ (by simpa using hd₁) (hps ▸ hp)
        exact RequiresBoxedVersion.params_ne hreq hrl hp)
    · rw [hc] at hv
      cases hv
      exact trivial

end Lean.Compiler.LCNF.ExplicitBoxingSpec
