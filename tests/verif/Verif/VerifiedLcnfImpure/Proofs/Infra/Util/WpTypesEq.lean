module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Wp
import all Lean.Compiler.LCNF.Basic

/-!
The Impure-level semantics only depends on the parameter and result types of the signatures, not on
the borrow annotations or names of the parameters: `Impure.Code.Wp` and `Impure.ModuleOk` are the same for
signatures with the same types (`Sigs.SameTypes`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

def paramTypes (ps : Array (Param .impure)) : List Expr := ps.toList.map (·.type)

/-- `sig₁` and `sig₂` have the same parameter types, result types, and result layouts. -/
structure Sigs.SameTypes (sig₁ sig₂ : Sigs) : Prop where
  params : ∀ f, (sig₁.params f).map paramTypes = (sig₂.params f).map paramTypes
  ret : ∀ f, sig₁.ret f = sig₂.ret f
  resultLayout : ∀ f, sig₁.resultLayout f = sig₂.resultLayout f

theorem Sigs.SameTypes.refl (sig : Sigs) : Sigs.SameTypes sig sig :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Sigs.SameTypes.symm {sig₁ sig₂ : Sigs} (h : Sigs.SameTypes sig₁ sig₂)
    : Sigs.SameTypes sig₂ sig₁ :=
  ⟨fun f => (h.params f).symm, fun f => (h.ret f).symm, fun f => (h.resultLayout f).symm⟩

theorem Sigs.SameTypes.exists_params
    {sig₁ sig₂ : Sigs} (h : Sigs.SameTypes sig₁ sig₂)
    {f : Name} {ps₂ : Array (Param .impure)} (hf : sig₂.params f = some ps₂)
    : ∃ ps₁, sig₁.params f = some ps₁ ∧ paramTypes ps₁ = paramTypes ps₂ := by
  have := h.params f
  rw [hf] at this
  cases h₁ : sig₁.params f with
  | none => rw [h₁] at this; cases this
  | some ps₁ => rw [h₁] at this; exact ⟨ps₁, rfl, Option.some.inj this⟩

theorem paramTypes_size {ps₁ ps₂ : Array (Param .impure)} (h : paramTypes ps₁ = paramTypes ps₂)
    : ps₁.size = ps₂.size := by
  have := congrArg List.length h
  simpa [paramTypes] using this

theorem Sigs.SameTypes.arity {sig₁ sig₂ : Sigs} (h : Sigs.SameTypes sig₁ sig₂) (f : Name)
    : (sig₁.params f).map (·.size) = (sig₂.params f).map (·.size) := by
  have := congrArg (Option.map List.length) (h.params f)
  simpa [Option.map_map, Function.comp_def, paramTypes] using this

theorem Impure.Call.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {f : Name} {args : List Val} {t : Impure.Trace} {K : Impure.Post}
    : Impure.Call sig₁ Δ f args t K → Impure.Call sig₂ Δ f args t K
  | ⟨ha, P, hP, hPK⟩ => ⟨
    fun _ hps₂ =>
      let ⟨ps₁, hps₁, he⟩ := hs.exists_params hps₂
      Val.HasTys.of_types_eq he (ha ps₁ hps₁),
    P,
    hP,
    fun t' r hr ht hrl =>
      hPK t' r hr (fun rt h => ht rt (hs.ret f ▸ h)) (fun rl h => hrl rl (hs.resultLayout f ▸ h))
  ⟩

theorem Impure.ValuesCall.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {rs : List (Param .impure)} {f : Name} {args : List Val} {t : Impure.Trace}
    {K : Impure.Trace → List Val → Prop}
    : Impure.ValuesCall sig₁ Δ rs f args t K → Impure.ValuesCall sig₂ Δ rs f args t K :=
  Impure.Call.of_typesEq hs

theorem Impure.Apply.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂) {Δ : Env} {K : Impure.Post}
    : ∀ {fn args t}, Impure.Apply sig₁ Δ fn args t K → Impure.Apply sig₂ Δ fn args t K := by
  intro fn args t
  induction h : args.length using Nat.strongRecOn generalizing fn args t with
  | _ n ih =>
    subst h
    cases fn <;> simp only [Impure.Apply]
    case erased => split <;> exact id
    case clo =>
      split
      · exact id
      · intro ⟨⟨ps₁, hps₁, hsz⟩, h⟩
        obtain ⟨ps₂, hps₂, he⟩ := hs.symm.exists_params hps₁
        refine ⟨⟨ps₂, hps₂, (paramTypes_size he).trans hsz⟩, ?_⟩
        revert h
        split
        · exact id
        split
        · exact id
        split
        · exact Impure.Call.of_typesEq hs
        · refine fun hc =>
            Impure.Call.of_typesEq hs (Impure.Call.mono (.refl _) (fun _ r hr => ih _ ?_ rfl hr) hc)
          simp only [List.length_drop]
          omega
    all_goals split <;> exact id

theorem Impure.LetValue.wp_of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace} {K : Impure.Post}
    : LetValue.wp sig₁ Δ ρ type v t K → LetValue.wp sig₂ Δ ρ type v t K := by
  cases v <;> simp only [LetValue.wp]
  case fvar => exact Option.Holds.mono_bind fun _ => .mono_bind fun _ => Impure.Apply.of_typesEq hs
  case fap => exact Option.Holds.mono_bind fun _ => Impure.Call.of_typesEq hs
  case pap => simp only [hs.arity]; exact id
  all_goals exact id

mutual

theorem Impure.Code.Wp.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {Q : Impure.Post} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace} {c : Code .impure}
    : Code.Wp sig₁ Δ J ρ t Q c → Code.Wp sig₂ Δ J ρ t Q c
  | .let K hK hty hk =>
    .let K (LetValue.wp_of_typesEq hs hK) hty fun t' r hr => (hk t' r hr).of_typesEq hs
  | .letValues K hargs hvc hk =>
    .letValues K hargs (ValuesCall.of_typesEq hs hvc)
      fun t' vs h => (hk t' vs h).of_typesEq hs
  | .jp Jj hJj hk => .jp Jj (fun t' vs h => (hJj t' vs h).of_typesEq hs) (hk.of_typesEq hs)
  | .jmp h₁ h₂ => .jmp h₁ h₂
  | .cases h₁ h₂ h₃ h₄ hk => .cases h₁ h₂ h₃ h₄ (hk.of_typesEq hs)
  | .ret h₁ h₂ => .ret h₁ h₂
  | .returnValues h₁ h₂ h₃ => .returnValues h₁ h₂ h₃
  | .oset h₁ h₂ h₃ hk => .oset h₁ h₂ h₃ (hk.of_typesEq hs)
  | .uset h₁ h₂ h₃ hk => .uset h₁ h₂ h₃ (hk.of_typesEq hs)
  | .sset h₁ h₂ h₃ h₄ hk => .sset h₁ h₂ h₃ h₄ (hk.of_typesEq hs)
  | .setTag h₁ h₂ hk => .setTag h₁ h₂ (hk.of_typesEq hs)
  | .inc hk => .inc (hk.of_typesEq hs)
  | .dec hk => .dec (hk.of_typesEq hs)
  | .del hk => .del (hk.of_typesEq hs)

theorem Impure.Code.WpJp.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {Q : Impure.Post} {J : JEnv} {ρ : ValEnv} {j : FVarId} {ps : Array (Param .impure)}
    {body : Code .impure} {t : Impure.Trace} {vs : List Val}
    : Code.WpJp sig₁ Δ J ρ Q j ps body t vs → Code.WpJp sig₂ Δ J ρ Q j ps body t vs
  | .intro Jj hJj hlen hty hb =>
    .intro Jj (fun t' ws h => (hJj t' ws h).of_typesEq hs) hlen hty (hb.of_typesEq hs)

end

theorem Impure.Decl.wp_of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {decl : Decl .impure} {args : List Val} {t : Impure.Trace} {Q : Impure.Post}
    : Decl.wp sig₁ Δ decl args t Q → Decl.wp sig₂ Δ decl args t Q :=
  Decl.wp_of_body rfl rfl rfl
    (fun _ hv => ⟨_, hv, fun _ => Code.Wp.of_typesEq hs⟩)
    (fun _ => id)
    (fun _ => Impure.Call.of_typesEq hs)
    (hrl := (hs.resultLayout decl.name).symm)

theorem Sigs.SameTypes.impureSigAgrees
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {f : Name} {decl : Decl .impure}
    (h : ∃ s, sig₁ f = some s ∧ Impure.Decl.SigAgrees s.signature decl)
    : ∃ s, sig₂ f = some s ∧ Impure.Decl.SigAgrees s.signature decl := by
  obtain ⟨s₁, hs₁, ht, hp⟩ := h
  have hr := hs.ret f
  have hq := hs.params f
  simp only [Sigs.ret, Sigs.params, hs₁, Option.map_some] at hr hq
  cases hs₂ : sig₂ f with
  | none => rw [hs₂] at hr; cases hr
  | some s₂ =>
    rw [hs₂] at hr hq
    simp only [Option.map_some, Option.some.injEq, paramTypes] at hr hq
    exact ⟨s₂, rfl, hr ▸ ht, hq ▸ hp⟩

theorem Impure.ModuleOk.of_typesEq
    {sig₁ sig₂ : Sigs} (hs : Sigs.SameTypes sig₁ sig₂)
    {Δ : Env} {decls : Array (Decl .impure)} (h : ModuleOk sig₁ Δ decls)
    : ModuleOk sig₂ Δ decls := ⟨
  fun d hd args t Q hΔ => Decl.wp_of_typesEq hs (h.1 d hd args t Q hΔ),
  fun d hd => hs.impureSigAgrees (h.2 d hd)
⟩

end Lean.Compiler.LCNF.Sem
