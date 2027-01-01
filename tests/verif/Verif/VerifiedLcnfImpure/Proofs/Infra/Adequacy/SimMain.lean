module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.SimApply
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The simulation of the let values of RC-typed code (`sim_letValue`). -/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

section

variable
  {S : Sigs} {consts : Name → Prop} {G : Name → Impure.Val → Prop} {Init : Name → Prop} {Δp : Impure.Env}

/-- The `let` instructions. -/
theorem sim_letValue
    (hG : Δp.AdmitsConsts consts G) (hcs : ∀ c, consts c → S.params c = some #[])
    (hSrl : S.ResultLayoutsOk)
    {σ₀ σ : Heap.State} {R : List Heap.Val} {E : List Addr} {Γ Γ' Γ'' : RcCtx} {ρp : Impure.ValEnv}
    {ρh : Heap.ValEnv} {x : FVarId} {ty : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {Kp : Impure.Post} {K : Impure.Trace → Heap.Val → Heap.State → Prop}
    (hlet : LetTyped S Γ x ty v Γ') (hd : Γ'.DropsTo Γ'')
    (hwf : Γ''.WF) (hinv : SimInv S consts G Init σ₀ R E σ Γ ρp ρh) (hxΓ : Γ x = none)
    (hnull : ∀ f as h, v = .fap f as h → as.size = 0 → NullaryOk S consts Init f)
    (hwp : Impure.LetValue.wp S Δp ρp ty v t Kp) (hKp : ∀ t r, Kp t r → r.HasTy ty)
    (hK : LetCont S consts G Init σ₀ R E Γ'' ρp ρh x ty Kp K σ)
    : Heap.LetValue.wp S (Heap.ofImpure S consts G Init Δp) ρh ty v t σ K := by
  cases hlet with
  | lit hl => exact sim_lit hinv hxΓ hl hd hwf hwp hKp hK
  | erased hobj => exact sim_erased hinv hxΓ hobj hd hwf hwp hKp hK
  | ctor hty hobj hcidx hsize hcons =>
    exact sim_ctor (Δp := Δp) hinv hxΓ hty hobj hcidx hsize hcons hd hwf hwp hKp hK
  | oproj hty hy hj =>
    exact sim_oproj (Δp := Δp) hinv hxΓ hty hy hj hd hwf hwp hKp hK
  | uproj hty hy hj =>
    exact sim_uproj (Δp := Δp) hinv hxΓ hty hy hj hd hwf hwp hKp hK
  | sproj hty hy hj =>
    exact sim_sproj (Δp := Δp) hinv hxΓ hty hy hj hd hwf hwp hKp hK
  | unbox hty hy hl hj =>
    exact sim_unbox (Δp := Δp) hinv hxΓ hty hy hl hj hd hwf hwp hKp hK
  | box hty hty' hy hl hj =>
    exact sim_box (Δp := Δp) hinv hxΓ hty hty' hy hl hj hd hwf hwp hKp hK
  | const hrt hk hig =>
    exact sim_const hG hcs hSrl.1 hinv hxΓ (hnull _ _ _ rfl rfl) hrt hk hd hwf hwp hKp hK
  | fap hne hder hps hrt hk hig hlen hfit hcons hwf₁ hbl =>
    exact sim_fap hcs hinv hxΓ hne hder hps hrt hk hlen hfit hcons hwf₁ hbl hd hwf hwp hKp hK
  | fapDerived hne hder hps hrt hk hig hlen hfit hcons hwf₁ hbl hq₁ hq₂ =>
    exact sim_fapDerived hcs hinv hxΓ hne hder (hSrl.2 _ (by simp [hder])) hps hrt hk hlen hfit
      hcons hwf₁ hbl hq₁ hq₂ hd hwf hwp hKp hK
  | pap hty hconv hobj hcons =>
    exact sim_pap (Δp := Δp) hinv hxΓ hty hconv hobj hcons hd hwf hwp hKp hK
  | ap hty hfo hobj hc₀ hc₁ _ =>
    exact sim_ap hcs hinv hxΓ hty hfo hobj hc₀ hc₁ hd hwf hwp hKp hK
  | reset hpr hy hm hcons =>
    exact sim_reset (Δp := Δp) hinv hxΓ hpr hy hm hcons hd hwf hwp hKp hK
  | reuse hty hy hm hisref hcidx hsize hobj hcons =>
    exact sim_reuse (Δp := Δp) hinv hxΓ hty hy hm hisref hcidx hsize hobj hcons hd hwf hwp hKp hK

end

end Lean.Compiler.LCNF.Sem
