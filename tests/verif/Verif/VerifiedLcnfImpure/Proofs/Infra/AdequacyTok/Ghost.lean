module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.AdequacyTok.Rebase
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Ghost variables: the references that a reused token holds for the fields of its object are held by
variables that the code never mentions, so that the simulation of `RcTyped` code keeps them.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- A ghost variable holds one reference. -/
def ghostInfo : VarInfo := { mode := .obj 1 false none, ty := ImpureType.tobject }

/-- `Γ` together with the ghost variables `gs`. -/
def RcCtx.withGhosts (Γ : RcCtx) (gs : List FVarId) : RcCtx := fun y =>
  if y ∈ gs then some ghostInfo else Γ y

namespace RcCtx

variable {Γ Γ₁ : RcCtx} {gs : List FVarId}

theorem withGhosts_of_not_mem {y : FVarId} (h : y ∉ gs) : Γ.withGhosts gs y = Γ y := by
  simp [withGhosts, h]

theorem withGhosts_of_mem {y : FVarId} (h : y ∈ gs) : Γ.withGhosts gs y = some ghostInfo := by
  simp [withGhosts, h]

theorem set_withGhosts {y : FVarId} (h : y ∉ gs) (i : Option VarInfo)
    : (Γ.withGhosts gs).set y i = (Γ.set y i).withGhosts gs := by
  funext z
  by_cases hz : z ∈ gs
  · have hzy : z ≠ y := fun e => h (e ▸ hz)
    rw [set_ne _ _ hzy, withGhosts_of_mem hz, withGhosts_of_mem hz]
  · rw [withGhosts_of_not_mem hz]
    by_cases hzy : z = y
    · subst hzy; simp
    · rw [set_ne _ _ hzy, set_ne _ _ hzy, withGhosts_of_not_mem hz]

theorem bind_withGhosts {x : FVarId} (h : x ∉ gs) (ty : Expr) (m : Mode) (c : Option CtorInfo)
    : (Γ.withGhosts gs).bind x ty m c = (Γ.bind x ty m c).withGhosts gs :=
  set_withGhosts h _

theorem consumeN_withGhosts {y : FVarId} (h : y ∉ gs) (k : Nat)
    : (Γ.withGhosts gs).consumeN y k = (Γ.consumeN y k).map (·.withGhosts gs) := by
  unfold consumeN
  rw [withGhosts_of_not_mem h]
  split
  · rfl
  · rfl
  · split
    · simp only [Option.map_some]; rw [set_withGhosts h]
    · rfl
  · rfl

theorem consumeArgs_withGhosts
    : ∀ {as : List (Arg .impure)} {Γ : RcCtx},
      (∀ y, Arg.fvar y ∈ as → y ∉ gs)
        → (Γ.withGhosts gs).consumeArgs as = (Γ.consumeArgs as).map (·.withGhosts gs)
  | [], _, _ => rfl
  | a :: as, Γ, h => by
    simp only [consumeArgs]
    have h₀ : (Γ.withGhosts gs).consumeArg a = (Γ.consumeArg a).map (·.withGhosts gs) := by
      cases a with
      | fvar y => exact consumeN_withGhosts (h y (by simp)) 1
      | _ => rfl
    rw [h₀]
    cases Γ.consumeArg a with
    | none => rfl
    | some Γ₀ =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact consumeArgs_withGhosts fun y hy => h y (by simp [hy])

theorem consumeArgsWith_withGhosts
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)} {Γ : RcCtx},
      (∀ y, Arg.fvar y ∈ as → y ∉ gs)
        → (Γ.withGhosts gs).consumeArgsWith ps as
          = (Γ.consumeArgsWith ps as).map (·.withGhosts gs) := fun h => by
  simp only [RcCtx.consumeArgsWith_eq]
  exact consumeArgs_withGhosts fun y hy => h y (mem_ownedCallArgs hy)

theorem unexcl_withGhosts : (Γ.withGhosts gs).unexcl = Γ.unexcl.withGhosts gs := by
  funext z
  rw [unexcl_apply]
  by_cases hz : z ∈ gs
  · rw [withGhosts_of_mem hz, withGhosts_of_mem hz]; rfl
  · rw [withGhosts_of_not_mem hz, withGhosts_of_not_mem hz, unexcl_apply]

theorem WF.withGhosts (h : Γ.WF) : (Γ.withGhosts gs).WF := by
  intro x i n e ps hx hm p hp
  by_cases hxg : x ∈ gs
  · rw [withGhosts_of_mem hxg] at hx; cases hx; cases hm
  rw [withGhosts_of_not_mem hxg] at hx
  by_cases hpg : p ∈ gs
  · exact ⟨
      ghostInfo,
      withGhosts_of_mem hpg,
      trivial,
      by simp [IsIgnoredTy, ghostInfo, ImpureType.tobject, ImpureType.erased, ImpureType.void]
    ⟩
  · rw [withGhosts_of_not_mem hpg]; exact h x i n e ps hx hm p hp

theorem Live.withGhosts {y : FVarId} (h : Γ.Live y) : (Γ.withGhosts gs).Live y := by
  by_cases hy : y ∈ gs
  · exact ⟨ghostInfo, withGhosts_of_mem hy, trivial⟩
  · rwa [Live, withGhosts_of_not_mem hy]

theorem ArgObj.withGhosts {a : Arg .impure} (h : Γ.ArgObj a) : (Γ.withGhosts gs).ArgObj a := by
  cases a with
  | fvar y =>
    by_cases hy : y ∈ gs
    · exact ⟨ghostInfo, withGhosts_of_mem hy, .inl (by decide)⟩
    · simpa [ArgObj, withGhosts_of_not_mem hy] using h
  | _ => trivial

end RcCtx

theorem ArgsFit.withGhosts {Γ : RcCtx} {gs : List FVarId} (hg : ∀ g ∈ gs, Γ g = none)
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      ArgsFit Γ ps as → ArgsFit (Γ.withGhosts gs) ps as
  | p :: ps, a :: as, ⟨h₁, h₂⟩ => by
    refine ⟨?_, ArgsFit.withGhosts hg h₂⟩
    cases a with
    | fvar y =>
      obtain ⟨i, hi, h⟩ := h₁
      have hy : y ∉ gs := fun hy => by rw [hg y hy] at hi; cases hi
      exact ⟨i, by rw [RcCtx.withGhosts_of_not_mem hy]; exact hi, h⟩
    | _ => exact h₁
  | [], _, _
  | _ :: _, [], _ =>
    trivial

theorem ArgsFit.not_ghost
    {Γ : RcCtx} {gs : List FVarId} (hg : ∀ g ∈ gs, Γ g = none)
    {ps : List (Param .impure)} {as : List (Arg .impure)}
    (h : ArgsFit Γ ps as) (hl : ps.length = as.length)
    (y : FVarId) (hy : Arg.fvar y ∈ as)
    : y ∉ gs := fun hyg => by
  simpa [hg y hyg] using argsFit_dom h hl hy

theorem BorrowArgsLive.withGhosts {Γ : RcCtx} {gs : List FVarId}
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      BorrowArgsLive Γ ps as → BorrowArgsLive (Γ.withGhosts gs) ps as
  | p :: ps, a :: as, ⟨h₁, h₂⟩ => by
    refine ⟨fun hb => ?_, BorrowArgsLive.withGhosts h₂⟩
    cases a with
    | fvar y => exact RcCtx.Live.withGhosts (h₁ hb)
    | _ => trivial
  | [], _, _
  | _ :: _, [], _ =>
    trivial

section

variable
  {S : Sigs} {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {v : LetValue .impure} {gs : List FVarId}

/-- A `let` that does not mention the ghosts keeps them. -/
theorem LetTyped.withGhosts (h : LetTyped S Γ x ty v Γ') (hg : ∀ g ∈ gs, Γ g = none) (hx : x ∉ gs)
    : LetTyped S (Γ.withGhosts gs) x ty v (Γ'.withGhosts gs) := by
  have hng : ∀ {y i}, Γ y = some i → y ∉ gs := fun hy hyg => by rw [hg _ hyg] at hy; cases hy
  have hlk : ∀ {y i}, Γ y = some i → Γ.withGhosts gs y = some i := fun hy => by
    rw [RcCtx.withGhosts_of_not_mem (hng hy)]; exact hy
  have hobjs
      : ∀ {as : Array (Arg .impure)},
        (∀ a ∈ as.toList, Γ.ArgObj a) → ∀ y, Arg.fvar y ∈ as.toList → y ∉ gs := fun h y hy => by
    obtain ⟨i, hi, -⟩ := h _ hy; exact hng hi
  cases h with
  | lit hl => rw [← RcCtx.bind_withGhosts hx]; exact .lit hl
  | erased ho => rw [← RcCtx.bind_withGhosts hx]; exact .erased ho
  | ctor hty hobj hcidx hsize hc =>
    rw [← RcCtx.bind_withGhosts hx]
    refine .ctor hty (fun a ha => (hobj a ha).withGhosts) hcidx hsize ?_
    rw [RcCtx.consumeArgs_withGhosts (hobjs hobj), hc]
    rfl
  | oproj hty hy hj =>
    rw [← RcCtx.bind_withGhosts hx]; exact .oproj hty (hlk hy) hj
  | uproj hty hy hj =>
    rw [← RcCtx.bind_withGhosts hx]; exact .uproj hty (hlk hy) hj
  | sproj hty hy hj =>
    rw [← RcCtx.bind_withGhosts hx]; exact .sproj hty (hlk hy) hj
  | unbox hty hy hl ho =>
    rw [← RcCtx.bind_withGhosts hx]; exact .unbox hty (hlk hy) hl ho
  | box hty hty' hy hl hj =>
    rw [← RcCtx.bind_withGhosts hx]; exact .box hty hty' (hlk hy) hl hj
  | const hrt hk hig =>
    rw [← RcCtx.bind_withGhosts hx, ← RcCtx.unexcl_withGhosts]; exact .const hrt hk hig
  | fap hne hder hps hrt hk hig hlen hfit hc hwf hbl =>
    have hag := ArgsFit.not_ghost hg hfit (by simpa using hlen)
    rw [← RcCtx.bind_withGhosts hx, ← RcCtx.unexcl_withGhosts]
    refine .fap hne hder hps hrt hk hig hlen (hfit.withGhosts hg) ?_ hwf.withGhosts hbl.withGhosts
    rw [RcCtx.consumeArgsWith_withGhosts hag, hc]
    rfl
  | @fapDerived f as h' ps rt idxs Γ₁ qs hne hder hps hrt hk hig hlen hfit hc hwf hbl hq₁ hq₂ =>
    have hag := ArgsFit.not_ghost hg hfit (by simpa using hlen)
    have hmem : ∀ {i q}, as[i]? = some (Arg.fvar q) → q ∉ gs := fun h =>
      hag _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? h))
    rw [← RcCtx.bind_withGhosts hx, ← RcCtx.unexcl_withGhosts]
    refine .fapDerived hne hder hps hrt hk hig hlen (hfit.withGhosts hg) ?_ hwf.withGhosts
      hbl.withGhosts
      (fun q hq => ?_)
      (fun i hi q hq => ?_)
    · rw [RcCtx.consumeArgsWith_withGhosts hag, hc]; rfl
    · obtain ⟨i, hi, hiq, j, hj, hr⟩ := hq₁ q hq
      exact ⟨i, hi, hiq, j, by rw [RcCtx.withGhosts_of_not_mem (hmem hiq)]; exact hj, hr⟩
    · rcases hq₂ i hi q hq with h | ⟨j, hj, hjm⟩
      · exact .inl h
      · exact .inr ⟨j, by rw [RcCtx.withGhosts_of_not_mem (hmem hq)]; exact hj, hjm⟩
  | pap hty hconv hobj hc =>
    rw [← RcCtx.bind_withGhosts hx]
    refine .pap hty hconv (fun a ha => (hobj a ha).withGhosts) ?_
    rw [RcCtx.consumeArgs_withGhosts (hobjs hobj), hc]
    rfl
  | @ap f as Γ₀ Γ₁ hty hfo hobj hc₀ hc₁ hwf =>
    obtain ⟨i, hi, hio⟩ := hfo
    have hf : f ∉ gs := hng hi
    rw [← RcCtx.bind_withGhosts hx, ← RcCtx.unexcl_withGhosts]
    refine .ap hty ⟨i, hlk hi, hio⟩
      (fun a ha => (hobj a ha).withGhosts)
      (Γ₀ := Γ₀.withGhosts gs) ?_ ?_ hwf.withGhosts
    · simp only [RcCtx.consume] at hc₀ ⊢; rw [RcCtx.consumeN_withGhosts hf, hc₀]; rfl
    · rw [RcCtx.consumeArgs_withGhosts (hobjs hobj), hc₁]; rfl
  | reset hpr hy hm hc =>
    rw [← RcCtx.bind_withGhosts hx]
    refine .reset hpr (hlk hy) hm ?_
    simp only [RcCtx.consume]
    rw [RcCtx.consumeN_withGhosts (hng hy)]
    simp only [RcCtx.consume] at hc
    rw [hc]
    rfl
  | reuse hty hy hm hr hcidx hsize hobj hc =>
    rw [← RcCtx.bind_withGhosts hx]
    refine .reuse hty (hlk hy) hm hr hcidx hsize (fun a ha => (hobj a ha).withGhosts) ?_
    rw [RcCtx.set_withGhosts (hng hy), RcCtx.consumeArgs_withGhosts (hobjs hobj), hc]
    rfl

end

theorem RcCtx.DropsTo.withGhosts {Γ Γ' : RcCtx} {gs : List FVarId} (h : Γ.DropsTo Γ')
    : (Γ.withGhosts gs).DropsTo (Γ'.withGhosts gs) := by
  intro y
  by_cases hy : y ∈ gs
  · rw [RcCtx.withGhosts_of_mem hy, RcCtx.withGhosts_of_mem hy]
    exact ⟨rfl, .inr rfl, rfl, by simp, .inl rfl⟩
  · rw [RcCtx.withGhosts_of_not_mem hy, RcCtx.withGhosts_of_not_mem hy]; exact h y

end Lean.Compiler.LCNF.Sem
