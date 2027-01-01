module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReset
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.TypedReset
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
import all Lean.Compiler.LCNF.Semantics.Generic.Sigs
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcTypedTok
import all Lean.Compiler.LCNF.Basic
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Frame
import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Ctx

/-!
The `reset` in the typing proof of the output of `expandResetReuse`: the join point that receives
the token, and the hot and cold paths after `isShared`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem Classical

theorem jumpsTo_of
    {X X' : TokCtx} {ji : JInfoTok} (h : X.JumpsTo ji) (ht : ∀ y, X'.toks y = X.toks y)
    (hf : ∀ y q j, ji.flds y = some (q, j) → X'.flds y = X.flds y)
    : X'.JumpsTo ji := ⟨
  fun t ti h' => by rw [ht t]; exact h.1 t ti h',
  fun y q j h' hq => by rw [hf y q j h']; exact h.2 y q j h' hq
⟩

/-! ## The hot path -/

/-- The hot path of a `reset` for the fields before `m`. -/
def fastCodeR (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name) (m : Nat)
    : Code .impure :=
  (List.range m).foldl (init := .jmp rj #[.fvar p, .fvar c]) fun code idx =>
    if mask[idx]!.isSome then
      code
    else
      .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩ (.dec (us idx).1 1 true false none code)

theorem resetFastF_eq {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name}
    : resetFastF p mask rj c us = fastCodeR p mask rj c us mask.size :=
  rfl

theorem fastCodeR_succ
    {p : FVarId} {mask : Mask} {rj c : FVarId} {us : Nat → FVarId × Name} (m : Nat)
    : fastCodeR p mask rj c us (m + 1)
      = if mask[m]!.isSome then
          fastCodeR p mask rj c us m
        else
          .let ⟨(us m).1, (us m).2, tobject, .oproj m p⟩
            (.dec (us m).1 1 true false none (fastCodeR p mask rj c us m)) := by
  unfold fastCodeR; rw [List.range_succ, List.foldl_append]; rfl

theorem reset_fast
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {ji : JInfoTok}
    {G : List Nat} {tp fp : Param .impure}
    {Γ : RcCtx} {p rj c : FVarId} {mask : Mask} {us : Nat → FVarId × Name} {ty : Expr}
    (hJ : J rj = some ji) (hk : ji.kind = .reset G) (hps : ji.params.toList = [tp, fp])
    (hc : Γ c = some ⟨.nonref, uint8, none⟩) (hG : ∀ j < mask.size, j ∈ G)
    (hu : ∀ idx < mask.size,
      mask[idx]! = none
        → Γ (us idx).1 = none ∧ (us idx).1 ≠ c ∧ (us idx).1 ≠ p
          ∧ ∀ y q j, ji.flds y = some (q, j) → y ≠ (us idx).1)
    (hwf : Γ.WF) (hdrop : Γ.DropsTo ji.ctx)
    : ∀ m ≤ mask.size, ∀ (X : TokCtx) (G₀ : List Nat),
      X.toks p = some ⟨ty, none, G₀⟩ → (∀ j ∈ G₀, j < mask.size)
        → (∀ j < m, mask[j]! = none → j ∉ G₀) → X.bools c = some false
        → (X.setTok p none).JumpsTo ji
        → (∀ y k, ji.flds y = some (tp.fvarId, k) → X.flds y = some (p, k))
        → (∀ idx < mask.size, mask[idx]! = none → X.toks (us idx).1 = none)
        → RcTypedTok S rt rl? J Γ X (fastCodeR p mask rj c us m)
  | 0, _, X, G₀, htp, hg, _, hb, hjt, hfl, _ =>
    .jmpReset hJ hk hps hc rfl hb
      (fun x hx => by
        cases hx
        exact ⟨_, htp, rfl, rfl, fun k hk' => hG k (hg k hk'), hjt, hfl⟩)
      (fun h => nomatch h)
      hdrop
  | m + 1, hm, X, G₀, htp, hg, hni, hb, hjt, hfl, hut => by
    rw [fastCodeR_succ]
    split
    · exact reset_fast hJ hk hps hc hG hu hwf hdrop m (by omega) X G₀ htp hg
        (fun j hj => hni j (by omega))
        hb hjt hfl hut
    · rename_i hsm
      have hmn : mask[m]! = none := by simpa using hsm
      obtain ⟨hu1, hu2, hu3, hu4⟩ := hu m (by omega) hmn
      refine .tokOproj rfl hu1 (hut m (by omega) hmn) htp rfl (hni m (by omega) hmn) rfl ?_
      have hpr : tobject.isPossibleRef = true := tobject_isPossibleRef
      have hb'
          : (Γ.bind (us m).1 tobject (.obj 1 false none)) (us m).1
            = some ⟨.obj 1 false none, tobject, none⟩ := by
        simp [RcCtx.bind, RcCtx.set, hpr]
      have hset : (Γ.bind (us m).1 tobject (.obj 1 false none)).set (us m).1 none = Γ := by
        funext y
        by_cases e : y = (us m).1
        · subst e; simp [RcCtx.set, hu1]
        · simp [RcCtx.bind, RcCtx.set, e]
      refine .dec (Γ₁ := (Γ.bind (us m).1 tobject (.obj 1 false none)).set (us m).1 none) (Γ₂ := Γ)
        hb' (by simp [RcCtx.consumeN, hpr, Mode.obj?]) (by rw [hset]; exact RcCtx.DropsTo.refl _)
        hwf
        (fun h => nomatch h)
        (fun h => nomatch h)
        (fun _ => Or.inl hpr)
        (fun _ h => nomatch h)
        ?_
      refine reset_fast (ty := ty) hJ hk hps hc hG hu hwf hdrop m (by omega) _ (m :: G₀)
        (by simp [TokCtx.setTok])
        (fun j hj => ?_)
        (fun j hj hjn hjm => ?_)
        ?_ ?_ ?_ ?_
      · simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · omega
        · exact hg j hj
      · simp only [List.mem_cons] at hjm
        rcases hjm with rfl | hjm
        · omega
        · exact hni j (by omega) hjn hjm
      · simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
          Ne.symm hu2] using hb
      · refine jumpsTo_of hjt
          (fun y => by by_cases e : y = p <;> simp [TokCtx.setTok, e])
          fun y q j h => ?_
        have := hu4 y _ _ h
        simp [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld, this]
      · intro y k hy
        have := hu4 y _ _ hy
        simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
          this] using hfl y k hy
      · intro idx hidx hmi
        have := (hu idx hidx hmi).2.2.1
        simpa [TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr, TokCtx.setBool, TokCtx.setFld,
          this] using hut idx hidx hmi

/-! ## The cold path -/

def incStepCtx : Option (FVarId × Bool × Bool) → RcCtx → RcCtx
  | some (z, _, _), Γ => Γ.set z ((Γ z).map incI)
  | none, Γ => Γ

/-- The context after the `inc`s of the cold path for the entries of `l`. -/
def incAll (l : List (Option (FVarId × Bool × Bool))) (Γ : RcCtx) : RcCtx :=
  l.foldr incStepCtx Γ

theorem incAll_cons (o : Option (FVarId × Bool × Bool)) (l : List (Option (FVarId × Bool × Bool)))
    (Γ : RcCtx)
    : incAll (o :: l) Γ = incStepCtx o (incAll l Γ) :=
  rfl

theorem incAll_incFlagOk
    {Γ : RcCtx} {z : FVarId} {ch pe : Bool} {i₀ : VarInfo}
    (hz : Γ z = some i₀) (hi : IncFlagOk ch pe i₀)
    : ∀ l, ∃ i, incAll l Γ z = some i ∧ IncFlagOk ch pe i
  | [] => ⟨i₀, hz, hi⟩
  | o :: l => by
    obtain ⟨i, h1, h2⟩ := incAll_incFlagOk hz hi l
    cases o with
    | none => exact ⟨i, h1, h2⟩
    | some zcp =>
      obtain ⟨z', _, _⟩ := zcp
      by_cases e : z = z'
      · subst e
        exact ⟨incI i, by rw [incAll_cons]; simp [incStepCtx, RcCtx.set, h1], h2.incI⟩
      · exact ⟨i, by rw [incAll_cons]; simp [incStepCtx, RcCtx.set, e, h1], h2⟩

theorem slow_incs {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {X : TokCtx}
    : ∀ (l : List (Option (FVarId × Bool × Bool))) (base : Code .impure) (Γ : RcCtx),
      (∀ z ch pe, some (z, ch, pe) ∈ l → ∃ i, Γ z = some i ∧ IncFlagOk ch pe i)
        → RcTypedTok S rt rl? J (incAll l Γ) X base
        → RcTypedTok S rt rl? J Γ X
          (l.foldl
            (fun code field? =>
              match field? with
              | some (fvarId, check, persistent) => .inc fvarId 1 check persistent code
              | none => code)
            base)
  | [], _, _, _, h => h
  | none :: l, base, Γ, hz, h =>
    slow_incs l base Γ (fun z ch pe hm => hz z ch pe (List.mem_cons_of_mem _ hm)) h
  | some (z, ch, pe) :: l, base, Γ, hz, h => by
    refine slow_incs l _ Γ (fun z' ch' pe' hm => hz z' ch' pe' (List.mem_cons_of_mem _ hm)) ?_
    obtain ⟨i₀, h0, hi₀⟩ := hz z ch pe List.mem_cons_self
    obtain ⟨i, h1, ⟨ho, hnt, hpers, hchk, hnr⟩⟩ := incAll_incFlagOk h0 hi₀ l
    have he
        : incAll (some (z, ch, pe) :: l) Γ
          = (incAll l Γ).set z (some { i with mode := (incI i).mode }) := by
      have : { i with mode := (incI i).mode } = incI i := by
        rcases i with ⟨im, ty, c⟩; cases im <;> rfl
      rw [this, incAll_cons]
      simp [incStepCtx, h1]
    refine .inc (i := i) (m := (incI i).mode) h1 ?_ hpers hchk ho Nat.one_pos (he ▸ h)
    rcases i with ⟨im, ty, c⟩
    cases im <;> simp_all [incI]

theorem reset_slow
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {X : TokCtx} {ji : JInfoTok}
    {G : List Nat}
    {tp fp : Param .impure} {p rj c : FVarId} {mask : Mask} {Γ Γ₁ Γ₂ : RcCtx} {ip : VarInfo}
    (hJ : J rj = some ji) (hk : ji.kind = .reset G) (hps : ji.params.toList = [tp, fp])
    (hinc : ∀ z ch pe, some (z, ch, pe) ∈ mask.toList → ∃ i, Γ z = some i ∧ IncFlagOk ch pe i)
    (hp : incAll mask.toList Γ p = some ip) (hpm : ∃ n e b, ip.mode = .obj n e b) (hpo : ip.IsObj)
    (hptr : X.ptrs p = true)
    (hcons : (incAll mask.toList Γ).consumeN p 1 = some Γ₁) (hd : Γ₁.DropsTo Γ₂) (hwf : Γ₂.WF)
    (hc : Γ₂ c = some ⟨.nonref, uint8, none⟩) (hb : X.bools c = some true) (hjt : X.JumpsTo ji)
    (hd2 : Γ₂.DropsTo ji.ctx)
    : RcTypedTok S rt rl? J Γ X (resetSlowF p mask rj c) := by
  unfold resetSlowF
  rw [← Array.foldl_toList]
  refine slow_incs mask.toList _ Γ hinc ?_
  obtain ⟨n, e, b, hm⟩ := hpm
  refine .dec (Γ₁ := Γ₁) (Γ₂ := Γ₂) hp (by rw [hm]; exact hcons) hd hwf
    (fun h => nomatch h)
    (fun _ => .inr hptr)
    (fun _ => hpo)
    (fun _ h => nomatch h)
    ?_
  exact .jmpReset hJ hk hps hc rfl hb (fun x hx => nomatch hx) (fun _ => ⟨rfl, hjt⟩) hd2

/-! ## Rebacking projections before `isShared` -/

/-- Rebacks a single `.obj` variable `z` to `some [p]`. -/
def rebackOne (p z : FVarId) (Γ : RcCtx) : RcCtx :=
  match Γ z with
  | some ⟨.obj n _ _, ty, c⟩ => Γ.set z (some ⟨.obj n false (some [p]), ty, c⟩)
  | _ => Γ

/-- Rebacks every `.obj` variable in `ls` to `some [p]`. -/
def rebackAll (p : FVarId) (ls : List (FVarId × Nat)) (Γ : RcCtx) : RcCtx :=
  ls.foldl (fun Γ' zj => rebackOne p zj.1 Γ') Γ

theorem rebackOne_apply (p z : FVarId) (Γ : RcCtx) (y : FVarId)
    : rebackOne p z Γ y =
      if y = z then
        match Γ y with
        | some ⟨.obj n _ _, ty, c⟩ => some ⟨.obj n false (some [p]), ty, c⟩
        | o => o
      else Γ y := by
  unfold rebackOne
  by_cases e : y = z
  · subst e
    cases h : Γ y with
    | none => simp [h]
    | some i => rcases i with ⟨m, ty, c⟩; cases m <;> simp [RcCtx.set, h]
  · cases h : Γ z with
    | none => simp [e]
    | some i => rcases i with ⟨m, ty, c⟩; cases m <;> simp [RcCtx.set, e]

theorem rebackAll_apply (p : FVarId) (ls : List (FVarId × Nat)) (Γ : RcCtx) (y : FVarId)
    : rebackAll p ls Γ y =
      if y ∈ ls.map (·.1) then
        match Γ y with
        | some ⟨.obj n _ _, ty, c⟩ => some ⟨.obj n false (some [p]), ty, c⟩
        | o => o
      else Γ y := by
  induction ls generalizing Γ with
  | nil => simp [rebackAll]
  | cons zj ls ih =>
    obtain ⟨z, j⟩ := zj
    simp only [rebackAll, List.foldl_cons, List.map_cons, List.mem_cons] at ih ⊢
    rw [ih, rebackOne_apply]
    by_cases e : y = z
    · subst e
      simp only [↓ reduceIte, true_or]
      split
      · cases Γ y with
        | none => rfl
        | some i => rcases i with ⟨m, ty, c⟩; cases m <;> rfl
      · rfl
    · simp only [e, ↓ reduceIte, false_or]

theorem reback_list
    {S : Sigs} {rt : Expr} {rl? : Option ResultLayout} {J : RcJCtxTok} {X : TokCtx} {p : FVarId}
    {c : Code .impure}
    {ip : VarInfo} {np : Nat} {ep : Bool}
    : ∀ (ls : List (FVarId × Nat)) (Γ : RcCtx),
      Γ p = some ip → ip.mode = .obj np ep none → ¬ IsIgnoredTy ip.ty
        → (∀ z j, (z, j) ∈ ls → z ≠ p ∧ X.flds z = some (p, j))
        → RcTypedTok S rt rl? J (rebackAll p ls Γ) X c
        → RcTypedTok S rt rl? J Γ X c
  | [], _, _, _, _, _, h => h
  | (z, j) :: ls, Γ, hp, hpm, hig, hls, h => by
    obtain ⟨hzp, hfld⟩ := hls z j List.mem_cons_self
    have ih := reback_list ls (rebackOne p z Γ)
      (by rw [rebackOne_apply]; simp [Ne.symm hzp, hp]) hpm hig
      (fun z' j' hm => hls z' j' (List.mem_cons_of_mem _ hm)) h
    cases hz : Γ z with
    | none =>
      have : rebackOne p z Γ = Γ := by unfold rebackOne; rw [hz]
      rwa [this] at ih
    | some iz =>
      rcases iz with ⟨im, ity, ic⟩
      cases im with
      | obj k e' b' =>
        have : rebackOne p z Γ = Γ.set z (some ⟨.obj k false (some [p]), ity, ic⟩) := by
          unfold rebackOne; rw [hz]
        rw [this] at ih
        exact .reback hfld hzp hz rfl hp hpm hig ih
      | nonref | persistent | token =>
        have : rebackOne p z Γ = Γ := by unfold rebackOne; rw [hz]
        rwa [this] at ih

/-! ## Facts across the `reset` -/

section
variable
  {L : LetVals} {rs ns fs : List FVarId} {TT : TTMap} {ρ : FVarId → Option FVarId} {J : RcJCtx}
  {J' : RcJCtxTok}

theorem factsOf_par
    {Γ : RcCtx} {y q : FVarId} {j : Nat} {h : Purity.impure = Purity.impure}
    (hy : (Γ y).isSome) (hL : L y = some (.oproj j q h)) (hq : (Γ q).isSome)
    : factsOf L ρ Γ y = some (q, j) := by
  simp [factsOf, hy, hL, hq]

theorem factsOf_tok
    {Γ : RcCtx} {y q t : FVarId} {j : Nat} {h : Purity.impure = Purity.impure}
    (hy : (Γ y).isSome) (hL : L y = some (.oproj j q h)) (hq : (Γ q).isSome = false)
    (hρ : ρ q = some t) (ht : IsTok Γ t)
    : factsOf L ρ Γ y = some (t, j) := by
  simp [factsOf, hy, hL, hq, hρ, ht]

/-- Facts only differ in the renaming at parents out of scope whose tokens are not in scope. -/
theorem factsOf_rho
    {ρ' : FVarId → Option FVarId} {Γ : RcCtx}
    (h : ∀ q,
      (Γ q).isSome = false → ρ' q ≠ ρ q
        → (∀ t, ρ' q = some t → ¬ IsTok Γ t) ∧ (∀ t, ρ q = some t → ¬ IsTok Γ t))
    : factsOf L ρ' Γ = factsOf L ρ Γ := by
  funext y
  unfold factsOf
  split
  · split
    · rename_i j q hq hL
      split
      · rfl
      · rename_i hq'
        by_cases e : ρ' q = ρ q
        · rw [e]
        · obtain ⟨h1, h2⟩ := h q (by simpa using hq') e
          cases e1 : ρ' q <;> cases e2 : ρ q <;> simp_all
    · rfl
  · rfl

/-- A fact after the `reset` whose parent is not the token is one before it. -/
theorem facts_back
    {ρ' : FVarId → Option FVarId} {Γ₀ Γ'' : RcCtx} {t : FVarId}
    (hdom : ∀ y, y ≠ t → (Γ'' y).isSome → (Γ₀ y).isSome)
    (htok : ∀ y, y ≠ t → IsTok Γ'' y → IsTok Γ₀ y)
    (hρ : ∀ q t', ρ' q = some t' → t' ≠ t → ρ q = some t')
    (hri : ∀ q t', ρ q = some t' → Γ₀ q = none) (hLt : ∀ j q h, L t ≠ some (.oproj j q h))
    : ∀ y q j, factsOf L ρ' Γ'' y = some (q, j) → q ≠ t → factsOf L ρ Γ₀ y = some (q, j) := by
  intro y q j h hq
  obtain ⟨hy, q₀, h', hL, hc⟩ := factsOf_cases h
  have hyt : y ≠ t := by rintro rfl; exact hLt _ _ _ hL
  have hy₀ := hdom y hyt hy
  rcases hc with ⟨rfl, hq₀⟩ | ⟨hρ', ht⟩
  · exact factsOf_par hy₀ hL (hdom q hq hq₀)
  · have h1 := hρ q₀ q hρ' hq
    exact factsOf_tok hy₀ hL (by simp [hri q₀ q h1]) h1 (htok q hq ht)

theorem mem_binders_fast {p rj c : FVarId} {mask : Mask} {us : Nat → FVarId × Name}
    : ∀ m, ∀ idx < m, mask[idx]! = none → (us idx).1 ∈ Code.binders (fastCodeR p mask rj c us m)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, idx, hi, hn => by
    rw [fastCodeR_succ]
    split
    · rename_i hs
      have : idx ≠ m := by rintro rfl; rw [hn] at hs; cases hs
      exact mem_binders_fast m idx (by omega) hn
    · by_cases e : idx = m
      · subst e; simp [Code.binders]
      · simp only [Code.binders, List.mem_cons]; exact .inr (mem_binders_fast m idx (by omega) hn)

theorem nodup_somes
    : ∀ (l : List (Option (FVarId × Bool × Bool))),
      (∀ (i j : Nat) (z : FVarId) (c1 p1 c2 p2 : Bool),
        l[i]? = some (some (z, c1, p1)) → l[j]? = some (some (z, c2, p2)) → i = j)
        → (l.filterMap (·.map (·.1))).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have ih :=
      nodup_somes l fun i j z c1 p1 c2 p2 h1 h2 => by
        have := h (i + 1) (j + 1) z c1 p1 c2 p2 (by simpa using h1) (by simpa using h2); omega
    cases a with
    | none => simpa using ih
    | some zcp =>
      obtain ⟨z, c1, p1⟩ := zcp
      simp only [List.filterMap_cons, Option.map_some, List.nodup_cons]
      refine ⟨fun hm => ?_, ih⟩
      obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.1 hm
      cases o with
      | none => simp at ho'
      | some zcp' =>
        obtain ⟨z', c2, p2⟩ := zcp'
        simp only [Option.map_some, Option.some.injEq] at ho'
        subst ho'
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ho
        have := h 0 (j + 1) z' c1 p1 c2 p2 rfl (by simpa using hj)
        omega

theorem incAll_pt {Γ : RcCtx} {y : FVarId}
    : ∀ {l : List (Option (FVarId × Bool × Bool))},
      (l.filterMap (·.map (·.1))).Nodup
        → incAll l Γ y = if ∃ c pe, some (y, c, pe) ∈ l then (Γ y).map incI else Γ y
  | [], _ => by simp [incAll]
  | o :: l, hnd => by
    rw [incAll_cons]
    cases o with
    | none =>
      simp only [List.filterMap_cons, Option.map_none] at hnd
      simp [incStepCtx, incAll_pt hnd]
    | some zcp =>
      obtain ⟨z, ch, pe⟩ := zcp
      simp only [List.filterMap_cons, Option.map_some, List.nodup_cons] at hnd
      have hz : ∀ c' p', some (z, c', p') ∉ l := fun c' p' hm =>
        hnd.1 (List.mem_filterMap.2 ⟨some (z, c', p'), hm, rfl⟩)
      by_cases e : y = z
      · subst e
        have hnot : ¬ ∃ c' p', some (y, c', p') ∈ l := fun ⟨c', p', hm⟩ => hz c' p' hm
        have hmem : ∃ c' p', some (y, c', p') = some (y, ch, pe) ∨ some (y, c', p') ∈ l :=
          ⟨ch, pe, .inl rfl⟩
        simp only [incStepCtx, RcCtx.set, ↓ reduceIte, incAll_pt hnd.2, hnot, List.mem_cons, hmem]
      · have hne : ∀ c' p', some (y, c', p') ≠ some (z, ch, pe) := fun _ _ h => by
          cases h; exact e rfl
        simp only [incStepCtx, RcCtx.set, e, ↓ reduceIte, incAll_pt hnd.2, List.mem_cons, hne,
          false_or]

/-- Whether an entry holds references. -/
def isObjE : Option VarInfo → Bool
  | some ⟨.obj .., _, _⟩ => true
  | _ => false

theorem mkIfF_ctor
    {d : FVarId} {dt rt : Expr} {a b k : Code .impure} {info : CtorInfo}
    {h : Purity.impure = Purity.impure}
    (hm : Alt.ctorAlt info k h ∈ (Cases.alts (.mk dt.getAppFn.constName! rt d #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } b,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } a
    ])).toList)
    : (info.cidx = 0 ∧ k = b) ∨ (info.cidx = 1 ∧ k = a) := by
  simp [Cases.alts] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem mkIfF_default
    {d : FVarId} {dt rt : Expr} {a b k : Code .impure}
    (hm : Alt.default k ∈ (Cases.alts (.mk dt.getAppFn.constName! rt d #[
      .ctorAlt { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } b,
      .ctorAlt { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } a
    ])).toList)
    : False := by
  simp [Cases.alts] at hm

theorem mask_lt {mask : Mask} {j : Nat} {o : Option (FVarId × Bool × Bool)} (h : mask[j]? = some o)
    : j < mask.size := by
  grind

theorem transfer_self {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)}
    : RcCtx.transfer Γ x ts x = none := by
  simp [RcCtx.transfer]

theorem transfer_not
    {Γ : RcCtx} {x y : FVarId} {ts : List (FVarId × Nat)} (hyx : y ≠ x) (hy : y ∉ ts.map (·.1))
    : RcCtx.transfer Γ x ts y = Γ y := by
  grind [RcCtx.transfer]

theorem transfer_mem
    {Γ : RcCtx} {x y : FVarId} {ts : List (FVarId × Nat)} {m : Nat} {e : Bool}
    {b : Option (List FVarId)} {ty : Expr} {c : Option CtorInfo}
    (hyx : y ≠ x) (hy : y ∈ ts.map (·.1)) (h : Γ y = some ⟨.obj m e b, ty, c⟩)
    : RcCtx.transfer Γ x ts y
      = some ⟨.obj (m + 1) false (b.bind fun ps => if x ∈ ps then none else some ps), ty, c⟩ := by
  simp [RcCtx.transfer, hyx, h, hy]

theorem transfer_wf
    {Γ : RcCtx} {x : FVarId} {ts : List (FVarId × Nat)} (hwf : Γ.WF)
    (hb : ∀ z iz m e' ps, Γ z = some iz → iz.mode = .obj m e' (some ps) → x ∈ ps → z ∈ ts.map (·.1))
    : (RcCtx.transfer Γ x ts).WF := by
  have hval
      : ∀ q j,
        Γ q = some j → j.IsLive → ¬ IsIgnoredTy j.ty → q ≠ x
          → ∃ j', RcCtx.transfer Γ x ts q = some j' ∧ j'.IsLive ∧ ¬ IsIgnoredTy j'.ty := by
    intro q j hq hl hig hqx
    rcases j with ⟨jm, jty, jc⟩
    cases jm with
    | obj m₁ e₁ b₁ =>
      by_cases hts : q ∈ ts.map (·.1)
      · grind [RcCtx.transfer, VarInfo.IsLive]
      · exact ⟨⟨.obj m₁ e₁ b₁, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq, hts], hl, hig⟩
    | nonref => exact ⟨⟨.nonref, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
    | persistent => exact ⟨⟨.persistent, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
    | token => exact ⟨⟨.token, jty, jc⟩, by simp [RcCtx.transfer, hqx, hq], hl, hig⟩
  intro y i n e ps hy hm q hq
  have hyx : y ≠ x := by rintro rfl; simp [RcCtx.transfer] at hy
  cases hy0 : Γ y with
  | none => simp [RcCtx.transfer, hyx, hy0] at hy
  | some i₀ =>
    rcases i₀ with ⟨m₀, ty₀, c₀⟩
    cases m₀ with
    | obj m₁ e₁ b₁ =>
      by_cases hts : y ∈ ts.map (·.1)
      · simp only [RcCtx.transfer, hyx, ↓ reduceIte, hy0, hts] at hy
        cases hy
        simp only [Mode.obj.injEq] at hm
        obtain ⟨-, -, hbind⟩ := hm
        cases b₁ with
        | none => simp at hbind
        | some ps₁ =>
          simp only [Option.bind_some] at hbind
          split at hbind
          · cases hbind
          · rename_i hnx
            cases hbind
            obtain ⟨j, hj, hl, hig⟩ := hwf y _ _ _ _ hy0 rfl q hq
            exact hval q j hj hl hig (fun e' => hnx (e' ▸ hq))
      · simp [RcCtx.transfer, hyx, hy0, hts] at hy
        subst hy
        simp only [Mode.obj.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        obtain ⟨j, hj, hl, hig⟩ := hwf y _ _ _ _ hy0 rfl q hq
        exact hval q j hj hl hig (by rintro rfl; exact hts (hb y _ _ _ _ hy0 rfl hq))
    | nonref | persistent | token => simp [RcCtx.transfer, hyx, hy0] at hy; subst hy; simp at hm

theorem typed_reset_core
    {S : Sigs} {rt rt' : Expr} {rl? : Option ResultLayout} {decl : LetDecl .impure} {n : Nat}
    {p : FVarId}
    {h : Purity.impure = Purity.impure} {k k₂ : Code .impure}
    {zs : List (Nat × FVarId × Bool × Bool)}
    {mask : Mask} {rj : FVarId} {rjbn : Name} {f : FVarId} {fbn : Name} {c : FVarId} {cbn : Name}
    {us : Nat → FVarId × Name} {E : FVarId → Option (Bool × Bool)}
    (hv : decl.value = .reset n p h)
    (hmask : MaskOk n mask zs)
    (hdomE : ∀ z ch pe, E z = some (ch, pe) ↔ ∃ i, (i, z, ch, pe) ∈ zs)
    (hzL : ∀ i z ch pe, (i, z, ch, pe) ∈ zs → ∃ h', L z = some (.oproj i p h'))
    (ih : ∀ (TT' : TTMap) (ρ' : FVarId → Option FVarId),
      TT'.toT = TT.toT.set decl.fvarId (some (p, f)) → Goal S rt rl? L rs ns fs TT' ρ' J J' k k₂)
    : GoalP S rt rl? L rs ns fs TT ρ J J' E (.let decl k)
      (.jp
        ⟨
          rj,
          rjbn,
          #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
          rt',
          k₂
        ⟩
        (.let ⟨c, cbn, uint8, .isShared p⟩
          (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us)))) := by
  intro Γ Γo hi ht hR
  obtain ⟨Γ₀, hd, hw, hh⟩ := rcTyped_inv ht
  have hi₀ := hi.drop hd hw
  have hR₀ := hR.drop hi hd
  refine .weaken (RcCtx.DropsTo.refl Γo) hR.wf (cX_dropsTo hd fun q t h => (hi.ri q t h).1) ?_
  cases hh with
  | deadEnd hde =>
    rw [hv] at hde
    exact .jpDead (hi₀.fresh rj (by simp [Code.binders])).2.1 (.deadEnd (hR₀.nonPtr hde))
  | @let_ _ _ Γ' Γ'' hx hlet hd' hwf hk =>
    have hlet0 := hlet
    rw [hv] at hlet
    cases hlet with
    | @reset _ _ _ ip m e b Γ₁ hty hpi hm hcons =>
      have hpr : ip.ty.isPossibleRef = true := hi₀.cons.ref p ip hpi (by simp [VarInfo.IsRef, hm])
      have hig : ¬ IsIgnoredTy ip.ty := not_ignored_of_possibleRef hpr
      have hpE : E p = none := by
        cases e' : E p with
        | none => rfl
        | some fl =>
          obtain ⟨i, hi'⟩ := (hdomE p fl.1 fl.2).1 e'
          obtain ⟨h', hL⟩ := hzL i p fl.1 fl.2 hi'
          exact absurd hL (hi₀.cons.noSelf p ip hpi i h')
      have hdp_in := hR₀.noneE p hpE
      rw [oΓ, cΓ_some hpi (by rw [hm]; rfl)] at hdp_in
      cases hpo : Γo p with
      | none => rw [hpo] at hdp_in; cases hdp_in
      | some jpo =>
        rw [hpo] at hdp_in
        rcases jpo with ⟨mpo, typo, cpo⟩
        cases mpo with
        | nonref =>
          obtain ⟨hty', -, -⟩ := hdp_in
          simp only [fgt_ty] at hty'
          exact .jpDead (hi₀.fresh rj (by simp [Code.binders])).2.1
            (.deadEnd ⟨⟨.nonref, typo, cpo⟩, hpo, rfl,
              hty' ▸ isObjTy_of_possibleRef hpr, hty' ▸ hig⟩)
        | persistent => obtain ⟨-, -, hmd⟩ := hdp_in; simp [fgt_mode, hm] at hmd
        | token => obtain ⟨-, -, hmd⟩ := hdp_in; simp [fgt_mode, hm] at hmd
        | obj np eo bo =>
          obtain ⟨hty', hcpo', hmo'⟩ := hdp_in
          simp only [fgt_ty, fgt_mode, hm] at hty' hcpo' hmo'
          obtain ⟨rfl, heo', hbo'⟩ := hmo'
          subst hty'
          -- binders
          generalize hM
              : Code.let ⟨c, cbn, uint8, .isShared p⟩
                  (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))
                = M
            at hi₀ hR₀ ⊢
          have hBM : Code.binders M = c :: Code.binders (resetFastF p mask rj c us) := by
            rw [← hM]; simp [Code.binders, binders_mkIfF, resetSlowF_binders]
          have hB
              : ∀ x,
                x ∈ Code.binders (.jp
                    ⟨
                      rj,
                      rjbn,
                      #[
                        ⟨decl.fvarId, decl.binderName, tobject, false⟩,
                        ⟨f, fbn, uint8, false⟩
                      ],
                      rt',
                      k₂
                    ⟩
                    M)
                  ↔ x = rj ∨ x = decl.fvarId ∨ x = f ∨ x ∈ Code.binders k₂ ∨ x ∈ Code.binders M := by
            intro x; simp [binders_jp]
          have hnd := hi₀.nd
          rw [binders_jp] at hnd
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
              List.mem_cons, List.mem_append, not_or, List.nodup_append]
            at hnd
          have hndi := hi₀.ndi
          simp only [Code.binders, List.nodup_cons] at hndi
          have hfr
              : ∀ x,
                x = rj ∨ x = decl.fvarId ∨ x = f ∨ x ∈ Code.binders k₂ ∨ x ∈ Code.binders M
                  → Γ₀ x = none ∧ J' x = none
                    ∧ (∀ j ji, J' j = some ji → ji.ctx x = none ∧ ji.toks x = none)
                    ∧ ¬ FlagOf TT Γ₀ x ∧ Γo x = none := fun x hx => ⟨
            (hi₀.fresh x ((hB x).2 hx)).1,
            (hi₀.fresh x ((hB x).2 hx)).2.1,
            (hi₀.fresh x ((hB x).2 hx)).2.2,
            hi₀.notFlag ((hB x).2 hx),
            hR₀.fresh x ((hB x).2 hx)
          ⟩
          obtain ⟨⟨hrjt, hrjf, hrjk, hrjM⟩, ⟨htf, htk₂, htM⟩, ⟨hfk₂, hfM⟩, hndk₂, hndM, hk₂M⟩ := hnd
          -- the contexts around the `reset`
          have htb : decl.fvarId ∈ Code.binders (.let decl k) := by simp [Code.binders]
          have hxp : decl.fvarId ≠ p := fun e => by rw [e, hpi] at hx; cases hx
          have hxrs : decl.fvarId ∉ rs := by have := hi₀.rsok.1; rw [hv] at this; exact this
          have hΓ1
              : Γ₁ = Γ₀.set p ((Mode.obj? m b).map fun md => (⟨md, ip.ty, ip.ctor?⟩ : VarInfo)) := by
            rcases ip with ⟨im, ity, ic⟩
            simp only at hm
            subst hm
            simp [RcCtx.consume, RcCtx.consumeN, hpi] at hcons
            exact hcons.symm
          have hΓ1y : ∀ y, y ≠ p → Γ₁ y = Γ₀ y := by intro y e; rw [hΓ1]; simp [RcCtx.set, e]
          have hΓ'y
              : ∀ y, y ≠ decl.fvarId → (Γ₁.bind decl.fvarId decl.type .token) y = Γ₁ y :=
            fun y e => by simp [RcCtx.bind, RcCtx.set, e]
          have hΓ't
              : (Γ₁.bind decl.fvarId decl.type .token) decl.fvarId
                = some ⟨.token, decl.type, none⟩ := by
            simp [RcCtx.bind, RcCtx.set, hty]
          have htok'' : ∀ y, IsTok Γ'' y ↔ y = decl.fvarId ∨ IsTok Γ₀ y := by
            intro y
            rw [← dt_tok hd' y]
            by_cases e : y = decl.fvarId
            · subst e; simp [IsTok, hty]
            · simp only [e, false_or]
              unfold IsTok
              rw [hΓ'y y e]
              by_cases ep : y = p
              · subst ep
                constructor
                · rintro ⟨i, h1, h2⟩
                  rw [hΓ1] at h1
                  simp only [RcCtx.set, ↓ reduceIte, Option.map_eq_some_iff] at h1
                  obtain ⟨md, h3, rfl⟩ := h1
                  unfold Mode.obj? at h3
                  split at h3 <;> simp_all
                · rintro ⟨i, h1, h2⟩; rw [hpi] at h1; cases h1; rw [hm] at h2; cases h2
              · rw [hΓ1y y ep]
          have htok''t : IsTok Γ'' decl.fvarId := (htok'' _).2 (.inl rfl)
          have hnone'' : ∀ y, y ≠ decl.fvarId → Γ₀ y = none → Γ'' y = none := by
            intro y e h0
            apply hd'.weak.dom
            rw [hΓ'y y e]
            by_cases ep : y = p
            · subst ep; rw [hpi] at h0; cases h0
            · rw [hΓ1y y ep]; exact h0
          have hdom'' : ∀ y, y ≠ decl.fvarId → (Γ'' y).isSome → (Γ₀ y).isSome := by
            intro y e hy
            cases e0 : Γ₀ y with
            | none => rw [hnone'' y e e0] at hy; cases hy
            | some _ => rfl
          -- the garbage and the renaming after the `reset`
          obtain ⟨G, hG⟩ : ∃ G : List Nat, G = if Γ'' p = none then List.range n else [] := ⟨_, rfl⟩
          obtain ⟨ρ', hρ'⟩
              : ∃ ρ' : FVarId → Option FVarId,
                ρ' = fun q => if Γ'' p = none ∧ q = p then some decl.fvarId else ρ q :=
            ⟨_, rfl⟩
          have hρp : ρ p = none := by
            cases e : ρ p with
            | none => rfl
            | some t' => have := (hi₀.ri p t' e).1; rw [hpi] at this; cases this
          have hρsub : ∀ q t', ρ q = some t' → ρ' q = some t' := by
            intro q t' hq
            subst hρ'
            by_cases e : q = p
            · subst e; rw [hρp] at hq; cases hq
            · simp [e, hq]
          have hρ'case
              : ∀ q t', ρ' q = some t' → (q = p ∧ t' = decl.fvarId ∧ Γ'' p = none) ∨ ρ q = some t' := by
            intro q t' hq
            subst hρ'
            simp only at hq
            split at hq
            · rename_i hc; cases hq; exact .inl ⟨hc.2, rfl, hc.1⟩
            · exact .inr hq
          have hρback : ∀ q t', ρ' q = some t' → t' ≠ decl.fvarId → ρ q = some t' := by
            intro q t' hq ht'
            rcases hρ'case q t' hq with ⟨-, rfl, -⟩ | h'
            · exact absurd rfl ht'
            · exact h'
          obtain ⟨TT', hTT'⟩ : ∃ TT' : TTMap, TT' = TT.set decl.fvarId (some ⟨p, f, G, n⟩) := ⟨_, rfl⟩
          have hTT't : TT' decl.fvarId = some ⟨p, f, G, n⟩ := by simp [hTT']
          have hTT'o : ∀ t', t' ≠ decl.fvarId → TT' t' = TT t' := fun t' e => by
            simp [hTT', e]
          -- the invariant of the body of the join point
          have hsubk₂ : (Code.binders k₂).Sublist (Code.binders (.jp
              ⟨rj, rjbn, #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩],
                rt', k₂⟩ M)) := by
            simp only [Code.binders, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            exact ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)).trans
              ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _))
          have hInv : Inv L rs ns fs TT' ρ' J J' Γ'' k k₂ :=
            hi₀.step (· = decl.fvarId) (by simp [Code.binders]) hsubk₂ (fun _ h => h) (fun _ _ h => h)
              (fun y hy => hnone'' y hy) (fun y hy => by subst hy; exact ⟨htb, hndi.1⟩)
              (fun y hy => by subst hy; exact ⟨(hB _).2 (.inr (.inl rfl)), htk₂⟩)
              hi₀.lets.2 hi₀.annot hi₀.rsok.2 hi₀.rsz.2 hwf
              ((cons_letTyped hi₀.cons hx hlet0 hi₀.lets.1 fun h => absurd h hxrs).weak hd'.weak)
              ((hi₀.noShape.bind_off hlet0.weak fun h => hxrs (hi₀.fsub _ h)).weak hd'.weak)
              (fun t' r ht' hr => by
                by_cases e : t' = decl.fvarId
                · subst e; rw [hTT't] at hr; cases hr; have := hi₀.rsz.1; rw [hv] at this; exact this
                · rw [hTT'o t' e] at hr; exact (hi₀.sized t' r (((htok'' t').1 ht').resolve_left e) hr).2)
              (fun t' ht' => by
                by_cases e : t' = decl.fvarId
                · subst e; rw [hTT't]; rfl
                · rw [hTT'o t' e]; exact hi₀.toks t' (((htok'' t').1 ht').resolve_left e))
              (fun t' ht' j q h' hL => by
                by_cases e : t' = decl.fvarId
                · subst e; rw [hi₀.lets.1, hv] at hL; cases hL
                · exact hi₀.tokL t' (((htok'' t').1 ht').resolve_left e) j q h' hL)
              (fun t' r ht' hr => by
                by_cases e : t' = decl.fvarId
                · subst e; rw [hTT't] at hr; cases hr
                  by_cases hA : Γ'' p = none
                  · exact .inl ⟨by simp [hρ', hA], by simp [hG, hA]⟩
                  · exact .inr (by simp [hG, hA])
                · rw [hTT'o t' e] at hr
                  rcases hi₀.ab t' r (((htok'' t').1 ht').resolve_left e) hr with ⟨h1, h2⟩ | h1
                  · exact .inl ⟨hρsub _ _ h1, h2⟩
                  · exact .inr h1)
              (fun q t' hq => by
                rcases hρ'case q t' hq with ⟨rfl, rfl, hA⟩ | hq'
                · refine ⟨hA, fun hm' => ?_⟩
                  have := hi₀.bfresh q (by simp [Code.binders, hm']); rw [hpi] at this; cases this
                · obtain ⟨h1, h2⟩ := hi₀.ri q t' hq'
                  exact ⟨hnone'' q (fun e' => h2 (e' ▸ htb)) h1, fun hm' => h2 (by simp [Code.binders, hm'])⟩)
              (fun y i j q h' hy hL hm' => by
                have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
                obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hdom'' y hyt (by simp [hy]))
                exact hi₀.pe y i₀ j q h' hi₀' hL (by simp [Code.binders, hm']))
              (fun t' r hr => by
                by_cases e : t' = decl.fvarId
                · subst e; rw [hTT't] at hr; cases hr
                  exact ⟨hnone'' f (Ne.symm htf) (hfr f (.inr (.inr (.inl rfl)))).1, hfk₂⟩
                · rw [hTT'o t' e] at hr
                  obtain ⟨h1, h2⟩ := hi₀.flag t' r hr
                  exact ⟨hnone'' r.f (fun e' => h2 ((hB _).2 (.inr (.inl e')))) h1,
                    fun hm' => h2 ((hB _).2 (.inr (.inr (.inr (.inl hm')))))⟩)
              (fun j ji hJ hc' ht' => by
                have hjt : ji.ctx decl.fvarId = none := hi₀.jdom j ji hJ _ htb
                have htt : ∀ t', IsTok ji.ctx t' → TT' t' = TT t' := fun t' h' =>
                  hTT'o t' (by rintro rfl; obtain ⟨_, h2, _⟩ := h'; rw [hjt] at h2; cases h2)
                obtain ⟨fs₀, hfs₀, hj⟩ :=
                  hi₀.jrel j ji hJ hc' fun t' h' => by rw [← htt t' h']; exact ht' t' h'
                refine ⟨fs₀, hfs₀, ?_⟩
                rw [hj, convJI_congr htt]
                have hf : factsOf L ρ' ji.ctx = factsOf L ρ ji.ctx :=
                  factsOf_rho fun q _ hne => by
                    subst hρ'; simp only at hne
                    split at hne
                    · rename_i hc; obtain ⟨hA, rfl⟩ := hc
                      refine ⟨fun t' ht'' => ?_, fun t' ht'' => by rw [hρp] at ht''; cases ht''⟩
                      simp only [hA, and_true, ↓ reduceIte, Option.some.injEq] at ht''
                      subst ht''; rintro ⟨_, h2, _⟩; rw [hjt] at h2; cases h2
                    · exact absurd rfl hne
                simp only [convJI, hf]; rfl)
              (fun t' r hr => by
                by_cases e : t' = decl.fvarId
                · subst e
                  refine ⟨hndi.1, fun i hi' => ?_⟩
                  obtain ⟨i₁, h1, h2⟩ := htok''t; rw [hi'] at h1; cases h1; exact h2
                · rw [hTT'o t' e] at hr
                  obtain ⟨h1, h2⟩ := hi₀.ttok t' r hr
                  refine ⟨fun hm' => h1 (by simp [Code.binders, hm']), fun i hi' => ?_⟩
                  obtain ⟨i₀, h3, -, -, -, h4⟩ := dt_back hd' hi'
                  rw [hΓ'y t' e] at h3
                  have htp : t' ≠ p := by rintro rfl; have := h2 ip hpi; rw [hm] at this; cases this
                  rw [hΓ1y t' htp] at h3
                  exact h4.2 (h2 i₀ h3))
              (fun q t' hq hm' => by
                rcases hρ'case q t' hq with ⟨-, rfl, -⟩ | hq'
                · exact hndi.1 hm'
                · exact hi₀.rng q t' hq' (by simp [Code.binders, hm']))
          have hres := ih TT' ρ' (by rw [hTT', TTMap.toT_set]; rfl) Γ'' hInv hk
          -- the join point of the token
          have hfx := hfr decl.fvarId (.inr (.inl rfl))
          have hff := hfr f (.inr (.inr (.inl rfl)))
          have hwft : (Γ''.set decl.fvarId none).WF :=
            wf_set_none hwf fun y i n' e' ps hy hmy hm' => by
              obtain ⟨j, hj, hl, -⟩ := hwf y i n' e' ps hy hmy _ hm'
              obtain ⟨j', hj', hm''⟩ := htok''t
              rw [hj] at hj'
              cases hj'
              simp [VarInfo.IsLive, hm''] at hl
          let F₀ := FlagOf TT Γ₀
          let ji : JInfoTok := {
            params := #[⟨decl.fvarId, decl.binderName, tobject, false⟩, ⟨f, fbn, uint8, false⟩]
            ctx := cΓ F₀ fs (Γ''.set decl.fvarId none)
            backs := fun _ => []
            toks := (cX L ρ TT Γ₀).toks
            flds := factsOf L ρ' Γ''
            kind := .reset G
          }
          have hF'' : ∀ y, FlagOf TT' Γ'' y ↔ y = f ∨ F₀ y := by
            intro y
            constructor
            · rintro ⟨t', r, ht', hr, rfl⟩
              by_cases e : t' = decl.fvarId
              · subst e; rw [hTT't] at hr; cases hr; exact .inl rfl
              · rw [hTT'o t' e] at hr; exact .inr ⟨t', r, ((htok'' t').1 ht').resolve_left e, hr, rfl⟩
            · rintro (rfl | ⟨t', r, ht', hr, rfl⟩)
              · exact ⟨_, _, htok''t, hTT't, rfl⟩
              · have e : t' ≠ decl.fvarId := by
                  rintro rfl; obtain ⟨_, h1, _⟩ := ht'; rw [hx] at h1; cases h1
                exact ⟨t', r, (htok'' t').2 (.inr ht'), by rw [hTT'o t' e]; exact hr, rfl⟩
          have hbodyCtx : ji.bodyCtx = oΓ TT' fs Γ'' := by
            have : ji.bodyCtx = (cΓ F₀ fs (Γ''.set decl.fvarId none)).bind f uint8 .nonref := rfl
            rw [this]
            funext y
            by_cases ey : y = f
            · subst ey
              have h0 : Γ'' y = none := hnone'' y (Ne.symm htf) hff.1
              simp only [RcCtx.bind, RcCtx.set, ↓ reduceIte, oΓ]
              rw [cΓ_flag h0 ((hF'' y).2 (.inl rfl))]
              simp [flagInfo]
            · by_cases et : y = decl.fvarId
              · subst et
                obtain ⟨i₁, h1, h2⟩ := htok''t
                simp only [RcCtx.bind, RcCtx.set, ey, ↓ reduceIte, oΓ]
                rw [cΓ_tok h1 (by rw [h2]; rfl), cΓ_none (by simp [RcCtx.set]) hfx.2.2.2.1]
              · simp only [RcCtx.bind, RcCtx.set, ey, ↓ reduceIte, oΓ]
                unfold cΓ
                simp only [RcCtx.set, et, ↓ reduceIte]
                cases Γ'' y with
                | some _ => rfl
                | none =>
                  have : F₀ y ↔ FlagOf TT' Γ'' y := by rw [hF'' y]; exact (or_iff_right ey).symm
                  simp only [this]
          have hbodyTok : ji.bodyTokCtx = cX L ρ' TT' Γ'' := by
            have : ji.bodyTokCtx
                = {
                  toks := fun y =>
                    if y = decl.fvarId then
                      some ⟨tobject, some f, G⟩
                    else
                      (cX L ρ TT Γ₀).toks y
                  flds := factsOf L ρ' Γ''
                } :=
              rfl
            rw [this]
            simp only [cX]
            congr 1
            funext y
            by_cases e : y = decl.fvarId
            · subst e; simp [htok''t, hTT't]
            · simp only [e, ↓ reduceIte, hTT'o y e]
              by_cases ht' : IsTok Γ₀ y
              · simp [ht', (htok'' y).2 (.inr ht')]
              · have : ¬ IsTok Γ'' y := fun h' => ht' (((htok'' y).1 h').resolve_left e)
                simp [ht', this]
          have hjiWF : ji.WF :=
            JInfoTok.wf_of_cΓ hwft
              (fun q hq => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · exact ⟨cΓ_none (by simp) hfx.2.2.2.1,
                    cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h1, _⟩ => by rw [hx] at h1; cases h1⟩
                · exact ⟨cΓ_none (by simp [Ne.symm htf, hnone'' f (Ne.symm htf) hff.1]) hff.2.2.2.1,
                    cX_toks_none (L := L) (ρ := ρ) fun ⟨_, h1, _⟩ => by rw [hff.1] at h1; cases h1⟩)
              (fun q hq hb => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                                 rcases hq with rfl | rfl <;> simp at hb)
              ⟨_, _, rfl, htf, rfl, rfl, tobject_isPossibleRef, rfl⟩
              (fun t' r ht' hr => by
                have e : t' ≠ decl.fvarId := by
                  rintro rfl; obtain ⟨_, h2, _⟩ := ht'; rw [hx] at h2; cases h2
                obtain ⟨i₁, h2, h3⟩ := (htok'' t').2 (.inr ht')
                obtain ⟨h4, h5⟩ := hi₀.flag t' r hr
                have hrt : r.f ≠ decl.fvarId := fun e' => h5 ((hB _).2 (.inr (.inl e')))
                exact ⟨⟨i₁, by simp [e, h2], h3⟩, by simp [hrt, hnone'' r.f hrt h4],
                  ⟨t', r, ht', hr, rfl⟩⟩)
              (fun y j q₀ h' hy hL => by
                have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
                obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy
                refine ⟨iy, by simp [hyt, hiy], ?_⟩
                cases e' : iy.mode.isTok
                · rfl
                · exact absurd hL (hInv.tokL y (tok_of_tokMode hiy e') j q₀ h'))
              (fun q hq hqp => by
                have eq : q ≠ decl.fvarId := fun e => hqp (by simp [e])
                obtain ⟨iq, hiq⟩ := Option.isSome_iff_exists.1 hq
                refine ⟨iq, by simp [eq, hiq], fun e' => ?_⟩
                have ht0 := ((htok'' q).1 (tok_of_tokMode hiq e')).resolve_left eq
                exact ⟨ht0, hi₀.toks q ht0⟩)
              (fun y q j h1 hq => by
                simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl
                · exact ⟨G, _, _, rfl, rfl, rfl⟩
                · exfalso
                  obtain ⟨-, _, _, _, hc⟩ := factsOf_cases h1
                  have h0 : Γ'' q = none := hnone'' q (Ne.symm htf) hff.1
                  rcases hc with ⟨rfl, h2⟩ | ⟨-, h2⟩
                  · rw [h0] at h2; cases h2
                  · rcases (htok'' q).1 h2 with e' | ⟨_, h3, _⟩
                    · exact htf e'.symm
                    · rw [hff.1] at h3; cases h3)
          have hXt : (cX L ρ TT Γ₀).toks decl.fvarId = none :=
            cX_toks_none fun ⟨_, h1, _⟩ => by rw [hx] at h1; cases h1
          have hXf : (cX L ρ TT Γ₀).toks f = none :=
            cX_toks_none fun ⟨_, h1, _⟩ => by rw [hff.1] at h1; cases h1
          refine RcTypedTok.jp ji (hfr rj (.inl rfl)).2.1 rfl ?_ ?_ (fun t' h' => h') hjiWF ?_ ?_ ?_
          · intro y hy
            rcases cΓ_isSome hy with ⟨i, hi', hnt⟩ | ⟨-, hf'⟩
            · have hyt : y ≠ decl.fvarId := by rintro rfl; simp [RcCtx.set] at hi'
              simp only [RcCtx.set, hyt, ↓ reduceIte] at hi'
              obtain ⟨i₀, hi₀'⟩ := Option.isSome_iff_exists.1 (hdom'' y hyt (by simp [hi']))
              have : i₀.mode.isTok = false := by
                cases e' : i₀.mode.isTok
                · rfl
                · obtain ⟨i₂, h2, h3⟩ := (htok'' y).2 (.inr (tok_of_tokMode hi₀' e'))
                  rw [hi'] at h2
                  cases h2
                  rw [h3] at hnt
                  cases hnt
              exact hR₀.isSome_of_in (by simp [oΓ, cΓ_some hi₀' this])
            · have h5 := cΓ_flag (F := FlagOf TT Γ₀) (rs := fs) (hi₀.hF y hf') hf'
              exact hR₀.isSome_of_in (by simp only [oΓ, h5]; rfl)
          · intro y i i' h1 h2; exact iff_of_false (cΓ_notTok h1) (hR₀.notTok y i' h2)
          · intro q hq
            obtain rfl | rfl
                : q = ⟨decl.fvarId, decl.binderName, tobject, false⟩ ∨ q = ⟨f, fbn, uint8, false⟩ := by
              simpa [FunDecl.params] using hq
            · exact ⟨hfx.2.2.2.2, hXt⟩
            · exact ⟨hff.2.2.2.2, hXf⟩
          · rw [hbodyCtx, hbodyTok]; exact hres
          -- the continuation: `isShared` and the two paths
          subst hM
          let J'' : RcJCtxTok := fun i => if i = rj then some ji else J' i
          have hJ'' : J'' rj = some ji := by simp [J'']
          have hcM
              : c ∈ Code.binders (Code.let ⟨c, cbn, uint8, .isShared p⟩
                (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))) := by
            rw [hBM]; exact List.mem_cons_self
          have hfc := hfr c (.inr (.inr (.inr (.inr hcM))))
          have hcp : c ≠ p := fun e' => by have := hfc.1; rw [e', hpi] at this; cases this
          have hct : c ≠ decl.fvarId := fun e' => htM (e' ▸ hcM)
          have hc'' : Γ'' c = none := hnone'' c hct hfc.1
          have hfx' : ¬ F₀ decl.fvarId := hfx.2.2.2.1
          have hpF : ¬ F₀ p := fun h' => by have := hi₀.hF p h'; rw [hpi] at this; cases this
          have hXc : (cX L ρ TT Γ₀).toks c = none :=
            cX_toks_none fun ⟨_, h1, _⟩ => by rw [hfc.1] at h1; cases h1
          have hXp : (cX L ρ TT Γ₀).toks p = none :=
            cX_toks_none fun ⟨_, h1, h2⟩ => by rw [hpi] at h1; cases h1; rw [hm] at h2; cases h2
          -- the contexts before and after the `reset`, converted
          have hF' : ∀ y, F₀ y → (Γ₁.bind decl.fvarId decl.type .token) y = none := by
            intro y hy
            have hyt : y ≠ decl.fvarId := fun e' => hfx' (e' ▸ hy)
            have hyp : y ≠ p := fun e' => hpF (e' ▸ hy)
            rw [hΓ'y y hyt, hΓ1y y hyp]
            exact hi₀.hF y hy
          have hcd := cΓ_dropsTo (rs := fs) hd' hF'
          have hΓ'0
              : ∀ y, y ≠ p → cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) y = cΓ F₀ fs Γ₀ y := by
            intro y hyp
            by_cases e' : y = decl.fvarId
            · subst e'; rw [cΓ_tok hΓ't rfl, cΓ_none hx hfx']
            · unfold cΓ; rw [hΓ'y y e', hΓ1y y hyp]
          have hΓt'' : ∀ y, cΓ F₀ fs (Γ''.set decl.fvarId none) y = cΓ F₀ fs Γ'' y := by
            intro y
            by_cases e' : y = decl.fvarId
            · subst e'
              obtain ⟨i₁, h1, h2⟩ := htok''t
              rw [cΓ_none (by simp [RcCtx.set]) hfx', cΓ_tok h1 (by rw [h2]; rfl)]
            · unfold cΓ; simp only [RcCtx.set, e', ↓ reduceIte]
          have hdrop0 : ∀ y, y ≠ p → DropPt (cΓ F₀ fs Γ₀ y) (ji.ctx y) := by
            intro y hyp
            have h1 : DropPt (cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) y) (cΓ F₀ fs Γ'' y) :=
              dropsTo_iff.1 hcd y
            rw [hΓ'0 y hyp] at h1
            show DropPt _ (cΓ F₀ fs (Γ''.set decl.fvarId none) y)
            rw [hΓt'']
            exact h1
          have hjwf : ji.ctx.WF := cΓ_wf hwft
          have hpd : ∀ y ch pe, E y = some (ch, pe) →
              ∃ j, Γo y = some j ∧ IncFlagOk ch pe j ∧ DropPt (some (incI j)) (ji.ctx y) := by
            intro y ch pe hy
            have hyp : y ≠ p := fun e' => by rw [e', hpE] at hy; cases hy
            obtain ⟨j, hj, hfl, hdp⟩ := hR₀.someE y ch pe hy
            exact ⟨j, hj, hfl, dropPt_trans hdp (hdrop0 y hyp)⟩
          have hcE : E c = none := by
            cases e' : E c with
            | none => rfl
            | some fl =>
              obtain ⟨j, hj, -⟩ := hR₀.someE c fl.1 fl.2 e'
              rw [hfc.2.2.2.2] at hj; cases hj
          -- the mask
          obtain ⟨hsz, hmk, hndz⟩ := hmask
          have hzi : ∀ i i' z c1 p1 c2 p2,
              (i, z, c1, p1) ∈ zs → (i', z, c2, p2) ∈ zs → i = i' := by
            intro i i' z c1 p1 c2 p2 h1 h2
            obtain ⟨_, e1⟩ := hzL i z c1 p1 h1
            obtain ⟨_, e2⟩ := hzL i' z c2 p2 h2
            rw [e1] at e2; cases e2; rfl
          have hmaskE : ∀ z ch pe, some (z, ch, pe) ∈ mask.toList ↔ E z = some (ch, pe) := by
            intro z ch pe
            rw [hdomE]
            constructor
            · intro hm'
              obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.1 hm'
              rw [Array.getElem?_toList] at hi'
              exact ⟨i, (hmk i z ch pe).1 hi'⟩
            · rintro ⟨i, hi'⟩
              exact List.mem_iff_getElem?.2 ⟨i, by rw [Array.getElem?_toList]; exact (hmk i z ch pe).2 hi'⟩
          have hmaskSome : ∀ z, (∃ ch pe, some (z, ch, pe) ∈ mask.toList) ↔ (E z).isSome := by
            intro z
            constructor
            · rintro ⟨ch, pe, hm'⟩; simp [(hmaskE z ch pe).1 hm']
            · intro hz
              obtain ⟨⟨ch, pe⟩, hEz⟩ := Option.isSome_iff_exists.1 hz
              exact ⟨ch, pe, (hmaskE z ch pe).2 hEz⟩
          have hnodupM : (mask.toList.filterMap (·.map (·.1))).Nodup :=
            nodup_somes _ fun i j z c1 p1 c2 p2 h1 h2 => by
              rw [Array.getElem?_toList] at h1 h2
              exact hzi i j z c1 p1 c2 p2 ((hmk i z c1 p1).1 h1) ((hmk j z c2 p2).1 h2)
          have hfb
              : ∀ y q j,
                ji.flds y = some (q, j) → q ≠ decl.fvarId → (cX L ρ TT Γ₀).flds y = some (q, j) :=
            facts_back
              (fun y e' h' => hdom'' y e' h')
              (fun y e' h' => ((htok'' y).1 h').resolve_left e')
              hρback
              (fun q t' h' => (hi₀.ri q t' h').1)
              (fun j q h' hL => by rw [hi₀.lets.1, hv] at hL; cases hL)
          have hfc' : ∀ y q j, ji.flds y = some (q, j) → y ≠ c := by
            rintro y q j h1 rfl; obtain ⟨h2, -⟩ := factsOf_cases h1; rw [hc''] at h2; cases h2
          -- the cold path
          have slow_gen
              : ∀ (Γx : RcCtx) (bx : Option (List FVarId)) (cp : Option CtorInfo),
                Γx c = none → Γx p = some ⟨.obj (m + 1) eo bx, ip.ty, cp⟩
                  → DropPt ((Mode.obj? m bx).map fun md => (⟨md, ip.ty, cp⟩ : VarInfo)) (ji.ctx p)
                  → (∀ y ch pe, E y = some (ch, pe) →
                      ∃ j, Γx y = some j ∧ IncFlagOk ch pe j ∧ DropPt (some (incI j)) (ji.ctx y))
                  → (∀ y, y ≠ p → E y = none → DropPt (Γx y) (ji.ctx y))
                  → RcTypedTok S rt rl? J'' (Γx.bind c uint8 .nonref)
                    ((((cX L ρ TT Γ₀).bindLet c (.isShared p)).setBool c (some true)).setPtr p true)
                    (resetSlowF p mask rj c) := by
            intro Γx bx cp hxc hxp hdp hxE hxo
            have hsE : ∀ y ch pe, E y = some (ch, pe) →
                ∃ j, (Γx.bind c uint8 .nonref) y = some j ∧ IncFlagOk ch pe j := by
              intro y ch pe hy
              have hyc : y ≠ c := fun e' => by rw [e', hcE] at hy; cases hy
              obtain ⟨j, hj, hfl, -⟩ := hxE y ch pe hy
              exact ⟨j, by simp [RcCtx.bind, RcCtx.set, hyc, hj], hfl⟩
            have hsp : (Γx.bind c uint8 .nonref) p = some ⟨.obj (m + 1) eo bx, ip.ty, cp⟩ := by
              simp [RcCtx.bind, RcCtx.set, Ne.symm hcp, hxp]
            have hall
                : ∀ y,
                  incAll mask.toList (Γx.bind c uint8 .nonref) y
                    = if (E y).isSome then
                        ((Γx.bind c uint8 .nonref) y).map incI
                      else
                        (Γx.bind c uint8 .nonref) y := by
              intro y; rw [incAll_pt hnodupM]; simp only [hmaskSome]
            have hallp
                : incAll mask.toList (Γx.bind c uint8 .nonref) p
                  = some ⟨.obj (m + 1) eo bx, ip.ty, cp⟩ := by
              rw [hall, hpE]; exact hsp
            refine reset_slow (Γ₂ := ji.ctx.bind c uint8 .nonref)
              (Γ₁ :=
                (incAll mask.toList (Γx.bind c uint8 .nonref)).set p
                  ((Mode.obj? m bx).map fun md => ⟨md, ip.ty, cp⟩))
              hJ'' rfl rfl
              (fun z ch pe hz => hsE z ch pe ((hmaskE z ch pe).1 hz))
              hallp ⟨_, _, _, rfl⟩ (by unfold VarInfo.IsObj; simp [hpr])
              (by simp [TokCtx.setPtr])
              (by simp [RcCtx.consumeN, hallp]) ?_ ?_ (by simp [RcCtx.bind, RcCtx.set])
              (by simp [TokCtx.setPtr, TokCtx.setBool]) ?_ ?_
            · refine dropsTo_iff.2 fun y => ?_
              by_cases eyp : y = p
              · subst eyp
                simp only [RcCtx.set, ↓ reduceIte, RcCtx.bind, Ne.symm hcp]
                exact hdp
              · have e1
                    : ((incAll mask.toList (Γx.bind c uint8 .nonref)).set p
                          ((Mode.obj? m bx).map fun md => (⟨md, ip.ty, cp⟩ : VarInfo)))
                        y
                      = incAll mask.toList (Γx.bind c uint8 .nonref) y := by
                  simp [RcCtx.set, eyp]
                rw [e1, hall]
                by_cases eyc : y = c
                · subst eyc
                  have h2 : (Γx.bind y uint8 .nonref) y = (ji.ctx.bind y uint8 .nonref) y := by
                    simp [RcCtx.bind, RcCtx.set]
                  rw [hcE, h2]
                  exact dropPt_refl _
                · have h2 : (ji.ctx.bind c uint8 .nonref) y = ji.ctx y := by
                    simp [RcCtx.bind, RcCtx.set, eyc]
                  have h3 : (Γx.bind c uint8 .nonref) y = Γx y := by simp [RcCtx.bind, RcCtx.set, eyc]
                  rw [h2, h3]
                  cases hEy : E y with
                  | some fl =>
                    obtain ⟨j, hj, -, hdp'⟩ := hxE y fl.1 fl.2 hEy
                    simp only [Option.isSome_some, ↓ reduceIte, hj, Option.map_some]
                    exact hdp'
                  | none =>
                    simp only [Option.isSome_none, Bool.false_eq_true, ↓ reduceIte]; exact hxo y eyp hEy
            · exact wf_bind_fresh hjwf (cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1)
                fun _ _ _ h => nomatch h
            · refine ⟨
                fun t' ti h1 => ⟨
                  ti,
                  by simpa [TokCtx.setPtr, TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld] using h1,
                  rfl,
                  rfl,
                  fun _ h => h
                ⟩,
                fun y q j h1 hq => ?_
              ⟩
              have hqt : q ≠ decl.fvarId := fun e' => hq (by simp [ji, e'])
              simp only [TokCtx.setPtr, TokCtx.setBool, TokCtx.bindLet, TokCtx.setFld,
                hfc' y q j h1, ↓ reduceIte]
              exact hfb y q j h1 hqt
            · refine dropsTo_iff.2 fun y => ?_
              by_cases eyc : y = c
              · subst eyc
                have h1 : ji.ctx y = none := cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
                have h2 : (ji.ctx.bind y uint8 .nonref) y = some ⟨.nonref, uint8, none⟩ := by
                  simp [RcCtx.bind, RcCtx.set]
                rw [h2, h1]
                simp [DropPt]
              · simp only [RcCtx.bind, RcCtx.set, eyc, ↓ reduceIte]; exact dropPt_refl _
          have hufr
              : ∀ idx < mask.size,
                mask[idx]! = none
                  → (Γ₀ (us idx).1 = none ∧ ¬ F₀ (us idx).1 ∧ Γo (us idx).1 = none)
                    ∧ (us idx).1 ≠ c ∧ (us idx).1 ≠ p ∧ (us idx).1 ≠ decl.fvarId := by
            intro idx hidx hn
            have hmem : (us idx).1 ∈ Code.binders (resetFastF p mask rj c us) := by
              rw [resetFastF_eq]; exact mem_binders_fast _ idx hidx hn
            have hmM
                : (us idx).1 ∈ Code.binders (Code.let ⟨c, cbn, uint8, .isShared p⟩
                  (mkIfF c uint8 rt' (resetSlowF p mask rj c) (resetFastF p mask rj c us))) := by
              rw [hBM]; exact List.mem_cons_of_mem _ hmem
            obtain ⟨h1, -, -, h4, h5⟩ := hfr _ (.inr (.inr (.inr (.inr hmM))))
            have hndM' := hndM
            rw [hBM, List.nodup_cons] at hndM'
            exact ⟨
              ⟨h1, h4, h5⟩,
              fun e' => hndM'.1 (e' ▸ hmem),
              fun e' => (by rw [e', hpi] at h1; cases h1),
              fun e' => htM (e' ▸ hmM)
            ⟩
          -- helper: any erased `.obj` variable is live in `Γ₀`, hence has a field fact for `p`
          have hfld_of_obj
              : ∀ z j ch pe k' e' b' ty' c',
                (j, z, ch, pe) ∈ zs → Γo z = some ⟨.obj k' e' b', ty', c'⟩
                  → (cX L ρ TT Γ₀).flds z = some (p, j) := by
            intro z j ch pe k' e' b' ty' c' hzj hgz
            have hEz : E z = some (ch, pe) := (hdomE z ch pe).2 ⟨j, hzj⟩
            obtain ⟨jz, hjz, -, hdp⟩ := hR₀.someE z ch pe hEz
            rw [hgz] at hjz; cases hjz
            have hz0 : (Γ₀ z).isSome = true := by
              cases h0 : Γ₀ z with
              | some _ => rfl
              | none =>
                exfalso
                simp only [oΓ, cΓ, h0] at hdp
                split at hdp <;> simp [incI, flagInfo, DropPt] at hdp
            obtain ⟨h', hL⟩ := hzL j z ch pe hzj
            exact factsOf_par hz0 hL (by simp [hpi])
          by_cases hA : Γ'' p = none
          · -- the object leaves the scope: the hot path reuses it
            have hm0 : m = 0 := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · exact h0
              · exfalso
                have h1 := dropsTo_iff.1 hd' p
                rw [hA, hΓ'y p (Ne.symm hxp), hΓ1] at h1
                simp [RcCtx.set, Mode.obj?, DropPt, Nat.pos_iff_ne_zero.1 h0] at h1
            subst hm0
            have hG' : G = List.range n := by simp [hG, hA]
            have hjp : ji.ctx p = none := by
              show cΓ F₀ fs (Γ''.set decl.fvarId none) p = none
              exact cΓ_none (by simp [RcCtx.set, Ne.symm hxp, hA]) hpF
            -- Step 1: clear `p`'s backing in `Γo`
            let Γo1 : RcCtx := Γo.set p (some ⟨.obj 1 eo none, ip.ty, cpo⟩)
            have hd_o1 : Γo.DropsTo Γo1 := fun y => by
              by_cases e' : y = p
              · subst e'; simp [Γo1, hpo]
              · simp only [Γo1, RcCtx.set_ne _ _ e']; exact dropPt_refl _
            have hwf_o1 : Γo1.WF :=
              wf_setMode hR₀.wf hpo (by simp [VarInfo.IsLive]) (fun _ _ _ h' => nomatch h')
            refine .weaken hd_o1 hwf_o1 (TokCtx.DropsTo.refl _) ?_
            -- Step 2: reback erased `.obj` variables that `ji.ctx` unbacks
            let needsReback (y : FVarId) : Bool :=
              match ji.ctx y with
              | some ⟨.obj _ _ (some _), _, _⟩ => false
              | _ => true
            let rls : List (FVarId × Nat) :=
              (zs.filter fun iz => isObjE (Γo1 iz.2.1) && needsReback iz.2.1).map
                fun iz => (iz.2.1, iz.1)
            have hrls_mem : ∀ z j, (z, j) ∈ rls ↔
                (∃ ch pe, (j, z, ch, pe) ∈ zs) ∧ isObjE (Γo1 z) = true ∧ needsReback z = true := by
              intro z j
              constructor
              · intro hm'
                obtain ⟨⟨j', z', ch, pe⟩, h1, h2⟩ := List.mem_map.1 hm'
                simp only [Prod.mk.injEq] at h2
                obtain ⟨rfl, rfl⟩ := h2
                obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
                simp only [Bool.and_eq_true] at h4
                exact ⟨⟨ch, pe, h3⟩, h4.1, h4.2⟩
              · rintro ⟨⟨ch, pe, h1⟩, h2, h3⟩
                exact List.mem_map.2 ⟨(j, z, ch, pe),
                  List.mem_filter.2 ⟨h1, by simp [h2, h3]⟩, rfl⟩
            refine reback_list (p := p) (ip := ⟨.obj 1 eo none, ip.ty, cpo⟩) rls Γo1
              (by simp [Γo1]) rfl hig (fun z j hzj => ?_) ?_
            · obtain ⟨⟨ch, pe, h1⟩, h2, -⟩ := (hrls_mem z j).1 hzj
              have hzp : z ≠ p := fun e' => by
                have := (hdomE z ch pe).2 ⟨j, h1⟩; rw [e', hpE] at this; cases this
              refine ⟨hzp, ?_⟩
              simp only [Γo1, RcCtx.set, hzp, ↓ reduceIte] at h2
              cases hgz : Γo z with
              | none => simp [hgz, isObjE] at h2
              | some iz =>
                rcases iz with ⟨im, ity, ic⟩
                cases im with
                | obj k' e' b' => exact hfld_of_obj z j ch pe k' e' b' ity ic h1 hgz
                | nonref | persistent | token => simp [hgz, isObjE] at h2
            -- Step 3: weaken `Γo2` to `Γw`
            let Γo2 : RcCtx := rebackAll p rls Γo1
            have hΓo2_p : Γo2 p = some ⟨.obj 1 eo none, ip.ty, cpo⟩ := by
              rw [show Γo2 p = _ from rebackAll_apply p rls Γo1 p]
              have hnp : p ∉ rls.map (·.1) := fun hm' => by
                obtain ⟨⟨z, j⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                obtain ⟨⟨ch, pe, h1⟩, -⟩ := (hrls_mem z j).1 hzj
                have := (hdomE z ch pe).2 ⟨j, h1⟩
                rw [hpE] at this; cases this
              simp [hnp, Γo1]
            have hΓo2_noneE : ∀ y, E y = none → y ≠ p → Γo2 y = Γo y := by
              intro y hEy hyp
              rw [show Γo2 y = _ from rebackAll_apply p rls Γo1 y]
              have hny : y ∉ rls.map (·.1) := fun hm' => by
                obtain ⟨⟨z, j⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                obtain ⟨⟨ch, pe, h1⟩, -⟩ := (hrls_mem z j).1 hzj
                have := (hdomE z ch pe).2 ⟨j, h1⟩
                rw [hEy] at this; cases this
              simp [hny, Γo1, hyp]
            have hΓo2_someE : ∀ y ch pe, E y = some (ch, pe) →
                ∃ j, Γo2 y = some j ∧ IncFlagOk ch pe j ∧ DropPt (some (incI j)) (ji.ctx y)
                  ∧ (∀ k' e' ps, j.mode = .obj k' e' (some ps) →
                      ps = [p] ∨ (∃ n' e'', ji.ctx y = some ⟨.obj n' e'' (some ps), j.ty, (ji.ctx y).elim none (·.ctor?)⟩ ∧ p ∉ ps)) := by
              intro y ch pe hEy
              have hyp : y ≠ p := fun e' => by rw [e', hpE] at hEy; cases hEy
              obtain ⟨j, hj, hfl, hdp⟩ := hpd y ch pe hEy
              have h1 : Γo1 y = some j := by simp [Γo1, hyp, hj]
              rw [show Γo2 y = _ from rebackAll_apply p rls Γo1 y]
              by_cases hmem : y ∈ rls.map (·.1)
              · simp only [hmem, ↓ reduceIte, h1]
                obtain ⟨⟨z, idx⟩, hzj, rfl⟩ := List.mem_map.1 hmem
                obtain ⟨-, hobj, hnr⟩ := (hrls_mem z idx).1 hzj
                rcases j with ⟨jm, jty, jc⟩
                cases jm with
                | obj k' e' b' =>
                  refine ⟨⟨.obj k' false (some [p]), jty, jc⟩, rfl, ?_, ?_, ?_⟩
                  · obtain ⟨h1', h2', h3', h4', h5'⟩ := hfl
                    exact ⟨(by unfold VarInfo.IsObj at h1' ⊢; exact h1'), (by simp),
                      (fun hp' => by rcases h3' hp' with h' | h' <;> cases h'),
                      (fun hc => by unfold VarInfo.IsPtr at h4' ⊢; exact h4' hc),
                      (fun h' => nomatch h')⟩
                  · cases hjiy : ji.ctx z with
                    | none => rw [hjiy] at hdp; simp [incI, DropPt] at hdp
                    | some i' =>
                      rw [hjiy] at hdp
                      rcases i' with ⟨m', ty', c'⟩
                      obtain ⟨hty', hc', hm'⟩ := hdp
                      cases m' with
                      | obj n'' e'' b'' =>
                        simp only [incI] at hty' hc' hm' ⊢
                        have hb'' : b'' = none := by
                          cases b'' with
                          | none => rfl
                          | some qs => simp [needsReback, hjiy] at hnr
                        subst hb''
                        exact ⟨hty', hc', hm'.1, hm'.2.1, .inr ⟨Nat.succ_pos _, rfl⟩⟩
                      | nonref | persistent | token => simp [incI] at hm'
                  · intro k'' e'' ps hmb; cases hmb; exact .inl rfl
                | nonref | persistent | token => simp [h1, isObjE] at hobj
              · simp only [hmem, ↓ reduceIte, h1]
                refine ⟨j, rfl, hfl, hdp, fun k' e' ps hmb => .inr ?_⟩
                have hnr_false : needsReback y = false := by
                  cases hnr : needsReback y with
                  | false => rfl
                  | true =>
                    exfalso
                    obtain ⟨idx, hidx⟩ := (hdomE y ch pe).1 hEy
                    have hobj : isObjE (Γo1 y) = true := by
                      rw [h1]; rcases j with ⟨jm, _, _⟩; simp only at hmb; subst hmb; rfl
                    exact hmem (List.mem_map.2 ⟨(y, idx), (hrls_mem y idx).2 ⟨⟨ch, pe, hidx⟩, hobj, hnr⟩, rfl⟩)
                cases hjiy : ji.ctx y with
                | none => simp [needsReback, hjiy] at hnr_false
                | some i' =>
                  rcases i' with ⟨m', ty', c'⟩
                  cases m' with
                  | obj n'' e'' b'' =>
                    cases b'' with
                    | none => simp [needsReback, hjiy] at hnr_false
                    | some qs =>
                      rw [hjiy] at hdp
                      rcases j with ⟨jm, jty, jc⟩
                      simp only at hmb
                      subst hmb
                      obtain ⟨hty', -, -, -, hb'⟩ := hdp
                      have hqs : qs = ps := by
                        rcases hb' with h' | ⟨-, h'⟩
                        · exact Option.some.inj h'
                        · cases h'
                      subst hqs
                      simp only [incI_ty] at hty'
                      subst hty'
                      refine ⟨n'', e'', rfl, fun hpq => ?_⟩
                      obtain ⟨jp, hjp', -⟩ := hjwf y _ n'' e'' qs hjiy rfl p hpq
                      rw [hjp] at hjp'; cases hjp'
                  | nonref | persistent | token => simp [needsReback, hjiy] at hnr_false
            let Γw : RcCtx := fun y =>
              if y = p then Γo2 p
              else if (E y).isSome then Γo2 y
              else ji.ctx y
            have hd_w : Γo2.DropsTo Γw := fun y => by
              simp only [Γw]
              by_cases eyp : y = p
              · simp only [eyp, ↓ reduceIte]; exact dropPt_refl _
              · simp only [eyp, ↓ reduceIte]
                cases hEy : E y with
                | some _ => simp only [Option.isSome_some, ↓ reduceIte]; exact dropPt_refl _
                | none =>
                  simp only [Option.isSome_none, Bool.false_eq_true, ↓ reduceIte]
                  rw [hΓo2_noneE y hEy eyp]
                  exact dropPt_trans (hR₀.noneE y hEy) (hdrop0 y eyp)
            have hwfW : Γw.WF := by
              have hlive_w : ∀ q jq', ji.ctx q = some jq' → jq'.IsLive → ¬ IsIgnoredTy jq'.ty →
                  ∃ jq, Γw q = some jq ∧ jq.IsLive ∧ ¬ IsIgnoredTy jq.ty := by
                intro q jq' hq hql hqi
                simp only [Γw]
                by_cases eqp : q = p
                · subst eqp; rw [hjp] at hq; cases hq
                · simp only [eqp, ↓ reduceIte]
                  cases hEq : E q with
                  | none => exact ⟨jq', hq, hql, hqi⟩
                  | some fl =>
                    obtain ⟨jq, hjq, hfl, hdp, -⟩ := hΓo2_someE q fl.1 fl.2 hEq
                    rw [hq] at hdp
                    exact ⟨jq, by simp [hjq], isLive_of_notTok hfl.2.1, by simpa [hdp.1] using hqi⟩
              intro y i n' e' ps hy hmy q hq
              simp only [Γw] at hy
              by_cases eyp : y = p
              · subst eyp; simp only [↓ reduceIte, hΓo2_p, Option.some.injEq] at hy
                subst hy; cases hmy
              · simp only [eyp, ↓ reduceIte] at hy
                cases hEy : E y with
                | none =>
                  simp only [hEy, Option.isSome_none, Bool.false_eq_true, ↓ reduceIte] at hy
                  obtain ⟨jq', hq', hql, hqi⟩ := hjwf y i n' e' ps hy hmy q hq
                  exact hlive_w q jq' hq' hql hqi
                | some fl =>
                  simp only [hEy, Option.isSome_some, ↓ reduceIte] at hy
                  obtain ⟨j, hj, -, -, hps⟩ := hΓo2_someE y fl.1 fl.2 hEy
                  rw [hj] at hy; cases hy
                  rcases hps n' e' ps hmy with rfl | ⟨n'', e'', hjiy, -⟩
                  · simp only [List.mem_singleton] at hq
                    subst hq
                    exact ⟨⟨.obj 1 eo none, ip.ty, cpo⟩, by simp [Γw, hΓo2_p], by simp [VarInfo.IsLive], hig⟩
                  · obtain ⟨jq', hq', hql, hqi⟩ := hjwf y _ n'' e'' ps hjiy rfl q hq
                    exact hlive_w q jq' hq' hql hqi
            refine .weaken hd_w hwfW (TokCtx.DropsTo.refl _) ?_
            have hwp : Γw p = some ⟨.obj 1 eo none, ip.ty, cpo⟩ := by simp [Γw, hΓo2_p]
            have hwc : Γw c = none := by
              simp only [Γw, hcp, ↓ reduceIte, hcE, Option.isSome_none, Bool.false_eq_true]
              exact cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
            have hwo : ∀ y, y ≠ p → E y = none → Γw y = ji.ctx y := by
              intro y hyp hEy; simp [Γw, hyp, hEy]
            -- the projections handed over to the token
            let ts : List (FVarId × Nat) :=
              (zs.filter fun iz => isObjE (Γw iz.2.1)).map fun iz => (iz.2.1, iz.1)
            have hts : ∀ z j, (z, j) ∈ ts ↔ (∃ ch pe, (j, z, ch, pe) ∈ zs) ∧ isObjE (Γw z) = true := by
              intro z j
              constructor
              · intro hm'
                obtain ⟨⟨j', z', ch, pe⟩, h1, h2⟩ := List.mem_map.1 hm'
                simp only [Prod.mk.injEq] at h2
                obtain ⟨rfl, rfl⟩ := h2
                obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
                exact ⟨⟨ch, pe, h3⟩, h4⟩
              · rintro ⟨⟨ch, pe, h1⟩, h2⟩
                exact List.mem_map.2 ⟨(j, z, ch, pe), List.mem_filter.2 ⟨h1, h2⟩, rfl⟩
            have hzsnd : (zs.map (·.2.1)).Nodup := by
              rw [List.Nodup, List.pairwise_map]
              refine (List.Pairwise.of_map
                (R := fun a b => a ≠ b)
                Prod.fst
                (fun a b h e => h (congrArg Prod.fst e))
                hndz).imp_of_mem fun {x y} hx hy hne heq => hne ?_
              obtain ⟨i, z, c1, p1⟩ := x
              obtain ⟨i', z', c2, p2⟩ := y
              simp only at heq
              subst heq
              have hi_eq := hzi i i' z c1 p1 c2 p2 hx hy
              subst hi_eq
              have h1 := (hmk i z c1 p1).2 hx
              have h2 := (hmk i z c2 p2).2 hy
              rw [h1] at h2
              cases h2
              rfl
            have hzsome : ∀ z, (E z).isSome → ∃ j ch pe, (j, z, ch, pe) ∈ zs := fun z hz => by
              obtain ⟨⟨ch, pe⟩, hEz⟩ := Option.isSome_iff_exists.1 hz
              obtain ⟨j, hj⟩ := (hdomE z ch pe).1 hEz
              exact ⟨j, ch, pe, hj⟩
            have hbackp
                : ∀ z iz m' e' ps,
                  Γw z = some iz → iz.mode = .obj m' e' (some ps) → p ∈ ps → z ∈ ts.map (·.1) := by
              intro z iz m' e' ps hz hmz hpz
              cases hEz : E z with
              | some fl =>
                obtain ⟨j, ch, pe, hj⟩ := hzsome z (by simp [hEz])
                have hob : isObjE (Γw z) = true := by
                  rw [hz]; rcases iz with ⟨im, _, _⟩; simp only at hmz; subst hmz; rfl
                exact List.mem_map.2 ⟨(z, j), (hts z j).2 ⟨⟨ch, pe, hj⟩, hob⟩, rfl⟩
              | none =>
                exfalso
                by_cases ezp : z = p
                · subst ezp; rw [hwp] at hz; cases hz; simp at hmz
                · rw [hwo z ezp hEz] at hz
                  obtain ⟨j, hj, -, -⟩ := hjwf z iz m' e' ps hz hmz p hpz
                  rw [hjp] at hj; cases hj
            have hcases
                : ∀ z j,
                  (z, j) ∈ ts
                    → z ≠ p ∧ (cX L ρ TT Γ₀).flds z = some (p, j)
                      ∧ ∃ m' e' b' ty' c', Γw z = some ⟨.obj m' e' b', ty', c'⟩ := by
              intro z j hzj
              obtain ⟨⟨ch, pe, hj⟩, hob⟩ := (hts z j).1 hzj
              have hEz : E z = some (ch, pe) := (hdomE z ch pe).2 ⟨j, hj⟩
              have hzp : z ≠ p := fun e' => by rw [e', hpE] at hEz; cases hEz
              refine ⟨hzp, ?_, ?_⟩
              · obtain ⟨iz, hiz, -⟩ := hR₀.someE z ch pe hEz
                have hgwz : Γw z = Γo2 z := by simp [Γw, hzp, hEz]
                rw [hgwz, show Γo2 z = _ from rebackAll_apply p rls Γo1 z] at hob
                simp only [Γo1, RcCtx.set, hzp, ↓ reduceIte, hiz] at hob
                rcases iz with ⟨im, ity, ic⟩
                cases im with
                | obj k' e' b' => exact hfld_of_obj z j ch pe k' e' b' ity ic hj hiz
                | nonref | persistent | token => split at hob <;> simp [isObjE] at hob
              · cases hgw : Γw z with
                | none => simp [hgw, isObjE] at hob
                | some iz =>
                  rcases iz with ⟨im, ity, ic⟩
                  cases im with
                  | obj m' e' b' => exact ⟨m', e', b', ity, ic, rfl⟩
                  | nonref | persistent | token => simp [hgw, isObjE] at hob
            refine .isSharedCases ts rfl rfl hwc hXc rfl hwp rfl (by omega) hig hpr ?_ ?_ ?_
              (fun k' hm' => (mkIfF_default hm').elim)
            · intro _ _
              refine ⟨?_, ?_, hcases, hbackp⟩
              · have : ts.map (·.1) = (zs.filter fun iz => isObjE (Γw iz.2.1)).map (·.2.1) := by
                  simp [ts, List.map_map]
                rw [this]
                exact (List.filter_sublist.map _).nodup hzsnd
              · have : ts.map (·.2) = (zs.filter fun iz => isObjE (Γw iz.2.1)).map (·.1) := by
                  simp [ts, List.map_map]
                rw [this]
                exact (List.filter_sublist.map _).nodup hndz
            · -- the hot path
              intro info k' h' hm' hc0 _ _
              obtain ⟨-, rfl⟩ := (mkIfF_ctor hm').resolve_right fun ⟨h1, _⟩ => by omega
              rw [resetFastF_eq]
              have hu'
                  : ∀ idx < mask.size,
                    mask[idx]! = none
                      → ((RcCtx.transfer Γw p ts).bind c uint8 .nonref) (us idx).1 = none
                        ∧ (us idx).1 ≠ c ∧ (us idx).1 ≠ p
                        ∧ ∀ y q j, ji.flds y = some (q, j) → y ≠ (us idx).1 := by
                intro idx hidx hn
                obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hufr idx hidx hn
                have hu'' : Γ'' (us idx).1 = none := hnone'' _ h6 h1
                have huE : E (us idx).1 = none := by
                  cases e' : E (us idx).1 with
                  | none => rfl
                  | some fl =>
                    obtain ⟨j, hj, -⟩ := hR₀.someE _ fl.1 fl.2 e'; rw [h3] at hj; cases hj
                have hwu : Γw (us idx).1 = none := by
                  rw [hwo _ h5 huE]
                  exact cΓ_none (by simp [RcCtx.set, h6, hu'']) h2
                refine ⟨?_, h4, h5, fun y q j h7 e' => ?_⟩
                · have : RcCtx.transfer Γw p ts (us idx).1 = none := by
                    unfold RcCtx.transfer; simp only [h5, ↓ reduceIte, hwu]
                  simp [RcCtx.bind, RcCtx.set, h4, this]
                · obtain ⟨h8, -⟩ := factsOf_cases h7; rw [e', hu''] at h8; cases h8
              have hwfT : (RcCtx.transfer Γw p ts).WF := transfer_wf hwfW hbackp
              have htc : RcCtx.transfer Γw p ts c = none := by
                unfold RcCtx.transfer; simp only [hcp, ↓ reduceIte, hwc]
              refine reset_fast (ty := ip.ty) hJ'' rfl rfl (by simp [RcCtx.bind, RcCtx.set])
                (fun j hj => by rw [hG']; exact List.mem_range.2 (hsz ▸ hj))
                hu' (wf_bind_fresh hwfT htc fun _ _ _ h => nomatch h) ?_ mask.size (Nat.le_refl _) _
                (ts.map (·.2)) (by simp [TokCtx.setBool, TokCtx.setTok]) ?_ ?_
                (by simp [TokCtx.setBool]) ?_ ?_ ?_
              · refine dropsTo_iff.2 fun y => ?_
                by_cases eyc : y = c
                · subst eyc
                  have h1 : ji.ctx y = none := cΓ_none (by simp [RcCtx.set, hct, hc'']) hfc.2.2.2.1
                  have h2
                      : ((RcCtx.transfer Γw p ts).bind y uint8 .nonref) y
                        = some ⟨.nonref, uint8, none⟩ := by
                    simp [RcCtx.bind, RcCtx.set]
                  rw [h2, h1]
                  simp [DropPt]
                · have h0
                      : ((RcCtx.transfer Γw p ts).bind c uint8 .nonref) y
                        = RcCtx.transfer Γw p ts y := by
                    simp [RcCtx.bind, RcCtx.set, eyc]
                  rw [h0]
                  by_cases eyp : y = p
                  · subst eyp; rw [hjp, transfer_self]; exact dropPt_refl _
                  · cases hEy : E y with
                    | none =>
                      have hny : y ∉ ts.map (·.1) := fun hm' => by
                        obtain ⟨⟨z, j⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                        obtain ⟨⟨ch, pe, h1⟩, -⟩ := (hts z j).1 hzj
                        have := (hdomE z ch pe).2 ⟨j, h1⟩; rw [hEy] at this; cases this
                      rw [transfer_not eyp hny, hwo y eyp hEy]
                      exact dropPt_refl _
                    | some fl =>
                      obtain ⟨j, hj, -, hdp, hps⟩ := hΓo2_someE y fl.1 fl.2 hEy
                      have hwy : Γw y = some j := by simp [Γw, eyp, hEy, hj]
                      rcases j with ⟨jm, jty, jc⟩
                      cases jm with
                      | obj k' e' b' =>
                        obtain ⟨idx, ch, pe, hidx⟩ := hzsome y (by simp [hEy])
                        have hmy : y ∈ ts.map (·.1) :=
                          List.mem_map.2 ⟨(y, idx), (hts y idx).2 ⟨⟨ch, pe, hidx⟩, by simp [hwy, isObjE]⟩, rfl⟩
                        rw [transfer_mem eyp hmy hwy]
                        cases b' with
                        | none => exact hdp
                        | some ps =>
                          rcases hps k' e' ps rfl with rfl | ⟨n'', e'', hjiy, hnp⟩
                          · simp only [Option.bind_some, List.mem_singleton, ↓ reduceIte]
                            cases hjiy : ji.ctx y with
                            | none => rw [hjiy] at hdp; simp [incI, DropPt] at hdp
                            | some i' =>
                              rw [hjiy] at hdp
                              rcases i' with ⟨m', ty', c'⟩
                              cases m' with
                              | obj n'' e'' b'' =>
                                obtain ⟨hty', hc', hn'', he'', hb''⟩ := hdp
                                refine ⟨hty', hc', hn'', he'', .inl ?_⟩
                                rcases hb'' with rfl | ⟨-, rfl⟩
                                · exfalso
                                  obtain ⟨jp, hjp', -⟩ := hjwf y _ n'' e'' [p] hjiy rfl p (List.mem_singleton_self p)
                                  rw [hjp] at hjp'; cases hjp'
                                · rfl
                              | nonref | persistent | token => obtain ⟨-, -, hmd⟩ := hdp; simp [incI] at hmd
                          · simp only [Option.bind_some, hnp, ↓ reduceIte]
                            exact hdp
                      | nonref | persistent | token =>
                        have hny : y ∉ ts.map (·.1) := fun hm' => by
                          obtain ⟨⟨z, idx⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                          have hob := ((hts z idx).1 hzj).2
                          simp [hwy, isObjE] at hob
                        rw [transfer_not eyp hny, hwy]
                        simpa [incI] using hdp
              · intro j hj
                obtain ⟨⟨z, j'⟩, hzj, rfl⟩ := List.mem_map.1 hj
                obtain ⟨⟨ch, pe, h1⟩, -⟩ := (hts z j').1 hzj
                exact mask_lt ((hmk j' z ch pe).2 h1)
              · intro j hj hn hm'
                obtain ⟨⟨z, j'⟩, hzj, rfl⟩ := List.mem_map.1 hm'
                obtain ⟨⟨ch, pe, h1⟩, -⟩ := (hts z j').1 hzj
                have := (hmk j' z ch pe).2 h1
                simp [getElem!_def, this] at hn
              · refine ⟨fun t' ti h1 => ?_, fun y q j h1 hq => ?_⟩
                · have h1' : (cX L ρ TT Γ₀).toks t' = some ti := h1
                  have htp : t' ≠ p := by rintro rfl; rw [hXp] at h1'; cases h1'
                  exact ⟨
                    ti,
                    by
                      simpa [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setPtr,
                        TokCtx.setFld, htp] using h1',
                    rfl,
                    rfl,
                    fun _ h => h
                  ⟩
                · have hqt : q ≠ decl.fvarId := fun e' => hq (by simp [ji, e'])
                  simp only [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setPtr,
                    TokCtx.setFld, hfc' y q j h1, ↓ reduceIte]
                  exact hfb y q j h1 hqt
              · intro y k h1
                simp only [TokCtx.setTok, TokCtx.setBool, TokCtx.bindLet, TokCtx.setPtr,
                  TokCtx.setFld, hfc' y _ _ h1, ↓ reduceIte]
                obtain ⟨hy, q₀, h', hL, hc⟩ := factsOf_cases h1
                have hyt : y ≠ decl.fvarId := by rintro rfl; rw [hi₀.lets.1, hv] at hL; cases hL
                have hy₀ := hdom'' y hyt hy
                rcases hc with ⟨rfl, -⟩ | ⟨hρq, -⟩
                · obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy₀
                  exact absurd htb (hi₀.pe y iy k _ h' hiy hL)
                · rcases hρ'case q₀ _ hρq with ⟨rfl, -, -⟩ | hρq'
                  · exact factsOf_par hy₀ hL (by simp [hpi])
                  · exact absurd htb (hi₀.rng q₀ _ hρq')
              · intro idx hidx hn
                obtain ⟨⟨h1, -, -⟩, -, h5, -⟩ := hufr idx hidx hn
                have : (cX L ρ TT Γ₀).toks (us idx).1 = none :=
                  cX_toks_none fun ⟨_, h2, _⟩ => by rw [h1] at h2; cases h2
                simpa [TokCtx.setBool, TokCtx.setTok, TokCtx.bindLet, TokCtx.setPtr,
                  TokCtx.setFld, h5] using this
            · -- the cold path
              intro info k' h' hm' hne
              rcases mkIfF_ctor hm' with ⟨h1, -⟩ | ⟨-, rfl⟩
              · exact absurd h1 hne
              refine slow_gen Γw none cpo hwc hwp ?_
                (fun y ch pe hEy => by
                  have hyp : y ≠ p := fun e' => by rw [e', hpE] at hEy; cases hEy
                  obtain ⟨j, hj, hfl, hdp, -⟩ := hΓo2_someE y ch pe hEy
                  exact ⟨j, by simp [Γw, hyp, hEy, hj], hfl, hdp⟩)
                (fun y hyp hEy => by rw [hwo y hyp hEy]; exact dropPt_refl _)
              rw [hjp]
              simp [Mode.obj?, DropPt]
          · -- the object stays in scope: the hot path is dead
            have hB0 : ¬(m = 0 ∧ b = none) := fun ⟨h1, h2⟩ =>
              hA (hd'.weak.dom (by rw [hΓ'y p (Ne.symm hxp), hΓ1]; simp [RcCtx.set, Mode.obj?, h1, h2]))
            have hBo0 : ¬(m = 0 ∧ bo = none) := fun ⟨h1, h2⟩ =>
              hB0 ⟨h1, by rcases hbo' with rfl | ⟨-, rfl⟩; exact h2; rfl⟩
            have hcdp
                : cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) p
                  = (Mode.obj? m b).map fun md => (⟨md, ip.ty, (fgt fs p ip).ctor?⟩ : VarInfo) := by
              unfold cΓ
              rw [hΓ'y p (Ne.symm hxp), hΓ1]
              simp only [RcCtx.set, ↓ reduceIte]
              cases hob : Mode.obj? m b with
              | none => simp [hpF]
              | some md =>
                have : md.isTok = false := by
                  unfold Mode.obj? at hob
                  split at hob
                  · cases hob
                  · cases hob; rfl
                simp only [Option.map_some, this, Bool.false_eq_true, ↓ reduceIte]
                obtain ⟨n', e', b', rfl⟩ : ∃ n' e' b', md = .obj n' e' b' := by
                  unfold Mode.obj? at hob; split at hob <;> cases hob; exact ⟨_, _, _, rfl⟩
                by_cases hp' : p ∈ fs <;> simp [fgt, hp', hm]
            refine .isSharedCases [] rfl rfl hfc.2.2.2.2 hXc rfl hpo rfl (by omega) hig hpr
              (fun h1 h2 => absurd ⟨by omega, h2⟩ hBo0)
              (fun _ _ _ _ _ h1 h2 => absurd ⟨by omega, h2⟩ hBo0)
              ?_
              (fun k' hm' => (mkIfF_default hm').elim)
            intro info k' h' hm' hne
            rcases mkIfF_ctor hm' with ⟨h1, -⟩ | ⟨-, rfl⟩
            · exact absurd h1 hne
            refine slow_gen Γo bo cpo hfc.2.2.2.2 hpo ?_ hpd
              (fun y hyp hEy => dropPt_trans (hR₀.noneE y hEy) (hdrop0 y hyp))
            have h1 : DropPt (cΓ F₀ fs (Γ₁.bind decl.fvarId decl.type .token) p) (cΓ F₀ fs Γ'' p) :=
              dropsTo_iff.1 hcd p
            rw [hcdp] at h1
            have h2 : DropPt ((Mode.obj? m bo).map fun md => (⟨md, ip.ty, cpo⟩ : VarInfo))
                ((Mode.obj? m b).map fun md => (⟨md, ip.ty, (fgt fs p ip).ctor?⟩ : VarInfo)) := by
              rcases hbo' with rfl | ⟨-, rfl⟩
              · cases hm' : Mode.obj? m b with
                | none => simp [DropPt]
                | some md =>
                  unfold Mode.obj? at hm'
                  split at hm'
                  · cases hm'
                  · cases hm'
                    simp [DropPt, hcpo']
              · have hm_pos : 0 < m := by
                  rcases Nat.eq_zero_or_pos m with rfl | hpos
                  · exact absurd ⟨rfl, rfl⟩ hB0
                  · exact hpos
                simp [Mode.obj?, Nat.pos_iff_ne_zero.1 hm_pos, DropPt, hcpo', hm_pos]
            have h3 : DropPt ((Mode.obj? m bo).map fun md => (⟨md, ip.ty, cpo⟩ : VarInfo))
                (cΓ F₀ fs Γ'' p) :=
              dropPt_trans h2 h1
            show DropPt _ (cΓ F₀ fs (Γ''.set decl.fvarId none) p)
            rwa [hΓt'']

end

end Lean.Compiler.LCNF.ERSpec
