module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Let
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
The `let` case of the typing proof of `explicitRc`: the result of the pass on `let x := v; k` from
the result on `k`.
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

section

variable {S : Sigs} {K : KCtx} {ty : Expr}

theorem fv_dom {v : LetValue .impure} (hv : LetValue.RcPre S K ty v)
    : ∀ z, LetValue.fv v z → (K z).isSome := by
  have argD
      : ∀ {args : Array (Arg .impure)},
        (∀ a ∈ args.toList, K.toRc.ArgLive a)
          → ∀ z, Arg.fvar z ∈ args → (K z).isSome := fun hl z hz => by
    obtain ⟨i, hi, -⟩ := toRc_live (hl _ (Array.mem_toList_iff.2 hz)); simp [hi]
  intro z hz
  cases v with
  | lit | erased => cases hz
  | ctor _ _ _ => exact argD (fun a ha => (hv.2.1 a ha).2) z hz
  | pap _ _ _ => exact argD (fun a ha => (hv.2.2 a ha).2) z hz
  | oproj _ _ _ | uproj _ _ _ | sproj _ _ _ _ | reset _ _ _ =>
    cases hz; rcases hv.2 with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ <;> simp [hi]
  | unbox _ _ =>
    cases hz; obtain ⟨i, hi, -⟩ := toRc_live hv.2.1; simp [hi]
  | box _ _ _ =>
    cases hz; obtain ⟨i, hi, -⟩ := hv.2.2; simp [hi]
  | fap f as _ =>
    obtain ⟨-, -, -, -, -, -, hps⟩ := hv
    have hne : as ≠ #[] := by rintro rfl; simp [LetValue.fv] at hz
    obtain ⟨-, -, -, -, hl⟩ := hps hne
    exact argD hl z hz
  | fvar f as =>
    rcases hz with rfl | hz
    · obtain ⟨i, hi, -⟩ := toRc_live hv.2.2.1; simp [hi]
    · exact argD (fun a ha => (hv.2.2.2 a ha).2) z hz
  | reuse w _ _ as _ =>
    rcases hz with rfl | hz
    · obtain ⟨i, hi, -⟩ := hv.2.1; simp [hi]
    · exact argD (fun a ha => (hv.2.2.2.2.2 a ha).2) z hz
  | isShared | proj | const => exact hv.elim

theorem useLetValueF_vars
    {ctx : Context} {v : LetValue .impure} (hv : LetValue.RcPre S K ty v)
    (L : LiveVars) (z : FVarId)
    : (useLetValueF ctx v L).vars.contains z = true
      ↔ LetValue.fv v z ∨ L.vars.contains z = true := by
  cases v with
  | isShared | proj | const => exact hv.elim
  | lit | erased => simp [useLetValueF, LetValue.fv]
  | ctor | pap | fap => simp only [useLetValueF, LetValue.fv, useArgsF_vars]
  | oproj | uproj | sproj | unbox | box | reset =>
    simp only [useLetValueF, LetValue.fv, useVarF_vars, Bool.or_eq_true, beq_iff_eq]
    exact or_congr ⟨Eq.symm, Eq.symm⟩ Iff.rfl
  | fvar | reuse =>
    simp only [useLetValueF, LetValue.fv, useVarsF_vars, Array.mem_append, mem_argsUsed,
      List.mem_toArray, List.mem_singleton]

theorem useLetValueF_mem
    {ctx : Context} (v : LetValue .impure) {L : LiveVars} {z : FVarId} (h : L.Mem z)
    : (useLetValueF ctx v L).Mem z := by
  cases v with
  | oproj | uproj | sproj | unbox | box | reset => exact useVarF_mem _ _ _ _ h
  | ctor | pap | fap => exact useArgsF_mem _ _ _ _ h
  | fvar | reuse => exact useVarsF_mem _ _ _ _ h
  | _ => exact h

theorem LOk.useLetValueF
    {R : FVarId → Prop} {ctx : Context} {v : LetValue .impure} {K₀ : KCtx}
    (hv : LetValue.RcPre S K₀ ty v) (hd : ∀ z, LetValue.fv v z → (K z).isSome) (h : CtxInv R ctx K)
    {L : LiveVars} (hL : LOk ctx K L)
    : LOk ctx K (useLetValueF ctx v L) := by
  cases v with
  | isShared | proj | const => exact hv.elim
  | lit | erased => exact hL
  | ctor | pap | fap => exact hL.useArgsF h fun z hz => hd z hz
  | oproj | uproj | sproj | unbox | box | reset => exact hL.useVarF h (hd _ rfl)
  | fvar f as | reuse f _ _ as _ =>
    refine hL.useVarsF h fun z hz => ?_
    rw [Array.mem_append, mem_argsUsed] at hz
    rcases hz with hz | hz
    · simp only [List.mem_toArray, List.mem_singleton] at hz; exact hd z (.inl hz)
    · exact hd z (.inr hz)

theorem JInv.scope
    {ctx : Context} {E : FVarId → Prop} {JK : JPreCtx} {J : RcJCtx}
    {jpp : FVarId → Array (Param .impure)} (hJ : JInv ctx K E JK J jpp)
    {j : FVarId} {jp : JPre} {Lj : LiveVars}
    (hj : JK j = some jp) (hLj : ctx.jpLiveVarMap.get? j = some Lj)
    {z : FVarId} (hz : Lj.Mem z)
    : (K z).isSome := by
  have := hJ j
  simp only [hj] at this
  obtain ⟨Kj, Lj', Dj, h1, -, -, -, -, hsub, hjl, -⟩ := this
  rw [hLj] at h1
  cases h1
  cases hkz : Kj z with
  | none => have := hjl.scope z hz; rw [hkz] at this; cases this
  | some i => obtain ⟨i', hi', -⟩ := hsub z i hkz; simp [hi']

theorem addDecIfNeededF_addVar
    {ctx : Context} {L : LiveVars} {x y : FVarId} (h : y ≠ x) (k : Code .impure)
    : addDecIfNeededF ctx (L.addVar x) y k = addDecIfNeededF ctx L y k := by
  have : (x == y) = false := by simp [Ne.symm h]
  simp only [addDecIfNeededF, addVar_borrows, addVar_vars, this, Bool.false_or]

theorem canon_addVar_irrel
    {E : FVarId → Prop} {L : LiveVars} {D : DerivedValMap} {y : FVarId} {i : KInfo}
    (hy : K y = some i) (hk : i.kind = .nonref ∨ i.kind = .persistent)
    : canon K E (L.addVar y) D = canon K E L D := by
  unfold canon
  refine ctxOf_congr fun z j hz => ?_
  by_cases hzy : z = y
  · grind
  · exact ⟨
      fun _ => ⟨by rw [addVar_borrows], ownCount_addVar_ne _ hzy, fun _ => rfl, fun _ _ => Iff.rfl⟩,
      fun _ => ownCount_addVar_ne _ hzy
    ⟩

end

theorem let_ok_scope
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K)
    (hJscope : ∀ {j jp Lj z}, JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj
      → Lj.Mem z → (K z).isSome)
    (hE : EInv ctx K E)
    {decl : LetDecl .impure} {k : Code .impure} (hR : ∀ y, Code.ResetTarget (.let decl k) y → R y)
    (hpre : Code.RcPre S R retTy rl? JK K E (.let decl k))
    (hnd : ¬ LetValue.DeadEnd S K.toRc decl.value)
    (ih : CodeOk S retTy rl? (letCtx ctx decl) (letK R K decl.fvarId decl.type decl.value)
      (LetValue.nextExcl E decl.fvarId decl.value) JK J k (codeF sp jpp (letCtx ctx decl) k).1
      (codeF sp jpp (letCtx ctx decl) k).2)
    : CodeOk S retTy rl? ctx K E JK J (.let decl k) (codeF sp jpp ctx (.let decl k)).1
      (codeF sp jpp ctx (.let decl k)).2 := by
  obtain ⟨x, bn, ty, v⟩ := decl
  obtain ⟨hx, hv, hreset, hreuse, -⟩ := hpre
  have hf := CtxInv.letCtx (decl := ⟨x, bn, ty, v⟩) h hK hx hv hS.builtins hnd
  simp only at hf ih hR
  rw [codeF]
  dsimp only
  generalize codeF sp jpp (letCtx ctx ⟨x, bn, ty, v⟩) k = r at ih ⊢
  obtain ⟨k', Lk⟩ := r
  generalize letCtx ctx ⟨x, bn, ty, v⟩ = ctx' at hf ih ⊢
  simp only at ih ⊢
  have h' := hf.1
  have hK' : KOk (letK R K x ty v) := hK.bindLet hv
  have hd := fv_dom hv
  have hfvx : ∀ z, LetValue.fv v z → z ≠ x := fun z hz hzx => by
    have := hd z hz; rw [hzx, hx] at this; cases this
  have hd' : ∀ z, LetValue.fv v z → (letK R K x ty v z).isSome := fun z hz => by
    rw [letK, KCtx.bind_ne _ _ _ _ _ (hfvx z hz)]; exact hd z hz
  have hlive : ∀ z, Code.LiveIn JK.live k z → z ≠ x → (K z).isSome := fun z hz hzx => by
    have := ih.lok.scope z (.inl ((ih.live z).2 hz))
    rwa [letK, KCtx.bind_ne _ _ _ _ _ hzx] at this
  refine ⟨fun z => ?_, ?_, fun j jp Lj hj hLj hjt z hz => ?_, ?_⟩
  · simp only [letLiveF, erase_vars, useLetValueF_vars hv, ih.live, Code.LiveIn]
    constructor <;> grind
  · exact LOk.letErase h h' hx hf (LOk.useLetValueF hv hd' h' ih.lok)
  · have hz' := hJscope hj hLj hz
    refine (erase_mem _ _ _).2
      ⟨fun hzx => (by rw [hzx, hx] at hz'; cases hz'), useLetValueF_mem v ?_⟩
    exact ih.jumps j jp Lj hj (by rw [hf.2.2.2.2.2.1]; exact hLj) hjt z hz
  · have hxK' : letK R K x ty v x = some _ := KCtx.bind_self _ _ _ _ _ _
    have hk₁ := rc_decIfNeeded h' hK' ih.lok.closed ih.lok.uc h'.pers hxK' ih.typed
    have hEx : ¬ E x := fun hEx => by have := (hE x hEx).1; rw [hx] at this; cases this
    have hproj
        : ∀ y,
          y ≠ x → (letK R K x ty v y).isSome
            → RcTyped S retTy rl? J
              (canon (letK R K x ty v) (LetValue.nextExcl E x v) ((Lk.addVar x).addVar y)
                ctx'.derivedValMap)
              (addDecIfNeededF ctx' Lk y (addDecIfNeededF ctx' Lk x k')) := by
      intro y hyx hy
      obtain ⟨iy, hiy⟩ := Option.isSome_iff_exists.1 hy
      rw [← addDecIfNeededF_addVar hyx]
      exact rc_decIfNeeded h' hK'
        (fun z hz p hp => mem_addVar x (ih.lok.closed z hz p hp))
        (fun z hz => ih.lok.uc z hz)
        h'.pers hiy hk₁
    have hX : ∀ z i, K z = some i → LetValue.nextExcl E x v z → E z := by
      rintro z i hz (⟨-, hE, -⟩ | ⟨rfl, -⟩)
      · exact hE
      · rw [hx] at hz; cases hz
    have hn1 : ∀ (hnb : Lk.borrows.contains x = false), ownCount (Lk.addVar x) x = 1 := fun hnb =>
      ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, hnb])
    have hnb
        : LetValue.derivedArgs? v = none → (∀ f, v ≠ .fap f #[] rfl)
          → Lk.borrows.contains x = false :=
      LetCtxFacts.not_borrowed h h' hx hf ih.lok
    have hfresh
        : LetValue.derivedArgs? v = none → (∀ f, v ≠ .fap f #[] rfl) → LetValue.rcKind v = .obj
          → ty.isPossibleRef = true
          → ModeMatch (.obj 1 true none) (LetValue.rcKind v) True
            ((Lk.addVar x).borrows.contains x = true) (ownCount (Lk.addVar x) x)
            (paOf ctx'.derivedValMap x) := fun hd hnf hrk _ =>
      ⟨hrk, by rw [addVar_borrows, hnb hd hnf]; simp, by omega, hn1 (hnb hd hnf), by simp⟩
    have hy2
        : ∀ y iy,
          K y = some iy → iy.kind ≠ .token
            → ∃ j,
              ctxOf K E
                    (fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
                    (ownCount ((Lk.addVar x).addVar y)) (paOf ctx'.derivedValMap) y
                  = some j
                ∧ j.IsLive ∧ j.ty = iy.ty
                ∧ ((iy.kind = .obj ∨ iy.kind = .persistent) → j.IsRef) := by
      intro y iy hiy hnt
      obtain ⟨j, hj, hl, hty, -, hjo, hjp, -⟩ :=
        ctxOf_live (X := E) (pa := paOf ctx'.derivedValMap)
          (B := fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
          (n := ownCount ((Lk.addVar x).addVar y)) hiy hnt
          (fun _ => by
            by_cases hb : ((Lk.addVar x).addVar y).borrows.contains y = true
            · exact .inl hb
            · exact .inr (by rw [ownCount_eq (by simp [addVar_vars]) (by simpa using hb)]; omega))
      refine ⟨j, hj, hl, hty, fun hk => ?_⟩
      unfold VarInfo.IsRef
      rcases hk with hk | hk
      · obtain ⟨_, _, _, hm⟩ := hjo hk; rw [hm]; trivial
      · rw [hjp hk]; trivial
    have hrn
        : ∀ y,
          K.IsRef y ∨ K.NonPtr y
            → y ≠ x ∧ (K y).isSome
              ∧ ∃ j,
                ctxOf K E
                      (fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
                      (ownCount ((Lk.addVar x).addVar y)) (paOf ctx'.derivedValMap) y
                    = some j
                  ∧ (j.IsRef ∨ j.NonPtr) := by
      rintro y (⟨iy, hiy, hky⟩ | ⟨iy, hiy, hk, hob, hig⟩)
      · obtain ⟨j, hj, -, -, hjr⟩ := hy2 y iy hiy (by rcases hky with h | h <;> simp [h])
        exact ⟨ne_of_some hx hiy, by simp [hiy], j, hj, .inl (hjr hky)⟩
      · exact ⟨
          ne_of_some hx hiy,
          by simp [hiy],
          ⟨.nonref, iy.ty, iy.ctor?⟩,
          by simp [ctxOf, hiy, hk],
          .inr ⟨rfl, hob, hig⟩
        ⟩
    have hscalar : ∀ (hno : ¬ IsObjTy ty), ty.isPossibleRef = true → False := fun hno hp => by
      rw [isPossibleRef_of_not_isObjTy hno] at hp; cases hp
    have hdead : ∀ z, ¬ Code.LiveIn JK.live k z → Lk.vars.contains z = false := fun z hz =>
      (Bool.eq_false_or_eq_true _).resolve_left fun h1 => hz ((ih.live z).1 h1)
    have hnonref_read := fun y (hyx : y ≠ x) (hyK : (K y).isSome) (hno : ¬ IsObjTy ty)
        (hlt : LetTyped S _ x ty v _) =>
      typed_simple h hK hx hf ih.lok (readFacts_var (ctx' := ctx') x y hyx Lk) hv
        (m := .nonref) (X := E) (Xx := True) (bn := bn) hlt
        (fun hp => (hscalar hno hp).elim) (fun _ => trivial) hX
        (hproj y hyx (by rw [letK, KCtx.bind_ne _ _ _ _ _ hyx]; exact hyK))
    cases v with
    | isShared | proj | const => exact hv.elim
    | lit _ | erased =>
      exact typed_simple h hK hx hf ih.lok (readFacts_none x Lk) hv (X := E)
        (by first | exact LetTyped.lit hv | exact LetTyped.erased hv)
        (hfresh rfl (fun _ h => by cases h) rfl) (fun _ => trivial) hX hk₁
    | box ty' y hh =>
      obtain ⟨hobj, hsc, iy, hiy, hnt, hty⟩ := hv
      have hyx := ne_of_some hx hiy
      have hky := hK.nonref_of_scalar hiy (hty ▸ hsc)
      have hiy' : letK R K x ty (.box ty' y hh) y = some iy := by
        rw [letK, KCtx.bind_ne _ _ _ _ _ hyx]; exact hiy
      refine typed_simple h hK hx hf ih.lok (readFacts_var x y hyx Lk)
        ⟨hobj, hsc, iy, hiy, hnt, hty⟩ (X := E)
        (LetTyped.box hobj hsc (ctxOf_nonref hiy hky) trivial hty)
        (fun _ => ⟨rfl, by rw [addVar_borrows, addVar_borrows, hnb rfl (fun _ h => by cases h)]; simp,
          by omega, by rw [ownCount_addVar_ne _ (Ne.symm hyx), hn1 (hnb rfl (fun _ h => by cases h))],
          by simp⟩)
        (fun _ => trivial) hX (by rw [canon_addVar_irrel hiy' (.inl hky)]; exact hk₁)
    | ctor info args hh | pap f args hh =>
      exact typed_alloc h hK hx hf ih.lok
        (fun Γ Γ₁ ho hc => by
          first
          | exact LetTyped.ctor hv.1 ho hv.2.2.1 hv.2.2.2.1 hc
          | exact LetTyped.pap hv.1 hv.2.1 ho hc)
        (fun a ha => by first | exact hv.2.1 a ha | exact hv.2.2 a ha)
        (fun _ h => h) rfl (fun _ h => by cases h) rfl hv hk₁
    | reuse w info u args hh =>
      exact typed_reuse h hK hx hf ih.lok rfl (hdead w (hreuse w info u args hh rfl)) hv hk₁
    | fvar f args =>
      exact typed_ap h hK hx hf ih.lok rfl hv hk₁
    | reset n y hh =>
      exact typed_reset h hK hx hf ih.lok rfl (hR y (.inl ⟨n, hh, rfl⟩))
        (hdead y (hreset n y hh rfl)) hv hnd hk₁
    | fap f args hh =>
      by_cases hne : args = #[]
      · subst hne
        have ⟨_, rt, hrt, hty1, hty2, hnd, _⟩ := hv
        have hbv : borrowedValue Lk x (.fap f #[] hh) = .fap f #[] hh :=
          (borrowedValue_fap Lk x f #[] hh).elim (·.2) fun h => absurd h.1 (hnd rfl)
        have hnc : ∀ z, ¬ LetValue.nextExcl E x (.fap f #[] hh) z := fun _ =>
          nextExcl_call (v := .fap f #[] hh) trivial
            (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        simp only [letCodeF, hbv, letLiveF, useLetValueF, show useArgsF ctx' #[] Lk = Lk from rfl]
        exact typed_simple h hK hx hf ih.lok (readFacts_none x Lk) hv (m := .persistent)
          (X := fun _ => False) (Xx := False) (ctxOf_unexcl ▸ LetTyped.const hrt hty1 hty2)
          (fun _ => rfl) (hnc x) (fun z _ _ => hnc z) hk₁
      · exact typed_fap hS h hK hx hf ih.lok rfl hne hv hk₁
    | uproj i y hh =>
      obtain ⟨hyx, hyK, j, hj, hjr⟩ := hrn y hv.2
      exact hnonref_read y hyx hyK (not_isObjTy_of_scalar hv.1) (LetTyped.uproj hv.1 hj hjr)
    | sproj n off y hh =>
      obtain ⟨hyx, hyK, j, hj, hjr⟩ := hrn y hv.2
      exact hnonref_read y hyx hyK hv.1 (LetTyped.sproj hv.1 hj hjr)
    | unbox y hh =>
      obtain ⟨hno, hl, ho⟩ := hv
      obtain ⟨iy, hiy, hnt⟩ := toRc_live hl
      obtain ⟨iy', hiy', hio⟩ := toRc_argObj ho
      rw [hiy] at hiy'; cases hiy'
      obtain ⟨j, hj, hjl, hjty, -⟩ := hy2 y iy hiy hnt
      exact hnonref_read y (ne_of_some hx hiy) (by simp [hiy]) hno
        (LetTyped.unbox hno hj hjl (by unfold VarInfo.IsObj; rw [hjty]; exact hio))
    | oproj i y hh =>
      have hv0 := hv
      obtain ⟨hobj, hry⟩ := hv0
      obtain ⟨iy, hiy, hky⟩ := hry.resolve_right fun hn => hnd (KCtx.toRc_nonPtr.2 hn)
      have hyx := ne_of_some hx hiy
      have hiy' : letK R K x ty (.oproj i y hh) y = some iy := by
        rw [letK, KCtx.bind_ne _ _ _ _ _ hyx, hiy]
      by_cases hpr : ty.isPossibleRef = true
      · by_cases hxb : Lk.borrows.contains x = true
        · obtain ⟨j, hj, -, -, hjr⟩ := hy2 y iy hiy (by rcases hky with h | h <;> simp [h])
          have hxD : x ∈ ctx'.derivedValMap := by
            rcases ih.lok.borrowable x hxb with hm | ⟨p, hp⟩
            · rcases (hf.2.2.2.2.1 x).1 hm with hm | ⟨-, f', hf'⟩
              · obtain ⟨-, -, i, hi, -⟩ := h.uc x hm; rw [hx] at hi; cases hi
              · cases hf'
            · exact (h'.dm_child p x hp).1
          have hpa : paOf ctx'.derivedValMap x = [y] := by
            rw [paOf, hf.2.1 hxD]
            simp only [LetValue.derivedArgs?, Option.getD_some, KCtx.refParents, List.filter_cons,
              List.filter_nil, hiy]
            rcases hky with h1 | h1 <;> simp [h1]
          simp only [letCodeF, hpr, hxb, Bool.not_true, Bool.false_or, ite_true]
          exact typed_simple h hK hx hf ih.lok (readFacts_var x y hyx Lk) hv
            (m := .obj 0 false (some [y])) (X := E) (Xx := True)
            (LetTyped.oproj (isObjTy_of hobj) hj (hjr hky))
            (fun _ => ⟨
              rfl,
              by rw [addVar_borrows, addVar_borrows]; exact hxb,
              (ownCount_of_borrows (by rw [addVar_borrows, addVar_borrows]; exact hxb)).symm,
              rfl,
              hpa
            ⟩)
            (fun _ => trivial)
            hX (hproj y hyx (by rw [hiy']; rfl))
        · simp only [letCodeF, hpr, hxb, Bool.not_true, Bool.false_or]
          exact typed_oproj_owned h hK hx hf ih.lok rfl (by simpa using hxb) hEx hv hnd
            (hproj y hyx (by rw [hiy']; rfl))
      · obtain ⟨j, hj, -, -, hjr⟩ := hy2 y iy hiy (by rcases hky with h | h <;> simp [h])
        have hpr' : ty.isPossibleRef = false := Bool.eq_false_iff.2 hpr
        simp only [letCodeF, hpr', Bool.not_false, Bool.true_or, ite_true]
        exact typed_simple h hK hx hf ih.lok (readFacts_var x y hyx Lk) hv
          (m := .obj 0 false (some [y])) (X := E) (Xx := True)
          (LetTyped.oproj (isObjTy_of hobj) hj (hjr hky))
          (fun hp => absurd hp hpr)
          (fun _ => trivial)
          hX (hproj y hyx (by rw [hiy']; rfl))

theorem let_ok
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {sp : Name → Array (Param .impure)}
    {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
    {JK : JPreCtx} {J : RcJCtx} (hS : SigOk S sp) (h : CtxInv R ctx K) (hK : KOk K)
    (hJ : JInv ctx K E JK J jpp) (hE : EInv ctx K E)
    {decl : LetDecl .impure} {k : Code .impure} (hR : ∀ y, Code.ResetTarget (.let decl k) y → R y)
    (hpre : Code.RcPre S R retTy rl? JK K E (.let decl k))
    (hnd : ¬ LetValue.DeadEnd S K.toRc decl.value)
    (ih : CodeOk S retTy rl? (letCtx ctx decl) (letK R K decl.fvarId decl.type decl.value)
      (LetValue.nextExcl E decl.fvarId decl.value) JK J k (codeF sp jpp (letCtx ctx decl) k).1
      (codeF sp jpp (letCtx ctx decl) k).2)
    : CodeOk S retTy rl? ctx K E JK J (.let decl k) (codeF sp jpp ctx (.let decl k)).1
      (codeF sp jpp ctx (.let decl k)).2 :=
  let_ok_scope hS h hK (fun hj hLj hz => hJ.scope hj hLj hz) hE hR hpre hnd ih
