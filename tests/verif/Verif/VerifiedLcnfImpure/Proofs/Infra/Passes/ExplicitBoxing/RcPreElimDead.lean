module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPreCode
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
import all Lean.Compiler.LCNF.Basic

/-!
`elimDeadVars` turns code that satisfies the precondition of `explicitRc` without the condition that
every join point is jumped to (`Code.RcPreW`) into code that satisfies it (`Code.RcPre`,
`Code.ED.rcPre`). `ElimDeadInv` relates the contexts of the input and of the output on the variables
that the output uses.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

open Sem

/-! ## The used set -/

/-- The used set after `elimDead` consists of the used set before and the variables of the code. -/
theorem Code.ED.used
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ x, s' x = true → s x = true ∨ Code.fv c' x ∨ Code.jfv c' x ∨ x ∈ Code.binders c := by
  induction h using
      Code.ED.rec
        (motive_2 := fun alts s alts' s' _ =>
          ∀ x,
            s' x = true → s x = true ∨ Alts.fv alts' x ∨ Alts.jfv alts' x ∨ x ∈ Alts.binders alts)
    <;> grind [Code.fv, Code.jfv, Alts.fv, Alts.jfv, Code.binders, Alts.binders, Used.insert_iff,
      collectArg_iff, collectArgs_iff, collectLetValue_cases]

/-! ## Liveness -/

theorem _root_.Lean.Compiler.LCNF.Sem.Code.Hygienic.head_alt
    {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {alts : List (Alt .impure)}
    (h : Code.Hygienic (.cases ⟨tn, rt, d, ⟨a :: alts⟩⟩))
    : Code.Hygienic a.getCode :=
  h.alt (a := a) (by simp [Cases.alts])

/-! ## Further syntactic facts -/

theorem Code.ED.resetTarget
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (h : Code.ED c s c' s')
    : ∀ y, Code.ResetTarget c' y → Code.ResetTarget c y := by
  induction h using
      Code.ED.rec
        (motive_2 := fun alts _ alts' _ _ =>
          ∀ y, Alts.ResetTarget alts' y → Alts.ResetTarget alts y)
    <;> grind [Code.ResetTarget, Alts.ResetTarget]

mutual

theorem Code.jfv_jumpsTo : ∀ {c : Code .impure} {j : FVarId}, Code.jfv c j → Code.JumpsTo c j
  | .let _ k, _, h
  | .letValues _ _ _ k _, _, h
  | .oset _ _ _ k _, _, h
  | .uset _ _ _ k _, _, h
  | .sset _ _ _ _ _ k _, _, h
  | .setTag _ _ k _, _, h
  | .inc _ _ _ _ k _, _, h
  | .dec _ _ _ _ _ k _, _, h
  | .del _ k _, _, h =>
    Code.jfv_jumpsTo (c := k) h
  | .jp ⟨_, _, _, _, b⟩ k, _, h =>
    h.imp (Code.jfv_jumpsTo (c := b)) (fun h => Code.jfv_jumpsTo (c := k) h.2)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, h =>
    Alts.jfv_jumpsTo (alts := alts) h
  | .jmp _ _, _, h =>
    h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h =>
    h.elim

theorem Alts.jfv_jumpsTo
    : ∀ {alts : List (Alt .impure)} {j : FVarId}, Alts.jfv alts j → Alts.JumpsTo alts j
  | [], _, h => h.elim
  | .ctorAlt _ k _ :: alts, _, h
  | .default k :: alts, _, h
  | .alt _ _ k _ :: alts, _, h =>
    h.imp (Code.jfv_jumpsTo (c := k)) (Alts.jfv_jumpsTo (alts := alts))

end

theorem Alts.ED.infos {alts alts' : List (Alt .impure)} {s s' : Used} (h : Alts.ED alts s alts' s')
    : alts'.map Alt.info? = alts.map Alt.info? := by
  induction h using Alts.ED.rec (motive_1 := fun _ _ _ _ _ => True) <;> simp_all [Alt.info?]

end Lean.Compiler.LCNF.ElimDeadSpec

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ElimDeadSpec ImpureType

/-! ## Transfer of the precondition to a smaller context -/

section Transfer

variable {R'' : FVarId → Prop} {K K'' : KCtx}

/-- `y` has the same information in `K''` as in `K`. -/
def Agree (R'' : FVarId → Prop) (K K'' : KCtx) (y : FVarId) : Prop :=
  (∀ i, K y = some i → ∃ i'', K'' y = some i'' ∧ InfoRel R'' y i i'') ∧ (K y = none → K'' y = none)

theorem Agree.toRc {y : FVarId} (h : Agree R'' K K'' y) : K''.toRc y = K.toRc y := by
  cases hK : K y with
  | none => simp [KCtx.toRc, hK, h.2 hK]
  | some i =>
    obtain ⟨i'', hK'', hr⟩ := h.1 i hK
    simp [KCtx.toRc, hK, hK'', hr.1, hr.2.1, hr.2.2.1]

theorem Agree.kind {y : FVarId} (h : Agree R'' K K'' y)
    : (K'' y).map (·.kind) = (K y).map (·.kind) := by
  cases hK : K y with
  | none => simp [h.2 hK]
  | some i =>
    obtain ⟨i'', hK'', hr⟩ := h.1 i hK
    simp [hK'', hr.1]

theorem argObjLive_transfer
    {a : Arg .impure}
    (h : ∀ y, a = .fvar y → Agree R'' K K'' y) (ha : K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
    : K''.toRc.ArgObj a ∧ K''.toRc.ArgLive a := by
  match a, ha with
  | .fvar y, ha =>
    have := (h y rfl).toRc
    simp only [RcCtx.ArgObj, RcCtx.ArgLive, RcCtx.Live, this] at ha ⊢
    exact ha
  | .erased, ha => exact ha

theorem argLive_transfer
    {a : Arg .impure} (h : ∀ y, a = .fvar y → Agree R'' K K'' y) (ha : K.toRc.ArgLive a)
    : K''.toRc.ArgLive a := by
  match a, ha with
  | .fvar y, ha =>
    have := (h y rfl).toRc
    simp only [RcCtx.ArgLive, RcCtx.Live, this] at ha ⊢
    exact ha
  | .erased, ha => exact ha

theorem borrowArgsUnowned_transfer
    : ∀ {ps : List (Param .impure)} {as : List (Arg .impure)},
      (∀ y, Arg.fvar y ∈ as → Agree R'' K K'' y) → BorrowArgsUnowned K ps as
        → BorrowArgsUnowned K'' ps as
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | p :: ps, a :: as, hag, ⟨h₁, h₂⟩ => by
    refine ⟨fun hb y hy => ?_, borrowArgsUnowned_transfer (fun y hy => hag y (.tail _ hy)) h₂⟩
    subst hy
    obtain ⟨i, hi, hk⟩ := h₁ hb y rfl
    obtain ⟨i'', hi'', hr⟩ := (hag y (.head _)).1 i hi
    exact ⟨i'', hi'', hk.imp (hr.1 ▸ ·) hr.2.2.2.1⟩

theorem derivedArgs_fv
    {v : LetValue .impure} {ys : List FVarId} (h : LetValue.derivedArgs? v = some ys)
    {y : FVarId} (hy : y ∈ ys)
    : LetValue.fv v y := by
  cases v with
  | oproj _ z =>
    simp only [LetValue.derivedArgs?, Option.some.injEq] at h
    subst h
    simp only [List.mem_singleton] at hy
    exact hy
  | fap f as =>
    simp only [LetValue.derivedArgs?] at h
    obtain ⟨k, -, hk⟩ := mem_fapDerivedArgs.1 (by rw [h]; exact hy)
    exact Array.mem_of_getElem? hk
  | _ => simp [LetValue.derivedArgs?] at h

theorem unowned_transfer
    {R : FVarId → Prop} (hRR : ∀ x, R'' x → R x)
    {x : FVarId} {v : LetValue .impure}
    (hag : ∀ y, LetValue.fv v y → Agree R'' K K'' y) (h : LetValue.Unowned R K x v)
    : LetValue.Unowned R'' K'' x v := by
  rcases h with h | ⟨hR, ys, hys, hun⟩
  · exact .inl h
  · have hrp : K''.refParents ys = K.refParents ys :=
      KCtx.refParents_congr fun y hy => (hag y (derivedArgs_fv hys hy)).kind
    refine .inr ⟨fun h => hR (hRR x h), ys, hys, fun y hy => ?_⟩
    rw [hrp] at hy
    obtain ⟨i, hi, hu⟩ := hun y hy
    obtain ⟨i'', hi'', hr⟩ := (hag y (derivedArgs_fv hys (List.mem_filter.1 hy).1)).1 i hi
    exact ⟨i'', hi'', hr.2.2.2.1 hu⟩

theorem unowned_transfer_rev
    {R : FVarId → Prop} {x : FVarId} {v : LetValue .impure}
    (hx : R'' x) (h : LetValue.Unowned R'' K'' x v)
    : LetValue.Unowned R K x v := by
  grind [LetValue.Unowned]

theorem LetValue.RcPre.transfer
    {S : Sigs} {ty : Expr} {v : LetValue .impure} (h : LetValue.RcPre S K ty v)
    (hag : ∀ y, LetValue.fv v y → Agree R'' K K'' y) (hR : ∀ n y hh, v = .reset n y hh → R'' y)
    : LetValue.RcPre S K'' ty v := by
  have isRef : ∀ {y}, LetValue.fv v y → K.IsRef y → K''.IsRef y := fun hy ⟨i, hi, hk⟩ => by
    obtain ⟨i'', hi'', hr⟩ := (hag _ hy).1 i hi
    exact ⟨i'', hi'', hr.1 ▸ hk⟩
  have nonPtr
      : ∀ {y}, LetValue.fv v y → K.NonPtr y → K''.NonPtr y := fun hy ⟨i, hi, hk, ho, hig⟩ => by
    obtain ⟨i'', hi'', hr⟩ := (hag _ hy).1 i hi
    exact ⟨i'', hi'', hr.1 ▸ hk, hr.2.1 ▸ ho, hr.2.1 ▸ hig⟩
  have proj : ∀ {y}, LetValue.fv v y → K.IsRef y ∨ K.NonPtr y → K''.IsRef y ∨ K''.NonPtr y :=
    fun hy => Or.imp (isRef hy) (nonPtr hy)
  have args
      : ∀ {as : Array (Arg .impure)},
        (∀ y, Arg.fvar y ∈ as → LetValue.fv v y)
          → (∀ a ∈ as.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
          → ∀ a ∈ as.toList, K''.toRc.ArgObj a ∧ K''.toRc.ArgLive a := fun hs ha a hm =>
    argObjLive_transfer (fun y hy => hag y (hs y (hy ▸ Array.mem_toList_iff.1 hm))) (ha a hm)
  cases v with
  | lit | erased => exact h
  | ctor info as => exact ⟨h.1, args (fun _ h => h) h.2.1, h.2.2⟩
  | oproj i y => exact ⟨h.1, proj rfl h.2⟩
  | uproj i y => exact ⟨h.1, proj rfl h.2⟩
  | sproj n off y => exact ⟨h.1, proj rfl h.2⟩
  | unbox y =>
    have := (hag y rfl).toRc
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨h₁, ?_, ?_⟩
    · simp only [RcCtx.Live] at h₂ ⊢; rw [this]; exact h₂
    · simp only [RcCtx.ArgObj] at h₃ ⊢; rw [this]; exact h₃
  | box ty' y =>
    obtain ⟨h₁, h₂, i, hi, hk, hty⟩ := h
    obtain ⟨i'', hi'', hr⟩ := (hag y rfl).1 i hi
    exact ⟨h₁, h₂, i'', hi'', hr.1 ▸ hk, hr.2.1 ▸ hty⟩
  | fap f as =>
    obtain ⟨hd, rt, hrt, ho, hi, hnil, hps⟩ := h
    refine ⟨hd, rt, hrt, ho, hi, hnil, fun hne => ?_⟩
    obtain ⟨ps, hps', hsz, hfit, hl⟩ := hps hne
    exact ⟨
      ps,
      hps',
      hsz,
      argsFit_transfer hfit fun y hy i hi =>
        ⟨i, (hag y (Array.mem_toList_iff.1 hy)).toRc.trans hi, rfl⟩,
      fun a hm =>
        argLive_transfer
          (fun y hy => hag y (by subst hy; exact Array.mem_toList_iff.1 hm))
          (hl a hm)
    ⟩
  | pap f as =>
    exact ⟨h.1, h.2.1, args (fun _ h => h) h.2.2⟩
  | fvar f as =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have := (hag f (.inl rfl)).toRc
    refine ⟨h₁, ?_, ?_, args (fun _ h => .inr h) h₄⟩
    · simp only [RcCtx.ArgObj] at h₂ ⊢; rw [this]; exact h₂
    · simp only [RcCtx.Live] at h₃ ⊢; rw [this]; exact h₃
  | reset n y =>
    obtain ⟨h₁, ⟨i, hi, hk, hu⟩ | hn⟩ := h
    · obtain ⟨i'', hi'', hr⟩ := (hag y rfl).1 i hi
      exact ⟨h₁, .inl ⟨i'', hi'', hr.1 ▸ hk, fun h => hu (hr.2.2.2.2 (hR n y _ rfl) hk h)⟩⟩
    · exact ⟨h₁, .inr (nonPtr rfl hn)⟩
  | reuse w info u as =>
    obtain ⟨h₁, ⟨i, hi, hk⟩, h₃, h₄, h₅, h₆⟩ := h
    obtain ⟨i'', hi'', hr⟩ := (hag w (.inl rfl)).1 i hi
    exact ⟨h₁, ⟨i'', hi'', hr.1 ▸ hk⟩, h₃, h₄, h₅, args (fun _ h => .inr h) h₆⟩
  | isShared | proj | const => exact h.elim

end Transfer

/-! ## The invariant -/

/--
The relation between the context `K`, `JK` of the precondition of the code before `elimDeadVars`
and the context `K''`, `JK''` of its output, where `Out` is the used set after the code and `Bs`
are the binders of the code.
-/
structure ElimDeadInv
    (R'' : FVarId → Prop) (JK JK'' : JPreCtx) (K K'' : KCtx) (E E'' : FVarId → Prop) (Out : Used)
    (Bs : List FVarId)
    : Prop where
  kdom : ∀ x i'', K'' x = some i'' → ∃ i, K x = some i ∧ InfoRel R'' x i i''
  kout : ∀ x i, K x = some i → Out x = true → K'' x ≠ none
  jdom
    : ∀ j jp'',
      JK'' j = some jp''
        → ∃ jp, JK j = some jp ∧ jp''.params = jp.params ∧ ∀ y, jp''.live y → jp.live y
  jout : ∀ j jp, JK j = some jp → Out j = true → JK'' j ≠ none
  jhyg : ∀ j y, JK''.live j y → y ∉ Bs
  excl : ∀ z, E z → Out z = true → E'' z

section ElimDeadInvLemmas

variable
  {R'' : FVarId → Prop} {JK JK'' : JPreCtx} {K K'' : KCtx} {E E'' : FVarId → Prop} {Out : Used}
  {Bs : List FVarId}

theorem ElimDeadInv.agree
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs) {y : FVarId} (hy : Out y = true)
    : Agree R'' K K'' y := by
  refine ⟨fun i hi => ?_, fun hK => ?_⟩
  · cases h'' : K'' y with
    | none => exact absurd h'' (inv.kout y i hi hy)
    | some i'' =>
      obtain ⟨i₀, hi₀, hr⟩ := inv.kdom y i'' h''
      rw [hi] at hi₀
      cases hi₀
      exact ⟨i'', rfl, hr⟩
  · cases h'' : K'' y with
    | none => rfl
    | some i'' =>
      obtain ⟨i₀, hi₀, -⟩ := inv.kdom y i'' h''
      rw [hK] at hi₀
      cases hi₀

theorem ElimDeadInv.jlive
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs) {j y : FVarId} (h : JK''.live j y)
    : JK.live j y := by
  obtain ⟨jp'', hj'', hl⟩ := h
  obtain ⟨jp, hj, -, hlive⟩ := inv.jdom j jp'' hj''
  exact ⟨jp, hj, hlive y hl⟩

theorem ElimDeadInv.mono
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs)
    {Out' : Used} {Bs' : List FVarId}
    (hO : ∀ z, Out' z = true → Out z = true) (hB : ∀ z ∈ Bs', z ∈ Bs)
    : ElimDeadInv R'' JK JK'' K K'' E E'' Out' Bs' where
  kdom := inv.kdom
  kout x i hi h := inv.kout x i hi (hO x h)
  jdom := inv.jdom
  jout j jp hj h := inv.jout j jp hj (hO j h)
  jhyg j y h hm := inv.jhyg j y h (hB y hm)
  excl z hz h := inv.excl z hz (hO z h)

theorem ElimDeadInv.withE
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs)
    {E₁ E₁'' : FVarId → Prop} (h : ∀ z, E₁ z → Out z = true → E₁'' z)
    : ElimDeadInv R'' JK JK'' K K'' E₁ E₁'' Out Bs := {
  inv with
  excl := h
}

theorem ElimDeadInv.bind
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs)
    {x : FVarId} {t : Expr} {k : RcKind} {c : Option CtorInfo} {u u'' : Prop} (hx : K x = none)
    (hu : u → u'') (hu' : R'' x → (if t.isPossibleRef then k else .nonref) = .obj → u'' → u)
    : ElimDeadInv R'' JK JK'' (K.bind x t k c u) (K''.bind x t k c u'') E E'' Out Bs where
  kdom z i'' hz := by
    by_cases he : z = x
    · subst he
      rw [KCtx.bind_self] at hz
      cases hz
      exact ⟨_, KCtx.bind_self _ _ _ _ _ _, rfl, rfl, rfl, hu, hu'⟩
    · rw [KCtx.bind_ne _ _ _ _ _ he] at hz
      rw [KCtx.bind_ne _ _ _ _ _ he]
      exact inv.kdom z i'' hz
  kout z i hz h := by
    by_cases he : z = x
    · subst he; simp [KCtx.bind_self]
    · rw [KCtx.bind_ne _ _ _ _ _ he] at hz ⊢
      exact inv.kout z i hz h
  jdom := inv.jdom
  jout := inv.jout
  jhyg := inv.jhyg
  excl := inv.excl

/-- Binding a variable that the output does not use. -/
theorem ElimDeadInv.bindMid
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs)
    {x : FVarId} {t : Expr} {k : RcKind} {c : Option CtorInfo} {u : Prop}
    (hx : K x = none) (hO : Out x = false)
    : ElimDeadInv R'' JK JK'' (K.bind x t k c u) K'' E E'' Out Bs where
  kdom z i'' hz := by
    obtain ⟨i, hi, hr⟩ := inv.kdom z i'' hz
    have he : z ≠ x := fun he => by subst he; rw [hx] at hi; cases hi
    rw [KCtx.bind_ne _ _ _ _ _ he]
    exact ⟨i, hi, hr⟩
  kout z i hz h := by
    by_cases he : z = x
    · subst he; rw [hO] at h; cases h
    · rw [KCtx.bind_ne _ _ _ _ _ he] at hz
      exact inv.kout z i hz h
  jdom := inv.jdom
  jout := inv.jout
  jhyg := inv.jhyg
  excl := inv.excl

theorem ElimDeadInv.bindParams
    : ∀ {ps : List (Param .impure)} {K K'' : KCtx},
      ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs → (∀ p ∈ ps, K p.fvarId = none)
        → (ps.map (·.fvarId)).Nodup
        → ElimDeadInv R'' JK JK'' (K.bindParams ps) (K''.bindParams ps) E E'' Out Bs
  | [], _, _, inv, _, _ => inv
  | p :: ps, K, K'', inv, hps, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    refine ElimDeadInv.bindParams (ps := ps)
      (inv.bind (k := .obj) (c := none) (hps p List.mem_cons_self) id (fun _ _ => id))
      (fun q hq => ?_)
      hnd.2
    have hne : q.fvarId ≠ p.fvarId := fun he => hnd.1 ⟨q, hq, he⟩
    rw [KCtx.bind_ne _ _ _ _ _ hne]
    exact hps q (.tail _ hq)

theorem ElimDeadInv.refine
    (inv : ElimDeadInv R'' JK JK'' K K'' E E'' Out Bs)
    {d : FVarId} {i i'' : KInfo}
    (hi : K d = some i) (hi'' : K'' d = some i'') (hr : InfoRel R'' d i i'')
    (info : CtorInfo)
    : ElimDeadInv R'' JK JK'' (K.refine d info) (K''.refine d info) E E'' Out Bs where
  kdom z i₂ hz := by
    by_cases he : z = d
    · subst he
      rw [KCtx.refine_eq, hi''] at hz
      rw [KCtx.refine_eq, hi]
      simp only [KInfo.refine] at hz ⊢
      by_cases hn : i.kind = .nonref
      · simp only [hr.1, hn, ↓ reduceIte] at hz ⊢
        rw [hi''] at hz
        cases hz
        exact ⟨i, hi, hr⟩
      · simp only [hr.1, hn, ↓ reduceIte, KCtx.set, Option.some.injEq] at hz ⊢
        subst hz
        refine
          ⟨_, rfl, ?_, hr.2.1, by simp only [hr.2.2.1], hr.2.2.2.1, fun hR hk => hr.2.2.2.2 hR ?_⟩
        · simp only
        · simp only at hk; split at hk <;> simp_all
    · rw [KCtx.refine_ne info he] at hz
      rw [KCtx.refine_ne info he]
      exact inv.kdom z i₂ hz
  kout z i₂ hz h := by
    obtain ⟨i₁, h₁, -, -⟩ := KCtx.refine_some hz
    exact fun h' => inv.kout z i₁ h₁ h (KCtx.refine_none.1 h')
  jdom := inv.jdom
  jout := inv.jout
  jhyg := inv.jhyg
  excl := inv.excl

end ElimDeadInvLemmas

mutual

theorem Code.RcPreW.noRC {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    : ∀ {c : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop},
      Code.RcPreW S R retTy rl? JK K E c → Code.NoRC c
  | .let _ k, _, _, _, h => ⟨trivial, Code.RcPreW.noRC (c := k) h.2.2.2.2⟩
  | .letValues _ _ _ k _, _, _, _, h => ⟨trivial, Code.RcPreW.noRC (c := k) h.2.2.2.2.2.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, _, _, _, h =>
    ⟨trivial, Code.RcPreW.noRC (c := b) h.2.2.2.2.1, Code.RcPreW.noRC (c := k) h.2.2.2.2.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, _, _, h => by
    obtain ⟨-, i, -, -, -, ha, -⟩ := h
    exact ⟨trivial, Alts.RcPreW.noRC (alts := alts) ha⟩
  | .sset _ _ _ _ _ k _, _, _, _, h =>
    ⟨trivial, Code.RcPreW.noRC (c := k) h.2.2.2.2.2⟩
  | .uset _ _ _ k _, _, _, _, h =>
    ⟨trivial, Code.RcPreW.noRC (c := k) h.2.2.2.2⟩
  | .jmp .., _, _, _, _
  | .return .., _, _, _, _
  | .returnValues .., _, _, _, _
  | .unreach .., _, _, _, _ =>
    trivial
  | .oset .., _, _, _, h
  | .setTag .., _, _, _, h
  | .inc .., _, _, _, h
  | .dec .., _, _, _, h
  | .del .., _, _, _, h
  | .fun .., _, _, _, h =>
    h.elim

theorem Alts.RcPreW.noRC {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    : ∀ {alts : List (Alt .impure)} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId}
        {i : KInfo},
      Alts.RcPreW S R retTy rl? JK K E d i alts → Alts.NoRC alts
  | [], _, _, _, _, _, _ => trivial
  | .ctorAlt _ k _ :: alts, _, _, _, _, _, h =>
    ⟨Code.RcPreW.noRC (c := k) h.1, Alts.RcPreW.noRC (alts := alts) h.2⟩
  | .default k :: alts, _, _, _, _, _, h =>
    ⟨Code.RcPreW.noRC (c := k) h.1, Alts.RcPreW.noRC (alts := alts) h.2⟩
  | .alt .. :: _, _, _, _, _, _, h => h.elim

end

/-! ## The simulation -/

section Main

variable {S : Sigs} {R R'' : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

/-- The hygiene of a `cases` gives the hygiene of the `cases` of its remaining alternatives. -/
theorem Code.Hygienic.cases_tail
    {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {alts : List (Alt .impure)}
    (hyg : Code.Hygienic (.cases ⟨tn, rt, d, ⟨a :: alts⟩⟩))
    : Code.Hygienic (.cases ⟨tn, rt, d, ⟨alts⟩⟩) := by
  cases a with
  | alt _ _ _ h => nomatch h
  | _ =>
    refine hyg.sub (by simp only [Code.binders, Alts.binders]; exact List.sublist_append_right _ _)
      (fun y hy => ?_)
    rcases hy with (rfl | hy) | hy
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inr hy))
    · exact .inr (.inl (.inr hy))

/-- Every variable bound with kind `.obj` in `K` has an object type. -/
def KCtx.ObjTy (K : KCtx) : Prop :=
  ∀ z i, K z = some i → i.kind = .obj → IsObjTy i.ty

theorem KCtx.ObjTy.empty : KCtx.ObjTy (fun _ => none) := fun _ _ h => nomatch h

theorem KCtx.ObjTy.bind
    {K : KCtx} (h : KCtx.ObjTy K) (x : FVarId) (t : Expr) (k : RcKind) (c : Option CtorInfo)
    (u : Prop)
    : KCtx.ObjTy (K.bind x t k c u) := by
  intro z i hz hk
  by_cases he : z = x
  · subst he
    rw [KCtx.bind_self] at hz
    cases hz
    dsimp only at hk
    split at hk
    · rename_i hp; exact isObjTy_of_possibleRef hp
    · cases hk
  · rw [KCtx.bind_ne _ _ _ _ _ he] at hz
    exact h z i hz hk

theorem KCtx.ObjTy.bindParams
    : ∀ {K : KCtx} (ps : List (Param .impure)), KCtx.ObjTy K → KCtx.ObjTy (K.bindParams ps)
  | _, [], h => h
  | _, p :: ps, h => KCtx.ObjTy.bindParams ps (h.bind p.fvarId p.type .obj none p.borrow)

theorem KCtx.ObjTy.refine {K : KCtx} (h : KCtx.ObjTy K) (d : FVarId) (info : CtorInfo)
    : KCtx.ObjTy (K.refine d info) := by
  intro z i hz hk
  unfold KCtx.refine at hz
  cases hd : K d with
  | none => rw [hd] at hz; exact h z i hz hk
  | some i₀ =>
    rw [hd] at hz
    dsimp only at hz
    cases hk₀ : i₀.kind with
    | nonref => rw [hk₀] at hz; exact h z i hz hk
    | obj | persistent | token =>
      rw [hk₀] at hz
      by_cases he : z = d
      · subst he
        simp only [KCtx.set, ↓ reduceIte, Option.some.injEq] at hz
        subst hz
        dsimp only at hk ⊢
        split at hk
        · exact h z i₀ hd (hk₀.trans hk)
        · cases hk
      · simp only [KCtx.set, he, ↓ reduceIte] at hz
        exact h z i hz hk

mutual

theorem Code.RcPre.jumpsTo_liveIn
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    : ∀ {c : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {j x : FVarId},
      Code.RcPre S R retTy rl? JK K E c → Code.JumpsTo c j → JK.live j x → K x ≠ none
        → Code.LiveIn JK.live c x
  | .let decl k, JK, K, _, j, x, hpre, hjt, hjl, hK => by
    have hne : x ≠ decl.fvarId := fun he => hK (he ▸ hpre.1)
    exact .inr ⟨hne, Code.RcPre.jumpsTo_liveIn hpre.2.2.2.2 hjt hjl
      (by rw [KCtx.bind_ne _ _ _ _ _ hne]; exact hK)⟩
  | .letValues ps _ _ k _, JK, K, _, j, x, hpre, hjt, hjl, hK => by
    have hxps : x ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hK (hpre.1 p hp).1
    exact .inr ⟨hxps, Code.RcPre.jumpsTo_liveIn hpre.2.2.2.2.2.2 hjt hjl
      (by rw [KCtx.bindParams_not_mem hxps]; exact hK)⟩
  | .jp ⟨j', _, ps, _, b⟩ k, JK, K, _, j, x, hpre, hjt, hjl, hK => by
    obtain ⟨hjn, hps, -, hjt', hpb, hpk⟩ := hpre
    have hne : j ≠ j' := fun he => by
      obtain ⟨jp, hjp, -⟩ := hjl; rw [he, hjn] at hjp; cases hjp
    have hxps : x ∉ ps.toList.map (·.fvarId) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hK (hps p hp)
    have hres : Code.LiveIn
        (JK.set j' ⟨ps, fun y => Code.LiveIn JK.live b y ∧ y ∉ ps.toList.map (·.fvarId)⟩).live k x := by
      rcases hjt with hjt | hjt
      · have hlb : Code.LiveIn JK.live b x :=
          Code.RcPre.jumpsTo_liveIn hpb hjt hjl (by rw [KCtx.bindParams_not_mem hxps]; exact hK)
        exact Code.RcPre.jumpsTo_liveIn hpk hjt' (by rw [JPreCtx.live_set]; simp [hlb, hxps]) hK
      · exact Code.RcPre.jumpsTo_liveIn hpk hjt (by rw [JPreCtx.live_set]; simp [hne, hjl]) hK
    exact Code.LiveIn.mono (fun j'' y h => by rw [JPreCtx.live_set] at h; exact h) k x hres
  | .jmp j' _, JK, _, _, j, x, _, hjt, hjl, _ => by
    cases hjt; exact .inl hjl
  | .cases ⟨_, _, d, ⟨alts⟩⟩, JK, K, E, j, x, hpre, hjt, hjl, hK => by
    obtain ⟨-, i, -, -, -, ha, -⟩ := hpre
    exact .inr (Alts.RcPre.jumpsTo_liveIn ha hjt hjl hK)
  | .sset _ _ _ _ _ k _, _, _, _, _, _, hpre, hjt, hjl, hK =>
    .inr (Code.RcPre.jumpsTo_liveIn hpre.2.2.2.2.2 hjt hjl hK)
  | .uset _ _ _ k _, _, _, _, _, _, hpre, hjt, hjl, hK =>
    .inr (Code.RcPre.jumpsTo_liveIn hpre.2.2.2.2 hjt hjl hK)
  | .return .., _, _, _, _, _, _, hjt, _, _
  | .returnValues .., _, _, _, _, _, _, hjt, _, _
  | .unreach .., _, _, _, _, _, _, hjt, _, _ => hjt.elim
  | .oset .., _, _, _, _, _, hpre, _, _, _
  | .setTag .., _, _, _, _, _, hpre, _, _, _
  | .inc .., _, _, _, _, _, hpre, _, _, _
  | .dec .., _, _, _, _, _, hpre, _, _, _
  | .del .., _, _, _, _, _, hpre, _, _, _
  | .fun .., _, _, _, _, _, hpre, _, _, _ => hpre.elim

theorem Alts.RcPre.jumpsTo_liveIn
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    : ∀ {alts : List (Alt .impure)} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop}
        {d : FVarId} {i : KInfo} {j x : FVarId},
      Alts.RcPre S R retTy rl? JK K E d i alts → Alts.JumpsTo alts j → JK.live j x → K x ≠ none
        → Alts.LiveIn JK.live alts x
  | [], _, _, _, _, _, _, _, _, hjt, _, _ => hjt.elim
  | .ctorAlt _ _ _ :: _, _, _, _, _, _, _, _, hpre, hjt, hjl, hK =>
    hjt.imp
      (fun h => Code.RcPre.jumpsTo_liveIn hpre.1 h hjl (fun hn => hK (KCtx.refine_none.1 hn)))
      (fun h => Alts.RcPre.jumpsTo_liveIn hpre.2 h hjl hK)
  | .default _ :: _, _, _, _, _, _, _, _, hpre, hjt, hjl, hK =>
    hjt.imp
      (fun h => Code.RcPre.jumpsTo_liveIn hpre.1 h hjl hK)
      (fun h => Alts.RcPre.jumpsTo_liveIn hpre.2 h hjl hK)
  | .alt .. :: _, _, _, _, _, _, _, _, hpre, _, _, _ => hpre.elim

end

/--
An object variable `x` that enters `s'` during `Code.ED c s c' s'` (not already in `s`, not a
binder or free join point of `c`) is live in `c'`, because scalar stores (`sset`/`uset`) cannot
store an object variable and every kept join point in `c'` is jumped to.
-/
theorem Code.ED.used_liveIn
    {S : Sigs} {R'' : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (hed : Code.ED c s c' s')
    : ∀ {JK'' : JPreCtx} {K'' : KCtx} {E'' : FVarId → Prop} {x : FVarId} {ix : KInfo},
      Code.NoRC c → Code.RcPre S R'' retTy rl? JK'' K'' E'' c'
        → K'' x = some ix → IsObjTy ix.ty
        → ¬ Code.jfv c x → x ∉ Code.binders c
        → s x = false → s' x = true
        → Code.LiveIn JK''.live c' x := by
  induction hed using
    Code.ED.rec
      (motive_2 := fun alts s alts' s' _ =>
        ∀ {JK'' : JPreCtx} {K'' : KCtx} {E'' : FVarId → Prop} {d : FVarId} {i : KInfo}
            {x : FVarId} {ix : KInfo},
          Alts.NoRC alts → Alts.RcPre S R'' retTy rl? JK'' K'' E'' d i alts'
            → K'' x = some ix → IsObjTy ix.ty
            → ¬ Alts.jfv alts x → x ∉ Alts.binders alts
            → s x = false → s' x = true
            → Alts.LiveIn JK''.live alts' x) with
  | @letKeep z _ _ v k _ k' s' _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    have hne : x ≠ z := fun he => hbin (he ▸ List.mem_cons_self)
    rcases collectLetValue_cases s' v hs' with hs' | hfv
    · exact .inr ⟨hne, ih hrc.2 hpre.2.2.2.2
        (by rw [KCtx.bind_ne _ _ _ _ _ hne]; exact hKx) hobj hjfv
        (fun hm => hbin (List.mem_cons_of_mem _ hm)) hs hs'⟩
    · exact .inl hfv
  | letDrop _ _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    exact ih hrc.2 hpre hKx hobj hjfv (fun hm => hbin (List.mem_cons_of_mem _ hm)) hs hs'
  | @jpKeep j _ ps _ b k _ k' s' b' s'' _ _ _ ihk ihb =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs''
    obtain ⟨-, hps, -, hjt, hpb, hpk⟩ := hpre
    have hne : x ≠ j := fun he => hbin (by simp [Code.binders, he])
    have hxps : x ∉ ps.toList.map (·.fvarId) := fun hm => hbin (by simp [Code.binders, hm])
    have hjb : ¬ Code.jfv b x := fun h => hjfv (.inl h)
    have hjk : ¬ Code.jfv k x := fun h => hjfv (.inr ⟨hne, h⟩)
    have hbb : x ∉ Code.binders b := fun hm => hbin (by simp [Code.binders, hm])
    have hbk : x ∉ Code.binders k := fun hm => hbin (by simp [Code.binders, hm])
    have hres : Code.LiveIn
        (JK''.set j ⟨ps, fun y => Code.LiveIn JK''.live b' y ∧ y ∉ ps.toList.map (·.fvarId)⟩).live k' x := by
      cases hs' : s' x with
      | true =>
        exact ihk hrc.2.2 hpk hKx hobj hjk hbk hs hs'
      | false =>
        have hlb : Code.LiveIn JK''.live b' x :=
          ihb hrc.2.1 hpb (by rw [KCtx.bindParams_not_mem hxps]; exact hKx) hobj hjb hbb hs' hs''
        exact Code.RcPre.jumpsTo_liveIn hpk hjt (by rw [JPreCtx.live_set]; simp [hlb, hxps])
          (by rw [hKx]; simp)
    exact Code.LiveIn.mono (fun j'' y h => by rw [JPreCtx.live_set] at h; exact h) k' x hres
  | @jpDrop j _ ps _ b k _ _ _ _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    have hne : x ≠ j := fun he => hbin (by simp [Code.binders, he])
    exact ih hrc.2.2 hpre hKx hobj (fun h => hjfv (.inr ⟨hne, h⟩))
      (fun hm => hbin (by simp [Code.binders, hm])) hs hs'
  | @cases tn rt d alts _ alts' s' _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    obtain ⟨-, i, -, -, -, ha, -⟩ := hpre
    simp only [Used.insert, Bool.or_eq_true, beq_iff_eq] at hs'
    rcases hs' with rfl | hs'
    · exact .inl rfl
    · exact .inr (ih hrc.2 ha hKx hobj hjfv hbin hs hs')
  | @letValues ps f as k _ _ k' s' _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    have hxps : x ∉ ps.toList.map (·.fvarId) := fun hm => hbin (by simp [Code.binders, hm])
    rcases (collectArgs_iff _ _ _).1 hs' with hs' | hfv
    · exact .inr ⟨hxps, ih hrc.2 hpre.2.2.2.2.2.2
        (by rw [KCtx.bindParams_not_mem hxps]; exact hKx) hobj hjfv
        (fun hm => hbin (by simp [Code.binders, hm])) hs hs'⟩
    · exact .inl hfv
  | @returnValues as _ s =>
    intro _ _ _ x _ _ _ _ _ _ _ hs hs'
    rcases (collectArgs_iff _ _ _).1 hs' with h | h
    · rw [hs] at h; cases h
    · exact h
  | @ret y s =>
    intro _ _ _ x _ _ _ _ _ _ _ hs hs'
    simp only [Used.insert, hs, Bool.or_false, beq_iff_eq] at hs'
    exact hs'
  | @jmp j as s =>
    intro _ _ _ x _ _ _ _ _ hjfv _ hs hs'
    rcases (collectArgs_iff _ _ _).1 hs' with h | h
    · simp only [Used.insert, hs, Bool.or_false, beq_iff_eq] at h
      exact absurd h hjfv
    · exact .inr h
  | unreach =>
    intro _ _ _ _ _ _ _ _ _ _ _ hs hs'
    rw [hs] at hs'; cases hs'
  | @ssetKeep z _ _ y ty _ _ _ _ s' _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    obtain ⟨-, -, ⟨iy, hiy, -, hty⟩, hob, -, hk⟩ := hpre
    simp only [Used.insert, Bool.or_eq_true, beq_iff_eq] at hs'
    rcases hs' with rfl | hs'
    · rw [hKx] at hiy; cases hiy; exact absurd (hty ▸ hobj) hob
    · exact .inr (ih hrc.2 hk hKx hobj hjfv hbin hs hs')
  | @usetKeep z _ y _ _ _ _ s' _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    obtain ⟨-, -, ⟨iy, hiy, -, hty⟩, -, hk⟩ := hpre
    simp only [Used.insert, Bool.or_eq_true, beq_iff_eq] at hs'
    rcases hs' with rfl | hs'
    · rw [hKx] at hiy; cases hiy; exact absurd hobj (not_isObjTy_of_scalar hty)
    · exact .inr (ih hrc.2 hk hKx hobj hjfv hbin hs hs')
  | ssetDrop _ _ ih | usetDrop _ _ ih =>
    intro JK'' K'' E'' x ix hrc hpre hKx hobj hjfv hbin hs hs'
    exact ih hrc.2 hpre hKx hobj hjfv hbin hs hs'
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    intro _ _ _ _ _ hrc; exact nomatch hrc.root
  | nil =>
    rename_i hs hs'
    rw [hs] at hs'; cases hs'
  | @ctor info k _ as _ k' s₁ as' s₂ _ _ ihk iha =>
    rename_i JK'' K'' E'' d i x ix hrc hpre hKx hobj hjfv hbin hs hs₂
    cases hs₁ : s₁ x with
    | true =>
      have ⟨ix', hix', hty'⟩ : ∃ ix', K''.refine d info x = some ix' ∧ ix'.ty = ix.ty := by
        unfold KCtx.refine
        cases hd : K'' d with
        | none => exact ⟨ix, hKx, rfl⟩
        | some id₀ =>
          dsimp only
          cases id₀.kind with
          | nonref => exact ⟨ix, hKx, rfl⟩
          | _ =>
            by_cases he : x = d
            · subst he; rw [hd] at hKx; cases hKx
              simp only [KCtx.set, ↓ reduceIte]; exact ⟨_, rfl, rfl⟩
            · exact ⟨ix, by simp [KCtx.set, he, hKx], rfl⟩
      exact .inl (ihk hrc.1 hpre.1 hix' (hty' ▸ hobj)
        (fun h => hjfv (.inl h)) (fun hm => hbin (List.mem_append_left _ hm)) hs hs₁)
    | false =>
      exact .inr (iha hrc.2 hpre.2 hKx hobj
        (fun h => hjfv (.inr h)) (fun hm => hbin (List.mem_append_right _ hm)) hs₁ hs₂)
  | @default k as _ k' s₁ as' s₂ _ _ ihk iha =>
    rename_i JK'' K'' E'' d i x ix hrc hpre hKx hobj hjfv hbin hs hs₂
    cases hs₁ : s₁ x with
    | true =>
      exact .inl (ihk hrc.1 hpre.1 hKx hobj
        (fun h => hjfv (.inl h)) (fun hm => hbin (List.mem_append_left _ hm)) hs hs₁)
    | false =>
      exact .inr (iha hrc.2 hpre.2 hKx hobj
        (fun h => hjfv (.inr h)) (fun hm => hbin (List.mem_append_right _ hm)) hs₁ hs₂)

/-- `elimDead` turns code satisfying `Code.RcPreW` into code satisfying `Code.RcPre`. -/
theorem Code.ED.rcPre
    (hRR : ∀ x, R'' x → R x)
    {c : Code .impure} {s : Used} {c' : Code .impure} {s' : Used} (hed : Code.ED c s c' s')
    : ∀ {JK JK'' : JPreCtx} {K K'' : KCtx} {E E'' : FVarId → Prop},
      Code.RcPreW S R retTy rl? JK K E c → Code.Hygienic c → Code.KindsSep c
        → (∀ x, s x = true → x ∉ Code.binders c) → (∀ y, Code.ResetTarget c' y → R'' y)
        → KCtx.ObjTy K'' → (∀ z, E z → s z = false ∧ ¬ Code.jfv c z ∧ z ∉ Code.binders c)
        → ElimDeadInv R'' JK JK'' K K'' E E'' s' (Code.binders c)
        → Code.RcPre S R'' retTy rl? JK'' K'' E'' c' := by
  induction hed using
    Code.ED.rec
      (motive_2 := fun alts s alts' s' _ =>
        ∀ {JK JK'' : JPreCtx} {K K'' : KCtx} {E'' : FVarId → Prop} {d : FVarId} {i i'' : KInfo}
            {tn : Name} {rt : Expr} {d₀ : FVarId},
          Alts.RcPreW S R retTy rl? JK K (fun _ => False) d i alts
            → Code.Hygienic (.cases ⟨tn, rt, d₀, ⟨alts⟩⟩)
            → Alts.KindsSep alts → (∀ x, s x = true → x ∉ Alts.binders alts)
            → (∀ y, Alts.ResetTarget alts' y → R'' y) → KCtx.ObjTy K''
            → K d = some i → K'' d = some i''
            → InfoRel R'' d i i''
            → ElimDeadInv R'' JK JK'' K K'' (fun _ => False) E'' s' (Alts.binders alts)
            → Alts.RcPre S R'' retTy rl? JK'' K'' E'' d i'' alts') with
  | @letKeep x _ _ v k _ k' s' hk _ ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj hEinfo inv
    obtain ⟨hK, hv, hres, hreu, hkw⟩ := h
    have hyk := hyg.let_cont
    have hag : ∀ y, LetValue.fv v y → Agree R'' K K'' y := fun y hy =>
      inv.agree (collectLetValue_fv _ hy)
    have hjl : ∀ j y, JK''.live j y → y ∉ Code.binders k := fun j y h hm =>
      inv.jhyg j y h (List.mem_cons_of_mem _ hm)
    have hlive : ∀ y, Code.LiveIn JK''.live k' y → Code.LiveIn JK.live k y := fun y hl =>
      hk.liveIn hyk (Code.RcPreW.noRC hkw) hjl (fun j y h => inv.jlive h) y hl
    refine ⟨
      ?_,
      LetValue.RcPre.transfer hv hag (fun n y hh he => hrt y (.inl ⟨n, hh, he⟩)),
      fun n y hh he hl => hres n y hh he (hlive y hl),
      fun w info u as hh he hl => hreu w info u as hh he (hlive w hl),
      ?_
    ⟩
    · cases h'' : K'' x with
      | none => rfl
      | some i'' =>
        obtain ⟨i, hi, -⟩ := inv.kdom x i'' h''
        rw [hK] at hi
        cases hi
    · refine ih hkw hyk ks.2
        (fun z hz hm => hs z hz (List.mem_cons_of_mem _ hm))
        (fun y hy => hrt y (.inr hy))
        (hKobj.bind _ _ _ _ _)
        (fun z hz => by
          rcases hz with ⟨-, hE, -⟩ | ⟨rfl, -⟩
          · obtain ⟨h1, h2, h3⟩ := hEinfo z hE
            exact ⟨h1, h2, fun hm => h3 (List.mem_cons_of_mem _ hm)⟩
          · exact ⟨Bool.eq_false_iff.2 fun hsz => hs z hsz List.mem_cons_self,
              ks.1, (List.nodup_cons.1 hyg.1).1⟩)
        ?_
      refine
        ((inv.bind hK (unowned_transfer hRR hag) (fun hx _ hu => unowned_transfer_rev hx hu)).mono
          (fun z hz => collectLetValue_mono _ _ hz)
          (fun z hz => List.mem_cons_of_mem _ hz)).withE ?_
      rintro z (⟨hc', hE, hf⟩ | ⟨rfl, ha⟩) hO
      · exact .inl ⟨hc', inv.excl z hE (collectLetValue_mono _ _ hO), hf⟩
      · exact .inr ⟨rfl, ha⟩
  | letDrop _ hO _ ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj hEinfo inv
    obtain ⟨hK, -, -, -, hkw⟩ := h
    refine ih hkw hyg.let_cont ks.2 (fun z hz hm => hs z hz (List.mem_cons_of_mem _ hm)) hrt hKobj
      (fun z hz => by
        rcases hz with ⟨-, hE, -⟩ | ⟨rfl, -⟩
        · obtain ⟨h1, h2, h3⟩ := hEinfo z hE
          exact ⟨h1, h2, fun hm => h3 (List.mem_cons_of_mem _ hm)⟩
        · exact ⟨Bool.eq_false_iff.2 fun hsz => hs z hsz List.mem_cons_self,
            ks.1, (List.nodup_cons.1 hyg.1).1⟩)
      ?_
    refine ((inv.bindMid hK hO).mono (fun _ => id) (fun z hz => List.mem_cons_of_mem _ hz)).withE ?_
    rintro z (⟨-, hE, -⟩ | ⟨rfl, -⟩) h'
    · exact inv.excl z hE h'
    · rw [hO] at h'; cases h'
  | @jpKeep j n ps t b k _ k' s' b' _ hk hjr hbd ihk ihb =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj _ inv
    obtain ⟨hj, hps, hnd, -, hbw, hkw⟩ := h
    have uk := hk.used
    have hyb := hyg.jp_value
    have hyk := hyg.jp_cont
    obtain ⟨-, ksk1, ksb, ksk⟩ := ks
    have hnd' : ((j :: ps.toList.map (·.fvarId)) ++ Code.binders b ++ Code.binders k).Nodup := hyg.1
    rw [List.nodup_append, List.nodup_append] at hnd'
    obtain ⟨⟨-, -, hd1⟩, -, hd2⟩ := hnd'
    have hbin
        : ∀ y, y ∈ Code.binders b → y ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := fun y hy => by
      simp [Code.binders, hy]
    have hkin
        : ∀ y, y ∈ Code.binders k → y ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := fun y hy => by
      simp [Code.binders, hy]
    have hjin : j ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := by simp [Code.binders]
    have hsb : ∀ z, s' z = true → z ∉ Code.binders b := fun z hz hm => by
      rcases uk z hz with h | h | h | h
      · exact hs z h (hbin z hm)
      · exact hyg.2 z (.inl (.inr (hk.fv z h))) (hbin z hm)
      · by_cases he : z = j
        · subst he; exact hd1 z List.mem_cons_self z hm rfl
        · exact hyg.2 z (.inr (.inr ⟨he, hk.jfv z h⟩)) (hbin z hm)
      · exact hd2 z (List.mem_append_right _ hm) z h rfl
    have hjump : Code.JumpsTo k' j := by
      rcases uk j hjr with h | h | h | h
      · exact absurd hjin (hs j h)
      · exact absurd (hk.fv j h) ksk1
      · exact Code.jfv_jumpsTo h
      · exact absurd rfl (hd2 j (List.mem_append_left _ List.mem_cons_self) j h)
    have hjlb : ∀ j' y, JK''.live j' y → y ∉ Code.binders b := fun j' y h hm =>
      inv.jhyg j' y h (hbin y hm)
    refine ⟨?_, fun p hp => ?_, hnd, hjump, ?_, ?_⟩
    · cases h'' : JK'' j with
      | none => rfl
      | some jp'' =>
        obtain ⟨jp, hjp, -⟩ := inv.jdom j jp'' h''
        rw [hj] at hjp
        cases hjp
    · cases h'' : K'' p.fvarId with
      | none => rfl
      | some i'' =>
        obtain ⟨i, hi, -⟩ := inv.kdom _ i'' h''
        rw [hps p hp] at hi
        cases hi
    · refine ihb hbw hyb ksb hsb (fun y hy => hrt y (.inl hy)) (hKobj.bindParams _)
        (fun _ h => h.elim) ?_
      exact ((inv.bindParams hps hnd).mono (fun _ => id) hbin).withE (fun _ h => h.elim)
    · refine ihk hkw hyk ksk (fun z hz hm => hs z hz (hkin z hm)) (fun y hy => hrt y (.inr hy))
        hKobj (fun _ h => h.elim) ?_
      exact {
        kdom := inv.kdom
        kout := fun z i hz h => inv.kout z i hz (hbd.mono z h)
        jdom := fun j' jp'' h => by
          by_cases he : j' = j
          · subst he
            simp only [JPreCtx.set, ↓ reduceIte, Option.some.injEq] at h ⊢
            subst h
            refine ⟨_, rfl, rfl, fun y hy => ⟨?_, hy.2⟩⟩
            exact hbd.liveIn hyb (Code.RcPreW.noRC hbw) hjlb (fun j y h => inv.jlive h) y hy.1
          · simp only [JPreCtx.set, he, ↓ reduceIte] at h ⊢
            exact inv.jdom j' jp'' h
        jout := fun j' jp h hO => by
          by_cases he : j' = j
          · subst he; simp [JPreCtx.set]
          · simp only [JPreCtx.set, he, ↓ reduceIte] at h ⊢
            exact inv.jout j' jp h (hbd.mono j' hO)
        jhyg := fun j' y h hm => by
          rw [JPreCtx.live_set] at h
          by_cases he : j' = j
          · simp only [he, ↓ reduceIte] at h
            rcases Code.LiveIn.fv_or _ _ h.1 with h₁ | ⟨j'', -, h₁⟩
            · exact hyg.2 y (.inl (.inl ⟨h.2, hbd.fv y h₁⟩)) (hkin y hm)
            · exact inv.jhyg j'' y h₁ (hkin y hm)
          · simp only [he, ↓ reduceIte] at h
            exact inv.jhyg j' y h (hkin y hm)
        excl := fun _ h => h.elim
      }
  | @jpDrop j n ps t b k _ _ _ _ hjr ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj _ inv
    obtain ⟨hj, -, -, -, -, hkw⟩ := h
    have hkin
        : ∀ y, y ∈ Code.binders k → y ∈ Code.binders (.jp ⟨j, n, ps, t, b⟩ k) := fun y hy => by
      simp [Code.binders, hy]
    refine ih hkw hyg.jp_cont ks.2.2.2 (fun z hz hm => hs z hz (hkin z hm)) hrt hKobj
      (fun _ h => h.elim) ?_
    exact {
      kdom := inv.kdom
      kout := inv.kout
      jdom := fun j' jp'' h => by
        obtain ⟨jp, hjp, hrest⟩ := inv.jdom j' jp'' h
        have he : j' ≠ j := fun he => by subst he; rw [hj] at hjp; cases hjp
        simp only [JPreCtx.set, he, ↓ reduceIte]
        exact ⟨jp, hjp, hrest⟩
      jout := fun j' jp h hO => by
        by_cases he : j' = j
        · subst he; simp [hO] at hjr
        · simp only [JPreCtx.set, he, ↓ reduceIte] at h
          exact inv.jout j' jp h hO
      jhyg := fun j' y h hm => inv.jhyg j' y h (hkin y hm)
      excl := fun _ h => h.elim
    }
  | cases ha ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj _ inv
    obtain ⟨hne, i, hi, hk, hig, hal, hob⟩ := h
    obtain ⟨i'', hi'', hr⟩ := (inv.agree (by simp [Used.insert])).1 i hi
    refine ⟨fun he => hne (by subst he; cases ha; rfl), i'', hi'', hr.1 ▸ hk, hr.2.1 ▸ hig, ?_,
      fun info hm hri => hr.2.1 ▸ hob info (ha.infos ▸ hm) hri⟩
    exact ih hal hyg ks hs hrt hKobj hi hi'' hr
      ((inv.mono (fun z hz => by simp [Used.insert, hz]) (fun _ => id)).withE (fun _ h => h.elim))
  | @letValues ps f as k _ _ k' s' hk ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj _ inv
    obtain ⟨hps, hnd, hrl, hbd, hne, ⟨fps, hfps, hsz, hfit, hlive⟩, hkw⟩ := h
    have hag : ∀ y, Arg.fvar y ∈ as.toList → Agree R'' K K'' y := fun y hy =>
      inv.agree ((collectArgs_iff _ _ _).2 (.inr (Array.mem_toList_iff.1 hy)))
    have hkin : ∀ y, y ∈ Code.binders k → y ∈ Code.binders (.letValues ps f as k rfl) :=
      fun y hy => by simp [Code.binders, hy]
    have hnd' := List.nodup_append.1 hyg.1
    have hyk : Code.Hygienic k := ⟨
      hnd'.2.1,
      fun y hy hm => by
        rcases hy with hy | hy
        · by_cases hmem : y ∈ ps.toList.map (·.fvarId)
          · exact hnd'.2.2 y hmem y hm rfl
          · exact hyg.2 y (.inl (.inr ⟨hmem, hy⟩)) (hkin y hm)
        · exact hyg.2 y (.inr hy) (hkin y hm)
    ⟩
    refine ⟨fun p hp => ⟨?_, (hps p hp).2⟩, hnd, hrl, hbd, hne,
      ⟨fps, hfps, hsz,
        argsFit_transfer hfit fun y hy i hi => ⟨i, (hag y hy).toRc.trans hi, rfl⟩,
        fun a ha => argLive_transfer (fun y hy => hag y (hy ▸ ha)) (hlive a ha)⟩, ?_⟩
    · cases h'' : K'' p.fvarId with
      | none => rfl
      | some i'' =>
        obtain ⟨i, hi, -⟩ := inv.kdom _ i'' h''
        rw [(hps p hp).1] at hi
        cases hi
    · refine ih hkw hyk ks.2 (fun z hz hm => hs z hz (hkin z hm)) hrt (hKobj.bindParams _)
        (fun _ h => h.elim) ?_
      exact ((inv.bindParams (fun p hp => (hps p hp).1) hnd).mono
        (fun z hz => (collectArgs_iff _ _ _).2 (.inl hz)) hkin).withE (fun _ h => h.elim)
  | @returnValues as _ s =>
    intro JK JK'' K K'' E E'' h _ _ _ _ _ _ inv
    obtain ⟨rl, objs, t, hrl, hpos, has, hlen, hobjs, it, hit, hkt, htyt⟩ := h
    have hag : ∀ y, Arg.fvar y ∈ as.toList → Agree R'' K K'' y := fun y hy =>
      inv.agree ((collectArgs_iff _ _ _).2 (.inr (Array.mem_toList_iff.1 hy)))
    obtain ⟨it'', hit'', hr⟩ := (hag t (by rw [has]; simp)).1 it hit
    exact ⟨rl, objs, t, hrl, hpos, has, hlen,
      fun a ha => argObjLive_transfer
        (fun y hy => hag y (by rw [has, ← hy]; exact List.mem_append_left _ ha)) (hobjs a ha),
      it'', hit'', hr.1 ▸ hkt, hr.2.1 ▸ htyt⟩
  | ret =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt _ _ inv
    obtain ⟨i, hi, hk, ho, hig⟩ := h
    obtain ⟨i'', hi'', hr⟩ := (inv.agree (by simp [Used.insert])).1 i hi
    exact ⟨i'', hi'', hr.1 ▸ hk, hr.2.1 ▸ ho, hr.2.1 ▸ hig⟩
  | @jmp j as =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt _ _ inv
    obtain ⟨jp, hjp, hsz, hfit, hlive, hbu⟩ := h
    have hag : ∀ y, Arg.fvar y ∈ as.toList → Agree R'' K K'' y := fun y hy =>
      inv.agree ((collectArgs_iff _ _ _).2 (.inr (Array.mem_toList_iff.1 hy)))
    cases hj'' : JK'' j with
    | none =>
      exact absurd hj''
        (inv.jout j jp hjp ((collectArgs_iff _ _ _).2 (.inl (by simp [Used.insert]))))
    | some jp'' =>
      obtain ⟨jp₀, hjp₀, hpar, -⟩ := inv.jdom j jp'' hj''
      rw [hjp] at hjp₀
      cases hjp₀
      refine ⟨
        jp'',
        hj'',
        by rw [hpar]; exact hsz,
        by
          rw [hpar]
          exact argsFit_transfer hfit fun y hy i hi => ⟨i, (hag y hy).toRc.trans hi, rfl⟩,
        fun a ha => argLive_transfer (fun y hy => hag y (hy ▸ ha)) (hlive a ha),
        ?_
      ⟩
      rw [hpar]
      exact borrowArgsUnowned_transfer hag hbu
  | unreach =>
    exact fun _ _ _ _ _ _ _ _ => trivial
  | @ssetKeep x _ _ y _ _ _ _ _ s' hed_k hc ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj hEinfo inv
    have hOx : s'.insert y x = true := by simp [Used.insert, hc]
    have hOy : s'.insert y y = true := by simp [Used.insert]
    obtain ⟨hE, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, hty⟩, hob, -, hk⟩ := h
    obtain ⟨ix'', hix'', hrx⟩ := (inv.agree hOx).1 ix hix
    obtain ⟨iy'', hiy'', hry⟩ := (inv.agree hOy).1 iy hiy
    have hsub := ih hk (hyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ h => h)) ks hs hrt
      hKobj hEinfo (inv.mono (fun z hz => by simp [Used.insert, hz]) (fun _ => id))
    obtain ⟨hsx, hjx, hbx⟩ := hEinfo x hE
    have hlive := Code.ED.used_liveIn hed_k (Code.RcPreW.noRC hk) hsub hix''
      (hKobj x ix'' hix'' (hrx.1 ▸ hkx)) hjx hbx hsx hc
    exact ⟨inv.excl x hE hOx, ⟨ix'', hix'', hrx.1 ▸ hkx⟩,
      ⟨iy'', hiy'', hry.1 ▸ hky, hry.2.1 ▸ hty⟩, hob, hlive, hsub⟩
  | @usetKeep x _ y _ _ _ _ s' hed_k hc ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj hEinfo inv
    have hOx : s'.insert y x = true := by simp [Used.insert, hc]
    have hOy : s'.insert y y = true := by simp [Used.insert]
    obtain ⟨hE, ⟨ix, hix, hkx⟩, ⟨iy, hiy, hky, hty⟩, -, hk⟩ := h
    obtain ⟨ix'', hix'', hrx⟩ := (inv.agree hOx).1 ix hix
    obtain ⟨iy'', hiy'', hry⟩ := (inv.agree hOy).1 iy hiy
    have hsub := ih hk (hyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ h => h)) ks hs hrt
      hKobj hEinfo (inv.mono (fun z hz => by simp [Used.insert, hz]) (fun _ => id))
    obtain ⟨hsx, hjx, hbx⟩ := hEinfo x hE
    have hlive := Code.ED.used_liveIn hed_k (Code.RcPreW.noRC hk) hsub hix''
      (hKobj x ix'' hix'' (hrx.1 ▸ hkx)) hjx hbx hsx hc
    exact ⟨inv.excl x hE hOx, ⟨ix'', hix'', hrx.1 ▸ hkx⟩,
      ⟨iy'', hiy'', hry.1 ▸ hky, hry.2.1 ▸ hty⟩, hlive, hsub⟩
  | ssetDrop _ _ ih | usetDrop _ _ ih =>
    intro JK JK'' K K'' E E'' h hyg ks hs hrt hKobj hEinfo inv
    exact ih (by first | exact h.2.2.2.2.2 | exact h.2.2.2.2)
      (hyg.cont rfl (fun _ h => .inr (.inr h)) (fun _ h => h)) ks hs hrt hKobj hEinfo inv
  | osetKeep | osetDrop | setTag | inc | dec | del =>
    exact fun h => h.elim
  | nil =>
    trivial
  | @ctor info k hh as _ _ _ _ _ hk ha ihk iha | @default k as _ _ _ _ _ hk ha ihk iha =>
    rename_i JK JK'' K K'' E'' d i i'' tn rt d₀ h hyg ks hs hrt hKobj hi hi'' hr inv
    obtain ⟨hkw, haw⟩ := h
    have uk := hk.used
    have hnd := hyg.1
    simp only [Code.binders, Alts.binders, List.nodup_append] at hnd
    refine ⟨ihk hkw (Code.Hygienic.head_alt hyg) ks.1
        (fun z hz hm => hs z hz (List.mem_append_left _ hm)) (fun y hy => hrt y (.inl hy))
        (by first | exact hKobj.refine d info | exact hKobj) (fun _ h => h.elim) ?_,
      iha haw (Code.Hygienic.cases_tail hyg) ks.2
        (fun z hz hm => by
          rcases uk z hz with h | h | h | h
          · exact hs z h (List.mem_append_right _ hm)
          · exact hyg.2 z (.inl (.inr (.inl (hk.fv z h)))) (List.mem_append_right _ hm)
          · exact hyg.2 z (.inr (.inl (hk.jfv z h))) (List.mem_append_right _ hm)
          · exact hnd.2.2 z h z hm rfl)
        (fun y hy => hrt y (.inr hy)) hKobj hi hi'' hr
        (inv.mono (fun _ => id) fun _ => List.mem_append_right _)⟩
    first
    | exact (inv.refine hi hi'' hr info).mono ha.sub fun _ => List.mem_append_left _
    | exact inv.mono ha.sub fun _ => List.mem_append_left _

end Main

end Lean.Compiler.LCNF.ExplicitBoxingSpec
