module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The `let` case of the typing proof of `explicitRc`. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

section

variable
  {S : Sigs} {R : FVarId → Prop} {ctx ctx' : Context} {K : KCtx} {x : FVarId} {v : LetValue .impure}
  {ty : Expr}

abbrev letK (R : FVarId → Prop) (K : KCtx) (x : FVarId) (ty : Expr) (v : LetValue .impure) : KCtx :=
  K.bind x ty (LetValue.rcKind v) (LetValue.ctor? v) (LetValue.Unowned R K x v)

theorem rcKind_token {v : LetValue .impure} (h : LetValue.rcKind v = .token)
    : ∃ n y h, v = .reset n y h := by
  unfold LetValue.rcKind at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h
  · cases h

theorem KOk.bindLet (hK : KOk K) (hv : LetValue.RcPre S K ty v) : KOk (letK R K x ty v) where
  possRef z i hz hk := by
    by_cases hzx : z = x
    · grind [KCtx.bind_self]
    · rw [letK, KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.possRef z i hz hk
  token z i hz hk := by
    by_cases hzx : z = x
    · subst hzx
      rw [letK, KCtx.bind_self] at hz
      cases hz
      simp only at hk ⊢
      split at hk
      · obtain ⟨_, _, _, rfl⟩ := rcKind_token hk
        exact hv.1
      · cases hk
    · rw [letK, KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.token z i hz hk
  unowned z i hz hu := by
    by_cases hzx : z = x
    · subst hzx
      rw [letK, KCtx.bind_self] at hz
      cases hz
      simp only at hu ⊢
      split
      · rcases hu with ⟨f, h, rfl⟩ | ⟨-, ys, hys, -⟩
        · simp [LetValue.rcKind]
        · intro ht; obtain ⟨_, _, _, rfl⟩ := rcKind_token ht; cases hys
      · simp
    · rw [letK, KCtx.bind_ne _ _ _ _ _ hzx] at hz; exact hK.unowned z i hz hu

theorem parentsOf_empty_of_not_mem {D : DerivedValMap} {z : FVarId} (h : z ∉ D)
    : parentsOf D z = #[] := by
  apply Array.eq_empty_of_size_eq_zero
  refine Nat.eq_zero_of_not_pos fun hp => h (parentsOf_key (p := (parentsOf D z)[0]) ?_)
  exact Array.getElem_mem hp

theorem LetValue.fv_of_derivedArgs
    {v : LetValue .impure} {ys : List FVarId} {z : FVarId}
    (h : LetValue.derivedArgs? v = some ys) (hz : z ∈ ys)
    : LetValue.fv v z := by
  cases v with
  | oproj _ y _ =>
    simp only [LetValue.derivedArgs?, Option.some.injEq] at h; subst h; simpa [LetValue.fv] using hz
  | fap f as _ =>
    simp only [LetValue.derivedArgs?] at h
    show Arg.fvar z ∈ as
    obtain ⟨k, -, hk⟩ := mem_fapDerivedArgs.1 (by rw [h]; exact hz)
    exact Array.mem_of_getElem? hk
  | _ => simp [LetValue.derivedArgs?] at h

theorem EInv.letCtx
    (h : CtxInv R ctx K) (hE : EInv ctx K E) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v))
    : EInv ctx' (letK R K x ty v) (LetValue.nextExcl E x v) := by
  obtain ⟨h', hpar, hpar', hch, huc, -⟩ := hf
  rintro z (⟨-, hz, hfv⟩ | ⟨rfl, hv⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := hE z hz
    have hzx : z ≠ x := by rintro rfl; rw [hx] at h1; cases h1
    refine ⟨
      by rw [letK, KCtx.bind_ne _ _ _ _ _ hzx]; exact h1,
      fun hm => ?_,
      by rw [hpar' z hzx]; exact h3,
      ?_
    ⟩
    · grind
    · refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
      rcases hch z hzx y hy with hy' | rfl
      · rw [h4] at hy'; cases hy'
      · obtain ⟨hD, hp, -⟩ := h'.dm_child z y hy
        have := hpar hD
        have hp' : z ∈ K.refParents ((LetValue.derivedArgs? v).getD []) := by
          rw [← this]; exact Array.mem_toList_iff.2 hp
        cases hd : LetValue.derivedArgs? v with
        | none => rw [hd] at hp'; simp [KCtx.refParents] at hp'
        | some ys =>
          rw [hd] at hp'
          exact hfv (LetValue.fv_of_derivedArgs hd (List.mem_filter.1 hp').1)
  · have hd : LetValue.derivedArgs? v = none := by
      rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl
    refine ⟨by simp [letK, KCtx.bind_self], fun hm => ?_, ?_, ?_⟩
    · rcases (huc z).1 hm with hm | ⟨-, f, hf⟩
      · obtain ⟨i, hi, -⟩ := (h.uc z hm).2.2; rw [hx] at hi; cases hi
      · rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases hf
    · by_cases hm : z ∈ ctx'.derivedValMap
      · grind [KCtx.refParents, Array.toList_eq_nil_iff]
      · exact parentsOf_empty_of_not_mem hm
    · refine List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_
      obtain ⟨hD, hp, -⟩ := h'.dm_child z y hy
      by_cases hyz : y = z
      · grind [KCtx.refParents, Array.toList_eq_nil_iff]
      · rw [hpar' y hyz] at hp
        obtain ⟨i, hi, -⟩ := h.dm_parents y z (parentsOf_key hp) hp
        rw [hx] at hi
        cases hi

theorem JInv.letCtx
    {JK : JPreCtx} {J : RcJCtx} {jpp : FVarId → Array (Param .impure)} (hJ : JInv ctx K E JK J jpp)
    (hx : K x = none) (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v))
    : JInv ctx' (letK R K x ty v) (LetValue.nextExcl E x v) JK J jpp := by
  obtain ⟨-, -, hpar', -, huc, hjp, hmono⟩ := hf
  intro j
  have := hJ j
  split
  · rename_i hj; simp only [hj] at this; exact this
  · rename_i jp hj
    simp only [hj] at this
    obtain ⟨Kj, Lj, Dj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := this
    have hKjx : Kj x = none := by
      cases hk : Kj x with
      | none => rfl
      | some i => obtain ⟨i', hi', -⟩ := h6 x i hk; rw [hx] at hi'; cases hi'
    refine ⟨
      Kj,
      Lj,
      Dj,
      by rw [hjp]; exact h1,
      h2,
      h3,
      h4,
      h5,
      fun z i hz => ?_,
      h7,
      fun z hz => ?_,
      ?_,
      fun z hz => ?_,
      fun z hz hu => ?_
    ⟩
    · obtain ⟨i', hi', hrest⟩ := h6 z i hz
      have hzx : z ≠ x := by rintro rfl; rw [hKjx] at hz; cases hz
      exact ⟨i', by rw [letK, KCtx.bind_ne _ _ _ _ _ hzx]; exact hi', hrest⟩
    · have hzx : z ≠ x := by rintro rfl; rw [hKjx] at hz; cases hz
      rw [h8 z hz]
      simp only [paOf]
      rw [hpar' z hzx]
    · rintro z (⟨-, hz, -⟩ | ⟨rfl, -⟩)
      · exact h9 z hz
      · exact hKjx
    · grind
    · grind

theorem erase_vars (L : LiveVars) (x z : FVarId)
    : (L.erase x).vars.contains z = true ↔ z ≠ x ∧ L.vars.contains z = true := by
  simp only [LiveVars.erase, Std.HashSet.contains_erase, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨Ne.symm a, b⟩, fun ⟨a, b⟩ => ⟨Ne.symm a, b⟩⟩

theorem erase_borrows (L : LiveVars) (x z : FVarId)
    : (L.erase x).borrows.contains z = true ↔ z ≠ x ∧ L.borrows.contains z = true := by
  simp only [LiveVars.erase, Std.HashSet.contains_erase, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨Ne.symm a, b⟩, fun ⟨a, b⟩ => ⟨Ne.symm a, b⟩⟩

theorem erase_mem (L : LiveVars) (x z : FVarId) : (L.erase x).Mem z ↔ z ≠ x ∧ L.Mem z := by
  grind [LiveVars.Mem, erase_vars, erase_borrows]

theorem CtxInv.key_of_parent
    (h : CtxInv R ctx K) {z p : FVarId} (hp : p ∈ parentsOf ctx.derivedValMap z)
    : ∃ i, K p = some i ∧ ¬ IsIgnoredTy i.ty ∧ i.kind ≠ .token :=
  h.dm_parents z p (parentsOf_key hp) hp

theorem LOk.letErase
    (h : CtxInv R ctx K) (h' : CtxInv R ctx' (letK R K x ty v)) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v))
    {L : LiveVars} (hL : LOk ctx' (letK R K x ty v) L)
    : LOk ctx K (L.erase x) := by
  obtain ⟨-, -, hpar', hch, huc, -⟩ := hf
  have hne : ∀ {z i}, K z = some i → z ≠ x := fun hz => ne_of_some hx hz
  have hK' : ∀ {z}, z ≠ x → letK R K x ty v z = K z := fun hzx => by
    rw [letK, KCtx.bind_ne _ _ _ _ _ hzx]
  refine ⟨
    fun z hz => ?_,
    fun z hb p hp => ?_,
    fun z hb => ?_,
    fun z hz => ?_,
    fun z i hz hu hp => ?_,
    fun z i hb hz => ?_
  ⟩
  · obtain ⟨hzx, hz⟩ := (erase_mem L x z).1 hz
    rw [← hK' hzx]
    exact hL.scope z hz
  · obtain ⟨hzx, hb⟩ := (erase_borrows L x z).1 hb
    obtain ⟨i, hi, -⟩ := h.key_of_parent hp
    refine (erase_mem L x p).2 ⟨hne hi, hL.closed z hb p ?_⟩
    rw [hpar' z hzx]
    exact hp
  · obtain ⟨hzx, hb⟩ := (erase_borrows L x z).1 hb
    rcases hL.borrowable z hb with hm | ⟨p, hp⟩
    · grind
    · by_cases hpx : p = x
      · subst hpx
        have h1 := (h'.dm_child p z hp).2.1
        rw [hpar' z hzx] at h1
        obtain ⟨i, hi, -⟩ := h.key_of_parent h1
        rw [hx] at hi
        cases hi
      · grind
  · obtain ⟨-, -, i, hi, -⟩ := h.uc z hz
    exact (erase_borrows L x z).2 ⟨hne hi, hL.uc z ((huc z).2 (.inl hz))⟩
  · exact (erase_borrows L x z).2 ⟨hne hz, hL.unowned z i (by rw [hK' (hne hz)]; exact hz) hu hp⟩
  · obtain ⟨hzx, hb⟩ := (erase_borrows L x z).1 hb
    exact hL.noToken z i hb (by rw [hK' hzx]; exact hz)

end

/-! ## Generic facts about canonical contexts -/

section

variable
  {K : KCtx} {X B X' B' : FVarId → Prop} {n n' : FVarId → Nat} {pa pa' : FVarId → List FVarId}

def DropCond
    (i : KInfo) (X B : Prop) (n : Nat) (pa : List FVarId) (X' B' : Prop) (n' : Nat)
    (pa' : List FVarId)
    : Prop :=
  (i.kind = .token → (0 < n ↔ 0 < n'))
    ∧ (i.kind = .obj
      → (B' → B ∧ n' = n ∧ pa' = pa) ∧ (B → ¬B' → n' = 0 → n = 0)
        ∧ (B → ¬B' → 0 < n' → n' = n ∧ ¬X') ∧ (¬B → ¬B' → n' = n ∧ (0 < n → X' → X)))

theorem DropCond.of_eq
    {i : KInfo} {X B X' : Prop} {n : Nat} {pa : List FVarId} (hX : ¬B → 0 < n → X' → X)
    : DropCond i X B n pa X' B n pa := ⟨
  fun _ => Iff.rfl,
  fun _ => ⟨
    fun h => ⟨h, rfl, rfl⟩,
    fun h h' => absurd h h',
    fun h h' => absurd h h',
    fun hB _ => ⟨rfl, hX hB⟩
  ⟩
⟩

theorem let_bind_drops
    {x : FVarId} (hx : K x = none)
    {ty : Expr} {m : Mode} {kind : RcKind} {c : Option CtorInfo} {u : Prop} {Xx Bx : Prop}
    {nx : Nat} {pax : List FVarId} (hm : ty.isPossibleRef = true → ModeMatch m kind Xx Bx nx pax)
    (hxd
      : ∀ i, K.bind x ty kind c u x = some i → DropCond i Xx Bx nx pax (X' x) (B' x) (n' x) (pa' x))
    (hoff : ∀ z i, K z = some i → DropCond i (X z) (B z) (n z) (pa z) (X' z) (B' z) (n' z) (pa' z))
    : ((ctxOf K X B n pa).bind x ty m c).DropsTo (ctxOf (K.bind x ty kind c u) X' B' n' pa') := by
  rw [ctxOf_bind (X' := upd X x Xx) (B' := upd B x Bx) (n' := upd n x nx) (pa' := upd pa x pax)
    (u := u) hx (by simpa [upd] using hm) (fun z hz => by simp [upd_ne _ _ hz])]
  refine ctxOf_dropsTo fun z i hz => ?_
  by_cases hzx : z = x
  · subst hzx
    have := hxd i hz
    simp only [upd, ite_true]
    exact this
  · rw [KCtx.bind_ne _ _ _ _ _ hzx] at hz
    have := hoff z i hz
    simp only [upd_ne _ _ hzx]
    exact this

theorem RcCtx.DropsTo.bind_ctor
    {Γ Γ' : RcCtx} {x : FVarId} {ty : Expr} {m : Mode} (h : (Γ.bind x ty m none).DropsTo Γ')
    (c : Option CtorInfo)
    : (Γ.bind x ty m c).DropsTo Γ' := by
  intro z
  have hz := h z
  by_cases hzx : z = x
  · subst hzx
    simp only [RcCtx.bind, RcCtx.set, ite_true] at hz ⊢
    cases hz' : Γ' z with
    | none => rw [hz'] at hz; exact hz
    | some i' =>
      rw [hz'] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      refine ⟨h1, .inl ?_, h3⟩
      rcases h2 with h2 | h2 <;> exact h2
  · simp only [RcCtx.bind, RcCtx.set, hzx, ite_false] at hz ⊢
    exact hz

theorem ctxOf_live
    {y : FVarId} {i : KInfo}
    (hy : K y = some i) (hnt : i.kind ≠ .token) (hobj : i.kind = .obj → B y ∨ 0 < n y)
    : ∃ j,
      ctxOf K X B n pa y = some j ∧ j.IsLive ∧ j.ty = i.ty ∧ j.ctor? = i.ctor?
        ∧ (i.kind = .obj → ∃ c e b, j.mode = .obj c e b)
        ∧ (i.kind = .persistent → j.mode = .persistent)
        ∧ (i.kind = .nonref → j.mode = .nonref) := by
  cases hk : i.kind with
  | token => exact absurd hk hnt
  | nonref => exact ⟨_, ctxOf_nonref hy hk, trivial, rfl, rfl, by simp, by simp, fun _ => rfl⟩
  | persistent =>
    exact ⟨_, ctxOf_persistent hy hk, trivial, rfl, rfl, by simp, fun _ => rfl, by simp⟩
  | obj =>
    by_cases hB : B y
    · exact
        ⟨_, ctxOf_borrowed hy hk hB, trivial, rfl, rfl, fun _ => ⟨_, _, _, rfl⟩, by simp, by simp⟩
    · have hn := (hobj hk).resolve_left hB
      exact
        ⟨_, ctxOf_owned hy hk hB hn, trivial, rfl, rfl, fun _ => ⟨_, _, _, rfl⟩, by simp, by simp⟩

theorem ctxOf_wf
    (h : ∀ z i,
      K z = some i → i.kind = .obj → B z
        → ∀ p ∈ pa z, ∃ ip,
          K p = some ip ∧ ip.kind ≠ .token ∧ (ip.kind = .obj → B p ∨ 0 < n p) ∧ ¬ IsIgnoredTy ip.ty)
    : (ctxOf K X B n pa).WF := by
  intro z j m e ps hz hm p hp
  obtain ⟨i, hi, -, -⟩ := ctxOf_ty hz
  have : i.kind = .obj ∧ B z ∧ ps = pa z := by grind [IsIgnoredTy, ctxOf]
  obtain ⟨hk, hB, rfl⟩ := this
  obtain ⟨ip, hip, hnt, hobj, hig⟩ := h z i hi hk hB p hp
  obtain ⟨j', hj', hl, hty, -⟩ := ctxOf_live (X := X) (pa := pa) hip hnt hobj
  exact ⟨j', hj', hl, hty ▸ hig⟩

theorem canon_weaken_borrows
    {E : FVarId → Prop} {L : LiveVars} {D : DerivedValMap} {B₀ : FVarId → Prop}
    (hB : ∀ z, B₀ z → L.borrows.contains z = true)
    : (canon K E L D).DropsTo (ctxOf K E B₀ (ownCount L) (paOf D)) := by
  unfold canon
  refine ctxOf_dropsTo fun z i hz => ⟨
    fun _ => Iff.rfl,
    fun _ => ⟨
      fun h => ⟨hB z h, rfl, rfl⟩,
      fun _ _ _ => by simp_all [ownCount],
      fun h _ h' => by simp_all [ownCount],
      fun _ _ => ⟨rfl, fun _ h => h⟩
    ⟩
  ⟩

theorem allCnt_pos {y : FVarId} : ∀ {l : List (Arg .impure)}, 0 < allCnt l y ↔ Arg.fvar y ∈ l
  | [] => by simp [allCnt]
  | a :: l => by
    rw [allCnt, List.mem_cons, ← allCnt_pos]
    by_cases h : a = .fvar y
    · simp [h]; omega
    · grind

theorem isBorrowParamAux_true (y : FVarId) (args : Array (Arg .impure))
    : isBorrowParamAux y args (fun _ => true) = false := by
  grind [isBorrowParamAux]

end

/-! ## Consuming instructions -/

section

variable {ctx' : Context} {K : KCtx} {L Lk : LiveVars} {as : Array (Arg .impure)}

/--
How the live variables before an instruction that uses (and consumes) `as` relate to those after.
-/
structure UseFacts (K : KCtx) (L Lk : LiveVars) (as : Array (Arg .impure)) : Prop where
  vars
    : ∀ z i,
      K z = some i → i.kind = .obj
        → (L.vars.contains z = true ↔ Lk.vars.contains z = true ∨ Arg.fvar z ∈ as)
  new
    : ∀ z,
      L.borrows.contains z = true
        → Lk.borrows.contains z = true ∨ (Arg.fvar z ∉ as ∧ Lk.vars.contains z = false)
  mono : ∀ z i, K z = some i → Lk.borrows.contains z = true → L.borrows.contains z = true

theorem UseFacts.borrows_false
    (hu : UseFacts K L Lk as)
    {z : FVarId} (hb : ¬ Lk.borrows.contains z = true) (ha : Arg.fvar z ∈ as)
    : L.borrows.contains z = false := by
  cases h : L.borrows.contains z
  · rfl
  · exact (((hu.new z h).resolve_left hb).1 ha).elim

theorem ownCount_eq
    {L : LiveVars} {z : FVarId} (hv : L.vars.contains z = true) (hb : L.borrows.contains z = false)
    : ownCount L z = 1 := by
  simp [ownCount, hv, hb]

theorem ownCount_of_borrows {L : LiveVars} {z : FVarId} (hb : L.borrows.contains z = true)
    : ownCount L z = 0 := by
  simp [ownCount, hb]

theorem ownCount_of_not_vars {L : LiveVars} {z : FVarId} (hv : L.vars.contains z = false)
    : ownCount L z = 0 := by
  simp [ownCount, hv]

theorem UseFacts.count
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as)
    {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .obj)
    : ownCount L z + incAmt ctx' Lk as (fun _ => true) z - allCnt as.toList z = ownCount Lk z := by
  have hp : (ctx'.varMap.get! z).isPossibleRef = true := (hinfo z i hz).possRef.2 (by simp [hk])
  unfold incAmt
  rw [getNumConsumptions_all, isBorrowParamAux_true]
  by_cases hb : Lk.borrows.contains z = true
  · have hL := hu.mono z i hz hb
    rw [ownCount_of_borrows hL, ownCount_of_borrows hb]
    split
    · simp [hb]
    · rename_i ha
      have : ¬ 0 < allCnt as.toList z := fun h => ha ⟨hp, Array.mem_toList_iff.1 (allCnt_pos.1 h)⟩
      omega
  · have hb' : Lk.borrows.contains z = false := by simpa using hb
    by_cases ha : Arg.fvar z ∈ as
    · have hLv : L.vars.contains z = true := (hu.vars z i hz hk).2 (.inr ha)
      have hLb := hu.borrows_false hb ha
      have hc := allCnt_pos.2 (Array.mem_toList_iff.2 ha)
      rw [ownCount_eq hLv hLb, ite_eq_left ⟨hp, ha⟩]
      by_cases hv : Lk.vars.contains z = true
      · rw [ownCount_eq hv hb', ite_eq_left (.inl hv)]; omega
      · have hv' : Lk.vars.contains z = false := by simpa using hv
        rw [ownCount_of_not_vars hv', ite_eq_right (by simp [hv', hb', Bool.false_eq_true])]
        omega
    · have hc : allCnt as.toList z = 0 := by
        have := mt allCnt_pos.1 (fun h => ha (Array.mem_toList_iff.1 h)); omega
      rw [ite_eq_right (fun h => ha h.2), hc, Nat.add_zero, Nat.sub_zero]
      rcases Bool.eq_false_or_eq_true (L.borrows.contains z) with h | h
      · rcases hu.new z h with h' | ⟨-, h'⟩
        · exact absurd h' hb
        · rw [ownCount_of_borrows h, ownCount_of_not_vars h']
      · have hvv : L.vars.contains z = Lk.vars.contains z := by
          have := hu.vars z i hz hk
          simp only [ha, or_false] at this
          exact Bool.eq_iff_iff.2 this
        simp [ownCount, hvv, h, hb']

theorem UseFacts.le
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as)
    {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .obj)
    : allCnt as.toList z ≤ ownCount L z + incAmt ctx' Lk as (fun _ => true) z := by
  have hp : (ctx'.varMap.get! z).isPossibleRef = true := (hinfo z i hz).possRef.2 (by simp [hk])
  by_cases ha : Arg.fvar z ∈ as
  · unfold incAmt
    rw [getNumConsumptions_all, isBorrowParamAux_true, ite_eq_left ⟨hp, ha⟩]
    split
    · omega
    · rename_i hv
      simp only [Bool.false_eq_true, or_false, not_or] at hv
      have hLv : L.vars.contains z = true := (hu.vars z i hz hk).2 (.inr ha)
      have hLb := hu.borrows_false hv.2 ha
      rw [ownCount_eq hLv hLb]
      omega
  · have := mt allCnt_pos.1 (fun h => ha (Array.mem_toList_iff.1 h)); omega

theorem incAmt_of_not_mem
    {ctx : Context} {L : LiveVars} {as : Array (Arg .impure)} {pred : Nat → Bool} {z : FVarId}
    (h : Arg.fvar z ∉ as)
    : incAmt ctx L as pred z = 0 := by
  simp [incAmt, h]

theorem allCnt_of_not_mem {as : List (Arg .impure)} {z : FVarId} (h : Arg.fvar z ∉ as)
    : allCnt as z = 0 := by
  have := mt allCnt_pos.1 h; omega

theorem UseFacts.after
    {x : FVarId} {X₁ : FVarId → Prop} {pa pa' : FVarId → List FVarId}
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as) (hx : K x = none)
    (htok : ∀ z i, K z = some i → i.kind = .token → Arg.fvar z ∉ as ∧ ownCount L z = ownCount Lk z)
    (hpa : ∀ z i, K z = some i → pa z = pa' z)
    : ctxOf K X₁
        (fun z => Lk.borrows.contains z = true ∧ z ≠ x)
        (fun z => ownCount L z + incAmt ctx' Lk as (fun _ => true) z - allCnt as.toList z)
        pa
      = ctxOf K X₁ (fun z => Lk.borrows.contains z = true) (ownCount Lk) pa' := by
  refine ctxOf_congr fun z i hz => ⟨
    fun hk => ⟨
      ⟨fun h => h.1, fun h => ⟨h, ne_of_some hx hz⟩⟩,
      hu.count hinfo hz hk,
      fun _ => hpa z i hz,
      fun _ _ => Iff.rfl
    ⟩,
    fun hk => ?_
  ⟩
  obtain ⟨ha, hc⟩ := htok z i hz hk
  rw [incAmt_of_not_mem ha, allCnt_of_not_mem (fun h => ha (Array.mem_toList_iff.1 h)), hc]
  rfl

end

theorem rc_incs
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {ctx : Context} {K : KCtx}
    (h : InfoOk ctx K) (hK : KOk K)
    {B X : FVarId → Prop} {pa : FVarId → List FVarId} {L : LiveVars} {args : Array (Arg .impure)}
    {pred : Nat → Bool} {n₀ : FVarId → Nat}
    (hargs : ∀ y,
      Arg.fvar y ∈ args → (ctx.varMap.get! y).isPossibleRef = true
        → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ (i.kind = .obj → B y ∨ 0 < n₀ y) ∧ i.IsObj)
    {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (ctxOf K
        (fun z => X z ∧ incAmt ctx L args pred z = 0)
        B
        (fun z => n₀ z + incAmt ctx L args pred z)
        pa)
      k)
    : RcTyped S retTy rl? J (ctxOf K X B n₀ pa) (addIncBeforeF ctx L args pred k) :=
  rc_addIncBeforeF h hK hargs args.size (Nat.le_refl _) X n₀ k (fun _ => Nat.le_refl _) (by
    simpa only [incUpTo_size] using hk)

theorem ownCount_congr
    {L L' : LiveVars} {z : FVarId} (hv : L.vars.contains z = true ↔ L'.vars.contains z = true)
    (hb : L.borrows.contains z = true ↔ L'.borrows.contains z = true)
    : ownCount L z = ownCount L' z := by
  grind [ownCount]

theorem toRc_argObj {K : KCtx} {y : FVarId} (h : K.toRc.ArgObj (.fvar y))
    : ∃ i, K y = some i ∧ i.IsObj := by
  obtain ⟨j, hj, ho⟩ := h
  simp only [KCtx.toRc] at hj
  cases hy : K y with
  | none => simp [hy] at hj
  | some i =>
    simp only [hy, Option.map_some, Option.some.injEq] at hj
    subst hj
    exact ⟨i, rfl, ho⟩

theorem useFacts_args
    {ctx' : Context} {K : KCtx} {x : FVarId} (hx : K x = none)
    (Lk : LiveVars) (args : Array (Arg .impure))
    : UseFacts K ((useArgsF ctx' args Lk).erase x) Lk args where
  vars z i hz _ := by grind [erase_vars, useArgsF_vars]
  new z hz := by
    rw [erase_borrows] at hz
    rcases useArgsF_new ctx' args Lk z hz.2 with h | ⟨h1, h2, -⟩
    · exact .inl h
    · exact .inr ⟨h2, h1⟩
  mono z i hz hb := (erase_borrows _ _ _).2 ⟨ne_of_some hx hz, useArgsF_mono ctx' args Lk z hb⟩

theorem UseFacts.after_gen
    {ctx' : Context} {K : KCtx} {L Lk : LiveVars} {as : Array (Arg .impure)} {x : FVarId}
    {X₁ : FVarId → Prop} {pa pa' : FVarId → List FVarId} {n₁ : FVarId → Nat}
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as) (hx : K x = none)
    (hobj : ∀ z i,
      K z = some i → i.kind = .obj
        → n₁ z = ownCount L z + incAmt ctx' Lk as (fun _ => true) z - allCnt as.toList z)
    (htok : ∀ z i, K z = some i → i.kind = .token → n₁ z = ownCount Lk z)
    (hpa : ∀ z i, K z = some i → pa z = pa' z)
    : ctxOf K X₁ (fun z => Lk.borrows.contains z = true ∧ z ≠ x) n₁ pa
      = ctxOf K X₁ (fun z => Lk.borrows.contains z = true) (ownCount Lk) pa' :=
  ctxOf_congr fun z i hz => ⟨
    fun hk => ⟨
      ⟨fun h => h.1, fun h => ⟨h, ne_of_some hx hz⟩⟩,
      (hobj z i hz hk).trans (hu.count hinfo hz hk),
      fun _ => hpa z i hz,
      fun _ _ => Iff.rfl
    ⟩,
    fun hk => htok z i hz hk
  ⟩

theorem ctxOf_set_token
    {K : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {w : FVarId}
    {i : KInfo} (hw : K w = some i) (hk : i.kind = .token)
    : (ctxOf K X B n pa).set w none = ctxOf K X B (upd n w 0) pa := by
  funext z
  simp only [RcCtx.set]
  split
  · subst_vars; rw [ctxOf_token_dead hw hk (by simp [upd])]
  · rename_i hz
    exact (ctxOf_congr_at z fun _ _ => ⟨
      fun _ => ⟨Iff.rfl, by simp [upd_ne _ _ hz], fun _ => rfl, fun _ _ => Iff.rfl⟩,
      fun _ => by simp [upd_ne _ _ hz]
    ⟩)

theorem nat_any_true
    : ∀ (m : Nat) (f : (i : Nat) → i < m → Bool), m.any f = true ↔ ∃ i h, f i h = true
  | 0, _ => by simp [Nat.any_zero]
  | m + 1, f => by
    rw [Nat.any_succ, Bool.or_eq_true, nat_any_true m]
    constructor <;> grind

theorem isBorrowParamAux_iff (y : FVarId) (args : Array (Arg .impure)) (pred : Nat → Bool)
    : isBorrowParamAux y args pred = true
      ↔ ∃ i < args.size, args[i]! = .fvar y ∧ pred i = false := by
  grind [nat_any_true, isBorrowParamAux]

theorem foldl_count_pos (c : Nat → Prop) [DecidablePred c]
    : ∀ (m init : Nat),
      (∃ i < m, c i) → init < (List.range m).foldl (fun num i => if c i then num + 1 else num) init
  | 0, _, ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | m + 1, init, ⟨i, hi, hc⟩ => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases him : i = m
    · subst him
      rw [ite_eq_left hc]
      have : init ≤ (List.range i).foldl (fun num i => if c i then num + 1 else num) init := by
        clear hi hc
        induction i generalizing init with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          have := ih init
          split <;> omega
      omega
    · have := foldl_count_pos c m init ⟨i, by omega, hc⟩
      split <;> omega

theorem gnc_pos
    {y : FVarId} {args : Array (Arg .impure)} {pred : Nat → Bool}
    (h : ∃ i < args.size, args[i]! = .fvar y ∧ pred i = true)
    : 0 < getNumConsumptions y args pred := by
  rw [getNumConsumptions_eq]
  exact foldl_count_pos _ _ 0 h

theorem foldl_count_zero (c : Nat → Prop) [DecidablePred c]
    : ∀ (m init : Nat),
      (∀ i < m, ¬ c i)
        → (List.range m).foldl (fun num i => if c i then num + 1 else num) init = init
  | 0, _, _ => rfl
  | m + 1, init, h => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [foldl_count_zero c m init (fun i hi => h i (by omega)), ite_eq_right (h m (by omega))]

theorem gnc_zero
    {y : FVarId} {args : Array (Arg .impure)} {pred : Nat → Bool} (h : Arg.fvar y ∉ args)
    : getNumConsumptions y args pred = 0 := by
  rw [getNumConsumptions_eq]
  exact foldl_count_zero _ _ 0 fun i _ hc => h (Arg.mem_of_getElem! hc.1)

/-- The references of `y` that the decrements after a call release. -/
noncomputable def decAmt
    (ctx : Context) (L : LiveVars) (as : Array (Arg .impure)) (pred : Nat → Bool) (y : FVarId)
    : Nat :=
  if (ctx.varMap.get! y).isPossibleRef = true ∧ Arg.fvar y ∈ as ∧ isBorrowParamAux y as pred = true
      ∧ L.vars.contains y = false ∧ L.borrows.contains y = false then
    1
  else
    0

theorem UseFacts.countP
    {ctx' : Context} {K : KCtx} {L Lk : LiveVars} {as : Array (Arg .impure)}
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as)
    {pred : Nat → Bool} {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .obj)
    : getNumConsumptions z as pred ≤ ownCount L z + incAmt ctx' Lk as pred z
      ∧ ownCount L z + incAmt ctx' Lk as pred z - getNumConsumptions z as pred
        = ownCount Lk z + decAmt ctx' Lk as pred z := by
  have hp : (ctx'.varMap.get! z).isPossibleRef = true := (hinfo z i hz).possRef.2 (by simp [hk])
  unfold incAmt decAmt
  by_cases ha : Arg.fvar z ∉ as
  · rw [gnc_zero ha, ite_eq_right (fun h => ha h.2), ite_eq_right (fun h => ha h.2.1)]
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Bool.eq_false_or_eq_true (L.borrows.contains z) with h | h
    · rcases hu.new z h with h' | ⟨-, h'⟩
      · rw [ownCount_of_borrows h, ownCount_of_borrows h']
      · rw [ownCount_of_borrows h, ownCount_of_not_vars h']
    · have hvv : L.vars.contains z = Lk.vars.contains z := by
        have := hu.vars z i hz hk
        simp only [ha, or_false] at this
        exact Bool.eq_iff_iff.2 this
      rcases Bool.eq_false_or_eq_true (Lk.borrows.contains z) with hb | hb
      · rw [hu.mono z i hz hb] at h; cases h
      · simp [ownCount, hvv, h, hb]
  · have ha : Arg.fvar z ∈ as := by simpa using ha
    rw [ite_eq_left ⟨hp, ha⟩]
    by_cases hb : Lk.borrows.contains z = true
    · rw [ownCount_of_borrows (hu.mono z i hz hb), ownCount_of_borrows hb,
        ite_eq_left (.inr (.inl hb)), ite_eq_right (by simp [hb])]
      omega
    · have hb' : Lk.borrows.contains z = false := by simpa using hb
      have hLv : L.vars.contains z = true := (hu.vars z i hz hk).2 (.inr ha)
      have hLb := hu.borrows_false hb ha
      rw [ownCount_eq hLv hLb]
      by_cases hv : Lk.vars.contains z = true
      · rw [ownCount_eq hv hb', ite_eq_left (.inl hv), ite_eq_right (by simp [hv])]; omega
      · have hv' : Lk.vars.contains z = false := by simpa using hv
        rw [ownCount_of_not_vars hv']
        by_cases hbp : isBorrowParamAux z as pred = true
        · rw [ite_eq_left (.inr (.inr hbp)), ite_eq_left ⟨hp, ha, hbp, hv', hb'⟩]; omega
        · rw [ite_eq_right (by simp [hv', hb', hbp]), ite_eq_right (by simp [hbp])]
          have : 0 < getNumConsumptions z as pred := by
            obtain ⟨j, hj, hjz⟩ := exists_firstOcc ha
            refine gnc_pos ⟨j, hj, hjz.2, ?_⟩
            rcases Bool.eq_false_or_eq_true (pred j) with hq | hq
            · exact hq
            · exact absurd ((isBorrowParamAux_iff z as pred).2 ⟨j, hj, hjz.2, hq⟩) hbp
          omega

noncomputable def decUpTo
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool) (m : Nat)
    (y : FVarId)
    : Nat :=
  if ∃ j < m, isFirstOcc args j = true ∧ args[j]! = .fvar y then decAmt ctx L args pred y else 0

theorem decUpTo_size
    {ctx : Context} {L : LiveVars} {args : Array (Arg .impure)} {pred : Nat → Bool} (y : FVarId)
    : decUpTo ctx L args pred args.size y = decAmt ctx L args pred y := by
  unfold decUpTo
  split
  · rfl
  · rename_i hn
    unfold decAmt
    split
    · rename_i hc
      obtain ⟨j, hj, hf, he⟩ := exists_firstOcc hc.2.1
      exact absurd ⟨j, hj, hf, he⟩ hn
    · rfl

theorem decUpTo_succ
    {ctx : Context} {L : LiveVars} {args : Array (Arg .impure)} {pred : Nat → Bool} {m : Nat}
    (z : FVarId)
    : decUpTo ctx L args pred (m + 1) z
      = decUpTo ctx L args pred m z
        + (if isFirstOcc args m = true ∧ args[m]! = .fvar z then
             decAmt ctx L args pred z
           else
             0) := by
  unfold decUpTo
  by_cases hc : isFirstOcc args m = true ∧ args[m]! = .fvar z
  · have hn : ¬ ∃ j < m, isFirstOcc args j = true ∧ args[j]! = .fvar z := by
      rintro ⟨j, hj, hf, he⟩
      have := firstOcc_unique hf hc.1 (he.trans hc.2.symm)
      omega
    rw [ite_eq_left ⟨m, by omega, hc⟩, ite_eq_right hn, ite_eq_left hc]
    simp
  · rw [ite_eq_right hc, Nat.add_zero]
    congr 1
    apply propext
    constructor
    · grind
    · rintro ⟨j, hj, hf, he⟩; exact ⟨j, by omega, hf, he⟩

theorem rc_decs
    {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx}
    {ctx : Context} {K : KCtx}
    (h : CtxInv R ctx K) (hK : KOk K)
    {B : FVarId → Prop} {pa : FVarId → List FVarId} {L : LiveVars} {args : Array (Arg .impure)}
    {ps : Array (Param .impure)} {base : FVarId → Nat}
    (hdec : ∀ y,
      decAmt ctx L args (fun i => !ps[i]!.borrow) y = 1
        → ∃ i, K y = some i ∧ i.kind ≠ .persistent ∧ base y = 0 ∧ ¬ B y)
    (hwf : ∀ X n, (∀ z, base z ≤ n z) → (ctxOf K X B n pa).WF)
    : ∀ m,
      m ≤ args.size
        → ∀ (X : FVarId → Prop) (k : Code .impure),
          RcTyped S retTy rl? J
              (ctxOf K
                (fun z => X z ∧ decUpTo ctx L args (fun i => !ps[i]!.borrow) m z = 0)
                B base pa)
              k
            → RcTyped S retTy rl? J
              (ctxOf K X B (fun z => base z + decUpTo ctx L args (fun i => !ps[i]!.borrow) m z) pa)
              ((List.range m).foldl (decStep ctx L args ps) k)
  | 0, _, X, k, hk => by
    simp only [List.range_zero, List.foldl_nil]
    have hz : ∀ z, decUpTo ctx L args (fun i => !ps[i]!.borrow) 0 z = 0 := fun z => by
      unfold decUpTo; rw [ite_eq_right]; rintro ⟨j, hj, -⟩; omega
    simp only [hz, Nat.add_zero, and_true] at hk ⊢
    exact hk
  | m + 1, hm, X, k, hk => by
    rw [range_foldl_succ]
    have hm' : m < args.size := by omega
    have hsame
        : ∀ (hno : ∀ z,
            ¬(isFirstOcc args m = true ∧ args[m]! = .fvar z)
              ∨ decAmt ctx L args (fun i => !ps[i]!.borrow) z = 0),
          RcTyped S retTy rl? J
            (ctxOf K X B
              (fun z => base z + decUpTo ctx L args (fun i => !ps[i]!.borrow) (m + 1) z)
              pa)
            ((List.range m).foldl (decStep ctx L args ps) k) := by
      intro hno
      have : ∀ z,
          decUpTo ctx L args (fun i => !ps[i]!.borrow) (m + 1) z
            = decUpTo ctx L args (fun i => !ps[i]!.borrow) m z := by
        intro z
        rw [decUpTo_succ]
        rcases hno z with hno | hno
        · rw [ite_eq_right hno, Nat.add_zero]
        · split <;> simp [hno]
      simp only [this] at hk ⊢
      exact rc_decs h hK hdec hwf m (by omega) X k hk
    unfold decStep
    split
    · rename_i hy
      exact hsame fun z => .inl fun h' => by rw [h'.2] at hy; cases hy
    · rename_i y hy
      dsimp only
      have hmem : Arg.fvar y ∈ args := by
        rw [← hy, getElem!_pos args m hm']; exact Array.getElem_mem hm'
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨⟨hp, hf⟩, hbp⟩, hv⟩, hb⟩ := hc
        have hamt : decAmt ctx L args (fun i => !ps[i]!.borrow) y = 1 := by
          unfold decAmt; rw [ite_eq_left ⟨hp, hmem, hbp, hv, hb⟩]
        obtain ⟨i, hx, hkp, hb0, hB⟩ := hdec y hamt
        have hadd
            : ∀ z,
              decUpTo ctx L args (fun i => !ps[i]!.borrow) (m + 1) z
                = decUpTo ctx L args (fun i => !ps[i]!.borrow) m z + (if z = y then 1 else 0) := by
          intro z
          rw [decUpTo_succ]
          by_cases hz : z = y
          · subst hz; rw [ite_eq_left ⟨hf, hy⟩, ite_eq_left rfl, hamt]
          · rw [ite_eq_right (fun h' => hz (Arg.fvar.inj (hy.symm.trans h'.2)).symm),
              ite_eq_right hz]
        have hz0 : decUpTo ctx L args (fun i => !ps[i]!.borrow) m y = 0 := by
          unfold decUpTo
          rw [ite_eq_right]
          rintro ⟨j, hj, hf', he⟩
          have := firstOcc_unique hf' hf (he.trans hy.symm)
          omega
        have hupd
            : upd (fun z => base z + decUpTo ctx L args (fun i => !ps[i]!.borrow) (m + 1) z) y 0
              = fun z => base z + decUpTo ctx L args (fun i => !ps[i]!.borrow) m z := by
          funext z
          by_cases hz : z = y
          · subst hz; simp [upd, hz0, hb0]
          · simp [upd_ne _ _ hz, hadd, hz]
        refine rc_addDecF h hK hx hp hkp (by simp [hadd, hz0, hb0]) hB ?_ ?_
        · rw [hupd]; exact hwf _ _ fun z => Nat.le_add_right _ _
        · rw [hupd]
          refine rc_decs h hK hdec hwf m (by omega) _ k ?_
          refine (ctxOf_congr fun z j _ => ?_) ▸ hk
          by_cases hz : z = y
          · grind
          · exact ⟨
              fun _ => ⟨Iff.rfl, rfl, fun _ => rfl, fun _ _ => by simp [upd_ne _ _ hz, hadd, hz]⟩,
              fun _ => rfl
            ⟩
      · rename_i hc
        refine hsame fun z => ?_
        by_cases hz : z = y
        · subst hz
          by_cases hf : isFirstOcc args m = true
          · refine .inr ?_
            unfold decAmt
            rw [ite_eq_right]
            rintro ⟨hp, -, hbp, hv, hb⟩
            exact hc (by simp [hp, hf, isBorrowParam, hbp, hv, hb])
          · exact .inl fun h' => hf h'.1
        · exact .inl fun h' => hz (Arg.fvar.inj (hy.symm.trans h'.2)).symm

/-! ## Calls -/

abbrev pbt (p : Param .impure) : Bool × Expr := (p.borrow, p.type)

theorem argsFit_congr {Γ : RcCtx}
    : ∀ {pl pl' : List (Param .impure)} {al : List (Arg .impure)},
      pl.map pbt = pl'.map pbt → ArgsFit Γ pl al → ArgsFit Γ pl' al
  | [], [], _, _, h => h
  | _ :: _, [], _, he, _
  | [], _ :: _, _, he, _ => by
    simp at he
  | _ :: _, _ :: _, [], _, _ =>
    trivial
  | p :: pl, p' :: pl', a :: al, he, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    exact ⟨by rw [← he.1.2]; exact h1, argsFit_congr he.2 h2⟩

theorem ownedCallArgs_congr
    : ∀ {pl pl' : List (Param .impure)} {al : List (Arg .impure)},
      pl.map pbt = pl'.map pbt → ownedCallArgs pl al = ownedCallArgs pl' al
  | [], [], _, _
  | _ :: _, _ :: _, [], _ =>
    rfl
  | _ :: _, [], _, he
  | [], _ :: _, _, he => by
    simp at he
  | p :: pl, p' :: pl', a :: al, he => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    simp [ownedCallArgs, he.1.1, ownedCallArgs_congr he.2]

theorem borrowArgsLive_congr {Γ : RcCtx}
    : ∀ {pl pl' : List (Param .impure)} {al : List (Arg .impure)},
      pl.map pbt = pl'.map pbt → BorrowArgsLive Γ pl al → BorrowArgsLive Γ pl' al
  | [], [], _, _, h => h
  | _ :: _, [], _, he, _
  | [], _ :: _, _, he, _ => by
    simp at he
  | _ :: _, _ :: _, [], _, _ =>
    trivial
  | p :: pl, p' :: pl', a :: al, he, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    exact ⟨by rw [← he.1.1]; exact h1, borrowArgsLive_congr he.2 h2⟩

theorem borrowArgsLive_of {Γ : RcCtx}
    : ∀ {pl : List (Param .impure)} {al : List (Arg .impure)},
      (∀ p a, (p, a) ∈ pl.zip al → p.borrow = true → Γ.ArgLive a) → BorrowArgsLive Γ pl al
  | [], _, _
  | _ :: _, [], _ =>
    trivial
  | p :: _pl, a :: _al, h =>
    ⟨h p a (.head _), borrowArgsLive_of fun p' a' h' => h p' a' (.tail _ h')⟩

theorem zip_idx
    {ps : Array (Param .impure)} {args : Array (Arg .impure)} {p : Param .impure} {a : Arg .impure}
    (h : (p, a) ∈ ps.toList.zip args.toList)
    : ∃ i < args.size, ps[i]! = p ∧ args[i]! = a := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_zip] at he
  simp only [List.length_zip, Array.length_toList, Nat.lt_min] at hi
  simp only [Prod.mk.injEq, Array.getElem_toList] at he
  exact ⟨
    i,
    hi.2,
    by rw [getElem!_pos ps i hi.1]; exact he.1,
    by rw [getElem!_pos args i hi.2]; exact he.2
  ⟩

theorem derived_idx {f fB : Name} (hv : (f, fB) ∈ borrowedVariants) (args : Array (Arg .impure))
    : ∃ idxs,
      borrowedDerived fB = some idxs
        ∧ (∀ q ∈ (fapDerivedArgs? f args).getD [], ∃ i ∈ idxs, args[i]? = some (.fvar q))
        ∧ (∀ i ∈ idxs, ∀ q, args[i]? = some (.fvar q) → q ∈ (fapDerivedArgs? f args).getD []) := by
  obtain ⟨b, hb, bv, hbv, rfl, rfl⟩ := mem_borrowedVariants.1 hv
  exact ⟨
    bv.derived,
    borrowedDerived_builtin hb hbv,
    fun _ hq => (mem_fapDerivedArgs_builtin hb hbv).1 hq,
    fun i hi _ hq => (mem_fapDerivedArgs_builtin hb hbv).2 ⟨i, hi, hq⟩
  ⟩

theorem DropCond.borrowed
    {i : KInfo} {X X' B' : Prop} {n n' : Nat} {pa pa' : List FVarId}
    (hB : B') (hn : n' = n) (hpa : pa' = pa)
    : DropCond i X True n pa X' B' n' pa' := ⟨
  fun _ => by rw [hn],
  fun _ => ⟨
    fun _ => ⟨trivial, hn, hpa⟩,
    fun _ h => absurd hB h,
    fun _ h => absurd hB h,
    fun h => absurd trivial h
  ⟩
⟩

theorem rcKind_fap {f : Name} {args : Array (Arg .impure)} {h} (hne : args ≠ #[])
    : LetValue.rcKind (.fap f args h) = .obj := by
  rcases args with ⟨_ | ⟨a, l⟩⟩
  · exact absurd rfl hne
  · rfl

theorem toRc_some {K : KCtx} {y : FVarId} {i : Sem.VarInfo} (h : K.toRc y = some i)
    : ∃ iK, K y = some iK ∧ i.ty = iK.ty := by
  simp only [KCtx.toRc] at h
  cases hy : K y with
  | none => simp [hy] at h
  | some iK =>
    simp only [hy, Option.map_some, Option.some.injEq] at h; subst h; exact ⟨iK, rfl, rfl⟩

theorem wf_ge
    {ctx' : Context} {K' : KCtx} (h' : CtxInv R ctx' K')
    {L : LiveVars}
    (hclosed : ∀ z, L.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, L.Mem p)
    (X : FVarId → Prop)
    (n : FVarId → Nat) (hn : ∀ z, ownCount L z ≤ n z)
    : (ctxOf K' X (fun z => L.borrows.contains z = true) n (paOf ctx'.derivedValMap)).WF := by
  refine ctxOf_wf fun z i hz hk hB p hp => ?_
  have hp' : p ∈ parentsOf ctx'.derivedValMap z := by simpa [paOf] using hp
  obtain ⟨ip, hip, hni, hnt⟩ := h'.key_of_parent hp'
  refine ⟨ip, hip, hnt, fun _ => ?_, hni⟩
  by_cases hb : L.borrows.contains p = true
  · exact .inl hb
  · have hv : L.vars.contains p = true := by
      rcases hclosed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
    exact .inr (by have := hn p; rw [ownCount_eq hv (by simpa using hb)] at this; omega)

/-! ## The typing of a `let` -/

section

variable
  {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx}
  {ctx ctx' : Context} {K : KCtx}
  {E : FVarId → Prop} {x : FVarId} {ty : Expr} {v : LetValue .impure} {Lk : LiveVars}

theorem LetCtxFacts.not_borrowed
    (h : CtxInv R ctx K) (h' : CtxInv R ctx' (letK R K x ty v)) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    (hd : LetValue.derivedArgs? v = none) (hc : ∀ f, v ≠ .fap f #[] rfl)
    : Lk.borrows.contains x = false := by
  obtain ⟨-, hpar, -, -, huc, -⟩ := hf
  rcases Bool.eq_false_or_eq_true (Lk.borrows.contains x) with hb | hb
  · exfalso
    rcases hLk.borrowable x hb with hm | ⟨p, hp⟩
    · rcases (huc x).1 hm with hm | ⟨-, f, hf⟩
      · obtain ⟨-, -, i, hi, -⟩ := h.uc x hm; rw [hx] at hi; cases hi
      · exact hc f hf
    · have h1 := (h'.dm_child p x hp).2.1
      have h2 := hpar (parentsOf_key h1)
      rw [hd] at h2
      simp only [Option.getD_none, KCtx.refParents, List.filter_nil] at h2
      rw [Array.toList_eq_nil_iff.1 h2] at h1
      simp at h1
  · exact hb

/-- The live variables before a `let` that are borrowed: those borrowed after it. -/
abbrev B₀ (Lk : LiveVars) (x : FVarId) : FVarId → Prop := fun z =>
  Lk.borrows.contains z = true ∧ z ≠ x

theorem wf_B₀
    (h : CtxInv R ctx K) (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, Lk.Mem p)
    {L : LiveVars} (hvars : ∀ z, z ≠ x → Lk.vars.contains z = true → L.vars.contains z = true)
    (hnew : ∀ z,
      L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false)
    {X : FVarId → Prop}
    : (ctxOf K X (B₀ Lk x) (ownCount L) (paOf ctx.derivedValMap)).WF := by
  refine ctxOf_wf fun z i hz hk hB p hp => ?_
  have hp' : p ∈ parentsOf ctx.derivedValMap z := by simpa [paOf] using hp
  obtain ⟨ip, hip, hni, hnt⟩ := h.key_of_parent hp'
  have hpx := ne_of_some hx hip
  refine ⟨ip, hip, hnt, fun _ => ?_, hni⟩
  have hm := hclosed z hB.1 p (by rw [hpar z hB.2]; exact hp')
  by_cases hb : Lk.borrows.contains p = true
  · exact .inl ⟨hb, hpx⟩
  · have hv : Lk.vars.contains p = true := by rcases hm with hm | hm; exact hm; exact absurd hm hb
    refine .inr ?_
    have hLb : L.borrows.contains p = false := by grind
    rw [ownCount_eq (hvars p hpx hv) hLb]
    omega

theorem UseFacts.arg_live
    {L : LiveVars} {as : Array (Arg .impure)} (hu : UseFacts K L Lk as)
    (hx : K x = none)
    {y : FVarId} {i : KInfo} (hy : K y = some i) (hk : i.kind = .obj) (ha : Arg.fvar y ∈ as)
    : B₀ Lk x y ∨ 0 < ownCount L y := by
  by_cases hb : Lk.borrows.contains y = true
  · exact .inl ⟨hb, ne_of_some hx hy⟩
  · refine .inr ?_
    have hLv := (hu.vars y i hy hk).2 (.inr ha)
    have hLb := hu.borrows_false hb ha
    rw [ownCount_eq hLv hLb]
    omega

theorem DropCond.fresh
    {i : KInfo} {X' B' : Prop} {pa pa' : List FVarId} (hB : ¬B') (X : Prop) (hX : X' → X)
    : DropCond i X False 1 pa X' B' 1 pa' := ⟨
  fun _ => Iff.rfl,
  fun _ => ⟨fun h => absurd h hB, fun h => h.elim, fun h => h.elim, fun _ _ => ⟨rfl, fun _ => hX⟩⟩
⟩

theorem DropCond.fresh'
    {i : KInfo} {X X' B' : Prop} {n' : Nat} {pa pa' : List FVarId}
    (hB : ¬B') (hn : n' = 1) (hX : X' → X)
    : DropCond i X False 1 pa X' B' n' pa' := by
  subst hn; exact DropCond.fresh hB X hX

theorem mem_addVar {L : LiveVars} {p : FVarId} (x : FVarId) (h : L.Mem p) : (L.addVar x).Mem p := by
  rcases h with h | h
  · exact .inl (by rw [addVar_vars]; simp [h])
  · exact .inr (by rw [addVar_borrows]; exact h)

theorem InfoOk.ofLet (h' : CtxInv R ctx' (letK R K x ty v)) (hx : K x = none) : InfoOk ctx' K :=
  fun y i hy => h'.info (by rw [letK, KCtx.bind_ne _ _ _ _ _ (ne_of_some hx hy)]; exact hy)

theorem argK_of
    {args : Array (Arg .impure)} (hargs : ∀ a ∈ args.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
    : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.IsObj := by
  intro y hy
  obtain ⟨ho, hl⟩ := hargs _ (Array.mem_toList_iff.2 hy)
  obtain ⟨i, hi, hnt⟩ := toRc_live hl
  obtain ⟨i', hi', hio⟩ := toRc_argObj ho
  rw [hi] at hi'
  cases hi'
  exact ⟨i, hi, hnt, hio⟩

/-- Weakening to the borrows after the `let`, and the increments before it. -/
theorem typed_pre
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none) (hinfo : InfoOk ctx' K)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, Lk.Mem p)
    {L : LiveVars} {as : Array (Arg .impure)}
    (hu : UseFacts K L Lk as) (hB : ∀ z, B₀ Lk x z → L.borrows.contains z = true)
    (hvars : ∀ z, z ≠ x → Lk.vars.contains z = true → L.vars.contains z = true)
    (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token)
    {pred : Nat → Bool} {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (ctxOf K
        (fun z => E z ∧ incAmt ctx' Lk as pred z = 0)
        (B₀ Lk x)
        (fun z => ownCount L z + incAmt ctx' Lk as pred z)
        (paOf ctx.derivedValMap))
      k)
    : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) (addIncBeforeF ctx' Lk as pred k) := by
  have hnew
      : ∀ z,
        L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false :=
    fun z hz => (hu.new z hz).imp id (fun h => h.2)
  refine RcTyped.weaken (canon_weaken_borrows (B₀ := B₀ Lk x) hB)
    (wf_B₀ h hx hpar hclosed hvars hnew) ?_
  refine rc_incs hinfo hK (fun y hy hp => ?_) hk
  obtain ⟨i, hi, hnt⟩ := hargK y hy
  exact ⟨
    i,
    hi,
    hnt,
    fun hk => hu.arg_live hx hi hk hy,
    .inl (hK.possRef y i hi ((hinfo y i hi).possRef.1 hp))
  ⟩

theorem argObj_inc
    {L : LiveVars} {as : Array (Arg .impure)} (hu : UseFacts K L Lk as)
    (hx : K x = none) (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.IsObj)
    {X : FVarId → Prop} {pa : FVarId → List FVarId} {m : FVarId → Nat} {y : FVarId}
    (hy : Arg.fvar y ∈ as)
    : ∃ j,
      ctxOf K X (B₀ Lk x) (fun z => ownCount L z + m z) pa y = some j ∧ j.IsObj ∧ j.IsLive := by
  obtain ⟨i, hi, hnt, hio⟩ := hargK y hy
  obtain ⟨j, hj, hl, hty, -⟩ :=
    ctxOf_live (X := X) (pa := pa) (B := B₀ Lk x)
      (n := fun z => ownCount L z + m z)
      hi hnt
      (fun hk => by
        rcases hu.arg_live hx hi hk hy with h | h
        · exact .inl h
        · exact .inr (by omega))
  exact ⟨j, hj, by unfold VarInfo.IsObj; rw [hty]; exact hio, hl⟩

theorem argObj_arg
    {L : LiveVars} {as : Array (Arg .impure)} (hu : UseFacts K L Lk as)
    (hx : K x = none) (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.IsObj)
    {X : FVarId → Prop} {pa : FVarId → List FVarId} {m : FVarId → Nat} {a : Arg .impure}
    (ha : ∀ y, a = .fvar y → Arg.fvar y ∈ as)
    : (ctxOf K X (B₀ Lk x) (fun z => ownCount L z + m z) pa).ArgObj a := by
  rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
  · trivial
  · obtain ⟨j, hj, ho, -⟩ := argObj_inc hu hx hargK (ha y rfl)
    exact ⟨j, hj, ho⟩

theorem consume_ok
    {L : LiveVars} {as : Array (Arg .impure)}
    (hinfo : InfoOk ctx' K) (hu : UseFacts K L Lk as)
    (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.IsObj)
    : ∀ y,
      0 < allCnt as.toList y
        → ∃ i,
          K y = some i ∧ i.kind ≠ .token
            ∧ (i.kind = .obj
              → allCnt as.toList y ≤ ownCount L y + incAmt ctx' Lk as (fun _ => true) y
                ∧ (B₀ Lk x y ∨ 0 < ownCount L y + incAmt ctx' Lk as (fun _ => true) y)) := by
  intro y hy
  have ha := Array.mem_toList_iff.1 (allCnt_pos.1 hy)
  obtain ⟨i, hi, hnt, -⟩ := hargK y ha
  refine ⟨i, hi, hnt, fun hk => ⟨hu.le hinfo hi hk, ?_⟩⟩
  have := hu.le hinfo hi hk
  exact .inr (by omega)

theorem tok_eq
    {ctx' : Context} {K' : KCtx} {L : LiveVars} {z : FVarId} {i : KInfo}
    (hLk : LOk ctx' K' Lk) (h' : CtxInv R ctx' K') (hz : K' z = some i) (hk : i.kind = .token)
    (hv : L.vars.contains z = true ↔ Lk.vars.contains z = true)
    (hb : L.borrows.contains z = true
      → Lk.borrows.contains z = true ∨ ∃ p, z ∈ childrenOf ctx'.derivedValMap p)
    : ownCount L z = ownCount Lk z := by
  have hLkb : Lk.borrows.contains z = false := by
    rcases Bool.eq_false_or_eq_true (Lk.borrows.contains z) with hb | hb
    · exact absurd hk (hLk.noToken z i hb hz)
    · exact hb
  refine ownCount_congr hv ⟨fun hb' => ?_, fun hb' => by rw [hLkb] at hb'; cases hb'⟩
  rcases hb hb' with h1 | ⟨p, hp⟩
  · exact h1
  · obtain ⟨i', hi', hnt⟩ := h'.child_key hp
    rw [hz] at hi'
    cases hi'
    exact absurd hk hnt

private theorem paOf_of_hpar
    {ctx ctx' : Context} {K : KCtx} {x : FVarId} (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    : ∀ z i, K z = some i → paOf ctx.derivedValMap z = paOf ctx'.derivedValMap z :=
  fun z _ hz => by simp only [paOf, hpar z (ne_of_some hx hz)]

private theorem not_mem_of_token
    {K : KCtx} {as : Array (Arg .impure)}
    (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token)
    {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .token)
    : Arg.fvar z ∉ as := fun ha => by
  obtain ⟨i', hi', hnt⟩ := hargK z ha; rw [hz] at hi'; cases hi'; exact hnt hk

private theorem tok_eq_useArgs
    (h' : CtxInv R ctx' (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    (hx : K x = none) {args : Array (Arg .impure)}
    {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .token)
    (hna : Arg.fvar z ∉ args)
    : ownCount ((useArgsF ctx' args Lk).erase x) z = ownCount Lk z := by
  have hzx := ne_of_some hx hz
  refine tok_eq hLk h' (by rw [letK, KCtx.bind_ne _ _ _ _ _ hzx]; exact hz) hk ?_ fun hb => ?_
  · rw [erase_vars, useArgsF_vars]
    exact ⟨fun h => h.2.resolve_left hna, fun h => ⟨hzx, .inr h⟩⟩
  · exact (useArgsF_new ctx' args Lk z ((erase_borrows _ _ _).1 hb).2).imp id fun h => h.2.2.1

private theorem typed_pre_args
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {args : Array (Arg .impure)} {pred : Nat → Bool}
    (hargK : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token)
    {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (ctxOf K
        (fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
        (B₀ Lk x)
        (fun z => ownCount ((useArgsF ctx' args Lk).erase x) z + incAmt ctx' Lk args pred z)
        (paOf ctx.derivedValMap))
      k)
    : RcTyped S retTy rl? J (canon K E ((useArgsF ctx' args Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk args pred k) :=
  typed_pre h hK hx (InfoOk.ofLet hf.1 hx) hf.2.2.1 hLk.closed (useFacts_args hx Lk args)
    (fun z hz => by rw [erase_borrows]; exact ⟨hz.2, useArgsF_mono _ _ _ _ hz.1⟩)
    (fun z hzx hz => by rw [erase_vars, useArgsF_vars]; exact ⟨hzx, .inr hz⟩)
    hargK hk

private theorem drops_fresh_obj
    {X₁ : FVarId → Prop} {b : Bool}
    (hx : K x = none) (hnb : Lk.borrows.contains x = false)
    (hrk : LetValue.rcKind v = .obj)
    (hXx : LetValue.nextExcl E x v x → b = true)
    (hX : ∀ z, z ≠ x → LetValue.nextExcl E x v z → X₁ z)
    : ((ctxOf K X₁ (fun z => Lk.borrows.contains z = true) (ownCount Lk)
        (paOf ctx'.derivedValMap)).bind x ty (.obj 1 b none) (LetValue.ctor? v)).DropsTo
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) := by
  unfold canon letK
  refine let_bind_drops hx (m := .obj 1 b none) (Xx := b = true) (Bx := False) (nx := 1) (pax := [])
    (fun _ => ⟨hrk, not_false, by omega, rfl, Iff.rfl⟩)
    (fun _ _ => by
      rw [addVar_borrows, hnb, ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, hnb])]
      exact DropCond.fresh (by simp) (b = true) hXx)
    (fun z _ hz => by
      have hzx := ne_of_some hx hz
      rw [addVar_borrows, ownCount_addVar_ne _ hzx]
      exact DropCond.of_eq fun _ _ hE => hX z hzx hE)

private theorem nextExcl_alloc_X
    {args : Array (Arg .impure)} (hfv : ∀ z, Arg.fvar z ∈ args → LetValue.fv v z)
    {z : FVarId} (hzx : z ≠ x) (hE : LetValue.nextExcl E x v z)
    : (E z ∧ incAmt ctx' Lk args (fun _ => true) z = 0) ∧ allCnt args.toList z = 0 := by
  rcases hE with ⟨-, hE, hfv'⟩ | ⟨hzx', -⟩
  · have hna : Arg.fvar z ∉ args := fun h => hfv' (hfv z h)
    exact ⟨⟨hE, incAmt_of_not_mem hna⟩, allCnt_of_not_mem (fun h => hna (Array.mem_toList_iff.1 h))⟩
  · exact absurd hzx' hzx

/-- A `let` of a fresh object that consumes `args`. -/
theorem typed_alloc
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {args : Array (Arg .impure)}
    (hlt : ∀ Γ Γ₁,
      (∀ a ∈ args.toList, Γ.ArgObj a) → Γ.consumeArgs args.toList = some Γ₁
        → LetTyped S Γ x ty v (Γ₁.bind x ty (.obj 1 true none) (LetValue.ctor? v)))
    (hargs : ∀ a ∈ args.toList, K.toRc.ArgObj a ∧ K.toRc.ArgLive a)
    (hfv : ∀ z, Arg.fvar z ∈ args → LetValue.fv v z)
    (hd : LetValue.derivedArgs? v = none) (hnf : ∀ f, v ≠ .fap f #[] rfl)
    (hrk : LetValue.rcKind v = .obj) (hpre : LetValue.RcPre S K ty v)
    {bn : Name} {k₁ : Code .impure}
    (hk₁ : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) k₁)
    : RcTyped S retTy rl? J (canon K E ((useArgsF ctx' args Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk args (fun _ => true) (.let ⟨x, bn, ty, v⟩ k₁)) := by
  have hinfo : InfoOk ctx' K := InfoOk.ofLet hf.1 hx
  have hnb := LetCtxFacts.not_borrowed h hf.1 hx hf hLk hd hnf
  have hargK := argK_of hargs
  have hargK' : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    (hargK y hy).imp fun _ h => ⟨h.1, h.2.1⟩
  have hu := useFacts_args (ctx' := ctx') hx Lk args
  refine typed_pre_args h hK hx hf hLk hargK' ?_
  refine RcTyped.let_ (ctxOf_none hx)
    (hlt _ _ (fun a ha => argObj_arg hu hx hargK fun y hy => Array.mem_toList_iff.1 (hy ▸ ha))
      (consumeArgs_ctxOf _ _ _ (consume_ok hinfo hu hargK)))
    ?_ (canon_wf hf.1 (hK.bindLet hpre) fun z hz p hp => mem_addVar x (hLk.closed z hz p hp)) hk₁
  rw [hu.after hinfo hx
    (fun z i hz hk => ⟨not_mem_of_token hargK' hz hk,
      tok_eq_useArgs hf.1 hLk hx hz hk (not_mem_of_token hargK' hz hk)⟩)
    (paOf_of_hpar hx hf.2.2.1)]
  exact drops_fresh_obj (b := true) hx hnb hrk (fun _ => rfl)
    (fun _ hzx hE => nextExcl_alloc_X hfv hzx hE)

theorem wf_after
    (h : CtxInv R ctx K) (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, Lk.Mem p)
    {X : FVarId → Prop} {n : FVarId → Nat} (hn : ∀ z, ownCount Lk z ≤ n z)
    : (ctxOf K X (fun z => Lk.borrows.contains z = true) n (paOf ctx'.derivedValMap)).WF := by
  refine ctxOf_wf fun z i hz hk hB p hp => ?_
  have hp' : p ∈ parentsOf ctx'.derivedValMap z := by simpa [paOf] using hp
  obtain ⟨ip, hip, hpr, hnt⟩ :=
    h.key_of_parent (z := z) (by rw [← hpar z (ne_of_some hx hz)]; exact hp')
  refine ⟨ip, hip, hnt, fun _ => ?_, hpr⟩
  by_cases hb : Lk.borrows.contains p = true
  · exact .inl hb
  · have hv : Lk.vars.contains p = true := by
      rcases hclosed z hB p hp' with hm | hm; exact hm; exact absurd hm hb
    exact .inr (by have := hn p; rw [ownCount_eq hv (by simpa using hb)] at this; omega)

theorem allCnt_append {y : FVarId}
    : ∀ (l₁ l₂ : List (Arg .impure)), allCnt (l₁ ++ l₂) y = allCnt l₁ y + allCnt l₂ y
  | [], _ => by simp [allCnt]
  | a :: l₁, l₂ => by simp only [List.cons_append, allCnt, allCnt_append l₁ l₂]; omega

theorem allCnt_push (args : Array (Arg .impure)) (a : Arg .impure) (y : FVarId)
    : allCnt (args.push a).toList y = allCnt (a :: args.toList) y := by
  rw [Array.toList_push, allCnt_append]; simp only [allCnt]; omega

theorem useFacts_ap
    {ctx' : Context} {K : KCtx} {x : FVarId} (hx : K x = none)
    (Lk : LiveVars) (f : FVarId) (args : Array (Arg .impure))
    : UseFacts K ((useVarsF ctx' (#[f] ++ argsUsed args) Lk).erase x) Lk
      (args.push (.fvar f)) where
  vars z i hz _ := by
    rw [erase_vars, useVarsF_vars, Array.mem_append, mem_argsUsed, Array.mem_push]
    simp only [List.mem_toArray, List.mem_singleton, Arg.fvar.injEq]
    have := ne_of_some hx hz
    constructor <;> grind
  new z hz := by
    rw [erase_borrows] at hz
    rcases useVarsF_new ctx' _ _ z hz.2 with h | ⟨h1, h2, -⟩
    · exact .inl h
    · refine .inr ⟨fun hm => h2 ?_, h1⟩
      rw [Array.mem_append, mem_argsUsed]
      rcases Array.mem_push.1 hm with hm | hm
      · exact .inr hm
      · cases hm; exact .inl (by simp)
  mono z i hz hb :=
    (erase_borrows _ _ _).2 ⟨ne_of_some hx hz, useVarsF_mono ctx' _ Lk z hb⟩

private theorem tok_eq_useVarArgs
    (h' : CtxInv R ctx' (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    (hx : K x = none) {u : FVarId}
    {args : Array (Arg .impure)} {z : FVarId} {i : KInfo} (hz : K z = some i) (hk : i.kind = .token)
    (hzu : z ≠ u) (hna : Arg.fvar z ∉ args)
    : ownCount ((useVarsF ctx' (#[u] ++ argsUsed args) Lk).erase x) z =
        ownCount Lk z := by
  have hzx := ne_of_some hx hz
  refine tok_eq hLk h' (by rw [letK, KCtx.bind_ne _ _ _ _ _ hzx]; exact hz) hk ?_ fun hb => ?_
  · rw [erase_vars, useVarsF_vars, Array.mem_append, mem_argsUsed]
    simp only [List.mem_toArray, List.mem_singleton]
    constructor <;> grind
  · exact (useVarsF_new ctx' _ _ z ((erase_borrows _ _ _).1 hb).2).imp id fun h => h.2.2.1

private theorem typed_pre_varArgs
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {u : FVarId} {args as : Array (Arg .impure)}
    (hu : UseFacts K ((useVarsF ctx' (#[u] ++ argsUsed args) Lk).erase x) Lk as)
    (hargK : ∀ y, Arg.fvar y ∈ as → ∃ i, K y = some i ∧ i.kind ≠ .token)
    {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (ctxOf K
        (fun z => E z ∧ incAmt ctx' Lk as (fun _ => true) z = 0)
        (B₀ Lk x)
        (fun z =>
          ownCount ((useVarsF ctx' (#[u] ++ argsUsed args) Lk).erase x) z +
            incAmt ctx' Lk as (fun _ => true) z)
        (paOf ctx.derivedValMap))
      k)
    : RcTyped S retTy rl? J
      (canon K E ((useVarsF ctx' (#[u] ++ argsUsed args) Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk as (fun _ => true) k) :=
  typed_pre h hK hx (InfoOk.ofLet hf.1 hx) hf.2.2.1 hLk.closed hu
    (fun z hz => by
      rw [erase_borrows]
      exact ⟨hz.2, useVarsF_mono _ _ _ _ hz.1⟩)
    (fun z hzx hz => by
      rw [erase_vars, useVarsF_vars]; exact ⟨hzx, .inr hz⟩)
    hargK hk

theorem nextExcl_call
    {E : FVarId → Prop} {x z : FVarId} {v : LetValue .impure} (hc : LetValue.IsCall v)
    (hnc : ∀ info as h, v ≠ .ctor info as h) (hnr : ∀ w info u as h, v ≠ .reuse w info u as h)
    : ¬ LetValue.nextExcl E x v z := by
  rintro (⟨h, -⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩⟩)
  · exact h hc
  · exact hnc _ _ _ h
  · exact hnr _ _ _ _ _ h

/-- A closure application. -/
theorem typed_ap
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {f : FVarId} {args : Array (Arg .impure)}
    (hv : v = .fvar f args)
    (hpre : LetValue.RcPre S K ty v)
    {bn : Name} {k₁ : Code .impure}
    (hk₁ : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) k₁)
    : RcTyped S retTy rl? J
      (canon K E ((useVarsF ctx' (#[f] ++ argsUsed args) Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk (args.push (.fvar f)) (fun _ => true) (.let ⟨x, bn, ty, v⟩ k₁)) := by
  have hinfo : InfoOk ctx' K := InfoOk.ofLet hf.1 hx
  have hnb :=
    LetCtxFacts.not_borrowed h hf.1 hx hf hLk (by rw [hv]; rfl) (fun _ h => by rw [hv] at h; cases h)
  have hpre' := hpre
  rw [hv] at hpre'
  obtain ⟨hobj, hfo, hfl, hargs⟩ := hpre'
  have hargK
      : ∀ y, Arg.fvar y ∈ args.push (.fvar f) → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ i.IsObj := by
    intro y hy
    rcases Array.mem_push.1 hy with hy | hy
    · exact argK_of hargs y hy
    · cases hy
      obtain ⟨i, hi, hnt⟩ := toRc_live hfl
      obtain ⟨i', hi', hio⟩ := toRc_argObj hfo
      rw [hi] at hi'; cases hi'
      exact ⟨i, hi, hnt, hio⟩
  have hargK' : ∀ y, Arg.fvar y ∈ args.push (.fvar f) → ∃ i, K y = some i ∧ i.kind ≠ .token :=
    fun y hy => (hargK y hy).imp fun _ h => ⟨h.1, h.2.1⟩
  have hu := useFacts_ap (ctx' := ctx') hx Lk f args
  refine typed_pre_varArgs h hK hx hf hLk hu hargK' ?_
  have htok : ∀ z i, K z = some i → i.kind = .token →
      Arg.fvar z ∉ args.push (.fvar f) ∧
        ownCount ((useVarsF ctx' (#[f] ++ argsUsed args) Lk).erase x) z =
          ownCount Lk z := fun z i hz hk => by
    have hna := not_mem_of_token hargK' hz hk
    exact ⟨hna, tok_eq_useVarArgs hf.1 hLk hx hz hk
      (fun hzf => hna (Array.mem_push.2 (.inr (by rw [hzf]))))
      (fun ha => hna (Array.mem_push.2 (.inl ha)))⟩
  have hcons :=
    consumeArgs_ctxOf (K := K) (B := B₀ Lk x) (pa := paOf ctx.derivedValMap)
      (.fvar f :: args.toList)
      (fun z => E z ∧ incAmt ctx' Lk (args.push (.fvar f)) (fun _ => true) z = 0)
      (fun z =>
        ownCount ((useVarsF ctx' (#[f] ++ argsUsed args) Lk).erase x) z +
          incAmt ctx' Lk (args.push (.fvar f)) (fun _ => true) z)
      (fun y hy => by
        rw [← allCnt_push]; exact consume_ok hinfo hu hargK y (by rw [allCnt_push]; exact hy))
  simp only [← allCnt_push] at hcons
  rw [hu.after hinfo hx htok (paOf_of_hpar hx hf.2.2.1)] at hcons
  simp only [RcCtx.consumeArgs, RcCtx.consumeArg, Option.bind_eq_bind] at hcons
  obtain ⟨Γ₀, hΓ₀, hΓ₁⟩ := Option.bind_eq_some_iff.1 hcons
  subst hv
  refine RcTyped.let_ (ctxOf_none hx)
    (LetTyped.ap hobj
      (match argObj_inc hu hx hargK (Array.mem_push.2 (.inr rfl)) with
        | ⟨j, hj, ho, _⟩ => ⟨j, hj, ho⟩)
      (fun a ha => argObj_arg hu hx hargK fun y hy =>
        Array.mem_push.2 (.inl (Array.mem_toList_iff.1 (hy ▸ ha))))
      hΓ₀ hΓ₁ (wf_after h hx hf.2.2.1 hLk.closed fun _ => Nat.le_refl _))
    ?_ (canon_wf hf.1 (hK.bindLet hpre) fun z hz p hp => mem_addVar x (hLk.closed z hz p hp)) hk₁
  have hnc : ∀ z, ¬ LetValue.nextExcl E x (.fvar f args) z := fun _ =>
    nextExcl_call (v := .fvar f args) trivial
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
  rw [ctxOf_unexcl]
  exact drops_fresh_obj (b := false) (v := .fvar f args) hx hnb rfl (fun h => (hnc x h).elim)
    (fun z _ => hnc z)

/-- A `reuse` of the token `w`. -/
theorem typed_reuse
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {w : FVarId} {info : CtorInfo} {u : Bool} {args : Array (Arg .impure)} {hh}
    (hv : v = .reuse w info u args hh) (hw : Lk.vars.contains w = false)
    (hpre : LetValue.RcPre S K ty v)
    {bn : Name} {k₁ : Code .impure}
    (hk₁ : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) k₁)
    : RcTyped S retTy rl? J
      (canon K E ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk args (fun _ => true) (.let ⟨x, bn, ty, v⟩ k₁)) := by
  have h' := hf.1
  have hinfo : InfoOk ctx' K := InfoOk.ofLet h' hx
  have hnb :=
    LetCtxFacts.not_borrowed h h' hx hf hLk (by rw [hv]; rfl) (fun _ h => by rw [hv] at h; cases h)
  have hpre' := hpre
  rw [hv] at hpre'
  obtain ⟨hobj, ⟨iw, hwK, hwk⟩, hisRef, hcidx, hsize, hargs⟩ := hpre'
  have hargK := argK_of hargs
  have hargK' : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    (hargK y hy).imp fun _ h => ⟨h.1, h.2.1⟩
  have hwx := ne_of_some hx hwK
  have hwK' : letK R K x ty v w = some iw := by rw [letK, KCtx.bind_ne _ _ _ _ _ hwx]; exact hwK
  have hwa := not_mem_of_token hargK' hwK hwk
  have hu0 := useFacts_ap (ctx' := ctx') hx Lk w args
  have hu
      : UseFacts K ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x) Lk args := ⟨
    fun z i hz hk => by
      rw [hu0.vars z i hz hk, Array.mem_push]
      have : z ≠ w := fun hzw => by subst hzw; rw [hwK] at hz; cases hz; rw [hwk] at hk; cases hk
      exact ⟨
        fun h => h.imp id (fun h => h.resolve_right (fun h' => this (by cases h'; rfl))),
        fun h => h.imp id .inl
      ⟩,
    fun z hz => (hu0.new z hz).imp id (fun h => ⟨fun h' => h.1 (Array.mem_push.2 (.inl h')), h.2⟩),
    hu0.mono
  ⟩
  have hLwb : ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x).borrows.contains w =
      false := by
    cases hb : ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x).borrows.contains w
    · rfl
    · exfalso
      rw [erase_borrows] at hb
      rcases useVarsF_new ctx' _ _ w hb.2 with h1 | ⟨-, h2, -⟩
      · exact absurd hwk (hLk.noToken w iw h1 hwK')
      · exact h2 (Array.mem_append.2 (.inl (List.mem_toArray.2 (List.mem_singleton_self _))))
  have hLwv : ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x).vars.contains w =
      true := by
    rw [erase_vars, useVarsF_vars]
    exact ⟨hwx, .inl (Array.mem_append.2 (.inl (List.mem_toArray.2 (List.mem_singleton_self _))))⟩
  refine typed_pre_varArgs h hK hx hf hLk hu hargK' ?_
  subst hv
  have hcons :=
    consumeArgs_ctxOf (K := K) (B := B₀ Lk x) (pa := paOf ctx.derivedValMap) args.toList
      (fun z => E z ∧ incAmt ctx' Lk args (fun _ => true) z = 0)
      (upd (fun z =>
        ownCount ((useVarsF ctx' (#[w] ++ argsUsed args) Lk).erase x) z +
          incAmt ctx' Lk args (fun _ => true) z) w 0)
      (fun y hy => by
        obtain ⟨i, hi, hnt, ho⟩ := consume_ok (x := x) hinfo hu hargK y hy
        have hyw : y ≠ w := fun hyw =>
          hwa (by subst hyw; exact Array.mem_toList_iff.1 (allCnt_pos.1 hy))
        exact ⟨i, hi, hnt, by simpa only [upd_ne _ _ hyw] using ho⟩)
  rw [← ctxOf_set_token hwK hwk] at hcons
  refine RcTyped.let_ (ctxOf_none hx)
    (LetTyped.reuse (i := ⟨.token, iw.ty, iw.ctor?⟩) hobj
      (by rw [ctxOf_token hwK hwk,
        ite_eq_left (by show 0 < ownCount _ w + _; rw [ownCount_eq hLwv hLwb]; omega)])
      rfl hisRef hcidx hsize
      (fun a ha => argObj_arg hu hx hargK fun y hy => Array.mem_toList_iff.1 (hy ▸ ha)) hcons)
    ?_ (canon_wf h' (hK.bindLet hpre) fun z hz p hp => mem_addVar x (hLk.closed z hz p hp)) hk₁
  rw [UseFacts.after_gen (pa' := paOf ctx'.derivedValMap) hinfo hu hx
    (fun z i hz hk => by
      have hzw : z ≠ w := fun hzw => by subst hzw; rw [hwK] at hz; cases hz; rw [hwk] at hk; cases hk
      simp only [upd_ne _ _ hzw])
    (fun z i hz hk => by
      by_cases hzw : z = w
      · subst hzw; simp only [upd, ite_true, Nat.zero_sub]; rw [ownCount_of_not_vars hw]
      · have hna := not_mem_of_token hargK' hz hk
        simp only [upd_ne _ _ hzw]
        rw [incAmt_of_not_mem hna, allCnt_of_not_mem (fun h => hna (Array.mem_toList_iff.1 h)),
          Nat.add_zero, Nat.sub_zero]
        exact tok_eq_useVarArgs h' hLk hx hz hk hzw hna)
    (paOf_of_hpar hx hf.2.2.1)]
  exact RcCtx.DropsTo.bind_ctor
    (drops_fresh_obj (b := true) (v := .reuse w info u args hh) hx hnb rfl (fun _ => rfl)
      (fun _ hzx hE => nextExcl_alloc_X (v := .reuse w info u args hh) (fun _ h => .inr h) hzx hE))
    _

/-- A full application of a function. -/
theorem typed_fap
    {sp : Name → Array (Param .impure)} (hS : SigOk S sp)
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {f : Name} {args : Array (Arg .impure)} {hh} (hv : v = .fap f args hh) (hne : args ≠ #[])
    (hpre : LetValue.RcPre S K ty v)
    {bn : Name} {k₁ : Code .impure}
    (hk₁ : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) k₁)
    : RcTyped S retTy rl? J (canon K E ((useArgsF ctx' args Lk).erase x) ctx.derivedValMap)
      (addIncBeforeF ctx' Lk args
        (fun i => !(sp f)[i]!.borrow)
        (.let ⟨x, bn, ty, borrowedValue Lk x v⟩ (addDecAfterFullAppF ctx' Lk args (sp f) k₁))) := by
  have h' := hf.1
  have hK' : KOk (letK R K x ty v) := hK.bindLet hpre
  have hinfo : InfoOk ctx' K := InfoOk.ofLet h' hx
  have hf' := hf
  obtain ⟨-, hparx, hpar, -, huc', -⟩ := hf
  have hpre' := hpre
  rw [hv] at hpre'
  obtain ⟨hder, rt, hrt, hty1, hty2, -, hps⟩ := hpre'
  obtain ⟨ps, hpsS, hsz, hfit, hlive⟩ := hps hne
  rw [hS.params f ps hpsS]
  have hargK : ∀ y, Arg.fvar y ∈ args → ∃ i, K y = some i ∧ i.kind ≠ .token := fun y hy =>
    toRc_live (hlive _ (Array.mem_toList_iff.2 hy))
  have hu := useFacts_args (ctx' := ctx') hx Lk args
  refine typed_pre_args h hK hx hf' hLk hargK ?_
  generalize hpred : (fun i : Nat => !(ps[i]!).borrow) = pred
  have hown : ∀ y, ownedCnt ps.toList args.toList y = getNumConsumptions y args pred := fun y => by
    rw [← hpred, getNumConsumptions_owned y args ps hsz]
  have hcw :=
    consumeArgsWith_ctxOf (K := K) (B := B₀ Lk x) (pa := paOf ctx.derivedValMap) ps.toList
      args.toList
      (fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
      (fun z => ownCount ((useArgsF ctx' args Lk).erase x) z + incAmt ctx' Lk args pred z)
      (fun y hy => by
        rw [hown] at hy ⊢
        have ha : Arg.fvar y ∈ args :=
          Classical.byContradiction fun ha => by rw [gnc_zero ha] at hy; omega
        obtain ⟨i, hi, hnt⟩ := hargK y ha
        refine ⟨i, hi, hnt, fun hk => ⟨(hu.countP hinfo hi hk).1, .inr ?_⟩⟩
        have := (hu.countP (pred := pred) hinfo hi hk).1
        omega)
  have hdec0 : ∀ z, Arg.fvar z ∉ args → decAmt ctx' Lk args pred z = 0 := fun z ha => by
    unfold decAmt; rw [ite_eq_right (fun h => ha h.2.1)]
  have hΓ₁
      : ∀ X₁ : FVarId → Prop,
        ctxOf K X₁ (B₀ Lk x)
            (fun z => ownCount ((useArgsF ctx' args Lk).erase x) z + incAmt ctx' Lk args pred z -
              ownedCnt ps.toList args.toList z)
            (paOf ctx.derivedValMap)
          = ctxOf K X₁
            (fun z => Lk.borrows.contains z = true)
            (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
            (paOf ctx'.derivedValMap) := by
    intro X₁
    refine ctxOf_congr fun z i hz => ⟨
      fun hk => ⟨
        ⟨fun h => h.1, fun h => ⟨h, ne_of_some hx hz⟩⟩,
        by rw [hown]; exact (hu.countP hinfo hz hk).2,
        fun _ => paOf_of_hpar hx hpar z i hz,
        fun _ _ => Iff.rfl
      ⟩,
      fun hk => ?_
    ⟩
    have hna := not_mem_of_token hargK hz hk
    rw [hown, incAmt_of_not_mem hna, gnc_zero hna, hdec0 z hna, Nat.add_zero, Nat.sub_zero,
      Nat.add_zero]
    exact tok_eq_useArgs h' hLk hx hz hk hna
  rw [hΓ₁] at hcw
  have hwf₁ :=
    wf_after h hx hpar hLk.closed
      (X := fun y => (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt ps.toList args.toList y = 0)
      (n := fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
      (fun _ => Nat.le_add_right _ _)
  have hlive₁
      : ∀ y,
        Arg.fvar y ∈ args
          → ∀ X₁ : FVarId → Prop,
            (isBorrowParamAux y args pred = true)
              → (ctxOf K X₁
                (fun z => Lk.borrows.contains z = true)
                (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
                (paOf ctx'.derivedValMap)).Live y := by
    intro y ha X₁ hbp
    obtain ⟨i, hi, hnt⟩ := hargK y ha
    obtain ⟨j, hj, hl, -⟩ :=
      ctxOf_live (X := X₁) (pa := paOf ctx'.derivedValMap)
        (B := fun z => Lk.borrows.contains z = true)
        (n := fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
        hi hnt
        (fun hk => by
          by_cases hb : Lk.borrows.contains y = true
          · exact .inl hb
          · refine .inr ?_
            by_cases hv : Lk.vars.contains y = true
            · rw [ownCount_eq hv (by simpa using hb)]; omega
            · have hp : (ctx'.varMap.get! y).isPossibleRef = true :=
                (hinfo y i hi).possRef.2 (by simp [hk])
              have : decAmt ctx' Lk args pred y = 1 := by
                unfold decAmt; rw [ite_eq_left ⟨hp, ha, hbp, by simpa using hv, by simpa using hb⟩]
              omega)
    exact ⟨j, hj, hl⟩
  have hbal : BorrowArgsLive
      (ctxOf K
        (fun y => (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt ps.toList args.toList y = 0)
        (fun z => Lk.borrows.contains z = true)
        (fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
        (paOf ctx'.derivedValMap))
      ps.toList args.toList := by
    refine borrowArgsLive_of fun p a hpa hb => ?_
    obtain ⟨i, hi, hp, ha⟩ := zip_idx hpa
    rcases Arg.impure_cases a with rfl | ⟨y, rfl⟩
    · trivial
    · exact hlive₁ y (Arg.mem_of_getElem! ha) _
        ((isBorrowParamAux_iff y args pred).2 ⟨i, hi, ha, by rw [← hpred]; simp [hp, hb]⟩)
  have hfit' : ArgsFit
      (ctxOf K
        (fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
        (B₀ Lk x)
        (fun z => ownCount ((useArgsF ctx' args Lk).erase x) z + incAmt ctx' Lk args pred z)
        (paOf ctx.derivedValMap))
      ps.toList args.toList := by
    refine argsFit_transfer hfit fun y hy i hi => ?_
    obtain ⟨iK, hiK, hty⟩ := toRc_some hi
    obtain ⟨i', hi', hnt⟩ := hargK y (Array.mem_toList_iff.1 hy)
    rw [hiK] at hi'
    cases hi'
    obtain ⟨j, hj, -, hjty, -⟩ :=
      ctxOf_live
        (X := fun z => E z ∧ incAmt ctx' Lk args pred z = 0)
        (pa := paOf ctx.derivedValMap) (B := B₀ Lk x)
        (n := fun z => ownCount ((useArgsF ctx' args Lk).erase x) z + incAmt ctx' Lk args pred z)
        hiK hnt
        (fun hk => by
          rcases hu.arg_live hx hiK hk (Array.mem_toList_iff.1 hy) with h | h
          · exact .inl h
          · exact .inr (by omega))
    exact ⟨j, hj, by rw [hjty, hty]⟩
  have hpost : RcTyped S retTy rl? J
      (ctxOf (letK R K x ty v)
        (fun _ => False)
        (fun z => (Lk.addVar x).borrows.contains z = true)
        (fun z => ownCount (Lk.addVar x) z + decUpTo ctx' Lk args pred args.size z)
        (paOf ctx'.derivedValMap))
      (addDecAfterFullAppF ctx' Lk args ps k₁) := by
    subst hpred
    refine rc_decs h' hK'
      (fun y hy => ?_)
      (fun X n hn => wf_ge h' (fun z hz p hp => mem_addVar x (hLk.closed z hz p hp)) X n hn)
      args.size (Nat.le_refl _) _ k₁ ?_
    · unfold decAmt at hy
      split at hy
      · rename_i hc
        obtain ⟨-, ha, -, hv, hb⟩ := hc
        obtain ⟨i, hi, -⟩ := hargK y ha
        have hyx := ne_of_some hx hi
        have hi' : letK R K x ty v y = some i := by rw [letK, KCtx.bind_ne _ _ _ _ _ hyx]; exact hi
        refine ⟨
          i,
          hi',
          fun hk => ?_,
          by rw [ownCount_addVar_ne _ hyx, ownCount_of_not_vars hv],
          by rw [addVar_borrows, hb]; simp
        ⟩
        rw [hLk.uc y (h'.pers y i hi' hk)] at hb
        cases hb
      · cases hy
    · refine (ctxOf_congr fun z i hz =>
          ⟨fun _ => ⟨Iff.rfl, rfl, fun _ => rfl, fun _ _ => ?_⟩, fun _ => rfl⟩)
        ▸ hk₁
      rw [hv]
      exact ⟨
        fun h =>
          (nextExcl_call (v := .fap f args hh) trivial
            (fun _ _ _ h => by cases h)
            (fun _ _ _ _ _ h => by cases h)
            h).elim,
        fun h => h.1.elim
      ⟩
  have hwf₂ :=
    wf_ge h'
      (fun z hz p hp => mem_addVar x (hLk.closed z hz p hp))
      (fun _ => False)
      (fun z => ownCount (Lk.addVar x) z + decUpTo ctx' Lk args pred args.size z)
      (fun _ => Nat.le_add_right _ _)
  have hxa : Arg.fvar x ∉ args := fun ha => by
    obtain ⟨i, hi, -⟩ := hargK x ha; rw [hx] at hi; cases hi
  have hoff
      : ∀ z i,
        K z = some i
          → DropCond i False (Lk.borrows.contains z = true)
            (ownCount Lk z + decAmt ctx' Lk args pred z) (paOf ctx'.derivedValMap z) False
            ((Lk.addVar x).borrows.contains z = true)
            (ownCount (Lk.addVar x) z + decUpTo ctx' Lk args pred args.size z)
            (paOf ctx'.derivedValMap z) := by
    intro z i hz
    rw [addVar_borrows, ownCount_addVar_ne _ (ne_of_some hx hz), decUpTo_size]
    exact DropCond.of_eq fun _ _ h => h
  have hdx : decUpTo ctx' Lk args pred args.size x = 0 := by rw [decUpTo_size, hdec0 x hxa]
  subst hv
  rcases borrowedValue_fap Lk x f args hh with ⟨hnd, hbv⟩ | ⟨hd, hb, fB, hmem, hbv⟩
  · rw [hbv]
    have hnb : Lk.borrows.contains x = false := by
      by_cases hdf : DerivableName f
      · rcases Bool.eq_false_or_eq_true (Lk.borrows.contains x) with hb | hb
        · exact absurd ⟨hdf, hb⟩ hnd
        · exact hb
      · refine LetCtxFacts.not_borrowed h h' hx hf' hLk ?_ (fun _ h => by cases h; exact hne rfl)
        simp only [LetValue.derivedArgs?, fapDerivedArgs?_none hdf]
    refine RcTyped.let_ (ctxOf_none hx)
      (LetTyped.fap hne hder hpsS hrt hty1 hty2 hsz hfit' hcw hwf₁ hbal) ?_ hwf₂ hpost
    rw [ctxOf_unexcl]
    exact let_bind_drops hx (Xx := False) (Bx := False) (nx := 1) (pax := [])
      (fun _ => ⟨rcKind_fap hne, not_false, by omega, rfl, by simp⟩)
      (fun i _ =>
        DropCond.fresh' (by rw [addVar_borrows, hnb]; simp)
          (by rw [hdx, ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, hnb])]) id)
      hoff
  · rw [hbv]
    obtain ⟨psB, hpsB, hmap⟩ := hS.borrowed f fB hmem ps hpsS
    have hmap' : ps.toList.map pbt = psB.toList.map pbt := hmap.symm
    have hretB : S.ret fB = some rt := (hS.ret f fB hmem).trans hrt
    obtain ⟨idxs, hidx, hq1, hq2⟩ := derived_idx hmem args
    have hderB : borrowedDerived fB = some idxs := (hS.derived fB).trans hidx
    have hszB : psB.size = args.size := by
      have := congrArg List.length hmap
      simp only [List.length_map, Array.length_toList] at this
      rw [this, hsz]
    have hxD : x ∈ ctx'.derivedValMap := by
      rcases hLk.borrowable x hb with hm | ⟨p, hp⟩
      · rcases (huc' x).1 hm with hm | ⟨-, f', hf'⟩
        · obtain ⟨-, -, i, hi, -⟩ := h.uc x hm; rw [hx] at hi; cases hi
        · cases hf'; exact absurd rfl hne
      · exact (h'.dm_child p x hp).1
    have hqs : paOf ctx'.derivedValMap x = K.refParents ((fapDerivedArgs? f args).getD []) :=
      hparx hxD
    have hmemq : ∀ (q : FVarId) (i : Nat), args[i]? = some (Arg.fvar q) → Arg.fvar q ∈ args :=
      fun q i h => Arg.mem_of_getElem! (getElem!_fvar.2 h)
    refine RcTyped.let_ (ctxOf_none hx)
      (LetTyped.fapDerived (ps := psB) (qs := K.refParents ((fapDerivedArgs? f args).getD [])) hne
        hderB hpsB hretB hty1 hty2 hszB (argsFit_congr hmap' hfit')
        (by rwa [RcCtx.consumeArgsWith_eq, ← ownedCallArgs_congr hmap', ← RcCtx.consumeArgsWith_eq])
        hwf₁ (borrowArgsLive_congr hmap' hbal)
        (fun q hq => ?_)
        (fun i hi q hai => ?_))
      ?_ hwf₂ hpost
    · obtain ⟨hqys, hqk⟩ := List.mem_filter.1 hq
      obtain ⟨i, hi, hai⟩ := hq1 q hqys
      obtain ⟨iq, hiq, hnt⟩ := hargK q (hmemq q i hai)
      rw [hiq] at hqk
      have hknr : iq.kind ≠ .nonref := by simpa using hqk
      have hm : Lk.Mem q :=
        hLk.closed x hb q (by
          have : q ∈ paOf ctx'.derivedValMap x := by rw [hqs]; exact hq
          simpa [paOf] using this)
      obtain ⟨j, hj, -, -, -, hjo, hjp, -⟩ :=
        ctxOf_live
          (X := fun y =>
            (E y ∧ incAmt ctx' Lk args pred y = 0) ∧ ownedCnt ps.toList args.toList y = 0)
          (pa := paOf ctx'.derivedValMap)
          (B := fun z => Lk.borrows.contains z = true)
          (n := fun z => ownCount Lk z + decAmt ctx' Lk args pred z)
          hiq hnt
          (fun _ => by
            by_cases hb' : Lk.borrows.contains q = true
            · exact .inl hb'
            · have hv : Lk.vars.contains q = true := by
                rcases hm with hm | hm; exact hm; exact absurd hm hb'
              exact .inr (by rw [ownCount_eq hv (by simpa using hb')]; omega))
      refine ⟨i, hi, hai, j, hj, ?_⟩
      unfold VarInfo.IsRef
      cases hk : iq.kind with
      | nonref => exact absurd hk hknr
      | token => exact absurd hk hnt
      | obj => obtain ⟨_, _, _, hmo⟩ := hjo hk; rw [hmo]; trivial
      | persistent => rw [hjp hk]; trivial
    · have hqys := hq2 i hi q hai
      obtain ⟨iq, hiq, -⟩ := hargK q (hmemq q i hai)
      by_cases hk : iq.kind = .nonref
      · exact .inr ⟨_, ctxOf_nonref hiq hk, rfl⟩
      · exact .inl (List.mem_filter.2 ⟨hqys, by simp [hiq, hk]⟩)
    · rw [ctxOf_unexcl]
      exact let_bind_drops hx (Xx := False) (Bx := True) (nx := 0)
        (pax := K.refParents ((fapDerivedArgs? f args).getD []))
        (fun _ => ⟨rcKind_fap hne, trivial, rfl, rfl, rfl⟩)
        (fun i _ =>
          DropCond.borrowed (by rw [addVar_borrows]; exact hb)
            (by rw [hdx, ownCount_of_borrows (by rw [addVar_borrows]; exact hb)]) hqs)
        hoff

/-! ## Instructions that consume nothing -/

theorem typed_weaken
    (h : CtxInv R ctx K) (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, Lk.Mem p)
    {L : LiveVars} (hB : ∀ z, B₀ Lk x z → L.borrows.contains z = true)
    (hvars : ∀ z, z ≠ x → Lk.vars.contains z = true → L.vars.contains z = true)
    (hnew : ∀ z,
      L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false)
    {k : Code .impure}
    (hk : RcTyped S retTy rl? J (ctxOf K E (B₀ Lk x) (ownCount L) (paOf ctx.derivedValMap)) k)
    : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) k :=
  RcTyped.weaken (canon_weaken_borrows hB) (wf_B₀ h hx hpar hclosed hvars hnew) hk

/-- The live variables before an instruction that only reads `y`, and after it. -/
structure ReadFacts (x : FVarId) (L Lk L₂ : LiveVars) : Prop where
  borrows : ∀ z, B₀ Lk x z → L.borrows.contains z = true
  vars : ∀ z, z ≠ x → Lk.vars.contains z = true → L.vars.contains z = true
  new : ∀ z, L.borrows.contains z = true → Lk.borrows.contains z = true ∨ Lk.vars.contains z = false
  own : ∀ z, z ≠ x → ownCount L z = ownCount L₂ z
  borrows₂ : ∀ z, L₂.borrows.contains z = Lk.borrows.contains z
  closed₂ : ∀ z, Lk.Mem z → L₂.Mem z

theorem readFacts_none (x : FVarId) (Lk : LiveVars)
    : ReadFacts x (Lk.erase x) Lk (Lk.addVar x) where
  borrows z hz := (erase_borrows _ _ _).2 ⟨hz.2, hz.1⟩
  vars z hzx hz := (erase_vars _ _ _).2 ⟨hzx, hz⟩
  new z hz := .inl ((erase_borrows _ _ _).1 hz).2
  own z hzx := by
    rw [ownCount_addVar_ne _ hzx]
    exact ownCount_congr (by rw [erase_vars]; exact ⟨fun h => h.2, fun h => ⟨hzx, h⟩⟩)
      (by rw [erase_borrows]; exact ⟨fun h => h.2, fun h => ⟨hzx, h⟩⟩)
  borrows₂ z := by rw [addVar_borrows]
  closed₂ z hz := mem_addVar x hz

theorem readFacts_var {ctx' : Context} (x y : FVarId) (hyx : y ≠ x) (Lk : LiveVars)
    : ReadFacts x ((useVarF ctx' y Lk).erase x) Lk ((Lk.addVar x).addVar y) where
  borrows z hz := (erase_borrows _ _ _).2 ⟨hz.2, useVarF_mono _ _ _ _ hz.1⟩
  vars z hzx hz := (erase_vars _ _ _).2 ⟨hzx, by rw [useVarF_vars]; simp [hz]⟩
  new z hz := by
    rcases useVarF_new ctx' y Lk z ((erase_borrows _ _ _).1 hz).2 with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  own z hzx := by
    by_cases hzy : z = y
    · subst hzy
      refine ownCount_congr ?_ ?_
      · rw [erase_vars, useVarF_vars, addVar_vars]; simp [hzx]
      · rw [erase_borrows, addVar_borrows, addVar_borrows]
        refine ⟨fun h => ?_, fun h => ⟨hzx, useVarF_mono _ _ _ _ h⟩⟩
        rcases useVarF_new ctx' z Lk z h.2 with h' | ⟨-, h', -⟩
        · exact h'
        · exact absurd rfl h'
    · rw [ownCount_addVar_ne _ hzy, ownCount_addVar_ne _ hzx]
      by_cases hb
        : (useVarF ctx' y Lk).borrows.contains z = true
          ∧ Lk.borrows.contains z = false
      · rcases useVarF_new ctx' y Lk z hb.1 with h' | ⟨h', -⟩
        · rw [hb.2] at h'; cases h'
        · rw [ownCount_of_borrows ((erase_borrows _ _ _).2 ⟨hzx, hb.1⟩), ownCount_of_not_vars h']
      · refine ownCount_congr ?_ ?_
        · rw [erase_vars, useVarF_vars]; simp [hzx, Ne.symm hzy]
        · rw [erase_borrows]
          refine ⟨fun h => ?_, fun h => ⟨hzx, useVarF_mono _ _ _ _ h⟩⟩
          rcases Bool.eq_false_or_eq_true (Lk.borrows.contains z) with h' | h'
          · exact h'
          · exact absurd ⟨h.2, h'⟩ hb
  borrows₂ z := by rw [addVar_borrows, addVar_borrows]
  closed₂ z hz := mem_addVar y (mem_addVar x hz)

theorem ReadFacts.before
    {L L₂ : LiveVars} (hr : ReadFacts x L Lk L₂)
    (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    {X : FVarId → Prop}
    : ctxOf K X (B₀ Lk x) (ownCount L) (paOf ctx.derivedValMap)
      = ctxOf K X (fun z => L₂.borrows.contains z = true) (ownCount L₂) (paOf ctx'.derivedValMap) :=
  ctxOf_congr fun z i hz =>
    have hzx := ne_of_some hx hz
    ⟨
      fun _ => ⟨
        by rw [hr.borrows₂]; exact ⟨fun h => h.1, fun h => ⟨h, hzx⟩⟩,
        hr.own z hzx,
        fun _ => by simp only [paOf, hpar z hzx],
        fun _ _ => Iff.rfl
      ⟩,
      fun _ => hr.own z hzx
    ⟩

theorem ReadFacts.typed
    (h : CtxInv R ctx K) (hx : K x = none)
    (hpar : ∀ z, z ≠ x → parentsOf ctx'.derivedValMap z = parentsOf ctx.derivedValMap z)
    (hclosed : ∀ z, Lk.borrows.contains z = true → ∀ p ∈ parentsOf ctx'.derivedValMap z, Lk.Mem p)
    {L L₂ : LiveVars} (hr : ReadFacts x L Lk L₂)
    {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (ctxOf K E (fun z => L₂.borrows.contains z = true) (ownCount L₂) (paOf ctx'.derivedValMap)) k)
    : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) k :=
  typed_weaken h hx hpar hclosed hr.borrows hr.vars hr.new (by rw [hr.before hx hpar]; exact hk)

/-- A `let` that consumes nothing. -/
theorem typed_simple
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {L L₂ : LiveVars} (hr : ReadFacts x L Lk L₂)
    (hpre : LetValue.RcPre S K ty v)
    {m : Mode} {X : FVarId → Prop} {Xx : Prop}
    (hlt : LetTyped S
      (ctxOf K E (fun z => L₂.borrows.contains z = true) (ownCount L₂) (paOf ctx'.derivedValMap)) x
      ty v
      ((ctxOf K X
        (fun z => L₂.borrows.contains z = true)
        (ownCount L₂) (paOf ctx'.derivedValMap)).bind x ty m (LetValue.ctor? v)))
    (hm : ty.isPossibleRef = true
      → ModeMatch m (LetValue.rcKind v) Xx (L₂.borrows.contains x = true) (ownCount L₂ x)
        (paOf ctx'.derivedValMap x))
    (hXx : LetValue.nextExcl E x v x → Xx)
    (hX : ∀ z i, K z = some i → LetValue.nextExcl E x v z → X z)
    {bn : Name} {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) L₂ ctx'.derivedValMap) k)
    : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) (.let ⟨x, bn, ty, v⟩ k) := by
  have h' := hf.1
  have hK' : KOk (letK R K x ty v) := hK.bindLet hpre
  obtain ⟨-, -, hpar, -, -, -⟩ := hf
  refine hr.typed h hx hpar hLk.closed
    (RcTyped.let_ (ctxOf_none hx) hlt ?_
      (canon_wf h' hK' fun z hz p hp =>
        hr.closed₂ p (hLk.closed z (by rw [← hr.borrows₂]; exact hz) p hp))
      hk)
  unfold canon
  exact let_bind_drops hx hm
    (fun i _ => DropCond.of_eq fun _ _ h => hXx h)
    (fun z i hz => DropCond.of_eq fun _ _ h => hX z i hz h)

/-- A `reset` of `y`, which is dead afterwards. -/
theorem typed_reset
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {n : Nat} {y : FVarId} {hh}
    (hv : v = .reset n y hh) (hR : R y) (hyv : Lk.vars.contains y = false)
    (hpre : LetValue.RcPre S K ty v) (hnd : ¬ LetValue.DeadEnd S K.toRc v)
    {bn : Name} {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) (Lk.addVar x) ctx'.derivedValMap) k)
    : RcTyped S retTy rl? J (canon K E ((useVarF ctx' y Lk).erase x) ctx.derivedValMap)
      (.let ⟨x, bn, ty, v⟩ k) := by
  have h' := hf.1
  have hK' : KOk (letK R K x ty v) := hK.bindLet hpre
  obtain ⟨-, -, hpar, -, -, -⟩ := hf
  have hpre' := hpre
  rw [hv] at hpre'
  obtain ⟨hty, hobj⟩ := hpre'
  obtain ⟨iy, hiy, hky, hnu⟩ :=
    hobj.resolve_right fun hn => hnd (by rw [hv]; exact KCtx.toRc_nonPtr.2 hn)
  have hyx := ne_of_some hx hiy
  have hiy' : letK R K x ty v y = some iy := by rw [letK, KCtx.bind_ne _ _ _ _ _ hyx]; exact hiy
  have hyb : Lk.borrows.contains y = false := by
    rcases Bool.eq_false_or_eq_true (Lk.borrows.contains y) with hb | hb
    · exfalso
      rcases hLk.borrowable y hb with hm | ⟨p, hp⟩
      · obtain ⟨-, -, i, hi, hu⟩ := h'.uc y hm
        rw [hiy'] at hi
        cases hi
        exact hnu hu
      · exact (h'.dm_child p y hp).2.2 hR
    · exact hb
  have hr := readFacts_var (ctx' := ctx') x y hyx Lk
  have hown₂ : ownCount ((Lk.addVar x).addVar y) y = 1 :=
    ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, addVar_borrows, hyb])
  have hxt : LetValue.rcKind v = .token := by rw [hv]; rfl
  have hxp : ty.isPossibleRef = true := by rw [hty]; rfl
  have hxk : letK R K x ty v x = some ⟨.token, ty, LetValue.ctor? v, LetValue.Unowned R K x v⟩ := by
    rw [letK, KCtx.bind_self, hxp, hxt]; rfl
  have hxb : Lk.borrows.contains x = false := by
    rcases Bool.eq_false_or_eq_true (Lk.borrows.contains x) with hb | hb
    · exact absurd rfl (hLk.noToken x _ hb hxk)
    · exact hb
  refine hr.typed h hx hpar hLk.closed ?_
  have hcons :=
    consumeN_ctxOf (K := K) (X := E)
      (B := fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
      (n := ownCount ((Lk.addVar x).addVar y)) (pa := paOf ctx'.derivedValMap) (k := 1) hiy
      (by rw [hky]; simp)
      (fun _ => ⟨by omega, .inr (by omega)⟩)
  rw [hown₂] at hcons
  subst hv
  refine RcTyped.let_ (ctxOf_none hx)
    (LetTyped.reset (m := 0) (e := decide (E y)) (b := none) hxp
      (ctxOf_owned hiy hky (by rw [addVar_borrows, addVar_borrows, hyb]; simp) (by omega))
      (by simp only [hown₂]) hcons)
    ?_ (canon_wf h' hK' fun z hz p hp => mem_addVar x (hLk.closed z hz p hp)) hk
  unfold canon
  refine let_bind_drops hx (Xx := False) (Bx := False) (nx := 1) (pax := [])
    (fun _ => ⟨rfl, rfl⟩)
    (fun i hi => ?_)
    (fun z i hz => ?_)
  · rw [KCtx.bind_self] at hi
    cases hi
    refine ⟨
      fun _ => by rw [ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, hxb])],
      fun hk => by simp [hxp, LetValue.rcKind] at hk
    ⟩
  have hzx := ne_of_some hx hz
  by_cases hzy : z = y
  · subst hzy
    refine
      ⟨fun hk => (by rw [hiy] at hz; cases hz; rw [hky] at hk; cases hk), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · intro hb; rw [addVar_borrows, hyb] at hb; cases hb
    · intro hb; rw [addVar_borrows, addVar_borrows, hyb] at hb; cases hb
    · intro hb; rw [addVar_borrows, addVar_borrows, hyb] at hb; cases hb
    · intro _ _
      refine ⟨
        by
          simp only [upd, ite_true]
          rw [ownCount_of_not_vars (by simp [addVar_vars, Ne.symm hzx, hyv])],
        ?_
      ⟩
      intro hn
      simp [upd] at hn
  · simp only [upd_ne _ _ hzy, addVar_borrows]
    rw [ownCount_addVar_ne _ hzy]
    refine DropCond.of_eq fun _ _ hE => ?_
    rcases hE with ⟨-, hE, -⟩ | ⟨hzx', -⟩
    · exact hE
    · exact absurd hzx' hzx

theorem isObjTy_of
    {ty : Expr} (h : ty.isPossibleRef = true ∨ ty = ImpureType.tagged ∨ ty = ImpureType.void)
    : IsObjTy ty := by
  rcases h with h | rfl | rfl
  · exact Classical.byContradiction fun h' => by rw [isPossibleRef_of_not_isObjTy h'] at h; cases h
  · simp [IsObjTy]
  · simp [IsObjTy]

theorem or_eq_right_of {P Q : Prop} (h : ¬P) : (P ∨ Q) = Q :=
  propext ⟨fun h' => h'.resolve_left h, .inr⟩

/-- A projection `x` of `y` that is owned afterwards. -/
theorem typed_oproj_owned
    (h : CtxInv R ctx K) (hK : KOk K) (hx : K x = none)
    (hf : LetCtxFacts R ctx ctx' K x v (letK R K x ty v)) (hLk : LOk ctx' (letK R K x ty v) Lk)
    {i : Nat} {y : FVarId} {hh} (hv : v = .oproj i y hh)
    (hxb : Lk.borrows.contains x = false) (hEx : ¬ E x) (hpre : LetValue.RcPre S K ty v)
    (hnd : ¬ LetValue.DeadEnd S K.toRc v)
    {bn : Name} {k : Code .impure}
    (hk : RcTyped S retTy rl? J
      (canon (letK R K x ty v) (LetValue.nextExcl E x v) ((Lk.addVar x).addVar y)
        ctx'.derivedValMap)
      k)
    : RcTyped S retTy rl? J (canon K E ((useVarF ctx' y Lk).erase x) ctx.derivedValMap)
      (.let ⟨x, bn, ty, v⟩ (addIncF ctx' x k)) := by
  have h' := hf.1
  have hK' : KOk (letK R K x ty v) := hK.bindLet hpre
  obtain ⟨-, -, hpar, -, -, -⟩ := hf
  have hpre' := hpre
  rw [hv] at hpre'
  obtain ⟨hobj, hry⟩ := hpre'
  obtain ⟨iy, hiy, hky⟩ := hry.resolve_right fun hn => hnd (by rw [hv]; exact KCtx.toRc_nonPtr.2 hn)
  have hyx := ne_of_some hx hiy
  have hiy' : letK R K x ty v y = some iy := by rw [letK, KCtx.bind_ne _ _ _ _ _ hyx]; exact hiy
  have hr := readFacts_var (ctx' := ctx') x y hyx Lk
  refine hr.typed h hx hpar hLk.closed ?_
  have hxk
      : letK R K x ty v x
        = some
          ⟨if ty.isPossibleRef then .obj else .nonref, ty, none, LetValue.Unowned R K x v⟩ := by
    rw [letK, KCtx.bind_self, hv]; rfl
  have hnt : ∀ {z iz}, letK R K x ty v z = some iz → iz.kind = .token → z ≠ x := by
    rintro z iz hz hk rfl; rw [hxk] at hz; cases hz; split at hk <;> cases hk
  have hyL : ((Lk.addVar x).addVar y).vars.contains y = true := by simp [addVar_vars]
  refine RcTyped.let_
    (Γ' :=
      (ctxOf K E
          (fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
          (ownCount ((Lk.addVar x).addVar y)) (paOf ctx'.derivedValMap)).bind x ty
        (.obj 0 false (some [y])))
    (Γ'' :=
      ctxOf (letK R K x ty v) (LetValue.nextExcl E x v)
        (fun z => z = x ∨ ((Lk.addVar x).addVar y).borrows.contains z = true)
        (upd (ownCount ((Lk.addVar x).addVar y)) x 0) (upd (paOf ctx'.derivedValMap) x [y]))
    (ctxOf_none hx) ?_ ?_ ?_ ?_
  · subst hv
    obtain ⟨j, hj, -, -, -, hjo, hjp, -⟩ :=
      ctxOf_live (X := E) (pa := paOf ctx'.derivedValMap)
        (B := fun z => ((Lk.addVar x).addVar y).borrows.contains z = true)
        (n := ownCount ((Lk.addVar x).addVar y)) hiy (by rcases hky with h | h <;> simp [h])
        (fun _ => by
          by_cases hb : ((Lk.addVar x).addVar y).borrows.contains y = true
          · exact .inl hb
          · exact .inr (by rw [ownCount_eq hyL (by simpa using hb)]; omega))
    refine LetTyped.oproj (isObjTy_of hobj) hj ?_
    unfold VarInfo.IsRef
    rcases hky with hk | hk
    · obtain ⟨_, _, _, hm⟩ := hjo hk; rw [hm]; trivial
    · rw [hjp hk]; trivial
  · subst hv
    refine let_bind_drops hx (m := .obj 0 false (some [y]))
      (Xx := LetValue.nextExcl E x (.oproj i y hh) x) (Bx := True) (nx := 0) (pax := [y])
      (fun _ => ⟨rfl, trivial, rfl, rfl, rfl⟩)
      (fun _ _ => DropCond.borrowed (.inl rfl) (by simp [upd]) (by simp [upd]))
      (fun z iz hz => ?_)
    have hzx := ne_of_some hx hz
    simp only [upd_ne _ _ hzx, or_eq_right_of hzx]
    refine DropCond.of_eq fun _ _ hE => ?_
    rcases hE with ⟨-, hE, -⟩ | ⟨hzx', -⟩
    · exact hE
    · exact absurd hzx' hzx
  · refine ctxOf_wf fun z iz hz hkz hB p hp => ?_
    by_cases hzx : z = x
    · subst hzx
      simp only [upd, ite_true, List.mem_singleton] at hp
      rw [hp]
      refine ⟨iy, hiy', by rcases hky with h | h <;> simp [h], fun _ => ?_, ?_⟩
      · by_cases hb : ((Lk.addVar z).addVar y).borrows.contains y = true
        · exact .inl (.inr hb)
        · exact .inr (by rw [upd_ne _ _ hyx, ownCount_eq hyL (by simpa using hb)]; omega)
      · exact not_ignored_of_possibleRef (hK'.possRef y iy hiy'
          (by rcases hky with h | h <;> simp [h]))
    · have hB' : Lk.borrows.contains z = true := by grind [addVar_borrows]
      have hp' : p ∈ parentsOf ctx'.derivedValMap z := by simpa [paOf, upd_ne _ _ hzx] using hp
      obtain ⟨ip, hip, hni, hntp⟩ := h'.key_of_parent hp'
      have hpx : p ≠ x := by
        have := h.key_of_parent (z := z) (by rw [← hpar z hzx]; exact hp')
        obtain ⟨_, hi, -⟩ := this
        exact ne_of_some hx hi
      refine ⟨ip, hip, hntp, fun _ => ?_, hni⟩
      have hm := hr.closed₂ p (hLk.closed z hB' p hp')
      by_cases hb : ((Lk.addVar x).addVar y).borrows.contains p = true
      · exact .inl (.inr hb)
      · have hv' : ((Lk.addVar x).addVar y).vars.contains p = true := by
          rcases hm with hm | hm; exact hm; exact absurd hm hb
        exact .inr (by rw [upd_ne _ _ hpx, ownCount_eq hv' (by simpa using hb)]; omega)
  · obtain ⟨ix, hix, -⟩ : ∃ ix, letK R K x ty v x = some ix ∧ True := ⟨_, hxk, trivial⟩
    have hixo : ix.IsObj := by rw [hxk] at hix; cases hix; exact hobj
    refine
      rc_addIncF h'.infoOk hK' hix (fun hk' => hnt hix hk' rfl) (fun _ => .inl (.inl rfl)) hixo ?_
    refine RcTyped.weaken ?_
      (canon_wf h' hK' fun z hz p hp =>
        hr.closed₂ p (hLk.closed z (by rwa [addVar_borrows, addVar_borrows] at hz) p hp))
      hk
    unfold canon
    refine ctxOf_dropsTo fun z iz hz => ?_
    by_cases hzx : z = x
    · subst hzx
      have hEz : ¬ LetValue.nextExcl E z v z := by
        rintro (⟨-, hE, -⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩⟩)
        · exact hEx hE
        · rw [hv] at h; cases h
        · rw [hv] at h; cases h
      have hn1 : ownCount ((Lk.addVar z).addVar y) z = 1 :=
        ownCount_eq (by simp [addVar_vars]) (by rw [addVar_borrows, addVar_borrows, hxb])
      refine ⟨fun hk' => absurd rfl (hnt hz hk'), fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · intro hb; rw [addVar_borrows, addVar_borrows, hxb] at hb; cases hb
      · intro _ _ h0; rw [hn1] at h0; cases h0
      · intro _ _ _; refine ⟨by simp [upd, hn1], hEz⟩
      · intro h0; exact absurd (.inl rfl) h0
    · show DropCond iz _ _ _ _ _ _ _ _
      rw [upd_ne _ _ hzx, upd_ne _ _ hzx, upd_ne _ _ hzx, or_eq_right_of hzx]
      exact DropCond.of_eq fun _ _ hE => ⟨hE, fun h => absurd h hzx⟩

end

end Lean.Compiler.LCNF.ExplicitRcModel
