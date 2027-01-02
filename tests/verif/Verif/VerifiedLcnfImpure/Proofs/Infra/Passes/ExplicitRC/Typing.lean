module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Builtins
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.DerivedMap
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Canon
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Live
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Inv
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-! The output of `explicitRc` is RC-typed. -/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem ImpureType

open Classical

/-- The fresh objects of `E` are typed, never borrowed, and have no derived values. -/
def EInv (ctx : Context) (K : KCtx) (E : FVarId → Prop) : Prop :=
  ∀ x,
    E x
      → (K x).isSome ∧ x ∉ ctx.unconditionalBorrows ∧ parentsOf ctx.derivedValMap x = #[]
        ∧ childrenOf ctx.derivedValMap x = []

/-- The result of the pass on `c`. -/
structure CodeOk
    (S : Sigs) (retTy : Expr) (rl? : Option ResultLayout)
    (ctx : Context) (K : KCtx) (E : FVarId → Prop) (JK : JPreCtx)
    (J : RcJCtx) (c c' : Code .impure) (L : LiveVars)
    : Prop where
  live : ∀ x, L.vars.contains x = true ↔ Code.LiveIn JK.live c x
  lok : LOk ctx K L
  jumps
    : ∀ j jp Lj,
      JK j = some jp → ctx.jpLiveVarMap.get? j = some Lj → Code.JumpsTo c j
        → ∀ x, Lj.Mem x → L.Mem x
  typed : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) c'

/-- The signatures of the callees, as the pass reads them. -/
structure SigOk (S : Sigs) (sp : Name → Array (Param .impure)) : Prop where
  params : ∀ f ps, S.params f = some ps → sp f = ps
  borrowed
    : ∀ f fB,
      (f, fB) ∈ borrowedVariants
        → ∀ ps,
          S.params f = some ps
            → ∃ psB,
              S.params fB = some psB
                ∧ psB.toList.map (fun p => (p.borrow, p.type))
                  = ps.toList.map (fun p => (p.borrow, p.type))
  ret : ∀ f fB, (f, fB) ∈ borrowedVariants → S.ret fB = S.ret f
  derived : ∀ f, borrowedDerived f = borrowedDerived f
  builtins : S.BuiltinsAgree

theorem treeMap_get!_of_get?
    {α : Type} [Inhabited α]
    {m : Std.TreeMap FVarId α (Name.quickCmp ·.name ·.name)} {x : FVarId} {a : α}
    (h : m.get? x = some a)
    : m.get! x = a := by
  grind

theorem CtxInv.info
    {R : FVarId → Prop} {ctx : Context} {K : KCtx} (h : CtxInv R ctx K)
    {x : FVarId} {i : KInfo} (hx : K x = some i)
    : VarInfoOk i (ctx.varMap.get! x) := by
  obtain ⟨vi, hvi, hok⟩ := h.vm x i hx
  rw [treeMap_get!_of_get? hvi]
  exact hok

theorem noOwned_ctxOf
    {K : KCtx} {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId}
    (h : ∀ y i, K y = some i → (i.kind = .obj ∨ i.kind = .token) → n y = 0)
    : (ctxOf K X B n pa).NoOwned := by
  intro y j hj
  obtain ⟨i, hi, -, -⟩ := ctxOf_ty hj
  cases hk : i.kind with
  | nonref => rw [ctxOf_nonref hi hk] at hj; cases hj; trivial
  | persistent => rw [ctxOf_persistent hi hk] at hj; cases hj; trivial
  | token => rw [ctxOf_token hi hk, h y i hi (.inr hk)] at hj; simp at hj
  | obj =>
    by_cases hB : B y
    · rw [ctxOf_borrowed hi hk hB] at hj; cases hj; exact h y i hi (.inl hk)
    · rw [ctxOf_dead hi hk hB (h y i hi (.inl hk))] at hj; cases hj

theorem KOk.nonref_of_scalar
    {K : KCtx} (hK : KOk K) {x : FVarId} {i : KInfo} (hx : K x = some i) (h : ¬ IsObjTy i.ty)
    : i.kind = .nonref := by
  refine Classical.byContradiction fun hk => ?_
  have := hK.possRef x i hx hk
  rw [isPossibleRef_of_not_isObjTy h] at this
  cases this

theorem KOk.isObj
    {K : KCtx} (hK : KOk K) {x : FVarId} {i : KInfo} (hx : K x = some i) (hk : i.kind ≠ .nonref)
    : i.IsObj :=
  .inl (hK.possRef x i hx hk)

theorem rc_ret
    {S : Sigs} {retTy : Expr} {rl? : Option ResultLayout} {J : RcJCtx} {K : KCtx}
    {X B : FVarId → Prop} {n : FVarId → Nat}
    {pa : FVarId → List FVarId} {x : FVarId} {i : KInfo} (hx : K x = some i) (hnt : i.kind ≠ .token)
    (hty1 : IsObjTy i.ty ↔ IsObjTy retTy) (hn : i.kind = .obj → n x = 1)
    (hz : ∀ y j, K y = some j → (j.kind = .obj ∨ j.kind = .token) → y ≠ x → n y = 0)
    : RcTyped S retTy rl? J (ctxOf K X B n pa) (.return x) := by
  have hc :=
    consumeN_ctxOf (X := X) (B := B) (n := n) (pa := pa) (k := 1) hx hnt
      (fun hk => ⟨by rw [hn hk]; exact Nat.le_refl 1, .inr (by rw [hn hk]; omega)⟩)
  obtain ⟨j, hj⟩ : ∃ j, ctxOf K X B n pa x = some j ∧ j.ty = i.ty := by
    obtain ⟨j, hj⟩ :=
      Option.isSome_iff_exists.1 (show (ctxOf K X B n pa x).isSome by
        cases hk : i.kind with
        | token => exact absurd hk hnt
        | nonref => simp [ctxOf_nonref hx hk]
        | persistent => simp [ctxOf_persistent hx hk]
        | obj =>
          by_cases hB : B x
          · simp [ctxOf_borrowed hx hk hB]
          · simp [ctxOf_owned (n := n) (X := X) (pa := pa) hx hk hB (by rw [hn hk]; omega)])
    obtain ⟨i', hi', hty, -⟩ := ctxOf_ty hj
    rw [hx] at hi'
    cases hi'
    exact ⟨j, hj, hty⟩
  refine RcTyped.ret hj.1 (hj.2 ▸ hty1) hc ?_
  refine noOwned_ctxOf fun y j hy hk => ?_
  by_cases hyx : y = x
  · subst hyx
    rw [hx] at hy
    cases hy
    rcases hk with hk | hk
    · simp [hn hk]
    · exact absurd hk hnt
  · rw [upd_ne _ _ hyx]; exact hz y j hy hk hyx

section

variable
  {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}
  {sp : Name → Array (Param .impure)}
  {jpp : FVarId → Array (Param .impure)} {ctx : Context} {K : KCtx} {E : FVarId → Prop}
  {JK : JPreCtx} {J : RcJCtx}

theorem canon_live
    (_hK : KOk K)
    {L : LiveVars} {p : FVarId} {jp : KInfo}
    (hp : K p = some jp) (ht : jp.kind ≠ .token) (hm : L.Mem p)
    : ∃ j, canon K E L ctx.derivedValMap p = some j ∧ j.IsLive ∧ j.ty = jp.ty := by
  unfold canon
  cases hk : jp.kind with
  | token => exact absurd hk ht
  | nonref => exact ⟨_, ctxOf_nonref hp hk, trivial, rfl⟩
  | persistent => exact ⟨_, ctxOf_persistent hp hk, trivial, rfl⟩
  | obj =>
    by_cases hB : L.borrows.contains p = true
    · exact ⟨_, ctxOf_borrowed hp hk hB, trivial, rfl⟩
    · have hv : L.vars.contains p = true := by rcases hm with hm | hm; exact hm; exact absurd hm hB
      exact ⟨_, ctxOf_owned hp hk hB (by simp [ownCount, hv, hB]), trivial, rfl⟩

theorem canon_wf
    (h : CtxInv R ctx K) (hK : KOk K)
    {L : LiveVars}
    (hc : ∀ z, L.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, L.Mem p)
    : (canon K E L ctx.derivedValMap).WF := by
  intro x i n e ps hx hm p hp
  obtain ⟨ix, hix, -, -⟩ := ctxOf_ty hx
  have hB : L.borrows.contains x = true := by
    unfold canon at hx
    cases hk : ix.kind with
    | nonref => rw [ctxOf_nonref hix hk] at hx; cases hx; cases hm
    | persistent => rw [ctxOf_persistent hix hk] at hx; cases hx; cases hm
    | token => rw [ctxOf_token hix hk] at hx; split at hx <;> cases hx; cases hm
    | obj =>
      refine Classical.byContradiction fun hB => ?_
      by_cases hn : 0 < ownCount L x
      · rw [ctxOf_owned hix hk hB hn] at hx; cases hx; cases hm
      · rw [ctxOf_dead hix hk hB (by omega)] at hx; cases hx
  have hps : ps = paOf ctx.derivedValMap x := by
    unfold canon at hx
    cases hk : ix.kind with
    | nonref => rw [ctxOf_nonref hix hk] at hx; cases hx; cases hm
    | persistent => rw [ctxOf_persistent hix hk] at hx; cases hx; cases hm
    | token => rw [ctxOf_token hix hk] at hx; split at hx <;> cases hx; cases hm
    | obj => rw [ctxOf_borrowed hix hk hB] at hx; cases hx; cases hm; rfl
  subst hps
  have hp' : p ∈ parentsOf ctx.derivedValMap x := by simpa [paOf] using hp
  have hD := parentsOf_key hp'
  have hpar := hc x hB
  obtain ⟨jp, hjp, hni, hnt⟩ := h.dm_parents x p hD hp'
  obtain ⟨j, hj, hl, hty⟩ := canon_live (E := E) hK hjp hnt (hpar p hp')
  exact ⟨j, hj, hl, hty ▸ hni⟩

def _root_.Lean.Compiler.LCNF.LiveVars.addVar (L : LiveVars) (x : FVarId) : LiveVars := {
  L with
  vars := L.vars.insert x
}

theorem addVar_vars (L : LiveVars) (x y : FVarId)
    : (L.addVar x).vars.contains y = (x == y || L.vars.contains y) := by
  simp [LiveVars.addVar]

theorem addVar_borrows (L : LiveVars) (x : FVarId) : (L.addVar x).borrows = L.borrows := rfl

theorem ownCount_addVar_ne (L : LiveVars) {x z : FVarId} (h : z ≠ x)
    : ownCount (L.addVar x) z = ownCount L z := by
  simp [ownCount, addVar_vars, addVar_borrows, Ne.symm h, beq_iff_eq]

/-- `addDec x` on an owned variable with one reference. -/
theorem rc_addDecF
    (h : CtxInv R ctx K) (hK : KOk K)
    {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId} {x : FVarId} {i : KInfo}
    (hx : K x = some i) (hp : (ctx.varMap.get! x).isPossibleRef = true) (hkp : i.kind ≠ .persistent)
    (hn : n x = 1) (_hB : ¬ B x)
    {k : Code .impure}
    (hwf : (ctxOf K (upd X x False) B (upd n x 0) pa).WF)
    (hk : RcTyped S retTy rl? J (ctxOf K (upd X x False) B (upd n x 0) pa) k)
    : RcTyped S retTy rl? J (ctxOf K X B n pa) (addDecF ctx x k) := by
  have hvi := h.info hx
  have hkind : i.kind ≠ .nonref := hvi.possRef.1 hp
  have hn' : n x - 1 = 0 := by omega
  rw [← hn'] at hwf hk
  unfold addDecF
  dsimp only
  split
  · rename_i c hc
    obtain ⟨hcr, c', hic, hcr', hsz⟩ := hvi.ctor c hc hp
    rw [ite_eq_left hcr]
    refine rc_dec hx
      (fun ht => by rw [(hvi.token ht).2.1] at hc; cases hc)
      (fun _ => ⟨by omega, .inr (by omega)⟩)
      (fun hk' => absurd hk' hkind)
      (fun hpe => ?_)
      (fun _ => .inr ⟨c', hic, hcr'⟩)
      (fun _ => hK.isObj hx hkind)
      (fun s hs => ⟨c', hic, hcr', by cases hs; exact hsz⟩)
      hwf hk
    rcases hvi.persistent hpe with h' | h' <;> simp_all
  · rename_i hc
    refine rc_dec hx
      (fun ht => ⟨hn, by simp [(hvi.token ht).1], rfl⟩)
      (fun _ => ⟨by omega, .inr (by omega)⟩)
      (fun hk' => absurd hk' hkind)
      (fun hpe => ?_)
      (fun hc' => hvi.defRef (by simpa using hc'))
      (fun _ => hK.isObj hx hkind)
      (fun s hs => by cases hs)
      hwf hk
    rcases hvi.persistent hpe with h' | h' <;> simp_all

/-- `addDecIfNeeded x` releases `x` if it is owned and dead. -/
theorem rc_decIfNeeded
    (h : CtxInv R ctx K) (hK : KOk K)
    {L : LiveVars}
    (hpre : ∀ z, L.borrows.contains z = true → ∀ p ∈ parentsOf ctx.derivedValMap z, L.Mem p)
    (huc : ∀ z ∈ ctx.unconditionalBorrows, L.borrows.contains z = true)
    (hperm : ∀ z i, K z = some i → i.kind = .persistent → z ∈ ctx.unconditionalBorrows)
    {x : FVarId} {i : KInfo} (hx : K x = some i)
    {k : Code .impure} (hk : RcTyped S retTy rl? J (canon K E L ctx.derivedValMap) k)
    : RcTyped S retTy rl? J (canon K E (L.addVar x) ctx.derivedValMap) (addDecIfNeededF ctx L x k) := by
  have hvi := h.info hx
  unfold addDecIfNeededF
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hp, hb⟩, hv⟩ := hc
    have hkind : i.kind ≠ .nonref := hvi.possRef.1 hp
    have hkp : i.kind ≠ .persistent := fun hk' => by rw [huc x (hperm x i hx hk')] at hb; cases hb
    have hcanon
        : canon K E L ctx.derivedValMap
          = ctxOf K (upd E x False)
            (fun z => (L.addVar x).borrows.contains z = true)
            (upd (ownCount (L.addVar x)) x 0) (paOf ctx.derivedValMap) := by
      unfold canon
      refine ctxOf_congr fun z j hz => ?_
      by_cases hzx : z = x
      · subst hzx
        have h0 : ownCount L z = 0 := by simp [ownCount, hv]
        simp_all [addVar_borrows]
      · simp [upd_ne _ _ hzx, ownCount_addVar_ne _ hzx, addVar_borrows]
    rw [hcanon] at hk
    have hwf := canon_wf (E := E) h hK hpre
    rw [hcanon] at hwf
    unfold canon
    exact rc_addDecF h hK hx hp hkp (by simp [ownCount, addVar_vars, addVar_borrows, hb])
      (by simp [addVar_borrows, hb]) hwf hk
  · rename_i hc
    have hcanon : canon K E (L.addVar x) ctx.derivedValMap = canon K E L ctx.derivedValMap := by
      unfold canon
      refine ctxOf_congr fun z j hz => ?_
      by_cases hzx : z = x
      · subst hzx
        rw [hx] at hz
        cases hz
        have hown
            : ∀ hk : i.kind = .obj ∨ i.kind = .token, ownCount (L.addVar z) z = ownCount L z := by
          intro hk
          have hp : (ctx.varMap.get! z).isPossibleRef = true :=
            hvi.possRef.2 (by rcases hk with hk | hk <;> simp [hk])
          simp only [hp, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', not_and,
              Bool.not_eq_false]
            at hc
          by_cases hb : L.borrows.contains z = true
          · simp [ownCount, hb, addVar_borrows]
          · have hv := hc (by simpa using hb)
            simp [ownCount, hv, addVar_vars, addVar_borrows]
        exact ⟨
          fun hk => ⟨by rw [addVar_borrows], hown (.inl hk), fun _ => rfl, fun _ _ => Iff.rfl⟩,
          fun hk => hown (.inr hk)
        ⟩
      · simp [ownCount_addVar_ne _ hzx, addVar_borrows]
    rw [hcanon]
    exact hk

/-! ## Increments before an instruction -/

/-- The number of increments that `addIncBefore` inserts for `y`. -/
noncomputable def incAmt
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool) (y : FVarId)
    : Nat :=
  if (ctx.varMap.get! y).isPossibleRef = true ∧ Arg.fvar y ∈ args then
    if L.vars.contains y = true ∨ L.borrows.contains y = true
        ∨ isBorrowParamAux y args pred = true then
      getNumConsumptions y args pred
    else
      getNumConsumptions y args pred - 1
  else
    0

/-- The increments of `addIncBefore` for the first `m` arguments. -/
noncomputable def incUpTo
    (ctx : Context) (L : LiveVars) (args : Array (Arg .impure)) (pred : Nat → Bool) (m : Nat)
    (y : FVarId)
    : Nat :=
  if ∃ j < m, isFirstOcc args j = true ∧ args[j]! = .fvar y then incAmt ctx L args pred y else 0

/-- What the pass records about the variables of `K`. -/
def InfoOk (ctx : Context) (K : KCtx) : Prop :=
  ∀ y i, K y = some i → VarInfoOk i (ctx.varMap.get! y)

theorem CtxInv.infoOk (h : CtxInv R ctx K) : InfoOk ctx K := fun _ _ hy => h.info hy

theorem rc_addIncF
    {X B : FVarId → Prop} {n : FVarId → Nat} {pa : FVarId → List FVarId}
    (h : InfoOk ctx K) (_hK : KOk K)
    {x : FVarId} {i : KInfo} (hx : K x = some i) (hnt : i.kind ≠ .token)
    (hobj : i.kind = .obj → B x ∨ 0 < n x) (hobjty : i.IsObj)
    {m : Nat} {k : Code .impure}
    (hk : RcTyped S retTy rl? J (ctxOf K (fun z => X z ∧ (z = x → m = 0)) B (upd n x (n x + m)) pa) k)
    : RcTyped S retTy rl? J (ctxOf K X B n pa) (addIncF ctx x k m) := by
  have hvi := h _ _ hx
  unfold addIncF
  split
  · rename_i hm
    simp only [beq_iff_eq] at hm
    subst hm
    simpa using hk
  · rename_i hm
    simp only [beq_iff_eq] at hm
    dsimp only
    have : ctxOf K (fun z => X z ∧ (z = x → m = 0)) B (upd n x (n x + m)) pa
        = ctxOf K (upd X x False) B (upd n x (n x + m)) pa := by
      refine ctxOf_congr fun z j hz =>
        ⟨fun _ => ⟨Iff.rfl, rfl, fun _ => rfl, fun _ _ => ?_⟩, fun _ => rfl⟩
      grind [upd]
    rw [this] at hk
    exact rc_inc hx hnt hobj
      (fun hk' => by simp [hvi.nonrefDef hk'])
      (fun hpe => by rcases hvi.persistent hpe with h' | h' <;> simp_all)
      (fun hc => hvi.defRef (by simpa using hc))
      hobjty (Nat.pos_of_ne_zero hm) hk

theorem nat_all_iff (p : Nat → Bool)
    : ∀ i : Nat, (i.all fun j _ => p j) = true ↔ ∀ j < i, p j = true
  | 0 => by simp
  | i + 1 => by
    rw [Nat.all_succ, Bool.and_eq_true, nat_all_iff p i]
    constructor
    · grind
    · intro h; exact ⟨fun j hj => h j (by omega), h i (by omega)⟩

theorem arg_beq_iff : ∀ (a b : Arg .impure), (a == b) = true ↔ a = b := by
  intro a b
  rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩ <;> rcases Arg.impure_cases b with rfl | ⟨y, rfl⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have : (Arg.erased == (Arg.fvar y : Arg .impure)) = false := rfl
    rw [this]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · have : ((Arg.fvar x : Arg .impure) == Arg.erased) = false := rfl
    rw [this]
    exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · show (x == y) = true ↔ _
    rw [beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, fun h => by cases h; rfl⟩

theorem isFirstOcc_iff {args : Array (Arg .impure)} {i : Nat}
    : isFirstOcc args i = true ↔ ∀ j < i, args[j]! ≠ args[i]! := by
  unfold isFirstOcc
  rw [nat_all_iff (fun j => args[j]! != args[i]!)]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, arg_beq_iff]

theorem exists_firstOcc {args : Array (Arg .impure)} {a : Arg .impure} (h : a ∈ args)
    : ∃ j < args.size, isFirstOcc args j = true ∧ args[j]! = a := by
  obtain ⟨i, hi, hia⟩ := Array.mem_iff_getElem.1 h
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hf : isFirstOcc args i = true
    · exact ⟨i, hi, hf, by rw [getElem!_pos args i hi, hia]⟩
    · rw [isFirstOcc_iff] at hf
      simp only [not_forall, not_not] at hf
      obtain ⟨j, hj, hji⟩ := hf
      have hj' : j < args.size := by omega
      exact ih j hj hj' (by rw [← getElem!_pos args j hj', hji, getElem!_pos args i hi, hia])

theorem firstOcc_unique
    {args : Array (Arg .impure)} {i j : Nat}
    (hi : isFirstOcc args i = true) (hj : isFirstOcc args j = true) (h : args[i]! = args[j]!)
    : i = j := by
  grind [isFirstOcc_iff]

theorem incUpTo_zero (y : FVarId) {L : LiveVars} {args : Array (Arg .impure)} {pred : Nat → Bool}
    : incUpTo ctx L args pred 0 y = 0 := by
  simp [incUpTo]

theorem incUpTo_size {L : LiveVars} {args : Array (Arg .impure)} {pred : Nat → Bool} (y : FVarId)
    : incUpTo ctx L args pred args.size y = incAmt ctx L args pred y := by
  unfold incUpTo
  split
  · rfl
  · rename_i hn
    unfold incAmt
    split
    · rename_i hc
      obtain ⟨j, hj, hf, he⟩ := exists_firstOcc hc.2
      exact absurd ⟨j, hj, hf, he⟩ hn
    · rfl

theorem incUpTo_succ
    {L : LiveVars} {args : Array (Arg .impure)} {pred : Nat → Bool} {m : Nat} (z : FVarId)
    : incUpTo ctx L args pred (m + 1) z
      = incUpTo ctx L args pred m z
        + (if isFirstOcc args m = true ∧ args[m]! = .fvar z then
             incAmt ctx L args pred z
           else
             0) := by
  unfold incUpTo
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

theorem rc_addIncBeforeF
    (h : InfoOk ctx K) (hK : KOk K)
    {B : FVarId → Prop} {pa : FVarId → List FVarId} {L : LiveVars} {args : Array (Arg .impure)}
    {pred : Nat → Bool} {n₀ : FVarId → Nat}
    (hargs : ∀ y,
      Arg.fvar y ∈ args → (ctx.varMap.get! y).isPossibleRef = true
        → ∃ i, K y = some i ∧ i.kind ≠ .token ∧ (i.kind = .obj → B y ∨ 0 < n₀ y) ∧ i.IsObj)
    : ∀ (m : Nat),
      m ≤ args.size
        → ∀ (X : FVarId → Prop) (n : FVarId → Nat) (k : Code .impure),
          (∀ y, n₀ y ≤ n y)
            → RcTyped S retTy rl? J
              (ctxOf K
                (fun z => X z ∧ incUpTo ctx L args pred m z = 0)
                B
                (fun z => n z + incUpTo ctx L args pred m z)
                pa)
              k
            → RcTyped S retTy rl? J (ctxOf K X B n pa)
              ((List.range m).foldl (incStep ctx L args pred) k)
  | 0, _, X, n, k, _, hk => by simpa [incUpTo_zero] using hk
  | m + 1, hm, X, n, k, hn, hk => by
    rw [range_foldl_succ]
    have hm' : m < args.size := by omega
    have hsame
        : ∀ (hno
            : ∀ z, ¬(isFirstOcc args m = true ∧ args[m]! = .fvar z) ∨ incAmt ctx L args pred z = 0),
          RcTyped S retTy rl? J (ctxOf K X B n pa)
            ((List.range m).foldl (incStep ctx L args pred) k) := by
      intro hno
      refine rc_addIncBeforeF h hK hargs m (by omega) X n k hn ?_
      have : ∀ z, incUpTo ctx L args pred (m + 1) z = incUpTo ctx L args pred m z := by
        intro z
        rw [incUpTo_succ]
        rcases hno z with hno | hno <;> simp [hno]
      simpa only [this] using hk
    unfold incStep
    split
    · rename_i y hy
      dsimp only
      split
      · rename_i hc
        refine hsame fun z => ?_
        by_cases hz : z = y
        · subst hz
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
          rcases hc with hc | hc
          · exact .inr (by simp [incAmt, hc])
          · exact .inl fun h' => by rw [h'.1] at hc; cases hc
        · exact .inl fun h' => hz (Arg.fvar.inj (hy.symm.trans h'.2)).symm
      · rename_i hc
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
        obtain ⟨hp, hf⟩ := hc
        have hmem : Arg.fvar y ∈ args := by
          rw [← hy, getElem!_pos args m hm']; exact Array.getElem_mem hm'
        obtain ⟨i, hx, hnt, hobj, hobjty⟩ := hargs y hmem hp
        have hamt
            : (if (L.vars.contains y || L.borrows.contains y || isBorrowParamAux y args pred)
                   = true then
                 getNumConsumptions y args pred
               else
                 getNumConsumptions y args pred - 1)
              = incAmt ctx L args pred y := by
          simp [incAmt, hp, hmem, or_assoc]
        rw [hamt]
        refine rc_addIncF h hK hx hnt (fun hk' => ?_) hobjty ?_
        · grind
        refine rc_addIncBeforeF h hK hargs m (by omega) _ _ k (fun z => ?_) ?_
        · by_cases hz : z = y
          · subst hz; simp only [upd_self]; exact Nat.le_trans (hn z) (Nat.le_add_right _ _)
          · rw [upd_ne _ _ hz]; exact hn z
        · have hadd
              : ∀ z,
                incUpTo ctx L args pred (m + 1) z
                  = incUpTo ctx L args pred m z
                    + (if z = y then incAmt ctx L args pred y else 0) := by
            intro z
            rw [incUpTo_succ]
            by_cases hz : z = y
            · subst hz; rw [ite_eq_left ⟨hf, hy⟩, ite_eq_left rfl]
            · rw [ite_eq_right (fun h' => hz (Arg.fvar.inj (hy.symm.trans h'.2)).symm),
                ite_eq_right hz]
          have hz0 : incUpTo ctx L args pred m y = 0 := by
            unfold incUpTo
            rw [ite_eq_right]
            rintro ⟨j, hj, hf', he⟩
            have := firstOcc_unique hf' hf (he.trans hy.symm)
            omega
          refine (ctxOf_congr fun z j _ =>
                ⟨fun _ => ⟨Iff.rfl, ?_, fun _ => rfl, fun _ _ => ?_⟩, fun _ => ?_⟩)
              ▸ hk
            <;> by_cases hz : z = y <;> simp [hadd, hz0, hz, upd]
    · rename_i hy
      exact hsame fun z => .inl fun h' => by rw [h'.2] at hy; cases hy

/-! ## Consumption -/

/-- The number of owned positions with argument `y`. -/
noncomputable def ownedCnt : List (Param .impure) → List (Arg .impure) → FVarId → Nat
  | p :: ps, a :: as, y => (if p.borrow = false ∧ a = .fvar y then 1 else 0) + ownedCnt ps as y
  | _, _, _ => 0

/-- The number of positions with argument `y`. -/
noncomputable def allCnt : List (Arg .impure) → FVarId → Nat
  | a :: as, y => (if a = .fvar y then 1 else 0) + allCnt as y
  | [], _ => 0

theorem forIn'_id_eq
    {β : Type} (l : List Nat) (f : (a : Nat) → a ∈ l → β → Id (ForInStep β))
    (F : Nat → β → β) (hf : ∀ a ha acc, f a ha acc = pure (.yield (F a acc)))
    (init : β)
    : (forIn' l init f).run = l.foldl (fun acc a => F a acc) init := by
  have : f = fun a _ acc => pure (.yield (F a acc)) :=
    funext fun a => funext fun ha => funext fun acc => hf a ha acc
  subst this
  rw [List.forIn'_pure_yield_eq_foldl]
  exact List.foldl_attach (f := fun acc a => F a acc)

theorem toList_rco_zero (n : Nat) : (0...n).toList = List.range n := by
  rw [List.range_eq_range', List.range'_eq_toList_rco, Nat.zero_add]

theorem getNumConsumptions_eq (y : FVarId) (args : Array (Arg .impure)) (pred : Nat → Bool)
    : getNumConsumptions y args pred
      = (List.range args.size).foldl
        (fun num i => if args[i]! = .fvar y ∧ pred i = true then num + 1 else num)
        0 := by
  unfold getNumConsumptions
  simp only [Std.Rco.forIn'_eq_forIn'_toList, bind_pure]
  rw [forIn'_id_eq _ _ (fun i num => if args[i]! = .fvar y ∧ pred i = true then num + 1 else num),
    toList_rco_zero]
  intro a ha acc
  have hlt : a < args.size := by rw [toList_rco_zero] at ha; simpa using ha
  rw [getElem!_pos args a hlt]
  split <;> grind

noncomputable def cntq : List (Arg .impure) → (Nat → Bool) → FVarId → Nat
  | [], _, _ => 0
  | a :: l, q, y => (if a = .fvar y ∧ q 0 = true then 1 else 0) + cntq l (fun i => q (i + 1)) y

theorem foldl_cnt (y : FVarId)
    : ∀ (l : List (Arg .impure)) (q : Nat → Bool) (init : Nat),
      (List.range l.length).foldl
          (fun num i => if l[i]! = .fvar y ∧ q i = true then num + 1 else num)
          init
        = init + cntq l q y
  | [], _, init => by simp [cntq]
  | a :: l, q, init => by
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    rw [foldl_cnt y l (fun i => q (i + 1))]
    simp only [cntq]
    split <;> omega

theorem getNumConsumptions_all (y : FVarId) (args : Array (Arg .impure))
    : getNumConsumptions y args (fun _ => true) = allCnt args.toList y := by
  rw [getNumConsumptions_eq]
  have : ∀ (l : List (Arg .impure)) q, (∀ i, q i = true) → cntq l q y = allCnt l y := by
    intro l
    induction l with
    | nil => intro q _; rfl
    | cons a l ih => intro q hq; simp only [cntq, allCnt, hq, and_true]; rw [ih _ fun _ => rfl]
  rw [← this args.toList (fun _ => true) (fun _ => rfl)]
  have := foldl_cnt y args.toList (fun _ => true) 0
  rw [Nat.zero_add, Array.length_toList] at this
  rw [← this]
  simp only [Array.getElem!_toList]

theorem getNumConsumptions_owned
    (y : FVarId)
    (args : Array (Arg .impure)) (ps : Array (Param .impure)) (hsz : ps.size = args.size)
    : getNumConsumptions y args (fun i => !ps[i]!.borrow) = ownedCnt ps.toList args.toList y := by
  rw [getNumConsumptions_eq]
  have : ∀ (l : List (Arg .impure)) (pl : List (Param .impure)),
      pl.length = l.length → cntq l (fun i => !pl[i]!.borrow) y = ownedCnt pl l y := by
    intro l
    induction l with
    | nil => intro pl _; cases pl <;> rfl
    | cons a l ih =>
      intro pl hl
      cases pl with
      | nil => simp at hl
      | cons p pl =>
        simp only [cntq, ownedCnt, List.getElem!_cons_zero, List.getElem!_cons_succ]
        rw [ih pl (by simpa using hl)]
        congr 1
        cases p.borrow <;> simp
  rw [← this args.toList ps.toList (by simp [hsz])]
  have := foldl_cnt y args.toList (fun i => !ps.toList[i]!.borrow) 0
  rw [Nat.zero_add, Array.length_toList] at this
  rw [← this]
  simp only [Array.getElem!_toList]

theorem consumeArgs_ctxOf {B : FVarId → Prop} {pa : FVarId → List FVarId}
    : ∀ (as : List (Arg .impure)) (X : FVarId → Prop) (n : FVarId → Nat),
      (∀ y,
          0 < allCnt as y
            → ∃ i,
              K y = some i ∧ i.kind ≠ .token
                ∧ (i.kind = .obj → allCnt as y ≤ n y ∧ (B y ∨ 0 < n y)))
        → (ctxOf K X B n pa).consumeArgs as
          = some (ctxOf K (fun y => X y ∧ allCnt as y = 0) B (fun y => n y - allCnt as y) pa)
  | [], X, n, _ => by simp only [RcCtx.consumeArgs, allCnt, Nat.sub_zero, and_true]
  | a :: as, X, n, hc => by
    rcases Arg.impure_cases a with rfl | ⟨x, rfl⟩
    · simp only [RcCtx.consumeArgs, RcCtx.consumeArg, Option.bind_eq_bind, Option.bind_some]
      have hc' : ∀ y, 0 < allCnt as y → _ := fun y hy => by
        simpa [allCnt] using hc y (by simpa [allCnt] using hy)
      rw [consumeArgs_ctxOf as X n hc']
      congr 2 <;> funext y <;> simp [allCnt]
    · obtain ⟨i, hx, hnt, hobj⟩ := hc x (by simp [allCnt]; omega)
      simp only [RcCtx.consumeArgs, RcCtx.consumeArg, RcCtx.consume, Option.bind_eq_bind]
      rw [consumeN_ctxOf hx hnt
          (fun hk => ⟨by have := (hobj hk).1; simp [allCnt] at this; omega, (hobj hk).2⟩),
        Option.bind_some]
      have hc'
          : ∀ y,
            0 < allCnt as y
              → ∃ i,
                K y = some i ∧ i.kind ≠ .token
                  ∧ (i.kind = .obj
                    → allCnt as y ≤ upd n x (n x - 1) y ∧ (B y ∨ 0 < upd n x (n x - 1) y)) := by
        intro y hy
        obtain ⟨j, hj, hjt, hjo⟩ := hc y (by simp [allCnt]; omega)
        refine ⟨j, hj, hjt, fun hk => ?_⟩
        obtain ⟨h1, h2⟩ := hjo hk
        by_cases hyx : y = x
        · subst hyx
          simp only [upd_self]
          simp [allCnt] at h1
          exact ⟨by omega, h2.imp_right fun _ => by omega⟩
        · rw [upd_ne _ _ hyx]; simp [allCnt, Ne.symm hyx] at h1; exact ⟨h1, h2⟩
      rw [consumeArgs_ctxOf as _ _ hc']
      congr 2 <;> funext y <;> by_cases hyx : y = x <;> simp [allCnt, upd, hyx, @eq_comm _ x y]
        <;> omega

theorem ownedCnt_eq
    : ∀ (ps : List (Param .impure)) (as : List (Arg .impure)) (y : FVarId),
      ownedCnt ps as y = allCnt (ownedCallArgs ps as) y
  | [], _, _
  | _ :: _, [], _ =>
    rfl
  | p :: ps, a :: as, y => by
    cases hp : p.borrow <;> simp [ownedCnt, ownedCallArgs, allCnt, hp, ownedCnt_eq ps as y]

theorem consumeArgsWith_ctxOf {B : FVarId → Prop} {pa : FVarId → List FVarId}
    : ∀ (ps : List (Param .impure)) (as : List (Arg .impure)) (X : FVarId → Prop)
        (n : FVarId → Nat),
      (∀ y,
          0 < ownedCnt ps as y
            → ∃ i,
              K y = some i ∧ i.kind ≠ .token
                ∧ (i.kind = .obj → ownedCnt ps as y ≤ n y ∧ (B y ∨ 0 < n y)))
        → (ctxOf K X B n pa).consumeArgsWith ps as
          = some (ctxOf K
            (fun y => X y ∧ ownedCnt ps as y = 0)
            B
            (fun y => n y - ownedCnt ps as y)
            pa) := by
  intro ps as X n hc
  simp only [RcCtx.consumeArgsWith_eq, ownedCnt_eq] at hc ⊢
  exact consumeArgs_ctxOf _ X n hc

theorem ret_ok
    (h : CtxInv R ctx K) (hK : KOk K) (x : FVarId)
    (hpre : Code.RcPre S R retTy rl? JK K E (.return x))
    : CodeOk S retTy rl? ctx K E JK J (.return x) (codeF sp jpp ctx (.return x)).1
      (codeF sp jpp ctx (.return x)).2 := by
  obtain ⟨i, hx, hnt, hty1⟩ := hpre
  rw [codeF]
  dsimp only
  have hLok :=
    LOk.useVarF h (LOk.addBorrowsF h hK LPre.empty) (x := x) (by simp [hx])
  generalize hL : useVarF ctx x (addBorrowsF ctx {}) = L at hLok ⊢
  have hvars : ∀ y, L.vars.contains y = true ↔ y = x := by
    intro y
    rw [← hL, useVarF_vars, addBorrowsF_vars]
    have : ({} : LiveVars).vars.contains y = false := Std.HashSet.contains_empty
    rw [this, Bool.or_false, beq_iff_eq]
    exact ⟨Eq.symm, Eq.symm⟩
  have hvi := h.info hx
  refine ⟨
    fun y => by rw [hvars]; simp [Code.LiveIn],
    hLok,
    fun j _ _ _ _ hj => by simp [Code.JumpsTo] at hj,
    ?_
  ⟩
  have hown
      : ∀ y j, K y = some j → (j.kind = .obj ∨ j.kind = .token) → y ≠ x → ownCount L y = 0 := by
    intro y j _ _ hyx
    simp only [ownCount]
    rw [ite_eq_right_iff.2]
    intro ⟨hv, _⟩
    exact absurd ((hvars y).1 hv) hyx
  cases hki : i.kind with
  | token => exact absurd hki hnt
  | nonref =>
    have hp : (ctx.varMap.get! x).isPossibleRef = false := by
      cases hc : (ctx.varMap.get! x).isPossibleRef
      · rfl
      · exact absurd hki (hvi.possRef.1 hc)
    simp only [hp, Bool.false_and, Bool.false_eq_true, ↓ reduceIte]
    unfold canon
    refine RcTyped.ret
      (Γ₁ := ctxOf K E (fun x => L.borrows.contains x = true) (ownCount L) (paOf ctx.derivedValMap))
      (ctxOf_nonref hx hki) hty1 ?_ ?_
    · show RcCtx.consumeN _ x 1 = _
      rw [RcCtx.consumeN, ctxOf_nonref hx hki]
    · refine noOwned_ctxOf fun y j hy hk => ?_
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy; rcases hk with hk | hk <;> simp_all
      · exact hown y j hy hk hyx
  | obj =>
    have hp : (ctx.varMap.get! x).isPossibleRef = true := hvi.possRef.2 (by simp [hki])
    unfold canon
    by_cases hb : L.borrows.contains x = true
    · simp only [hp, hb, Bool.and_self, ↓ reduceIte, addIncF, Nat.one_ne_zero, beq_iff_eq]
      refine rc_inc hx hnt
        (fun _ => .inl hb)
        (fun hk => absurd hk (by simp [hki]))
        (fun hpe => ?_)
        (fun hc => hvi.defRef (by simpa using hc))
        (hK.isObj hx (by simp [hki])) Nat.one_pos ?_
      · rcases hvi.persistent hpe with hk | hk <;> simp_all
      · refine rc_ret hx hnt hty1 (fun _ => ?_) fun y j hy hk hyx => ?_
        · simp [ownCount, hb]
        · rw [upd_ne _ _ hyx]; exact hown y j hy hk hyx
    · simp only [hp, hb, Bool.and_false, Bool.false_eq_true, ↓ reduceIte]
      refine rc_ret hx hnt hty1 (fun _ => ?_) fun y j hy hk hyx => hown y j hy hk hyx
      simp [ownCount, (hvars x).2 rfl, hb]
  | persistent =>
    unfold canon
    have hp : (ctx.varMap.get! x).isPossibleRef = true := hvi.possRef.2 (by simp [hki])
    by_cases hb : L.borrows.contains x = true
    · simp only [hp, hb, Bool.and_self, ↓ reduceIte, addIncF, Nat.one_ne_zero, beq_iff_eq]
      refine rc_inc hx hnt
        (fun hk => by simp_all)
        (fun hk => by simp_all)
        (fun _ => by simp [hki])
        (fun hc => hvi.defRef (by simpa using hc))
        (hK.isObj hx (by simp [hki])) Nat.one_pos ?_
      refine rc_ret hx hnt hty1 (fun hk => by simp_all) fun y j hy hk hyx => ?_
      rw [upd_ne _ _ hyx]
      exact hown y j hy hk hyx
    · simp only [hp, hb, Bool.and_false, Bool.false_eq_true, ↓ reduceIte]
      exact rc_ret hx hnt hty1 (fun hk => by simp_all) fun y j hy hk hyx => hown y j hy hk hyx

theorem unreach_ok (h : CtxInv R ctx K) (hK : KOk K) (ty : Expr)
    : CodeOk S retTy rl? ctx K E JK J (.unreach ty) (codeF sp jpp ctx (.unreach ty)).1
      (codeF sp jpp ctx (.unreach ty)).2 := by
  rw [codeF]
  refine ⟨
    fun y => ?_,
    LOk.addBorrowsF h hK LPre.empty,
    fun j _ _ _ _ hj => by simp [Code.JumpsTo] at hj,
    RcTyped.unreach
  ⟩
  rw [addBorrowsF_vars]
  simp only [Code.LiveIn, iff_false]
  exact fun hy => by simp at hy

theorem useVarF_of_live
    {L : LiveVars} {x : FVarId} (h : L.vars.contains x = true)
    : useVarF ctx x L = L := by
  simp [useVarF, useVarsF, collectLastUses, Std.HashSet.mem_iff_contains.2 h]

theorem EInv.not_borrowed
    (h : CtxInv R ctx K) (hE : EInv ctx K E)
    {L : LiveVars} (hL : LOk ctx K L)
    {x : FVarId} (hx : E x)
    : L.borrows.contains x = false := by
  rcases Bool.eq_false_or_eq_true (L.borrows.contains x) with hb | hb
  · exfalso
    obtain ⟨-, hu, hp, -⟩ := hE x hx
    rcases hL.borrowable x hb with hb | ⟨p, hc⟩
    · exact hu hb
    · have := (h.dm_child p x hc).2.1
      rw [hp] at this
      simp at this
  · exact hb

theorem JInv.excl (hJ : JInv ctx K E JK J jpp) {x : FVarId} (hx : E x)
    : ∀ j ji, J j = some ji → ji.ctx x = none := by
  intro j ji hj
  have := hJ j
  split at this
  · rw [this] at hj; cases hj
  · obtain ⟨Kj, Lj, Dj, -, hJj, -, -, -, -, -, -, hEj, -⟩ := this
    rw [hJj] at hj
    cases hj
    simp only [canon]
    exact ctxOf_none (hEj x hx)

theorem canon_excl
    (h : CtxInv R ctx K) (hE : EInv ctx K E)
    {L : LiveVars} (hL : LOk ctx K L)
    {x : FVarId} {i : KInfo}
    (hx : K x = some i) (hk : i.kind = .obj) (hEx : E x) (hv : L.vars.contains x = true)
    : canon K E L ctx.derivedValMap x = some ⟨.obj 1 true none, i.ty, i.ctor?⟩ := by
  have hb := hE.not_borrowed h hL hEx
  unfold canon
  rw [ctxOf_owned hx hk (by simp [hb]) (by simp [ownCount, hv, hb])]
  simp [ownCount, hv, hb, hEx]

theorem canon_nonref
    {L : LiveVars} {x : FVarId} {i : KInfo} (hx : K x = some i) (hk : i.kind = .nonref)
    : canon K E L ctx.derivedValMap x = some ⟨.nonref, i.ty, i.ctor?⟩ := by
  unfold canon; exact ctxOf_nonref hx hk

theorem addDescendants_noChildren
    {D : DerivedValMap} {f : FVarId} (hf : childrenOf D f = [])
    (L : LiveVars) (sa : FVarId → Bool) (fuel : Nat)
    : addDescendants f D L sa fuel = L := by
  unfold addDescendants
  split
  · rfl
  · split
    · rename_i info hinfo
      rw [childrenOf_eq, hinfo] at hf
      simp only [Option.map_some, Option.getD_some] at hf
      rw [hf]
      rfl
    · rfl

theorem sset_ok
    (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp) (hE : EInv ctx K E)
    {x : FVarId} {i off : Nat} {y : FVarId} {ty : Expr} {k : Code .impure} {hh}
    (hpre : Code.RcPre S R retTy rl? JK K E (.sset x i off y ty k hh))
    (ih : CodeOk S retTy rl? ctx K E JK J k (codeF sp jpp ctx k).1 (codeF sp jpp ctx k).2)
    : CodeOk S retTy rl? ctx K E JK J (.sset x i off y ty k hh)
      (codeF sp jpp ctx (.sset x i off y ty k hh)).1
      (codeF sp jpp ctx (.sset x i off y ty k hh)).2 := by
  obtain ⟨hEx, ⟨ix, hx, hkx⟩, ⟨iy, hy, hty, htyy⟩, hsc, hlive, -⟩ := hpre
  rw [codeF]
  dsimp only
  have hv := (ih.live x).2 hlive
  rw [useVarF_of_live hv]
  refine ⟨fun z => ?_, ih.lok, fun j jp Lj h1 h2 h3 => ih.jumps j jp Lj h1 h2 h3, ?_⟩
  · rw [ih.live]; simp only [Code.LiveIn]
    constructor
    · exact .inr
    · rintro (rfl | h); exact hlive; exact h
  · have hky := hK.nonref_of_scalar hy (htyy ▸ hsc)
    exact RcTyped.sset (canon_excl h hE ih.lok hx hkx hEx hv) rfl (canon_nonref hy hky) trivial htyy
      hsc (hJ.excl hEx) ih.typed

theorem uset_ok
    (h : CtxInv R ctx K) (hK : KOk K) (hJ : JInv ctx K E JK J jpp) (hE : EInv ctx K E)
    {x : FVarId} {i : Nat} {y : FVarId} {k : Code .impure} {hh}
    (hpre : Code.RcPre S R retTy rl? JK K E (.uset x i y k hh))
    (ih : CodeOk S retTy rl? ctx K E JK J k (codeF sp jpp ctx k).1 (codeF sp jpp ctx k).2)
    : CodeOk S retTy rl? ctx K E JK J (.uset x i y k hh) (codeF sp jpp ctx (.uset x i y k hh)).1
      (codeF sp jpp ctx (.uset x i y k hh)).2 := by
  obtain ⟨hEx, ⟨ix, hx, hkx⟩, ⟨iy, hy, hty, htyy⟩, hlive, -⟩ := hpre
  rw [codeF]
  dsimp only
  have hv := (ih.live x).2 hlive
  rw [useVarF_of_live hv]
  refine ⟨fun z => ?_, ih.lok, fun j jp Lj h1 h2 h3 => ih.jumps j jp Lj h1 h2 h3, ?_⟩
  · rw [ih.live]; simp only [Code.LiveIn]
    constructor
    · exact .inr
    · rintro (rfl | h); exact hlive; exact h
  · have hsc : ¬ IsObjTy iy.ty := not_isObjTy_of_scalar htyy
    have hky := hK.nonref_of_scalar hy hsc
    exact RcTyped.uset (canon_excl h hE ih.lok hx hkx hEx hv) rfl (canon_nonref hy hky) trivial htyy
      (hJ.excl hEx) ih.typed

end

end Lean.Compiler.LCNF.ExplicitRcModel
