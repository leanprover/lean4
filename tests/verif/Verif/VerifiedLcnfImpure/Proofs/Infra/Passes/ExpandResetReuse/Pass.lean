module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Passes.ExpandResetReuse
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs
import Std.Data.HashMap.Lemmas

/-!
The monadic `expandResetReuse` pass directly establishes the one-pass specification `Code.ERT`
(and its helper `processResetCont` directly establishes `Code.PRT`), preserving preconditions and
producing fresh binders.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem InternalizeSpec

/-! ## Pure helpers -/

/-- The values of the `let`s of the local context of `s`. -/
def lv (s : CompilerM.State) : LetVals := fun y => ((s.lctx.letDecls .impure)[y]?).map (·.value)

@[spec]
theorem findLetValue?_spec
    (y : FVarId) {post : Option (LetValue .impure) → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => post (lv s y) ctx s⦄ findLetValue? (pu := .impure) y ⦃post; epost⦄ := by
  vcgen [findLetValue?]
  case vc1 => simp_all [lv]
  case vc2 =>
    rename_i a o h2 hx
    cases o with
    | none => simp_all [lv]
    | some d => exact absurd rfl (h2 d.fvarId d.binderName d.type d.value)

def projOf : Option (LetValue .impure) → Option (LetValue .impure)
  | some (.oproj i q _) => some (.oproj i q)
  | some (.uproj i q _) => some (.uproj i q)
  | some (.sproj n o q _) => some (.sproj n o q)
  | _ => none

theorem projOf_oproj_eq {o₁ o₂ : Option (LetValue .impure)} (h : projOf o₁ = projOf o₂)
    : ∀ i x hh, o₁ = some (.oproj i x hh) ↔ o₂ = some (.oproj i x hh) := by
  intro i x hh
  cases o₁ with
  | none =>
    cases o₂ with
    | none => simp
    | some v₂ => cases v₂ <;> simp [projOf] at h ⊢
  | some v₁ =>
    cases o₂ with
    | none => cases v₁ <;> simp [projOf] at h ⊢
    | some v₂ => cases v₁ <;> cases v₂ <;> simp [projOf] at h ⊢; grind

/-- The `inc`s among `ds` have a positive count and target variables in `V`. -/
def IncsOk (V : List FVarId) (ds : List (CodeDecl .impure)) : Prop :=
  ∀ d ∈ ds, ∀ z n c p h, d = .inc z n c p h → 0 < n ∧ z ∈ V

theorem eraseGo_spec (L : LetVals) (V : List FVarId) (nFields : Nat) (targetId : FVarId)
    : ∀ (fuel : Nat) (ds keep : Array (CodeDecl .impure)) (mask : Mask),
      ds.size ≤ fuel → IncsOk V ds.toList
        → ∀ (post : Array (CodeDecl .impure) × Array (CodeDecl .impure) × Mask → CompilerM.Assn)
            (epost : Exception → Prop),
          ⦃fun ctx s => (∀ y ∈ V, projOf (lv s y) = projOf (L y))
            ∧ post (eraseGoF L nFields targetId ds keep mask fuel) ctx s⦄
          eraseProjIncFor.go targetId ds keep mask fuel
          ⦃post; epost⦄
  | 0, ds, keep, mask, hs, _, post, epost => by
    have : (!ds.isEmpty) = false := by
      have : ds.size = 0 := by omega
      simp [Array.isEmpty, this]
    unfold eraseProjIncFor.go
    simp only [this, Bool.false_eq_true, ↓ reduceIte, eraseGoF]
    vcgen
  | fuel + 1, ds, keep, mask, hs, hpos, post, epost => by
    rw [eraseProjIncFor.go, eraseGoF]
    by_cases hne : (!ds.isEmpty) = true
    · simp only [hne, ↓ reduceIte]
      have hsz : 0 < ds.size := by
        cases h : ds.size with
        | zero => simp [Array.isEmpty, h] at hne
        | succ _ => omega
      have hlt : ds.size - 1 < ds.size := by omega
      have hback : ds.back! ∈ ds.toList := by
        have : ds.back! = ds[ds.size - 1] := by simp [Array.back!, hlt]
        rw [this]
        exact Array.mem_toList_iff.2 (Array.getElem_mem hlt)
      have hpop : IncsOk V ds.pop.toList := fun d hd =>
        hpos d (by simp only [Array.toList_pop] at hd; exact List.dropLast_subset _ hd)
      have hs1 : ds.pop.size ≤ fuel := by simp; omega
      generalize ds.back! = d at hback ⊢
      cases d
      case «let» decl =>
        rcases decl with ⟨fv, bn, ty, v⟩
        cases v <;> simp only
          <;> first | exact eraseGo_spec L V nFields targetId fuel _ _ _ hs1 hpop post epost
                    | vcgen
      case inc z n c p h =>
        obtain ⟨hn, hzV⟩ := hpos _ hback z n c p h rfl
        simp only [hn, ↓ reduceIte]
        have ih := fun keep' mask' =>
          eraseGo_spec L V nFields targetId fuel ds.pop keep' mask' hs1 hpop post epost
        vcgen [ih]
        all_goals
          first
          | exact ‹∀ y ∈ V, projOf (lv _ y) = projOf (L y)› _ ‹_ ∈ V›
          | (
              have hlv := ‹∀ y ∈ V, projOf (lv _ y) = projOf (L y)› z hzV
              have hpost := ‹post _ _ _›
              cases hLz : L z with
              | none => simp_all [projOf]
              | some v =>
                cases v
                case oproj i x hh =>
                  cases hsv : lv _ z with
                  | none => rw [hsv, hLz] at hlv; simp [projOf] at hlv
                  | some v' =>
                    cases v' <;> rw [hsv, hLz] at hlv <;> simp [projOf] at hlv
                    obtain ⟨rfl, rfl⟩ := hlv
                    simp_all
                    try (split at hpost <;> simp_all)
                    try (split <;> split at hpost <;> first | omega | exact hpost)
                all_goals simp_all [projOf]
            )
      all_goals (simp only; vcgen)
    · simp only [hne, Bool.false_eq_true, ↓ reduceIte]
      vcgen

theorem eraseProjIncFor_spec
    (L : LetVals) (V : List FVarId) (nFields : Nat) (targetId : FVarId)
    (ds : Array (CodeDecl .impure)) (hpos : IncsOk V ds.toList)
    {post : Array (CodeDecl .impure) × Mask → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => (∀ y ∈ V, projOf (lv s y) = projOf (L y))
        ∧ post (eraseF L nFields targetId ds) ctx s⦄
      eraseProjIncFor nFields targetId ds
      ⦃post; epost⦄ := by
  have :=
    eraseGo_spec L V nFields targetId ds.size ds #[] (Array.replicate nFields none) (Nat.le_refl _)
      hpos
  unfold eraseProjIncFor eraseF
  rcases hr : eraseGoF L nFields targetId ds #[] (Array.replicate nFields none) ds.size with ⟨a, b, m⟩
  rw [hr] at this
  vcgen [this]
  exact ‹∀ y ∈ V, projOf (lv _ y) = projOf (L y)› _ ‹_ ∈ V›

theorem collectGo_spec (target : FVarId)
    : ∀ (k : Code .impure) (sets : Array (CodeDecl .impure))
        {post : Array (CodeDecl .impure) × Code .impure → CompilerM.Assn}
        {epost : Exception → Prop},
      ⦃post (collectGoF target sets k)⦄ collectSucceedingSets.go target sets k ⦃post; epost⦄
  | .oset x i y k' h, sets, post, epost
  | .uset x i y k' h, sets, post, epost
  | .sset x i o y ty k' h, sets, post, epost => by
    rw [collectSucceedingSets.go, collectGoF]
    split
    · vcgen
    · exact collectGo_spec target k' _
  | .let .., _, _, _
  | .letValues .., _, _, _
  | .jp .., _, _, _
  | .jmp .., _, _, _
  | .cases .., _, _, _
  | .return .., _, _, _
  | .returnValues .., _, _, _
  | .unreach .., _, _, _
  | .setTag .., _, _, _
  | .inc .., _, _, _
  | .dec .., _, _, _
  | .del .., _, _, _
  | .fun _ _ h, _, _, _ => by
    rw [collectSucceedingSets.go, collectGoF] <;> first | vcgen | (intros; contradiction)

@[spec]
theorem collectSucceedingSets_spec
    (target : FVarId) (k : Code .impure)
    {post : Array (CodeDecl .impure) × Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post (collectF target k)⦄ collectSucceedingSets target k ⦃post; epost⦄ := by
  unfold collectSucceedingSets collectF
  exact collectGo_spec target k #[]

@[spec]
theorem isSelfOset_spec
    (p : FVarId) (i : Nat) (y : Arg .impure)
    {post : Bool → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => post (isSelfOsetF (lv s) p i y) ctx s⦄ isSelfOset p i y ⦃post; epost⦄ := by
  unfold isSelfOset isSelfOsetF
  cases y with
  | erased => vcgen
  | type _ h => cases h
  | fvar y =>
    vcgen
    all_goals simp_all

@[spec]
theorem isSelfUset_spec
    (p : FVarId) (i : Nat) (y : FVarId) {post : Bool → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => post (isSelfUsetF (lv s) p i y) ctx s⦄ isSelfUset p i y ⦃post; epost⦄ := by
  unfold isSelfUset isSelfUsetF
  vcgen
  all_goals simp_all

@[spec]
theorem isSelfSset_spec
    (p : FVarId) (i off : Nat) (y : FVarId)
    {post : Bool → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => post (isSelfSsetF (lv s) p i off y) ctx s⦄
      isSelfSset p i off y
      ⦃post; epost⦄ := by
  unfold isSelfSset isSelfSsetF
  vcgen
  all_goals simp_all

theorem isSelfOsetF_eq (L : LetVals) (p : FVarId) (i : Nat) (y : FVarId)
    : isSelfOsetF L p i (.fvar y) = isSelfOsetF (fun _ => projOf (L y)) p i (.fvar y) := by
  simp only [isSelfOsetF]
  cases L y with
  | none => rfl
  | some v => cases v <;> rfl

theorem isSelfUsetF_eq (L : LetVals) (p : FVarId) (i : Nat) (y : FVarId)
    : isSelfUsetF L p i y = isSelfUsetF (fun _ => projOf (L y)) p i y := by
  simp only [isSelfUsetF]
  cases L y with
  | none => rfl
  | some v => cases v <;> rfl

theorem isSelfSsetF_eq (L : LetVals) (p : FVarId) (i o : Nat) (y : FVarId)
    : isSelfSsetF L p i o y = isSelfSsetF (fun _ => projOf (L y)) p i o y := by
  simp only [isSelfSsetF]
  cases L y with
  | none => rfl
  | some v => cases v <;> rfl

theorem isSelfOsetF_congr
    {L L' : LetVals} {y : FVarId} (h : projOf (L y) = projOf (L' y)) (p : FVarId) (i : Nat)
    : isSelfOsetF L p i (.fvar y) = isSelfOsetF L' p i (.fvar y) := by
  rw [isSelfOsetF_eq, h, ← isSelfOsetF_eq]

/-- The variable that a set stores. -/
def setVal? : CodeDecl .impure → Option FVarId
  | .oset _ _ (.fvar y) _ | .uset _ _ y _ | .sset _ _ _ y _ _ => some y
  | _ => none

theorem isSelfSetF_congr
    {L L' : LetVals} {d : CodeDecl .impure}
    (h : ∀ y, setVal? d = some y → projOf (L y) = projOf (L' y))
    (p : FVarId)
    : isSelfSetF L p d = isSelfSetF L' p d := by
  cases d with
  | oset x i a _ =>
    cases a with
    | fvar y => exact isSelfOsetF_congr (h y rfl) p i
    | erased => rfl
    | type _ hh => cases hh
  | uset x i y _ => simp only [isSelfSetF]; rw [isSelfUsetF_eq, h y rfl, ← isSelfUsetF_eq]
  | sset x i o y ty _ => simp only [isSelfSetF]; rw [isSelfSsetF_eq, h y rfl, ← isSelfSsetF_eq]
  | _ => rfl

def IsSet : CodeDecl .impure → Prop
  | .oset .. | .uset .. | .sset .. => True
  | _ => False

/-- An update of `r` in place. -/
def SetOn (r : FVarId) : CodeDecl .impure → Prop
  | .oset x .. | .uset x .. | .sset x .. => x = r
  | _ => False

/-! ## The state invariant -/

/--
The values of the `let`s of `V` in the local context agree with `L` on projections, the name
generator does not generate variables of `V` from now on, and the store is the one of `σ`.
-/
structure SI (L : LetVals) (V : List FVarId) (σ s : CompilerM.State) : Prop where
  lets : ∀ y ∈ V, projOf (lv s y) = projOf (L y)
  fresh : ∀ x ∈ V, ∀ i, s.ngen.idx ≤ i → x ≠ ⟨.num s.ngen.namePrefix i⟩
  store : StoreEq σ s

variable {σ : CompilerM.State}

theorem SI.ne_curr
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s) {y : FVarId} (hy : y ∈ V)
    : y ≠ ⟨s.ngen.curr⟩ :=
  h.2 y hy s.ngen.idx (Nat.le_refl _)

theorem SI.addLet
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (d : LetDecl .impure) (hd : d.fvarId = ⟨s.ngen.curr⟩)
    (idx : Nat)
    : SI L V σ { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addLetDecl d } := by
  refine
    ⟨fun y hy => ?_, fun x hx i hi => h.2 x hx i (by simp [NameGenerator.next] at hi; omega), h.3⟩
  have hne : y ≠ d.fvarId := hd ▸ h.ne_curr hy
  rw [← h.1 y hy]
  simp only [lv, LCtxModel.addLetDecl, LCtxModel.letDecls]
  rw [Std.HashMap.getElem?_insert]
  simp [Ne.symm hne]

theorem SI.addFun
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (d : FunDecl .impure) (idx : Nat)
    : SI L V σ { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addFunDecl d } := ⟨
  fun y hy => h.1 y hy,
  fun x hx i hi => h.2 x hx i (by simp [NameGenerator.next] at hi; omega),
  h.3
⟩

theorem SI.addFunLet
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (fd : FunDecl .impure)
    (d : LetDecl .impure) (hd : d.fvarId = ⟨s.ngen.next.curr⟩)
    (idx : Nat)
    : SI L V σ {
      s with
      ngen := s.ngen.next.next
      nextIdx := idx
      lctx := (s.lctx.addFunDecl fd).addLetDecl d
    } :=
  (h.addFun fd idx).addLet d hd idx

theorem SI.addParam
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (p : Param .impure) (idx : Nat)
    : SI L V σ { s with ngen := s.ngen.next, nextIdx := idx, lctx := s.lctx.addParam p } := ⟨
  fun y hy => h.1 y hy,
  fun x hx i hi => h.2 x hx i (by simp [NameGenerator.next] at hi; omega),
  h.3
⟩

theorem SI.updFun
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s) (d : FunDecl .impure)
    : SI L V σ { s with lctx := s.lctx.addFunDecl d } :=
  ⟨fun y hy => h.1 y hy, h.2, h.3⟩

theorem SI.nextIdx
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s) (idx : Nat)
    : SI L V σ { s with nextIdx := idx } :=
  ⟨h.1, h.2, h.3⟩

theorem SI.erase
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (d : LetDecl .impure) (hd : projOf (L d.fvarId) = none)
    : SI L V σ { s with lctx := s.lctx.eraseLetDecl d } := by
  refine ⟨fun y hy => ?_, h.2, h.3⟩
  have h1 := h.1 y hy
  simp only [lv, LCtxModel.eraseLetDecl, LCtxModel.letDecls] at h1 ⊢
  rw [Std.HashMap.getElem?_erase]
  split
  · rename_i he
    simp only [beq_iff_eq] at he
    subst he
    rw [hd]
    rfl
  · exact h1

/-! ## The hot and cold paths -/

theorem reuseSlowPath_spec
    (L : LetVals) (V : List FVarId) (decl : LetDecl .impure) (info : CtorInfo)
    (args : Array (Arg .impure)) (contJpId : FVarId) (selfSets : Array (CodeDecl .impure))
    {post : Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s =>
      SI L V σ s
        ∧ ∀ a abn s',
          Fresh s.ngen s'.ngen [a] → SI L V σ s'
            → post (reuseSlowF decl info args contJpId a abn selfSets) ctx s'⦄
      processResetCont.mkSlowPath decl info args contJpId selfSets
      ⦃post; epost⦄ := by
  unfold processResetCont.mkSlowPath
  vcgen [remapSets]
  rename_i hsi hpost _ _
  exact hpost _ _ _ (Fresh.next _) (hsi.addLet _ rfl _)

def resetSlowStep (code : Code .impure) (field? : Option (FVarId × Bool × Bool)) : Code .impure :=
  match field? with
  | some (fvarId, check, persistent) => .inc fvarId 1 check persistent code
  | none => code

@[spec]
theorem resetSlowPath_spec
    (p : FVarId) (mask : Mask) (rj c : FVarId)
    {post : Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post (resetSlowF p mask rj c)⦄
      Code.expandResetReuse.mkSlowPath p mask rj c
      ⦃post; epost⦄ := by
  have hF
      : resetSlowF p mask rj c
        = mask.toList.foldl resetSlowStep
          (.dec p 1 false false none (.jmp rj #[.erased, .fvar c])) := by
    unfold resetSlowF resetSlowStep; rw [Array.foldl_toList]; rfl
  rw [hF]
  unfold Code.expandResetReuse.mkSlowPath
  rcases mask with ⟨l⟩
  simp only [List.forIn_toArray]
  vcgen invariants
    · fun pref _ (acc : Code .impure) ctx s =>
        acc = pref.foldl resetSlowStep (.dec p 1 false false none (.jmp rj #[.erased, .fvar c]))
          ∧ post (l.foldl resetSlowStep (.dec p 1 false false none (.jmp rj #[.erased, .fvar c])))
            ctx s
  case vc1 => rfl
  case vc2 => assumption
  all_goals
    obtain rfl := ‹(_ : Code .impure) = List.foldl resetSlowStep _ _›
    first
    | (obtain rfl := ‹_ = some _›; simp [List.foldl_append, resetSlowStep])
    | (
        rename_i x hn hcur _
        cases x with
        | none => subst hcur; simp [List.foldl_append, resetSlowStep]
        | some v => rcases v with ⟨fv, ch, pe⟩; exact absurd rfl (hn fv ch pe)
      )

theorem foldl_range_congr {β : Type} (f g : β → Nat → β) (b : β)
    : ∀ n, (∀ x i, i < n → f x i = g x i) → (List.range n).foldl f b = (List.range n).foldl g b
  | 0, _ => rfl
  | n + 1, h => by
    rw [range_foldl_succ, range_foldl_succ,
      foldl_range_congr f g b n (fun x i hi => h x i (by omega))]
    exact h _ n (by omega)

/-- The fresh variables of the hot path of a `reset` for the first `n` fields. -/
def fastNames (mask : Mask) (us : Nat → FVarId × Name) (n : Nat) : List FVarId :=
  ((List.range n).filter (fun i => !mask[i]!.isSome)).map (fun i => (us i).1)

theorem fastNames_succ (mask : Mask) (us : Nat → FVarId × Name) (n : Nat)
    : fastNames mask us (n + 1)
      = fastNames mask us n ++ (if mask[n]!.isSome then [] else [(us n).1]) := by
  simp only [fastNames, List.range_succ, List.filter_append, List.map_append]
  cases h : mask[n]! <;> simp [h]

theorem fastNames_congr (mask : Mask) {us us' : Nat → FVarId × Name}
    : ∀ n, (∀ i, i < n → us i = us' i) → fastNames mask us n = fastNames mask us' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [fastNames_succ, fastNames_succ, fastNames_congr mask n (fun i hi => h i (by omega)),
      h n (by omega)]

def resetFastStep
    (p : FVarId) (mask : Mask) (us : Nat → FVarId × Name) (code : Code .impure) (idx : Nat)
    : Code .impure :=
  if mask[idx]!.isSome then
    code
  else
    .let ⟨(us idx).1, (us idx).2, tobject, .oproj idx p⟩ (.dec (us idx).1 1 true false none code)

/-! ## Preconditions on the code -/

def LetEPre (L : LetVals) (V R : List FVarId) (decl : LetDecl .impure) : Prop :=
  match decl.value with
  | .reuse _ _ _ xs _ => (∀ y, Arg.fvar y ∈ xs.toList → y ∈ V) ∧ projOf (L decl.fvarId) = none
  | .reset .. => projOf (L decl.fvarId) = none ∧ decl.fvarId ∈ R
  | _ => True

mutual

/--
What the pass needs from its input: the variables read by the self-set checks are in `V`, the
`reset` and `reuse` results are not projections in `L`, `reset` results are in `R`, `inc`s have a
positive count, and `dec`s of variables of `R` have count one.
-/
def Code.EPre (L : LetVals) (V R : List FVarId) : Code .impure → Prop
  | .let decl k => LetEPre L V R decl ∧ Code.EPre L V R k
  | .jp ⟨_, _, _, _, b⟩ k => Code.EPre L V R b ∧ Code.EPre L V R k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.EPre L V R alts
  | .oset _ _ a k _ => (∀ y, a = .fvar y → y ∈ V) ∧ Code.EPre L V R k
  | .uset _ _ y k _ | .sset _ _ _ y _ k _ => y ∈ V ∧ Code.EPre L V R k
  | .inc x n _ _ k _ => (0 < n ∧ x ∈ V) ∧ Code.EPre L V R k
  | .dec y n _ _ _ k _ => (y ∈ R → n = 1) ∧ Code.EPre L V R k
  | .setTag _ _ k _ | .del _ k _ | .letValues _ _ _ k _ => Code.EPre L V R k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.EPre (L : LetVals) (V R : List FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.EPre L V R k ∧ Alts.EPre L V R alts

end

def DeclEPre (L : LetVals) (V R : List FVarId) : CodeDecl .impure → Prop
  | .let decl => LetEPre L V R decl
  | .jp ⟨_, _, _, _, b⟩ => Code.EPre L V R b
  | .oset _ _ a _ => ∀ y, a = .fvar y → y ∈ V
  | .uset _ _ y _ | .sset _ _ _ y _ _ => y ∈ V
  | .inc x n _ _ _ => 0 < n ∧ x ∈ V
  | .dec y n _ _ _ _ => y ∈ R → n = 1
  | _ => True

/-- The binders of a declaration. -/
def declB : CodeDecl .impure → List FVarId
  | .let d => [d.fvarId]
  | .letValues ps _ _ _ => ps.toList.map (·.fvarId)
  | .jp ⟨j, _, ps, _, b⟩ => j :: ps.toList.map (·.fvarId) ++ Code.binders b
  | _ => []

/-- The number of `reset`s of a declaration. -/
def declR (d : CodeDecl .impure) : Nat := Code.resetCount (attachCodeDecl d (.return default))

theorem attach_props (L : LetVals) (V R : List FVarId) (k : Code .impure)
    : ∀ ds : List (CodeDecl .impure),
      (Code.EPre L V R (ds.foldr attachCodeDecl k)
          ↔ (∀ d ∈ ds, DeclEPre L V R d) ∧ Code.EPre L V R k)
        ∧ Code.binders (ds.foldr attachCodeDecl k) = ds.flatMap declB ++ Code.binders k
        ∧ Code.resetCount (ds.foldr attachCodeDecl k) = (ds.map declR).sum + Code.resetCount k
  | [] => by simp
  | d :: ds => by
    obtain ⟨h1, h2, h3⟩ := attach_props L V R k ds
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, List.flatMap_cons, List.map_cons,
      List.sum_cons]
    cases d
    case jp fd =>
      rcases fd with ⟨j, bn, ps, ty, b⟩
      exact ⟨
        by simp [attachCodeDecl, Code.EPre, DeclEPre, h1, and_assoc],
        by simp [attachCodeDecl, Code.binders, declB, h2],
        by simp only [attachCodeDecl, Code.resetCount, declR, h3]; omega
      ⟩
    case «fun» _ h => cases h
    all_goals
      exact ⟨
        by simp [attachCodeDecl, Code.EPre, DeclEPre, h1, and_assoc],
        by simp [attachCodeDecl, Code.binders, declB, h2],
        by simp only [attachCodeDecl, Code.resetCount, declR, h3]; omega
      ⟩

theorem attach_EPre
    {L : LetVals} {V R : List FVarId} (ds : Array (CodeDecl .impure)) (k : Code .impure)
    : Code.EPre L V R (attachCodeDecls ds k)
      ↔ (∀ d ∈ ds.toList, DeclEPre L V R d) ∧ Code.EPre L V R k := by
  rw [attachCodeDecls_eq_foldr]; exact (attach_props L V R k _).1

theorem attach_binders (ds : Array (CodeDecl .impure)) (k : Code .impure)
    : Code.binders (attachCodeDecls ds k) = ds.toList.flatMap declB ++ Code.binders k := by
  rw [attachCodeDecls_eq_foldr]; exact (attach_props (fun _ => none) [] [] k _).2.1

theorem attach_resetCount (ds : Array (CodeDecl .impure)) (k : Code .impure)
    : Code.resetCount (attachCodeDecls ds k) = (ds.toList.map declR).sum + Code.resetCount k := by
  rw [attachCodeDecls_eq_foldr]; exact (attach_props (fun _ => none) [] [] k _).2.2

theorem binders_attach (ds : List (CodeDecl .impure)) (k : Code .impure)
    : Code.binders (ds.foldr attachCodeDecl k) = ds.flatMap declB ++ Code.binders k :=
  (attach_props (fun _ => none) [] [] k ds).2.1

/-! ## Threading through `mapM` -/

def Chain₂ {α₀ α β : Type} (P : α₀ → α → β → CompilerM.State → CompilerM.State → Prop)
    : List α₀ → List α → List β → CompilerM.State → CompilerM.State → Prop
  | [], [], [], s, s' => s' = s
  | a₀ :: as₀, a :: as, b :: bs, s, s'' => ∃ s', P a₀ a b s s' ∧ Chain₂ P as₀ as bs s' s''
  | _, _, _, _, _ => False

inductive PairRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PairRel R [] []
  | cons {a b as bs} : R a b → PairRel R as bs → PairRel R (a :: as) (b :: bs)

theorem list_mapM_chain₂
    {α₀ α β : Type}
    (I : CompilerM.State → Prop) (f : α → CompilerM β)
    (R : α₀ → α → Prop) (P : α₀ → α → β → CompilerM.State → CompilerM.State → Prop)
    : ∀ {xs₀ : List α₀} {xs : List α}, PairRel R xs₀ xs
      → (∀ x₀ x, x₀ ∈ xs₀ → x ∈ xs → R x₀ x → ∀ (post : β → CompilerM.Assn) (epost : Exception → Prop),
          ⦃fun ctx s => I s ∧ ∀ y s', P x₀ x y s s' → I s' → post y ctx s'⦄ f x ⦃post; epost⦄)
      → ∀ (post : List β → CompilerM.Assn) (epost : Exception → Prop),
          ⦃fun ctx s => I s ∧ ∀ ys s', Chain₂ P xs₀ xs ys s s' → I s' → post ys ctx s'⦄
          xs.mapM f
          ⦃post; epost⦄
  | [], [], .nil, _, post, epost => by
    rw [List.mapM_nil]
    vcgen
    rename_i hs h
    exact h [] _ rfl hs
  | x₀ :: xs₀, x :: xs, .cons hr hrs, hf, post, epost => by
    have hx := hf x₀ x (by simp) (by simp) hr
    have hxs := list_mapM_chain₂ I f R P hrs (fun y₀ y hy₀ hy => hf y₀ y (by simp [hy₀]) (by simp [hy]))
    clear hf
    rw [List.mapM_cons]
    vcgen
    all_goals first | assumption | skip
    rename_i h _ _ hy _ _ _ hys hs
    exact h _ _ ⟨_, hy, hys⟩ hs

/-! ## Code left unchanged by both `processResetCont` and `expandResetReuse` -/

mutual

/--
Code containing no join points, `dec`s, `reset`s, or `reuse`s (such as the fast and slow paths
generated for an expanded `reuse`). Both `processResetCont` and `expandResetReuse` leave such code
and the compiler state completely unchanged.
-/
def Code.Plain : Code .impure → Prop
  | .let decl k =>
    (∀ n p h, decl.value ≠ .reset n p h) ∧ (∀ y info u xs h, decl.value ≠ .reuse y info u xs h)
      ∧ Code.Plain k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.Plain alts
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .del _ k _ | .letValues _ _ _ k _ => Code.Plain k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. => True
  | .jp .. | .dec .. | .fun .. => False

def Alts.Plain : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts => Code.Plain k ∧ Alts.Plain alts
  | .alt .. :: _ => False

end

theorem Code.plain_attach_sets {k : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, IsSet d) → Code.Plain k → Code.Plain (ds.foldr attachCodeDecl k)
  | [], _, h => h
  | d :: ds, hs, h => by
    have ih := Code.plain_attach_sets (fun d hd => hs d (List.mem_cons_of_mem _ hd)) h
    have hd := hs d List.mem_cons_self
    cases d <;> simp_all [IsSet, attachCodeDecl, Code.Plain]

theorem remapSetsF_isSet
    {a : FVarId} {sets : Array (CodeDecl .impure)} (h : ∀ d ∈ sets.toList, IsSet d)
    : ∀ d ∈ (remapSetsF a sets).toList, IsSet d := by
  intro d hd
  simp only [remapSetsF, Array.toList_map, List.mem_map] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := hd
  have := h d₀ hd₀
  cases d₀ <;> simp_all [IsSet]

theorem partitionF_fst_isSet
    {L : LetVals} {p : FVarId} {sets : Array (CodeDecl .impure)} (h : ∀ d ∈ sets.toList, IsSet d)
    : ∀ d ∈ (partitionF L p sets).1.toList, IsSet d := by
  intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact h d hd.1

theorem partitionF_snd_isSet
    {L : LetVals} {p : FVarId} {sets : Array (CodeDecl .impure)} (h : ∀ d ∈ sets.toList, IsSet d)
    : ∀ d ∈ (partitionF L p sets).2.toList, IsSet d := by
  intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact h d hd.1

theorem reuseSlowF_plain
    (decl : LetDecl .impure) (info : CtorInfo) (xs : Array (Arg .impure)) (rjp a : FVarId)
    (abn : Name) {sets : Array (CodeDecl .impure)} (h : ∀ d ∈ sets.toList, IsSet d)
    : Code.Plain (reuseSlowF decl info xs rjp a abn sets) := by
  unfold reuseSlowF
  simp only [Code.Plain]
  refine ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), ?_⟩
  rw [attachCodeDecls_eq_foldr]
  exact Code.plain_attach_sets (remapSetsF_isSet h) trivial

theorem reuseFastF_plain
    (L : LetVals) (t : FVarId) (info : CtorInfo) (u : Bool) (xs : Array (Arg .impure))
    (rjp p : FVarId)
    : Code.Plain (reuseFastF L t info u xs rjp p) := by
  have : ∀ (l : List Nat) (c : Code .impure),
      Code.Plain c
        → Code.Plain (l.foldl
          (fun code idx =>
            if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code)
          c) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons i l ih =>
      intro c hc
      simp only [List.foldl_cons]
      exact ih _ (by split <;> simpa [Code.Plain] using hc)
  unfold reuseFastF
  have h := this (List.range xs.size) (.jmp rjp #[.fvar t]) trivial
  split <;> simpa [Code.Plain] using h

theorem mkIfF_plain
    {d : FVarId} {dt rt : Expr} {a b : Code .impure} (ha : Code.Plain a) (hb : Code.Plain b)
    : Code.Plain (mkIfF d dt rt a b) := by
  simp [mkIfF, Code.Plain, Alts.Plain, ha, hb]

theorem list_mapM_id {α : Type} (f : α → CompilerM α)
    : ∀ xs : List α,
      (∀ x ∈ xs, ∀ (post : α → CompilerM.Assn) (epost : Exception → Prop), ⦃post x⦄ f x ⦃post; epost⦄)
        → ∀ (post : List α → CompilerM.Assn) (epost : Exception → Prop),
          ⦃post xs⦄ xs.mapM f ⦃post; epost⦄
  | [], _, post, epost => by rw [List.mapM_nil]; vcgen
  | x :: xs, hf, post, epost => by
    have hx := hf x (by simp)
    have hxs := list_mapM_id f xs (fun y hy => hf y (by simp [hy]))
    rw [List.mapM_cons]
    vcgen [hx, hxs]

theorem Alts.Plain_mem : ∀ {alts : List (Alt .impure)}, Alts.Plain alts →
    ∀ a ∈ alts, Code.Plain a.getCode ∧ Alt.updateCode a a.getCode = a
  | [], _, _, ha => by cases ha
  | b :: bs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | hb
    · cases a <;> simp_all [Alts.Plain, Alt.getCode, Alt.updateCode]
    · cases b <;> simp only [Alts.Plain] at h <;> first | exact Alts.Plain_mem h.2 a hb | exact h.elim

theorem pRC_plain (t p f : FVarId)
    : ∀ (code : Code .impure) (retTy : Expr), Code.Plain code
      → ∀ (post : Code .impure → CompilerM.Assn) (epost : Exception → Prop),
        ⦃post code⦄ processResetCont t code p f retTy ⦃post; epost⦄
  | .let decl k, retTy, hpl, post, epost => by
    have ih := pRC_plain t p f k retTy hpl.2.2
    rw [processResetCont]
    split
    · rename_i _ y info u xs hv; exact absurd hv (hpl.2.1 y info u xs _)
    · vcgen [ih]
      simpa [Code.updateCont!]
  | .oset _ _ _ k _, retTy, hpl, post, epost
  | .uset _ _ _ k _, retTy, hpl, post, epost
  | .sset _ _ _ _ _ k _, retTy, hpl, post, epost
  | .inc _ _ _ _ k _, retTy, hpl, post, epost
  | .setTag _ _ k _, retTy, hpl, post, epost
  | .del _ k _, retTy, hpl, post, epost
  | .letValues _ _ _ k _, retTy, hpl, post, epost => by
    have ih := pRC_plain t p f k retTy hpl
    rw [processResetCont]
    simp only [Code.updateCont!]
    vcgen [ih]
  | .jmp .., _, _, _, _ | .return .., _, _, _, _ | .returnValues .., _, _, _, _ | .unreach .., _, _, _, _ => by
    rw [processResetCont]; vcgen
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, retTy, hpl, post, epost => by
    have hf : ∀ a ∈ alts, ∀ (post : Alt .impure → CompilerM.Assn) (epost : Exception → Prop),
        ⦃post a⦄ a.mapCodeM (processResetCont t · p f rt) ⦃post; epost⦄ := by
      intro a ha post epost
      have : sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) :=
        sizeOf_lt_cases (by simpa using ha)
      have ⟨hpla, hupd⟩ := Alts.Plain_mem hpl a ha
      have ih := pRC_plain t p f a.getCode rt hpla
      rw [Alt.mapCodeM_eq]
      vcgen [ih]
      simpa [hupd]
    have hl := list_mapM_id _ alts hf
    rw [processResetCont]
    simp only [Code.updateAlts!, Array.mapMonoM_eq_mapM,
      Array.mapM_eq_mapM_toList, Cases.alts, Cases.resultType]
    vcgen [hl]
    simpa [Cases.updateAlts]
  | .jp .., _, hpl, _, _ | .dec .., _, hpl, _, _ | .fun .., _, hpl, _, _ => hpl.elim
termination_by code => sizeOf code
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (
        simp_wf
        simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *
        omega
      )

theorem eRR_plain
    : ∀ (fuel : Nat) (code : Code .impure) (ds : Array (CodeDecl .impure)) (retTy : Expr),
      Code.Plain code
        → ∀ (post : Code .impure → CompilerM.Assn) (epost : Exception → Prop),
          ⦃post (attachCodeDecls ds code)⦄ code.expandResetReuse ds retTy fuel ⦃post; epost⦄
  | fuel, .let decl k, ds, retTy, hpl, post, epost => by
    have ih := eRR_plain fuel k (ds.push (.let decl)) retTy hpl.2.2 post epost
    rw [Code.expandResetReuse]
    split
    · rename_i _ n q hv; exact absurd hv (hpl.1 n q _)
    · simpa [Code.toCodeDecl!, attachCodeDecls_push, attachCodeDecl] using ih
  | fuel, .oset _ _ _ k _, ds, retTy, hpl, post, epost
  | fuel, .uset _ _ _ k _, ds, retTy, hpl, post, epost
  | fuel, .sset _ _ _ _ _ k _, ds, retTy, hpl, post, epost
  | fuel, .inc _ _ _ _ k _, ds, retTy, hpl, post, epost
  | fuel, .setTag _ _ k _, ds, retTy, hpl, post, epost
  | fuel, .del _ k _, ds, retTy, hpl, post, epost
  | fuel, .letValues _ _ _ k _, ds, retTy, hpl, post, epost => by
    rw [Code.expandResetReuse]
    refine (congrArg (fun x => ⦃post x⦄ _ ⦃post; epost⦄) ?_).mpr
      (eRR_plain fuel k _ retTy hpl post epost)
    simp [Code.toCodeDecl!, attachCodeDecls_push, attachCodeDecl]
  | _, .jmp .., _, _, _, _, _ | _, .return .., _, _, _, _, _ | _, .returnValues .., _, _, _, _, _ | _, .unreach .., _, _, _, _, _ => by
    rw [Code.expandResetReuse]; vcgen
  | fuel, .cases ⟨tn, rt, d, ⟨alts⟩⟩, ds, retTy, hpl, post, epost => by
    have hf : ∀ a ∈ alts, ∀ (post : Alt .impure → CompilerM.Assn) (epost : Exception → Prop),
        ⦃post a⦄ a.mapCodeM (·.expandResetReuse #[] rt fuel) ⦃post; epost⦄ := by
      intro a ha post epost
      have : sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) :=
        sizeOf_lt_cases (by simpa using ha)
      have ⟨hpla, hupd⟩ := Alts.Plain_mem hpl a ha
      have ih := eRR_plain fuel a.getCode #[] rt hpla
      rw [Alt.mapCodeM_eq]
      vcgen [ih]
      simpa [attachCodeDecls_empty, hupd]
    have hl := list_mapM_id _ alts hf
    rw [Code.expandResetReuse]
    simp only [Code.updateAlts!, Array.mapMonoM_eq_mapM,
      Array.mapM_eq_mapM_toList, Cases.alts, Cases.resultType]
    vcgen [hl]
    simpa [Cases.updateAlts]
  | _, .jp .., _, _, hpl, _, _ | _, .dec .., _, _, hpl, _, _ | _, .fun .., _, _, hpl, _, _ =>
    hpl.elim
termination_by _ code => sizeOf code
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (
        simp_wf
        simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *
        omega
      )

/-! ## `processResetCont` -/

/-- Single-alternative relation matching `Alts.PRT`. -/
def Alt.PRT (L : LetVals) (T : TMap) (rt : Expr) : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k h, .ctorAlt i' k' h' => i = i' ∧ h = h' ∧ Code.PRT L T rt k k'
  | .default k, .default k' => Code.PRT L T rt k k'
  | _, _ => False

theorem Alts.PRT.forall₂ {L : LetVals} {T : TMap} {rt : Expr}
    : ∀ {as₀ as : List (Alt .impure)}, Alts.PRT L T rt as₀ as → PairRel (Alt.PRT L T rt) as₀ as
  | _, _, .nil => .nil
  | _, _, .ctorAlt hk ha => .cons ⟨rfl, rfl, hk⟩ ha.forall₂
  | _, _, .default hk ha => .cons hk ha.forall₂

theorem Alt.PRT.getCode {L : LetVals} {T : TMap} {rt : Expr} {a₀ a : Alt .impure}
    (h : Alt.PRT L T rt a₀ a) : Code.PRT L T rt a₀.getCode a.getCode := by
  cases a₀ <;> cases a <;> simp_all [Alt.PRT, Alt.getCode]

/-- A step of `processResetCont`: the `Code.PRT` relation, preconditions, and fresh binders. -/
def PStep
    (L : LetVals) (V R : List FVarId) (T : TMap) (t p f : FVarId) (rt : Expr)
    (c₀ c c' : Code .impure) (g g' : NameGenerator)
    : Prop :=
  Code.PRT L (T.set t (some (p, f))) rt c₀ c' ∧ Code.EPre L V R c' ∧ Code.resetCount c' = Code.resetCount c
    ∧ ∃ ts, Fresh g g' ts ∧ (Code.binders c').Perm (Code.binders c ++ ts)

def AltPStep
    (L : LetVals) (V R : List FVarId) (T : TMap) (t p f : FVarId) (rt : Expr)
    (a₀ a a' : Alt .impure) (s s' : CompilerM.State)
    : Prop :=
  ∃ c', a' = Alt.updateCode a c' ∧ PStep L V R T t p f rt a₀.getCode a.getCode c' s.ngen s'.ngen

theorem perm_two {B B' K K' tb tk : List FVarId} (h1 : B'.Perm (B ++ tb)) (h2 : K'.Perm (K ++ tk))
    : (B' ++ K').Perm (B ++ K ++ (tb ++ tk)) := by
  grind

theorem chain_altPStep {L : LetVals} {V R : List FVarId} {T : TMap} {t p f : FVarId} {rt : Expr}
    {alts₀ alts : List (Alt .impure)} (ha : Alts.PRT L T rt alts₀ alts)
    : ∀ {alts' : List (Alt .impure)} {s s' : CompilerM.State},
      Chain₂ (AltPStep L V R T t p f rt) alts₀ alts alts' s s'
        → Alts.PRT L (T.set t (some (p, f))) rt alts₀ alts' ∧ Alts.EPre L V R alts'
          ∧ Alts.resetCount alts' = Alts.resetCount alts
          ∧ ∃ ts, Fresh s.ngen s'.ngen ts ∧ (Alts.binders alts').Perm (Alts.binders alts ++ ts) := by
  induction ha using Alts.PRT.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil =>
    intro alts' s s' h
    cases alts' with
    | nil => cases h; exact ⟨.nil, trivial, rfl, [], Fresh.refl _, by simp⟩
    | cons => cases h
  | ctorAlt _ _ _ ih =>
    intro alts' s s'' h
    cases alts' with
    | nil => cases h
    | cons a' as' =>
      obtain ⟨s', ⟨c', rfl, hpr, hep, hrc, ts, hfr, hperm⟩, hc⟩ := h
      obtain ⟨hpr', hep', hrc', ts', hfr', hperm'⟩ := ih hc
      simp only [Alt.updateCode, Alts.binders, Alts.resetCount, Alt.getCode] at hperm hrc ⊢
      exact ⟨.ctorAlt hpr hpr', ⟨hep, hep'⟩, by omega, ts ++ ts', Fresh.trans hfr hfr',
        perm_two hperm hperm'⟩
  | default _ _ _ ih =>
    intro alts' s s'' h
    cases alts' with
    | nil => cases h
    | cons a' as' =>
      obtain ⟨s', ⟨c', rfl, hpr, hep, hrc, ts, hfr, hperm⟩, hc⟩ := h
      obtain ⟨hpr', hep', hrc', ts', hfr', hperm'⟩ := ih hc
      simp only [Alt.updateCode, Alts.binders, Alts.resetCount, Alt.getCode] at hperm hrc ⊢
      exact ⟨.default hpr hpr', ⟨hep, hep'⟩, by omega, ts ++ ts', Fresh.trans hfr hfr',
        perm_two hperm hperm'⟩
  | _ => trivial

theorem collectGoF_props (r : FVarId)
    : ∀ (k : Code .impure) (sets : Array (CodeDecl .impure)),
      attachCodeDecls (collectGoF r sets k).1 (collectGoF r sets k).2 = attachCodeDecls sets k
        ∧ ∀ d ∈ (collectGoF r sets k).1.toList, d ∈ sets.toList ∨ IsSet d
  | .oset x i y k' h, sets
  | .uset x i y k' h, sets
  | .sset x i o y ty k' h, sets => by
    rw [collectGoF]
    split
    · exact ⟨rfl, fun d hd => .inl hd⟩
    · obtain ⟨h1, h2⟩ := collectGoF_props r k' (sets.push _)
      refine ⟨by rw [h1, attachCodeDecls_push]; rfl, fun d hd => ?_⟩
      rcases h2 d hd with hd | hd
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact .inl hd
        · exact .inr trivial
      · exact .inr hd
  | .let .., _
  | .letValues .., _
  | .jp .., _
  | .jmp .., _
  | .cases .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .fun _ _ h, _ => by
    rw [collectGoF] <;> first | exact ⟨rfl, fun d hd => .inl hd⟩ | (intros; contradiction)

theorem collectF_props (r : FVarId) (k : Code .impure)
    : attachCodeDecls (collectF r k).1 (collectF r k).2 = k
      ∧ ∀ d ∈ (collectF r k).1.toList, IsSet d := by
  obtain ⟨h1, h2⟩ := collectGoF_props r k #[]
  exact ⟨by simpa [collectF] using h1, fun d hd => by simpa using h2 d hd⟩

theorem collectGoF_setOn (r : FVarId)
    : ∀ (k : Code .impure) (acc : Array (CodeDecl .impure)),
      (∀ d ∈ acc.toList, SetOn r d) → ∀ d ∈ (collectGoF r acc k).1.toList, SetOn r d
  | .oset x i _ k' h, acc, hs
  | .uset x i _ k' h, acc, hs
  | .sset x i _ _ _ k' h, acc, hs => by
    simp only [collectGoF]
    split
    · exact hs
    · rename_i he
      refine collectGoF_setOn r k' _ fun d hd => ?_
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hs d hd
      · simp only [bne_iff_ne, ne_eq, Decidable.not_not] at he; simp [Code.toCodeDecl!, SetOn, he]
  | .let .., _, hs
  | .letValues .., _, hs
  | .jp .., _, hs
  | .jmp .., _, hs
  | .cases .., _, hs
  | .return .., _, hs
  | .returnValues .., _, hs
  | .unreach .., _, hs
  | .setTag .., _, hs
  | .inc .., _, hs
  | .dec .., _, hs
  | .del .., _, hs
  | .fun .., _, hs => by
    simp only [collectGoF]; exact hs

theorem collectF_setOn
    {r : FVarId} {k : Code .impure} {sets : Array (CodeDecl .impure)} {k₀ : Code .impure}
    (h : collectF r k = (sets, k₀))
    : ∀ d ∈ sets.toList, SetOn r d := by
  have := collectGoF_setOn r k #[] (by simp)
  simp only [collectF] at h
  rw [h] at this
  exact this

theorem IsSet.props {d : CodeDecl .impure} (h : IsSet d) : declB d = [] ∧ declR d = 0 := by
  cases d <;> simp_all [IsSet, declB, declR, attachCodeDecl, Code.resetCount]

theorem sets_props {ds : Array (CodeDecl .impure)} (h : ∀ d ∈ ds.toList, IsSet d) (k : Code .impure)
    : Code.binders (attachCodeDecls ds k) = Code.binders k
      ∧ Code.resetCount (attachCodeDecls ds k) = Code.resetCount k := by
  rw [attach_binders, attach_resetCount]
  have h1 : ds.toList.flatMap declB = [] := by
    simp only [List.flatMap_eq_nil_iff]; exact fun d hd => (h d hd).props.1
  have h2 : ds.toList.map declR = ds.toList.map (fun _ => 0) :=
    List.map_congr_left fun d hd => (h d hd).props.2
  have h3 : ∀ l : List (CodeDecl .impure), (l.map (fun _ => 0)).sum = 0 := by
    intro l; induction l <;> simp_all
  simp [h1, h2, h3]

theorem reuseFastF_props
    (L : LetVals)
    (V R : List FVarId)
    (t : FVarId) (info : CtorInfo) (u : Bool)
    (xs : Array (Arg .impure))
    (rjp p : FVarId) (hxs : ∀ y, Arg.fvar y ∈ xs.toList → y ∈ V)
    : Code.binders (reuseFastF L t info u xs rjp p) = []
      ∧ Code.resetCount (reuseFastF L t info u xs rjp p) = 0
      ∧ Code.EPre L V R (reuseFastF L t info u xs rjp p) := by
  have : ∀ n,
      n ≤ xs.size
        → Code.binders ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
              if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code)
            = []
          ∧ Code.resetCount ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
              if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code)
            = 0
          ∧ Code.EPre L V R
            ((List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
              if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code) := by
    intro n hn
    induction n with
    | zero => simp [Code.binders, Code.resetCount, Code.EPre]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [range_foldl_succ]
      split
      · refine ⟨by simpa [Code.binders] using h1, by simpa [Code.resetCount] using h2, ?_, h3⟩
        intro y hy
        apply hxs
        rw [← hy, getElem!_pos xs n (by omega)]
        exact Array.mem_toList_iff.2 (Array.getElem_mem _)
      · exact ⟨h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := this xs.size (Nat.le_refl _)
  unfold reuseFastF
  split
  · exact ⟨
      by simpa [Code.binders] using h1,
      by simpa [Code.resetCount] using h2,
      by simpa [Code.EPre] using h3
    ⟩
  · exact ⟨h1, h2, h3⟩

theorem remapSetsF_props
    (a : FVarId) (sets : Array (CodeDecl .impure)) (h : ∀ d ∈ sets.toList, IsSet d)
    : ∀ d ∈ (remapSetsF a sets).toList, IsSet d ∧ ∃ d₀ ∈ sets.toList, setVal? d = setVal? d₀ := by
  intro d hd
  simp only [remapSetsF, Array.toList_map, List.mem_map] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := hd
  have := h d₀ hd₀
  refine ⟨?_, d₀, hd₀, ?_⟩ <;> cases d₀ <;> simp_all [IsSet, setVal?]
  all_goals split <;> simp_all

theorem triple_pure
    {α : Type} {P : Prop} {Q : CompilerM.Assn} {x : CompilerM α} {post : α → CompilerM.Assn}
    {epost : Exception → Prop} (h : P → ⦃Q⦄ x ⦃post; epost⦄)
    : ⦃fun ctx s => P ∧ Q ctx s⦄ x ⦃post; epost⦄ := by
  rw [CompilerM.triple_iff]; intro ctx s ⟨hp, hq⟩; exact CompilerM.triple_iff.1 (h hp) ctx s hq

/-- A specification for a fixed initial state holds for every initial state. -/
theorem triple_of_state
    {α : Type} {x : CompilerM α} {P : CompilerM.State → CompilerM.Assn} {post : α → CompilerM.Assn}
    {epost : Exception → Prop} (h : ∀ s₀, ⦃fun ctx s => s = s₀ ∧ P s₀ ctx s⦄ x ⦃post; epost⦄)
    : ⦃fun ctx s => P s ctx s⦄ x ⦃post; epost⦄ :=
  ⟨fun ctx s hp => (h s).le_wp ctx s ⟨rfl, hp⟩⟩

@[spec]
theorem partitionSelfSets_spec
    (p : FVarId) (sets : Array (CodeDecl .impure))
    {post : Array (CodeDecl .impure) × Array (CodeDecl .impure) → CompilerM.Assn}
    {epost : Exception → Prop}
    : ⦃fun ctx s => (∀ d ∈ sets.toList, IsSet d) ∧ post (partitionF (lv s) p sets) ctx s⦄
      partitionSelfSets p sets
      ⦃post; epost⦄ :=
  triple_pure fun hsets =>
    triple_of_state fun s₀ => by
      unfold partitionSelfSets
      vcgen invariants
        · fun pref _ (acc : Array (CodeDecl .impure) × Array (CodeDecl .impure)) ctx s =>
            s = s₀
              ∧ acc
                = (
                  (pref.filter (! isSelfSetF (lv s₀) p ·)).toArray,
                  (pref.filter (isSelfSetF (lv s₀) p)).toArray
                )
              ∧ post (partitionF (lv s₀) p sets) ctx s
      case vc1 => assumption
      case vc2 => rfl
      case vc3 =>
        rename_i hacc hpost
        simp only [Prod.mk.injEq] at hacc
        obtain ⟨rfl, rfl⟩ := hacc
        have e1
            : sets.filter (isSelfSetF (lv s₀) p)
              = (sets.toList.filter (isSelfSetF (lv s₀) p)).toArray := by
          apply Array.ext'; simp
        have e2
            : sets.filter (! isSelfSetF (lv s₀) p ·)
              = (sets.toList.filter (! isSelfSetF (lv s₀) p ·)).toArray := by
          apply Array.ext'; simp
        simp only [partitionF, e1, e2] at hpost
        exact hpost
      case vc10 =>
        rename_i x h1 h2 h3 hcur
        have hm : x ∈ sets.toList := by rw [← hcur, ‹sets.toList = _ ++ _ :: _›]; simp
        have := hsets _ hm
        cases x <;> simp only [IsSet] at this
          <;> first
            | exact this.elim
            | exact h1 _ _ _ rfl
            | exact h2 _ _ _ rfl
            | exact h3 _ _ _ _ _ rfl
      all_goals simp_all (config := { zetaDelta := true }) [List.filter_append, isSelfSetF]

@[spec]
theorem reuseFastPath_spec
    (t : FVarId) (info : CtorInfo) (u : Bool) (args : Array (Arg .impure)) (contJpId p : FVarId)
    {post : Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s => post (reuseFastF (lv s) t info u args contJpId p) ctx s⦄
      processResetCont.mkFastPath t info u args contJpId p
      ⦃post; epost⦄ :=
  triple_of_state fun s₀ => by
    unfold processResetCont.mkFastPath
    simp only [Std.Rco.forIn'_eq_forIn'_toList]
    vcgen invariants
      · fun pref _ (acc : Code .impure) ctx s =>
          s = s₀
            ∧ acc
              = (List.range pref.length).foldl (init := .jmp contJpId #[.fvar t]) (fun code idx =>
                if ! isSelfOsetF (lv s₀) p idx args[idx]! then
                  .oset t idx args[idx]! code
                else
                  code)
            ∧ post (reuseFastF (lv s₀) t info u args contJpId p) ctx s
    all_goals simp only [reuseFastF] at *
    all_goals try obtain ⟨rfl, hlt⟩ := range_eq_append ‹_›
    all_goals try rw [getElem!_pos args _ ‹_›]
    all_goals simp_all [range_foldl_succ]

theorem resetFastPath_spec
    (L : LetVals) (V : List FVarId) (p : FVarId) (mask : Mask) (rj c : FVarId)
    {post : Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun ctx s =>
      SI L V σ s
        ∧ ∀ us s',
          Fresh s.ngen s'.ngen (fastNames mask us mask.size) → SI L V σ s'
            → post (resetFastF p mask rj c us) ctx s'⦄
      Code.expandResetReuse.mkFastPath p mask rj c
      ⦃post; epost⦄ :=
  triple_of_state
    (P := fun s₀ ctx s =>
      SI L V σ s
        ∧ ∀ us s',
          Fresh s₀.ngen s'.ngen (fastNames mask us mask.size) → SI L V σ s'
            → post (resetFastF p mask rj c us) ctx s')
    fun s₀ => by
      unfold Code.expandResetReuse.mkFastPath
      simp only [Std.Rco.forIn'_eq_forIn'_toList]
      vcgen invariants
        · fun pref _ (acc : Code .impure) ctx s =>
            ∃ us,
              acc = (List.range pref.length).foldl (resetFastStep p mask us)
                  (.jmp rj #[.fvar p, .fvar c])
                ∧ Fresh s₀.ngen s.ngen (fastNames mask us pref.length) ∧ SI L V σ s
                ∧ ∀ us s',
                  Fresh s₀.ngen s'.ngen (fastNames mask us mask.size) → SI L V σ s'
                    → post (resetFastF p mask rj c us) ctx s'
      case vc1 =>
        rename_i h1 hsi hpost
        subst h1
        exact ⟨fun _ => default, rfl, by simpa [fastNames] using Fresh.refl _, hsi, hpost⟩
      case vc2 =>
        rename_i h
        obtain ⟨us, hb, hfr, hsi, hpost⟩ := h
        subst hb
        simp only [Nat.length_toList_rco, Nat.sub_zero] at hfr ⊢
        exact hpost us _ hfr hsi
      case vc3 =>
        rename_i pref cur suff hr b _ _ h hm
        obtain ⟨rfl, hlt⟩ := range_eq_append hr
        obtain ⟨us, hb, hfr, hsi, hpost⟩ := h
        subst hb
        have hm' : mask[pref.length]!.isSome = true := by rw [getElem!_pos mask _ hlt]; exact hm
        refine ⟨us, ?_, ?_, hsi, hpost⟩
        · rw [List.length_append, List.length_singleton, range_foldl_succ]
          simp [resetFastStep, hm']
        · rw [List.length_append, List.length_singleton, fastNames_succ]; simpa [hm'] using hfr
      case vc4 =>
        rename_i pref cur suff hr b _ _ h hm
        obtain ⟨rfl, hlt⟩ := range_eq_append hr
        obtain ⟨us, hb, hfr, hsi, hpost⟩ := h
        subst hb
        have hm' : mask[pref.length]!.isSome = false := by
          rw [getElem!_pos mask _ hlt]; simpa using hm
        have hagree
            : ∀ i,
              i < pref.length
                → us i
                  = (fun i => if i = pref.length then (decl.fvarId, decl.binderName) else us i)
                    i := fun i hi => by
          simp only [show i ≠ pref.length by omega, ↓ reduceIte]
        refine ⟨
          (fun i => if i = pref.length then (decl.fvarId, decl.binderName) else us i),
          ?_,
          ?_,
          hsi.addLet _ rfl _,
          hpost
        ⟩
        · rw [List.length_append, List.length_singleton, range_foldl_succ,
            ← foldl_range_congr _ _ _ _ (fun x i hi => by unfold resetFastStep; rw [hagree i hi])]
          simp only [resetFastStep, hm', ↓ reduceIte, Bool.false_eq_true]
          rfl
        · rw [List.length_append, List.length_singleton, fastNames_succ,
            ← fastNames_congr mask _ hagree]
          simp only [hm', Bool.false_eq_true, ↓ reduceIte]
          exact Fresh.trans hfr (Fresh.next _)

@[spec]
theorem mkIf_spec
    (discr : FVarId) (dt rt : Expr) (t e : Code .impure)
    {post : Code .impure → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃post (mkIfF discr dt rt t e)⦄ mkIf discr dt rt t e ⦃post; epost⦄ := by
  vcgen [mkIf]; exact ‹_›

theorem PStep.cont
    {L : LetVals} {V R : List FVarId} {T : TMap} {t p f : FVarId} {rt : Expr}
    {k₀ c₀ k k' c c' : Code .impure} {g g' : NameGenerator}
    (h : PStep L V R T t p f rt k₀ k k' g g')
    (hpr : Code.PRT L (T.set t (some (p, f))) rt k₀ k' → Code.PRT L (T.set t (some (p, f))) rt c₀ c')
    (hep : Code.EPre L V R k' → Code.EPre L V R c')
    (hrc : ∃ m,
      Code.resetCount c' = m + Code.resetCount k' ∧ Code.resetCount c = m + Code.resetCount k)
    (hb : ∃ pre, Code.binders c = pre ++ Code.binders k ∧ Code.binders c' = pre ++ Code.binders k')
    : PStep L V R T t p f rt c₀ c c' g g' := by
  obtain ⟨h1, h2, h3, ts, hfr, hperm⟩ := h
  obtain ⟨pre, hb1, hb2⟩ := hb
  obtain ⟨m, hr1, hr2⟩ := hrc
  refine ⟨hpr h1, hep h2, by omega, ts, hfr, ?_⟩
  rw [hb1, hb2, List.append_assoc]
  exact hperm.append_left pre

theorem Alts.EPre_mem {L : LetVals} {V R : List FVarId}
    : ∀ {alts : List (Alt .impure)}, Alts.EPre L V R alts → ∀ a ∈ alts, Code.EPre L V R a.getCode
  | [], _, _, ha => by cases ha
  | b :: bs, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | hb
    · cases a <;> simp_all [Alts.EPre, Alt.getCode]
    · cases b <;> simp only [Alts.EPre] at h <;> first | exact Alts.EPre_mem h.2 a hb | exact h.elim

theorem partitionF_congr
    {L L' : LetVals} {p : FVarId} {sets : Array (CodeDecl .impure)}
    (h : ∀ d ∈ sets.toList, isSelfSetF L p d = isSelfSetF L' p d)
    : partitionF L p sets = partitionF L' p sets := by
  simp only [partitionF, Prod.mk.injEq]
  constructor <;> apply Array.ext' <;> simp only [Array.toList_filter]
    <;> exact List.filter_congr fun d hd => by rw [h d hd]

theorem reuseFastF_congr
    {L L' : LetVals}
    (t : FVarId) (info : CtorInfo) (u : Bool)
    {xs : Array (Arg .impure)} (rjp p : FVarId)
    (h : ∀ idx, idx < xs.size → isSelfOsetF L p idx xs[idx]! = isSelfOsetF L' p idx xs[idx]!)
    : reuseFastF L t info u xs rjp p = reuseFastF L' t info u xs rjp p := by
  unfold reuseFastF
  rw [foldl_range_congr _ _ _ _ (fun x i hi => by rw [h i hi])]

theorem DeclEPre.setVal
    {L : LetVals} {V R : List FVarId} {d : CodeDecl .impure} (h : DeclEPre L V R d)
    {y : FVarId} (hy : setVal? d = some y)
    : y ∈ V := by
  cases d <;> simp_all [DeclEPre, setVal?]
  all_goals (rename_i a _; cases a <;> simp_all)

theorem IsSet.declEPre
    {L : LetVals} {V R : List FVarId} {d : CodeDecl .impure}
    (hs : IsSet d) (h : ∀ y, setVal? d = some y → y ∈ V)
    : DeclEPre L V R d := by
  cases d <;> simp_all [DeclEPre, setVal?, IsSet]

theorem SI.selfSet
    {L : LetVals} {V : List FVarId} {s : CompilerM.State} (h : SI L V σ s)
    (p : FVarId)
    {d : CodeDecl .impure} (hd : ∀ y, setVal? d = some y → y ∈ V)
    : isSelfSetF (lv s) p d = isSelfSetF L p d :=
  isSelfSetF_congr (fun y hy => h.1 y (hd y hy)) p

/-- Code that begins with a `oset`, `uset`, or `sset` instruction. -/
def IsSetCode : Code .impure → Prop
  | .oset .. | .uset .. | .sset .. => True
  | _ => False

theorem collectGoF_nonset
    {r : FVarId} {sets : Array (CodeDecl .impure)} {c : Code .impure} (h : ¬ IsSetCode c)
    : collectGoF r sets c = (sets, c) := by
  cases c <;> simp_all [IsSetCode, collectGoF]

theorem Code.PRT.nonset
    {L : LetVals} {T : TMap} {rt : Expr} {c₀ c : Code .impure}
    (h : Code.PRT L T rt c₀ c) (h₀ : ¬ IsSetCode c₀)
    : ¬ IsSetCode c := by
  cases h <;> simp_all [IsSetCode]

theorem collectGoF_prt_nonset
    {L : LetVals} {T : TMap} {rt : Expr} {r : FVarId} {k₀ k : Code .impure}
    {sets : Array (CodeDecl .impure)} (hk : Code.PRT L T rt k₀ k) (h₀ : ¬ IsSetCode k₀)
    : (collectGoF r sets k).1 = (collectGoF r sets k₀).1
      ∧ Code.PRT L T rt (collectGoF r sets k₀).2 (collectGoF r sets k).2 := by
  rw [collectGoF_nonset h₀, collectGoF_nonset (hk.nonset h₀)]
  exact ⟨rfl, hk⟩

theorem collectGoF_prt {L : LetVals} {T : TMap} {rt : Expr} (r : FVarId)
    : ∀ (k₀ : Code .impure) {k : Code .impure} (sets : Array (CodeDecl .impure)),
      Code.PRT L T rt k₀ k
        → (collectGoF r sets k).1 = (collectGoF r sets k₀).1
          ∧ Code.PRT L T rt (collectGoF r sets k₀).2 (collectGoF r sets k).2
  | .oset x i y k₀ h, _, sets, hk => by
    cases hk with
    | oset hk' =>
      simp only [collectGoF, Code.toCodeDecl!]
      by_cases hc : (r != x) = true
      · simp only [hc, ↓ reduceIte]; exact ⟨trivial, .oset hk'⟩
      · simp only [hc, Bool.false_eq_true, ↓ reduceIte]; exact collectGoF_prt r k₀ _ hk'
  | .uset x i y k₀ h, _, sets, hk => by
    cases hk with
    | uset hk' =>
      simp only [collectGoF, Code.toCodeDecl!]
      by_cases hc : (r != x) = true
      · simp only [hc, ↓ reduceIte]; exact ⟨trivial, .uset hk'⟩
      · simp only [hc, Bool.false_eq_true, ↓ reduceIte]; exact collectGoF_prt r k₀ _ hk'
  | .sset x i o y ty k₀ h, _, sets, hk => by
    cases hk with
    | sset hk' =>
      simp only [collectGoF, Code.toCodeDecl!]
      by_cases hc : (r != x) = true
      · simp only [hc, ↓ reduceIte]; exact ⟨trivial, .sset hk'⟩
      · simp only [hc, Bool.false_eq_true, ↓ reduceIte]; exact collectGoF_prt r k₀ _ hk'
  | .let .., _, sets, hk | .letValues .., _, sets, hk | .jp .., _, sets, hk | .jmp .., _, sets, hk | .cases .., _, sets, hk
  | .return .., _, sets, hk | .returnValues .., _, sets, hk | .unreach .., _, sets, hk | .setTag .., _, sets, hk
  | .inc .., _, sets, hk | .dec .., _, sets, hk | .del .., _, sets, hk | .fun .., _, sets, hk =>
    collectGoF_prt_nonset hk (by simp [IsSetCode])

theorem Code.PRT.sets {L : LetVals} {T : TMap} {rt : Expr} {k k' : Code .impure}
    : ∀ {ds : List (CodeDecl .impure)},
      (∀ d ∈ ds, IsSet d) → Code.PRT L T rt k k'
        → Code.PRT L T rt (ds.foldr attachCodeDecl k) (ds.foldr attachCodeDecl k')
  | [], _, h => h
  | d :: ds, hs, h => by
    have ih := Code.PRT.sets (fun d hd => hs d (List.mem_cons_of_mem _ hd)) h
    have hd := hs d List.mem_cons_self
    cases d <;> simp only [IsSet] at hd <;> simp only [List.foldr_cons, attachCodeDecl]
    · exact .oset ih
    · exact .uset ih
    · exact .sset ih

theorem collectF_isSet
    (r : FVarId) {k : Code .impure} {sets : Array (CodeDecl .impure)} {k₀ : Code .impure}
    (h : collectF r k = (sets, k₀))
    : ∀ d ∈ sets.toList, IsSet d := by
  have := (collectF_props r k).2; rw [h] at this; exact this

theorem pRC_spec (L : LetVals) (V R : List FVarId) (t p f : FVarId) (ht : t ∈ R)
    : ∀ (code : Code .impure) (retTy : Expr) {T : TMap} {c₀ : Code .impure},
      T t = none → Code.PRT L T retTy c₀ code → Code.EPre L V R code
        → ∀ (post : Code .impure → CompilerM.Assn) (epost : Exception → Prop),
          ⦃fun ctx s =>
            SI L V σ s
              ∧ ∀ c' s',
                PStep L V R T t p f retTy c₀ code c' s.ngen s'.ngen → SI L V σ s'
                  → post c' ctx s'⦄
          processResetCont t code p f retTy
          ⦃post; epost⦄
  | .dec y n c pe o k h, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt with
    | dec hy' hk₀ =>
      rw [processResetCont]
      by_cases hy : t = y
      · subst hy
        have hn := hpre.1 ht
        simp only [beq_self_eq_true, ↓ reduceIte, hn]
        vcgen
        rename_i hsi hpost
        exact hpost _ _
          ⟨.decT (p := p) (f := f) (by simp [TMap.set]) rfl (by rw [TMap.set_set_none hT]; exact hk₀),
            hpre.2, rfl, [], Fresh.refl _, by simp [Code.binders]⟩
          hsi
      · have ih := pRC_spec L V R t p f ht k retTy hT hk₀ hpre.2
        simp only [show (t == y) = false by simpa using hy, Bool.false_eq_true, ↓ reduceIte,
          Code.updateCont!]
        vcgen [ih]
        all_goals first | assumption | skip
        rename_i hpost _ hk hs
        exact hpost _ _
          (hk.cont (.dec (by simp [TMap.set, Ne.symm hy, hy']))
            (fun h => ⟨hpre.1, h⟩)
            ⟨0, by simp [Code.resetCount], by simp [Code.resetCount]⟩
            ⟨[], by simp [Code.binders]⟩)
          hs
  | .del x k h, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    rw [processResetCont]
    simp only [Code.updateCont!]
    cases hprt with
    | del hk₀ =>
      have ih := pRC_spec L V R t p f ht k retTy hT hk₀ hpre
      vcgen [ih]
      all_goals first | assumption | skip
      rename_i hpost _ hk hs
      exact hpost _ _
        (hk.cont .del id ⟨0, by simp [Code.resetCount], by simp [Code.resetCount]⟩
          ⟨[], by simp [Code.binders]⟩)
        hs
    | @decT _ _ _ p' f' _ _ _ _ _ _ _ _ hTx hn hk₀ =>
      have hxt : x ≠ t := fun he => by subst he; rw [hT] at hTx; cases hTx
      have ih := pRC_spec L V R t p f ht k retTy (by simp [TMap.set, Ne.symm hxt, hT]) hk₀ hpre
      vcgen [ih]
      all_goals first | assumption | skip
      rename_i hpost _ hk hs
      obtain ⟨h1, h2, h3, ts, hfr, hperm⟩ := hk
      rw [TMap.set_comm T hxt] at h1
      exact hpost _ _
        ⟨.decT (p := p') (f := f') (by simp [TMap.set, hxt, hTx]) hn h1, h2,
          by simpa [Code.resetCount] using h3,
          ts, hfr, by simpa [Code.binders] using hperm⟩
        hs
  | .oset _ _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost
  | .uset _ _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost
  | .sset _ _ _ _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost
  | .inc _ _ _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost
  | .setTag _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rename_i hk₀
    have ih := pRC_spec L V R t p f ht k retTy hT hk₀ (by first | exact hpre.2 | exact hpre)
    rw [processResetCont]
    simp only [Code.updateCont!]
    vcgen [ih]
    all_goals first | assumption | skip
    rename_i hpost _ hk hs
    exact hpost _ _
      (hk.cont
        (fun h => by constructor; exact h)
        (fun h => by first | exact ⟨hpre.1, h⟩ | exact h)
        ⟨0, by simp [Code.resetCount], by simp [Code.resetCount]⟩
        ⟨[], by simp [Code.binders]⟩)
      hs
  | .letValues ps _ _ k _, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rename_i hk₀
    have ih := pRC_spec L V R t p f ht k retTy hT hk₀ hpre
    rw [processResetCont]
    simp only [Code.updateCont!]
    vcgen [ih]
    all_goals first | assumption | skip
    rename_i hpost _ hk hs
    exact hpost _ _
      (hk.cont
        .letValues
        id
        ⟨0, by simp [Code.resetCount], by simp [Code.resetCount]⟩
        ⟨ps.toList.map (·.fvarId), by simp [Code.binders]⟩)
      hs
  | .jmp j as, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rw [processResetCont]; vcgen
    rename_i hsi hpost
    exact hpost _ _ ⟨.jmp, hpre, rfl, [], Fresh.refl _, by simp⟩ hsi
  | .return x, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rw [processResetCont]; vcgen
    rename_i hsi hpost
    exact hpost _ _ ⟨.ret, hpre, rfl, [], Fresh.refl _, by simp⟩ hsi
  | .returnValues as h, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rw [processResetCont]; vcgen
    rename_i hsi hpost
    exact hpost _ _ ⟨.retValues, hpre, rfl, [], Fresh.refl _, by simp⟩ hsi
  | .unreach ty, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt
    rw [processResetCont]; vcgen
    rename_i hsi hpost
    exact hpost _ _ ⟨.unreach, hpre, rfl, [], Fresh.refl _, by simp⟩ hsi
  | .fun _ _ h, _, _, _, _, _, _, _, _ => by cases h
  | .jp ⟨j, bn, ps, ty, b⟩ k, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt with
    | jp hb₀ hk₀ =>
      have ihb := pRC_spec L V R t p f ht b ty hT hb₀ hpre.1
      have ihk := pRC_spec L V R t p f ht k retTy hT hk₀ hpre.2
      rw [processResetCont]
      simp only [Code.updateFun!, FunDecl.updateValue, FunDecl.value,
        FunDecl.type, FunDecl.params]
      vcgen [ihb, ihk]
      all_goals first | assumption | (rename_i h; exact h.updFun _) | skip
      rename_i hpost _ _ hb _ _ hk hs'
      obtain ⟨hb1, hb2, hb3, tb, hfb, hpb⟩ := hb
      obtain ⟨hk1, hk2, hk3, tk, hfk, hpk⟩ := hk
      refine hpost _ _ ⟨.jp hb1 hk1, ⟨hb2, hk2⟩, ?_, tb ++ tk, Fresh.trans hfb hfk, ?_⟩ hs'
      · simp only [Code.resetCount] at *; omega
      · simp only [Code.binders, List.cons_append, List.append_assoc]
        refine List.Perm.cons _ (List.Perm.append_left _ ?_)
        simpa only [List.append_assoc] using perm_two hpb hpk
    | @reuseT _ _ t' p' f' decl' info' u' xs' h' k' sets' k₀' _ _ _ a' abn' hv' hT' hcol' hb₀ =>
      have hne : t ≠ t' := fun he => by subst he; rw [hT] at hT'; cases hT'
      have ihb := pRC_spec L V R t p f ht b ty (by simp [TMap.set, hne, hT]) hb₀ hpre.1
      have ihk := pRC_plain t p f
        (mkIfF f' uint8 ty
          (reuseSlowF decl' info' xs' j a' abn' (partitionF L p' sets').1)
          (reuseFastF L t' info' u' xs' j p'))
        ty
        (mkIfF_plain
          (reuseSlowF_plain decl' info' xs' j a' abn' (partitionF_fst_isSet (collectF_isSet _ hcol')))
          (reuseFastF_plain L t' info' u' xs' j p'))
      rw [processResetCont]
      simp only [Code.updateFun!, FunDecl.updateValue, FunDecl.value,
        FunDecl.type, FunDecl.params]
      vcgen [ihb, ihk]
      all_goals first | assumption | (rename_i h; exact h.updFun _) | skip
      rename_i hpost _ _ hb hs'
      obtain ⟨hb1, hb2, hb3, tb, hfb, hpb⟩ := hb
      rw [TMap.set_comm T (Ne.symm hne)] at hb1
      refine hpost _ _
        ⟨.reuseT hv' (by simp [TMap.set, Ne.symm hne, hT']) hcol' hb1, ⟨hb2, hpre.2⟩,
          by simp only [Code.resetCount] at *; omega, tb, hfb, ?_⟩
        (hs'.updFun _)
      simp only [Code.binders, List.cons_append, List.append_assoc]
      refine List.Perm.cons _ (List.Perm.append_left _ ?_)
      have h0 := perm_two hpb (List.Perm.refl (Code.binders (mkIfF f' uint8 ty
        (reuseSlowF decl' info' xs' j a' abn' (partitionF L p' sets').1)
        (reuseFastF L t' info' u' xs' j p')) ++ []))
      grind
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt with
    | @cases _ _ _ _ _ alts₀ _ ha₀ =>
      have hf
          : ∀ a₀ a, a₀ ∈ alts₀ → a ∈ alts → Alt.PRT L T rt a₀ a →
            ∀ (post : Alt .impure → CompilerM.Assn) (epost : Exception → Prop),
            ⦃fun ctx s =>
              SI L V σ s
                ∧ ∀ a' s', AltPStep L V R T t p f rt a₀ a a' s s' → SI L V σ s'
                  → post a' ctx s'⦄
            a.mapCodeM (processResetCont t · p f rt)
            ⦃post; epost⦄ := by
        intro a₀ a _ ha hra post epost
        have : sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) :=
          sizeOf_lt_cases (by simpa using ha)
        have ih := pRC_spec L V R t p f ht a.getCode rt hT hra.getCode (Alts.EPre_mem hpre a ha)
        rw [Alt.mapCodeM_eq]
        vcgen [ih]
        all_goals first | assumption | skip
        rename_i hpost _ _ hk hs
        exact hpost _ _ ⟨_, rfl, hk⟩ hs
      have hl := list_mapM_chain₂ (SI L V σ) _ (Alt.PRT L T rt) (AltPStep L V R T t p f rt)
        ha₀.forall₂ hf
      rw [processResetCont]
      simp only [Code.updateAlts!, Array.mapMonoM_eq_mapM,
        Array.mapM_eq_mapM_toList, Cases.alts, Cases.resultType]
      vcgen [hl]
      all_goals first | assumption | skip
      rename_i hpost _ _ hc hs
      obtain ⟨h1, h2, h3, ts, hfr, hperm⟩ := chain_altPStep ha₀ hc
      refine hpost _ _ ⟨?_, ?_, ?_, ts, hfr, ?_⟩ hs
      · simpa [Cases.updateAlts] using Code.PRT.cases (tn := tn) (crt := rt) (d := d) (rt := retTy) h1
      · simpa [Cases.updateAlts, Code.EPre] using h2
      · simpa [Cases.updateAlts, Code.resetCount] using h3
      · simpa [Cases.updateAlts, Code.binders] using hperm
  | .let decl k, retTy, T, c₀, hT, hprt, hpre, post, epost => by
    cases hprt with
    | @let_ _ _ _ k₀' _ hre₀ hk₀ =>
      have ih := pRC_spec L V R t p f ht k retTy hT hk₀ hpre.2
      rw [processResetCont]
      split
      · rename_i _ y info u xs hv
        split
        · vcgen [ih]
          all_goals first | assumption | skip
          rename_i hne _ _ _ hpost _ hk hs
          simp only [Code.updateCont!]
          refine hpost _ _
            (hk.cont (.let_ fun t' _ _ _ _ he => ?_)
              (fun h => ⟨hpre.1, h⟩)
              ⟨Code.resetCount (.let decl (.return default)),
                by cases decl.value <;> simp [Code.resetCount],
                by cases decl.value <;> simp [Code.resetCount]⟩
              ⟨[decl.fvarId], by simp [Code.binders]⟩)
            hs
          have hnt' : t' ≠ t := by rw [hv] at he; cases he; simpa using Ne.symm (by simpa using hne)
          simp [TMap.set, hnt', hre₀ _ _ _ _ _ he]
        · rename_i heq
          have hty : t = y := by simpa using heq
          subst hty
          have hS := reuseSlowPath_spec (σ := σ) L V decl info xs
          obtain ⟨hk, hsets⟩ := collectF_props decl.fvarId k
          obtain ⟨sets, k₁, hsk⟩ : ∃ a b, collectF decl.fvarId k = (a, b) := ⟨_, _, rfl⟩
          rw [hsk] at hk hsets
          simp only at hk hsets
          subst hk
          obtain ⟨hcol1, hcol2⟩ := collectGoF_prt decl.fvarId k₀' #[] hk₀
          have hcol' : collectGoF decl.fvarId #[] (attachCodeDecls sets k₁) = (sets, k₁) := hsk
          rw [hcol'] at hcol1 hcol2
          have hcol₀ : collectF decl.fvarId k₀' = (sets, (collectGoF decl.fvarId #[] k₀').2) :=
            Prod.ext hcol1.symm rfl
          have hepk := hpre.2
          rw [attach_EPre] at hepk
          have hvals : ∀ d ∈ sets.toList, ∀ y, setVal? d = some y → y ∈ V := fun d hd y hy =>
            (hepk.1 d hd).setVal hy
          have hlet := hpre.1
          simp only [LetEPre, hv] at hlet
          have hnec : ∀ d ∈ (partitionF L p sets).2.toList, d ∈ sets.toList := by
            simp +contextual [partitionF]
          have hself : ∀ d ∈ (partitionF L p sets).1.toList, d ∈ sets.toList := by
            simp +contextual [partitionF]
          have hfast
              : ∀ (L' : LetVals),
                (∀ y ∈ V, projOf (L' y) = projOf (L y))
                  → ∀ rjp, reuseFastF L' t info u xs rjp p = reuseFastF L t info u xs rjp p := by
            intro L' hL rjp
            refine reuseFastF_congr t info u rjp p fun idx hidx => ?_
            generalize hx : xs[idx]! = x
            cases x with
            | fvar y =>
              have hy : y ∈ V :=
                hlet.1 y (by
                  rw [← hx, getElem!_pos xs idx hidx]
                  exact Array.mem_toList_iff.2 (Array.getElem_mem _))
              exact isSelfOsetF_congr (hL y hy) p idx
            | erased => rfl
            | type _ h => cases h
          obtain ⟨hnb, hnr⟩ := sets_props (fun d hd => hsets d (hnec d hd)) k₁
          obtain ⟨hkb, hkr⟩ := sets_props hsets k₁
          vcgen [hS]
          case vc1 => rename_i h; rw [hsk] at h; exact hsets _ h
          case vc2 => exact SI.addFun ‹_› _ _
          case vc3 =>
            rename_i ctx s hsi hpost a abn s₂ hfr hs2
            have hpart : partitionF (lv s) p sets = partitionF L p sets :=
              partitionF_congr fun d hd => hsi.selfSet p (hvals d hd)
            simp (config := { zetaDelta := true }) only [hsk, hpart, hfast _ hs2.1, FunDecl.fvarId]
            have hrm := remapSetsF_props a _ (fun d hd => hsets d (hself d hd))
            obtain ⟨hfb, hfr', hfe⟩ := reuseFastF_props L V R t info u xs ⟨s.ngen.curr⟩ p hlet.1
            obtain ⟨hrb, hrr⟩ :=
              sets_props (fun d hd => (hrm d hd).1) (Code.jmp ⟨s.ngen.curr⟩ #[Arg.fvar a])
            refine hpost _ _
              ⟨
                .reuseT hv (by simp [TMap.set]) hcol₀ ?_,
                ⟨?_, ?_, ?_, trivial⟩,
                ?_,
                [⟨s.ngen.curr⟩, a],
                Fresh.trans (Fresh.next _) hfr,
                ?_
              ⟩
              (hs2.erase _ hlet.2)
            · rw [TMap.set_set_none hT, attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr]
              exact Code.PRT.sets (partitionF_snd_isSet hsets) hcol2
            · rw [attach_EPre]; exact ⟨fun d hd => hepk.1 d (hnec d hd), hepk.2⟩
            · exact hfe
            · refine ⟨trivial, ?_⟩
              rw [attach_EPre]
              refine ⟨fun d hd => (hrm d hd).1.declEPre fun y hy => ?_, trivial⟩
              obtain ⟨d₀, hd₀, he⟩ := (hrm d hd).2
              exact hvals d₀ (hself d₀ hd₀) y (he ▸ hy)
            · simp only [Code.resetCount, reuseSlowF, mkIfF, Alts.resetCount, hnr, hfr', hrr, hkr, hv,
                Bool.false_eq_true, ↓ reduceIte]
              omega
            · simp only [Code.binders, reuseSlowF, mkIfF, Alts.binders, hnb, hfb, hrb, hkb, List.map,
                List.cons_append, List.nil_append, List.append_nil]
              grind
      · vcgen [ih]
        all_goals first | assumption | skip
        rename_i hnr _ _ _ hpost _ hk hs
        simp only [Code.updateCont!]
        exact hpost _ _
          (hk.cont (.let_ fun t' info u xs _ he => by
              have : t' ≠ t := fun ht' => by subst ht'; exact hnr t' info u xs he
              simp [TMap.set, this, hre₀ _ _ _ _ _ he])
            (fun h => ⟨hpre.1, h⟩)
            ⟨Code.resetCount (.let decl (.return default)),
              by cases decl.value <;> simp [Code.resetCount],
              by cases decl.value <;> simp [Code.resetCount]⟩
            ⟨[decl.fvarId], by simp [Code.binders]⟩)
          hs
termination_by code => sizeOf code
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (
        simp_wf
        simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *
        omega
      )

/-! ## `expandResetReuse` -/

set_option linter.unusedSimpArgs false in
theorem eraseGoF_binders (L : LetVals) (nFields : Nat) (targetId : FVarId)
    : ∀ (fuel : Nat) (ds keep : Array (CodeDecl .impure)) (mask : Mask),
      ((eraseGoF L nFields targetId ds keep mask fuel).1.toList
          ++ (eraseGoF L nFields targetId ds keep mask fuel).2.1.toList.reverse).flatMap declB
        = (ds.toList ++ keep.toList.reverse).flatMap declB
  | 0, ds, keep, mask => rfl
  | fuel + 1, ds, keep, mask => by
    rw [eraseGoF]
    split
    · rename_i hne
      have hsz : 0 < ds.size := by
        cases h : ds.size with
        | zero => simp [Array.isEmpty, h] at hne
        | succ _ => omega
      have h1 := toList_pop_append_back (ds := ds) hsz
      generalize ds.back! = d at h1 ⊢
      dsimp only
      split <;> (repeat' split)
        <;> first
          | rfl
          | (
              rw [eraseGoF_binders, ← h1]
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, declB,
                Array.toList_push, List.reverse_append, List.reverse_cons, List.reverse_nil,
                List.append_assoc, List.nil_append, List.singleton_append, List.append_nil,
                List.cons_append]
              done
            )
    · rfl

theorem eraseF_binders (L : LetVals) (nFields : Nat) (targetId : FVarId) (ds : Array (CodeDecl .impure))
    : (eraseF L nFields targetId ds).1.toList.flatMap declB = ds.toList.flatMap declB := by
  have := eraseGoF_binders L nFields targetId ds.size ds #[] (Array.replicate nFields none)
  simp only [eraseF, Array.toList_append, Array.toList_reverse]
  simpa using this

/--
Precondition for `Code.expandResetReuse code ds retTy fuel`, tracking both the original input
`(ds₀, c₀)` under pending tokens `(T₀, T)` (with `Decls.ERT L T₀ ds₀ ds.toList T` and
`Code.PRT L T rt c₀ code`) and the accumulated binder permutation from `bs₀` to `ds`.
-/
def ERPre
    (L : LetVals) (V R : List FVarId) (σ : CompilerM.State) (rt : Expr) (fuel : Nat)
    (T₀ T : TMap) (c₀ code : Code .impure)
    (ds : Array (CodeDecl .impure)) (ds₀ : List (CodeDecl .impure)) (bs₀ : List FVarId)
    (post : Code .impure → CompilerM.Assn)
    : CompilerM.Assn := fun ctx s =>
  Code.resetCount code ≤ fuel ∧ Code.EPre L V R code ∧ IncsOk V ds.toList
    ∧ Decls.ERT L T₀ ds₀ ds.toList T ∧ Code.PRT L T rt c₀ code
    ∧ (Code.binders (attachCodeDecls ds₀.toArray c₀)).Nodup
    ∧ (∀ x ∈ Code.binders (attachCodeDecls ds₀.toArray c₀), T₀ x = none)
    ∧ SI L V σ s
    ∧ ∃ g₀ tsPrev,
      Fresh g₀ s.ngen tsPrev ∧ (ds.toList.flatMap declB).Perm (bs₀ ++ tsPrev)
        ∧ ∀ c' s',
          Code.ERT L T₀ rt (attachCodeDecls ds₀.toArray c₀) c'
            → (∃ ts,
              Fresh g₀ s'.ngen ts
                ∧ (Code.binders c').Perm (bs₀ ++ Code.binders code ++ ts))
            → SI L V σ s'
            → post c' ctx s'

theorem attach_snoc (dsIn : List (CodeDecl .impure)) (d : CodeDecl .impure) (k : Code .impure)
    : attachCodeDecls (dsIn ++ [d]).toArray k
      = attachCodeDecls dsIn.toArray (attachCodeDecl d k) := by
  simp [attachCodeDecls_eq_foldr, List.foldr_append]

/-- Pushing a declaration step `(d₀, d)` onto the pending declaration lists. -/
theorem ERPre.push
    {L : LetVals} {V R : List FVarId} {rt : Expr} {fuel : Nat}
    {T₀ T T' : TMap} {k₀ k : Code .impure}
    {ds : Array (CodeDecl .impure)} {ds₀ : List (CodeDecl .impure)} {bs₀ : List FVarId}
    {d₀ d : CodeDecl .impure}
    {post : Code .impure → CompilerM.Assn} {ctx : CompilerM.Context} {s : CompilerM.State}
    (hdstep : Decls.ERT L T [d₀] [d] T') (hkprt : Code.PRT L T' rt k₀ k)
    (hincd : ∀ z n c p hh, d = .inc z n c p hh → 0 < n ∧ z ∈ V) (hr : declR d = 0)
    (h : ERPre L V R σ rt fuel T₀ T (attachCodeDecl d₀ k₀) (attachCodeDecl d k) ds ds₀ bs₀ post ctx s)
    : ERPre L V R σ rt fuel T₀ T' k₀ k (ds.push d) (ds₀ ++ [d₀]) (bs₀ ++ declB d) post ctx s := by
  obtain ⟨hrc, hep, hinc, hER, _, hnd, hT₀, hsi, g₀, tsPrev, hfr, hperm, hpost⟩ := h
  have hk := (attach_props L V R k [d]).1
  have hkb := (attach_props L V R k [d]).2.1
  have hkr := (attach_props L V R k [d]).2.2
  simp only [List.foldr_cons, List.foldr_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr]
    at hk hkb hkr
  refine ⟨
    by omega,
    (hk.1 hep).2,
    fun x hx => ?_,
    by simpa using Decls.ERT.append hER hdstep,
    hkprt,
    by rwa [attach_snoc],
    by rwa [attach_snoc],
    hsi,
    g₀,
    tsPrev,
    hfr,
    ?_,
    ?_
  ⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hinc x hx
    · exact hincd
  · simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    grind
  · rw [attach_snoc]; rw [hkb] at hpost
    simpa only [List.append_assoc] using hpost

theorem ERPre.finish
    {L : LetVals} {V R : List FVarId} {rt : Expr} {fuel : Nat}
    {T₀ T : TMap} {c₀ c c'' : Code .impure}
    {ds : Array (CodeDecl .impure)} {ds₀ : List (CodeDecl .impure)} {bs₀ : List FVarId}
    {post : Code .impure → CompilerM.Assn} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : ERPre L V R σ rt fuel T₀ T c₀ c ds ds₀ bs₀ post ctx s) (hER : Code.ERT L T rt c₀ c'')
    {ts : List FVarId}
    (hfr : Fresh s.ngen s'.ngen ts) (hb : (Code.binders c'').Perm (Code.binders c ++ ts))
    (hsi : SI L V σ s')
    : post (attachCodeDecls ds c'') ctx s' := by
  obtain ⟨-, -, -, hd, -, -, -, -, g₀, tsPrev, hfr₀, hperm, hpost⟩ := h
  refine hpost _ s' ?_ ⟨tsPrev ++ ts, Fresh.trans hfr₀ hfr, ?_⟩ hsi
  · rw [attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr]
    simpa using Code.ERT.attach hd hER
  · rw [attach_binders]
    grind

def AltEStep (L : LetVals) (T : TMap) (rt : Expr) (a₀ a a' : Alt .impure)
    (s s' : CompilerM.State) : Prop :=
  ∃ c',
    a' = Alt.updateCode a c' ∧ Code.ERT L T rt a₀.getCode c'
      ∧ ∃ ts, Fresh s.ngen s'.ngen ts ∧ (Code.binders c').Perm (Code.binders a.getCode ++ ts)

theorem chain_altEStep {L : LetVals} {T : TMap} {rt : Expr}
    {alts₀ alts : List (Alt .impure)} (ha : Alts.PRT L T rt alts₀ alts)
    : ∀ {alts' : List (Alt .impure)} {s s' : CompilerM.State},
      Chain₂ (AltEStep L T rt) alts₀ alts alts' s s'
        → Alts.ERT L T rt alts₀ alts'
          ∧ ∃ ts, Fresh s.ngen s'.ngen ts ∧ (Alts.binders alts').Perm (Alts.binders alts ++ ts) := by
  induction ha using Alts.PRT.rec (motive_1 := fun _ _ _ _ _ => True) with
  | nil =>
    intro alts' s s' h
    cases alts' with
    | nil => cases h; exact ⟨.nil, [], Fresh.refl _, by simp⟩
    | cons => cases h
  | ctorAlt _ _ _ ih =>
    intro alts' s s'' h
    cases alts' with
    | nil => cases h
    | cons a' as' =>
      obtain ⟨s', ⟨c', rfl, hER, ts, hfr, hperm⟩, hc⟩ := h
      obtain ⟨hER', ts', hfr', hperm'⟩ := ih hc
      simp only [Alt.updateCode, Alts.binders, Alt.getCode] at hperm ⊢
      exact ⟨.ctorAlt hER hER', ts ++ ts', Fresh.trans hfr hfr', perm_two hperm hperm'⟩
  | default _ _ _ ih =>
    intro alts' s s'' h
    cases alts' with
    | nil => cases h
    | cons a' as' =>
      obtain ⟨s', ⟨c', rfl, hER, ts, hfr, hperm⟩, hc⟩ := h
      obtain ⟨hER', ts', hfr', hperm'⟩ := ih hc
      simp only [Alt.updateCode, Alts.binders, Alt.getCode] at hperm ⊢
      exact ⟨.default hER hER', ts ++ ts', Fresh.trans hfr hfr', perm_two hperm hperm'⟩
  | _ => trivial

theorem Alts.binders_nodup_mem
    : ∀ {alts : List (Alt .impure)}, (Alts.binders alts).Nodup →
      ∀ a ∈ alts, (Code.binders a.getCode).Nodup ∧ ∀ x ∈ Code.binders a.getCode, x ∈ Alts.binders alts
  | [], _, _, ha => by cases ha
  | .ctorAlt _ k _ :: bs, hnd, a, ha
  | .default k :: bs, hnd, a, ha => by
    simp only [Alts.binders, List.nodup_append] at hnd
    rcases List.mem_cons.1 ha with rfl | hb
    · exact ⟨hnd.1, fun x hx => by simp [Alt.getCode] at hx; simp [Alts.binders, hx]⟩
    · obtain ⟨h1, h2⟩ := Alts.binders_nodup_mem hnd.2.1 a hb
      exact ⟨h1, fun x hx => by simp [Alts.binders, h2 x hx]⟩
  | .alt _ _ _ h :: _, _, _, _ => by cases h

theorem Alts.resetCount_mem
    : ∀ {alts : List (Alt .impure)} {a : Alt .impure},
      a ∈ alts → Code.resetCount a.getCode ≤ Alts.resetCount alts
  | [], _, ha => by cases ha
  | b :: bs, a, ha => by
    rcases List.mem_cons.1 ha with rfl | hb
    · cases a <;> simp [Alts.resetCount, Alt.getCode]
    · have := Alts.resetCount_mem hb
      cases b <;> simp only [Alts.resetCount] <;> omega

theorem wp_of_triple
    {α : Type} {x : CompilerM α} {Q : α → CompilerM.Assn} {E : Exception → Prop}
    {ctx : CompilerM.Context} {s : CompilerM.State} (h : ⦃fun c t => c = ctx ∧ t = s⦄ x ⦃Q; E⦄)
    : wp x Q E ctx s := by
  rw [Triple.iff] at h; exact h ctx s ⟨rfl, rfl⟩

theorem declR_let {decl : LetDecl .impure} (h : ∀ n p hh, decl.value ≠ .reset n p hh)
    : declR (.let decl) = 0 := by
  simp only [declR, attachCodeDecl, Code.resetCount]
  split <;> simp_all

theorem resetSlowF_binders (p : FVarId) (mask : Mask) (rj c : FVarId)
    : Code.binders (resetSlowF p mask rj c) = [] := by
  have : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      Code.binders code = [] → Code.binders (l.foldl resetSlowStep code) = [] := by
    intro l
    induction l with
    | nil => intro code h; exact h
    | cons a l ih => intro code h; apply ih; cases a <;> simp [resetSlowStep, Code.binders, h]
  unfold resetSlowF
  rw [← Array.foldl_toList]
  exact this _ _ (by simp [Code.binders])

theorem resetFastF_binders (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name)
    : (Code.binders (resetFastF p mask rj c us)).Perm (fastNames mask us mask.size) := by
  have : ∀ n,
      (Code.binders ((List.range n).foldl (resetFastStep p mask us)
        (.jmp rj #[.fvar p, .fvar c]))).Perm (fastNames mask us n) := by
    intro n
    induction n with
    | zero => simp [Code.binders, fastNames]
    | succ n ih =>
      rw [range_foldl_succ, fastNames_succ]
      generalize (List.range n).foldl (resetFastStep p mask us) _ = code at ih ⊢
      unfold resetFastStep
      by_cases hm : mask[n]!.isSome = true
      · simpa [hm] using ih
      · simp only [hm, Bool.false_eq_true, ↓ reduceIte, Code.binders]
        exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm
  exact this mask.size

private theorem funDecl_fvarId_mk
    (a : FVarId) (b : Name) (c : Array (Param .impure)) (d : Expr) (e : Code .impure)
    : (FunDecl.mk a b c d e).fvarId = a :=
  rfl

theorem eRR_spec (L : LetVals) (V R : List FVarId)
    : ∀ (fuel : Nat) (code : Code .impure) {T₀ T : TMap} {c₀ : Code .impure}
        (ds : Array (CodeDecl .impure)) (ds₀ : List (CodeDecl .impure)) (bs₀ : List FVarId)
        (retTy : Expr) (post : Code .impure → CompilerM.Assn) (epost : Exception → Prop),
      ⦃ERPre L V R σ retTy fuel T₀ T c₀ code ds ds₀ bs₀ post⦄
      code.expandResetReuse ds retTy fuel
      ⦃post; epost⦄
  | fuel, .oset x i y k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost
  | fuel, .uset x i y k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost
  | fuel, .sset x i _ y _ k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost
  | fuel, .inc x _ _ _ k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost
  | fuel, .setTag x _ k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost
  | fuel, .letValues _ _ _ k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]
    refine ⟨fun ctx s hpre => ?_⟩
    have hprt := hpre.2.2.2.2.1
    cases hprt
    rename_i hk₀
    exact (eRR_spec L V R fuel k (T₀ := T₀) (T := T) (c₀ := _) _ _ _ retTy post epost).le_wp ctx s
      (hpre.push (.same (by intro fd h; cases h) (by intro _ _ _ _ _ h; cases h)
          (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) .nil)
        hk₀
        (by intro _ _ _ _ _ he; cases he; try exact hpre.2.1.1)
        (by simp [declR, attachCodeDecl, Code.resetCount, Code.toCodeDecl!]))
  | fuel, .dec y n c pe o k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]
    refine ⟨fun ctx s hpre => ?_⟩
    have hprt := hpre.2.2.2.2.1
    cases hprt with
    | dec hy hk₀ =>
      exact (eRR_spec L V R fuel k (T₀ := T₀) (T := T) (c₀ := _) _ _ _ retTy post epost).le_wp ctx s
        (hpre.push (.same (by intro fd h; cases h)
            (fun _ _ _ _ _ he => by cases he; exact hy)
            (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) .nil)
          hk₀ (by intro _ _ _ _ _ he; cases he)
          (by simp [declR, attachCodeDecl, Code.resetCount, Code.toCodeDecl!]))
  | fuel, .del x k h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]
    refine ⟨fun ctx s hpre => ?_⟩
    have hprt := hpre.2.2.2.2.1
    cases hprt with
    | del hk₀ =>
      exact (eRR_spec L V R fuel k (T₀ := T₀) (T := T) (c₀ := _) _ _ _ retTy post epost).le_wp ctx s
        (hpre.push (.same (by intro fd h; cases h) (by intro _ _ _ _ _ h; cases h)
            (by intro _ _ _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h) .nil)
          hk₀ (by intro _ _ _ _ _ he; cases he)
          (by simp [declR, attachCodeDecl, Code.resetCount, Code.toCodeDecl!]))
    | decT ht hn hk₀ =>
      exact (eRR_spec L V R fuel k (T₀ := T₀) (T := T.set x none) (c₀ := _)
          _ _ _ retTy post epost).le_wp ctx s
        (hpre.push (.decT ht hn .nil) hk₀ (by intro _ _ _ _ _ he; cases he)
          (by simp [declR, attachCodeDecl, Code.resetCount, Code.toCodeDecl!]))
  | fuel, .jmp j as, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]; vcgen
    rename_i h; cases h.2.2.2.2.1
    exact h.finish .jmp (Fresh.refl _) (by simp) h.2.2.2.2.2.2.2.1
  | fuel, .return x, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]; vcgen
    rename_i h; cases h.2.2.2.2.1
    exact h.finish .ret (Fresh.refl _) (by simp) h.2.2.2.2.2.2.2.1
  | fuel, .returnValues as h, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]; vcgen
    rename_i h; cases h.2.2.2.2.1
    exact h.finish .retValues (Fresh.refl _) (by simp) h.2.2.2.2.2.2.2.1
  | fuel, .unreach ty, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]; vcgen
    rename_i h; cases h.2.2.2.2.1
    exact h.finish .unreach (Fresh.refl _) (by simp) h.2.2.2.2.2.2.2.1
  | fuel, .fun _ _ h, _, _, _, _, _, _, _, _, _ => by cases h
  | fuel, .jp ⟨j, bn, ps, ty, b⟩ k, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    unfold ERPre
    apply triple_pure; intro hrc
    apply triple_pure; intro hep
    apply triple_pure; intro hinc
    apply triple_pure; intro hd
    apply triple_pure; intro hprt
    apply triple_pure; intro hnd
    apply triple_pure; intro hT₀
    cases hprt with
    | @jp _ _ _ _ _ _ b₀ _ k₀ _ hb₀ hk₀ =>
      have ihb := fun post epost =>
        eRR_spec L V R fuel b (T₀ := T) (T := T) (c₀ := b₀) #[] [] [] ty post epost
      have ihk := fun b' post epost =>
        eRR_spec L V R fuel k (T₀ := T₀) (T := T) (c₀ := k₀)
          (ds.push (.jp
            ⟨(FunDecl.mk j bn ps ty b).fvarId, (FunDecl.mk j bn ps ty b).binderName, ps, ty, b'⟩))
          (ds₀ ++ [.jp ⟨j, bn, ps, ty, b₀⟩]) (bs₀ ++ declB (.jp ⟨j, bn, ps, ty, b⟩)) retTy post epost
      have hrest
          : ∀ b',
            ⦃fun ctx s =>
              ERPre L V R σ retTy fuel T₀ T k₀ k
                (ds.push (.jp ⟨
                  (FunDecl.mk j bn ps ty b).fvarId,
                  (FunDecl.mk j bn ps ty b).binderName,
                  ps, ty, b'
                ⟩))
                (ds₀ ++ [.jp ⟨j, bn, ps, ty, b₀⟩]) (bs₀ ++ declB (.jp ⟨j, bn, ps, ty, b⟩)) post ctx
                { s with lctx := s.lctx.addFunDecl ⟨j, bn, ps, ty, b'⟩ }⦄
            (do
              let decl ← (FunDecl.mk j bn ps ty b).update ty ps b'
              k.expandResetReuse (ds.push (CodeDecl.jp decl)) retTy fuel)
            ⦃post; epost⦄ := by
        intro b'; vcgen [ihk b']; all_goals exact ‹_›
      rw [Code.expandResetReuse]
      simp only [FunDecl.updateValue, FunDecl.value, FunDecl.type, FunDecl.params]
      vcgen [ihb]
      rename_i ctx s hsi hex
      obtain ⟨g₀, tsPrev, hfr, hperm, hpost⟩ := hex
      simp only [Code.resetCount, Code.EPre] at hrc hep
      have hndb : (Code.binders b₀).Nodup := by
        rw [attach_binders] at hnd
        grind [Code.binders]
      have hTb : ∀ x ∈ Code.binders b₀, T x = none := fun x hx =>
        Decls.ERT.none hd x (hT₀ x (by rw [attach_binders]; simp [Code.binders, hx]))
      refine ⟨
        by omega, hep.1, fun _ h => by simp at h, .nil, hb₀,
        by simpa [attachCodeDecls_empty] using hndb,
        by simpa [attachCodeDecls_empty] using hTb,
        hsi, s.ngen, [], Fresh.refl _, by simp,
        fun b' s₁ hb hfb hs₁ => ?_
      ⟩
      simp only [binderNameHint]
      refine (hrest b').le_wp ctx s₁
        ⟨by omega, hep.2, fun x hx => ?_, ?_, hk₀, by rwa [attach_snoc], by rwa [attach_snoc],
          hs₁.updFun _, g₀, ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hinc x hx
        · intro z n c p hh he; cases he
      · simpa [FunDecl.fvarId, FunDecl.binderName] using
          Decls.ERT.append hd (.jp (by simpa [attachCodeDecls_empty] using hb) .nil)
      · obtain ⟨tb, hfb, hpb⟩ := hfb
        refine ⟨tsPrev ++ tb, Fresh.trans hfr hfb, ?_, fun c' s' hc hf hs => ?_⟩
        · simp only [Array.toList_push, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, declB, FunDecl.fvarId]
          rw [List.perm_iff_count]
          intro x
          have := hperm.count_eq x
          have := hpb.count_eq x
          simp only [List.count_append, List.count_cons, List.nil_append] at *
          omega
        · rw [attach_snoc] at hc
          refine hpost c' s' hc ?_ hs
          obtain ⟨ts', hfr', hperm'⟩ := hf
          refine ⟨ts', hfr', ?_⟩
          simpa only [declB, Code.binders, List.append_assoc, List.cons_append] using hperm'
    | @reuseT _ _ t p f decl info u xs h k₀' sets k₀'' _ _ _ a abn hv hT hcol hb₀ =>
      let rp : Param .impure := ⟨decl.fvarId, decl.binderName, decl.type, false⟩
      let M := mkIfF f uint8 ty
        (reuseSlowF decl info xs j a abn (partitionF L p sets).1)
        (reuseFastF L t info u xs j p)
      have hsets := collectF_isSet _ hcol
      have hbk₀ : Code.binders (attachCodeDecls (partitionF L p sets).2 k₀'') = Code.binders k₀' := by
        have h1 := (collectF_props decl.fvarId k₀').1
        rw [hcol] at h1
        rw [← h1, (sets_props (partitionF_snd_isSet hsets) k₀'').1, (sets_props hsets k₀'').1]
      have ihb := fun post epost =>
        eRR_spec L V R fuel b (T₀ := T.set t none) (T := T.set t none)
          (c₀ := attachCodeDecls (partitionF L p sets).2 k₀'') #[] [] [] ty post epost
      have hpl : Code.Plain M :=
        mkIfF_plain (reuseSlowF_plain _ _ _ _ _ _ (partitionF_fst_isSet hsets))
          (reuseFastF_plain _ _ _ _ _ _ _)
      have hrest
          : ∀ b',
            ⦃fun ctx s =>
              post (attachCodeDecls (ds.push (.jp
                ⟨(FunDecl.mk j bn #[rp] ty b).fvarId, (FunDecl.mk j bn #[rp] ty b).binderName,
                 #[rp], ty, b'⟩)) M) ctx
                { s with lctx := s.lctx.addFunDecl ⟨j, bn, #[rp], ty, b'⟩ }⦄
            (do
              let fd ← (FunDecl.mk j bn #[rp] ty b).update ty #[rp] b'
              M.expandResetReuse (ds.push (CodeDecl.jp fd)) ty fuel)
            ⦃post; epost⦄ := by
        intro b'
        have ihk := eRR_plain fuel M (ds.push (.jp
          ⟨(FunDecl.mk j bn #[rp] ty b).fvarId, (FunDecl.mk j bn #[rp] ty b).binderName,
           #[rp], ty, b'⟩)) ty hpl
        vcgen [ihk]
        all_goals exact ‹_›
      rw [Code.expandResetReuse]
      simp only [FunDecl.updateValue, FunDecl.value, FunDecl.type, FunDecl.params]
      vcgen [ihb]
      rename_i ctx s hsi hex
      obtain ⟨g₀, tsPrev, hfr, hperm, hpost⟩ := hex
      simp only [Code.resetCount, Code.EPre] at hrc hep
      have hndb : (Code.binders (attachCodeDecls (partitionF L p sets).2 k₀'')).Nodup := by
        rw [hbk₀]; rw [attach_binders] at hnd; grind [Code.binders]
      have hTb : ∀ x ∈ Code.binders (attachCodeDecls (partitionF L p sets).2 k₀''),
          (TMap.set T t none) x = none := fun x hx => by
        rw [hbk₀] at hx
        have hTx := Decls.ERT.none hd x (hT₀ x (by rw [attach_binders]; simp [Code.binders, hx]))
        simp [TMap.set, hTx]
      refine ⟨
        by omega, hep.1, fun _ h => by simp at h, .nil, hb₀,
        by simpa [attachCodeDecls_empty] using hndb,
        by simpa [attachCodeDecls_empty] using hTb,
        hsi, s.ngen, [], Fresh.refl _, by simp,
        fun b' s₁ hb hfb hs₁ => ?_
      ⟩
      simp only [binderNameHint]
      refine (hrest b').le_wp ctx s₁ ?_
      obtain ⟨tb, hfb, hpb⟩ := hfb
      rw [attachCodeDecls_push]
      simp only [attachCodeDecl, FunDecl.fvarId, FunDecl.binderName]
      refine hpost _ _ ?_ ⟨tsPrev ++ tb, Fresh.trans hfr hfb, ?_⟩ (hs₁.updFun _)
      · rw [attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr]
        simpa [attachCodeDecls_empty] using Code.ERT.attach hd
          (Code.ERT.reuseT hv hT hcol (by simpa [attachCodeDecls_empty] using hb))
      · rw [attach_binders]
        simp only [Code.binders, List.cons_append, List.append_assoc, rp, M] at hpb ⊢
        rw [List.perm_iff_count]
        intro x
        have := hperm.count_eq x
        have := hpb.count_eq x
        simp only [List.count_append, List.count_cons, List.nil_append] at *
        omega
  | fuel, .cases ⟨tn, rt, d, ⟨alts⟩⟩, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    unfold ERPre
    apply triple_pure; intro hrc
    apply triple_pure; intro hep
    apply triple_pure; intro hinc
    apply triple_pure; intro hd
    apply triple_pure; intro hprt
    apply triple_pure; intro hnd
    apply triple_pure; intro hT₀
    cases hprt with
    | @cases _ _ _ _ _ alts₀ _ ha₀ =>
      have hndA : (Alts.binders alts₀).Nodup := by
        rw [attach_binders] at hnd; grind [Code.binders]
      have hTA : ∀ x ∈ Alts.binders alts₀, T x = none := fun x hx =>
        Decls.ERT.none hd x (hT₀ x (by rw [attach_binders]; simp [Code.binders, hx]))
      have hf
          : ∀ a₀ a, a₀ ∈ alts₀ → a ∈ alts → Alt.PRT L T rt a₀ a →
            ∀ (post : Alt .impure → CompilerM.Assn) (epost : Exception → Prop),
            ⦃fun ctx s =>
              SI L V σ s ∧ ∀ a' s', AltEStep L T rt a₀ a a' s s' → SI L V σ s' → post a' ctx s'⦄
            a.mapCodeM (·.expandResetReuse #[] rt fuel)
            ⦃post; epost⦄ := by
        intro a₀ a ha₀m ha hra post epost
        have : sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) :=
          sizeOf_lt_cases (by simpa using ha)
        have ⟨hnda₀, hsuba₀⟩ := Alts.binders_nodup_mem hndA a₀ ha₀m
        have ih := eRR_spec L V R fuel a.getCode (T₀ := T) (T := T) (c₀ := a₀.getCode) #[] [] [] rt
          (fun c' => post (a.updateCode c')) epost
        rw [Alt.mapCodeM_eq]
        vcgen [ih]
        rename_i ctx s hsi h
        simp only [Code.resetCount, Code.EPre] at hrc hep
        refine ⟨
          Nat.le_trans (Alts.resetCount_mem ha) hrc,
          Alts.EPre_mem hep a ha,
          fun _ h => by simp at h,
          .nil,
          hra.getCode,
          by simpa [attachCodeDecls_empty] using hnda₀,
          by simpa [attachCodeDecls_empty] using fun x hx => hTA x (hsuba₀ x hx),
          hsi,
          s.ngen,
          [],
          Fresh.refl _,
          by simp,
          fun c' s' hER hfr hs =>
            h _ _ ⟨c', rfl, by simpa [attachCodeDecls_empty] using hER,
              by simpa using hfr⟩ hs
        ⟩
      have hl := list_mapM_chain₂ (SI L V σ) _ (Alt.PRT L T rt) (AltEStep L T rt) ha₀.forall₂ hf
      rw [Code.expandResetReuse]
      simp only [Code.updateAlts!, Array.mapMonoM_eq_mapM,
        Array.mapM_eq_mapM_toList, Cases.alts, Cases.resultType]
      vcgen [hl]
      case vc1 => rename_i ctx s hsi hex; exact hsi
      rename_i ctx s hsi hex alts' s' hc hs
      obtain ⟨hER, ts, hfr, hperm⟩ := chain_altEStep ha₀ hc
      exact (show ERPre L V R σ retTy fuel T₀ T _ _ ds ds₀ bs₀ post ctx s from
          ⟨hrc, hep, hinc, hd, .cases ha₀, hnd, hT₀, hsi, hex⟩).finish (.cases hER) hfr
        (by simpa [Code.binders, Cases.updateAlts] using hperm) hs
  | fuel, .let rd k, T₀, T, c₀, ds, ds₀, bs₀, retTy, post, epost => by
    rw [Code.expandResetReuse]
    split
    · rename_i _ n q hv
      unfold ERPre
      apply triple_pure; intro hrc
      apply triple_pure; intro hep
      apply triple_pure; intro hinc
      apply triple_pure; intro hd
      apply triple_pure; intro hprt
      apply triple_pure; intro hnd
      apply triple_pure; intro hT₀
      cases hprt with
      | @let_ _ _ _ k₀ _ _ hk₀ =>
        have hlet := hep.1
        simp only [LetEPre, hv] at hlet
        have hepk := hep.2
        have hrc' := hrc
        simp only [Code.resetCount, hv, ite_true] at hrc'
        obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
        have hTrd : T rd.fvarId = none :=
          Decls.ERT.none hd rd.fvarId (hT₀ _ (by rw [attach_binders]; simp [Code.binders]))
        have hP := fun f post epost =>
          pRC_spec (σ := σ) L V R rd.fvarId q f hlet.2 k retTy hTrd hk₀ hepk post epost
        have ih := fun f k₁ post epost =>
          eRR_spec L V R fuel' k₁
            (T₀ := TMap.set T rd.fvarId (some (q, f))) (T := TMap.set T rd.fvarId (some (q, f)))
            (c₀ := k₀) #[] [] [] retTy post epost
        have hE := fun post epost =>
          eraseProjIncFor_spec (post := post) (epost := epost) L V n q ds hinc
        unfold Code.expandResetReuse.expand
        vcgen [hE, hP]
        case vc1 => rename_i hsi _ y hy; exact hsi.lets y hy
        case vc2 => rename_i ctx s hsi hex; exact SI.addParam hsi _ _
        rename_i ctx s hsi hex s₁ hk hs₁
        obtain ⟨g₀, tsPrev, hfr0, hperm, hpost⟩ := hex
        obtain ⟨hk1, hk2, hk3, ts₁, hfr₁, hperm₁⟩ := hk
        have hndk₀ : (Code.binders k₀).Nodup := by
          rw [attach_binders] at hnd; grind [Code.binders]
        have hTk₀ : ∀ x ∈ Code.binders k₀,
            (TMap.set T rd.fvarId (some (q, ⟨s.ngen.curr⟩))) x = none := by
          intro x hx
          have hne : x ≠ rd.fvarId := by
            rw [attach_binders] at hnd; grind [Code.binders]
          have hTx := Decls.ERT.none hd x (hT₀ x (by rw [attach_binders]; simp [Code.binders, hx]))
          simp [TMap.set, hne, hTx]
        refine ⟨
          by omega, hk2, fun _ h => by simp at h, .nil, hk1,
          by simpa [attachCodeDecls_empty] using hndk₀,
          by simpa [attachCodeDecls_empty] using hTk₀,
          hs₁, s₁.ngen, [], Fresh.refl _, by simp,
          fun k₂ s₂ hER hfr₂ hs₂ => ?_
        ⟩
        simp only [binderNameHint]
        apply wp_of_triple
        have hF := fun mask rj c post epost =>
          resetFastPath_spec (σ := σ) L V q mask rj c (post := post) (epost := epost)
        vcgen [hF]
        case vc1 => exact hs₂.addFunLet _ decl rfl _
        rename_i c t h1 h2 rjDecl us s₃ hfr₃ hs₃
        subst h1
        obtain ⟨ts₂, hfr₂', hperm₂⟩ := hfr₂
        simp only [attachCodeDecls_empty] at hER hperm₂
        refine hpost _ _ ?_
          ⟨
            tsPrev
              ++ ([⟨s.ngen.curr⟩]
                ++ (ts₁
                  ++ (ts₂
                    ++ ([⟨s₂.ngen.curr⟩]
                      ++ ([⟨s₂.ngen.next.curr⟩]
                        ++ fastNames (eraseF L n q ds).2 us (eraseF L n q ds).2.size))))),
            Fresh.trans hfr0
              (Fresh.trans (Fresh.next _)
                (Fresh.trans hfr₁
                  (Fresh.trans hfr₂'
                    (Fresh.trans (Fresh.next _) (Fresh.trans (Fresh.next _) hfr₃))))),
            ?_
          ⟩
          (hs₃.erase _ hlet.1)
        · obtain ⟨pre, suf, suf', zs, hsplit, herase, hsuf, hmask⟩ := eraseF_suf L n q ds
          rw [hsplit] at hd
          obtain ⟨pre₀, rfl, hpre'⟩ := Decls.ERT.split hsuf.mem hd
          rw [attachCodeDecls_eq_foldr, attachCodeDecls_eq_foldr, List.toList_toArray,
            herase, List.foldr_append, List.foldr_append]
          exact Code.ERT.attach hpre' (Code.ERT.reset (us := us) hsuf hmask hv hER)
        · have hb := eraseF_binders L n q ds
          have hfast := resetFastF_binders q (eraseF L n q ds).2 rjDecl.fvarId decl.fvarId us
          have e1
              : rjDecl
                = .mk rjDecl.fvarId rjDecl.binderName #[⟨rd.fvarId, rd.binderName, tobject, false⟩, p]
                  retTy k₂ := rfl
          have e2 : decl = ⟨decl.fvarId, decl.binderName, uint8, .isShared q⟩ := rfl
          have e3 : p.fvarId = ⟨s.ngen.curr⟩ := rfl
          have e4 : rjDecl.fvarId = ⟨s₂.ngen.curr⟩ := rfl
          have e5 : decl.fvarId = ⟨s₂.ngen.next.curr⟩ := rfl
          rw [e4, e5] at hfast
          rw [e1, e2]
          simp only [attach_binders, Code.binders, mkIfF, Alts.binders, e3, e4, e5, funDecl_fvarId_mk,
              resetSlowF_binders, List.map, List.nil_append]
            at hb hfast ⊢
          rw [List.perm_iff_count]
          intro x
          have := hperm.count_eq x
          have := hperm₁.count_eq x
          have := hperm₂.count_eq x
          have := hfast.count_eq x
          simp only [List.count_append, List.count_cons, List.count_nil, hb] at *
          omega
    · rename_i _ hnr
      refine ⟨fun ctx s hpre => ?_⟩
      have hprt := hpre.2.2.2.2.1
      cases hprt with
      | @let_ _ _ _ k₀ _ hre₀ hk₀ =>
        have hnr' : ∀ n p hh, rd.value ≠ .reset n p hh := fun n p hh he => hnr n p he
        exact (eRR_spec L V R fuel k (T₀ := T₀) (T := T) (c₀ := k₀)
            (ds.push (.let rd)) (ds₀ ++ [.let rd]) (bs₀ ++ declB (.let rd)) retTy post epost).le_wp
          ctx s
          (hpre.push
            (.same (by intro fd h; cases h) (by intro _ _ _ _ _ h; cases h)
              (fun d t info u xs hh hd hv => by cases hd; exact hre₀ t info u xs hh hv)
              (fun d n p hh hd => by cases hd; exact hnr' n p hh) .nil)
            hk₀ (by intro _ _ _ _ _ he; cases he) (declR_let hnr'))
termination_by fuel code => (fuel, sizeOf code)
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (
        simp_wf
        apply Prod.Lex.right
        simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *
        omega
      )

end Lean.Compiler.LCNF.ERSpec
