module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.Ctx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Syn
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Decl
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Erase
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Pass
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Syntactic properties of the output of `expandResetReuse`, as related to its input by `Code.ERT`:
types stay known, `cases` stay well-formed, and no free variables or join points are introduced.
The latter relies on the results of `reuse`s not being projections in `L`, so that a self set never
stores the result of the `reuse` itself.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open Sem ImpureType

/-- The result of a `reuse` is not a projection in `L`. -/
def Head.ReuseNP (L : LetVals) : Head → Prop
  | .let decl => ∀ y info u xs h, decl.value = .reuse y info u xs h → projOf (L decl.fvarId) = none
  | _ => True

/-- The results of the `reuse`s of `c` are not projections in `L`. -/
abbrev Code.ReuseNP (L : LetVals) : Code .impure → Prop := Code.AllH (Head.ReuseNP L)

abbrev Alts.ReuseNP (L : LetVals) : List (Alt .impure) → Prop := Alts.AllH (Head.ReuseNP L)

/-! ## Declarations in front of code -/

def declFv : CodeDecl .impure → FVarId → Prop
  | .let decl, x => LetValue.fv decl.value x
  | .letValues _ _ as _, x => .fvar x ∈ as
  | .jp ⟨_, _, ps, _, b⟩, x => x ∉ ps.toList.map (·.fvarId) ∧ Code.fv b x
  | .oset y _ a _, x => x = y ∨ a = .fvar x
  | .uset y _ z _, x
  | .sset y _ _ z _ _, x =>
    x = y ∨ x = z
  | .setTag y _ _, x
  | .inc y _ _ _ _, x
  | .dec y _ _ _ _ _, x
  | .del y _, x =>
    x = y
  | .fun .., _ => False

def declJfv : CodeDecl .impure → FVarId → Prop
  | .jp ⟨_, _, _, _, b⟩, x => Code.jfv b x
  | _, _ => False

/-- The value variables that a declaration binds in its continuation. -/
def declVB : CodeDecl .impure → List FVarId
  | .let decl => [decl.fvarId]
  | .letValues ps _ _ _ => ps.toList.map (·.fvarId)
  | _ => []

/-- The join point that a declaration binds in its continuation. -/
def declJB : CodeDecl .impure → Option FVarId
  | .jp decl => some decl.fvarId
  | _ => none

theorem fv_attach1 (d : CodeDecl .impure) (k : Code .impure) (x : FVarId)
    : Code.fv (attachCodeDecl d k) x ↔ declFv d x ∨ (x ∉ declVB d ∧ Code.fv k x) := by
  cases d with
  | «let» decl => simp [attachCodeDecl, Code.fv, declFv, declVB]
  | letValues ps fn as => simp [attachCodeDecl, Code.fv, declFv, declVB]
  | jp decl => rcases decl with ⟨j, bn, ps, ty, b⟩; simp [attachCodeDecl, Code.fv, declFv, declVB]
  | «fun» _ h => cases h
  | oset => simp [attachCodeDecl, Code.fv, declFv, declVB, or_assoc]
  | uset => simp [attachCodeDecl, Code.fv, declFv, declVB, or_assoc]
  | sset => simp [attachCodeDecl, Code.fv, declFv, declVB, or_assoc]
  | setTag => simp [attachCodeDecl, Code.fv, declFv, declVB]
  | inc => simp [attachCodeDecl, Code.fv, declFv, declVB]
  | dec => simp [attachCodeDecl, Code.fv, declFv, declVB]
  | del => simp [attachCodeDecl, Code.fv, declFv, declVB]

theorem jfv_attach1 (d : CodeDecl .impure) (k : Code .impure) (x : FVarId)
    : Code.jfv (attachCodeDecl d k) x ↔ declJfv d x ∨ (declJB d ≠ some x ∧ Code.jfv k x) := by
  cases d with
  | jp decl =>
    rcases decl with ⟨j, bn, ps, ty, b⟩
    simp only [attachCodeDecl, Code.jfv, declJfv, declJB, ne_eq, Option.some.injEq]
    exact or_congr Iff.rfl (and_congr ⟨fun h e => h e.symm, fun h e => h e.symm⟩ Iff.rfl)
  | «fun» _ h => cases h
  | _ => simp [attachCodeDecl, Code.jfv, declJfv, declJB]

theorem jfv_attach_mono {X Y : Code .impure} (h : ∀ x, Code.jfv X x → Code.jfv Y x)
    : ∀ (ds : List (CodeDecl .impure)) x,
      Code.jfv (ds.foldr attachCodeDecl X) x → Code.jfv (ds.foldr attachCodeDecl Y) x
  | [], x, hx => h x hx
  | d :: ds, x, hx => by
    simp only [List.foldr_cons, jfv_attach1] at hx ⊢
    exact hx.imp id fun ⟨h1, h2⟩ => ⟨h1, jfv_attach_mono h ds x h2⟩

/-! ## `eraseF` -/

theorem ESuf.fv
    {L : LetVals} {p : FVarId} {ds ds' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p ds ds' zs) (X : Code .impure)
    : ∀ x, Code.fv (ds'.foldr attachCodeDecl X) x → Code.fv (ds.foldr attachCodeDecl X) x := by
  induction h with
  | nil => exact fun _ hx => hx
  | proj _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, fv_attach1] at hx ⊢
    exact hx.imp id fun ⟨h1, h2⟩ => ⟨h1, ih x h2⟩
  | keep _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, fv_attach1] at hx ⊢
    exact hx.imp id fun ⟨h1, h2⟩ => ⟨h1, ih x h2⟩
  | @erase z i hh n c pe ds ds' zs _ _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, List.foldr_append, fv_attach1, declFv, declVB] at hx ⊢
    split at hx
    · exact .inr ⟨by simp, ih x hx⟩
    · simp only [List.foldr_cons, List.foldr_nil, fv_attach1, declFv, declVB] at hx
      rcases hx with rfl | ⟨-, hx⟩
      · exact .inl rfl
      · exact .inr ⟨by simp, ih x hx⟩

theorem ESuf.jfv
    {L : LetVals} {p : FVarId} {ds ds' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p ds ds' zs) (X : Code .impure)
    : ∀ x, Code.jfv (ds'.foldr attachCodeDecl X) x → Code.jfv (ds.foldr attachCodeDecl X) x := by
  induction h with
  | nil => exact fun _ hx => hx
  | proj _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, jfv_attach1] at hx ⊢
    exact hx.imp id fun ⟨h1, h2⟩ => ⟨h1, ih x h2⟩
  | keep _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, jfv_attach1] at hx ⊢
    exact hx.imp id fun ⟨h1, h2⟩ => ⟨h1, ih x h2⟩
  | @erase z i hh n c pe ds ds' zs _ _ _ ih =>
    intro x hx
    simp only [List.foldr_cons, List.foldr_append, jfv_attach1, declJfv, declJB] at hx ⊢
    split at hx
    · exact .inr ⟨by simp, ih x hx⟩
    · simp only [List.foldr_cons, List.foldr_nil, jfv_attach1, declJfv, declJB] at hx
      rcases hx with hx | ⟨-, hx⟩
      · exact hx.elim
      · exact .inr ⟨by simp, ih x hx⟩

theorem ESuf.fv_of_mem
    {L : LetVals} {p : FVarId} {ds ds' : List (CodeDecl .impure)}
    {zs : List (Nat × FVarId × Bool × Bool)}
    (h : ESuf L p ds ds' zs) (X : Code .impure)
    : ∀ i z c pe, (i, z, c, pe) ∈ zs → (∀ d ∈ ds, z ∉ declVB d)
      → Code.fv (ds.foldr attachCodeDecl X) z := by
  induction h with
  | nil => intro _ _ _ _ h; cases h
  | proj _ _ ih | keep _ _ ih =>
    intro i z c pe hz hnb
    simp only [List.mem_cons, forall_eq_or_imp] at hnb
    simp only [List.foldr_cons, fv_attach1]
    exact .inr ⟨hnb.1, ih i z c pe hz hnb.2⟩
  | @erase z' i' hh n c' pe' ds ds' zs _ _ _ ih =>
    intro i z c pe hz hnb
    simp only [List.mem_cons, forall_eq_or_imp] at hnb
    simp only [List.foldr_cons, fv_attach1, declFv]
    rcases List.mem_cons.1 hz with he | hz
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact .inl rfl
    · exact .inr ⟨hnb.1, ih i z c pe hz hnb.2⟩

/-! ## The created code -/

theorem resetSlowF_props (p : FVarId) (mask : Mask) (rj c : FVarId)
    : (∀ x, Code.fv (resetSlowF p mask rj c) x
        → x = p ∨ x = c ∨ ∃ ch pe, some (x, ch, pe) ∈ mask.toList)
      ∧ (∀ x, Code.jfv (resetSlowF p mask rj c) x → x = rj) := by
  have : ∀ (l : List (Option (FVarId × Bool × Bool))) (code : Code .impure),
      ((∀ x, Code.fv code x → x = p ∨ x = c ∨ ∃ ch pe, some (x, ch, pe) ∈ mask.toList)
          ∧ (∀ x, Code.jfv code x → x = rj))
        → (∀ o ∈ l, o ∈ mask.toList)
        → (∀ x, Code.fv (l.foldl resetSlowStep code) x
            → x = p ∨ x = c ∨ ∃ ch pe, some (x, ch, pe) ∈ mask.toList)
          ∧ (∀ x, Code.jfv (l.foldl resetSlowStep code) x → x = rj) := by
    intro l
    induction l with
    | nil => intro code h _; exact h
    | cons a l ih =>
      intro code h hl
      apply ih _ _ (fun o ho => hl o (.tail _ ho))
      obtain ⟨h1, h2⟩ := h
      cases a with
      | none => exact ⟨h1, h2⟩
      | some f =>
        rcases f with ⟨z, ch, pe⟩
        refine ⟨fun x hx => ?_, fun x hx => h2 x hx⟩
        simp only [resetSlowStep, Code.fv] at hx
        rcases hx with rfl | hx
        · exact .inr (.inr ⟨ch, pe, hl _ (.head _)⟩)
        · exact h1 x hx
  unfold resetSlowF
  rw [← Array.foldl_toList]
  refine this _ _ ⟨fun x hx => ?_, fun x hx => ?_⟩ (fun _ h => h)
  · grind [Code.fv]
  · simpa [Code.jfv] using hx

theorem KnownImpureTy.uint8 : KnownImpureTy uint8 := by
  unfold KnownImpureTy; exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem resetFastF_props (p : FVarId) (mask : Mask) (rj c : FVarId) (us : Nat → FVarId × Name)
    : (∀ x, Code.fv (resetFastF p mask rj c us) x → x = p ∨ x = c)
      ∧ (∀ x, Code.jfv (resetFastF p mask rj c us) x → x = rj) := by
  have : ∀ n,
      (∀ x,
          Code.fv ((List.range n).foldl (resetFastStep p mask us) (.jmp rj #[.fvar p, .fvar c])) x
            → x = p ∨ x = c)
        ∧ (∀ x,
          Code.jfv ((List.range n).foldl (resetFastStep p mask us) (.jmp rj #[.fvar p, .fvar c])) x
            → x = rj) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x hx => ?_, fun x hx => by simpa [Code.jfv] using hx⟩
      simp [Code.fv] at hx
      rcases hx with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | succ n ih =>
      rw [range_foldl_succ]
      generalize (List.range n).foldl (resetFastStep p mask us) _ = code at ih ⊢
      obtain ⟨h1, h2⟩ := ih
      unfold resetFastStep
      split
      · exact ⟨h1, h2⟩
      · grind [Code.fv, LetValue.fv, Code.jfv]
  exact this mask.size

theorem mkIfF_props (d : FVarId) (rt : Expr) (t e : Code .impure)
    : (∀ x, Code.fv (mkIfF d uint8 rt t e) x ↔ x = d ∨ Code.fv e x ∨ Code.fv t x)
      ∧ (∀ x, Code.jfv (mkIfF d uint8 rt t e) x ↔ Code.jfv e x ∨ Code.jfv t x) :=
  ⟨fun x => by simp [mkIfF, Code.fv, Alts.fv], fun x => by simp [mkIfF, Code.jfv, Alts.jfv]⟩

/-! ## `processResetCont` -/

theorem fv_attach_nobind {X : Code .impure}
    : ∀ (ds : List (CodeDecl .impure)),
      (∀ d ∈ ds, declVB d = [])
        → ∀ x, (Code.fv (ds.foldr attachCodeDecl X) x ↔ (∃ d ∈ ds, declFv d x) ∨ Code.fv X x)
  | [], _, x => by simp
  | d :: ds, h, x => by
    have ih := fv_attach_nobind (X := X) ds (fun d hd => h d (.tail _ hd)) x
    simp only [List.foldr_cons, fv_attach1, h d (.head _), List.not_mem_nil, not_false_eq_true,
      true_and, ih, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem jfv_attach_nojp {X : Code .impure}
    : ∀ (ds : List (CodeDecl .impure)),
      (∀ d ∈ ds, declJB d = none ∧ ∀ x, ¬ declJfv d x)
        → ∀ x, (Code.jfv (ds.foldr attachCodeDecl X) x ↔ Code.jfv X x)
  | [], _, x => by simp
  | d :: ds, h, x => by
    have ih := jfv_attach_nojp (X := X) ds (fun d hd => h d (.tail _ hd)) x
    simp only [List.foldr_cons, jfv_attach1, (h d (.head _)).1, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and, ih, (h d (.head _)).2 x, false_or]

theorem IsSet.binds {d : CodeDecl .impure} (h : IsSet d)
    : declVB d = [] ∧ declJB d = none ∧ ∀ x, ¬ declJfv d x := by
  cases d <;> simp_all [IsSet, declVB, declJB, declJfv]

theorem IsSet.fv_setVal {d : CodeDecl .impure} (h : IsSet d) {x : FVarId} (hx : setVal? d = some x)
    : declFv d x := by
  cases d with
  | oset y i a => cases a <;> simp_all [setVal?, declFv]
  | uset => simp_all [setVal?, declFv]
  | sset => simp_all [setVal?, declFv]
  | _ => simp_all [IsSet]

theorem isSelfSetF_proj
    {L : LetVals} {p : FVarId} {d : CodeDecl .impure} (h : isSelfSetF L p d = true)
    {y : FVarId} (hy : setVal? d = some y)
    : projOf (L y) ≠ none := by
  cases d with
  | oset _ i a =>
    cases a with
    | fvar y' =>
      simp only [setVal?, Option.some.injEq] at hy
      subst hy
      simp only [isSelfSetF, isSelfOsetF] at h
      split at h
      · rename_i hL; rw [hL]; simp [projOf]
      · cases h
    | _ => simp [setVal?] at hy
  | uset _ _ y' | sset _ _ _ y' =>
    simp only [setVal?, Option.some.injEq] at hy
    subst hy
    simp only [isSelfSetF, isSelfUsetF, isSelfSsetF] at h
    split at h
    · rename_i hL; rw [hL]; simp [projOf]
    · cases h
  | _ => simp [setVal?] at hy

theorem remapSetsF_mem
    {a : FVarId} {sets : Array (CodeDecl .impure)} (h : ∀ d ∈ sets.toList, IsSet d)
    {d : CodeDecl .impure} (hd : d ∈ (remapSetsF a sets).toList)
    : ∃ d₀ ∈ sets.toList, IsSet d ∧ ∀ x, declFv d x → x = a ∨ setVal? d₀ = some x := by
  simp only [remapSetsF, Array.toList_map, List.mem_map] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := hd
  refine ⟨d₀, hd₀, ?_⟩
  have := h d₀ hd₀
  cases d₀ with
  | oset | uset | sset =>
    refine ⟨trivial, fun x hx => ?_⟩
    simp only [declFv] at hx
    rcases hx with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  | _ => simp [IsSet] at this

theorem reuseFastF_free
    (L : LetVals) (t : FVarId) (info : CtorInfo) (u : Bool) (xs : Array (Arg .impure))
    (rjp p : FVarId)
    : (∀ x, Code.fv (reuseFastF L t info u xs rjp p) x → x = t ∨ Arg.fvar x ∈ xs.toList)
      ∧ (∀ x, Code.jfv (reuseFastF L t info u xs rjp p) x → x = rjp) := by
  have : ∀ n,
      n ≤ xs.size
        → let c :=
            (List.range n).foldl (init := .jmp rjp #[.fvar t]) fun code idx =>
              if ! isSelfOsetF L p idx xs[idx]! then .oset t idx xs[idx]! code else code
          (∀ x, Code.fv c x → x = t ∨ Arg.fvar x ∈ xs.toList) ∧ (∀ x, Code.jfv c x → x = rjp) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun x hx => ?_, fun x hx => by simpa [Code.jfv] using hx⟩
      simp [Code.fv] at hx
      exact .inl hx
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      dsimp only at h1 h2 ⊢
      rw [range_foldl_succ]
      split
      · refine ⟨fun x hx => ?_, fun x hx => h2 x hx⟩
        simp only [Code.fv] at hx
        rcases hx with rfl | hx | hx
        · exact .inl rfl
        · refine .inr ?_
          rw [← hx, getElem!_pos xs n (by omega)]
          exact Array.mem_toList_iff.2 (Array.getElem_mem _)
        · exact h1 x hx
      · exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := this xs.size (Nat.le_refl _)
  unfold reuseFastF
  split
  · refine ⟨fun x hx => ?_, fun x hx => h2 x hx⟩
    simp only [Code.fv] at hx
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact h1 x hx
  · exact ⟨h1, h2⟩

theorem mem_mask {mask : Mask} {x : FVarId} {ch pe : Bool}
    (h : some (x, ch, pe) ∈ mask.toList)
    : ∃ i : Nat, mask[i]? = some (some (x, ch, pe)) := by
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at h; exact h

/--
`Code.ERT` introduces no free join points, and any free variable not already free in the input
must be the flag variable of some pending token in `T`.
-/
theorem Code.ERT.free
    {L : LetVals} {T : TMap} {rt : Expr} {c c' : Code .impure} (h : Code.ERT L T rt c c')
    : Code.ReuseNP L c
      → (∀ x, Code.fv c' x → Code.fv c x ∨ ∃ t p, T t = some (p, x))
        ∧ (∀ x, Code.jfv c' x → Code.jfv c x) := by
  induction h using
    Code.ERT.rec
      (motive_2 := fun T _ alts alts' _ =>
        Alts.ReuseNP L alts
          → (∀ x, Alts.fv alts' x → Alts.fv alts x ∨ ∃ t p, T t = some (p, x))
            ∧ (∀ x, Alts.jfv alts' x → Alts.jfv alts x)) with
  | decT _ _ _ ih =>
    intro hok
    obtain ⟨hf, hj⟩ := ih hok.2
    refine ⟨fun x hx => ?_, fun x hx => hj x hx⟩
    simp only [Code.fv] at hx ⊢
    rcases hx with rfl | hx
    · exact .inl (.inl rfl)
    · rcases hf x hx with hx | ⟨t', p', hT'⟩
      · exact .inl (.inr hx)
      · exact .inr ⟨t', p', by simp only [TMap.set] at hT'; split at hT' <;> first | cases hT' | exact hT'⟩
  | @reuseT T rt t p f decl info u xs h k sets k₀ b' rjp bn a abn hv hT hc _ ihb =>
    intro hok
    obtain ⟨hk, hsets⟩ := collectF_props decl.fvarId k
    rw [hc] at hk hsets
    simp only at hk hsets
    subst hk
    have hrr : projOf (L decl.fvarId) = none := hok.1 _ _ _ _ _ hv
    have hnec : ∀ d ∈ (partitionF L p sets).2.toList, d ∈ sets.toList := by
      intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact hd.1
    have hself
        : ∀ d ∈ (partitionF L p sets).1.toList, d ∈ sets.toList ∧ isSelfSetF L p d = true := by
      intro d hd; simp only [partitionF, Array.toList_filter, List.mem_filter] at hd; exact hd
    have hok' : Code.ReuseNP L (attachCodeDecls (partitionF L p sets).2 k₀) := by
      have hk' := hok.2
      rw [attachCodeDecls_eq_foldr] at hk' ⊢
      obtain ⟨hds, hk₀⟩ := (allH_attach _ _).1 hk'
      exact (allH_attach _ _).2 ⟨fun d hd => hds d (hnec d hd), hk₀⟩
    obtain ⟨hfb, hjb⟩ := ihb hok'
    have hfvk
        : ∀ x,
          Code.fv (attachCodeDecls sets k₀) x ↔ (∃ d ∈ sets.toList, declFv d x) ∨ Code.fv k₀ x := by
      rw [attachCodeDecls_eq_foldr]; exact fv_attach_nobind _ fun d hd => (hsets d hd).binds.1
    have hjvk : ∀ x, Code.jfv (attachCodeDecls sets k₀) x ↔ Code.jfv k₀ x := by
      rw [attachCodeDecls_eq_foldr]; exact jfv_attach_nojp _ fun d hd => (hsets d hd).binds.2
    have hin
        : ∀ x,
          x ≠ decl.fvarId → Code.fv (attachCodeDecls sets k₀) x
            → Code.fv (.let decl (attachCodeDecls sets k₀)) x := fun x hx h =>
      .inr ⟨hx, h⟩
    obtain ⟨ff, fj⟩ := reuseFastF_free L t info u xs rjp p
    have hxs
        : ∀ x,
          x = t ∨ Arg.fvar x ∈ xs.toList → Code.fv (.let decl (attachCodeDecls sets k₀)) x := by
      intro x hx
      refine .inl ?_
      rw [hv]
      simp only [LetValue.fv]
      exact hx.imp id Array.mem_toList_iff.1
    have hrm
        : ∀ d ∈ (remapSetsF a (partitionF L p sets).1).toList,
          ∃ d₀ ∈ (partitionF L p sets).1.toList,
            IsSet d ∧ ∀ x, declFv d x → x = a ∨ setVal? d₀ = some x := fun d hd =>
      remapSetsF_mem (fun d hd => hsets d (hself d hd).1) hd
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Code.fv, List.mem_map, List.mem_singleton] at hx
      rcases hx with ⟨hnr, hx⟩ | hx
      · rcases hfb x hx with hx | ⟨t', p', hT'⟩
        · refine .inl (hin x ?_ ?_)
          · intro he; subst he; simp at hnr
          · rw [attachCodeDecls_eq_foldr,
                fv_attach_nobind _ (fun d hd => (hsets d (hnec d hd)).binds.1)]
              at hx
            rw [hfvk]
            exact hx.imp (fun ⟨d, hd, h⟩ => ⟨d, hnec d hd, h⟩) id
        · exact .inr ⟨t', p', by simp only [TMap.set] at hT'; split at hT' <;> first | cases hT' | exact hT'⟩
      · rw [(mkIfF_props f rt _ _).1] at hx
        rcases hx with rfl | hx | hx
        · exact .inr ⟨t, p, hT⟩
        · exact .inl (hxs x (ff x hx))
        · left
          simp only [reuseSlowF, Code.fv, LetValue.fv] at hx
          rcases hx with hx | ⟨hxa, hx⟩
          · exact hxs x (.inr (Array.mem_toList_iff.2 hx))
          · rw [attachCodeDecls_eq_foldr,
                fv_attach_nobind _
                  (fun d hd => by obtain ⟨_, _, hs, _⟩ := hrm d hd; exact hs.binds.1)]
              at hx
            rcases hx with ⟨d, hd, hx⟩ | hx
            · obtain ⟨d₀, hd₀, -, hfv⟩ := hrm d hd
              rcases hfv x hx with rfl | hv₀
              · exact absurd rfl hxa
              · have hpr := isSelfSetF_proj (hself d₀ hd₀).2 hv₀
                refine hin x (fun he => hpr (he ▸ hrr)) ?_
                rw [hfvk]
                exact .inl ⟨d₀, (hself d₀ hd₀).1, (hsets d₀ (hself d₀ hd₀).1).fv_setVal hv₀⟩
            · simp [Code.fv] at hx; exact absurd hx hxa
    · simp only [Code.jfv] at hx ⊢
      rcases hx with hx | ⟨hxr, hx⟩
      · have hx := hjb x hx
        rw [attachCodeDecls_eq_foldr, jfv_attach_nojp _ (fun d hd => (hsets d (hnec d hd)).binds.2)]
          at hx
        rw [hjvk]
        exact hx
      · rw [(mkIfF_props f rt _ _).2] at hx
        rcases hx with hx | hx
        · exact absurd (fj x hx) hxr
        · simp only [reuseSlowF, Code.jfv] at hx
          rw [attachCodeDecls_eq_foldr,
              jfv_attach_nojp _ (fun d hd => by obtain ⟨_, _, hs, _⟩ := hrm d hd; exact hs.binds.2)]
            at hx
          simp [Code.jfv] at hx
          exact absurd hx hxr
  | @reset T rt suf suf' zs mask decl n p h k k₂ rj rjbn f fbn c cbn us hsuf hM hv _ ihk =>
    intro hok
    obtain ⟨-, -, hkok⟩ := (allH_attach _ _).1 hok
    obtain ⟨hf2, hj2⟩ := ihk hkok
    obtain ⟨sf, sj⟩ := resetSlowF_props p mask rj c
    obtain ⟨ff, fj⟩ := resetFastF_props p mask rj c us
    obtain ⟨mf, mj⟩ := mkIfF_props c rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx := hsuf.fv _ x hx
      have hbody
          : ∀ y,
            Code.fv
                (.jp ⟨rj, rjbn, #[⟨decl.fvarId, decl.binderName, tobject, false⟩,
                    ⟨f, fbn, uint8, false⟩], rt, k₂⟩
                  (.let ⟨c, cbn, uint8, .isShared p⟩
                    (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us)))) y
              → Code.fv (.let decl k) y ∨ (∃ i ch pe, (i, y, ch, pe) ∈ zs)
                ∨ ∃ t p', T t = some (p', y) := by
        intro y hy
        simp only [Code.fv, LetValue.fv] at hy
        have hY : ∀ y, y = p → Code.fv (.let decl k) y := by
          rintro y rfl; simp [Code.fv, hv, LetValue.fv]
        rcases hy with ⟨hnp, hy⟩ | hy | ⟨hxc, hy⟩
        · simp at hnp
          rcases hf2 y hy with hy | ⟨t', p', hT'⟩
          · exact .inl (.inr ⟨hnp.1, hy⟩)
          · simp only [TMap.set] at hT'
            split at hT'
            · cases hT'; exact absurd rfl hnp.2
            · exact .inr (.inr ⟨t', p', hT'⟩)
        · exact .inl (hY y hy)
        · rw [mf] at hy
          rcases hy with rfl | hy | hy
          · exact absurd rfl hxc
          · grind
          · rcases sf y hy with rfl | rfl | ⟨ch, pe, hy⟩
            · exact .inl (hY _ rfl)
            · exact absurd rfl hxc
            · obtain ⟨i, hi⟩ := mem_mask hy
              exact .inr (.inl ⟨i, ch, pe, (hM.2.1 i y ch pe).1 hi⟩)
      have hstep : ∀ (ds : List (CodeDecl .impure)) y,
          Code.fv (ds.foldr attachCodeDecl
            (.jp ⟨rj, rjbn, #[⟨decl.fvarId, decl.binderName, tobject, false⟩,
                ⟨f, fbn, uint8, false⟩], rt, k₂⟩
              (.let ⟨c, cbn, uint8, .isShared p⟩
                (mkIfF c uint8 rt (resetSlowF p mask rj c) (resetFastF p mask rj c us))))) y
          → Code.fv (ds.foldr attachCodeDecl (.let decl k)) y
            ∨ ((∃ i ch pe, (i, y, ch, pe) ∈ zs) ∧ ∀ d ∈ ds, y ∉ declVB d)
            ∨ ∃ t p', T t = some (p', y) := by
        intro ds
        induction ds with
        | nil =>
          intro y hy
          rcases hbody y hy with h | h | h
          · exact .inl h
          · exact .inr (.inl ⟨h, by simp⟩)
          · exact .inr (.inr h)
        | cons d ds ih =>
          intro y hy
          simp only [List.foldr_cons, fv_attach1, List.mem_cons, forall_eq_or_imp] at hy ⊢
          rcases hy with hy | ⟨hb, hy⟩
          · exact .inl (.inl hy)
          · rcases ih y hy with h | ⟨h1, h2⟩ | h
            · exact .inl (.inr ⟨hb, h⟩)
            · exact .inr (.inl ⟨h1, hb, h2⟩)
            · exact .inr (.inr h)
      rcases hstep suf x hx with h | ⟨⟨i, ch, pe, hi⟩, hn⟩ | h
      · exact .inl h
      · exact .inl (hsuf.fv_of_mem _ i x ch pe hi hn)
      · exact .inr h
    · refine jfv_attach_mono (fun y hy => ?_) suf x (hsuf.jfv _ x hx)
      simp only [Code.jfv] at hy ⊢
      rcases hy with hy | ⟨hxr, hy⟩
      · exact hj2 y hy
      · grind
  | _ => grind [Code.fv, Alts.fv, Code.jfv, Alts.jfv, Code.all_cases_mk, Alt.getCode]

/-! ## Declarations -/

theorem Code.reuseNP_of_letsIn {L : LetVals} {c : Code .impure}
    : Code.LetsIn L c → Code.ReuseNP L c :=
  Code.AllH.mono fun i h => by
    cases i with
    | «let» decl => exact fun _ _ _ _ _ hv => by rw [show L decl.fvarId = _ from h, hv]; rfl
    | _ => exact trivial

/-- The instructions that `expandResetReuse` inserts have known types. -/
theorem inserted_impureTypesKnown : Inserted KnownImpureTy Head.ImpureTypesKnown where
  jpTy h := h.1
  casesTy h := h
  mkIf h _ _ _ := h
  reuse _ h := ⟨fun _ _ => ⟨h.1, trivial⟩, fun hr _ _ => ⟨hr, by simpa using h.1⟩⟩
  reset _ _ _ hr _ _ _ _ := ⟨hr, by simp [KnownImpureTy.tobject, KnownImpureTy.uint8]⟩
  isShared _ _ _ := ⟨KnownImpureTy.uint8, trivial⟩
  oproj _ _ _ _ := ⟨KnownImpureTy.tobject, trivial⟩
  sset h _ := h

/-- The `cases` that `expandResetReuse` inserts are well-formed. -/
theorem inserted_casesWF : Inserted (fun _ => True) Head.CasesWF where
  jpTy _ := trivial
  casesTy _ := trivial
  mkIf _ _ _ _ := by simp [mkIfF, Head.CasesWF, Cases.alts, Alt.info?]
  reuse _ _ := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  reset _ _ _ _ _ _ _ _ := trivial
  isShared _ _ _ := trivial
  oproj _ _ _ _ := trivial
  sset _ _ := trivial

/-- The output of the pass for a declaration is well-formed, with known types. -/
theorem DeclOut.wf
    {L : LetVals} {decl decl' : Decl .impure} (h : DeclOut L decl decl') (hwf : Decl.WF decl)
    (htk : Decl.ImpureTypesKnown decl) (hl : ∀ c, decl.value = .code c → Code.LetsIn L c)
    : Decl.WF decl' ∧ Decl.ImpureTypesKnown decl' ∧ decl'.name = decl.name := by
  have hall := h.allH inserted_impureTypesKnown htk.1 htk.2.2
  have hcw := h.allH inserted_casesWF trivial hwf.casesWF
  obtain ⟨v, rfl, hv⟩ := h
  obtain ⟨hu, hcl, -⟩ := hwf
  obtain ⟨htt, htp, -⟩ := htk
  have hpid : Decl.paramIds { decl with value := v } = Decl.paramIds decl := rfl
  split at hv
  · rename_i c hdv
    obtain ⟨c', rfl, hc', hub⟩ := hv
    unfold Decl.Closed at hcl
    rw [hdv] at hcl
    have hok : (∀ x, Code.fv c' x → Code.fv c x) ∧ (∀ x, Code.jfv c' x → Code.jfv c x) := by
      rcases hc' with rfl | hc'
      · exact ⟨fun _ h => h, fun _ h => h⟩
      · obtain ⟨hf, hj⟩ := Code.ERT.free hc' (Code.reuseNP_of_letsIn (hl _ hdv))
        exact ⟨fun x hx => (hf x hx).resolve_right (fun ⟨_, _, h⟩ => nomatch h), hj⟩
    obtain ⟨kf, kj⟩ := hok
    exact ⟨
      ⟨hub hu, ⟨fun x hx => hcl.1 x (kf x hx), fun x hx => hcl.2 x (kj x hx)⟩, hcw⟩,
      ⟨htt, htp, hall⟩,
      rfl
    ⟩
  · rename_i e hdv
    subst hv
    unfold Decl.UniqueBinders at hu
    rw [hdv] at hu
    exact ⟨⟨hu, trivial, hcw⟩, ⟨htt, htp, hall⟩, rfl⟩

theorem declsOut_wf {L : LetVals}
    : ∀ {ds ds' : List (Decl .impure)},
      AlphaEqv.ListRel (DeclOut L) ds ds'
        → (∀ d ∈ ds, Decl.WF d ∧ Decl.ImpureTypesKnown d ∧ ∀ c, d.value = .code c → Code.LetsIn L c)
        → (∀ d ∈ ds', Decl.WF d ∧ Decl.ImpureTypesKnown d) ∧ ds'.map (·.name) = ds.map (·.name)
  | [], [], _, _ => ⟨fun _ h => (nomatch h), rfl⟩
  | d :: ds, d' :: ds', ⟨hd, hds⟩, hok => by
    obtain ⟨h1, h2, h3⟩ := (hd.wf (hok d (.head _)).1 (hok d (.head _)).2.1 (hok d (.head _)).2.2)
    obtain ⟨r1, r2⟩ := declsOut_wf hds (fun d hd => hok d (.tail _ hd))
    refine ⟨fun e he => ?_, by simp [h3, r2]⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1, h2⟩
    · exact r1 e he
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

/--
A successful run of `expandResetReuse` on well-formed declarations with known types, whose `let`s
are recorded in the local context, produces well-formed declarations with known types.
-/
theorem expandResetReuse_wf
    {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : expandResetReuse.run decls ctx s = .ok (decls', s')) (hwf : Decls.WF decls)
    (htk : ∀ decl ∈ decls, Decl.ImpureTypesKnown decl)
    (hlets : ∀ decl ∈ decls, Decl.LetsInLCtx s.lctx decl)
    (hng : ∀ decl ∈ decls, NGenFresh s.ngen decl) (hinc : ∀ decl ∈ decls, Decl.IncsPos decl)
    (hdec : ∀ decl ∈ decls, Decl.ResetDecsOne decl)
    : Decls.WF decls' ∧ ∀ decl ∈ decls', Decl.ImpureTypesKnown decl := by
  have hrel := (expandResetReuse_run_rel h hwf hlets hng hinc hdec).1
  obtain ⟨h1, h2⟩ :=
    declsOut_wf hrel fun d hd => by
      have hd := Array.mem_toList_iff.1 hd
      refine ⟨hwf.decls d hd, htk d hd, fun c hv => ?_⟩
      have := hlets d hd
      unfold Decl.LetsInLCtx at this
      rw [hv] at this
      exact this.2
  refine ⟨
    ⟨?_, fun d hd => (h1 d (Array.mem_toList_iff.2 hd)).1⟩,
    fun d hd => (h1 d (Array.mem_toList_iff.2 hd)).2
  ⟩
  rw [h2]
  exact hwf.namesNodup

end Lean.Compiler.LCNF.ERSpec
