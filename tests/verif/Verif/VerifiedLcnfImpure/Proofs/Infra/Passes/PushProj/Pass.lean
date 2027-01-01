module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.PushProj.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
import all Lean.Compiler.LCNF.Basic

/-!
The monadic `pushProj` pass of `Passes/PushProj.lean` computes the pure projection pushing of
`Proofs/Infra/Passes/PushProj/Spec.lean` (the fuel always suffices), and then internalizes the
result, which yields an output related to the input by `Rel` whenever the pure result satisfies
`InternalizeSpec.Decl.Safe` (`Proofs/Infra/Util/InternalizeProof.lean`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.PushProjSpec

/-- The alternatives `orig` with `pushed[i]` attached to alternative `i`. -/
def attachAlts (orig : Array (Alt .impure)) (pushed : Array (Array (CodeDecl .impure)))
    : Array (Alt .impure) :=
  orig.mapIdx fun i a => Alt.updateCode a (attachCodeDecls pushed[i]! a.getCode)

theorem _root_.Array.size_pos_of_isEmpty_false {xs : Array α} (h : xs.isEmpty = false)
    : 0 < xs.size := by
  rcases xs with ⟨l⟩; cases l <;> simp_all

/-- The variable of a declaration that `Cases.pushProjs.go` may push. -/
def sinkVar? (sinkPaps : Bool) (adjacent : Bool) (altsUsed : Array FVarIdHashSet)
    : CodeDecl .impure → Option FVarId
  | .let decl =>
    match decl.value with
    | .uproj .. | .oproj .. | .sproj .. => if adjacent then some decl.fvarId else none
    | .pap .. =>
      if sinkPaps && altsUsed.countP (·.contains decl.fvarId) == 1 then some decl.fvarId else none
    | _ => none
  | _ => none

theorem pushProjsGo_eq_step
    {sinkPaps : Bool} {decls : Array (CodeDecl .impure)} (h : decls.isEmpty = false)
    (pushed altsUsed ctx ctxUsed firstPap adjacent)
    : pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent
      = match sinkVar? sinkPaps adjacent altsUsed decls.back! with
        | some p =>
          if ctxUsed.contains p = false then
            pushProjsGo sinkPaps decls.pop
              (pushed.mapIdx fun i ds =>
                if altsUsed[i]!.contains p then #[decls.back!] ++ ds else ds)
              (altsUsed.map fun used =>
                if used.contains p then decls.back!.collectUsed used else used)
              ctx ctxUsed firstPap adjacent
          else
            pushProjsGo sinkPaps decls.pop pushed altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed) firstPap adjacent
        | none =>
          if decls.pop.size ≤ firstPap then
            (decls.pop.push decls.back! ++ ctx.reverse, pushed)
          else
            pushProjsGo sinkPaps decls.pop pushed altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed) firstPap false := by
  rw [pushProjsGo]
  simp only [h, Bool.false_eq_true, ↓ reduceIte]
  generalize decls.back! = b
  cases b <;> simp only [sinkVar?]
  rename_i decl
  cases decl.value <;> simp only []
  all_goals
    first
    | (split <;> simp)
    | simp

theorem pushProjs_go_eq_step
    {sinkPaps : Bool} {decls : Array (CodeDecl .impure)} (h : decls.isEmpty = false)
    (alts altsUsed ctx ctxUsed firstPap adjacent)
    : Cases.pushProjs.go sinkPaps decls alts altsUsed ctx ctxUsed firstPap adjacent
      = match sinkVar? sinkPaps adjacent altsUsed decls.back! with
        | some p =>
          if ctxUsed.contains p = false then do
            let alts ←
              alts.mapIdxM fun i alt =>
                alt.mapCodeM fun k => do
                  if altsUsed[i]!.contains p then
                    return attachCodeDecls #[decls.back!] k
                  else
                    return k
            Cases.pushProjs.go sinkPaps decls.pop alts
              (altsUsed.map fun used =>
                if used.contains p then decls.back!.collectUsed used else used)
              ctx ctxUsed firstPap adjacent
          else
            Cases.pushProjs.go sinkPaps decls.pop alts altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed) firstPap adjacent
        | none =>
          if decls.pop.size ≤ firstPap then
            pure (decls.pop.push decls.back! ++ ctx.reverse, alts)
          else
            Cases.pushProjs.go sinkPaps decls.pop alts altsUsed (ctx.push decls.back!)
              (decls.back!.collectUsed ctxUsed) firstPap false := by
  rw [Cases.pushProjs.go]
  simp only [h, Bool.false_eq_true, ↓ reduceIte]
  generalize decls.back! = b
  cases b <;> simp only [sinkVar?]
  rename_i decl
  cases decl.value <;> simp only []
  all_goals
    first
    | (split <;> simp)
    | simp

theorem map_ite_pure
    {m : Type → Type} [Monad m] [LawfulMonad m] (f : α → β) (c : Prop) [Decidable c] (a b : α)
    : f <$> (if c then pure a else pure b : m α) = pure (f (if c then a else b)) := by
  split <;> simp

theorem pushProjsGo_size
    (sinkPaps : Bool)
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed firstPap adjacent,
          (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2.size
            = pushed.size := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed firstPap adjacent
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · split
        · rw [ih _ hlt _ rfl]; simp
        · exact ih _ hlt _ rfl _ _ _ _ _ _
      · split
        · rfl
        · exact ih _ hlt _ rfl _ _ _ _ _ _
    · rw [pushProjsGo]; simp [he]

theorem attachAlts_push
    (orig : Array (Alt .impure)) (pushed : Array (Array (CodeDecl .impure)))
    (hsz : pushed.size = orig.size)
    (b : CodeDecl .impure) (p : FVarIdHashSet → Bool) (altsUsed : Array FVarIdHashSet)
    : (attachAlts orig pushed).mapIdx (fun i alt =>
        Alt.updateCode alt
          (if p altsUsed[i]! then attachCodeDecls #[b] alt.getCode else alt.getCode))
      = attachAlts orig (pushed.mapIdx fun i ds => if p altsUsed[i]! then #[b] ++ ds else ds) := by
  apply Array.ext
  · simp [attachAlts]
  · intro i h₁ h₂
    have hi : i < orig.size := by simpa [attachAlts] using h₁
    have hp : i < pushed.size := by omega
    simp only [attachAlts, Array.getElem_mapIdx]
    rw [getElem!_pos (pushed.mapIdx _) i (by simpa using hp), getElem!_pos pushed i hp]
    simp only [Array.getElem_mapIdx]
    split
      <;> simp [Alt.getCode_updateCode, Alt.updateCode_updateCode, attachCodeDecls_append]

theorem pushProjs_go_eq
    (sinkPaps : Bool)
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed firstPap adjacent (orig : Array (Alt .impure)),
          pushed.size = orig.size
            → Cases.pushProjs.go sinkPaps decls (attachAlts orig pushed) altsUsed ctx ctxUsed
                firstPap adjacent
              = pure (
                (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).1,
                attachAlts orig
                  (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2
              ) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed firstPap adjacent orig hsz
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he, pushProjs_go_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · split
        · simp only [Alt.mapCodeM_eq, bind_pure_comp, map_ite_pure,
            Array.mapIdxM_pure, pure_bind]
          rw [attachAlts_push orig pushed hsz _ (fun u => u.contains _) altsUsed]
          exact ih _ hlt _ rfl _ _ _ _ _ _ _ (by simp [hsz])
        · exact ih _ hlt _ rfl _ _ _ _ _ _ _ hsz
      · split
        · rfl
        · exact ih _ hlt _ rfl _ _ _ _ _ _ _ hsz
    · rw [pushProjsGo, Cases.pushProjs.go]; simp [he]

def AllLets (ds : Array (CodeDecl .impure)) : Prop := ∀ d ∈ ds, ∃ decl, d = .let decl

theorem pushProjGo_attach
    (sinkPaps : Bool) (ds : Array (CodeDecl .impure)) (h : AllLets ds)
    (k : Code .impure) (acc : Array (CodeDecl .impure))
    : Code.pushProjGo sinkPaps (attachCodeDecls ds k) acc = Code.pushProjGo sinkPaps k (acc ++ ds) := by
  rcases ds with ⟨l⟩
  simp only [attachCodeDecls_eq_foldr, AllLets, List.mem_toArray] at *
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    obtain ⟨decl, rfl⟩ := h d (by simp)
    simp only [List.foldr_cons, attachCodeDecl]
    rw [Code.pushProjGo, ih _ (fun d hd => h d (by simp [hd]))]
    congr 1
    rcases acc with ⟨a⟩
    simp

theorem pushProj_go_attach
    (sinkPaps : Bool) (ds : Array (CodeDecl .impure)) (h : AllLets ds)
    (k : Code .impure) (acc : Array (CodeDecl .impure)) (fuel : Nat)
    : LCNF.Code.pushProj.go sinkPaps (attachCodeDecls ds k) acc fuel
      = LCNF.Code.pushProj.go sinkPaps k (acc ++ ds) fuel := by
  rcases ds with ⟨l⟩
  simp only [attachCodeDecls_eq_foldr, AllLets, List.mem_toArray] at *
  induction l generalizing acc with
  | nil => simp
  | cons d l ih =>
    obtain ⟨decl, rfl⟩ := h d (by simp)
    simp only [List.foldr_cons, attachCodeDecl]
    rw [LCNF.Code.pushProj.go, ih _ (fun d hd => h d (by simp [hd]))]
    congr 1
    rcases acc with ⟨a⟩
    simp

theorem sinkVar?_some
    {sinkPaps adjacent : Bool} {altsUsed : Array FVarIdHashSet} {b : CodeDecl .impure} {p : FVarId}
    (h : sinkVar? sinkPaps adjacent altsUsed b = some p)
    : ∃ decl, b = .let decl ∧ decl.fvarId = p := by
  unfold sinkVar? at h
  split at h
  · split at h <;> simp_all
  · simp at h

theorem pushProjsGo_allLets
    (sinkPaps : Bool)
    : ∀ (n : Nat) (decls : Array (CodeDecl .impure)),
      decls.size = n
        → ∀ pushed altsUsed ctx ctxUsed firstPap adjacent,
          (∀ ds ∈ pushed, AllLets ds)
            → ∀ ds ∈ (pushProjsGo sinkPaps decls pushed altsUsed ctx ctxUsed firstPap adjacent).2,
              AllLets ds := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro decls hn pushed altsUsed ctx ctxUsed firstPap adjacent hp
    cases he : decls.isEmpty
    · rw [pushProjsGo_eq_step he]
      have hlt : decls.pop.size < n := by have := Array.size_pos_of_isEmpty_false he; simp; omega
      split
      · rename_i p hb
        split
        · refine ih _ hlt _ rfl _ _ _ _ _ _ ?_
          intro ds hds
          simp only [Array.mem_mapIdx] at hds
          obtain ⟨i, hi, rfl⟩ := hds
          split
          · intro d hd
            simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at hd
            rcases hd with rfl | hd
            · obtain ⟨decl, h, -⟩ := sinkVar?_some hb; exact ⟨decl, h⟩
            · exact hp _ (Array.getElem_mem hi) d hd
          · exact hp _ (Array.getElem_mem hi)
        · exact ih _ hlt _ rfl _ _ _ _ _ _ hp
      · split
        · exact hp
        · exact ih _ hlt _ rfl _ _ _ _ _ _ hp
    · rw [pushProjsGo]; simpa [he] using hp

/-! ## Fuel -/

theorem casesDepth_cases (c : Cases pu)
    : (Code.cases c).casesDepth = Alts.casesDepth c.alts.toList + 1 := by
  rcases c with ⟨_, _, _, ⟨alts⟩⟩; rfl

theorem casesDepth_jp (decl : FunDecl pu) (k : Code pu)
    : (Code.jp decl k).casesDepth = max decl.value.casesDepth k.casesDepth := by
  cases decl; rfl

theorem casesDepth_le_of_mem {alts : List (Alt pu)} {a : Alt pu} (h : a ∈ alts)
    : a.getCode.casesDepth ≤ Alts.casesDepth alts := by
  induction alts with
  | nil => simp at h
  | cons b alts ih =>
    rcases List.mem_cons.1 h with rfl | h
    · cases a <;> simp only [Alts.casesDepth, Alt.getCode] <;> exact Nat.le_max_left _ _
    · have := ih h
      cases b <;> simp only [Alts.casesDepth] <;> omega

/-! ## The monadic pass computes the pure functions -/

theorem attachAlts_empty (alts : Array (Alt .impure))
    : attachAlts alts (alts.map fun _ => #[]) = alts := by
  apply Array.ext
  · simp [attachAlts]
  · intro i h₁ h₂
    simp only [attachAlts, Array.getElem_mapIdx]
    rw [getElem!_pos _ i (by simpa using h₂)]
    cases alts[i] <;> simp [Alt.updateCode, Alt.getCode]

theorem pushProj_go_spec (sinkPaps : Bool)
    : ∀ (c : Code .impure) (decls : Array (CodeDecl .impure)) (fuel : Nat),
      c.casesDepth ≤ fuel
        → ⦃fun _ _ => True⦄
          LCNF.Code.pushProj.go sinkPaps c decls fuel
          ⦃fun r _ _ => r = Code.pushProjGo sinkPaps c decls⦄ := by
  apply Code.pushProjGo.induct (sinkPaps := sinkPaps)
    (motive2 := fun c decls =>
      ∀ fuel,
        (Code.cases c).casesDepth ≤ fuel
          → ⦃fun _ _ => True⦄
            LCNF.Cases.pushProjs c decls sinkPaps fuel
            ⦃fun r _ _ => r = Cases.pushProjs sinkPaps c decls⦄)
  case case3 =>
    intro decls decl k ihv ihk fuel h
    rw [casesDepth_jp] at h
    have hv : ⦃fun _ _ => True⦄
        LCNF.Code.pushProj decl.value sinkPaps fuel
        ⦃fun r _ _ => r = Code.pushProjGo sinkPaps decl.value #[]⦄ := by
      rw [LCNF.Code.pushProj]; exact ihv fuel (by omega)
    have hk := ihk fuel (by omega)
    rw [LCNF.Code.pushProj.go, Code.pushProjGo]
    vcgen with finish
  case case16 =>
    intro c decls altsUsed ctxUsed r ih fuel h
    have hr
        : r
          = pushProjsGo sinkPaps decls (c.alts.map fun _ => #[]) (c.alts.map (·.getCode.collectUsed))
            #[] (({} : FVarIdHashSet) |>.insert c.discr) (firstPapIdx sinkPaps decls) true := by
      simp only [r, altsUsed, ctxUsed, Array.map_attach_eq_pmap, Array.pmap_eq_map]
    clear_value r
    rw [casesDepth_cases] at h
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hgo :=
      pushProjs_go_eq sinkPaps _ decls rfl (c.alts.map fun _ => #[])
        (c.alts.map (·.getCode.collectUsed)) #[] (({} : FVarIdHashSet) |>.insert c.discr)
        (firstPapIdx sinkPaps decls) true c.alts (by simp)
    rw [attachAlts_empty, ← hr] at hgo
    have hall : ∀ ds ∈ r.2, AllLets ds := by
      rw [hr]
      refine pushProjsGo_allLets sinkPaps _ _ rfl _ _ _ _ _ _ ?_
      intro ds hds
      simp only [Array.mem_map] at hds
      obtain ⟨_, _, rfl⟩ := hds
      simp [AllLets]
    have hlets : ∀ i : Nat, AllLets r.2[i]! := by
      intro i
      by_cases hi : i < r.2.size
      · rw [getElem!_pos _ i hi]; exact hall _ (Array.getElem_mem hi)
      · rw [getElem!_neg _ i hi]; intro d hd; exact absurd hd (Array.not_mem_empty d)
    have hsz : r.2.size = c.alts.size := by
      rw [hr]; exact (pushProjsGo_size sinkPaps _ decls rfl _ _ _ _ _ _).trans (by simp)
    have hm :=
      Array.mapMonoM_spec (attachAlts c.alts r.2)
        (fun x => x.mapCodeM fun x => x.pushProj sinkPaps fuel)
        (fun x => Alt.updateCode x (Code.pushProj sinkPaps x.getCode))
        (by
          intro x hx
          simp only [attachAlts, Array.mem_mapIdx] at hx
          obtain ⟨i, hi, rfl⟩ := hx
          have :=
            ih i c.alts[i] (Array.getElem_mem hi) fuel (by
              have := casesDepth_le_of_mem (Array.mem_toList_iff.2 (Array.getElem_mem hi)); omega)
          rw [Alt.mapCodeM_eq, Alt.getCode_updateCode, LCNF.Code.pushProj,
            pushProj_go_attach sinkPaps _ (hlets i)]
          rw [Array.empty_append]
          clear ih hr hgo
          vcgen
          rw [Code.pushProj, pushProjGo_attach sinkPaps _ (hlets i),
            Array.empty_append])
    have hfp
        : (if sinkPaps then decls.findIdx (fun
            | .let d => (d.value matches .pap ..)
            | _ => false) else decls.size)
          = firstPapIdx sinkPaps decls := by
      unfold firstPapIdx
      split
      · congr 1
      · rfl
    rw [LCNF.Cases.pushProjs, Cases.pushProjs]
    simp only []
    erw [hfp]
    rw [hgo, pure_bind, ← hr]
    dsimp only
    vcgen
    subst_vars
    congr 3
    apply Array.ext
    · simp [attachAlts]
    · intro i h₁ h₂
      simp only [attachAlts, Array.getElem_map, Array.getElem_mapIdx, Array.getElem_attach, Alt.getCode_updateCode, Alt.updateCode_updateCode, Code.pushProj]
      rw [pushProjGo_attach sinkPaps _ (hlets i)]
      simp
  all_goals
    intros
    rw [LCNF.Code.pushProj.go, Code.pushProjGo]
    first | (vcgen; done) | (apply_assumption; simpa [Code.casesDepth] using ‹_ ≤ _›)

theorem pushProj_code_spec (sinkPaps : Bool) (c : Code .impure)
    : ⦃fun _ _ => True⦄ LCNF.Code.pushProj c sinkPaps ⦃fun r _ _ => r = Code.pushProj sinkPaps c⦄ := by
  rw [LCNF.Code.pushProj]
  exact pushProj_go_spec sinkPaps c #[] _ (Nat.le_refl _)

/-! ## Declarations and the pass -/

/--
`Decl.pushProj` relates its input to its output by `Rel`, provided that internalizing the result of
the projection pushing is safe.
-/
theorem pushProj_decl_spec_of_safe
    (sinkPaps : Bool) (decl : Decl .impure) (hs : InternalizeSpec.Decl.Safe (Decl.pushProj sinkPaps decl))
    : ⦃fun _ _ => True⦄ LCNF.Decl.pushProj sinkPaps decl ⦃fun r _ _ => Rel sinkPaps decl r⦄ := by
  have hv :=
    DeclValue.mapCodeM_spec
      (fun c => LCNF.Code.pushProj c sinkPaps)
      (Code.pushProj sinkPaps) decl.value
      fun c _ => pushProj_code_spec sinkPaps c
  have hi := fun d => InternalizeSpec.Decl.internalize_spec d
  vcgen [LCNF.Decl.pushProj]
  all_goals subst_vars
  all_goals first | exact hs | exact ‹InternalizeSpec.Decl.Renames _ _›

/-- `mapM` relates each element to its result if `f` does. -/
theorem _root_.Array.mapM_rel_spec
    {α β : Type} (xs : Array α) (f : α → CompilerM β) (R : α → β → Prop)
    (hf : ∀ x ∈ xs, ⦃fun _ _ => True⦄ f x ⦃fun r _ _ => R x r⦄)
    : ⦃fun _ _ => True⦄ xs.mapM f ⦃fun r _ _ => AlphaEqv.ListRel R xs.toList r.toList⦄ := by
  rcases xs with ⟨l⟩
  rw [Array.mapM_eq_mapM_toList]
  suffices h : ⦃fun _ _ => True⦄ l.mapM f ⦃fun r _ _ => AlphaEqv.ListRel R l r⦄ by
    dsimp only
    vcgen with finish
  induction l with
  | nil => rw [List.mapM_nil]; vcgen; trivial
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih fun x hx => hf x (by simp at hx ⊢; exact Or.inr hx)
    rw [List.mapM_cons]
    vcgen with finish

theorem pushProj_run_spec_of_safe
    (occurrence : Nat)
    (decls : Array (Decl .impure))
    (hs : ∀ decl ∈ decls, InternalizeSpec.Decl.Safe (Decl.pushProj (occurrence == 0) decl))
    : ⦃fun _ _ => True⦄
      (pushProj occurrence).run decls
      ⦃fun r _ _ => AlphaEqv.ListRel (Rel (occurrence == 0)) decls.toList r.toList⦄ := by
  unfold LCNF.pushProj
  rw [Pass.mkPerDeclaration_run]
  refine Array.mapM_rel_spec _ _ (Rel (occurrence == 0)) fun decl hd => ?_
  simp only [checkSystem, pure_bind]
  exact pushProj_decl_spec_of_safe (occurrence == 0) decl (hs decl hd)

/-- A successful run of the pass relates its input to its output by `Rel`. -/
theorem pushProj_run_rel_of_safe
    {occurrence : Nat} {decls decls' : Array (Decl .impure)} {ctx : CompilerM.Context}
    {s s' : CompilerM.State} (h : (pushProj occurrence).run decls ctx s = .ok (decls', s'))
    (hs : ∀ decl ∈ decls, InternalizeSpec.Decl.Safe (Decl.pushProj (occurrence == 0) decl))
    : AlphaEqv.ListRel (Rel (occurrence == 0)) decls.toList decls'.toList := by
  have := CompilerM.triple_iff.1 (pushProj_run_spec_of_safe occurrence decls hs) ctx s trivial
  rw [h] at this
  exact this

end Lean.Compiler.LCNF.PushProjSpec
