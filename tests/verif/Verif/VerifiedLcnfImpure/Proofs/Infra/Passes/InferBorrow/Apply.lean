module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Infer
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Iterators
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapMRel
import all Lean.Compiler.LCNF.Basic

/-!
`apply` relates each declaration to its output by `Rel`, given a parameter map that assigns to the
declarations and join points arrays of parameters with changed borrow annotations (`PMInv`). It
changes only the local context of the state.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-- The state keeps everything but the local context. -/
def SameExceptLCtx (s₀ s : CompilerM.State) : Prop := StoreEq s₀ s ∧ s.ngen = s₀.ngen

theorem SameExceptLCtx.lctx {s₀ s : CompilerM.State} (h : SameExceptLCtx s₀ s) (lctx : LCtx)
    : SameExceptLCtx s₀ { s with lctx } :=
  h

theorem updateParams_eq (ps bs : Array (Param .impure))
    : apply.updateParams ps bs = (ps.zip bs).mapM (fun x => x.1.updateBorrow x.2.borrow) := by
  unfold apply.updateParams
  exact toArray_mapM_zip_iterM ps bs _

theorem borrowEq_of_zip
    : ∀ (ps bs : List (Param .impure)) (ys : List (Param .impure)),
      bs.length = ps.length
        → AlphaEqv.ListRel
          (fun (pb : Param .impure × Param .impure) p' => Param.BorrowEq pb.1 p')
          (ps.zip bs) ys
        → AlphaEqv.ListRel Param.BorrowEq ps ys
  | [], [], [], _, _ => trivial
  | p :: ps, b :: bs, y :: ys, hl, ⟨h, hr⟩ => ⟨h, borrowEq_of_zip ps bs ys (by simpa using hl) hr⟩
  | [], _ :: _, _, hl, _
  | _ :: _, [], _, hl, _ => by
    simp at hl
  | [], [], _ :: _, _, h
  | p :: ps, b :: bs, [], _, h =>
    h.elim

theorem updateParams_spec
    (s₀ : CompilerM.State)
    (ps bs : Array (Param .impure)) (hlen : bs.size = ps.size)
    (post : Array (Param .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      SameExceptLCtx s₀ s ∧ ∀ ps' s', Params.BorrowEq ps ps' → SameExceptLCtx s₀ s' → post ps' c s'⦄
      apply.updateParams ps bs
      ⦃post⦄ := by
  rw [updateParams_eq]
  have :=
    array_mapM_rel (SameExceptLCtx s₀)
      (fun (pb : Param .impure × Param .impure) p' => Param.BorrowEq pb.1 p')
      (fun x => x.1.updateBorrow x.2.borrow)
      (ps.zip bs)
      (fun ⟨p, b⟩ _ post => by
        vcgen
        all_goals rename_i hs hpost _
        all_goals
          first
          | exact hpost _ _ (by cases p; rfl) hs
          | exact hpost _ _ (by cases p; rfl) (hs.lctx _))
      post
  refine ⟨fun c s h => this.le_wp c s ⟨h.1, fun ys s' hr hs => h.2 _ _ ?_ hs⟩⟩
  rcases ps with ⟨ps⟩
  rcases bs with ⟨bs⟩
  rcases ys with ⟨ys⟩
  exact borrowEq_of_zip ps bs ys (by simpa using hlen) (by simpa [Array.toList_zip] using hr)

theorem entry_of_src
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls)
    {M : Std.HashMap ParamMap.Key (Array (Param .impure))} (hpm : PMInv decls M)
    {k : ParamMap.Key} {qs : Array (Param .impure)} (hq : (k, qs) ∈ Src decls)
    : Params.BorrowEq qs M[k]! := by
  have := hpm.2 k qs hq
  rw [Std.HashMap.mem_iff_isSome_getElem?] at this
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.1 this
  obtain ⟨qs', hq', hb⟩ := hpm.1 k ps hps
  obtain rfl := Src_unique decls hwf hq hq'
  rw [Std.HashMap.getElem!_eq_get!_getElem?, hps]
  exact hb

/-- `Code.BorrowEq` for `cases` alternatives. -/
def AltBorrowEq : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _ => i' = i ∧ Code.BorrowEq k k'
  | .default k, .default k' => Code.BorrowEq k k'
  | _, _ => False

theorem alts_borrowEq
    : ∀ {alts alts' : List (Alt .impure)},
      AlphaEqv.ListRel AltBorrowEq alts alts' → Alts.BorrowEq alts alts'
  | [], [], _ => .nil
  | a :: as, a' :: as', ⟨h, hr⟩ => by
    cases a <;> cases a' <;> simp only [AltBorrowEq] at h
      <;> first
        | exact .default h (alts_borrowEq hr)
        | (obtain ⟨rfl, h⟩ := h; exact .ctorAlt _ h (alts_borrowEq hr))
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem applyGo_spec
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls)
    (s₀ : CompilerM.State)
    {map : ParamMap} (hpm : PMInv decls map.map)
    {d : Decl .impure} {c : Code .impure} (hd : d ∈ decls) (hc : d.value = .code c)
    : ∀ code : Code .impure,
      Code.NoRC code → (∀ jp ∈ Code.jps code, jp ∈ Code.jps c)
        → ∀ post : Code .impure → CompilerM.Assn,
          ⦃fun ctx s =>
            SameExceptLCtx s₀ s
              ∧ ∀ code' s', Code.BorrowEq code code' → SameExceptLCtx s₀ s' → post code' ctx s'⦄
          apply.go map d.name code
          ⦃post⦄ := by
  intro code
  induction code using apply.go.induct with
  | case1 decl k ihv ihk =>
    intro hrc hjps post
    rcases decl with ⟨j, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hrc' := (Code.noRC_jp _ _).1 hrc
    simp only [FunDecl.value] at hrc'
    have hjp : (j, ps) ∈ Code.jps c := hjps _ (by simp [Code.jps])
    have hent :=
      entry_of_src hwf hpm
        ((mem_Src decls (k := .jp d.name j) (qs := ps)).2 ⟨d, hd, c, hc, Or.inr ⟨j, rfl, hjp⟩⟩)
    have hv := ihv hrc'.1 (fun jp h => hjps jp (by simp [Code.jps, h]))
    have hk := ihk hrc'.2 (fun jp h => hjps jp (by simp [Code.jps, h]))
    have hps :=
      updateParams_spec s₀ ps map.map[ParamMap.Key.jp d.name j]! (Params.BorrowEq.size_eq hent)
    clear ihv ihk
    rw [apply.go]
    simp only [FunDecl.value, FunDecl.params, FunDecl.type, FunDecl.fvarId]
    vcgen
    all_goals first | assumption | skip
    rename_i hpost s₁ hps' hs₁ b' s₂ hb hs₂ k' s₃ hk hs₃
    simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
    exact hpost _ _ (.jp j bn _ _ t hps' hb hk) hs₃
  | case2 cs ih =>
    intro hrc hjps post
    rcases cs with ⟨tn, rt, discr, alts⟩
    have hm :=
      array_mapM_rel (SameExceptLCtx s₀) AltBorrowEq (·.mapCodeM (apply.go map d.name))
        (Cases.mk tn rt discr alts).alts
        (fun a ha post' => by
          have iha :=
            ih a ha ((Code.noRC_cases _).1 hrc a ha)
              (fun jp h => hjps jp ((Code.jps_cases _ jp).2 ⟨a, ha, h⟩))
          clear ih
          rw [Alt.mapCodeM_eq]
          cases a with
          | ctorAlt | default =>
            simp only [Alt.getCode] at iha ⊢
            vcgen
            all_goals first | assumption | skip
            rename_i h k' s' hst hs'
            refine h _ _ ?_ hs'
            simp only [Alt.updateCode, AltBorrowEq]
            first | exact ⟨trivial, hst⟩ | exact hst
          | alt _ _ _ h => nomatch h)
    rw [apply.go, Array.mapMonoM_eq_mapM]
    vcgen
    all_goals first | assumption | skip
    rename_i h alts' s' hr hs'
    simp only [Code.updateAlts!, Cases.updateAlts]
    rcases alts with ⟨alts⟩
    rcases alts' with ⟨alts'⟩
    exact h _ _ (.cases tn rt discr (alts_borrowEq hr)) hs'
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro hrc hjps post
    have := ih hrc.2 (fun jp h => hjps jp (by simpa [Code.jps] using h))
    clear ih
    rw [apply.go]
    vcgen
    all_goals first | assumption | skip
    rename_i h k' s' hst hs'
    simp only [Code.updateCont!]
    first
    | exact h _ _ (.letValues _ _ _ hst) hs'
    | exact h _ _ (.let _ hst) hs'
    | exact h _ _ (.sset _ _ _ _ _ hst) hs'
    | exact h _ _ (.uset _ _ _ hst) hs'
  | case7 | case8 | case9 | case10 =>
    intro _ _ post
    rw [apply.go]
    vcgen
    rename_i hs h
    first
    | exact h _ _ (.returnValues _) hs
    | exact h _ _ (.return _) hs
    | exact h _ _ (.jmp _ _) hs
    | exact h _ _ (.unreach _) hs
  | case11 | case12 | case13 | case14 | case15 => intro hrc; exact nomatch hrc.root

theorem apply_spec
    {decls : Array (Decl .impure)} (hwf : Decls.WF decls) (hrc : ∀ d ∈ decls, Decl.NoRC d)
    (s₀ : CompilerM.State)
    {map : ParamMap} (hpm : PMInv decls map.map)
    (post : Array (Decl .impure) → CompilerM.Assn)
    : ⦃fun c s =>
      SameExceptLCtx s₀ s
        ∧ ∀ r s', AlphaEqv.ListRel Rel decls.toList r.toList → SameExceptLCtx s₀ s' → post r c s'⦄
      apply decls map
      ⦃post⦄ := by
  unfold apply
  refine array_mapM_rel (SameExceptLCtx s₀) Rel _ decls (fun d hd post => ?_) post
  split
  · rename_i c hc
    have hrc' : Code.NoRC c := (hrc d hd).code hc
    have hgo := applyGo_spec hwf s₀ hpm hd hc c hrc' (fun _ h => h)
    have hent :=
      entry_of_src hwf hpm
        ((mem_Src decls (k := .decl d.name) (qs := d.params)).2 ⟨d, hd, c, hc, Or.inl ⟨rfl, rfl⟩⟩)
    have hps :=
      updateParams_spec s₀ d.params map.map[ParamMap.Key.decl d.name]!
        (Params.BorrowEq.size_eq hent)
    vcgen
    all_goals first | assumption | skip
    rename_i h s₁ hc' hs₁ s₂ hps' hs₂
    refine h _ _ ⟨rfl, hps', ?_⟩ hs₂
    simp only [hc, DeclValue.BorrowEq]
    exact hc'
  · rename_i hc
    vcgen
    rename_i hs h
    refine h _ _ ⟨rfl, Params.BorrowEq.refl _, ?_⟩ hs
    rcases hv : d.value with c | e
    · exact absurd hv (hc c)
    · simp [DeclValue.BorrowEq]

end Lean.Compiler.LCNF.InferBorrowSpec
