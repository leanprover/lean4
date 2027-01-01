module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Mono
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Renames
import all Lean.Compiler.LCNF.Basic

/-!
The output of `explicitBoxing` is well-formed if the input is, the names of the new declarations are
fresh, and the types and binders that the pass writes into new code are closed and distinct.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## The relation on code -/

variable
  {σ : CastVars} {y x : FVarId} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
  {R : Std.HashMap Name ResultLayout} {rl? : Option ResultLayout}
  {Θ : TyCtx} {Aux : AuxName} {Γ : Binds} {rt : Expr} {c : Code .impure}

theorem ArgsRel.fv {as₁ as₂ : Array (Arg .impure)} (ha : ArgsRel σ as₁ as₂) (hm : Arg.fvar y ∈ as₂)
    : Arg.fvar y ∈ as₁ ∨ σ y ≠ none := by
  rcases as₁ with ⟨l₁⟩
  rcases as₂ with ⟨l₂⟩
  simp only [ArgsRel, List.mem_toArray] at ha hm ⊢
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at hm
    | cons => exact ha.elim
  | cons a₁ l₁ ih =>
    cases l₂ with
    | nil => exact ha.elim
    | cons a₂ l₂ =>
      obtain ⟨ha₁, hl⟩ := ha
      rcases List.mem_cons.1 hm with rfl | hm
      · cases a₁ with
        | fvar x =>
          rcases ha₁ with rfl | h
          · exact .inl List.mem_cons_self
          · exact .inr (by simp [h])
        | erased => simp [ArgRel] at ha₁
        | type _ h => nomatch h
      · exact (ih l₂ hl hm).imp (List.mem_cons_of_mem _) id

theorem LetValue.Box.fv
    {v v' : LetValue .impure} (h : LetValue.Box B S Θ σ v v') (hy : LetValue.fv v' y)
    : LetValue.fv v y ∨ σ y ≠ none := by
  have hargs
      : ∀ {as₁ as₂ : Array (Arg .impure)},
        ArgsRel σ as₁ as₂ → Arg.fvar y ∈ as₂ → Arg.fvar y ∈ as₁ ∨ σ y ≠ none :=
    ArgsRel.fv
  cases h with
  | fap _ _ _ ha | pap _ _ ha | papBoxed _ _ ha | ctor _ ha => exact hargs ha.argsRel hy
  | reuse _ _ _ ha | fvar _ ha =>
    rcases hy with rfl | hy
    · exact .inl (.inl rfl)
    · exact (hargs ha.argsRel hy).imp .inr id
  | _ => exact .inl hy

theorem VarRel.fv (h : VarRel σ x y) : y = x ∨ σ y ≠ none := h.imp id fun h' => by simp [h']

theorem ExpectVar.fv {T : Expr} (h : ExpectVar Θ σ T x y) : y = x ∨ σ y ≠ none := h.varRel.fv

theorem ArgsExpect.fv
    {tf : Nat → Expr} {as₁ as₂ : Array (Arg .impure)}
    (h : ArgsExpect Θ σ tf as₁ as₂) (hm : Arg.fvar y ∈ as₂)
    : Arg.fvar y ∈ as₁ ∨ σ y ≠ none :=
  h.argsRel.fv hm

theorem Cast.fv {T : Expr} {w : LetValue .impure} (h : Cast Aux Γ Θ x T w) (hy : LetValue.fv w y)
    : y = x := by
  cases h with
  | box => exact hy
  | unbox => exact hy
  | aux => simp [LetValue.fv] at hy

theorem Code.Box.fv
    {retTy : Expr} {Λ : JpParams} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : ∀ y, Code.fv c₂ y → Code.fv c₁ y ∨ σ y ≠ none := by
  induction h using
      Code.Box.rec
        (motive_2 := fun _ σ _ _ alts₁ alts₂ _ =>
          ∀ y, Alts.fv alts₂ y → Alts.fv alts₁ y ∨ σ y ≠ none)
    <;> grind [Code.fv, Alts.fv, LetValue.fv, Cast.fv, LetValue.Box.fv, ExpectVar.fv, ArgsExpect.fv,
      Code.HeadExpects.headReads, Code.HeadReads.fv, CastVars.set]

theorem Code.Box.jfv
    {retTy : Expr} {Λ : JpParams} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : ∀ y, Code.jfv c₂ y → Code.jfv c₁ y := by
  induction h using
      Code.Box.rec
        (motive_2 := fun _ _ _ _ alts₁ alts₂ _ => ∀ y, Alts.jfv alts₂ y → Alts.jfv alts₁ y)
    <;> grind [Code.jfv, Alts.jfv]

/-! ## Declarations -/

theorem Rel.name_eq {d₁ d₂ : Decl .impure} (h : Rel B Aux S R d₁ d₂) : d₂.name = d₁.name := by
  obtain ⟨mid, hm, -, -, rfl⟩ := h
  exact congrArg (·.name) hm

theorem Rel.wf {d₁ d₂ : Decl .impure} (h : Rel B Aux S R d₁ d₂) (hwf : Decl.WF d₁) : Decl.WF d₂ := by
  obtain ⟨mid, hm, hv, hu, rfl⟩ := h
  have hids : Decl.paramIds mid = Decl.paramIds d₁ := by
    simp only [Decl.paramIds]; rw [congrArg (·.params) hm]
  unfold DeclValue.Box at hv
  refine ⟨
    ElimDeadSpec.Decl.elimDeadVars_uniqueBinders hu,
    ElimDeadSpec.Decl.elimDeadVars_closed ?_,
    ElimDeadSpec.Decl.elimDeadVars_allH ?_
  ⟩
  · have hcl := hwf.closed
    unfold Decl.Closed at hcl ⊢
    rw [hids]
    rcases hv₁ : d₁.value with c₁ | e₁ <;> rcases hv₂ : mid.value with c₂ | e₂
      <;> simp only [hv₁, hv₂] at hv hcl ⊢
    · refine ⟨fun x hx => ?_, fun x hx => hcl.2 x (hv.jfv x hx)⟩
      rcases hv.fv x hx with h | h
      · exact hcl.1 x h
      · exact (h rfl).elim
    all_goals first | exact hv.elim | trivial
  · refine Decl.All.of_value (fun c₂ hv₂ => ?_) hwf.casesWF
    rcases hv₁ : d₁.value with c₁ | e₁ <;> simp only [hv₁, hv₂] at hv
    exact ⟨c₁, rfl, hv.casesWF⟩

theorem BoxConstDecl.wf
    {v : LetValue .impure} {t₁ t₂ : Expr} {d : Decl .impure}
    (h : BoxConstDecl v t₁ t₂ d) (hc : IsConst v) (hu : Decl.UniqueBinders d)
    : Decl.WF d := by
  obtain ⟨hp, -, c, hv, hcode⟩ := h
  refine ⟨hu, ?_, ?_⟩ <;> simp only [Decl.Closed, Decl.CasesWF, Decl.AllH, Decl.All, hv]
  all_goals
    cases v <;> simp only [IsConst] at hc
    all_goals
      unfold BoxConstCode at hcode
      split at hcode
      · obtain ⟨rfl, rfl, rfl, -⟩ := hcode
        try subst hc
        first
        | exact ⟨trivial, trivial, trivial⟩
        | refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rcases hx with hx | ⟨hne, hx | ⟨hne', hx⟩⟩
            · simp [LetValue.fv] at hx
            · exact (hne hx).elim
            · exact (hne' hx).elim
          · exact hx
      · exact hcode.elim

theorem BoxedTail.fv {res : FVarId} (h : BoxedTail rt res c) (hy : Code.fv c y) : y = res := by
  unfold BoxedTail at h
  split at h
  · obtain ⟨rfl, -⟩ := h; exact hy
  · obtain ⟨rfl, rfl, -⟩ := h
    rcases hy with hy | ⟨hne, hy⟩
    · exact hy
    · exact (hne hy).elim
  · exact h.elim

theorem BoxedTail.jfv_casesWF {res : FVarId} (h : BoxedTail rt res c)
    : (∀ y, ¬ Code.jfv c y) ∧ Code.CasesWF c := by
  unfold BoxedTail at h
  split at h
  · exact ⟨fun _ h => h, trivial⟩
  · exact ⟨fun _ h => h, trivial, trivial⟩
  · exact h.elim

theorem BoxedCode.wf {f : Name} {ps qs : Array (Param .impure)} (h : BoxedCode f ps qs rt σ c)
    : (∀ y, Code.fv c y → y ∈ ps.toList.map (·.fvarId) ∨ σ y ≠ none) ∧ (∀ y, ¬ Code.jfv c y)
      ∧ Code.CasesWF c := by
  induction h with
  | @unbox σ u _ _ p c hp _ ih =>
    refine ⟨fun y hy => ?_, ih.2.1, trivial, ih.2.2⟩
    rcases hy with rfl | ⟨hne, hy⟩
    · grind
    · grind [CastVars.set]
  | @call σ res _ _ as tail hsize hqs hvar _ htail =>
    refine ⟨fun y hy => ?_, (htail.jfv_casesWF).1, trivial, (htail.jfv_casesWF).2⟩
    rcases hy with hy | ⟨hne, hy⟩
    · obtain ⟨i, hi, he⟩ := Array.getElem_of_mem hy
      have hi₀ : i < ps.size := hsize ▸ hi
      rcases hvar i hi₀ hi (hqs ▸ hi₀) with ⟨h', -⟩ | ⟨u, h', hu, -⟩
      · rw [he] at h'; cases h'; exact .inl (List.mem_map.2 ⟨ps[i], by simp, rfl⟩)
      · rw [he] at h'; cases h'; exact .inr (by simp [hu])
    · exact (hne (htail.fv hy)).elim

theorem IsBoxedVersion.wf {d b : Decl .impure} (h : IsBoxedVersion d b) : Decl.WF b := by
  obtain ⟨c, hv, hc | ⟨i, h₁, _, _, rfl⟩⟩ := h.body
  · have hw := hc.wf
    refine ⟨h.uniqueBinders, ?_, ?_⟩
      <;> simp only [Decl.Closed, Decl.CasesWF, Decl.AllH, Decl.All, hv]
    · exact ⟨fun y hy => (hw.1 y hy).resolve_right (by simp), hw.2.1⟩
    · exact hw.2.2
  · refine ⟨h.uniqueBinders, ?_, ?_⟩
      <;> simp only [Decl.Closed, Decl.CasesWF, Decl.AllH, Decl.All, hv]
    · refine ⟨fun y hy => ?_, fun _ h => h⟩
      rw [Code.fv] at hy
      subst hy
      exact List.mem_map.2 ⟨b.params[i], by simp, rfl⟩
    · exact trivial

/-! ## Modules -/

theorem decls_explicitBoxing_wf
    {env B S R cache} {decls : Array (Decl .impure)} {auxs outs boxeds}
    {decls' : Array (Decl .impure)}
    (hwf : Decls.WF decls) (hs : Shape env B S R cache decls auxs outs boxeds decls')
    (hfresh : NamesFresh decls auxs boxeds) (hbinders : ∀ as ∈ auxs, ∀ d ∈ as, Decl.UniqueBinders d)
    : Decls.WF decls' := by
  obtain ⟨Aux, hrel, hlen, hauxs, -, hbox, hdecls'⟩ := hs
  have houts : outs.map (·.name) = decls.toList.map (·.name) := hrel.map_eq fun _ _ h => h.name_eq
  refine ⟨?_, fun d hd => ?_⟩
  · rw [hdecls', List.map_append]
    have hperm := ((perm_pre hlen).map (·.name)).append_right (boxeds.map (·.name))
    refine hperm.nodup_iff.2 ?_
    have : ((auxs.flatten ++ outs).map (·.name) ++ boxeds.map (·.name)).Perm
        (decls.toList.map (·.name) ++ newNames auxs boxeds) := by
      simp only [newNames, List.map_append, houts]
      exact (List.perm_append_comm.append_right _).trans (List.Perm.of_eq (List.append_assoc _ _ _))
    refine this.nodup_iff.2 (List.nodup_append.2 ⟨hwf.namesNodup, hfresh.nodup, ?_⟩)
    intro a ha b hb he
    subst he
    exact hfresh.notInput a hb ha
  · have hd'' : d ∈ decls'.toList := by simpa using hd
    rw [hdecls'] at hd''
    rcases List.mem_append.1 hd'' with hpre | hb
    · rcases (perm_pre hlen).mem_iff.1 hpre |> List.mem_append.1 with hda | hout
      · obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hda
        obtain ⟨v, t₁, t₂, hc, hbd, -⟩ := hauxs as has d hda
        exact hbd.wf hc (hbinders as has d hda)
      · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout
        exact hr.wf (hwf.decls d₁ (by simpa using hd₁))
    · obtain ⟨d₀, -, hbv⟩ := hbox.exists_of_mem_right hb
      exact hbv.wf

end Lean.Compiler.LCNF.ExplicitBoxingSpec
