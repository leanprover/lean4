module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
Facts about the compiler state invariants of `Semantics/Generic/Invariants.lean`: jumps of code, how
the local context operations affect the join points of the local context, and that `Code.InLCtx`
only depends on the entries of the binders of the code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

variable {l l' : LCtx} {k : Code .impure} {decl : FunDecl .impure}

theorem Code.jumpsTo_jp (decl : FunDecl .impure) (k : Code .impure) (j : FVarId)
    : Code.JumpsTo (.jp decl k) j ↔ Code.JumpsTo decl.value j ∨ Code.JumpsTo k j := by
  cases decl; exact Iff.rfl

theorem Code.jumpsTo_cases (cs : Cases .impure) (j : FVarId)
    : Code.JumpsTo (.cases cs) j ↔ ∃ a ∈ cs.alts, Code.JumpsTo a.getCode j := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.JumpsTo, Alts.jumpsTo_iff, Cases.alts, List.mem_toArray]

theorem Code.jumpsTo_of_mem_alts
    {cs : Cases .impure} {a : Alt .impure} (ha : a ∈ cs.alts)
    {j : FVarId} (h : Code.JumpsTo a.getCode j)
    : Code.JumpsTo (.cases cs) j :=
  (Code.jumpsTo_cases cs j).2 ⟨a, ha, h⟩

theorem Code.noRC_cases (cs : Cases .impure)
    : Code.NoRC (.cases cs) ↔ ∀ a ∈ cs.alts, Code.NoRC a.getCode := by
  simp [Head.NoRC]

theorem Code.noRC_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.NoRC (.jp decl k) ↔ Code.NoRC decl.value ∧ Code.NoRC k := by
  simp [Head.NoRC]

theorem Code.letValuesNoMemory_cases (cs : Cases .impure)
    : Code.LetValuesNoMemory (.cases cs) ↔ ∀ a ∈ cs.alts, Code.LetValuesNoMemory a.getCode := by
  simp [Head.LetValuesNoMemory]

theorem Code.letValuesNoMemory_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.LetValuesNoMemory (.jp decl k)
      ↔ Code.LetValuesNoMemory decl.value ∧ Code.LetValuesNoMemory k := by
  simp [Head.LetValuesNoMemory]

@[simp]
theorem LCtx.funDecls_addLetDecl (lctx : LCtx) (d : LetDecl .impure)
    : (lctx.addLetDecl d).funDecls .impure = lctx.funDecls .impure :=
  rfl

@[simp]
theorem LCtx.funDecls_addParam (lctx : LCtx) (p : Param .impure)
    : (lctx.addParam p).funDecls .impure = lctx.funDecls .impure :=
  rfl

@[simp]
theorem LCtx.funDecls_addFunDecl (lctx : LCtx) (d : FunDecl .impure)
    : (lctx.addFunDecl d).funDecls .impure = (lctx.funDecls .impure).insert d.fvarId d :=
  rfl

@[simp]
theorem LCtx.letDecls_addLetDecl (l : LCtx) (d : LetDecl .impure)
    : (l.addLetDecl d).letDecls .impure = (l.letDecls .impure).insert d.fvarId d :=
  rfl
@[simp]
theorem LCtx.params_addLetDecl (l : LCtx) (d : LetDecl .impure)
    : (l.addLetDecl d).params .impure = l.params .impure :=
  rfl
@[simp]
theorem LCtx.letDecls_addFunDecl (l : LCtx) (d : FunDecl .impure)
    : (l.addFunDecl d).letDecls .impure = l.letDecls .impure :=
  rfl
@[simp]
theorem LCtx.params_addFunDecl (l : LCtx) (d : FunDecl .impure)
    : (l.addFunDecl d).params .impure = l.params .impure :=
  rfl
@[simp]
theorem LCtx.letDecls_addParam (l : LCtx) (p : Param .impure)
    : (l.addParam p).letDecls .impure = l.letDecls .impure :=
  rfl
@[simp]
theorem LCtx.params_addParam (l : LCtx) (p : Param .impure)
    : (l.addParam p).params .impure = (l.params .impure).insert p.fvarId p :=
  rfl
@[simp]
theorem LCtx.letDecls_eraseLetDecl (l : LCtx) (d : LetDecl .impure)
    : (l.eraseLetDecl d).letDecls .impure = (l.letDecls .impure).erase d.fvarId :=
  rfl
@[simp]
theorem LCtx.params_eraseLetDecl (l : LCtx) (d : LetDecl .impure)
    : (l.eraseLetDecl d).params .impure = l.params .impure :=
  rfl
@[simp]
theorem LCtx.funDecls_eraseLetDecl (l : LCtx) (d : LetDecl .impure)
    : (l.eraseLetDecl d).funDecls .impure = l.funDecls .impure :=
  rfl
@[simp]
theorem LCtx.eraseParams_empty (l : LCtx) : l.eraseParams (pu := .impure) #[] = l := rfl

theorem LCtx.TypesClosed.addLetDecl
    {l : LCtx} (h : LCtx.TypesClosed l) {d : LetDecl .impure} (hd : d.type.hasFVar = false)
    : LCtx.TypesClosed (l.addLetDecl d) := by
  refine ⟨fun x d' h' => ?_, by simpa using h.2.1, by simpa using h.2.2⟩
  simp only [LCtx.letDecls_addLetDecl, Std.HashMap.getElem?_insert, beq_iff_eq] at h'
  split at h'
  · cases h'; exact hd
  · exact h.1 x d' h'

theorem LCtx.TypesClosed.eraseLetDecl {l : LCtx} (h : LCtx.TypesClosed l) (d : LetDecl .impure)
    : LCtx.TypesClosed (l.eraseLetDecl d) := by
  refine ⟨fun x d' h' => ?_, by simpa using h.2.1, by simpa using h.2.2⟩
  simp only [LCtx.letDecls_eraseLetDecl, Std.HashMap.getElem?_erase, beq_iff_eq] at h'
  split at h'
  · cases h'
  · exact h.1 x d' h'

theorem LCtx.TypesClosed.addParam
    {l : LCtx} (h : LCtx.TypesClosed l) {p : Param .impure} (hp : p.type.hasFVar = false)
    : LCtx.TypesClosed (l.addParam p) := by
  refine ⟨by simpa using h.1, fun x p' h' => ?_, h.2.2⟩
  simp only [LCtx.params_addParam, Std.HashMap.getElem?_insert, beq_iff_eq] at h'
  split at h'
  · cases h'; exact hp
  · exact h.2.1 x p' h'

theorem LCtx.TypesClosed.addFunDecl
    {l : LCtx} (h : LCtx.TypesClosed l)
    {d : FunDecl .impure} (hd : ∀ p ∈ d.params.toList, p.type.hasFVar = false)
    : LCtx.TypesClosed (l.addFunDecl d) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, fun x d' h' => ?_⟩
  simp only [LCtx.funDecls_addFunDecl, Std.HashMap.getElem?_insert, beq_iff_eq] at h'
  split at h'
  · cases h'; exact hd
  · exact h.2.2 x d' h'

theorem LCtx.funDecls_addFunDecl_self {l : LCtx} {d : FunDecl .impure}
    : ((l.addFunDecl d).funDecls .impure)[d.fvarId]? = some d := by
  simp [LCtx.funDecls_addFunDecl]

/-! ## Code recorded in a local context -/

theorem Code.inLCtx_let {decl : LetDecl .impure}
    : Code.InLCtx l (.let decl k)
      ↔ (l.letDecls .impure)[decl.fvarId]? = some decl ∧ Code.InLCtx l k :=
  Iff.rfl

theorem Code.inLCtx_jp
    : Code.InLCtx l (.jp decl k)
      ↔ (l.funDecls .impure)[decl.fvarId]? = some decl
        ∧ (∀ p ∈ decl.params.toList,
          (l.params .impure)[p.fvarId]? = some p ∧ (l.letDecls .impure)[p.fvarId]? = none)
        ∧ Code.InLCtx l decl.value ∧ Code.InLCtx l k :=
  (Code.all_jp ..).trans and_assoc

theorem Code.InLCtx.jpDecl (h : Code.InLCtx l (.jp decl k))
    : (l.funDecls .impure)[decl.fvarId]? = some decl :=
  (Code.inLCtx_jp.1 h).1

theorem Code.InLCtx.jpParam (h : Code.InLCtx l (.jp decl k))
    : ∀ p ∈ decl.params.toList,
      (l.params .impure)[p.fvarId]? = some p ∧ (l.letDecls .impure)[p.fvarId]? = none :=
  (Code.inLCtx_jp.1 h).2.1

theorem Code.InLCtx.jpBody (h : Code.InLCtx l (.jp decl k)) : Code.InLCtx l decl.value :=
  (Code.inLCtx_jp.1 h).2.2.1

theorem Code.InLCtx.jpCont (h : Code.InLCtx l (.jp decl k)) : Code.InLCtx l k :=
  (Code.inLCtx_jp.1 h).2.2.2

theorem Code.inLCtx_cases (cs : Cases .impure)
    : Code.InLCtx l (.cases cs) ↔ Alts.InLCtx l cs.alts.toList := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

mutual

/-- A jump of code recorded in `l` targets a free join point of the code or a join point of `l`. -/
theorem Code.InLCtx.jumpsTo {j : FVarId}
    : ∀ {c : Code .impure},
      Code.InLCtx l c → Code.JumpsTo c j → Code.jfv c j ∨ j ∈ l.funDecls .impure
  | .let _ k, h, hj
  | .oset _ _ _ k _, h, hj
  | .uset _ _ _ k _, h, hj
  | .sset _ _ _ _ _ k _, h, hj
  | .setTag _ _ k _, h, hj
  | .inc _ _ _ _ k _, h, hj
  | .dec _ _ _ _ _ k _, h, hj
  | .del _ k _, h, hj
  | .letValues _ _ _ k _, h, hj =>
    Code.InLCtx.jumpsTo (c := k) h.2 hj
  | .jp ⟨i, _, _, _, b⟩ k, h, hj => by
    simp only [Code.JumpsTo, Code.jfv] at hj ⊢
    rcases hj with hj | hj
    · exact (Code.InLCtx.jumpsTo (Code.InLCtx.jpBody h) hj).imp_left .inl
    · rcases Code.InLCtx.jumpsTo (Code.InLCtx.jpCont h) hj with h' | h'
      · by_cases he : j = i
        · subst he
          have hd := Code.InLCtx.jpDecl h
          exact .inr (Std.HashMap.mem_iff_isSome_getElem?.2 (by
            exact (congrArg Option.isSome hd).trans rfl))
        · exact .inl (.inr ⟨he, h'⟩)
      · exact .inr h'
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h, hj =>
    Alts.InLCtx.jumpsTo (alts := alts) h.2 hj
  | .jmp _ _, _, hj =>
    .inl hj
  | .return .., _, hj
  | .returnValues .., _, hj
  | .unreach .., _, hj
  | .fun .., _, hj =>
    hj.elim

theorem Alts.InLCtx.jumpsTo {j : FVarId}
    : ∀ {alts : List (Alt .impure)},
      Alts.InLCtx l alts → Alts.JumpsTo alts j → Alts.jfv alts j ∨ j ∈ l.funDecls .impure
  | [], _, hj => hj.elim
  | .ctorAlt _ k _ :: alts, h, hj
  | .default k :: alts, h, hj => by
    simp only [Alts.JumpsTo, Alts.jfv] at hj ⊢
    rcases hj with hj | hj
    · exact (Code.InLCtx.jumpsTo h.1 hj).imp_left .inl
    · exact (Alts.InLCtx.jumpsTo h.2 hj).imp_left .inr
  | .alt _ _ _ h' :: _, _, _ => nomatch h'

end

theorem Decl.inLCtx_code {d : Decl .impure} {c : Code .impure} (hv : d.value = .code c)
    : Decl.InLCtx l d
      ↔ (∀ p ∈ d.params.toList,
          (l.params .impure)[p.fvarId]? = some p ∧ (l.letDecls .impure)[p.fvarId]? = none)
        ∧ Code.InLCtx l c :=
  and_congr_right fun _ => Decl.all_of_code hv

/-! ## Local contexts that agree on the binders of code -/

/-- `Code.HeadInLCtx` only depends on the entries of the binders of the first instruction. -/
theorem Code.HeadInLCtx.congr
    (c : Code .impure)
    (hb : ∀ x ∈ Code.binders c,
      (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?
        ∧ (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?
        ∧ (l'.params .impure)[x]? = (l.params .impure)[x]?)
    (h : Code.HeadInLCtx l c)
    : Code.HeadInLCtx l' c := by
  cases c with
  | «let» decl k => exact (hb _ (by simp [Code.binders])).1.trans h
  | letValues ps _ _ k _ =>
    intro p hp
    have hp' := hb p.fvarId (by simp [Code.binders, List.mem_map_of_mem hp])
    exact ⟨hp'.2.2.trans (h p hp).1, hp'.1.trans (h p hp).2⟩
  | jp decl k =>
    refine ⟨(hb _ (by simp [Code.binders_jp])).2.1.trans h.1, fun p hp => ?_⟩
    have hp' := hb p.fvarId (by simp [Code.binders_jp, List.mem_map_of_mem hp])
    exact ⟨hp'.2.2.trans (h.2 p hp).1, hp'.1.trans (h.2 p hp).2⟩
  | _ => exact trivial

/-- `Code.InLCtx` only depends on the entries of the binders of the code. -/
theorem Code.InLCtx.congr
    (c : Code .impure)
    (hb : ∀ x ∈ Code.binders c,
      (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?
        ∧ (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?
        ∧ (l'.params .impure)[x]? = (l.params .impure)[x]?)
    : Code.InLCtx l c → Code.InLCtx l' c :=
  Code.All.mono_binders hb Code.HeadInLCtx.congr

theorem Alts.InLCtx.congr
    (alts : List (Alt .impure))
    (hb : ∀ x ∈ Alts.binders alts,
      (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?
        ∧ (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?
        ∧ (l'.params .impure)[x]? = (l.params .impure)[x]?)
    : Alts.InLCtx l alts → Alts.InLCtx l' alts :=
  Alts.All.mono_binders hb Code.HeadInLCtx.congr

/-- `Decl.InLCtx` only depends on the entries of the variables of the declaration. -/
theorem Decl.InLCtx.congr
    {d : Decl .impure} (h : Decl.InLCtx l d)
    (hd : ∀ x ∈ Decl.vars d,
      (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?
        ∧ (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?
        ∧ (l'.params .impure)[x]? = (l.params .impure)[x]?)
    : Decl.InLCtx l' d := by
  obtain ⟨hp, hc⟩ := h
  refine ⟨fun p hq => ?_, ?_⟩
  · have hx :=
      hd p.fvarId (by
        simp only [Decl.vars, Decl.paramIds, List.mem_append, List.mem_map]
        exact Or.inl ⟨p, hq, rfl⟩)
    rw [hx.2.2, hx.1]
    exact hp p hq
  · exact Decl.all_iff.2 fun c hv =>
      Code.InLCtx.congr c (fun x hx => hd x (by simp [Decl.vars, hv, hx])) (hc.code hv)

end Lean.Compiler.LCNF.Sem
