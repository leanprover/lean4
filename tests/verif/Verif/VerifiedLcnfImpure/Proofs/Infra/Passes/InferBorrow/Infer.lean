module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Vars
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.StateT
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CollectUsed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerState
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ForM
import all Lean.Compiler.LCNF.Basic
import all Lean.Util.Trace
import all Lean.Data.Options
import all Lean.Exception
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.PhaseExt
import all Lean.Compiler.LCNF.MonadScope

/-! The analysis `infer` of `inferBorrow`. -/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-! ## Running `InferM` programs -/

variable {α : Type} {x : InferM α} {P : IAssn} {Q : α → IAssn} {E epost : Exception → Prop}

abbrev IAssn := Ctx → State → CompilerM.Context → CompilerM.State → Prop

theorem InferM.wp_apply
    (x : InferM α) (post : α → IAssn) (epost : Exception → Prop) (ctx : Ctx) (st : State)
    (c : CompilerM.Context) (s : CompilerM.State)
    : wp x post epost ctx st c s
      ↔ match x ctx st c s with
        | .ok ((a, st'), s') => post a ctx st' c s'
        | .error e => epost e := by
  rw [ReaderT.wp_apply_eq, StateTCompilerM.wp_apply]
  simp only [ReaderT.run]
  rcases x ctx st c s with e | ⟨⟨a, st'⟩, s'⟩ <;> exact Iff.rfl

theorem InferM.triple_iff
    : ⦃P⦄ x ⦃Q; E⦄
      ↔ ∀ ctx st c s,
        P ctx st c s
          → match x ctx st c s with
            | .ok ((a, st'), s') => Q a ctx st' c s'
            | .error e => E e := by
  rw [Triple.iff]
  exact forall_congr' fun ctx =>
    forall_congr' fun st =>
      forall_congr' fun c => forall_congr' fun s => imp_congr_right fun _ => InferM.wp_apply ..

theorem InferM.Triple.of_pre
    {P' : IAssn} (h : ⦃P'⦄ x ⦃Q; E⦄) (hp : ∀ ctx st c s, P ctx st c s → P' ctx st c s)
    : ⦃P⦄ x ⦃Q; E⦄ :=
  ⟨fun ctx st c s h' => h.le_wp ctx st c s (hp ctx st c s h')⟩

theorem InferM.Triple.mono_post
    {Q' : α → IAssn} (h : ⦃P⦄ x ⦃Q; E⦄) (hQ : ∀ a ctx st c s, Q a ctx st c s → Q' a ctx st c s)
    : ⦃P⦄ x ⦃Q'; E⦄ := by
  grind [InferM.triple_iff]

@[spec]
theorem isTracingEnabledFor_infer_spec (cls : Name) {post : Bool → IAssn}
    : ⦃post false⦄ (isTracingEnabledFor cls : InferM Bool) ⦃post; epost⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s h
  have : (isTracingEnabledFor cls : InferM Bool) ctx st c s = .ok ((false, st), s) := rfl
  rw [this]
  exact h

@[spec]
theorem panic_infer_spec [Inhabited α] (m d : String) (l c : Nat) (msg : String) {post : α → IAssn}
    : ⦃fun _ _ _ _ => False⦄ (panicWithPosWithDecl m d l c msg : InferM α) ⦃post; epost⦄ :=
  ⟨fun _ _ _ _ h => h.elim⟩

@[spec]
theorem throwError_infer_spec (msg : MessageData) {post : α → IAssn}
    : ⦃fun _ _ _ _ => ∀ e, epost e⦄ (throwError msg : InferM α) ⦃post; epost⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s h
  exact h _

theorem InferM.Triple.seq_unit {x : InferM PUnit} {I : IAssn} (h : ⦃I⦄ x ⦃fun _ => I; epost⦄)
    : ⦃I⦄ (do x; pure ()) ⦃fun _ => I; epost⦄ := by
  vcgen

/-! ## The invariant -/

section

variable (decls : Array (Decl .impure))

/-- `x` is the variable of a parameter or join point parameter of `decls` annotated as borrowed. -/
def BorrowAnnotated (x : FVarId) : Prop :=
  ∃ decl ∈ decls, ∃ c,
    decl.value = .code c
      ∧ ∃ p ∈ decl.params.toList ++ Code.jpParams c, p.borrow = true ∧ p.fvarId = x

/--
The parameter map: every entry is a parameter array of `Src` with changed borrow annotations,
and every key of `Src` has an entry.
-/
def PMInv (M : Std.HashMap ParamMap.Key (Array (Param .impure))) : Prop :=
  (∀ k ps, M[k]? = some ps → ∃ qs, (k, qs) ∈ Src decls ∧ Params.BorrowEq qs ps)
    ∧ (∀ k qs, (k, qs) ∈ Src decls → k ∈ M)

/--
The invariant of the analysis: the parameter map satisfies `PMInv`, and only annotated
variables are recorded as annotated borrows.
-/
def Inv (st : State) : Prop :=
  PMInv decls st.paramMap.map
    ∧ ∀ x, st.paramMap.annotatedBorrows.contains x = true → BorrowAnnotated decls x

variable {decls}

/-! ## Operations -/

@[spec]
theorem isOwned_spec (x : FVarId) {post : Bool → IAssn}
    : ⦃fun ctx st c s => post (st.owned.contains x) ctx st c s⦄ infer.isOwned x ⦃post; epost⦄ := by
  vcgen [infer.isOwned] with finish

theorem getParamInfo_spec (k : ParamMap.Key) {post : Array (Param .impure) → IAssn}
    : ⦃fun ctx st c s =>
      match st.paramMap.map[k]? with
      | some ps => post ps ctx st c s
      | none =>
        ∃ fn,
          k = .decl fn ∧ match s.impureSigs[fn]? with
            | some sig => post sig.params ctx st c s
            | none => ∀ e, epost e⦄
      infer.getParamInfo k
      ⦃post; epost⦄ := by
  unfold infer.getParamInfo
  vcgen with finish

/-- The borrow annotation of `p` after `updateParamMap` with the owned variables `O`. -/
def updBorrow (O : FVarIdHashSet) (p : Param .impure) : Param .impure :=
  if !p.borrow then
    p
  else if O.contains p.fvarId then {
    p with
    borrow := false
  }
  else
    p

/-- `updateParamMap` with the owned variables `O` changes an annotation of `ps`. -/
def Flips (O : FVarIdHashSet) (ps : Array (Param .impure)) : Prop :=
  ∃ p ∈ ps, p.borrow = true ∧ O.contains p.fvarId = true

theorem borrowEq_map_updBorrow (O : FVarIdHashSet) (ps : Array (Param .impure))
    : Params.BorrowEq ps (ps.map (updBorrow O)) := by
  rcases ps with ⟨l⟩
  simp only [Params.BorrowEq, List.map_toArray]
  induction l with
  | nil => trivial
  | cons p l ih =>
    refine ⟨?_, ih⟩
    unfold updBorrow Param.BorrowEq
    split
    · cases p; simp_all
    · split <;> (cases p; simp_all)

theorem PMInv.insert
    {M : Std.HashMap ParamMap.Key (Array (Param .impure))} (h : PMInv decls M)
    {k : ParamMap.Key} {ps ps' : Array (Param .impure)}
    (hk : M[k]? = some ps) (hps : Params.BorrowEq ps ps')
    : PMInv decls (M.insert k ps') := by
  refine ⟨fun k' qs' hk' => ?_, fun k' qs hq => ?_⟩
  · rw [Std.HashMap.getElem?_insert] at hk'
    by_cases he : k = k'
    · subst he
      simp only [BEq.rfl, ite_true, Option.some.injEq] at hk'
      subst hk'
      obtain ⟨qs, hq, hb⟩ := h.1 k ps hk
      exact ⟨qs, hq, hb.trans hps⟩
    · simp only [beq_false_of_ne he] at hk'
      exact h.1 k' qs' (by simpa using hk')
  · rw [Std.HashMap.mem_insert]
    exact Or.inr (h.2 k' qs hq)

theorem getElem?_erase_insert
    (M : Std.HashMap ParamMap.Key (Array (Param .impure))) (k k' : ParamMap.Key)
    (v : Array (Param .impure))
    : ((M.erase k).insert k v)[k']? = (M.insert k v)[k']? := by
  grind

theorem PMInv.congr
    {M M' : Std.HashMap ParamMap.Key (Array (Param .impure))}
    (h : ∀ k : ParamMap.Key, M'[k]? = M[k]?) (hM : PMInv decls M)
    : PMInv decls M' := by
  refine ⟨fun k ps hk => hM.1 k ps (by rw [← h]; exact hk), fun k qs hq => ?_⟩
  rw [Std.HashMap.mem_iff_isSome_getElem?, h, ← Std.HashMap.mem_iff_isSome_getElem?]
  exact hM.2 k qs hq

/--
`getParamInfo k` returns the entry of `k` in the parameter map, or the signature of the
declaration `k` if there is no entry.
-/
def ParamInfo (st : State) (s : CompilerM.State) (k : ParamMap.Key) (ps : Array (Param .impure))
    : Prop :=
  st.paramMap.map[k]? = some ps
    ∨ (st.paramMap.map[k]? = none
      ∧ ∃ fn sig, k = .decl fn ∧ s.impureSigs[fn]? = some sig ∧ ps = sig.params)

@[spec]
theorem getParamInfo_spec' (k : ParamMap.Key) {post : Array (Param .impure) → IAssn}
    : ⦃fun ctx st c s =>
      (∀ ps, ParamInfo st s k ps → post ps ctx st c s)
        ∧ (st.paramMap.map[k]? = none
          → ∃ fn, k = .decl fn ∧ (s.impureSigs[fn]? = none → ∀ e, epost e))⦄
      infer.getParamInfo k
      ⦃post; epost⦄ := by
  refine InferM.Triple.of_pre (getParamInfo_spec k) fun ctx st c s ⟨h1, h2⟩ => ?_
  split
  · exact h1 _ (Or.inl ‹_›)
  · obtain ⟨fn, rfl, h⟩ := h2 ‹_›
    refine ⟨fn, rfl, ?_⟩
    split
    · exact h1 _ (Or.inr ⟨‹_›, fn, _, rfl, ‹_›, rfl⟩)
    · exact h ‹_›

/-- The step of `updateParamMap` for one parameter. -/
def updFn (p : Param .impure) : InferM (Param .impure) := do
  if !p.borrow then
    return p
  else if ← infer.isOwned p.fvarId then
    modify fun (s : State) => { s with modified := true }
    return { p with borrow := false }
  else
    return p

theorem updateParamMap_eq (k : ParamMap.Key)
    : infer.updateParamMap k
      = (do
          if let some ps := (← get).paramMap.map[k]? then
            modify fun (s : State) => { s with paramMap := s.paramMap.erase k }
            let ps ← ps.mapM updFn
            modify fun (s : State) => { s with paramMap := s.paramMap.insert k ps }
        : InferM Unit) :=
  rfl

theorem array_mapM_acc
    {α β : Type} (xs : Array α) (f : α → InferM β) (g : α → β) (I : List α → IAssn)
    (hf : ∀ pref x suff,
      xs.toList = pref ++ x :: suff
        → ⦃I pref⦄ f x ⦃fun r ctx st c s => r = g x ∧ I (pref ++ [x]) ctx st c s; epost⦄)
    : ⦃I []⦄ xs.mapM f ⦃fun r ctx st c s => r = xs.map g ∧ I xs.toList ctx st c s; epost⦄ := by
  rw [Array.mapM_eq_foldlM]
  vcgen invariants
    · fun pref _ (acc : Array β) ctx st c s => acc = (pref.map g).toArray ∧ I pref ctx st c s
  case vc1 => rfl
  case vc2 => rcases xs with ⟨xs⟩; simp
  case vc3 => exact ‹I _ _ _ _ _›
  all_goals first | assumption | (simp_all; done)

theorem updFn_mapM_fix (ps : Array (Param .impure)) {post : Array (Param .impure) → IAssn}
    : ⦃fun ctx st c s =>
      ∀ b : Bool,
        (b = true ↔ st.modified = true ∨ Flips st.owned ps)
          → post (ps.map (updBorrow st.owned)) ctx { st with modified := b } c s⦄
      ps.mapM updFn
      ⦃post; epost⦄ := by
  rw [InferM.triple_iff]
  intro ctx st c s hpre
  let I : List (Param .impure) → IAssn := fun pref ctx' st' c' s' =>
    ctx' = ctx ∧ c' = c ∧ s' = s ∧ st'.owned = st.owned ∧ st'.paramMap = st.paramMap
      ∧ st'.overriddenAnnotations = st.overriddenAnnotations
      ∧ (st'.modified = true
        ↔ st.modified = true ∨ ∃ p ∈ pref, p.borrow = true ∧ st.owned.contains p.fvarId = true)
  have hm :=
    array_mapM_acc ps updFn (updBorrow st.owned) I (epost := epost) fun pref p suff _ => by
      vcgen [updFn]
      all_goals obtain ⟨rfl, rfl, rfl, ho, hpm, hov, h⟩ := ‹I _ _ _ _ _›
      all_goals simp_all [I, updBorrow]
  have := InferM.triple_iff.1 hm ctx st c s ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
  split at this
  · rename_i r st' s' heq
    obtain ⟨rfl, -, -, rfl, ho, hpm, hov, h⟩ := this
    have : st' = { st with modified := st'.modified } := by cases st'; simp_all
    rw [this]
    exact hpre _ (by rw [h]; simp [Flips])
  · exact this

/--
The requirements of `collectCode` on a subterm `code` of the body `c` of the current
declaration.
-/
def CodeOk (c code : Code .impure) : Prop :=
  Code.NoRC code ∧ ∀ j, Code.JumpsTo code j → ∃ qs, (j, qs) ∈ Code.jps c

mutual

theorem Code.jumpsTo_jps
    : ∀ (c : Code .impure) (j : FVarId),
      Code.JumpsTo c j → Code.jfv c j ∨ ∃ qs, (j, qs) ∈ Code.jps c
  | .let _ k, j, h
  | .letValues _ _ _ k _, j, h
  | .oset _ _ _ k _, j, h
  | .uset _ _ _ k _, j, h
  | .sset _ _ _ _ _ k _, j, h
  | .setTag _ _ k _, j, h
  | .inc _ _ _ _ k _, j, h
  | .dec _ _ _ _ _ k _, j, h
  | .del _ k _, j, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.jps] at h ⊢; exact Code.jumpsTo_jps k j h
  | .jp ⟨j', _, ps, _, b⟩ k, j, h => by
    have ihb := Code.jumpsTo_jps b j
    have ihk := Code.jumpsTo_jps k j
    simp only [Code.JumpsTo, Code.jfv, Code.jps, List.mem_cons, List.mem_append, Prod.mk.injEq]
      at h ⊢
    rcases h with h | h
    · rcases ihb h with h | ⟨qs, hq⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨qs, Or.inr (Or.inl hq)⟩
    · grind
  | .cases ⟨_, _, _, ⟨alts⟩⟩, j, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.jps] at h ⊢; exact Alts.jumpsTo_jps alts j h
  | .jmp j' _, j, h => by
    simp only [Code.JumpsTo, Code.jfv] at h ⊢; exact Or.inl h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.JumpsTo] at h

theorem Alts.jumpsTo_jps
    : ∀ (alts : List (Alt .impure)) (j : FVarId),
      Alts.JumpsTo alts j → Alts.jfv alts j ∨ ∃ qs, (j, qs) ∈ Alts.jps alts
  | [], _, h => by simp [Alts.JumpsTo] at h
  | .ctorAlt _ k _ :: alts, j, h
  | .default k :: alts, j, h
  | .alt _ _ k _ :: alts, j, h => by
    have ihk := Code.jumpsTo_jps k j
    have iha := Alts.jumpsTo_jps alts j
    simp only [Alts.JumpsTo, Alts.jfv, Alts.jps, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases ihk h with h | ⟨qs, hq⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨qs, Or.inl hq⟩
    · rcases iha h with h | ⟨qs, hq⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨qs, Or.inr hq⟩

end

/-- The body of a well-formed declaration satisfies the requirements of `collectCode`. -/
theorem codeOk_top
    {d : Decl .impure} (hwf : Decl.WF d) (hrc : Decl.NoRC d)
    {c : Code .impure} (hc : d.value = .code c)
    : CodeOk c c := by
  refine ⟨hrc.code hc, fun j h => ?_⟩
  have hcl := hwf.closed
  unfold Decl.Closed at hcl
  rw [hc] at hcl
  rcases Code.jumpsTo_jps c j h with h | h
  · exact (hcl.2 j h).elim
  · exact h

end

end Lean.Compiler.LCNF.InferBorrowSpec
