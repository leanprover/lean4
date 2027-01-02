module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Nodup
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
Structural lemmas about the syntactic notions of `Semantics/Generic/Invariants.lean`: free
variables, binders, `Code.CasesWF`, and `Code.Hygienic` of subterms.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-! ## Sub-multisets of binders -/

/-- Every element occurs in `l₁` at most as often as in `l₂`. -/
def SubMultiset (l₁ l₂ : List FVarId) : Prop := ∀ x, l₁.count x ≤ l₂.count x

namespace SubMultiset

theorem refl (l : List FVarId) : SubMultiset l l := fun _ => Nat.le_refl _

theorem trans {l₁ l₂ l₃ : List FVarId} (h₁ : SubMultiset l₁ l₂) (h₂ : SubMultiset l₂ l₃)
    : SubMultiset l₁ l₃ := fun x =>
  Nat.le_trans (h₁ x) (h₂ x)

theorem of_sublist {l₁ l₂ : List FVarId} (h : l₁.Sublist l₂) : SubMultiset l₁ l₂ := fun x =>
  h.count_le x

theorem of_perm {l₁ l₂ : List FVarId} (h : l₁.Perm l₂) : SubMultiset l₁ l₂ := fun x =>
  Nat.le_of_eq (h.count_eq x)

theorem append {l₁ l₂ l₃ l₄ : List FVarId} (h₁ : SubMultiset l₁ l₂) (h₂ : SubMultiset l₃ l₄)
    : SubMultiset (l₁ ++ l₃) (l₂ ++ l₄) := by
  intro x; simp only [List.count_append]; exact Nat.add_le_add (h₁ x) (h₂ x)

theorem cons {l₁ l₂ : List FVarId} (h : SubMultiset l₁ l₂) (a : FVarId)
    : SubMultiset (a :: l₁) (a :: l₂) := by
  intro x; simp only [List.count_cons]; exact Nat.add_le_add_right (h x) _

theorem nil (l : List FVarId) : SubMultiset [] l := fun _ => by simp

theorem subset {l₁ l₂ : List FVarId} (h : SubMultiset l₁ l₂) {x : FVarId} (hx : x ∈ l₁) : x ∈ l₂ :=
  List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hx) (h x))

theorem nodup {l₁ l₂ : List FVarId} (h : SubMultiset l₁ l₂) (hn : l₂.Nodup) : l₁.Nodup := by
  rw [List.nodup_iff_count_eq_ite]
  intro x
  have h₂ := hn.count (a := x)
  have hx := h x
  split
  · grind
  · next hm => exact List.count_eq_zero.2 hm

end SubMultiset

/-! ## Alternatives -/

theorem Alts.fv_iff (alts : List (Alt .impure)) (x : FVarId)
    : Alts.fv alts x ↔ ∃ a ∈ alts, Code.fv a.getCode x := by
  induction alts with
  | nil => simp [Alts.fv]
  | cons a alts ih => cases a <;> simp [Alts.fv, Alt.getCode, ih]

theorem Alts.jfv_iff (alts : List (Alt .impure)) (x : FVarId)
    : Alts.jfv alts x ↔ ∃ a ∈ alts, Code.jfv a.getCode x := by
  induction alts with
  | nil => simp [Alts.jfv]
  | cons a alts ih => cases a <;> simp [Alts.jfv, Alt.getCode, ih]

@[simp]
theorem Alts.binders_nil : Alts.binders [] = [] := rfl

@[simp]
theorem Alts.binders_cons (a : Alt .impure) (alts : List (Alt .impure))
    : Alts.binders (a :: alts) = Code.binders a.getCode ++ Alts.binders alts := by
  cases a <;> rfl

@[simp]
theorem Alts.binders_append (as bs : List (Alt .impure))
    : Alts.binders (as ++ bs) = Alts.binders as ++ Alts.binders bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem Alts.binders_sublist_of_mem {alts : List (Alt .impure)} {a : Alt .impure} (h : a ∈ alts)
    : (Code.binders a.getCode).Sublist (Alts.binders alts) := by
  induction alts with
  | nil => simp at h
  | cons b alts ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · simpa using (ih h).trans (List.sublist_append_right _ _)

theorem Alts.binders_sublist_of_sublist {as bs : List (Alt .impure)} (h : as.Sublist bs)
    : (Alts.binders as).Sublist (Alts.binders bs) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => simpa using ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => simpa using ih.append_left (Code.binders a.getCode)

theorem Alts.binders_perm {as bs : List (Alt .impure)} (h : as.Perm bs)
    : (Alts.binders as).Perm (Alts.binders bs) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => simpa using ih.append_left _
  | swap a b l => simpa using List.perm_append_comm_assoc _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## Pointwise related alternatives -/

section
variable {R R' : Option CtorInfo → Code .impure → Code .impure → Prop}

theorem AltRel.getCode : {a b : Alt .impure} → AltRel R a b → R (Alt.info? a) a.getCode b.getCode
  | .ctorAlt .., .ctorAlt .., h => h.2
  | .default _, .default _, h => h
  | .ctorAlt .., .default _, h
  | .default _, .ctorAlt .., h =>
    nomatch h
  | .alt _ _ _ h, _, _
  | _, .alt _ _ _ h, _ =>
    nomatch h

theorem AltsRel.imp
    : {l₁ l₂ : List (Alt .impure)} → AltsRel R l₁ l₂ → (∀ o k k', R o k k' → R' o k k')
      → AltsRel R' l₁ l₂
  | [], [], _, _ => trivial
  | .ctorAlt .. :: _, .ctorAlt .. :: _, h, hR => ⟨⟨h.1.1, hR _ _ _ h.1.2⟩, h.2.imp hR⟩
  | .default _ :: _, .default _ :: _, h, hR => ⟨hR _ _ _ h.1, h.2.imp hR⟩
  | .ctorAlt .. :: _, .default _ :: _, h, _
  | .default _ :: _, .ctorAlt .. :: _, h, _ =>
    nomatch h.1
  | .alt _ _ _ h :: _, _, _, _
  | _, .alt _ _ _ h :: _, _, _ =>
    nomatch h
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    nomatch h

theorem AltsRel.exists_altRel_of_mem_left
    : {l₁ l₂ : List (Alt .impure)} → AltsRel R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, AltRel R a b
  | [], [], _, _, ha => by simp at ha
  | a' :: l₁, b' :: l₂, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', List.mem_cons_self, h.1⟩
    · obtain ⟨b, hb, hr⟩ := AltsRel.exists_altRel_of_mem_left h.2 ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    nomatch h

theorem AltsRel.exists_altRel_of_mem_right
    : {l₁ l₂ : List (Alt .impure)} → AltsRel R l₁ l₂ → ∀ {b}, b ∈ l₂ → ∃ a ∈ l₁, AltRel R a b
  | [], [], _, _, hb => by simp at hb
  | a' :: l₁, b' :: l₂, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a', List.mem_cons_self, h.1⟩
    · obtain ⟨a, ha, hr⟩ := AltsRel.exists_altRel_of_mem_right h.2 hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    nomatch h

theorem AltsRel.exists_of_mem_left
    {l₁ l₂ : List (Alt .impure)} (h : AltsRel R l₁ l₂) {a : Alt .impure} (ha : a ∈ l₁)
    : ∃ b ∈ l₂, R (Alt.info? a) a.getCode b.getCode :=
  let ⟨b, hb, hr⟩ := h.exists_altRel_of_mem_left ha; ⟨b, hb, hr.getCode⟩

theorem AltsRel.exists_of_mem_right
    {l₁ l₂ : List (Alt .impure)} (h : AltsRel R l₁ l₂) {b : Alt .impure} (hb : b ∈ l₂)
    : ∃ a ∈ l₁, R (Alt.info? a) a.getCode b.getCode :=
  let ⟨a, ha, hr⟩ := h.exists_altRel_of_mem_right hb; ⟨a, ha, hr.getCode⟩

@[grind →]
theorem AltsRel.exists_of_mem_array
    {as bs : Array (Alt .impure)} (h : AltsRel R as.toList bs.toList)
    {b : Alt .impure} (hb : b ∈ bs)
    : ∃ a ∈ as, R (Alt.info? a) a.getCode b.getCode := by
  obtain ⟨a, ha, hr⟩ := h.exists_of_mem_right (by simpa using hb)
  exact ⟨a, by simpa using ha, hr⟩

theorem AltsRel.ctor_mem_right
    {l₁ l₂ : List (Alt .impure)} (h : AltsRel R l₁ l₂)
    {info : CtorInfo} {k' : Code .impure} {h'} (hb : Alt.ctorAlt info k' h' ∈ l₂)
    : ∃ k h, Alt.ctorAlt info k h ∈ l₁ := by
  obtain ⟨a, ha, hr⟩ := h.exists_altRel_of_mem_right hb
  match a, hr with
  | .ctorAlt _ k h, ⟨rfl, _⟩ => exact ⟨k, h, ha⟩
  | .default _, hr => nomatch hr
  | .alt _ _ _ h, _ => nomatch h

theorem AltsRel.binders (hR : ∀ o k k', R o k k' → SubMultiset (Code.binders k') (Code.binders k))
    : {l₁ l₂ : List (Alt .impure)} → AltsRel R l₁ l₂
      → SubMultiset (Alts.binders l₂) (Alts.binders l₁)
  | [], [], _ => SubMultiset.refl _
  | _ :: _, _ :: _, h => by
    simp only [Alts.binders_cons]
    exact (hR _ _ _ h.1.getCode).append (AltsRel.binders hR h.2)
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

end

/-! ## `cases` -/

theorem Code.jfv_cases (c : Cases .impure) (x : FVarId)
    : Code.jfv (.cases c) x ↔ ∃ a ∈ c.alts, Code.jfv a.getCode x := by
  rcases c with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.jfv, Alts.jfv_iff, Cases.alts, List.mem_toArray]

theorem Code.binders_cases (c : Cases .impure)
    : Code.binders (.cases c) = Alts.binders c.alts.toList := by
  rcases c with ⟨_, _, _, ⟨alts⟩⟩; rfl

theorem Code.casesWF_cases (c : Cases .impure)
    : Code.CasesWF (.cases c)
      ↔ CtorsNodup c.alts.toList ∧ DefaultsAtMostOne c.alts.toList
        ∧ ∀ a ∈ c.alts, Code.CasesWF a.getCode :=
  (Code.all_cases c).trans ((and_congr_left' (Head.casesWF_cases ..)).trans and_assoc)

theorem Code.binders_sublist_of_mem {c : Cases .impure} {a : Alt .impure} (h : a ∈ c.alts)
    : (Code.binders a.getCode).Sublist (Code.binders (.cases c)) := by
  rw [Code.binders_cases]; exact Alts.binders_sublist_of_mem (by simpa using h)

theorem Alts.letValuesNoMemory_of_mem
    {alts : List (Alt .impure)} (h : Alts.LetValuesNoMemory alts) {a : Alt .impure} (ha : a ∈ alts)
    : Code.LetValuesNoMemory a.getCode := by
  induction alts with
  | nil => cases ha
  | cons b alts ih =>
    cases b <;> simp only [Alts.LetValuesNoMemory] at h
    all_goals rcases List.mem_cons.1 ha with rfl | ha'
    all_goals first | exact h.1 | exact ih h.2 ha'

/-! ## Join points -/

mutual

/-- The parameters of the join points of `c`. -/
def Code.jpParams : Code .impure → List (Param .impure)
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.jpParams k
  | .jp ⟨_, _, ps, _, body⟩ k => ps.toList ++ Code.jpParams body ++ Code.jpParams k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.jpParams alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.jpParams : List (Alt .impure) → List (Param .impure)
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.jpParams k ++ Alts.jpParams alts

end

mutual

/-- A condition on all code holds of the join points, with each of their parameters. -/
theorem Code.All.jpParams {P : Code .impure → Prop}
    : ∀ {c : Code .impure},
      Code.All P c → ∀ p ∈ Code.jpParams c, ∃ decl k, p ∈ decl.params.toList ∧ P (.jp decl k)
  | .jp ⟨j, n, ps, t, b⟩ k, h, p, hp => by
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨⟨j, n, ps, t, b⟩, k, hp, h.1⟩
      · exact Code.All.jpParams h.2.1 p hp
    · exact Code.All.jpParams h.2.2 p hp
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, p, hp =>
    Alts.All.jpParams h.2 p hp
  | .let _ k, h, p, hp
  | .oset _ _ _ k _, h, p, hp
  | .uset _ _ _ k _, h, p, hp
  | .sset _ _ _ _ _ k _, h, p, hp
  | .setTag _ _ k _, h, p, hp
  | .inc _ _ _ _ k _, h, p, hp
  | .dec _ _ _ _ _ k _, h, p, hp
  | .del _ k _, h, p, hp
  | .letValues _ _ _ k _, h, p, hp =>
    Code.All.jpParams (c := k) h.2 p hp
  | .jmp .., _, _, hp
  | .return .., _, _, hp
  | .returnValues .., _, _, hp
  | .unreach .., _, _, hp
  | .fun .., _, _, hp => by
    simp [Code.jpParams] at hp

theorem Alts.All.jpParams {P : Code .impure → Prop}
    : ∀ {alts : List (Alt .impure)},
      Alts.All P alts → ∀ p ∈ Alts.jpParams alts, ∃ decl k, p ∈ decl.params.toList ∧ P (.jp decl k)
  | [], _, _, hp => by simp [Alts.jpParams] at hp
  | .ctorAlt _ _ _ :: _, h, p, hp
  | .default _ :: _, h, p, hp
  | .alt _ _ _ _ :: _, h, p, hp =>
    (List.mem_append.1 hp).elim (Code.All.jpParams h.1 p) (Alts.All.jpParams h.2 p)

end

theorem Code.binders_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.binders (.jp decl k)
      = decl.fvarId
        :: (decl.params.toList.map (·.fvarId) ++ Code.binders decl.value ++ Code.binders k) := by
  cases decl; rfl

theorem Code.fv_jp (decl : FunDecl .impure) (k : Code .impure) (x : FVarId)
    : Code.fv (.jp decl k) x
      ↔ (x ∉ decl.params.toList.map (·.fvarId) ∧ Code.fv decl.value x) ∨ Code.fv k x := by
  cases decl; rfl

theorem Code.jfv_jp (decl : FunDecl .impure) (k : Code .impure) (x : FVarId)
    : Code.jfv (.jp decl k) x ↔ Code.jfv decl.value x ∨ (x ≠ decl.fvarId ∧ Code.jfv k x) := by
  cases decl; rfl

theorem Code.casesWF_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.CasesWF (.jp decl k) ↔ Code.CasesWF decl.value ∧ Code.CasesWF k :=
  (Code.all_jp decl k).trans (and_iff_right trivial)

/-! ## Closed types -/

theorem CtorInfo.type_hasFVar (i : CtorInfo) : i.type.hasFVar = false := by
  unfold CtorInfo.type; split <;> exact Expr.hasFVar_const _ _

theorem Code.typesClosed_jp (decl : FunDecl .impure) (k : Code .impure)
    : Code.TypesClosed (.jp decl k)
      ↔ decl.type.hasFVar = false ∧ (∀ p ∈ decl.params.toList, p.type.hasFVar = false)
        ∧ Code.TypesClosed decl.value ∧ Code.TypesClosed k :=
  (Code.all_jp decl k).trans and_assoc

theorem Code.typesClosed_cases (cs : Cases .impure)
    : Code.TypesClosed (.cases cs)
      ↔ cs.resultType.hasFVar = false ∧ ∀ a ∈ cs.alts, Code.TypesClosed a.getCode :=
  Code.all_cases cs

/-! ## Hygiene of subterms -/

theorem Code.Hygienic.sub
    {c k : Code .impure} (h : Code.Hygienic c) (hb : (Code.binders k).Sublist (Code.binders c))
    (hfv : ∀ x, Code.fv k x ∨ Code.jfv k x → Code.fv c x ∨ Code.jfv c x ∨ x ∉ Code.binders k)
    : Code.Hygienic k := by
  refine ⟨h.1.sublist hb, fun x hx hm => ?_⟩
  rcases hfv x hx with hx' | hx' | hx'
  · exact h.2 x (.inl hx') (hb.subset hm)
  · exact h.2 x (.inr hx') (hb.subset hm)
  · exact hx' hm

theorem Code.Hygienic.alt
    {c : Cases .impure} (h : Code.Hygienic (.cases c)) {a : Alt .impure} (ha : a ∈ c.alts)
    : Code.Hygienic a.getCode :=
  h.sub (Code.binders_sublist_of_mem ha) fun x hx => by
    rcases hx with hx | hx
    · exact .inl ((Code.fv_cases _ _).2 (.inr ⟨a, ha, hx⟩))
    · exact .inr (.inl ((Code.jfv_cases _ _).2 ⟨a, ha, hx⟩))

theorem Code.Hygienic.jp_value
    {decl : FunDecl .impure} {k : Code .impure} (h : Code.Hygienic (.jp decl k))
    : Code.Hygienic decl.value := by
  have hn := h.1
  rw [Code.binders_jp, List.nodup_cons, List.nodup_append, List.nodup_append] at hn
  refine h.sub ?_ fun x hx => ?_
  · rw [Code.binders_jp]
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_cons_self _ _)
  · by_cases hp : x ∈ decl.params.toList.map (·.fvarId)
    · exact .inr (.inr fun hm => hn.2.1.2.2 x hp x hm rfl)
    · rcases hx with hx | hx
      · exact .inl ((Code.fv_jp _ _ _).2 (.inl ⟨hp, hx⟩))
      · exact .inr (.inl ((Code.jfv_jp _ _ _).2 (.inl hx)))

theorem Code.Hygienic.jp_cont
    {decl : FunDecl .impure} {k : Code .impure} (h : Code.Hygienic (.jp decl k))
    : Code.Hygienic k := by
  have hn := h.1
  rw [Code.binders_jp, List.nodup_cons] at hn
  refine h.sub ?_ fun x hx => ?_
  · rw [Code.binders_jp]
    exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
  · by_cases he : x = decl.fvarId
    · exact .inr (.inr fun hm => hn.1 (he ▸ List.mem_append_right _ hm))
    · rcases hx with hx | hx
      · exact .inl ((Code.fv_jp _ _ _).2 (.inr hx))
      · exact .inr (.inl ((Code.jfv_jp _ _ _).2 (.inr ⟨he, hx⟩)))

theorem Code.Hygienic.cont
    {c k : Code .impure} (h : Code.Hygienic c) (hb : Code.binders k = Code.binders c)
    (hfv : ∀ x, Code.fv k x → Code.fv c x) (hjfv : ∀ x, Code.jfv k x → Code.jfv c x)
    : Code.Hygienic k :=
  h.sub (hb ▸ .refl _) fun x hx =>
    hx.elim (fun hx => .inl (hfv x hx)) (fun hx => .inr (.inl (hjfv x hx)))

theorem Code.Hygienic.let_cont
    {decl : LetDecl .impure} {k : Code .impure} (h : Code.Hygienic (.let decl k))
    : Code.Hygienic k := by
  have hn := h.1
  simp only [Code.binders, List.nodup_cons] at hn
  refine h.sub (List.sublist_cons_self _ _) fun x hx => ?_
  by_cases he : x = decl.fvarId
  · exact .inr (.inr (he ▸ hn.1))
  · rcases hx with hx | hx
    · exact .inl (.inr ⟨he, hx⟩)
    · exact .inr (.inl hx)

theorem Code.Hygienic.letValues_cont
    {ps : Array (Param .impure)} {f : Name} {as : Array (Arg .impure)} {k : Code .impure} {p}
    (h : Code.Hygienic (.letValues ps f as k p))
    : Code.Hygienic k := by
  have hn := h.1
  simp only [Code.binders, List.nodup_append] at hn
  refine h.sub (List.sublist_append_right _ _) fun x hx => ?_
  by_cases hp : x ∈ ps.toList.map (·.fvarId)
  · exact .inr (.inr fun hm => hn.2.2 x hp x hm rfl)
  · rcases hx with hx | hx
    · exact .inl (.inr ⟨hp, hx⟩)
    · exact .inr (.inl hx)

/-! ## Declarations -/

theorem Decl.WF.hygienic
    {decl : Decl .impure} (h : Decl.WF decl) {c : Code .impure} (hc : decl.value = .code c)
    : Code.Hygienic c := by
  have hu := h.uniqueBinders
  have hcl := h.closed
  simp only [Decl.UniqueBinders, Decl.Closed, hc] at hu hcl
  rw [List.nodup_append] at hu
  refine ⟨hu.2.1, fun x hx hm => ?_⟩
  rcases hx with hx | hx
  · exact hu.2.2 x (hcl.1 x hx) x hm rfl
  · exact hcl.2 x hx

theorem Decl.WF.casesWF'
    {decl : Decl .impure} (h : Decl.WF decl) {c : Code .impure} (hc : decl.value = .code c)
    : Code.CasesWF c :=
  h.casesWF.code hc

/-! ## Conditions on all code that depend on its binders -/

mutual

/-- A condition on the binders of `c` holds of the binders of every code inside of `c`. -/
theorem Code.all_binders {S : FVarId → Prop}
    : ∀ {c : Code .impure},
      (∀ x ∈ Code.binders c, S x) → Code.All (fun s => ∀ x ∈ Code.binders s, S x) c
  | .let _ _, h => ⟨h, Code.all_binders fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  | .letValues _ _ _ _ _, h => ⟨h, Code.all_binders fun x hx => h x (List.mem_append_right _ hx)⟩
  | .oset .., h
  | .uset .., h
  | .sset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h =>
    ⟨h, Code.all_binders h⟩
  | .jp ⟨_, _, _, _, _⟩ _, h => ⟨
    h,
    Code.all_binders fun x hx => h x (by simp [Code.binders, hx]),
    Code.all_binders fun x hx => h x (by simp [Code.binders, hx])
  ⟩
  | .cases ⟨_, _, _, ⟨_⟩⟩, h =>
    ⟨h, Alts.all_binders h⟩
  | .jmp .., h
  | .return _, h
  | .returnValues .., h
  | .unreach _, h
  | .fun .., h =>
    h

theorem Alts.all_binders {S : FVarId → Prop}
    : ∀ {alts : List (Alt .impure)},
      (∀ x ∈ Alts.binders alts, S x) → Alts.All (fun s => ∀ x ∈ Code.binders s, S x) alts
  | [], _ => trivial
  | .ctorAlt .. :: _, h
  | .default _ :: _, h
  | .alt .. :: _, h => ⟨
    Code.all_binders fun x hx => h x (List.mem_append_left _ hx),
    Alts.all_binders fun x hx => h x (List.mem_append_right _ hx)
  ⟩

end

/--
`Code.All` is monotone, where the implication only has to hold for code whose binders satisfy a
condition that the binders of `c` satisfy.
-/
theorem Code.All.mono_binders
    {P Q : Code .impure → Prop} {S : FVarId → Prop} {c : Code .impure}
    (hS : ∀ x ∈ Code.binders c, S x) (h : ∀ s, (∀ x ∈ Code.binders s, S x) → P s → Q s)
    : Code.All P c → Code.All Q c :=
  Code.All.mp ((Code.all_binders hS).mono h)

theorem Alts.All.mono_binders
    {P Q : Code .impure → Prop} {S : FVarId → Prop} {alts : List (Alt .impure)}
    (hS : ∀ x ∈ Alts.binders alts, S x) (h : ∀ s, (∀ x ∈ Code.binders s, S x) → P s → Q s)
    : Alts.All P alts → Alts.All Q alts :=
  Alts.All.mp ((Alts.all_binders hS).mono h)

theorem Cases.alts_updateAlts (cs : Cases .impure) (alts : Array (Alt .impure))
    : (cs.updateAlts alts).alts = alts := by
  cases cs; rfl

theorem Cases.discr_updateAlts (cs : Cases .impure) (alts : Array (Alt .impure))
    : (cs.updateAlts alts).discr = cs.discr := by
  cases cs; rfl

theorem _root_.Lean.Compiler.LCNF.Alt.getCode_updateCode (a : Alt pu) (k : Code pu)
    : (a.updateCode k).getCode = k := by
  cases a <;> rfl

theorem _root_.Lean.Compiler.LCNF.Alt.updateCode_updateCode (a : Alt pu) (k k' : Code pu)
    : (a.updateCode k).updateCode k' = a.updateCode k' := by
  cases a <;> rfl

theorem Code.mem_binders_jp
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {x : FVarId}
    : x ∈ Code.binders (.jp ⟨f, bn, ps, t, b⟩ k)
      ↔ x = f ∨ x ∈ ps.toList.map (·.fvarId) ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k := by
  simp only [Code.binders, List.mem_cons, List.mem_append, or_assoc]

theorem Alts.binders_nodup_mem
    : ∀ {alts : List (Alt .impure)},
      (Alts.binders alts).Nodup → ∀ a ∈ alts, (Code.binders a.getCode).Nodup
  | [], _, _, ha => by cases ha
  | b :: alts, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> simp only [Alts.binders, Alt.getCode] at h ⊢ <;> exact (List.nodup_append.1 h).1
    · cases b <;> simp only [Alts.binders] at h
        <;> exact Alts.binders_nodup_mem (List.nodup_append.1 h).2.1 a ha'

theorem mkBoxedName_inj {f g : Name} (h : mkBoxedName f = mkBoxedName g) : f = g := by
  grind [mkBoxedName]

theorem Alts.exists_of_mem_binders
    : ∀ {l : List (Alt .impure)} {x : FVarId},
      x ∈ Alts.binders l → ∃ a ∈ l, x ∈ Code.binders a.getCode
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [Alts.binders_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hx⟩ := Alts.exists_of_mem_binders h
      exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩

mutual

theorem Code.HasLet.mono {p q : LetValue .impure → Prop} (hpq : ∀ v, p v → q v)
    : ∀ {c : Code .impure}, Code.HasLet p c → Code.HasLet q c
  | .let _ k, h => h.imp (hpq _) (Code.HasLet.mono hpq (c := k))
  | .jp ⟨_, _, _, _, b⟩ k, h =>
    h.imp (Code.HasLet.mono hpq (c := b)) (Code.HasLet.mono hpq (c := k))
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.HasLet.mono hpq (alts := alts) h
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.HasLet.mono hpq (c := k) h
  | .jmp .., h
  | .return .., h
  | .returnValues .., h
  | .unreach .., h
  | .fun .., h =>
    h

theorem Alts.HasLet.mono {p q : LetValue .impure → Prop} (hpq : ∀ v, p v → q v)
    : ∀ {alts : List (Alt .impure)}, Alts.HasLet p alts → Alts.HasLet q alts
  | [], h => h
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h =>
    h.imp (Code.HasLet.mono hpq (c := k)) (Alts.HasLet.mono hpq (alts := alts))

end

end Lean.Compiler.LCNF.Sem
