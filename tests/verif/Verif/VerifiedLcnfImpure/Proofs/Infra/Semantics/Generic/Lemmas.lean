module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Lean.Compiler.LCNF.Semantics.Generic.Alts
import all Lean.Compiler.LCNF.Basic

/-!
Metatheory of the IR-level definitions that both levels use: the selection of a `cases` alternative
(`selectAlt`, `Semantics/Generic/Alts.lean`) and how it behaves on related alternatives
(`AltsRel`), and lemmas about the free variables, the jumps and the arguments of code.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/-! ## Scalar areas -/

@[simp]
theorem ScalarArea.size_empty (size : Nat) : (ScalarArea.empty size).size = size := rfl

@[simp]
theorem ScalarArea.size_write (m : ScalarArea) (off : Nat) (v : ScalarVal)
    : (m.write off v).size = m.size :=
  rfl

/-! ## `cases` -/

variable {tag : Nat} {alts : List (Alt .impure)} {k : Code .impure}

@[simp]
theorem findCtorAlt_nil (tag : Nat) : findCtorAlt tag [] = none := rfl

@[simp]
theorem findDefaultAlt_nil : findDefaultAlt [] = none := rfl

@[simp]
theorem selectAlt_nil (tag : Nat) : selectAlt tag [] = none := rfl

@[simp]
theorem findCtorAlt_ctorAlt_cons
    (tag : Nat) (info : CtorInfo) (k : Code .impure) (h) (alts : List (Alt .impure))
    : findCtorAlt tag (.ctorAlt info k h :: alts)
      = if info.cidx = tag then some k else findCtorAlt tag alts :=
  rfl

@[simp]
theorem findCtorAlt_default_cons (tag : Nat) (k : Code .impure) (alts : List (Alt .impure))
    : findCtorAlt tag (.default k :: alts) = findCtorAlt tag alts :=
  rfl

@[simp]
theorem findDefaultAlt_ctorAlt_cons
    (info : CtorInfo) (k : Code .impure) (h) (alts : List (Alt .impure))
    : findDefaultAlt (.ctorAlt info k h :: alts) = findDefaultAlt alts :=
  rfl

@[simp]
theorem findDefaultAlt_default_cons (k : Code .impure) (alts : List (Alt .impure))
    : findDefaultAlt (.default k :: alts) = some k :=
  rfl

theorem findCtorAlt_append (tag : Nat) (as bs : List (Alt .impure))
    : findCtorAlt tag (as ++ bs) = (findCtorAlt tag as).or (findCtorAlt tag bs) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    cases a with
    | ctorAlt info k => simp only [List.cons_append, findCtorAlt_ctorAlt_cons]; split <;> simp_all
    | default k => simp [ih]
    | alt _ _ _ h => nomatch h

theorem findDefaultAlt_append (as bs : List (Alt .impure))
    : findDefaultAlt (as ++ bs) = (findDefaultAlt as).or (findDefaultAlt bs) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    cases a with
    | ctorAlt info k => simp [ih]
    | default k => simp
    | alt _ _ _ h => nomatch h

theorem findCtorAlt_eq_none_iff
    : findCtorAlt tag alts = none ↔ ∀ info k, Alt.ctorAlt info k ∈ alts → info.cidx ≠ tag := by
  induction alts with
  | nil => simp
  | cons a alts ih =>
    cases a with
    | ctorAlt info k =>
      simp only [findCtorAlt_ctorAlt_cons, List.mem_cons, Alt.ctorAlt.injEq]
      split <;> simp_all <;> grind
    | default k => simp [ih]
    | alt _ _ _ h => nomatch h

theorem findDefaultAlt_eq_none_iff : findDefaultAlt alts = none ↔ ∀ k, Alt.default k ∉ alts := by
  induction alts with
  | nil => simp
  | cons a alts ih =>
    cases a with
    | ctorAlt info k => simp [ih]
    | default k =>
      simp only [findDefaultAlt_default_cons, reduceCtorEq, false_iff]
      exact fun h => h k (by simp)
    | alt _ _ _ h => nomatch h

theorem findCtorAlt_mem (h : findCtorAlt tag alts = some k)
    : ∃ info, Alt.ctorAlt info k ∈ alts ∧ info.cidx = tag := by
  induction alts with
  | nil => simp at h
  | cons a alts ih =>
    cases a with
    | ctorAlt info k' =>
      simp only [findCtorAlt_ctorAlt_cons] at h
      split at h
      · cases h; exact ⟨info, by simp, by assumption⟩
      · obtain ⟨i, hi, he⟩ := ih h; exact ⟨i, by simp [hi], he⟩
    | default k' => obtain ⟨i, hi, he⟩ := ih h; exact ⟨i, by simp [hi], he⟩
    | alt _ _ _ h => nomatch h

theorem findDefaultAlt_mem (h : findDefaultAlt alts = some k) : Alt.default k ∈ alts := by
  induction alts with
  | nil => simp at h
  | cons a alts ih =>
    cases a with
    | ctorAlt info k' => simp [ih h]
    | default k' => simp_all
    | alt _ _ _ h => nomatch h

theorem selectAlt_mem (h : selectAlt tag alts = some k) : ∃ a ∈ alts, a.getCode = k := by
  unfold selectAlt at h
  split at h
  · cases h
    obtain ⟨info, hi, -⟩ := findCtorAlt_mem (by assumption)
    exact ⟨_, hi, rfl⟩
  · exact ⟨_, findDefaultAlt_mem h, rfl⟩

theorem selectAlt_singleton {a : Alt .impure} (h : selectAlt tag [a] = some k) : k = a.getCode := by
  obtain ⟨a', ha', rfl⟩ := selectAlt_mem h
  simp_all

theorem findCtorAlt_eq_some_of_mem
    (hnd : CtorsNodup alts)
    {info : CtorInfo} (hmem : Alt.ctorAlt info k ∈ alts) (htag : info.cidx = tag)
    : findCtorAlt tag alts = some k := by
  induction alts with
  | nil => simp at hmem
  | cons a alts ih =>
    have hnd' : CtorsNodup alts := hnd.sublist (List.sublist_cons_self _ _)
    cases a with
    | ctorAlt info' k' =>
      simp only [findCtorAlt_ctorAlt_cons]
      simp only [List.mem_cons, Alt.ctorAlt.injEq] at hmem
      split
      · rcases hmem with ⟨rfl, rfl⟩ | hmem
        · rfl
        · exfalso
          simp only [CtorsNodup, List.filterMap_cons, Alt.ctorIdx?, List.nodup_cons,
              List.mem_filterMap]
            at hnd
          exact hnd.1 ⟨_, hmem, by simp [*]⟩
      · grind
    | default k' =>
      simp only [findCtorAlt_default_cons]
      simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
      exact ih hnd' hmem
    | alt _ _ _ h => nomatch h

theorem findCtorAlt_eq_some_iff (hnd : CtorsNodup alts)
    : findCtorAlt tag alts = some k ↔ ∃ info, Alt.ctorAlt info k ∈ alts ∧ info.cidx = tag :=
  ⟨findCtorAlt_mem, fun ⟨_, hm, ht⟩ => findCtorAlt_eq_some_of_mem hnd hm ht⟩

theorem findCtorAlt_filter_of_eq_none (p : Alt .impure → Bool) (h : findCtorAlt tag alts = none)
    : findCtorAlt tag (alts.filter p) = none := by
  grind [findCtorAlt_eq_none_iff]

theorem findCtorAlt_filter_of_eq_some
    (p : Alt .impure → Bool)
    (h : findCtorAlt tag alts = some k) (hp : ∀ a ∈ alts, a.getCode = k → p a)
    : findCtorAlt tag (alts.filter p) = some k := by
  induction alts with
  | nil => simp at h
  | cons a alts ih =>
    have ih' := fun h => ih h fun a ha => hp a (by simp [ha])
    cases a with
    | ctorAlt info k' =>
      simp only [findCtorAlt_ctorAlt_cons] at h
      by_cases hc : info.cidx = tag
      · simp only [hc, ite_true, Option.some.injEq] at h
        subst h
        have := hp _ List.mem_cons_self rfl
        simp [this, hc]
      · grind [findCtorAlt]
    | default k' => by_cases hpa : p (.default k') <;> simp_all
    | alt _ _ _ h => nomatch h

theorem findDefaultAlt_filter_of_eq_some
    (p : Alt .impure → Bool)
    (h : findDefaultAlt alts = some k) (hp : ∀ a ∈ alts, a.getCode = k → p a)
    : findDefaultAlt (alts.filter p) = some k := by
  induction alts with
  | nil => simp at h
  | cons a alts ih =>
    have ih' := fun h => ih h fun a ha => hp a (by simp [ha])
    cases a with
    | ctorAlt info k' => by_cases hpa : p (.ctorAlt info k') <;> simp_all
    | default k' =>
      simp only [findDefaultAlt_default_cons, Option.some.injEq] at h
      subst h
      have := hp _ List.mem_cons_self rfl
      simp [this]
    | alt _ _ _ h => nomatch h

/-- Filtering keeps the selected alternative if it passes the filter. -/
theorem selectAlt_filter
    (p : Alt .impure → Bool)
    (h : selectAlt tag alts = some k) (hp : ∀ a ∈ alts, a.getCode = k → p a)
    : selectAlt tag (alts.filter p) = some k := by
  unfold selectAlt at *
  split at h
  · cases h
    rw [findCtorAlt_filter_of_eq_some p (by assumption) hp]
  · rw [findCtorAlt_filter_of_eq_none p (by assumption)]
    exact findDefaultAlt_filter_of_eq_some p h hp

/-- Removing the `unreach` alternatives keeps a selected alternative that is not `unreach`. -/
theorem selectAlt_filter_unreach (h : selectAlt tag alts = some k) (hk : ∀ ty, k ≠ .unreach ty)
    : selectAlt tag (alts.filter (! ·.getCode matches .unreach ..)) = some k := by
  refine selectAlt_filter _ h fun a _ ha => ?_
  subst ha
  split
  · next heq => exact absurd heq (hk _)
  · rfl

/--
Replacing the alternatives that fail `p` by a trailing default alternative `d`: the selected
alternative is either kept, or it fails `p` and `d` is selected instead.
-/
theorem selectAlt_filter_append_default
    (hnd : CtorsNodup alts) (hnodef : ∀ k, Alt.default k ∉ alts) (p : Alt .impure → Bool)
    (d : Code .impure) (h : selectAlt tag alts = some k)
    : ∃ a ∈ alts,
      a.getCode = k
        ∧ selectAlt tag (alts.filter p ++ [.default d]) = some (if p a then k else d) := by
  have hdef : findDefaultAlt alts = none := findDefaultAlt_eq_none_iff.2 hnodef
  have hdef' : findDefaultAlt (alts.filter p) = none :=
    findDefaultAlt_eq_none_iff.2 fun k hk => hnodef k ((List.mem_filter.1 hk).1)
  have hc : findCtorAlt tag alts = some k := by grind [selectAlt]
  obtain ⟨info, hmem, htag⟩ := findCtorAlt_mem hc
  refine ⟨_, hmem, rfl, ?_⟩
  simp only [selectAlt, findCtorAlt_append, findDefaultAlt_append, hdef', Option.none_or,
    findCtorAlt_default_cons, findCtorAlt_nil, findDefaultAlt_default_cons]
  by_cases hp : p (.ctorAlt info k)
  · rw [findCtorAlt_eq_some_of_mem (hnd.filter p) (List.mem_filter.2 ⟨hmem, hp⟩) htag]
    simp [hp]
  · have : findCtorAlt tag (alts.filter p) = none := by
      rw [findCtorAlt_eq_none_iff]
      intro info' k' hm heq
      have hm' := List.mem_filter.1 hm
      obtain ⟨rfl, rfl⟩ := hnd.eq_of_mem hm'.1 hmem (heq.trans htag.symm)
      exact hp hm'.2
    simp [this, hp]

theorem CtorsNodup.perm {as bs : List (Alt .impure)} (h : as.Perm bs) (hnd : CtorsNodup as)
    : CtorsNodup bs :=
  (h.filterMap _).nodup_iff.mp hnd

theorem DefaultsAtMostOne.perm
    {as bs : List (Alt .impure)} (h : as.Perm bs) (hd : DefaultsAtMostOne as)
    : DefaultsAtMostOne bs := by
  unfold DefaultsAtMostOne at *
  rw [← (h.filter _).length_eq]
  exact hd

theorem findDefaultAlt_eq_some_iff (hd : DefaultsAtMostOne alts)
    : findDefaultAlt alts = some k ↔ Alt.default k ∈ alts := by
  refine ⟨findDefaultAlt_mem, fun hk => ?_⟩
  induction alts with
  | nil => simp at hk
  | cons a alts ih =>
    cases a with
    | ctorAlt info k' =>
      simp only [findDefaultAlt_ctorAlt_cons]
      refine ih ?_ (by simpa using hk)
      simpa [DefaultsAtMostOne] using hd
    | default k' =>
      simp only [findDefaultAlt_default_cons, Option.some.injEq]
      simp only [List.mem_cons, Alt.default.injEq] at hk
      rcases hk with rfl | hk
      · rfl
      · exfalso
        simp [DefaultsAtMostOne] at hd
        simpa using hd _ hk
    | alt _ _ _ h => nomatch h

/-- With distinct constructors and at most one default, `selectAlt` ignores the order. -/
theorem selectAlt_perm
    {as bs : List (Alt .impure)} (h : as.Perm bs) (hnd : CtorsNodup as) (hd : DefaultsAtMostOne as)
    (tag : Nat)
    : selectAlt tag as = selectAlt tag bs := by
  have hc : findCtorAlt tag as = findCtorAlt tag bs := by
    apply Option.ext
    intro k
    rw [findCtorAlt_eq_some_iff hnd, findCtorAlt_eq_some_iff (hnd.perm h)]
    simp only [h.mem_iff]
  have hd' : findDefaultAlt as = findDefaultAlt bs := by
    apply Option.ext
    intro k
    rw [findDefaultAlt_eq_some_iff hd, findDefaultAlt_eq_some_iff (hd.perm h), h.mem_iff]
  simp only [selectAlt, hc, hd']

/--
`b` is `a` with its body related by `R o`, where `o` is the constructor of the alternative (`none`
for a default alternative).
-/
def AltRel (R : Option CtorInfo → Code .impure → Code .impure → Prop)
    : Alt .impure → Alt .impure → Prop
  | .ctorAlt info k _, .ctorAlt info' k' _ => info = info' ∧ R (some info) k k'
  | .default k, .default k' => R none k k'
  | _, _ => False

/-- Pointwise `AltRel R`. -/
def AltsRel (R : Option CtorInfo → Code .impure → Code .impure → Prop)
    : List (Alt .impure) → List (Alt .impure) → Prop
  | [], [] => True
  | a :: as, b :: bs => AltRel R a b ∧ AltsRel R as bs
  | _, _ => False

variable {R : Option CtorInfo → Code .impure → Code .impure → Prop}

theorem AltsRel.findCtorAlt
    : {alts alts' : List (Alt .impure)} → AltsRel R alts alts'
      → match Sem.findCtorAlt tag alts, Sem.findCtorAlt tag alts' with
        | some k, some k' => ∃ info, R (some info) k k'
        | none, none => True
        | _, _ => False
  | [], [], _ => by simp
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', h => by
    obtain ⟨⟨rfl, hk⟩, hr⟩ := h
    by_cases hc : info.cidx = tag
    · simp only [findCtorAlt_ctorAlt_cons, hc, ite_true]; exact ⟨info, hk⟩
    · simp only [findCtorAlt_ctorAlt_cons, hc, ite_false]; exact hr.findCtorAlt
  | .default k :: alts, .default k' :: alts', h => by
    simp only [findCtorAlt_default_cons]
    exact h.2.findCtorAlt
  | .ctorAlt .. :: _, .default _ :: _, h
  | .default _ :: _, .ctorAlt .. :: _, h =>
    nomatch h.1
  | .alt _ _ _ h :: _, _, _
  | _, .alt _ _ _ h :: _, _ =>
    nomatch h
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

theorem AltsRel.findDefaultAlt
    : {alts alts' : List (Alt .impure)} → AltsRel R alts alts' → Sem.findDefaultAlt alts = some k
      → ∃ k', Sem.findDefaultAlt alts' = some k' ∧ R none k k'
  | [], [], _, h => nomatch h
  | .ctorAlt .. :: _, .ctorAlt .. :: _, hr, h => by
    simp only [findDefaultAlt_ctorAlt_cons] at h ⊢; exact hr.2.findDefaultAlt h
  | .default _ :: _, .default _ :: _, hr, h => by
    simp only [findDefaultAlt_default_cons, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hr.1⟩
  | .ctorAlt .. :: _, .default _ :: _, hr, _
  | .default _ :: _, .ctorAlt .. :: _, hr, _ =>
    nomatch hr.1
  | .alt _ _ _ h :: _, _, _, _
  | _, .alt _ _ _ h :: _, _, _ =>
    nomatch h
  | [], _ :: _, hr, _
  | _ :: _, [], hr, _ =>
    nomatch hr

theorem AltsRel.selectAlt
    {alts' : List (Alt .impure)} (hr : AltsRel R alts alts') (h : Sem.selectAlt tag alts = some k)
    : ∃ o k', Sem.selectAlt tag alts' = some k' ∧ R o k k' := by
  have hc := hr.findCtorAlt (tag := tag)
  unfold Sem.selectAlt at h ⊢
  split at hc <;> simp_all
  · exact hc.elim fun _ h => ⟨_, h⟩
  · exact ⟨_, hr.findDefaultAlt h⟩

theorem AltsRel.infos
    : {alts alts' : List (Alt .impure)} → AltsRel R alts alts'
      → alts'.map Alt.info? = alts.map Alt.info?
  | [], [], _ => rfl
  | .ctorAlt info k _ :: alts, .ctorAlt info' k' _ :: alts', h => by
    obtain ⟨⟨rfl, -⟩, hr⟩ := h
    simp [Alt.info?, hr.infos]
  | .default k :: alts, .default k' :: alts', h => by
    simp [Alt.info?, h.2.infos]
  | .ctorAlt .. :: _, .default _ :: _, h
  | .default _ :: _, .ctorAlt .. :: _, h =>
    nomatch h.1
  | .alt _ _ _ h :: _, _, _
  | _, .alt _ _ _ h :: _, _ =>
    nomatch h
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

/-! ## Free variables -/

theorem Code.fv_cases (c : Cases .impure) (x : FVarId)
    : Code.fv (.cases c) x ↔ x = c.discr ∨ ∃ a ∈ c.alts, Code.fv a.getCode x := by
  rcases c with ⟨_, _, d, ⟨alts⟩⟩
  simp only [Code.fv, Cases.discr, Cases.alts, List.mem_toArray]
  apply or_congr Iff.rfl
  induction alts with
  | nil => simp [Alts.fv]
  | cons a alts ih => cases a <;> simp [Alts.fv, Alt.getCode, ih]

theorem Alts.jfv_of_mem
    {alts : List (Alt .impure)} {a : Alt .impure} (ha : a ∈ alts)
    {x : FVarId} (h : Code.jfv a.getCode x)
    : Alts.jfv alts x := by
  induction alts with
  | nil => cases ha
  | cons b alts ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases a <;> simp only [Alts.jfv, Alt.getCode] at h ⊢ <;> exact .inl h
    · cases b <;> simp only [Alts.jfv] <;> exact .inr (ih ha')

/-! ## Modules -/

theorem sizeOf_lt_cases
    {tn : Name} {rt : Expr} {d : FVarId} {alts : Array (Alt .impure)} {a : Alt .impure}
    (ha : a ∈ alts)
    : sizeOf a.getCode < sizeOf (Code.cases ⟨tn, rt, d, alts⟩) := by
  have := Alt.sizeOf_getCode_lt_of_mem ha
  simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec]
  omega

theorem Alts.jumpsTo_iff {alts : List (Alt .impure)} {j : FVarId}
    : Alts.JumpsTo alts j ↔ ∃ a ∈ alts, Code.JumpsTo a.getCode j := by
  induction alts with
  | nil => simp [Alts.JumpsTo]
  | cons a as ih => cases a <;> simp [Alts.JumpsTo, ih, Alt.getCode]

theorem Arg.mem_of_getElem! {as : Array (Arg .impure)} {k : Nat} {y : FVarId} (h : as[k]! = .fvar y)
    : .fvar y ∈ as := by
  by_cases hk : k < as.size
  · rw [getElem!_pos as k hk] at h; rw [← h]; exact Array.getElem_mem hk
  · rw [getElem!_neg as k hk] at h; cases h

theorem getElem!_fvar {as : Array (Arg .impure)} {k : Nat} {y : FVarId}
    : as[k]! = .fvar y ↔ as[k]? = some (.fvar y) := by
  by_cases hk : k < as.size
  · rw [getElem!_pos as k hk, getElem?_pos as k hk]; simp
  · rw [getElem!_neg as k hk, getElem?_neg as k hk]; simp; intro h; cases h

end Lean.Compiler.LCNF.Sem
