module

public import Verif.VerifiedLcnfImpure.Base.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Base.AlphaEqv
import all Init.Data.Stream
import all Init.Data.Array.QSort.Basic
import all Verif.VerifiedLcnfImpure.Base.Termination

/-!
The relation that `Code.alphaEqv` establishes, with an induction principle over it, for its
soundness with respect to `Impure.Code.Wp` (`WpAlphaEqv.lean`), and its reflexivity.

`eqvFVar` falls back to the identity on variables that the renaming does not map, so alpha
equivalence is only sound under freshness assumptions on the binders (`AlphaInv`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.AlphaEqv

open Sem
open Sem.Impure

/-! ## Renamings and running `EqvM` -/

/-- The variable of the first code that `eqvFVar` relates `y` of the second code to. -/
def ren (σ : FVarIdMap FVarId) (y : FVarId) : FVarId := (Std.TreeMap.get? σ y).getD y

@[simp]
theorem ren_empty (y : FVarId) : ren {} y = y := by simp [ren, FVarIdMap.get?_empty]

theorem ren_insert (σ : FVarIdMap FVarId) (x₁ x₂ y : FVarId)
    : ren (σ.insert x₂ x₁) y = if y = x₂ then x₁ else ren σ y := by
  simp only [ren, FVarIdMap.get?_insert]; split <;> rfl

@[simp]
theorem eqvFVar_run (σ : FVarIdMap FVarId) (x₁ x₂ : FVarId)
    : (eqvFVar x₁ x₂).run σ = (x₁ == ren σ x₂) :=
  rfl

@[simp]
theorem andM_run (σ : FVarIdMap FVarId) (x y : EqvM Bool)
    : (x <&&> y).run σ = (x.run σ && y.run σ) := by
  change (match toBool (show Bool from x σ) with
        | true => y
        | false => pure (x σ))
      σ
    = (x σ && y σ)
  generalize x σ = b
  cases b <;> rfl

@[simp]
theorem withFVar_run (σ : FVarIdMap FVarId) (x₁ x₂ : FVarId) (x : EqvM α)
    : (withFVar x₁ x₂ x).run σ = x.run (σ.insert x₂ x₁) :=
  rfl

theorem toStream_array (xs : Array α) : Std.toStream xs = xs[*...*] := by rfl

theorem next?_subarray_of_lt {s : Subarray α} (h : s.start < s.stop)
    : ∃ s',
      Std.Stream.next? s = some (s.array[s.start]'(Nat.lt_of_lt_of_le h s.stop_le_array_size), s')
        ∧ s'.array = s.array ∧ s'.start = s.start + 1 ∧ s'.stop = s.stop := by
  simp only [Std.Stream.next?, h, ↓ reduceDIte]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem id_bind (x : Id α) (f : α → Id β) : x >>= f = f x.run := rfl

theorem id_pure (a : α) : (pure a : Id α) = a := rfl

theorem id_run (a : α) : Id.run (a : Id α) = a := rfl

theorem id_bool_eq (a b : Bool) : (@Eq (Id Bool) a b) = (a = b) := rfl

/-- Pointwise relation of two lists. -/
def ListRel (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ ListRel R as bs
  | _, _ => False

@[simp, grind =]
theorem ListRel.nil_nil (R : α → β → Prop) : ListRel R [] [] = True := rfl

@[simp]
theorem ListRel.nil_cons (R : α → β → Prop) (b : β) (bs : List β)
    : ListRel R [] (b :: bs) = False :=
  rfl

@[simp]
theorem ListRel.cons_nil (R : α → β → Prop) (a : α) (as : List α)
    : ListRel R (a :: as) [] = False :=
  rfl

@[simp, grind =]
theorem ListRel.cons_cons (R : α → β → Prop) (a : α) (as : List α) (b : β) (bs : List β)
    : ListRel R (a :: as) (b :: bs) = (R a b ∧ ListRel R as bs) :=
  rfl

/--
The loops `for a in as, b in bs do unless ← check a b do return false` of `AlphaEqv`, iterating over
a list `xs` and a stream `s`, succeed iff `check` holds pointwise.
-/
theorem forIn_zip_run
    {α β : Type} (p : α → β → Bool)
    (f : α → Option Bool × Subarray β → EqvM (ForInStep (Option Bool × Subarray β)))
    (σ : FVarIdMap FVarId)
    (hf : ∀ a st,
      (f a st).run σ
        = match Std.Stream.next? st.2 with
          | none => .done (none, st.2)
          | some (b, s') => if p a b then .yield (none, s') else .done (some false, s'))
    : ∀ (xs : List α) (s : Subarray β),
      s.stop = s.array.size → xs.length + s.start = s.stop
        → (((forIn xs (none, s) f).run σ).1 = none
            ↔ ListRel (fun a b => p a b = true) xs (s.array.toList.drop s.start))
          ∧ (((forIn xs (none, s) f).run σ).1 = none
            ∨ ((forIn xs (none, s) f).run σ).1 = some false)
  | [], s, hstop, hlen => by
    have : s.array.toList.drop s.start = [] := by simp at hlen; simp; omega
    simp [this, id_pure]
  | x :: xs, s, hstop, hlen => by
    have hlt : s.start < s.stop := by simp at hlen; omega
    obtain ⟨s', hnext, harr, hstart, hstop'⟩ := next?_subarray_of_lt hlt
    have hf' := hf x (none, s)
    simp only [hnext] at hf'
    have hdrop
        : s.array.toList.drop s.start = s.array[s.start] :: s.array.toList.drop (s.start + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [List.forIn_cons, ReaderT.run_bind, hf', hdrop]
    by_cases hp : p x (s.array[s.start]'(Nat.lt_of_lt_of_le hlt s.stop_le_array_size)) = true
    · simp only [hp, ite_true]
      have ih :=
        forIn_zip_run p f σ hf xs s' (by rw [hstop', harr]; exact hstop) (by simp at hlen; omega)
      rw [harr, hstart] at ih
      simpa [hp, id_bind, id_run] using ih
    · simp [hp, id_bind, id_pure, id_run]

theorem ListRel.length_eq {R : α → β → Prop}
    : {as : List α} → {bs : List β} → ListRel R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [ListRel.length_eq h.2]
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

theorem forIn_zip_array_run
    {α β : Type} (p : α → β → Bool) (xs : Array α) (ys : Array β)
    (f : α → Option Bool × Subarray β → EqvM (ForInStep (Option Bool × Subarray β)))
    (k : Option Bool × Subarray β → EqvM Bool)
    (σ : FVarIdMap FVarId)
    (hf : ∀ a st,
      (f a st).run σ
        = match Std.Stream.next? st.2 with
          | none => .done (none, st.2)
          | some (b, s') => if p a b then .yield (none, s') else .done (some false, s'))
    (hk₁ : ∀ s, (k (none, s)).run σ = true) (hk₂ : ∀ s, (k (some false, s)).run σ = false)
    (hsize : xs.size = ys.size)
    : (forIn xs (none, Std.toStream ys) f >>= k).run σ = true
      ↔ ListRel (fun a b => p a b = true) xs.toList ys.toList := by
  have h := forIn_zip_run p f σ hf xs.toList ys[*...*] (by simp) (by simp [hsize])
  simp only [Array.forIn_toList, Array.array_mkSlice_rii, Array.start_mkSlice_rii, List.drop_zero]
    at h
  rw [toStream_array, ReaderT.run_bind, id_bind, ← h.1]
  generalize ReaderT.run (forIn xs (none, ys[*...*]) f) σ = r at h
  rcases r with ⟨_ | _, s⟩
  · simp [id_run, hk₁]
  · rcases h with ⟨-, h | h⟩ <;> simp_all [id_run]

theorem eqvArgs_run {as₁ as₂ : Array (Arg pu)} {σ : FVarIdMap FVarId}
    : (eqvArgs as₁ as₂).run σ = true
      ↔ ListRel (fun a₁ a₂ => (eqvArg a₁ a₂).run σ = true) as₁.toList as₂.toList := by
  unfold eqvArgs
  split
  · next hsize =>
      exact forIn_zip_array_run
        (fun a b => (eqvArg a b).run σ)
        _ _ _ _ σ
        (fun a st => by
          dsimp only
          split <;> rename_i heq <;> simp only [heq]
          · rfl
          · rw [ReaderT.run_bind, id_bind]; split <;> simp_all [id_run] <;> rfl)
        (fun _ => rfl)
        (fun _ => rfl)
        hsize
  · next hsize =>
      refine ⟨fun h => by simp [id_pure] at h, fun h => absurd (by simpa using h.length_eq) hsize⟩

/-! ## Derived `BEq` instances -/

theorem _root_.Lean.Compiler.LCNF.CtorInfo.eq_of_beq {i₁ i₂ : CtorInfo} (h : (i₁ == i₂) = true)
    : i₁ = i₂ := by
  cases i₁
  cases i₂
  simp only [BEq.beq, instBEqCtorInfo.beq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h₁, rfl, rfl, rfl, rfl⟩ := h
  rw [LawfulBEq.eq_of_beq (α := Name) h₁]

theorem _root_.Lean.Compiler.LCNF.CtorInfo.beq_refl (i : CtorInfo) : (i == i) = true := by
  cases i
  simp only [BEq.beq, instBEqCtorInfo.beq, Bool.and_eq_true, decide_eq_true_eq, and_true]
  exact BEq.rfl (α := Name)

theorem _root_.Lean.Compiler.LCNF.LitValue.eq_of_beq {v₁ v₂ : LitValue} (h : (v₁ == v₂) = true)
    : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> simp [BEq.beq, instBEqLitValue.beq, LitValue.ctorIdx] at h
  all_goals first | (subst h; rfl) | exact congrArg _ (LawfulBEq.eq_of_beq (α := ByteArray) h)

theorem _root_.Lean.Compiler.LCNF.LitValue.beq_refl (v : LitValue) : (v == v) = true := by
  cases v <;> simp [BEq.beq, instBEqLitValue.beq, LitValue.ctorIdx]
  exact BEq.rfl (α := ByteArray)

instance : LawfulBEq CtorInfo where
  eq_of_beq := CtorInfo.eq_of_beq
  rfl := CtorInfo.beq_refl _

instance : LawfulBEq LitValue where
  eq_of_beq := LitValue.eq_of_beq
  rfl := LitValue.beq_refl _

/-! ## Sorting alternatives -/

theorem qsort_perm {as : Array α} {lt : α → α → Bool} {lo hi : Nat}
    : (as.qsort lt lo hi).toList.Perm as.toList := by
  unfold Array.qsort
  split
  · exact List.Perm.refl _
  · exact Array.perm_iff_toList_perm.mp (Array.qsort_sort_perm ..).toArray

theorem sortAlts_perm (alts : Array (Alt pu)) : (sortAlts alts).toList.Perm alts.toList :=
  qsort_perm

/-! ## Alternatives and parameters -/

/-- The check that `eqvAlts` performs on a pair of alternatives. -/
def altEqvB (σ : FVarIdMap FVarId) : Alt pu → Alt pu → Bool
  | .alt n₁ ps₁ k₁ _, .alt n₂ ps₂ k₂ _ => (n₁ == n₂) && (withParams ps₁ ps₂ (eqv k₁ k₂)).run σ
  | .ctorAlt i₁ k₁ _, .ctorAlt i₂ k₂ _ => (i₁ == i₂) && (eqv k₁ k₂).run σ
  | .default k₁, .default k₂ => (eqv k₁ k₂).run σ
  | _, _ => false

theorem eqvAlts_run {alts₁ alts₂ : Array (Alt pu)} {σ : FVarIdMap FVarId}
    : (eqvAlts alts₁ alts₂).run σ = true
      ↔ ListRel
        (fun a b => altEqvB σ a b = true)
        (sortAlts alts₁).toList (sortAlts alts₂).toList := by
  rw [eqvAlts.eq_def]
  split
  · next hsize =>
      refine forIn_zip_array_run
        (fun a b => altEqvB σ a b)
        _ _ _ _ σ
        (fun a st => ?_)
        (fun _ => rfl)
        (fun _ => rfl)
        ?_
      · dsimp only
        split
        · rename_i heq; simp only [heq]; rfl
        · rename_i b s' heq
          simp only [heq]
          cases a <;> cases b <;> simp only [altEqvB] <;> try rfl
          all_goals
            repeat' (first | rw [ReaderT.run_bind, id_bind] | split)
            all_goals simp_all [id_run] <;> rfl
      · have h₁ := (sortAlts_perm alts₁).length_eq
        have h₂ := (sortAlts_perm alts₂).length_eq
        simp only [Array.length_toList] at h₁ h₂
        omega
  · next hsize =>
      refine ⟨fun h => by simp [id_pure] at h, fun h => absurd ?_ hsize⟩
      have h₁ := (sortAlts_perm alts₁).length_eq
      have h₂ := (sortAlts_perm alts₂).length_eq
      have := h.length_eq
      simp only [Array.length_toList] at h₁ h₂ this
      omega

/-- The renaming that `withParams` establishes for the body. -/
def insertParams : FVarIdMap FVarId → List (Param pu) → List (Param pu) → FVarIdMap FVarId
  | σ, p₁ :: ps₁, p₂ :: ps₂ => insertParams (σ.insert p₂.fvarId p₁.fvarId) ps₁ ps₂
  | σ, _, _ => σ

theorem withParams_go_run
    {ps₁ ps₂ : Array (Param pu)} {x : EqvM Bool} (hsize : ps₂.size = ps₁.size)
    (i : Nat) (σ : FVarIdMap FVarId) (h : (withParams.go ps₁ ps₂ x hsize i).run σ = true)
    : x.run (insertParams σ (ps₁.toList.drop i) (ps₂.toList.drop i)) = true := by
  induction i using withParams.go.induct ps₁ ps₂ hsize generalizing σ with
  | case1 i h₁ h₂ ih =>
    rw [withParams.go.eq_def] at h
    simp only [h₁, ↓ reduceDIte] at h
    rw [List.drop_eq_getElem_cons (l := ps₁.toList) (by simpa using h₁),
      List.drop_eq_getElem_cons (l := ps₂.toList) (by simpa using h₂)]
    simp only [insertParams, Array.getElem_toList]
    rw [ReaderT.run_bind, id_bind] at h
    split at h
    · exact ih _ h
    · simp [id_pure] at h
  | case2 i h₁ =>
    rw [withParams.go.eq_def] at h
    simp only [h₁, ↓ reduceDIte] at h
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    simpa [insertParams] using h

theorem withParams_run
    {ps₁ ps₂ : Array (Param pu)} {x : EqvM Bool} {σ : FVarIdMap FVarId}
    (h : (withParams ps₁ ps₂ x).run σ = true)
    : ps₂.size = ps₁.size ∧ x.run (insertParams σ ps₁.toList ps₂.toList) = true := by
  unfold withParams at h
  split at h
  · next hsize => exact ⟨hsize, by simpa using withParams_go_run hsize 0 σ h⟩
  · simp [id_pure] at h

/-! ## Renaming of parameters -/

theorem ren_insertParams_of_not_mem {σ : FVarIdMap FVarId}
    : ∀ {l₁ l₂ : List (Param pu)} {y : FVarId},
      y ∉ l₂.map (·.fvarId) → ren (insertParams σ l₁ l₂) y = ren σ y
  | p₁ :: l₁, p₂ :: l₂, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [insertParams, ren_insertParams_of_not_mem h.2, ren_insert]
    simp [h.1]
  | [], _, _, _
  | _ :: _, [], _, _ => by
    simp [insertParams]

theorem ren_insertParams_mem {σ : FVarIdMap FVarId}
    : ∀ {l₁ l₂ : List (Param pu)},
      l₁.length = l₂.length
        → ∀ {y : FVarId}, y ∈ l₂.map (·.fvarId) → ren (insertParams σ l₁ l₂) y ∈ l₁.map (·.fvarId)
  | p₁ :: l₁, p₂ :: l₂, hlen, y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [insertParams]
    by_cases hy : y ∈ l₂.map (·.fvarId)
    · exact List.mem_cons_of_mem _ (ren_insertParams_mem hlen hy)
    · rw [ren_insertParams_of_not_mem hy, ren_insert]
      simp only [List.map_cons, List.mem_cons] at h
      simp [h.resolve_right hy]
  | [], [], _, _, h => by
    simp at h
  | [], _ :: _, hlen, _, _
  | _ :: _, [], hlen, _, _ => by
    simp at hlen

theorem ren_insertParams_inj {σ : FVarIdMap FVarId}
    : ∀ {l₁ l₂ : List (Param pu)},
      l₁.length = l₂.length → (l₁.map (·.fvarId)).Nodup
        → ∀ {y z : FVarId},
          y ∈ l₂.map (·.fvarId) → z ∈ l₂.map (·.fvarId)
            → ren (insertParams σ l₁ l₂) y = ren (insertParams σ l₁ l₂) z
            → y = z
  | p₁ :: l₁, p₂ :: l₂, hlen, hnd, y, z, hy, hz, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.mem_cons] at hy hz
    rw [insertParams] at h
    have key
        : ∀ {y z : FVarId},
          y ∈ l₂.map (·.fvarId) → z ∉ l₂.map (·.fvarId) → z = p₂.fvarId
            → ren (insertParams (σ.insert p₂.fvarId p₁.fvarId) l₁ l₂) y
              ≠ ren (insertParams (σ.insert p₂.fvarId p₁.fvarId) l₁ l₂) z := by
      intro y z hy hz hz' he
      rw [ren_insertParams_of_not_mem hz, ren_insert] at he
      simp only [hz', ↓ reduceIte] at he
      exact hnd.1 (he ▸ ren_insertParams_mem hlen hy)
    by_cases hy' : y ∈ l₂.map (·.fvarId) <;> by_cases hz' : z ∈ l₂.map (·.fvarId)
    · exact ren_insertParams_inj hlen hnd.2 hy' hz' h
    · exact absurd h (key hy' hz' (hz.resolve_right hz'))
    · exact absurd h.symm (key hz' hy' (hy.resolve_right hy'))
    · rw [hy.resolve_right hy', hz.resolve_right hz']
  | [], [], _, _, _, _, _, hz, _ => by
    simp at hz
  | [], _ :: _, hlen, _, _, _, _, _, _
  | _ :: _, [], hlen, _, _, _, _, _, _ => by
    simp at hlen

/--
Binding the parameters relates environments that were related outside of the parameters, if the
renamed variables are not parameters of the first code.
-/
theorem bindAll_insertParams {σ : FVarIdMap FVarId} {S : FVarId → Prop}
    : ∀ {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {ρ₁ ρ₂ : ValEnv},
      ps₁.length = ps₂.length → vs.length = ps₂.length → (ps₁.map (·.fvarId)).Nodup
        → (∀ y, S y → y ∉ ps₂.map (·.fvarId) → ρ₂ y = ρ₁ (ren σ y) ∧ ren σ y ∉ ps₁.map (·.fvarId))
        → ∀ y, S y → ρ₂.bindAll ps₂ vs y = ρ₁.bindAll ps₁ vs (ren (insertParams σ ps₁ ps₂) y)
  | p₁ :: ps₁, p₂ :: ps₂, v :: vs, ρ₁, ρ₂, hlen, hvs, hnd, h, y, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hvs
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [ValEnv.bindAll_cons, insertParams]
    refine bindAll_insertParams (σ := σ.insert p₂.fvarId p₁.fvarId) hlen hvs hnd.2 ?_ y hy
    intro z hz hz₂
    rw [ren_insert]
    by_cases he : z = p₂.fvarId
    · simp only [he, ite_true, ValEnv.set_same]
      exact ⟨trivial, hnd.1⟩
    · simp only [he, ite_false]
      have := h z hz (by simp [he, hz₂])
      simp only [List.map_cons, List.mem_cons, not_or] at this
      rw [ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ this.2.1, this.1]
      exact ⟨rfl, this.2.2⟩
  | [], [], vs, ρ₁, ρ₂, _, _, _, h, y, hy => by
    simpa [insertParams] using (h y hy (by simp)).1
  | [], _ :: _, _, _, _, hlen, _, _, _, _, _
  | _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by
    simp at hlen
  | _ :: _, _ :: _, [], _, _, _, hvs, _, _, _, _ => by simp at hvs

/-! ## Invariants of the simulation -/

/-- Free value and join point variables. -/
def FV (c : Code .impure) (x : FVarId) : Prop := Code.fv c x ∨ Code.jfv c x

/--
Syntactic invariant for relating `c₁` and `c₂` under the renaming `σ`: the binders of `c₁` are
distinct and distinct from the renamed free variables of `c₂`, `c₂` is hygienic, and `σ` is
injective on the free variables of `c₂`.
-/
structure AlphaInv (σ : FVarIdMap FVarId) (c₁ c₂ : Code .impure) : Prop where
  nodup₁ : (Code.binders c₁).Nodup
  hyg₂ : Code.Hygienic c₂
  fresh : ∀ y, FV c₂ y → ren σ y ∉ Code.binders c₁
  inj : ∀ y z, FV c₂ y → FV c₂ z → ren σ y = ren σ z → y = z
  wf₁ : Code.CasesWF c₁
  wf₂ : Code.CasesWF c₂

/-- The environments of `c₁` and `c₂` agree on the free variables of `c₂` up to `σ`. -/
structure EnvRel (σ : FVarIdMap FVarId) (c₂ : Code .impure) (ρ₁ ρ₂ : ValEnv) (J₁ J₂ : JEnv)
    : Prop where
  val : ∀ y, Code.fv c₂ y → ρ₂ y = ρ₁ (ren σ y)
  jmp : ∀ y t vs, Code.jfv c₂ y → J₁ (ren σ y) t vs → J₂ y t vs

theorem AlphaInv.not_mem₂ {σ c₁ c₂} (h : AlphaInv σ c₁ c₂) {y : FVarId} (hy : FV c₂ y)
    : y ∉ Code.binders c₂ :=
  h.hyg₂.2 y hy

theorem AlphaInv.ne₁
    {σ c₁ c₂} (h : AlphaInv σ c₁ c₂) {x y : FVarId} (hx : x ∈ Code.binders c₁) (hy : FV c₂ y)
    : ren σ y ≠ x := fun he =>
  h.fresh y hy (he ▸ hx)

theorem AlphaInv.sub
    {σ c₁ c₂ k₁ k₂} (h : AlphaInv σ c₁ c₂) (hb₁ : (Code.binders k₁).Sublist (Code.binders c₁))
    (hb₂ : (Code.binders k₂).Sublist (Code.binders c₂)) (hfv : ∀ y, FV k₂ y → FV c₂ y)
    (hw₁ : Code.CasesWF k₁) (hw₂ : Code.CasesWF k₂)
    : AlphaInv σ k₁ k₂ where
  nodup₁ := h.nodup₁.sublist hb₁
  hyg₂ := ⟨h.hyg₂.1.sublist hb₂, fun y hy hm => h.not_mem₂ (hfv y hy) (hb₂.subset hm)⟩
  fresh y hy hm := h.fresh y (hfv y hy) (hb₁.subset hm)
  inj y z hy hz := h.inj y z (hfv y hy) (hfv z hz)
  wf₁ := hw₁
  wf₂ := hw₂

theorem AlphaInv.bind
    {σ c₁ c₂ k₁ k₂} {x₁ x₂ : FVarId}
    (h : AlphaInv σ c₁ c₂) (hb₁ : (x₁ :: Code.binders k₁).Sublist (Code.binders c₁))
    (hb₂ : (x₂ :: Code.binders k₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, FV k₂ y → y ≠ x₂ → FV c₂ y) (hw₁ : Code.CasesWF k₁) (hw₂ : Code.CasesWF k₂)
    : AlphaInv (σ.insert x₂ x₁) k₁ k₂ := by
  have hn₁ := h.nodup₁.sublist hb₁
  have hn₂ := h.hyg₂.1.sublist hb₂
  simp only [List.nodup_cons] at hn₁ hn₂
  have hx₁ : x₁ ∈ Code.binders c₁ := hb₁.subset List.mem_cons_self
  refine ⟨hn₁.2, ⟨hn₂.2, ?_⟩, ?_, ?_, hw₁, hw₂⟩
  · intro y hy hm
    by_cases he : y = x₂
    · exact hn₂.1 (he ▸ hm)
    · exact h.not_mem₂ (hfv y hy he) (hb₂.subset (List.mem_cons_of_mem _ hm))
  · intro y hy hm
    rw [ren_insert] at hm
    split at hm
    · exact hn₁.1 hm
    · next he => exact h.fresh y (hfv y hy he) (hb₁.subset (List.mem_cons_of_mem _ hm))
  · intro y z hy hz he
    rw [ren_insert, ren_insert] at he
    by_cases hy' : y = x₂ <;> by_cases hz' : z = x₂
      <;> simp only [hy', hz', ite_true, ite_false] at he
    · rw [hy', hz']
    · exact absurd he.symm (h.ne₁ hx₁ (hfv z hz hz'))
    · exact absurd he (h.ne₁ hx₁ (hfv y hy hy'))
    · exact h.inj y z (hfv y hy hy') (hfv z hz hz') he

theorem AlphaInv.params
    {σ c₁ c₂ b₁ b₂} {ps₁ ps₂ : List (Param .impure)}
    (h : AlphaInv σ c₁ c₂) (hlen : ps₁.length = ps₂.length)
    (hb₁ : (ps₁.map (·.fvarId) ++ Code.binders b₁).Sublist (Code.binders c₁))
    (hb₂ : (ps₂.map (·.fvarId) ++ Code.binders b₂).Sublist (Code.binders c₂))
    (hfv : ∀ y, FV b₂ y → y ∉ ps₂.map (·.fvarId) → FV c₂ y) (hw₁ : Code.CasesWF b₁)
    (hw₂ : Code.CasesWF b₂)
    : AlphaInv (insertParams σ ps₁ ps₂) b₁ b₂ := by
  have hn₁ := h.nodup₁.sublist hb₁
  have hn₂ := h.hyg₂.1.sublist hb₂
  rw [List.nodup_append] at hn₁ hn₂
  have hps₁ : ∀ x ∈ ps₁.map (·.fvarId), x ∈ Code.binders c₁ := fun x hx =>
    hb₁.subset (List.mem_append_left _ hx)
  refine ⟨hn₁.2.1, ⟨hn₂.2.1, ?_⟩, ?_, ?_, hw₁, hw₂⟩
  · intro y hy hm
    by_cases hp : y ∈ ps₂.map (·.fvarId)
    · exact hn₂.2.2 y hp y hm rfl
    · exact h.not_mem₂ (hfv y hy hp) (hb₂.subset (List.mem_append_right _ hm))
  · intro y hy hm
    by_cases hp : y ∈ ps₂.map (·.fvarId)
    · exact hn₁.2.2 _ (ren_insertParams_mem hlen hp) _ hm rfl
    · rw [ren_insertParams_of_not_mem hp] at hm
      exact h.fresh y (hfv y hy hp) (hb₁.subset (List.mem_append_right _ hm))
  · intro y z hy hz he
    by_cases hy' : y ∈ ps₂.map (·.fvarId) <;> by_cases hz' : z ∈ ps₂.map (·.fvarId)
    · exact ren_insertParams_inj hlen hn₁.1 hy' hz' he
    · rw [ren_insertParams_of_not_mem hz'] at he
      exact absurd he.symm (h.ne₁ (hps₁ _ (ren_insertParams_mem hlen hy')) (hfv z hz hz'))
    · rw [ren_insertParams_of_not_mem hy'] at he
      exact absurd he (h.ne₁ (hps₁ _ (ren_insertParams_mem hlen hz')) (hfv y hy hy'))
    · rw [ren_insertParams_of_not_mem hy', ren_insertParams_of_not_mem hz'] at he
      exact h.inj y z (hfv y hy hy') (hfv z hz hz') he

theorem EnvRel.sub
    {σ c₂ k₂ ρ₁ ρ₂ J₁ J₂} (h : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂) (hfv : ∀ y, Code.fv k₂ y → Code.fv c₂ y)
    (hjfv : ∀ y, Code.jfv k₂ y → Code.jfv c₂ y)
    : EnvRel σ k₂ ρ₁ ρ₂ J₁ J₂ :=
  ⟨fun y hy => h.val y (hfv y hy), fun y t vs hy => h.jmp y t vs (hjfv y hy)⟩

/-- An update of a variable that both codes read. -/
theorem EnvRel.set
    {σ c₁ c₂ k₂ ρ₁ ρ₂ J₁ J₂} {x : FVarId}
    (h : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂) (hi : AlphaInv σ c₁ c₂) (hx : Code.fv c₂ x)
    (hfv : ∀ y, Code.fv k₂ y → Code.fv c₂ y) (hjfv : ∀ y, Code.jfv k₂ y → Code.jfv c₂ y)
    (v : Val)
    : EnvRel σ k₂ (ρ₁.set (ren σ x) v) (ρ₂.set x v) J₁ J₂ := by
  refine ⟨fun y hy => ?_, fun y t vs hy => h.jmp y t vs (hjfv y hy)⟩
  by_cases he : y = x
  · subst he; simp
  · have hne : ren σ y ≠ ren σ x := fun he' => he (hi.inj y x (.inl (hfv y hy)) (.inl hx) he')
    rw [ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ hne, h.val y (hfv y hy)]

theorem EnvRel.bindVal
    {σ c₁ c₂ k₂ ρ₁ ρ₂ J₁ J₂} {x₁ x₂ : FVarId} (h : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂) (hi : AlphaInv σ c₁ c₂)
    (hx₁ : x₁ ∈ Code.binders c₁) (hx₂ : x₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₂ y → y ≠ x₂ → Code.fv c₂ y) (hjfv : ∀ y, Code.jfv k₂ y → Code.jfv c₂ y)
    (r : Val)
    : EnvRel (σ.insert x₂ x₁) k₂ (ρ₁.set x₁ r) (ρ₂.set x₂ r) J₁ J₂ := by
  refine ⟨fun y hy => ?_, fun y t vs hy => ?_⟩
  · rw [ren_insert]
    by_cases he : y = x₂
    · subst he; simp
    · simp only [he, ite_false]
      rw [ValEnv.set_ne _ _ he, ValEnv.set_ne _ _ (hi.ne₁ hx₁ (.inl (hfv y hy he))),
        h.val y (hfv y hy he)]
  · have hy' := hjfv y hy
    have hne : y ≠ x₂ := fun he => hi.not_mem₂ (.inr hy') (he ▸ hx₂)
    simp only [ren_insert, hne, ↓ reduceIte]
    exact h.jmp y t vs hy'

theorem EnvRel.bindJp
    {σ c₁ c₂ k₂ ρ₁ ρ₂ J₁ J₂} {j₁ j₂ : FVarId} (h : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂) (hi : AlphaInv σ c₁ c₂)
    (hj₁ : j₁ ∈ Code.binders c₁) (hj₂ : j₂ ∈ Code.binders c₂)
    (hfv : ∀ y, Code.fv k₂ y → Code.fv c₂ y) (hjfv : ∀ y, Code.jfv k₂ y → y ≠ j₂ → Code.jfv c₂ y)
    (X : Impure.Trace → List Val → Prop)
    : EnvRel (σ.insert j₂ j₁) k₂ ρ₁ ρ₂ (J₁.set j₁ X) (J₂.set j₂ X) := by
  refine ⟨fun y hy => ?_, fun y t vs hy => ?_⟩
  · have hy' := hfv y hy
    have hne : y ≠ j₂ := fun he => hi.not_mem₂ (.inl hy') (he ▸ hj₂)
    simp only [ren_insert, hne, ↓ reduceIte]
    exact h.val y hy'
  · rw [ren_insert]
    by_cases he : y = j₂
    · subst he; simp
    · simp only [he, ite_false]
      have hy' := hjfv y hy he
      rw [JEnv.set_ne _ _ (hi.ne₁ hj₁ (.inr hy')), JEnv.set_ne _ _ he]
      exact h.jmp y t vs hy'

theorem EnvRel.params
    {σ c₁ c₂ b₂ ρ₁ ρ₂ J₁ J₂} {ps₁ ps₂ : List (Param .impure)} {vs : List Val} {j₁ j₂ : FVarId}
    (h : EnvRel σ c₂ ρ₁ ρ₂ J₁ J₂) (hi : AlphaInv σ c₁ c₂) (hlen : ps₁.length = ps₂.length)
    (hvs : vs.length = ps₂.length) (hb₁ : (j₁ :: ps₁.map (·.fvarId)).Sublist (Code.binders c₁))
    (hb₂ : (j₂ :: ps₂.map (·.fvarId)).Sublist (Code.binders c₂))
    (hfv : ∀ y, Code.fv b₂ y → y ∉ ps₂.map (·.fvarId) → Code.fv c₂ y)
    (hjfv : ∀ y, Code.jfv b₂ y → Code.jfv c₂ y)
    (X : Impure.Trace → List Val → Prop)
    : EnvRel (insertParams σ ps₁ ps₂) b₂ (ρ₁.bindAll ps₁ vs) (ρ₂.bindAll ps₂ vs) (J₁.set j₁ X)
      (J₂.set j₂ X) := by
  have hn₁ := (hi.nodup₁.sublist hb₁)
  simp only [List.nodup_cons] at hn₁
  refine ⟨bindAll_insertParams hlen hvs hn₁.2 fun y hy hp => ?_, fun y t vs hy => ?_⟩
  · exact ⟨
      h.val y (hfv y hy hp),
      fun hm => hi.fresh y (.inl (hfv y hy hp)) (hb₁.subset (List.mem_cons_of_mem _ hm))
    ⟩
  · have hy' := hjfv y hy
    have hp : y ∉ ps₂.map (·.fvarId) := fun hm =>
      hi.not_mem₂ (.inr hy') (hb₂.subset (List.mem_cons_of_mem _ hm))
    have hne : y ≠ j₂ := fun he => hi.not_mem₂ (.inr hy') (hb₂.subset (he ▸ List.mem_cons_self))
    rw [ren_insertParams_of_not_mem hp,
      JEnv.set_ne _ _ (hi.ne₁ (hb₁.subset List.mem_cons_self) (.inr hy')), JEnv.set_ne _ _ hne]
    exact h.jmp y t vs hy'

/-! ## Atoms -/

theorem eqvFVar_eq {σ : FVarIdMap FVarId} {x₁ x₂ : FVarId} (h : (eqvFVar x₁ x₂).run σ = true)
    : x₁ = ren σ x₂ :=
  LawfulBEq.eq_of_beq h

theorem eqvType_scalarTy
    (hexpr : ExprEqvSpec) {σ : FVarIdMap FVarId} {e₁ e₂ : Expr} (h : (eqvType e₁ e₂).run σ = true)
    : ScalarTy.ofExpr? e₁ = ScalarTy.ofExpr? e₂ := by
  unfold eqvType at h
  split at h
  · rfl
  · rfl
  · rfl
  · exact hexpr.scalarTy _ _ h

theorem evalArg_of_eqvArg
    {σ : FVarIdMap FVarId} {ρ₁ ρ₂ : ValEnv} {a₁ a₂ : Arg .impure}
    (h : (eqvArg a₁ a₂).run σ = true) (hρ : ∀ y, a₂ = .fvar y → ρ₂ y = ρ₁ (ren σ y))
    : ρ₁.evalArg a₁ = ρ₂.evalArg a₂ := by
  unfold eqvArg at h
  split at h
  · next h' => nomatch h'
  · simp only [ValEnv.evalArg, eqvFVar_eq h, hρ _ rfl]
  · rfl
  · simp [id_pure] at h

theorem evalArgs_of_eqvArgs
    {σ : FVarIdMap FVarId} {ρ₁ ρ₂ : ValEnv} {as₁ as₂ : Array (Arg .impure)}
    (h : (eqvArgs as₁ as₂).run σ = true) (hρ : ∀ y, .fvar y ∈ as₂ → ρ₂ y = ρ₁ (ren σ y))
    : ρ₁.evalArgs as₁ = ρ₂.evalArgs as₂ := by
  rw [eqvArgs_run] at h
  rcases as₁ with ⟨l₁⟩
  rcases as₂ with ⟨l₂⟩
  simp only [ValEnv.evalArgs, List.mem_toArray] at h hρ ⊢
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a₁ l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons a₂ l₂ =>
      simp only [ListRel.cons_cons] at h
      rw [List.mapM_cons, List.mapM_cons, evalArg_of_eqvArg h.1 fun y hy => hρ y (by simp [hy]),
        ih l₂ h.2 fun y hy => hρ y (by simp [hy])]

theorem altRel_of_altEqvB {σ : FVarIdMap FVarId} {a b : Alt .impure} (h : altEqvB σ a b = true)
    : AltRel (fun _ k₁ k₂ => (eqv k₁ k₂).run σ = true) a b := by
  cases a <;> cases b <;> simp only [altEqvB, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  case ctorAlt.ctorAlt => exact h
  case default.default => exact h
  all_goals contradiction

theorem altsRel_of_listRel {σ : FVarIdMap FVarId}
    : {l₁ l₂ : List (Alt .impure)} → ListRel (fun a b => altEqvB σ a b = true) l₁ l₂
      → AltsRel (fun _ k₁ k₂ => (eqv k₁ k₂).run σ = true) l₁ l₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨altRel_of_altEqvB h.1, altsRel_of_listRel h.2⟩
  | [], _ :: _, h
  | _ :: _, [], h =>
    nomatch h

/-! ## Induction over an alpha equivalence -/

/-- Unfolds `eqv` at the head constructors of both codes. -/
macro "unfold_eqv" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    rw [eqv.eq_def] $[$loc]?
    simp only [andM_run, ReaderT.run_pure, id_pure, id_bool_eq, Bool.and_eq_true, beq_iff_eq,
      eqvFVar_run, withFVar_run, Bool.false_eq_true, true_and] $[$loc]?))

section Induction

variable
  {motive : (σ : FVarIdMap FVarId) → (c₁ c₂ : Code .impure) → (eqv c₁ c₂).run σ = true → Prop}
  (let_ : ∀ σ d₁ k₁ d₂ k₂ h,
    (eqvType d₁.type d₂.type).run σ = true → (eqvLetValue d₁.value d₂.value).run σ = true
      → ∀ hk : (eqv k₁ k₂).run (σ.insert d₂.fvarId d₁.fvarId) = true,
        motive _ k₁ k₂ hk → motive σ (.let d₁ k₁) (.let d₂ k₂) h)
  (jp : ∀ σ decl₁ k₁ decl₂ k₂ h,
    (eqvType decl₁.type decl₂.type).run σ = true
      → (withParams decl₁.params decl₂.params (eqv decl₁.value decl₂.value)).run σ = true
      → ∀ (hb : (eqv decl₁.value decl₂.value).run
            (insertParams σ decl₁.params.toList decl₂.params.toList)
          = true)
          (hk : (eqv k₁ k₂).run (σ.insert decl₂.fvarId decl₁.fvarId) = true),
        motive _ _ _ hb → motive _ k₁ k₂ hk → motive σ (.jp decl₁ k₁) (.jp decl₂ k₂) h)
  (cases : ∀ σ cs₁ cs₂ h,
    cs₁.typeName = cs₂.typeName → cs₁.discr = ren σ cs₂.discr
      → (eqvType cs₁.resultType cs₂.resultType).run σ = true
      → ListRel
        (fun a b => altEqvB σ a b = true)
        (sortAlts cs₁.alts).toList (sortAlts cs₂.alts).toList
      → (∀ a ∈ cs₁.alts, ∀ k₂ (hk : (eqv a.getCode k₂).run σ = true), motive σ a.getCode k₂ hk)
      → motive σ (.cases cs₁) (.cases cs₂) h)
  (jmp : ∀ σ j as₁ as₂ h,
    (eqvArgs as₁ as₂).run σ = true → motive σ (.jmp (ren σ j) as₁) (.jmp j as₂) h)
  (ret : ∀ σ x h, motive σ (.return (ren σ x)) (.return x) h)
  (unreach : ∀ σ t₁ t₂ h, (eqvType t₁ t₂).run σ = true → motive σ (.unreach t₁) (.unreach t₂) h)
  (oset : ∀ σ x i y₁ y₂ k₁ k₂ p₁ p₂ h,
    (eqvArg y₁ y₂).run σ = true
      → ∀ hk : (eqv k₁ k₂).run σ = true,
        motive σ k₁ k₂ hk → motive σ (.oset (ren σ x) i y₁ k₁ p₁) (.oset x i y₂ k₂ p₂) h)
  (uset : ∀ σ x i y k₁ k₂ p₁ p₂ h (hk : (eqv k₁ k₂).run σ = true),
    motive σ k₁ k₂ hk → motive σ (.uset (ren σ x) i (ren σ y) k₁ p₁) (.uset x i y k₂ p₂) h)
  (sset : ∀ σ x i o y t₁ t₂ k₁ k₂ p₁ p₂ h,
    (eqvType t₁ t₂).run σ = true
      → ∀ hk : (eqv k₁ k₂).run σ = true,
        motive σ k₁ k₂ hk
          → motive σ (.sset (ren σ x) i o (ren σ y) t₁ k₁ p₁) (.sset x i o y t₂ k₂ p₂) h)
  (setTag : ∀ σ x c k₁ k₂ p₁ p₂ h (hk : (eqv k₁ k₂).run σ = true),
    motive σ k₁ k₂ hk → motive σ (.setTag (ren σ x) c k₁ p₁) (.setTag x c k₂ p₂) h)
  (inc : ∀ σ x n c p k₁ k₂ p₁ p₂ h (hk : (eqv k₁ k₂).run σ = true),
    motive σ k₁ k₂ hk → motive σ (.inc (ren σ x) n c p k₁ p₁) (.inc x n c p k₂ p₂) h)
  (dec : ∀ σ x n c p o k₁ k₂ p₁ p₂ h (hk : (eqv k₁ k₂).run σ = true),
    motive σ k₁ k₂ hk → motive σ (.dec (ren σ x) n c p o k₁ p₁) (.dec x n c p o k₂ p₂) h)
  (del : ∀ σ x k₁ k₂ p₁ p₂ h (hk : (eqv k₁ k₂).run σ = true),
    motive σ k₁ k₂ hk → motive σ (.del (ren σ x) k₁ p₁) (.del x k₂ p₂) h)
  (letValues : ∀ σ ps₁ ps₂ f as₁ as₂ k₁ k₂ p₁ p₂ h,
    (eqvArgs as₁ as₂).run σ = true
      → (withParams ps₁ ps₂ (eqv k₁ k₂)).run σ = true
      → ∀ (hk : (eqv k₁ k₂).run (insertParams σ ps₁.toList ps₂.toList) = true),
        motive _ k₁ k₂ hk
          → motive σ (.letValues ps₁ f as₁ k₁ p₁) (.letValues ps₂ f as₂ k₂ p₂) h)
  (returnValues : ∀ σ as₁ as₂ p₁ p₂ h,
    (eqvArgs as₁ as₂).run σ = true
      → motive σ (.returnValues as₁ p₁) (.returnValues as₂ p₂) h)
include let_ jp cases jmp ret unreach oset uset sset setTag inc dec del letValues returnValues

/--
Induction over an alpha equivalence `h : (eqv c₁ c₂).run σ = true`, with one case per head
constructor. In the case of a `cases`, the induction hypothesis holds for every code that is
equivalent to an alternative.
-/
theorem eqv_induction {σ : FVarIdMap FVarId} {c₁ c₂ : Code .impure} (h : (eqv c₁ c₂).run σ = true)
    : motive σ c₁ c₂ h := by
  suffices ∀ n σ c₁ c₂ (h : (eqv c₁ c₂).run σ = true), sizeOf c₁ < n → motive σ c₁ c₂ h from
    this _ _ _ _ h (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ hn => absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro σ c₁ c₂ h hn
    replace ih {σ k₁ k₂} (hk : (eqv k₁ k₂).run σ = true) (hlt : sizeOf k₁ < sizeOf c₁) :=
      ih σ k₁ k₂ hk (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn))
    clear hn
    have h' := h
    cases c₁ <;> cases c₂ <;> unfold_eqv at h'
    case let.let => exact let_ _ _ _ _ _ h h'.1 h'.2.1 h'.2.2 (ih _ (by decreasing_tactic))
    case fun.fun hp _ _ _ => nomatch hp
    case jp.jp =>
      exact jp _ _ _ _ _ h h'.1 h'.2.1 (withParams_run h'.2.1).2 h'.2.2
        (ih _ (by decreasing_tactic)) (ih _ (by decreasing_tactic))
    case cases.cases =>
      exact cases _ _ _ h h'.1 h'.2.1 h'.2.2.1 (eqvAlts_run.1 h'.2.2.2) fun a ha k₂ hk =>
        ih hk (by decreasing_tactic)
    case jmp.jmp => obtain ⟨rfl, ha⟩ := h'; exact jmp _ _ _ _ h ha
    case return.return => subst h'; exact ret ..
    case unreach.unreach => exact unreach _ _ _ h h'
    case oset.oset =>
      obtain ⟨rfl, rfl, ha, hk⟩ := h'
      exact oset _ _ _ _ _ _ _ _ _ h ha hk (ih hk (by decreasing_tactic))
    case sset.sset =>
      obtain ⟨rfl, rfl, rfl, rfl, ht, hk⟩ := h'
      exact sset _ _ _ _ _ _ _ _ _ _ _ h ht hk (ih hk (by decreasing_tactic))
    case letValues.letValues =>
      obtain ⟨rfl, ha, hwp⟩ := h'
      exact letValues _ _ _ _ _ _ _ _ _ _ h ha hwp (withParams_run hwp).2
        (ih _ (by decreasing_tactic))
    case returnValues.returnValues =>
      exact returnValues _ _ _ _ _ h h'
    all_goals
      obtain ⟨rfl, h'⟩ := h'
      repeat obtain ⟨rfl, h'⟩ := h'
      first
      | exact uset _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact setTag _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact inc _ _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact dec _ _ _ _ _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))
      | exact del _ _ _ _ _ _ h h' (ih h' (by decreasing_tactic))

end Induction

/-! ## Reflexivity -/

theorem ren_insert_self {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y) (x y : FVarId)
    : ren (σ.insert x x) y = y := by
  rw [ren_insert]; split <;> simp_all

theorem eqvType_refl (hexpr : ExprEqvSpec) {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y) (e : Expr)
    : (eqvType e e).run σ = true := by
  induction e with
  | app f a ihf iha => simp only [eqvType, andM_run, ihf, iha]; rfl
  | fvar x => simp [eqvType, hσ]
  | forallE _ d b _ ihd ihb => simp only [eqvType, andM_run, ihd, ihb]; rfl
  | _ => unfold eqvType; exact hexpr.refl _

theorem eqvArgs_refl {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y) (as : Array (Arg .impure))
    : (eqvArgs as as).run σ = true := by
  rw [eqvArgs_run]
  rcases as with ⟨l⟩
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine ⟨?_, ih⟩
    cases a with
    | erased => rfl
    | fvar x => simp [eqvArg, hσ]
    | type _ h => nomatch h

theorem eqvArg_refl {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y) (a : Arg .impure)
    : (eqvArg a a).run σ = true := by
  cases a with
  | erased => rfl
  | fvar x => simp [eqvArg, hσ]
  | type _ h => nomatch h

theorem ListRel.refl_of_mem {R : α → α → Prop} : {l : List α} → (∀ a ∈ l, R a a) → ListRel R l l
  | [], _ => trivial
  | _ :: _, h =>
    ⟨h _ List.mem_cons_self, ListRel.refl_of_mem fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem altEqvB_self
    {σ : FVarIdMap FVarId} (a : Alt .impure) (h : (eqv a.getCode a.getCode).run σ = true)
    : altEqvB σ a a = true := by
  cases a with
  | ctorAlt i k => simpa [altEqvB, Alt.getCode] using h
  | default k => simpa [altEqvB, Alt.getCode] using h
  | alt _ _ _ h => nomatch h

theorem eqvLetValue_refl
    (hexpr : ExprEqvSpec) {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y) (v : LetValue .impure)
    : (eqvLetValue v v).run σ = true := by
  cases v <;> simp [eqvLetValue, hσ, eqvArgs_refl hσ, eqvType_refl hexpr hσ, id_pure, id_bool_eq]
  rename_i h
  nomatch h

theorem withParams_refl
    {σ : FVarIdMap FVarId} (hσ : ∀ y, ren σ y = y)
    (hexpr : ExprEqvSpec) (ps : Array (Param .impure))
    (x : EqvM Bool) (hx : ∀ σ' : FVarIdMap FVarId, (∀ y, ren σ' y = y) → x.run σ' = true)
    : (withParams ps ps x).run σ = true := by
  unfold withParams
  split
  case isFalse h => exact absurd rfl h
  suffices ∀ i σ, (∀ y, ren σ y = y) → (withParams.go ps ps x rfl i).run σ = true from this 0 σ hσ
  intro i
  induction i using withParams.go.induct ps ps rfl with
  | case1 i h₁ h₂ ih =>
    intro σ hσ
    rw [withParams.go.eq_def]
    simp only [h₁, ↓ reduceDIte]
    rw [ReaderT.run_bind, id_bind, eqvType_refl hexpr hσ]
    exact ih _ (ren_insert_self hσ _)
  | case2 i h₁ =>
    intro σ hσ
    rw [withParams.go.eq_def]
    simp only [h₁, ↓ reduceDIte]
    exact hx σ hσ

theorem eqv_refl
    (hexpr : ExprEqvSpec) (c : Code .impure) (σ : FVarIdMap FVarId) (hσ : ∀ y, ren σ y = y)
    : (eqv c c).run σ = true := by
  cases c <;> rw [eqv.eq_def]
    <;> simp only [andM_run, ReaderT.run_pure, id_pure, id_bool_eq, Bool.and_eq_true, beq_iff_eq,
      eqvFVar_run, withFVar_run, hσ, true_and]
  case «let» decl k =>
    exact ⟨
      eqvType_refl hexpr hσ _,
      eqvLetValue_refl hexpr hσ _,
      eqv_refl hexpr k _ (ren_insert_self hσ _)
    ⟩
  case jp decl k =>
    exact ⟨
      eqvType_refl hexpr hσ _,
      withParams_refl hσ hexpr _ _ fun σ' hσ' => eqv_refl hexpr decl.value σ' hσ',
      eqv_refl hexpr k _ (ren_insert_self hσ _)
    ⟩
  case «fun» h => nomatch h
  case jmp => exact eqvArgs_refl hσ _
  case unreach => exact eqvType_refl hexpr hσ _
  case oset y k _ => exact ⟨eqvArg_refl hσ y, eqv_refl hexpr k σ hσ⟩
  case sset k _ => exact ⟨eqvType_refl hexpr hσ _, eqv_refl hexpr k σ hσ⟩
  case uset | setTag | inc | dec | del => exact eqv_refl hexpr _ σ hσ
  case letValues ps _ as k _ =>
    exact ⟨eqvArgs_refl hσ as, withParams_refl hσ hexpr ps _ fun σ' hσ' => eqv_refl hexpr k σ' hσ'⟩
  case returnValues as _ => exact eqvArgs_refl hσ as
  case cases cs =>
    refine ⟨eqvType_refl hexpr hσ _, ?_⟩
    rw [eqvAlts_run]
    refine ListRel.refl_of_mem fun a ha => altEqvB_self a ?_
    have : a ∈ cs.alts := by simpa using (sortAlts_perm cs.alts).mem_iff.1 ha
    exact eqv_refl hexpr a.getCode σ hσ
termination_by sizeOf c

theorem ListRel.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b)
    : ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ → ListRel S l₁ l₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, hr => ⟨h _ _ hr.1, ListRel.imp h hr.2⟩
  | [], _ :: _, hr
  | _ :: _, [], hr =>
    hr.elim

theorem ListRel.append_singleton
    {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : ListRel R l₁ l₂) (hab : R a b)
    : ListRel R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons x l₁ ih => cases l₂ <;> simp_all

theorem ListRel.exists_of_mem_right
    {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : ListRel R l₁ l₂) {b : β} (hb : b ∈ l₂)
    : ∃ a ∈ l₁, R a b := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp at hb
    | cons => exact h.elim
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact h.elim
    | cons b' l₂ =>
      obtain ⟨h₁, h₂⟩ := h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨a, List.mem_cons_self, h₁⟩
      · grind

theorem ListRel.exists_of_mem_left {R : α → β → Prop}
    : ∀ {l₁ : List α} {l₂ : List β}, ListRel R l₁ l₂ → ∀ {a}, a ∈ l₁ → ∃ b ∈ l₂, R a b
  | [], [], _, _, ha => by cases ha
  | _ :: _, _ :: _, ⟨h₁, h₂⟩, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h₁⟩
    · obtain ⟨b, hb, hr⟩ := h₂.exists_of_mem_left ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
  | [], _ :: _, h, _, _
  | _ :: _, [], h, _, _ =>
    h.elim

theorem ListRel.exists_of_mem_array
    {R : α → β → Prop} {as : Array α} {bs : Array β} (h : ListRel R as.toList bs.toList)
    {b : β} (hb : b ∈ bs)
    : ∃ a ∈ as, R a b := by
  obtain ⟨a, ha, hr⟩ := h.exists_of_mem_right (by simpa using hb)
  exact ⟨a, by simpa using ha, hr⟩

theorem ListRel.map_eq {R : α → β → Prop} {f : β → γ} {g : α → γ} (hR : ∀ a b, R a b → f b = g a)
    : {l₁ : List α} → {l₂ : List β} → ListRel R l₁ l₂ → l₂.map f = l₁.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.map_cons, hR _ _ h.1, h.2.map_eq hR]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

end Lean.Compiler.LCNF.AlphaEqv

namespace Lean.Compiler.LCNF.Sem

open AlphaEqv

theorem Code.alphaEqv_refl (hexpr : ExprEqvSpec) (c : Code .impure) : Code.alphaEqv c c = true :=
  AlphaEqv.eqv_refl hexpr c {} AlphaEqv.ren_empty

end Lean.Compiler.LCNF.Sem
