module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Attach
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExpandResetReuse.Spec
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Impure.Value
import all Lean.Compiler.LCNF.Basic

/-!
The Impure-level values of the sets that follow a `reuse` (`applySets`): sets on pairwise disjoint
parts commute, a set that stores a field back into the object it was read from changes nothing, and
sets on two values that differ only in parts that later sets write keep them so (`PendRel`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open ImpureType Sem
open Sem.Impure

/-- The operand variable written by a `uset` or `sset` declaration, if applicable. -/
def opnd : CodeDecl .impure → Option FVarId
  | .uset _ _ y _ | .sset _ _ _ y _ _ => some y
  | _ => none

/-- The slot of a `uset`. -/
def uslot : CodeDecl .impure → Option Nat
  | .uset _ i _ _ => some i
  | _ => none

/-- The byte range of an `sset`, as in `Code.setsAfter`. -/
def srange : CodeDecl .impure → Option (Nat × Nat)
  | .sset _ _ off _ ty _ => some (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
  | _ => none

/-- A `uset` or `sset` applied to `v`, with its operand read from `ρ`. -/
def setStep (ρ : ValEnv) (v : Val) : CodeDecl .impure → Option Val
  | .uset _ i y _ =>
    match ρ y with
    | some yv => v.setUSize? i yv
    | none => none
  | .sset _ n off y ty _ =>
    match ρ y, ScalarTy.ofExpr? ty with
    | some yv, some t => v.setScalar? n off t yv
    | _, _ => none
  | _ => none

def applySets (ρ : ValEnv) : Val → List (CodeDecl .impure) → Option Val
  | v, [] => some v
  | v, d :: ds =>
    match setStep ρ v d with
    | some v' => applySets ρ v' ds
    | none => none

theorem applySets_append (ρ : ValEnv)
    : ∀ (v : Val) (ds₁ ds₂ : List (CodeDecl .impure)),
      applySets ρ v (ds₁ ++ ds₂) = (applySets ρ v ds₁).bind (applySets ρ · ds₂)
  | v, [], _ => rfl
  | v, d :: ds₁, ds₂ => by
    simp only [List.cons_append, applySets]
    split
    · exact applySets_append ρ _ ds₁ ds₂
    · rfl

/-! ## Constructor values -/

theorem setUSize?_eq_some {v yv v' : Val} {i : Nat}
    : v.setUSize? i yv = some v'
      ↔ ∃ c u,
        v = .ctor c ∧ yv = .scalar ⟨.usize, u⟩ ∧ c.objs.length ≤ i
          ∧ i - c.objs.length < c.usizes.length
          ∧ v' = .ctor { c with usizes := c.usizes.set (i - c.objs.length) (some u) } := by
  constructor
  · intro h
    unfold Val.setUSize? at h
    split at h
    · grind
    · cases h
  · rintro ⟨c, u, rfl, rfl, h1, h2, rfl⟩
    simp [Val.setUSize?, h1, h2]

theorem setScalar?_eq_some {v yv v' : Val} {n off : Nat} {t : ScalarTy}
    : v.setScalar? n off t yv = some v'
      ↔ ∃ c sv,
        v = .ctor c ∧ yv = .scalar sv ∧ n = c.objs.length + c.usizes.length
          ∧ off + t.bytes ≤ c.scalars.size ∧ sv.1 = t
          ∧ v' = .ctor { c with scalars := c.scalars.write off sv } := by
  constructor
  · intro h
    unfold Val.setScalar? at h
    split at h
    · grind
    · cases h
  · rintro ⟨c, sv, rfl, rfl, h1, h2, h3, rfl⟩
    simp [Val.setScalar?, h1, h2, h3]

theorem setStep_uset
    {ρ : ValEnv} {v v' : Val} {x : FVarId} {i : Nat} {y : FVarId}
    {h : Purity.impure = Purity.impure}
    : setStep ρ v (.uset x i y h) = some v' ↔ ∃ yv, ρ y = some yv ∧ v.setUSize? i yv = some v' := by
  grind [setStep]

theorem setStep_sset
    {ρ : ValEnv} {v v' : Val} {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr}
    {h : Purity.impure = Purity.impure}
    : setStep ρ v (.sset x n off y ty h) = some v'
      ↔ ∃ yv t,
        ρ y = some yv ∧ ScalarTy.ofExpr? ty = some t ∧ v.setScalar? n off t yv = some v' := by
  grind [setStep]

theorem setStep_ctor {ρ : ValEnv} {v v' : Val} {d : CodeDecl .impure} (h : setStep ρ v d = some v')
    : ∃ c,
      v = .ctor c
        ∧ ∃ us sc,
          v' = .ctor { c with usizes := us, scalars := sc } ∧ us.length = c.usizes.length
            ∧ sc.size = c.scalars.size := by
  cases d with
  | uset x i y _ =>
    obtain ⟨yv, -, hs⟩ := setStep_uset.1 h
    obtain ⟨c, u, rfl, rfl, -, -, rfl⟩ := setUSize?_eq_some.1 hs
    exact ⟨_, rfl, _, _, rfl, by simp, rfl⟩
  | sset x n off y ty _ =>
    obtain ⟨yv, t, -, -, hs⟩ := setStep_sset.1 h
    obtain ⟨c, sv, rfl, rfl, -, -, -, rfl⟩ := setScalar?_eq_some.1 hs
    exact ⟨_, rfl, _, _, rfl, rfl, by simp⟩
  | _ => simp [setStep] at h

/-! ## The scalar area -/

theorem ScalarArea.write_self
    {m : ScalarArea} {off : Nat} {sv : ScalarVal} (hwf : m.WF) (hm : m.entries off = some sv)
    : m.write off sv = m := by
  ext1
  · rfl
  funext o
  simp only [ScalarArea.write]
  by_cases ho : o = off
  · subst ho; simp [hm]
  · simp only [ho, ite_false]
    cases h : m.entries o with
    | none => rfl
    | some w =>
      have := hwf.2 o off w sv h hm ho
      simp [this]

theorem ScalarArea.write_comm
    (m : ScalarArea)
    {o₁ o₂ : Nat} {v₁ v₂ : ScalarVal} (h : o₁ + v₁.1.bytes ≤ o₂ ∨ o₂ + v₂.1.bytes ≤ o₁)
    : (m.write o₁ v₁).write o₂ v₂ = (m.write o₂ v₂).write o₁ v₁ := by
  have hb₁ := ScalarTy.bytes_pos v₁.1
  have hb₂ := ScalarTy.bytes_pos v₂.1
  have hne : o₁ ≠ o₂ := by omega
  ext1
  · rfl
  funext o
  simp only [ScalarArea.write]
  by_cases h₁ : o = o₁ <;> by_cases h₂ : o = o₂
  · omega
  · subst h₁; simp only [ite_true, h₂, ite_false]; split <;> simp_all <;> omega
  · subst h₂; simp only [ite_true, h₁, ite_false]; split <;> simp_all <;> omega
  · grind

/-! ## Commuting sets -/

/-- A `uset` or `sset`. -/
def IsUS : CodeDecl .impure → Prop
  | .uset .. | .sset .. => True
  | _ => False

/-- Two sets write different slots and disjoint byte ranges. -/
def Disj (d₁ d₂ : CodeDecl .impure) : Prop :=
  (∀ i j, uslot d₁ = some i → uslot d₂ = some j → i ≠ j)
    ∧ (∀ a b, srange d₁ = some a → srange d₂ = some b → a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1)

theorem Disj.symm {d₁ d₂ : CodeDecl .impure} (h : Disj d₁ d₂) : Disj d₂ d₁ :=
  ⟨fun i j h₁ h₂ => (h.1 j i h₂ h₁).symm, fun a b h₁ h₂ => (h.2 b a h₂ h₁).symm⟩

theorem applySets_cons (ρ : ValEnv) (v : Val) (d : CodeDecl .impure) (ds : List (CodeDecl .impure))
    : applySets ρ v (d :: ds) = (setStep ρ v d).bind (applySets ρ · ds) := by
  simp only [applySets]; cases setStep ρ v d <;> rfl

theorem setStep_comm
    {ρ : ValEnv} {d₁ d₂ : CodeDecl .impure} (hd : Disj d₁ d₂) (h₁ : IsUS d₁) (h₂ : IsUS d₂)
    (v : Val)
    : (setStep ρ v d₁).bind (setStep ρ · d₂) = (setStep ρ v d₂).bind (setStep ρ · d₁) := by
  apply Option.ext
  intro w
  simp only [Option.bind_eq_some_iff]
  cases d₁ <;> cases d₂ <;> simp only [IsUS] at h₁ h₂
  · rename_i x₁ i₁ y₁ _ x₂ i₂ y₂ _
    have hij : i₁ ≠ i₂ := hd.1 i₁ i₂ rfl rfl
    constructor <;> rintro ⟨v₁, hs₁, hs₂⟩
    all_goals
      obtain ⟨yv₁, hy₁, hs₁⟩ := setStep_uset.1 hs₁
      obtain ⟨c, u₁, rfl, rfl, ha₁, hb₁, rfl⟩ := setUSize?_eq_some.1 hs₁
      obtain ⟨yv₂, hy₂, hs₂⟩ := setStep_uset.1 hs₂
      obtain ⟨c', u₂, he, rfl, ha₂, hb₂, rfl⟩ := setUSize?_eq_some.1 hs₂
      cases he
      simp only [List.length_set] at ha₂ hb₂
      refine ⟨
        _,
        setStep_uset.2 ⟨_, hy₂, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₂, hb₂, rfl⟩⟩,
        setStep_uset.2 ⟨_, hy₁, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₁, by simpa using hb₁, ?_⟩⟩
      ⟩
      simp only
      rw [List.set_comm _ _ (by omega)]
  · rename_i x₁ i₁ y₁ _ x₂ n₂ o₂ y₂ ty₂ _
    constructor <;> rintro ⟨v₁, hs₁, hs₂⟩
    · obtain ⟨yv₁, hy₁, hs₁⟩ := setStep_uset.1 hs₁
      obtain ⟨c, u₁, rfl, rfl, ha₁, hb₁, rfl⟩ := setUSize?_eq_some.1 hs₁
      obtain ⟨yv₂, t, hy₂, ht, hs₂⟩ := setStep_sset.1 hs₂
      obtain ⟨c', sv, he, rfl, hn, hoff, hst, rfl⟩ := setScalar?_eq_some.1 hs₂
      cases he
      exact ⟨
        _,
        setStep_sset.2
          ⟨_, _, hy₂, ht, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, by simpa using hn, hoff, hst, rfl⟩⟩,
        setStep_uset.2 ⟨_, hy₁, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₁, hb₁, rfl⟩⟩
      ⟩
    · obtain ⟨yv₂, t, hy₂, ht, hs₁⟩ := setStep_sset.1 hs₁
      obtain ⟨c, sv, rfl, rfl, hn, hoff, hst, rfl⟩ := setScalar?_eq_some.1 hs₁
      obtain ⟨yv₁, hy₁, hs₂⟩ := setStep_uset.1 hs₂
      obtain ⟨c', u₁, he, rfl, ha₁, hb₁, rfl⟩ := setUSize?_eq_some.1 hs₂
      cases he
      exact ⟨
        _,
        setStep_uset.2 ⟨_, hy₁, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₁, hb₁, rfl⟩⟩,
        setStep_sset.2
          ⟨_, _, hy₂, ht, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, by simpa using hn, hoff, hst, rfl⟩⟩
      ⟩
  · rename_i x₂ n₂ o₂ y₂ ty₂ _ x₁ i₁ y₁ _
    constructor <;> rintro ⟨v₁, hs₁, hs₂⟩
    · obtain ⟨yv₂, t, hy₂, ht, hs₁⟩ := setStep_sset.1 hs₁
      obtain ⟨c, sv, rfl, rfl, hn, hoff, hst, rfl⟩ := setScalar?_eq_some.1 hs₁
      obtain ⟨yv₁, hy₁, hs₂⟩ := setStep_uset.1 hs₂
      obtain ⟨c', u₁, he, rfl, ha₁, hb₁, rfl⟩ := setUSize?_eq_some.1 hs₂
      cases he
      exact ⟨
        _,
        setStep_uset.2 ⟨_, hy₁, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₁, hb₁, rfl⟩⟩,
        setStep_sset.2
          ⟨_, _, hy₂, ht, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, by simpa using hn, hoff, hst, rfl⟩⟩
      ⟩
    · obtain ⟨yv₁, hy₁, hs₁⟩ := setStep_uset.1 hs₁
      obtain ⟨c, u₁, rfl, rfl, ha₁, hb₁, rfl⟩ := setUSize?_eq_some.1 hs₁
      obtain ⟨yv₂, t, hy₂, ht, hs₂⟩ := setStep_sset.1 hs₂
      obtain ⟨c', sv, he, rfl, hn, hoff, hst, rfl⟩ := setScalar?_eq_some.1 hs₂
      cases he
      exact ⟨
        _,
        setStep_sset.2
          ⟨_, _, hy₂, ht, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, by simpa using hn, hoff, hst, rfl⟩⟩,
        setStep_uset.2 ⟨_, hy₁, setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha₁, hb₁, rfl⟩⟩
      ⟩
  · rename_i x₁ n₁ o₁ y₁ ty₁ _ x₂ n₂ o₂ y₂ ty₂ _
    constructor <;> rintro ⟨v₁, hs₁, hs₂⟩
    all_goals
      obtain ⟨yv₁, t₁, hy₁, ht₁, hs₁⟩ := setStep_sset.1 hs₁
      obtain ⟨c, sv₁, rfl, rfl, hn₁, hoff₁, hst₁, rfl⟩ := setScalar?_eq_some.1 hs₁
      obtain ⟨yv₂, t₂, hy₂, ht₂, hs₂⟩ := setStep_sset.1 hs₂
      obtain ⟨c', sv₂, he, rfl, hn₂, hoff₂, hst₂, rfl⟩ := setScalar?_eq_some.1 hs₂
      cases he
      refine ⟨
        _,
        setStep_sset.2
          ⟨_, _, hy₂, ht₂, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, hn₂, hoff₂, hst₂, rfl⟩⟩,
        setStep_sset.2 ⟨_, _, hy₁, ht₁, setScalar?_eq_some.2 ⟨_, _, rfl, rfl, hn₁, hoff₁, hst₁, ?_⟩⟩
      ⟩
      have hdj := hd.2 _ _ rfl rfl
      simp only [ht₁, ht₂, Option.elim] at hdj
      subst hst₁ hst₂
      first
      | rw [ScalarArea.write_comm c.scalars hdj]
      | rw [ScalarArea.write_comm c.scalars hdj.symm]

theorem applySets_perm {ρ : ValEnv} {l l' : List (CodeDecl .impure)} (hp : l.Perm l')
    : (∀ d ∈ l, IsUS d) → l.Pairwise Disj → ∀ v, applySets ρ v l = applySets ρ v l' := by
  induction hp with
  | nil => intros; rfl
  | cons x _ ih =>
    intro hus hpw v
    rw [applySets_cons, applySets_cons]
    congr 1
    funext v'
    exact ih (fun d hd => hus d (List.mem_cons_of_mem _ hd)) (List.pairwise_cons.1 hpw).2 v'
  | swap x y l =>
    intro hus hpw v
    simp only [applySets_cons]
    have hc :=
      setStep_comm (ρ := ρ) ((List.pairwise_cons.1 hpw).1 x List.mem_cons_self)
        (hus y List.mem_cons_self) (hus x (List.mem_cons_of_mem _ List.mem_cons_self)) v
    calc
      (setStep ρ v y).bind (fun v' => (setStep ρ v' x).bind (applySets ρ · l))
        = ((setStep ρ v y).bind (setStep ρ · x)).bind (applySets ρ · l) := by rw [Option.bind_assoc]
      _ = ((setStep ρ v x).bind (setStep ρ · y)).bind (applySets ρ · l) := by rw [hc]
      _ = _ := by rw [Option.bind_assoc]
  | trans h₁ _ ih₁ ih₂ =>
    intro hus hpw v
    rw [ih₁ hus hpw v]
    exact ih₂ (fun d hd => hus d (h₁.mem_iff.2 hd)) (hpw.perm h₁ Disj.symm) v

/-! ## Sets that change nothing -/

/-- Sets that change nothing. -/
theorem applySets_id {ρ : ValEnv} {v : Val}
    : ∀ (ds : List (CodeDecl .impure)) (v' : Val),
      (∀ d ∈ ds, ∀ v'', setStep ρ v d = some v'' → v'' = v) → applySets ρ v ds = some v' → v' = v
  | [], _, _, h => by simp only [applySets, Option.some.injEq] at h; exact h.symm
  | d :: ds, v', hd, h => by
    rw [applySets_cons] at h
    obtain ⟨v₁, hv₁, h⟩ := Option.bind_eq_some_iff.1 h
    rw [hd d List.mem_cons_self v₁ hv₁] at h
    exact applySets_id ds v' (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) h

theorem setStep_uset_self
    {ρ : ValEnv} {c : Ctor} {x : FVarId} {i : Nat} {y : FVarId} {h : Purity.impure = Purity.impure}
    {u : USizeVal}
    (hy : ρ y = some (.scalar ⟨.usize, u⟩)) (hu : c.usizes[i - c.objs.length]? = some (some u))
    : ∀ v'', setStep ρ (.ctor c) (.uset x i y h) = some v'' → v'' = .ctor c := by
  intro v'' hs
  obtain ⟨yv, hy', hs⟩ := setStep_uset.1 hs
  rw [hy] at hy'
  cases hy'
  obtain ⟨c', u', he, he', -, hb, rfl⟩ := setUSize?_eq_some.1 hs
  cases he
  simp only [Val.scalar.injEq] at he'
  cases he'
  have : c.usizes[i - c.objs.length] = some u := by simpa [List.getElem?_eq_getElem hb] using hu
  rw [← this, List.set_getElem_self, Ctor.eta]

theorem setStep_sset_self
    {ρ : ValEnv} {c : Ctor} {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr}
    {h : Purity.impure = Purity.impure} {sv : ScalarVal}
    (hy : ρ y = some (.scalar sv)) (hm : c.scalars.entries off = some sv) (hwf : c.scalars.WF)
    : ∀ v'', setStep ρ (.ctor c) (.sset x n off y ty h) = some v'' → v'' = .ctor c := by
  intro v'' hs
  obtain ⟨yv, t, hy', ht, hs⟩ := setStep_sset.1 hs
  rw [hy] at hy'
  cases hy'
  obtain ⟨c', sv', he, he', -, -, -, rfl⟩ := setScalar?_eq_some.1 hs
  cases he
  simp only [Val.scalar.injEq] at he'
  subst he'
  rw [ScalarArea.write_self hwf hm, Ctor.eta]

/-! ## The sets after a `reuse` -/

/-- The slot of an `oset` or `uset`, as in `Code.setsAfter`. -/
def ouslot : CodeDecl .impure → Option Nat
  | .oset _ i _ _ | .uset _ i _ _ => some i
  | _ => none

theorem ouslot_of_us {d : CodeDecl .impure} (h : IsUS d) : ouslot d = uslot d := by
  cases d <;> simp_all [IsUS, ouslot, uslot]

theorem collectGoF_after (r : FVarId)
    : ∀ (k : Code .impure) (acc : Array (CodeDecl .impure)),
      (collectGoF r acc k).1.toList.filterMap ouslot
          = acc.toList.filterMap ouslot ++ (Code.setsAfter r k).1
        ∧ (collectGoF r acc k).1.toList.filterMap srange
          = acc.toList.filterMap srange ++ (Code.setsAfter r k).2
  | .oset x i _ k' h, acc
  | .uset x i _ k' h, acc
  | .sset x i _ _ _ k' h, acc => by
    simp only [collectGoF, Code.setsAfter]
    by_cases hx : x = r
    · subst hx
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
      obtain ⟨h1, h2⟩ := collectGoF_after x k' (acc.push _)
      rw [h1, h2]
      simp [Code.toCodeDecl!, ouslot, srange]
    · grind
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
  | .fun .., _ => by
    simp [collectGoF, Code.setsAfter]

theorem filterMap_ouslot {l : List (CodeDecl .impure)} (hl : ∀ d ∈ l, IsUS d)
    : l.filterMap ouslot = l.filterMap uslot := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [List.filterMap_cons, ouslot_of_us (hl d List.mem_cons_self),
      ih fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')]

/-- The sets directly after a `reuse` on distinct slots and disjoint byte ranges commute. -/
theorem disj_of
    {r : FVarId} {k : Code .impure} {sets : Array (CodeDecl .impure)} {k₀ : Code .impure}
    (hcol : collectF r k = (sets, k₀)) (hnd : (Code.setsAfter r k).1.Nodup)
    (hdj : (Code.setsAfter r k).2.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1))
    (hus : ∀ d ∈ sets.toList, IsUS d)
    : sets.toList.Pairwise Disj := by
  obtain ⟨h1, h2⟩ := collectGoF_after r k #[]
  simp only [collectF] at hcol
  rw [hcol] at h1 h2
  simp only [List.filterMap_nil, List.nil_append] at h1 h2
  rw [filterMap_ouslot hus] at h1
  rw [← h1] at hnd
  rw [← h2] at hdj
  have hp1 := List.pairwise_filterMap.1 hnd
  have hp2 := List.pairwise_filterMap.1 hdj
  exact (hp1.and hp2).imp fun ⟨ha, hb⟩ =>
    ⟨fun i j hi hj => ha i hi j hj, fun a b h₁ h₂ => hb a h₁ b h₂⟩

/-- On the cold path of a `reuse`, the self sets and then the necessary sets give the same value. -/
theorem applySets_partition
    {ρ : ValEnv} {ds : List (CodeDecl .impure)} (hus : ∀ d ∈ ds, IsUS d) (hpw : ds.Pairwise Disj)
    (p : CodeDecl .impure → Bool)
    {v vf : Val} (h : applySets ρ v ds = some vf)
    : ∃ vc,
      applySets ρ v (ds.filter p) = some vc
        ∧ applySets ρ vc (ds.filter (fun d => ! p d)) = some vf := by
  have hperm := List.filter_append_perm p ds
  rw [applySets_perm hperm.symm hus hpw v, applySets_append] at h
  exact Option.bind_eq_some_iff.1 h

/-! ## Values that later sets complete -/

/--
`w` agrees with `v` except in the `usize` slots `S.1` and in the scalar bytes that overlap the
ranges `S.2`, where `v` holds nothing.
-/
def PendRel (S : List Nat × List (Nat × Nat)) (v w : Val) : Prop :=
  v = w
    ∨ ∃ c us sc,
      v = .ctor c ∧ w = .ctor { c with usizes := us, scalars := sc } ∧ c.usizes.length = us.length
        ∧ c.scalars.size = sc.size ∧ (∀ j, c.usizes[j]? ≠ us[j]? → c.objs.length + j ∈ S.1)
        ∧ ∀ o,
          c.scalars.entries o ≠ sc.entries o
            → c.scalars.entries o = none
              ∧ ∃ w, sc.entries o = some w ∧ ∃ a ∈ S.2, ¬(o + w.1.bytes ≤ a.1 ∨ a.1 + a.2 ≤ o)

theorem PendRel.refl (S : List Nat × List (Nat × Nat)) (v : Val) : PendRel S v v := .inl rfl

theorem PendRel.nil {v w : Val} (h : PendRel ([], []) v w) : v = w := by
  rcases h with h | ⟨c, us, sc, rfl, rfl, hl, hsz, hu, hs⟩
  · exact h
  · have h1 : c.usizes = us :=
      List.ext_getElem? fun j => Classical.byContradiction fun hne => by simpa using hu j hne
    have h2 : c.scalars = sc :=
      ScalarArea.ext hsz <| funext fun o =>
        Classical.byContradiction fun hne => by obtain ⟨-, w, -, a, ha, -⟩ := hs o hne; simp at ha
    rw [← h1, ← h2, Ctor.eta]

theorem PendRel.uset
    {S₁ : List Nat} {S₂ : List (Nat × Nat)} {i : Nat} {v w yv v' : Val}
    (h : PendRel (i :: S₁, S₂) v w) (hs : v.setUSize? i yv = some v')
    : ∃ w', w.setUSize? i yv = some w' ∧ PendRel (S₁, S₂) v' w' := by
  rcases h with rfl | ⟨c, us, sc, rfl, rfl, hl, hsz, hu, hsc⟩
  · exact ⟨v', hs, .refl _ _⟩
  · obtain ⟨c', u, he, rfl, ha, hb, rfl⟩ := setUSize?_eq_some.1 hs
    cases he
    refine ⟨
      _,
      setUSize?_eq_some.2 ⟨_, _, rfl, rfl, ha, hl ▸ hb, rfl⟩,
      .inr ⟨_, _, _, rfl, rfl, by simpa using hl, hsz, fun j hj => ?_, hsc⟩
    ⟩
    have hja : i - c.objs.length ≠ j := by grind
    simp only [List.getElem?_set, hja, ite_false] at hj
    rcases List.mem_cons.1 (hu j hj) with h | h
    · omega
    · exact h

theorem PendRel.sset
    {S₁ : List Nat} {S₂ : List (Nat × Nat)} {n off : Nat} {t : ScalarTy} {v w yv v' : Val}
    (h : PendRel (S₁, (off, t.bytes) :: S₂) v w) (hs : v.setScalar? n off t yv = some v')
    : ∃ w', w.setScalar? n off t yv = some w' ∧ PendRel (S₁, S₂) v' w' := by
  rcases h with rfl | ⟨c, us, sc, rfl, rfl, hl, hsz, hu, hsc⟩
  · exact ⟨v', hs, .refl _ _⟩
  · obtain ⟨c', sv, he, rfl, hn, hoff, hst, rfl⟩ := setScalar?_eq_some.1 hs
    cases he
    refine ⟨
      _,
      setScalar?_eq_some.2 ⟨_, _, rfl, rfl, hl ▸ hn, hsz ▸ hoff, hst, rfl⟩,
      .inr ⟨_, _, _, rfl, rfl, hl, by simpa using hsz, hu, fun o ho => ?_⟩
    ⟩
    have hoo : o ≠ off := by rintro rfl; simp [ScalarArea.write] at ho
    have hne : c.scalars.entries o ≠ sc.entries o := fun he =>
      ho (by simp [ScalarArea.write, hoo, he])
    obtain ⟨h1, w, h2, a, ha, hov⟩ := hsc o hne
    have hkeep : o + w.1.bytes ≤ off ∨ off + sv.1.bytes ≤ o :=
      Classical.byContradiction fun hc => ho (by simp [ScalarArea.write, hoo, h1, h2, hc])
    refine ⟨by simp [ScalarArea.write, hoo, h1], w, by simp [ScalarArea.write, hoo, h2, hkeep], ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · subst hst; simp only at hov; omega
    · exact ⟨a, ha, hov⟩

/-- Sets on two related values keep them related, with the written parts no longer pending. -/
theorem PendRel.sets {ρ : ValEnv} {S : List Nat × List (Nat × Nat)}
    : ∀ (ds : List (CodeDecl .impure)) {v w v' : Val},
      (∀ d ∈ ds, IsUS d) → PendRel (ds.filterMap uslot ++ S.1, ds.filterMap srange ++ S.2) v w
        → applySets ρ v ds = some v'
        → ∃ w', applySets ρ w ds = some w' ∧ PendRel S v' w'
  | [], _, _, _, _, h, ha => by
    simp only [applySets, Option.some.injEq] at ha; subst ha; exact ⟨_, rfl, by simpa using h⟩
  | d :: ds, v, w, v', hus, h, ha => by
    rw [applySets_cons] at ha ⊢
    obtain ⟨v₁, hv₁, ha₁⟩ := Option.bind_eq_some_iff.1 ha
    have hus' : ∀ d ∈ ds, IsUS d := fun d hd => hus d (List.mem_cons_of_mem _ hd)
    cases d with
    | uset x i y hp =>
      obtain ⟨yv, hy, hs⟩ := setStep_uset.1 hv₁
      have h' : PendRel (i :: (ds.filterMap uslot ++ S.1), ds.filterMap srange ++ S.2) v w := h
      obtain ⟨w₁, hw₁, h₁⟩ := PendRel.uset h' hs
      obtain ⟨w', hw', h''⟩ := PendRel.sets ds hus' h₁ ha₁
      exact ⟨w', Option.bind_eq_some_iff.2 ⟨w₁, setStep_uset.2 ⟨yv, hy, hw₁⟩, hw'⟩, h''⟩
    | sset x n off y ty hp =>
      obtain ⟨yv, t, hy, ht, hs⟩ := setStep_sset.1 hv₁
      have h' : PendRel (ds.filterMap uslot ++ S.1, (off, t.bytes) :: (ds.filterMap srange ++ S.2))
          v w := by
        have e : srange (.sset x n off y ty hp) = some (off, t.bytes) := by simp [srange, ht]
        have e1
            : (CodeDecl.sset x n off y ty hp :: ds).filterMap srange
              = (off, t.bytes) :: ds.filterMap srange := by
          rw [List.filterMap_cons, e]
        have e2 : (CodeDecl.sset x n off y ty hp :: ds).filterMap uslot = ds.filterMap uslot := rfl
        rw [e1, e2] at h
        exact h
      obtain ⟨w₁, hw₁, h₁⟩ := PendRel.sset h' hs
      obtain ⟨w', hw', h''⟩ := PendRel.sets ds hus' h₁ ha₁
      exact ⟨w', Option.bind_eq_some_iff.2 ⟨w₁, setStep_sset.2 ⟨yv, t, hy, ht, hw₁⟩, hw'⟩, h''⟩
    | _ => exact absurd (hus _ List.mem_cons_self) (by simp [IsUS])

/-- A fresh object is related to any object of its shape whose slots and bytes are all pending. -/
theorem PendRel.start
    {S : List Nat × List (Nat × Nat)} {c : Ctor}
    (hwf : c.scalars.WF) (hcu : ∀ j < c.usizes.length, c.objs.length + j ∈ S.1)
    (hcb : ∀ b < c.scalars.size, ∃ a ∈ S.2, a.1 ≤ b ∧ b < a.1 + a.2)
    : PendRel S
      (.ctor {
        c with
        usizes := List.replicate c.usizes.length none
        scalars := .empty c.scalars.size
      })
      (.ctor c) := by
  refine .inr ⟨_, c.usizes, c.scalars, rfl, by simp, by simp, rfl, fun j hj => ?_, fun o ho => ?_⟩
  · grind
  · cases hA : c.scalars.entries o with
    | none => exact absurd (by rw [hA]; rfl) ho
    | some w =>
      have h1 := hwf.1 o w hA
      have hb := ScalarTy.bytes_pos w.1
      obtain ⟨a, ha, ha₁, ha₂⟩ := hcb o (by omega)
      exact ⟨rfl, w, rfl, a, ha, by omega⟩

end Lean.Compiler.LCNF.ERSpec
