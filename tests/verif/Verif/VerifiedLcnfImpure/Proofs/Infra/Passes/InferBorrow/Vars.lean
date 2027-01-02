module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.InferBorrow.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Nodup
import all Lean.Compiler.LCNF.Basic

/-!
Syntactic facts for the proof of `inferBorrow`: the join points of the processed declarations, and
the parameter arrays that the analysis keys by declaration name and join point (`Src`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

instance : LawfulBEq ParamMap.Key where
  eq_of_beq {a b} h := by
    cases a <;> cases b
      <;> simp only [BEq.beq, ParamMap.instBEqKey.beq, Bool.false_eq_true, Bool.and_eq_true] at h
    · exact congrArg _ (eq_of_beq (α := Name) h)
    · have h1 := eq_of_beq (α := Name) h.1
      have h2 := eq_of_beq (α := FVarId) h.2
      subst h1 h2
      rfl
  rfl {a} := by
    cases a <;> simp only [BEq.beq, ParamMap.instBEqKey.beq, Bool.and_eq_true]
    · exact BEq.rfl (α := Name)
    · exact ⟨BEq.rfl (α := Name), BEq.rfl (α := FVarId)⟩

namespace InferBorrowSpec

open Sem

/-! ## Join points -/

mutual

/-- The join points of `c` with their parameters. -/
def Code.jps : Code .impure → List (FVarId × Array (Param .impure))
  | .let _ k
  | .letValues _ _ _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.jps k
  | .jp ⟨j, _, ps, _, b⟩ k => (j, ps) :: (Code.jps b ++ Code.jps k)
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.jps alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.jps : List (Alt .impure) → List (FVarId × Array (Param .impure))
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.jps k ++ Alts.jps alts

end

theorem Alts.jps_iff (alts : List (Alt .impure)) (x : FVarId × Array (Param .impure))
    : x ∈ Alts.jps alts ↔ ∃ a ∈ alts, x ∈ Code.jps a.getCode := by
  induction alts with
  | nil => simp [Alts.jps]
  | cons a as ih => cases a <;> simp [Alts.jps, ih, Alt.getCode]

theorem Code.jps_cases (cs : Cases .impure) (x : FVarId × Array (Param .impure))
    : x ∈ Code.jps (.cases cs) ↔ ∃ a ∈ cs.alts, x ∈ Code.jps a.getCode := by
  rcases cs with ⟨_, _, _, ⟨alts⟩⟩
  simp only [Code.jps, Alts.jps_iff, Cases.alts, List.mem_toArray]

mutual

theorem Code.jpParams_of_jps
    : ∀ (c : Code .impure) (x : FVarId × Array (Param .impure)),
      x ∈ Code.jps c → ∀ p ∈ x.2, p ∈ Code.jpParams c
  | .let _ k, x, h, p, hp
  | .letValues _ _ _ k _, x, h, p, hp
  | .oset _ _ _ k _, x, h, p, hp
  | .uset _ _ _ k _, x, h, p, hp
  | .sset _ _ _ _ _ k _, x, h, p, hp
  | .setTag _ _ k _, x, h, p, hp
  | .inc _ _ _ _ k _, x, h, p, hp
  | .dec _ _ _ _ _ k _, x, h, p, hp
  | .del _ k _, x, h, p, hp => by
    simp only [Code.jps, Code.jpParams] at h ⊢; exact Code.jpParams_of_jps k x h p hp
  | .jp ⟨j', _, ps', _, b⟩ k, x, h, p, hp => by
    simp only [Code.jps, Code.jpParams, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact Or.inl (Or.inl (Array.mem_toList_iff.2 hp))
    · exact Or.inl (Or.inr (Code.jpParams_of_jps b x h p hp))
    · exact Or.inr (Code.jpParams_of_jps k x h p hp)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x, h, p, hp => by
    simp only [Code.jps, Code.jpParams] at h ⊢; exact Alts.jpParams_of_jps alts x h p hp
  | .jmp .., _, h, _, _
  | .return .., _, h, _, _
  | .returnValues .., _, h, _, _
  | .unreach .., _, h, _, _
  | .fun .., _, h, _, _ => by
    simp [Code.jps] at h

theorem Alts.jpParams_of_jps
    : ∀ (alts : List (Alt .impure)) (x : FVarId × Array (Param .impure)),
      x ∈ Alts.jps alts → ∀ p ∈ x.2, p ∈ Alts.jpParams alts
  | [], _, h, _, _ => by simp [Alts.jps] at h
  | .ctorAlt _ k _ :: alts, x, h, p, hp
  | .default k :: alts, x, h, p, hp
  | .alt _ _ k _ :: alts, x, h, p, hp => by
    simp only [Alts.jps, Alts.jpParams, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Code.jpParams_of_jps k x h p hp)
    · exact Or.inr (Alts.jpParams_of_jps alts x h p hp)

end

mutual

theorem Code.fst_jps_binders
    : ∀ (c : Code .impure) (x : FVarId × Array (Param .impure)),
      x ∈ Code.jps c → x.1 ∈ Code.binders c
  | .let _ k, x, h => by
    simp only [Code.jps, Code.binders] at h ⊢
    exact List.mem_cons_of_mem _ (Code.fst_jps_binders k x h)
  | .letValues _ _ _ k _, x, h => by
    simp only [Code.jps, Code.binders] at h ⊢
    exact List.mem_append_right _ (Code.fst_jps_binders k x h)
  | .oset _ _ _ k _, x, h
  | .uset _ _ _ k _, x, h
  | .sset _ _ _ _ _ k _, x, h
  | .setTag _ _ k _, x, h
  | .inc _ _ _ _ k _, x, h
  | .dec _ _ _ _ _ k _, x, h
  | .del _ k _, x, h => by
    simp only [Code.jps, Code.binders] at h ⊢; exact Code.fst_jps_binders k x h
  | .jp ⟨j', _, ps', _, b⟩ k, x, h => by
    have hb := fun h => Code.fst_jps_binders b x h
    have hk := fun h => Code.fst_jps_binders k x h
    simp only [Code.jps, Code.binders, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · simp
    · simp [hb h]
    · simp [hk h]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x, h => by
    simp only [Code.jps, Code.binders] at h ⊢; exact Alts.fst_jps_binders alts x h
  | .jmp .., _, h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.jps] at h

theorem Alts.fst_jps_binders
    : ∀ (alts : List (Alt .impure)) (x : FVarId × Array (Param .impure)),
      x ∈ Alts.jps alts → x.1 ∈ Alts.binders alts
  | [], _, h => by simp [Alts.jps] at h
  | .ctorAlt _ k _ :: alts, x, h
  | .default k :: alts, x, h
  | .alt _ _ k _ :: alts, x, h => by
    simp only [Alts.jps, Alts.binders, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Code.fst_jps_binders k x h)
    · exact Or.inr (Alts.fst_jps_binders alts x h)

end

mutual

/-- With unique binders, a join point variable determines its parameters. -/
theorem Code.jps_unique
    : ∀ (c : Code .impure),
      (Code.binders c).Nodup
        → ∀ (j : FVarId) (ps ps' : Array (Param .impure)),
          (j, ps) ∈ Code.jps c → (j, ps') ∈ Code.jps c → ps = ps'
  | .let _ k, hn, j, ps, ps', h, h' => by
    simp only [Code.jps, Code.binders, List.nodup_cons] at h h' hn
    exact Code.jps_unique k hn.2 j ps ps' h h'
  | .letValues _ _ _ k _, hn, j, ps, ps', h, h' => by
    simp only [Code.jps, Code.binders, List.nodup_append] at h h' hn
    exact Code.jps_unique k hn.2.1 j ps ps' h h'
  | .oset _ _ _ k _, hn, j, ps, ps', h, h'
  | .uset _ _ _ k _, hn, j, ps, ps', h, h'
  | .sset _ _ _ _ _ k _, hn, j, ps, ps', h, h'
  | .setTag _ _ k _, hn, j, ps, ps', h, h'
  | .inc _ _ _ _ k _, hn, j, ps, ps', h, h'
  | .dec _ _ _ _ _ k _, hn, j, ps, ps', h, h'
  | .del _ k _, hn, j, ps, ps', h, h' => by
    simp only [Code.jps, Code.binders] at h h' hn
    exact Code.jps_unique k hn j ps ps' h h'
  | .jp ⟨j', _, qs, _, b⟩ k, hn, j, ps, ps', h, h' => by
    have hjb : ∀ q, (j, q) ∈ Code.jps b → j ∈ Code.binders b := fun q h =>
      Code.fst_jps_binders b (j, q) h
    have hjk : ∀ q, (j, q) ∈ Code.jps k → j ∈ Code.binders k := fun q h =>
      Code.fst_jps_binders k (j, q) h
    have ihb := Code.jps_unique b
    have ihk := Code.jps_unique k
    simp only [Code.jps, List.mem_cons, List.mem_append, Prod.mk.injEq] at h h'
    simp only [Code.binders] at hn
    obtain ⟨hj', hn₁⟩ := List.nodup_cons.1 hn
    obtain ⟨hn₂, hnk, hdisj⟩ := List.nodup_append.1 hn₁
    obtain ⟨-, hnb, -⟩ := List.nodup_append.1 hn₂
    have hjb' : j' ∉ Code.binders b := fun h => hj' (by simp [h])
    have hjk' : j' ∉ Code.binders k := fun h => hj' (by simp [h])
    have hdisj : ∀ a ∈ Code.binders b, ∀ c ∈ Code.binders k, a ≠ c := fun a ha c hc =>
      hdisj a (List.mem_append_right _ ha) c hc
    rcases h with ⟨rfl, rfl⟩ | h | h <;> rcases h' with ⟨h₁, rfl⟩ | h' | h'
    · rfl
    · exact absurd (hjb _ h') hjb'
    · exact absurd (hjk _ h') hjk'
    · subst h₁; exact absurd (hjb _ h) hjb'
    · exact ihb hnb j ps ps' h h'
    · exact absurd rfl (hdisj _ (hjb _ h) _ (hjk _ h'))
    · subst h₁; exact absurd (hjk _ h) hjk'
    · exact absurd rfl (hdisj _ (hjb _ h') _ (hjk _ h))
    · exact ihk hnk j ps ps' h h'
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hn, j, ps, ps', h, h' => by
    simp only [Code.jps, Code.binders] at h h' hn
    exact Alts.jps_unique alts hn j ps ps' h h'
  | .jmp .., _, _, _, _, h, _
  | .return .., _, _, _, _, h, _
  | .returnValues .., _, _, _, _, h, _
  | .unreach .., _, _, _, _, h, _
  | .fun .., _, _, _, _, h, _ => by
    simp [Code.jps] at h

theorem Alts.jps_unique
    : ∀ (alts : List (Alt .impure)),
      (Alts.binders alts).Nodup
        → ∀ (j : FVarId) (ps ps' : Array (Param .impure)),
          (j, ps) ∈ Alts.jps alts → (j, ps') ∈ Alts.jps alts → ps = ps'
  | [], _, _, _, _, h, _ => by simp [Alts.jps] at h
  | .ctorAlt _ k _ :: alts, hn, j, ps, ps', h, h'
  | .default k :: alts, hn, j, ps, ps', h, h'
  | .alt _ _ k _ :: alts, hn, j, ps, ps', h, h' => by
    have hk : ∀ q, (j, q) ∈ Code.jps k → j ∈ Code.binders k := fun q h =>
      Code.fst_jps_binders k (j, q) h
    have ha : ∀ q, (j, q) ∈ Alts.jps alts → j ∈ Alts.binders alts := fun q h =>
      Alts.fst_jps_binders alts (j, q) h
    have ihk := Code.jps_unique k
    have iha := Alts.jps_unique alts
    simp only [Alts.jps, Alts.binders, List.mem_append] at h h' hn
    obtain ⟨hn₁, hn₂, hdisj⟩ := List.nodup_append.1 hn
    rcases h with h | h <;> rcases h' with h' | h'
    · exact ihk hn₁ j ps ps' h h'
    · exact absurd rfl (hdisj _ (hk _ h) _ (ha _ h'))
    · exact absurd rfl (hdisj _ (hk _ h') _ (ha _ h))
    · exact iha hn₂ j ps ps' h h'

end

/-! ## The parameter arrays of the SCC -/

variable (decls : Array (Decl .impure))

/-- The parameter arrays of `d` that the parameter map of the analysis keys, with their keys. -/
def Decl.src (d : Decl .impure) : List (ParamMap.Key × Array (Param .impure)) :=
  match d.value with
  | .code c => (.decl d.name, d.params) :: (Code.jps c).map fun jp => (.jp d.name jp.1, jp.2)
  | .extern .. => []

/-- The parameter arrays that the parameter map of the analysis keys, with their keys. -/
def Src : List (ParamMap.Key × Array (Param .impure)) := decls.toList.flatMap Decl.src

theorem mem_Src {k : ParamMap.Key} {qs : Array (Param .impure)}
    : (k, qs) ∈ Src decls
      ↔ ∃ d ∈ decls, ∃ c,
        d.value = .code c
          ∧ ((k = .decl d.name ∧ qs = d.params)
            ∨ ∃ j, k = .jp d.name j ∧ (j, qs) ∈ Code.jps c) := by
  simp only [Src, Decl.src, List.mem_flatMap, Array.mem_toList_iff]
  constructor <;> grind

/-- `Src` assigns at most one parameter array to each key in a well-formed SCC. -/
theorem Src_unique
    (hwf : Decls.WF decls)
    {k : ParamMap.Key} {qs qs' : Array (Param .impure)}
    (h : (k, qs) ∈ Src decls) (h' : (k, qs') ∈ Src decls)
    : qs = qs' := by
  obtain ⟨d, hd, c, hc, h⟩ := (mem_Src decls).1 h
  obtain ⟨d', hd', c', hc', h'⟩ := (mem_Src decls).1 h'
  have hname : ∀ {d d'}, d ∈ decls → d' ∈ decls → d.name = d'.name → d = d' := by
    intro d d' hd hd' he
    exact List.eq_of_nodup_map hwf.namesNodup (Array.mem_toList_iff.2 hd)
      (Array.mem_toList_iff.2 hd') he
  rcases h with ⟨rfl, rfl⟩ | ⟨j, rfl, hj⟩ <;> rcases h' with ⟨he, rfl⟩ | ⟨j', he, hj'⟩
    <;> simp only [ParamMap.Key.decl.injEq, ParamMap.Key.jp.injEq, reduceCtorEq] at he
  · rw [hname hd hd' he]
  · obtain ⟨hn, rfl⟩ := he
    obtain rfl := hname hd hd' hn
    rw [hc] at hc'
    cases hc'
    have hu := (hwf.decls d hd).uniqueBinders
    unfold Decl.UniqueBinders at hu
    rw [hc] at hu
    exact Code.jps_unique c (List.nodup_append.1 hu).2.1 j qs qs' hj hj'

end InferBorrowSpec

end Lean.Compiler.LCNF
