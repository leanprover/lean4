module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Traverse
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Traverse
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx

/-!
The facts that processing a declaration starts from (`Static`, `Pre`), derived from the
preconditions of the pass, and the processing of one declaration (`Code.explicitBoxing`).
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec

/-! ## Binders -/

mutual

theorem Code.letDecls_binders
    : ∀ (c : Code .impure) (d : LetDecl .impure), d ∈ Code.letDecls c → d.fvarId ∈ Code.binders c
  | .let d' k, d, h => by
    simp only [Code.letDecls, List.mem_cons] at h
    rcases h with rfl | h
    · simp [Code.binders]
    · simp [Code.binders, Code.letDecls_binders k d h]
  | .jp ⟨j, n, ps, t, b⟩ k, d, h => by
    simp only [Code.letDecls, List.mem_append] at h
    rcases h with h | h
    · simp [Code.binders, Code.letDecls_binders b d h]
    · simp [Code.binders, Code.letDecls_binders k d h]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, d, h => by
    simp only [Code.letDecls, Code.binders] at h ⊢
    exact Alts.letDecls_binders alts d h
  | .oset _ _ _ k _, d, h
  | .uset _ _ _ k _, d, h
  | .sset _ _ _ _ _ k _, d, h
  | .setTag _ _ k _, d, h
  | .inc _ _ _ _ k _, d, h
  | .dec _ _ _ _ _ k _, d, h
  | .del _ k _, d, h => by
    simp only [Code.letDecls, Code.binders] at h ⊢
    exact Code.letDecls_binders k d h
  | .letValues _ _ _ k _, d, h => by
    simp only [Code.letDecls, Code.binders, List.mem_append] at h ⊢
    exact Or.inr (Code.letDecls_binders k d h)
  | .jmp .., _, h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.letDecls] at h

theorem Alts.letDecls_binders
    : ∀ (alts : List (Alt .impure)) (d : LetDecl .impure),
      d ∈ Alts.letDecls alts → d.fvarId ∈ Alts.binders alts
  | [], _, h => by simp [Alts.letDecls] at h
  | .ctorAlt _ k _ :: alts, d, h
  | .default k :: alts, d, h
  | .alt _ _ k _ :: alts, d, h => by
    simp only [Alts.letDecls, Alts.binders, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Code.letDecls_binders k d h)
    · exact Or.inr (Alts.letDecls_binders alts d h)

end

mutual

theorem Code.jpParams_binders
    : ∀ (c : Code .impure) (p : Param .impure), p ∈ Code.jpParams c → p.fvarId ∈ Code.binders c
  | .let _ k, p, h => by
    simp only [Code.jpParams] at h
    simp [Code.binders, Code.jpParams_binders k p h]
  | .jp ⟨j, n, ps, t, b⟩ k, p, h => by
    simp only [Code.jpParams, List.mem_append] at h
    rcases h with (h | h) | h
    · simp only [Code.binders, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨p, h, rfl⟩))
    · simp [Code.binders, Code.jpParams_binders b p h]
    · simp [Code.binders, Code.jpParams_binders k p h]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, p, h => by
    simp only [Code.jpParams, Code.binders] at h ⊢
    exact Alts.jpParams_binders alts p h
  | .oset _ _ _ k _, p, h
  | .uset _ _ _ k _, p, h
  | .sset _ _ _ _ _ k _, p, h
  | .setTag _ _ k _, p, h
  | .inc _ _ _ _ k _, p, h
  | .dec _ _ _ _ _ k _, p, h
  | .del _ k _, p, h => by
    simp only [Code.jpParams, Code.binders] at h ⊢
    exact Code.jpParams_binders k p h
  | .letValues _ _ _ k _, p, h => by
    simp only [Code.jpParams, Code.binders, List.mem_append] at h ⊢
    exact Or.inr (Code.jpParams_binders k p h)
  | .jmp .., _, h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.jpParams] at h

theorem Alts.jpParams_binders
    : ∀ (alts : List (Alt .impure)) (p : Param .impure),
      p ∈ Alts.jpParams alts → p.fvarId ∈ Alts.binders alts
  | [], _, h => by simp [Alts.jpParams] at h
  | .ctorAlt _ k _ :: alts, p, h
  | .default k :: alts, p, h
  | .alt _ _ k _ :: alts, p, h => by
    simp only [Alts.jpParams, Alts.binders, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Code.jpParams_binders k p h)
    · exact Or.inr (Alts.jpParams_binders alts p h)

end

mutual

/-- With unique binders, `let` variables are not join point parameters. -/
theorem Code.letDecls_ne_jpParams
    : ∀ (c : Code .impure),
      (Code.binders c).Nodup → ∀ d ∈ Code.letDecls c, ∀ p ∈ Code.jpParams c, d.fvarId ≠ p.fvarId
  | .let d' k, hnd, d, hd, p, hp => by
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.letDecls, List.mem_cons] at hd
    simp only [Code.jpParams] at hp
    rcases hd with rfl | hd
    · intro he; exact hnd.1 (he ▸ Code.jpParams_binders k p hp)
    · exact Code.letDecls_ne_jpParams k hnd.2 d hd p hp
  | .jp ⟨j, n, ps, t, b⟩ k, hnd, d, hd, p, hp => by
    simp only [Code.binders, List.nodup_append] at hnd
    obtain ⟨⟨-, hb, hpb⟩, hk, hdisj⟩ := hnd
    simp only [Code.letDecls, List.mem_append] at hd
    simp only [Code.jpParams, List.mem_append] at hp
    have hdb := fun h => Code.letDecls_binders b d h
    have hdk := fun h => Code.letDecls_binders k d h
    have hps : p ∈ ps.toList → p.fvarId ∈ j :: ps.toList.map (·.fvarId) := fun h =>
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, h, rfl⟩)
    rcases hd with hd | hd <;> rcases hp with (hp | hp) | hp
    · intro he
      exact hpb _ (hps hp) _ (hdb hd) he.symm
    · exact Code.letDecls_ne_jpParams b hb d hd p hp
    · intro he
      exact hdisj _ (List.mem_append_right _ (hdb hd)) _ (Code.jpParams_binders k p hp) he
    · intro he
      exact hdisj _ (List.mem_append_left _ (hps hp)) _ (hdk hd) he.symm
    · intro he
      exact hdisj _ (List.mem_append_right _ (Code.jpParams_binders b p hp)) _ (hdk hd) he.symm
    · exact Code.letDecls_ne_jpParams k hk d hd p hp
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hnd, d, hd, p, hp => by
    simp only [Code.letDecls, Code.jpParams, Code.binders] at hnd hd hp
    exact Alts.letDecls_ne_jpParams alts hnd d hd p hp
  | .oset _ _ _ k _, hnd, d, hd, p, hp
  | .uset _ _ _ k _, hnd, d, hd, p, hp
  | .sset _ _ _ _ _ k _, hnd, d, hd, p, hp
  | .setTag _ _ k _, hnd, d, hd, p, hp
  | .inc _ _ _ _ k _, hnd, d, hd, p, hp
  | .dec _ _ _ _ _ k _, hnd, d, hd, p, hp
  | .del _ k _, hnd, d, hd, p, hp => by
    simp only [Code.letDecls, Code.jpParams, Code.binders] at hnd hd hp
    exact Code.letDecls_ne_jpParams k hnd d hd p hp
  | .letValues _ _ _ k _, hnd, d, hd, p, hp => by
    simp only [Code.letDecls, Code.jpParams, Code.binders, List.nodup_append] at hnd hd hp
    exact Code.letDecls_ne_jpParams k hnd.2.1 d hd p hp
  | .jmp .., _, _, hd, _, _
  | .return .., _, _, hd, _, _
  | .returnValues .., _, _, hd, _, _
  | .unreach .., _, _, hd, _, _
  | .fun .., _, _, hd, _, _ => by
    simp [Code.letDecls] at hd

theorem Alts.letDecls_ne_jpParams
    : ∀ (alts : List (Alt .impure)),
      (Alts.binders alts).Nodup
        → ∀ d ∈ Alts.letDecls alts, ∀ p ∈ Alts.jpParams alts, d.fvarId ≠ p.fvarId
  | [], _, _, hd, _, _ => by simp [Alts.letDecls] at hd
  | .ctorAlt _ k _ :: alts, hnd, d, hd, p, hp
  | .default k :: alts, hnd, d, hd, p, hp
  | .alt _ _ k _ :: alts, hnd, d, hd, p, hp => by
    simp only [Alts.binders, List.nodup_append] at hnd
    obtain ⟨hk, ha, hdisj⟩ := hnd
    simp only [Alts.letDecls, List.mem_append] at hd
    simp only [Alts.jpParams, List.mem_append] at hp
    rcases hd with hd | hd <;> rcases hp with hp | hp
    · exact Code.letDecls_ne_jpParams k hk d hd p hp
    · intro he
      exact hdisj _ (Code.letDecls_binders k d hd) _ (Alts.jpParams_binders alts p hp) he
    · intro he
      exact hdisj _ (Code.jpParams_binders k p hp) _ (Alts.letDecls_binders alts d hd) he.symm
    · exact Alts.letDecls_ne_jpParams alts ha d hd p hp

end

mutual

theorem Code.letValuesParams_binders
    : ∀ (c : Code .impure) (p : Param .impure), p ∈ Code.letValuesParams c → p.fvarId ∈ Code.binders c
  | .letValues ps _ _ k _, p, h => by
    simp only [Code.letValuesParams, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_append_left _ (List.mem_map_of_mem h)
    · exact List.mem_append_right _ (Code.letValuesParams_binders k p h)
  | .let _ k, p, h => by
    simp only [Code.letValuesParams] at h
    simp [Code.binders, Code.letValuesParams_binders k p h]
  | .jp ⟨_, _, _, _, b⟩ k, p, h => by
    simp only [Code.letValuesParams, List.mem_append] at h
    rcases h with h | h
    · simp [Code.binders, Code.letValuesParams_binders b p h]
    · simp [Code.binders, Code.letValuesParams_binders k p h]
  | .cases ⟨_, _, _, ⟨alts⟩⟩, p, h => by
    simp only [Code.letValuesParams, Code.binders] at h ⊢
    exact Alts.letValuesParams_binders alts p h
  | .oset _ _ _ k _, p, h
  | .uset _ _ _ k _, p, h
  | .sset _ _ _ _ _ k _, p, h
  | .setTag _ _ k _, p, h
  | .inc _ _ _ _ k _, p, h
  | .dec _ _ _ _ _ k _, p, h
  | .del _ k _, p, h => by
    simp only [Code.letValuesParams, Code.binders] at h ⊢
    exact Code.letValuesParams_binders k p h
  | .jmp .., _, h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.letValuesParams] at h

theorem Alts.letValuesParams_binders
    : ∀ (alts : List (Alt .impure)) (p : Param .impure),
      p ∈ Alts.letValuesParams alts → p.fvarId ∈ Alts.binders alts
  | [], _, h => by simp [Alts.letValuesParams] at h
  | .ctorAlt _ k _ :: alts, p, h
  | .default k :: alts, p, h
  | .alt _ _ k _ :: alts, p, h => by
    simp only [Alts.letValuesParams, Alts.binders, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Code.letValuesParams_binders k p h)
    · exact Or.inr (Alts.letValuesParams_binders alts p h)

end

mutual

/-- With unique binders, `let` variables are not `letValues` result parameters. -/
theorem Code.letDecls_ne_letValuesParams
    : ∀ (c : Code .impure),
      (Code.binders c).Nodup → ∀ d ∈ Code.letDecls c, ∀ p ∈ Code.letValuesParams c,
        d.fvarId ≠ p.fvarId
  | .letValues ps _ _ k _, hnd, d, hd, p, hp => by
    simp only [Code.binders, List.nodup_append] at hnd
    simp only [Code.letValuesParams, List.mem_append] at hp
    rcases hp with hp | hp
    · intro he
      exact hnd.2.2 _ (List.mem_map_of_mem hp) _ (Code.letDecls_binders k d hd) he.symm
    · exact Code.letDecls_ne_letValuesParams k hnd.2.1 d hd p hp
  | .let d' k, hnd, d, hd, p, hp => by
    simp only [Code.binders, List.nodup_cons] at hnd
    simp only [Code.letDecls, List.mem_cons] at hd
    simp only [Code.letValuesParams] at hp
    rcases hd with rfl | hd
    · intro he; exact hnd.1 (he ▸ Code.letValuesParams_binders k p hp)
    · exact Code.letDecls_ne_letValuesParams k hnd.2 d hd p hp
  | .jp ⟨j, n, ps, t, b⟩ k, hnd, d, hd, p, hp => by
    simp only [Code.binders, List.nodup_append] at hnd
    obtain ⟨⟨-, hb, -⟩, hk, hdisj⟩ := hnd
    simp only [Code.letDecls, List.mem_append] at hd
    simp only [Code.letValuesParams, List.mem_append] at hp
    rcases hd with hd | hd <;> rcases hp with hp | hp
    · exact Code.letDecls_ne_letValuesParams b hb d hd p hp
    · intro he
      exact hdisj _ (List.mem_append_right _ (Code.letDecls_binders b d hd)) _
        (Code.letValuesParams_binders k p hp) he
    · intro he
      exact hdisj _ (List.mem_append_right _ (Code.letValuesParams_binders b p hp)) _
        (Code.letDecls_binders k d hd) he.symm
    · exact Code.letDecls_ne_letValuesParams k hk d hd p hp
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hnd, d, hd, p, hp => by
    simp only [Code.letDecls, Code.letValuesParams, Code.binders] at hnd hd hp
    exact Alts.letDecls_ne_letValuesParams alts hnd d hd p hp
  | .oset _ _ _ k _, hnd, d, hd, p, hp
  | .uset _ _ _ k _, hnd, d, hd, p, hp
  | .sset _ _ _ _ _ k _, hnd, d, hd, p, hp
  | .setTag _ _ k _, hnd, d, hd, p, hp
  | .inc _ _ _ _ k _, hnd, d, hd, p, hp
  | .dec _ _ _ _ _ k _, hnd, d, hd, p, hp
  | .del _ k _, hnd, d, hd, p, hp => by
    simp only [Code.letDecls, Code.letValuesParams, Code.binders] at hnd hd hp
    exact Code.letDecls_ne_letValuesParams k hnd d hd p hp
  | .jmp .., _, _, hd, _, _
  | .return .., _, _, hd, _, _
  | .returnValues .., _, _, hd, _, _
  | .unreach .., _, _, hd, _, _
  | .fun .., _, _, hd, _, _ => by
    simp [Code.letDecls] at hd

theorem Alts.letDecls_ne_letValuesParams
    : ∀ (alts : List (Alt .impure)),
      (Alts.binders alts).Nodup
        → ∀ d ∈ Alts.letDecls alts, ∀ p ∈ Alts.letValuesParams alts, d.fvarId ≠ p.fvarId
  | [], _, _, hd, _, _ => by simp [Alts.letDecls] at hd
  | .ctorAlt _ k _ :: alts, hnd, d, hd, p, hp
  | .default k :: alts, hnd, d, hd, p, hp
  | .alt _ _ k _ :: alts, hnd, d, hd, p, hp => by
    simp only [Alts.binders, List.nodup_append] at hnd
    obtain ⟨hk, ha, hdisj⟩ := hnd
    simp only [Alts.letDecls, List.mem_append] at hd
    simp only [Alts.letValuesParams, List.mem_append] at hp
    rcases hd with hd | hd <;> rcases hp with hp | hp
    · exact Code.letDecls_ne_letValuesParams k hk d hd p hp
    · intro he
      exact hdisj _ (Code.letDecls_binders k d hd) _ (Alts.letValuesParams_binders alts p hp) he
    · intro he
      exact hdisj _ (Code.letValuesParams_binders k p hp) _ (Alts.letDecls_binders alts d hd) he.symm
    · exact Alts.letDecls_ne_letValuesParams alts ha d hd p hp

end

mutual

theorem Code.InLCtx.letValuesParams {l : LCtx}
    : ∀ {c : Code .impure}, Code.InLCtx l c → ∀ p ∈ Code.letValuesParams c,
      (l.letDecls .impure)[p.fvarId]? = none ∧ ((l.params .impure)[p.fvarId]?).isSome
  | .letValues ps _ _ k _, h, p, hp => by
    simp only [Code.letValuesParams, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨(h.1 p hp).2, by rw [(h.1 p hp).1]; rfl⟩
    · exact Code.InLCtx.letValuesParams h.2 p hp
  | .let _ k, h, p, hp
  | .oset _ _ _ k _, h, p, hp
  | .uset _ _ _ k _, h, p, hp
  | .sset _ _ _ _ _ k _, h, p, hp
  | .setTag _ _ k _, h, p, hp
  | .inc _ _ _ _ k _, h, p, hp
  | .dec _ _ _ _ _ k _, h, p, hp
  | .del _ k _, h, p, hp =>
    Code.InLCtx.letValuesParams h.2 p hp
  | .jp ⟨_, _, _, _, b⟩ k, h, p, hp =>
    (List.mem_append.1 hp).elim (Code.InLCtx.letValuesParams h.2.1 p)
      (Code.InLCtx.letValuesParams h.2.2 p)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h, p, hp =>
    Alts.InLCtx.letValuesParams h.2 p hp
  | .jmp .., _, _, hp
  | .return .., _, _, hp
  | .returnValues .., _, _, hp
  | .unreach .., _, _, hp
  | .fun .., _, _, hp => by
    simp [Code.letValuesParams] at hp

theorem Alts.InLCtx.letValuesParams {l : LCtx}
    : ∀ {alts : List (Alt .impure)}, Alts.InLCtx l alts → ∀ p ∈ Alts.letValuesParams alts,
      (l.letDecls .impure)[p.fvarId]? = none ∧ ((l.params .impure)[p.fvarId]?).isSome
  | [], _, _, hp => by simp [Alts.letValuesParams] at hp
  | .ctorAlt _ _ _ :: _, h, p, hp
  | .default _ :: _, h, p, hp
  | .alt _ _ _ _ :: _, h, p, hp =>
    (List.mem_append.1 hp).elim (Code.InLCtx.letValuesParams h.1 p)
      (Alts.InLCtx.letValuesParams h.2 p)

end

mutual

theorem Code.jumpsTo_binders
    : ∀ (c : Code .impure) (j : FVarId), Code.JumpsTo c j → Code.jfv c j ∨ j ∈ Code.binders c
  | .let _ k, j, h
  | .oset _ _ _ k _, j, h
  | .uset _ _ _ k _, j, h
  | .sset _ _ _ _ _ k _, j, h
  | .setTag _ _ k _, j, h
  | .inc _ _ _ _ k _, j, h
  | .dec _ _ _ _ _ k _, j, h
  | .del _ k _, j, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.binders] at h ⊢
    rcases Code.jumpsTo_binders k j h with h | h
    · exact Or.inl h
    · first | exact Or.inr h | exact Or.inr (List.mem_cons_of_mem _ h)
  | .letValues _ _ _ k _, j, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.binders] at h ⊢
    rcases Code.jumpsTo_binders k j h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ h)
  | .jp ⟨j', _, ps, _, b⟩ k, j, h => by
    simp only [Code.JumpsTo] at h
    simp only [Code.jfv, Code.binders, List.mem_cons, List.mem_append]
    rcases h with h | h
    · rcases Code.jumpsTo_binders b j h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inr h))
    · rcases Code.jumpsTo_binders k j h with h | h
      · by_cases he : j = j'
        · exact Or.inr (Or.inl (Or.inl (Or.inl he)))
        · exact Or.inl (Or.inr ⟨he, h⟩)
      · exact Or.inr (Or.inr h)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, j, h => by
    simp only [Code.JumpsTo, Code.jfv, Code.binders] at h ⊢
    exact Alts.jumpsTo_binders alts j h
  | .jmp j' _, j, h => by
    simp only [Code.JumpsTo, Code.jfv] at h ⊢; exact Or.inl h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.JumpsTo] at h

theorem Alts.jumpsTo_binders
    : ∀ (alts : List (Alt .impure)) (j : FVarId),
      Alts.JumpsTo alts j → Alts.jfv alts j ∨ j ∈ Alts.binders alts
  | [], _, h => by simp [Alts.JumpsTo] at h
  | .ctorAlt _ k _ :: alts, j, h
  | .default k :: alts, j, h
  | .alt _ _ k _ :: alts, j, h => by
    simp only [Alts.JumpsTo, Alts.jfv, Alts.binders, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases Code.jumpsTo_binders k j h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases Alts.jumpsTo_binders alts j h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

end

/-! ## The start of the processing of a declaration -/

/-- The parameters, join point parameters, and `letValues` results of the declaration with body `c`. -/
abbrev declP (decl : Decl .impure) (c : Code .impure) : List FVarId :=
  Decl.paramIds decl ++ (Code.jpParams c).map (·.fvarId) ++ (Code.letValuesParams c).map (·.fvarId)

theorem static_of
    {G : Glob} {decl : Decl .impure} {c : Code .impure} (hv : decl.value = .code c)
    (hmem : decl ∈ G.input.toList) (hwf : Decl.WF decl) (hpre : Decl.PreBoxing decl)
    (hnames : ∀ f, Code.Refs c f → ¬ BoxingNameForm f) (hsk : SigsKnown G.sigs decl)
    (htc : Decl.TypesClosed decl) (hextra : Decl.ExtraTypesClosed decl)
    : Static G (declP decl c) (Decl.vars decl) c := by
  have hub := hwf.uniqueBinders
  simp only [Decl.UniqueBinders, hv] at hub
  obtain ⟨-, hnd, hdisj⟩ := List.nodup_append.1 hub
  have hcl := hwf.closed
  simp only [Decl.Closed, hv] at hcl
  have hpb := hpre
  simp only [Decl.PreBoxing, hv] at hpb
  refine ⟨
    hpb.1,
    hpb.2,
    ⟨hnd, fun x hx hb => ?_⟩,
    fun x hx => ?_,
    fun x hx => ?_,
    fun p hp => List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)),
    fun p hp => List.mem_append_right _ (List.mem_map_of_mem hp),
    fun d hd hP => ?_,
    fun d hd => ⟨decl, hmem, c, hv, hd⟩,
    fun f hf => ⟨?_, hnames f hf⟩,
    ?_,
    hextra.2.2 c hv
  ⟩
  · rcases hx with hx | hx
    · exact hdisj _ (hcl.1 x hx) _ hb rfl
    · exact hcl.2 x hx
  · simp [Decl.vars, hv, hx]
  · simp [Decl.vars, hv, hcl.1 x hx]
  · rcases List.mem_append.1 hP with h | h
    · rcases List.mem_append.1 h with h | h
      · exact hdisj _ h _ (Code.letDecls_binders c d hd) rfl
      · obtain ⟨p, hp, he⟩ := List.mem_map.1 h
        exact Code.letDecls_ne_jpParams c hnd d hd p hp he.symm
    · obtain ⟨p, hp, he⟩ := List.mem_map.1 h
      exact Code.letDecls_ne_letValuesParams c hnd d hd p hp he.symm
  · have := hsk
    simp only [SigsKnown, hv] at this
    exact this f hf
  · exact htc.code hv

theorem pre_of
    {G : Glob} {prev : List (Decl .impure)} {decl : Decl .impure} {c : Code .impure} {ctx : Ctx}
    {cc : CompilerM.Context} {s : CompilerM.State} {g₀ : NameGenerator} (hv : decl.value = .code c)
    (hwf : Decl.WF decl) (hrec : LCtxRecords s.lctx decl) (hin : Decl.InLCtx s.lctx decl)
    (hng : NGenFresh g₀ decl) (hle : NGLe g₀ s.ngen) (hphase : cc.phase = .impure)
    (hinv : Inv G prev ctx {} s) (hrt : ctx.currDeclResultType.hasFVar = false)
    (hex : GKnown G → Code.ExpectsKnown G.sigs ctx.currDeclResultType G.rls[ctx.currDecl]? (fun _ => none) c)
    (hrl : Code.All (fun | .returnValues .. => (G.rls[ctx.currDecl]?).isSome | _ => True) c)
    : Pre G prev (declP decl c) (Decl.vars decl)
      (fun _ => none)
      (fun _ => none)
      (TyCtx.ofParams decl.params) c ctx {} cc s := by
  have hcl := hwf.closed
  simp only [Decl.Closed, hv] at hcl
  simp only [LCtxRecords, hv] at hrec
  obtain ⟨-, hps, hj⟩ := hrec
  obtain ⟨hinp, hinc⟩ := (Decl.inLCtx_code hv).1 hin
  have hpar
      : ∀ p ∈ declP decl c,
        ((s.lctx.letDecls .impure)[p]? = none ∧ ((s.lctx.params .impure)[p]?).isSome) := by
    intro p hp
    simp only [declP, Decl.paramIds, List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hps q (List.mem_append_left _ hq)
    · exact hps q (List.mem_append_right _ hq)
    · exact Code.InLCtx.letValuesParams hinc q hq
  refine ⟨
    hphase,
    hinv,
    hrt,
    hpar,
    ⟨fun x hx => Or.inr ?_, fun x hx d hd => ?_, ?_⟩,
    NGFresh.mono hng hle,
    (fun _ _ h => by cases h),
    fun x hx d hd =>
      (by rw [(hpar x (List.mem_append_left _ (List.mem_append_left _ (hcl.1 x hx)))).1] at hd; cases hd),
    fun x hx => ?_,
    fun j hj => (hcl.2 j hj).elim,
    hinc,
    hex,
    hrl
  ⟩
  · exact (hpar x (List.mem_append_left _ (List.mem_append_left _ (hcl.1 x hx)))).2
  · rw [(hpar x (List.mem_append_left _ (List.mem_append_left _ (hcl.1 x hx)))).1] at hd; cases hd
  · simpa only [JmpsInLCtx, hv] using hj
  · refine TyCtx.bindParams_of_mem (lctxType s.lctx) _ decl.params.toList (fun p hp => ?_) x (by
      simpa [Decl.paramIds] using hcl.1 x hx)
    exact lctxType_param (hps p (List.mem_append_left _ hp)).1 (hinp p hp).1

abbrev declCtx (decl : Decl .impure) : Ctx := {
  currDecl := decl.name
  currDeclResultType := decl.type
}

/-- `Code.explicitBoxing` run on the body `c` of a declaration from the initial `State`. -/
theorem runCode_spec
    (G : Glob)
    (prev : List (Decl .impure))
    (P V : List FVarId) (hPV : ∀ p ∈ P, p ∈ V)
    (c : Code .impure)
    (ctx : Ctx) (Θ : TyCtx) (hs : Static G P V c)
    {Q : Code .impure × State → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun cc s =>
      Pre G prev P V (fun _ => none) (fun _ => none) Θ c ctx {} cc s ∧ Post G prev P
        (fun _ => none)
        (fun _ => none)
        Θ c
        (fun c' _ st cc s => Q (c', st) cc s)
        ctx {} cc s⦄
      (c.explicitBoxing.run ctx).run {}
      ⦃Q; epost⦄ := by
  have h₁ :=
    readerT_run_triple _ ctx
      (explicitBoxing_spec_all G prev P V hPV c
        (fun _ => none)
        (fun _ => none)
        Θ
        (fun c' _ st cc s => Q (c', st) cc s)
        epost hs)
  exact StateTCompilerM.run_triple _ {} h₁

/-! ## After the processing of a declaration -/

theorem mid_uniqueBinders
    {decl : Decl .impure} {c c' : Code .impure} {ts : List FVarId} {g g' : NameGenerator}
    (hv : decl.value = .code c) (hub : Decl.UniqueBinders decl) (hf : Fresh g g' ts)
    (hperm : (Code.binders c').Perm (Code.binders c ++ ts)) (hvf : NGFresh g (Decl.vars decl))
    : Decl.UniqueBinders { decl with value := .code c' } := by
  simp only [Decl.UniqueBinders, hv] at hub
  simp only [Decl.UniqueBinders, Decl.paramIds] at hub ⊢
  rw [(hperm.append_left _).nodup_iff, ← List.append_assoc]
  refine List.nodup_append.2 ⟨hub, hf.2.2.1, fun x hx y hy he => ?_⟩
  subst he
  exact hvf.not_gen (by simpa [Decl.vars, Decl.paramIds, hv] using hx) (Fresh.genRange hf hy)

theorem Rel.mono_aux
    {B : Name → Prop} {Aux Aux' : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    (hA : AuxLe Aux Aux')
    {d₁ d₂ : Decl .impure} (h : Rel B Aux S R d₁ d₂)
    : Rel B Aux' S R d₁ d₂ := by
  obtain ⟨mid, hmid, hbox, hub, rfl⟩ := h
  refine ⟨mid, hmid, ?_, hub, rfl⟩
  revert hbox
  cases d₁.value <;> cases mid.value <;> simp only [DeclValue.Box]
  · exact Code.Box.aux_mono hA
  all_goals exact id

theorem Rel.name_eq'
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {d₁ d₂ : Decl .impure} (h : Rel B Aux S R d₁ d₂)
    : d₂.name = d₁.name ∧ d₂.params = d₁.params ∧ d₂.type = d₁.type := by
  obtain ⟨mid, hmid, -, -, rfl⟩ := h
  rw [hmid]
  exact ⟨rfl, rfl, rfl⟩

/--
The local context still records a declaration `d` after processing another declaration whose
binders and fresh variables (`X`) do not contain the variables of `d`.
-/
theorem LCtxRecords.frame
    {d : Decl .impure} {l l₁ l₂ : LCtx} {X : FVarId → Prop} (h : LCtxRecords l d) (hwf : Decl.WF d)
    (hlets : ∀ x ∈ Decl.vars d, (l₁.letDecls .impure)[x]? = (l.letDecls .impure)[x]?)
    (hparams : l₁.params .impure = l.params .impure)
    (hfuns : ∀ j, j ∈ l.funDecls .impure → j ∈ l₁.funDecls .impure) (hfr : LCtxFrame X l₁ l₂)
    (hX : ∀ x ∈ Decl.vars d, ¬ X x)
    : LCtxRecords l₂ d := by
  have hcl := hwf.closed
  unfold LCtxRecords JmpsInLCtx at h ⊢
  cases hv : d.value with
  | extern => trivial
  | code c =>
    simp only [hv] at h ⊢
    simp only [Decl.Closed, hv] at hcl
    have hvar : ∀ x ∈ Code.binders c, x ∈ Decl.vars d := fun x hx => by simp [Decl.vars, hv, hx]
    have hpv : ∀ p ∈ d.params.toList ++ Code.jpParams c, p.fvarId ∈ Decl.vars d := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · simp only [Decl.vars, Decl.paramIds, List.mem_append, List.mem_map]
        exact Or.inl ⟨p, hp, rfl⟩
      · exact hvar _ (Code.jpParams_binders c p hp)
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨fun d' hd' => ?_, fun p hp => ?_, fun j hj => ?_⟩
    · have hx := hvar _ (Code.letDecls_binders c d' hd')
      rw [hfr.lets _ (hX _ hx), hlets _ hx]
      exact h₁ d' hd'
    · have hx := hpv p hp
      rw [hfr.lets _ (hX _ hx), hlets _ hx, hfr.params _ (hX _ hx), hparams]
      exact h₂ p hp
    · have hx : j ∈ Decl.vars d := by
        rcases Code.jumpsTo_binders c j hj with h | h
        · exact (hcl.2 j h).elim
        · exact hvar j h
      rw [Std.HashMap.mem_iff_isSome_getElem?, hfr.funs _ (hX _ hx),
        ← Std.HashMap.mem_iff_isSome_getElem?]
      exact hfuns j (h₃ j hj)

/-- `Decl.InLCtx` analogue of `LCtxRecords.frame`. -/
theorem Decl.InLCtx.frame
    {d : Decl .impure} {l l₁ l₂ : LCtx} {X : FVarId → Prop} (h : Decl.InLCtx l d)
    (hlets : ∀ x ∈ Decl.vars d, (l₁.letDecls .impure)[x]? = (l.letDecls .impure)[x]?)
    (hparams : l₁.params .impure = l.params .impure)
    (hfuns : ∀ x ∈ Decl.vars d, (l₁.funDecls .impure)[x]? = (l.funDecls .impure)[x]?)
    (hfr : LCtxFrame X l₁ l₂) (hX : ∀ x ∈ Decl.vars d, ¬ X x)
    : Decl.InLCtx l₂ d :=
  h.congr fun x hx => ⟨
    (hfr.lets x (hX x hx)).trans (hlets x hx),
    (hfr.funs x (hX x hx)).trans (hfuns x hx),
    by rw [hfr.params x (hX x hx), hparams]
  ⟩

/-- `runCode_spec` with the static facts in the precondition and `Post` unfolded. -/
theorem runCode_spec'
    (G : Glob) (prev : List (Decl .impure)) (P V : List FVarId) (c : Code .impure) (ctx : Ctx)
    (ps : Array (Param .impure))
    {Q : Code .impure × State → CompilerM.Assn} {epost : Exception → Prop}
    : ⦃fun cc s =>
      (∀ p ∈ P, p ∈ V) ∧ Static G P V c
        ∧ Pre G prev P V (fun _ => none) (fun _ => none) (TyCtx.ofParams ps) c ctx {} cc s
        ∧ ∀ c' st' s',
          Code.Box (BR G) (CachedBoxConst s'.auxDeclCache) G.sigs ctx.currDeclResultType
              G.rls[ctx.currDecl]?
              (fun _ => none)
              (fun _ => none)
              (fun _ => none)
              (TyCtx.ofParams ps) c c'
            → (∃ ts, FreshAux {} st' s.ngen s' ts ∧ (Code.binders c').Perm (Code.binders c ++ ts))
            → Code.TypesClosed c' → LFrame (fun x => x ∈ Code.binders c) s s' → PInv P s'.lctx
            → Code.InLCtx s'.lctx c' → Inv G prev ctx st' s'
            → Q (c', st') cc s'⦄
      (c.explicitBoxing.run ctx).run {}
      ⦃Q; epost⦄ := by
  rw [CompilerM.triple_iff]
  intro cc s ⟨hPV, hs, h⟩
  exact CompilerM.triple_iff.1 (runCode_spec G prev P V hPV c ctx _ hs) cc s h

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof
