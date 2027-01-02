module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.LiveSound
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.MapM
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxOut
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.LCtxErase
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs

/-!
The local context after the code transformations of `insertResetReuse`: `S`, `D`, and
`Code.insertResetReuse` record the binders of their output in the local context as they are
(`Code.InLCtx`), and only change the entries of the binders of their input and of the variables
they generate (`LOut`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## Freshness -/

/-- The binders of `k'` are a sub-multiset of those of `k` and variables generated from `g` to `g'`. -/
def FreshPerm (k k' : Code .impure) (g g' : NameGenerator) : Prop :=
  ∃ ts, Fresh g g' ts ∧ ∃ dropped, (Code.binders k' ++ dropped).Perm (Code.binders k ++ ts)

theorem FreshPerm.refl (k : Code .impure) (g : NameGenerator) : FreshPerm k k g g :=
  ⟨[], Fresh.refl g, [], by simp⟩

theorem FreshPerm.trans
    {a b c : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (h₁ : FreshPerm a b g₁ g₂) (h₂ : FreshPerm b c g₂ g₃)
    : FreshPerm a c g₁ g₃ := by
  obtain ⟨ts₁, hf₁, dr₁, hp₁⟩ := h₁
  obtain ⟨ts₂, hf₂, dr₂, hp₂⟩ := h₂
  refine ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₂ ++ dr₁, ?_⟩
  classical
  rw [List.perm_iff_count] at hp₁ hp₂ ⊢
  intro x
  have c₁ := hp₁ x
  have c₂ := hp₂ x
  simp only [List.count_append] at c₁ c₂ ⊢
  omega

theorem FreshPerm.cont
    {k k' c c' : Code .impure} {g g' : NameGenerator} (h : FreshPerm k k' g g')
    (hb : ∃ pre, Code.binders c = pre ++ Code.binders k ∧ Code.binders c' = pre ++ Code.binders k')
    : FreshPerm c c' g g' := by
  obtain ⟨ts, hf, dr, hp⟩ := h
  obtain ⟨pre, h₁, h₂⟩ := hb
  refine ⟨ts, hf, dr, ?_⟩
  rw [h₁, h₂, List.append_assoc, List.append_assoc]
  exact hp.append_left pre

theorem FreshPerm.jp
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) (ps : Array (Param .impure)) (t : Expr) (hk : FreshPerm k k' g₁ g₂)
    (hb : FreshPerm b b' g₂ g₃)
    : FreshPerm (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps, t, b'⟩ k') g₁ g₃ := by
  obtain ⟨ts₂, hf₂, dr₂, hp₂⟩ := hb
  obtain ⟨ts₁, hf₁, dr₁, hp₁⟩ := hk
  refine ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₂ ++ dr₁, ?_⟩
  simp only [Code.binders]
  classical
  rw [List.perm_iff_count] at hp₁ hp₂ ⊢
  intro x
  have c₁ := hp₁ x
  have c₂ := hp₂ x
  simp only [List.count_cons, List.count_append] at c₁ c₂ ⊢
  omega

theorem FreshPerm.jp'
    {b b' k k' : Code .impure} {g₁ g₂ g₃ : NameGenerator}
    (j : FVarId) (bn : Name) (ps : Array (Param .impure)) (t : Expr) (hb : FreshPerm b b' g₁ g₂)
    (hk : FreshPerm k k' g₂ g₃)
    : FreshPerm (.jp ⟨j, bn, ps, t, b⟩ k) (.jp ⟨j, bn, ps, t, b'⟩ k') g₁ g₃ := by
  obtain ⟨ts₂, hf₂, dr₂, hp₂⟩ := hk
  obtain ⟨ts₁, hf₁, dr₁, hp₁⟩ := hb
  refine ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₁ ++ dr₂, ?_⟩
  simp only [Code.binders]
  classical
  rw [List.perm_iff_count] at hp₁ hp₂ ⊢
  intro x
  have c₁ := hp₁ x
  have c₂ := hp₂ x
  simp only [List.count_cons, List.count_append] at c₁ c₂ ⊢
  omega

theorem FreshPerm.nodup
    {k k' : Code .impure} {g g' : NameGenerator} {L : List FVarId} (h : FreshPerm k k' g g')
    (hn : (Code.binders k ++ L).Nodup) (hf : NGFresh g (Code.binders k ++ L))
    : (Code.binders k' ++ L).Nodup := by
  obtain ⟨ts, hts, dr, hp⟩ := h
  have hp' : ((Code.binders k' ++ L) ++ dr).Perm ((Code.binders k ++ L) ++ ts) := by
    classical
    rw [List.perm_iff_count] at hp ⊢
    intro x
    have c := hp x
    simp only [List.count_append] at c ⊢
    omega
  have hnd : ((Code.binders k' ++ L) ++ dr).Nodup := by
    rw [hp'.nodup_iff, List.nodup_append]
    exact ⟨hn, hts.2.2.1, fun a ha b hb hab => Fresh.not_mem_of_ngfresh hts hf hb (hab ▸ ha)⟩
  exact (List.nodup_append.1 hnd).1

theorem FreshPerm.mem
    {k k' : Code .impure} {g g' : NameGenerator} (h : FreshPerm k k' g g')
    {y : FVarId} (hy : y ∈ Code.binders k')
    : y ∈ Code.binders k ∨ ∃ i, g.idx ≤ i ∧ i < g'.idx ∧ y = ⟨.num g.namePrefix i⟩ := by
  obtain ⟨ts, hts, dr, hp⟩ := h
  rcases List.mem_append.1 (hp.mem_iff.1 (List.mem_append_left dr hy)) with h | h
  · exact .inl h
  · exact .inr (hts.2.2.2 y h)

theorem FreshPerm.ngfresh
    {k k' : Code .impure} {g g' : NameGenerator} {L : List FVarId}
    (h : FreshPerm k k' g g') (hf : NGFresh g (Code.binders k ++ L))
    : NGFresh g' (Code.binders k' ++ L) := by
  obtain ⟨ts, hts, dr, hp⟩ := h
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_append.1 (hp.mem_iff.1 (List.mem_append_left dr hy)) with hy | hy
    · exact NGFresh.mono hf (Fresh.ngle hts) y (List.mem_append_left _ hy)
    · exact Fresh.ngfresh hts y hy
  · exact NGFresh.mono hf (Fresh.ngle hts) y (List.mem_append_right _ hy)

theorem funDecls_addFunDecl_ne {l : LCtx} {d : FunDecl .impure} {j : FVarId} (h : j ≠ d.fvarId)
    : ((l.addFunDecl d).funDecls .impure)[j]? = (l.funDecls .impure)[j]? := by
  grind [LCtx.funDecls_addFunDecl]

/-! ## Alternatives -/

/-- A relation on the codes of alternatives of the same kind and constructor. -/
def AltX (P : Code .impure → Code .impure → Prop) : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _ => i' = i ∧ P k k'
  | .default k, .default k' => P k k'
  | _, _ => False

theorem AltX.code {P : Code .impure → Code .impure → Prop}
    : ∀ {a a' : Alt .impure}, AltX P a a' → P a.getCode a'.getCode
  | .ctorAlt .., .ctorAlt .., h => h.2
  | .default _, .default _, h => h
  | .ctorAlt .., .default _, h
  | .default _, .ctorAlt .., h =>
    h.elim
  | .alt .., _, h
  | .ctorAlt .., .alt .., h
  | .default _, .alt .., h =>
    h.elim

theorem Alts.rrx_of_forall₂
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet}
    {P : Code .impure → Code .impure → Prop} (hP : ∀ k k', P k k' → Code.RRDead X T JL W k k')
    : ∀ {alts alts' : List (Alt .impure)},
      AlphaEqv.ListRel (AltX P) alts alts' → Alts.RRDead X T JL W alts alts'
  | [], [], _ => .nil
  | .ctorAlt i k _ :: as, .ctorAlt i' k' _ :: as', ⟨h, hs⟩ => by
    obtain ⟨rfl, h⟩ := h; exact .ctorAlt i' (hP _ _ h) (Alts.rrx_of_forall₂ hP hs)
  | .default k :: as, .default k' :: as', ⟨h, hs⟩ =>
    .default (hP _ _ h) (Alts.rrx_of_forall₂ hP hs)
  | .ctorAlt .. :: _, .default _ :: _, ⟨h, _⟩
  | .default _ :: _, .ctorAlt .. :: _, ⟨h, _⟩
  | .alt .. :: _, _ :: _, ⟨h, _⟩
  | .ctorAlt .. :: _, .alt .. :: _, ⟨h, _⟩
  | .default _ :: _, .alt .. :: _, ⟨h, _⟩ =>
    h.elim

theorem AltX.imp {P P' : Code .impure → Code .impure → Prop} (h : ∀ k k', P k k' → P' k k')
    : ∀ {a a' : Alt .impure}, AltX P a a' → AltX P' a a'
  | .ctorAlt .., .ctorAlt .., hx => ⟨hx.1, h _ _ hx.2⟩
  | .default _, .default _, hx => h _ _ hx
  | .ctorAlt .., .default _, hx
  | .default _, .ctorAlt .., hx =>
    hx.elim
  | .alt .., _, hx
  | .ctorAlt .., .alt .., hx
  | .default _, .alt .., hx =>
    hx.elim

/-! ## Frames of the local context -/

/-- The parameter types of a join point of a local context with closed types are closed. -/
theorem LCtx.TypesClosed.funParams
    {l : LCtx} (h : LCtx.TypesClosed l)
    {j : FVarId} {d d' : FunDecl .impure} (hd : (l.funDecls .impure)[j]? = some d)
    (he : d'.params.toList.map (·.type) = d.params.toList.map (·.type))
    : ∀ p ∈ d'.params.toList, p.type.hasFVar = false := by
  intro p hp
  have : p.type ∈ d.params.toList.map (·.type) := he ▸ List.mem_map_of_mem hp
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
  rw [← hqe]
  exact h.2.2 j d hd q hq

/-! ## Pre- and postconditions -/

/--
The local context facts that the code transformations of `insertResetReuse` need of their input.
-/
structure LPre (c : Code .impure) (s : CompilerM.State) : Prop where
  inl : Code.InLCtx s.lctx c
  nodup : (Code.binders c).Nodup
  fresh : NGFresh s.ngen (Code.binders c)
  norc : Code.NoRC c

/--
A code transformation step from `c` in `s` to `c'` in `s'`: `c'` is recorded in the local context,
only the entries of the binders of `c` and of generated variables changed, the binders of `c'` are
those of `c` and generated variables.
-/
structure LOut (c c' : Code .impure) (s s' : CompilerM.State) : Prop where
  inl : Code.InLCtx s'.lctx c'
  fr : LCtxFrame (fun x => x ∈ Code.binders c ∨ GenRange s.ngen s'.ngen x) s.lctx s'.lctx
  fp : FreshPerm c c' s.ngen s'.ngen
  norc : Code.NoRC c'
  st : StoreEq s s'

theorem LOut.ngle {c c' : Code .impure} {s s' : CompilerM.State} (h : LOut c c' s s')
    : NGLe s.ngen s'.ngen := by
  obtain ⟨_, hf, _⟩ := h.fp; exact Fresh.ngle hf

theorem LOut.refl {c : Code .impure} {s : CompilerM.State} (h : LPre c s) : LOut c c s s :=
  ⟨h.inl, LCtxFrame.refl _ _, FreshPerm.refl _ _, h.norc, StoreEq.refl _⟩

theorem LOut.toPre
    {c c' : Code .impure} {s s' : CompilerM.State} (hp : LPre c s) (h : LOut c c' s s')
    : LPre c' s' := ⟨
  h.inl,
  by simpa using h.fp.nodup (L := []) (by simpa using hp.nodup) (by simpa using hp.fresh),
  by simpa using h.fp.ngfresh (L := []) (by simpa using hp.fresh),
  h.norc
⟩

theorem FreshPerm.genRange
    {k k' : Code .impure} {g g' : NameGenerator} (h : FreshPerm k k' g g')
    {y : FVarId} (hy : y ∈ Code.binders k')
    : y ∈ Code.binders k ∨ GenRange g g' y :=
  h.mem hy

theorem LOut.trans
    {a b c : Code .impure} {s₁ s₂ s₃ : CompilerM.State} (h₁ : LOut a b s₁ s₂) (h₂ : LOut b c s₂ s₃)
    : LOut a c s₁ s₃ := by
  have hl₁ := h₁.ngle
  have hl₂ := h₂.ngle
  refine ⟨
    h₂.inl,
    h₁.fr.trans' h₂.fr (fun x hx => ?_) (fun x hx => ?_),
    h₁.fp.trans h₂.fp,
    h₂.norc,
    h₁.st.trans h₂.st
  ⟩
  · rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (GenRange.of_le (NGLe.refl _) hl₂.2 hx)
  · rcases hx with hx | hx
    · rcases h₁.fp.genRange hx with hx | hx
      · exact .inl hx
      · exact .inr (GenRange.of_le (NGLe.refl _) hl₂.2 hx)
    · exact .inr (GenRange.of_le hl₁ (Nat.le_refl _) hx)

/-- A step that starts after the name generator advanced without changing the local context. -/
theorem LOut.ngen
    {c c' : Code .impure} {s₀ s₁ s₂ : CompilerM.State}
    (hl : s₁.lctx = s₀.lctx) (hst : StoreEq s₀ s₁) (hg : NGLe s₀.ngen s₁.ngen) (h : LOut c c' s₁ s₂)
    : LOut c c' s₀ s₂ := by
  obtain ⟨ts, hf, dr, hp⟩ := h.fp
  refine ⟨
    h.inl,
    ?_,
    ⟨ts, ⟨hf.1.trans hg.1, Nat.le_trans hg.2 hf.2.1, hf.2.2.1, fun x hx => ?_⟩, dr, hp⟩,
    h.norc,
    hst.trans h.st
  ⟩
  · rw [← hl]
    exact h.fr.mono fun x hx => hx.imp id fun hx => GenRange.of_le hg (Nat.le_refl _) hx
  · obtain ⟨i, hi, hi', rfl⟩ := hf.2.2.2 x hx
    exact ⟨i, Nat.le_trans hg.2 hi, hi', by rw [hg.1]⟩

theorem LPre.ngen
    {c : Code .impure} {s₀ s₁ : CompilerM.State}
    (h : LPre c s₀) (hl : s₁.lctx = s₀.lctx) (hg : NGLe s₀.ngen s₁.ngen)
    : LPre c s₁ :=
  ⟨hl ▸ h.inl, h.nodup, h.fresh.mono hg, h.norc⟩

/-! ### Continuations -/

theorem LPre.let
    {decl : LetDecl .impure} {k : Code .impure} {s : CompilerM.State} (h : LPre (.let decl k) s)
    : LPre k s := ⟨
  (Code.inLCtx_let.1 h.inl).2,
  (List.nodup_cons.1 h.nodup).2,
  h.fresh.sub fun _ hy => List.mem_cons_of_mem _ hy,
  h.norc.2
⟩

theorem LPre.letValues
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k : Code .impure}
    {s : CompilerM.State} (h : LPre (.letValues ps f args k) s)
    : LPre k s := by
  have hn := h.nodup
  simp only [Code.binders, List.nodup_append] at hn
  exact ⟨
    h.inl.2,
    hn.2.1,
    h.fresh.sub fun _ hy => by simp [Code.binders, hy],
    h.norc.2
  ⟩

theorem LPre.sset
    {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k : Code .impure} {s : CompilerM.State}
    (h : LPre (.sset y i o z ty k) s)
    : LPre k s :=
  ⟨h.inl.2, h.nodup, h.fresh, h.norc.2⟩

theorem LPre.uset
    {y : FVarId} {i : Nat} {z : FVarId} {k : Code .impure} {s : CompilerM.State}
    (h : LPre (.uset y i z k) s)
    : LPre k s :=
  ⟨h.inl.2, h.nodup, h.fresh, h.norc.2⟩

theorem LOut.let
    {decl : LetDecl .impure} {k k' : Code .impure} {s s' : CompilerM.State}
    (hp : LPre (.let decl k) s) (h : LOut k k' s s')
    : LOut (.let decl k) (.let decl k') s s' := by
  refine ⟨
    Code.inLCtx_let.2 ⟨?_, h.inl⟩,
    h.fr.mono fun x hx => hx.imp (List.mem_cons_of_mem _) id,
    FreshPerm.cont h.fp ⟨[decl.fvarId], rfl, rfl⟩,
    ⟨trivial, h.norc⟩,
    h.st
  ⟩
  rw [h.fr.lets _ ?_]
  · exact (Code.inLCtx_let.1 hp.inl).1
  · rintro (hx | hx)
    · exact (List.nodup_cons.1 hp.nodup).1 hx
    · exact hp.fresh.not_genRange (NGLe.refl _) List.mem_cons_self hx

theorem LOut.letValues
    {ps : Array (Param .impure)} {f : Name} {args : Array (Arg .impure)} {k k' : Code .impure}
    {s s' : CompilerM.State}
    (hp : LPre (.letValues ps f args k) s) (h : LOut k k' s s')
    : LOut (.letValues ps f args k) (.letValues ps f args k') s s' := by
  have hn := hp.nodup
  simp only [Code.binders, List.nodup_append] at hn
  refine ⟨
    ⟨fun p hp' => ?_, h.inl⟩,
    h.fr.mono fun x hx => hx.imp (fun hm => by simp [Code.binders, hm]) id,
    FreshPerm.cont h.fp ⟨ps.toList.map (·.fvarId), rfl, rfl⟩,
    ⟨trivial, h.norc⟩,
    h.st
  ⟩
  have hnm : ¬(p.fvarId ∈ Code.binders k ∨ GenRange s.ngen s'.ngen p.fvarId) := by
    rintro (hx | hx)
    · exact hn.2.2 _ (List.mem_map_of_mem hp') _ hx rfl
    · exact hp.fresh.not_genRange (NGLe.refl _) (by simp [Code.binders, List.mem_map_of_mem hp']) hx
  rw [h.fr.params _ hnm, h.fr.lets _ hnm]
  exact hp.inl.1 p hp'

theorem LOut.sset
    {y : FVarId} {i o : Nat} {z : FVarId} {ty : Expr} {k k' : Code .impure} {s s' : CompilerM.State}
    (h : LOut k k' s s')
    : LOut (.sset y i o z ty k) (.sset y i o z ty k') s s' :=
  ⟨⟨trivial, h.inl⟩, h.fr, FreshPerm.cont h.fp ⟨[], rfl, rfl⟩, ⟨trivial, h.norc⟩, h.st⟩

theorem LOut.uset
    {y : FVarId} {i : Nat} {z : FVarId} {k k' : Code .impure} {s s' : CompilerM.State}
    (h : LOut k k' s s')
    : LOut (.uset y i z k) (.uset y i z k') s s' :=
  ⟨⟨trivial, h.inl⟩, h.fr, FreshPerm.cont h.fp ⟨[], rfl, rfl⟩, ⟨trivial, h.norc⟩, h.st⟩

/-- Replacing the value and type of a `let` by updating its entry. -/
theorem LOut.update
    {decl decl' : LetDecl .impure} {k : Code .impure} {s : CompilerM.State}
    (hp : LPre (.let decl k) s) (he : decl'.fvarId = decl.fvarId) (ht : decl'.type = decl.type)
    : LOut (.let decl k) (.let decl' k) s { s with lctx := s.lctx.addLetDecl decl' } := by
  have hfr : LCtxFrame (· = decl'.fvarId) s.lctx (s.lctx.addLetDecl decl') := by
    refine ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun h => ⟨fun x d' hd' => ?_, h.2.1, h.2.2⟩⟩
    · grind [beq_eq_false_iff_ne, LCtxModel.addLetDecl, LCtxModel.letDecls]
    · simp only [LCtxModel.addLetDecl, LCtxModel.letDecls, Std.HashMap.getElem?_insert] at hd'
      split at hd'
      · cases hd'; exact ht ▸ h.1 decl.fvarId decl (Code.inLCtx_let.1 hp.inl).1
      · exact h.1 x d' hd'
  refine ⟨
    Code.inLCtx_let.2 ⟨?_, Code.InLCtx.frame hfr (fun x hx he' => ?_) (Code.inLCtx_let.1 hp.inl).2⟩,
    hfr.mono fun x hx => .inl (by rw [hx, he]; exact List.mem_cons_self),
    ⟨[], Fresh.refl _, [], by simp [Code.binders, he]⟩,
    ⟨trivial, hp.norc.2⟩,
    StoreEq.refl _
  ⟩
  · show ((s.lctx.letDecls .impure).insert decl'.fvarId decl')[decl'.fvarId]? = _
    simp
  · rw [he'.trans he] at hx; exact (List.nodup_cons.1 hp.nodup).1 hx

/-! ### Join points -/

/--
The binders of the output of a step avoid `B` if those of its input and its generated
variables do.
-/
theorem LOut.avoid
    {c c' : Code .impure} {s s' : CompilerM.State} (h : LOut c c' s s')
    {B : VarSet} (hB : ∀ x ∈ Code.binders c, ¬ B x) (hg : ∀ x, GenRange s.ngen s'.ngen x → ¬ B x)
    : ∀ x ∈ Code.binders c', ¬ B x := fun x hx => by
  rcases h.fp.genRange hx with hx | hx
  · exact hB x hx
  · exact hg x hx

/-- The facts of a join point declaration that the steps on its parts need. -/
structure JpParts
    (f : FVarId) (bn : Name) (ps : Array (Param .impure)) (t : Expr) (b k : Code .impure)
    (s : CompilerM.State)
    : Prop where
  fun_eq : (s.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩
  params
    : ∀ p ∈ ps.toList,
      (s.lctx.params .impure)[p.fvarId]? = some p ∧ (s.lctx.letDecls .impure)[p.fvarId]? = none
  pb : LPre b s
  pk : LPre k s
  fb : f ∉ Code.binders b
  fk : f ∉ Code.binders k
  fps : f ∉ ps.toList.map (·.fvarId)
  bk : ∀ x ∈ Code.binders b, x ∉ Code.binders k
  psb : ∀ x ∈ ps.toList.map (·.fvarId), x ∉ Code.binders b
  psk : ∀ x ∈ ps.toList.map (·.fvarId), x ∉ Code.binders k
  fresh : NGFresh s.ngen (Code.binders (.jp ⟨f, bn, ps, t, b⟩ k))

theorem LPre.jp
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (h : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s)
    : JpParts f bn ps t b k s := by
  obtain ⟨hlf, hlp, hlb, hlk⟩ := Code.inLCtx_jp.1 h.inl
  have hn := h.nodup
  simp only [Code.binders] at hn
  have h1 := List.nodup_cons.1 hn
  have h2 := List.nodup_append.1 h1.2
  have h3 := List.nodup_append.1 h2.1
  have hfps : f ∉ ps.toList.map (·.fvarId) := fun h => h1.1 (by simp [h])
  have hfb : f ∉ Code.binders b := fun h => h1.1 (by simp [h])
  have hfk : f ∉ Code.binders k := fun h => h1.1 (by simp [h])
  have hnb := h3.2.1
  have hnk := h2.2.1
  have hpsb := h3.2.2
  have hdisj
      : ∀ a, a ∈ ps.toList.map (·.fvarId) ∨ a ∈ Code.binders b → ∀ c ∈ Code.binders k, a ≠ c :=
    fun a ha => h2.2.2 a (List.mem_append.2 ha)
  have hsub
      : ∀ x,
        x ∈ Code.binders b ∨ x ∈ Code.binders k
          → x ∈ Code.binders (.jp ⟨f, bn, ps, t, b⟩ k) := fun x hx => by
    rcases hx with hx | hx <;> simp [Code.binders, hx]
  have hrc := (Code.noRC_jp _ _).1 h.norc
  refine ⟨
    hlf,
    hlp,
    ⟨hlb, hnb, h.fresh.sub fun x hx => hsub x (.inl hx), hrc.1⟩,
    ⟨hlk, hnk, h.fresh.sub fun x hx => hsub x (.inr hx), hrc.2⟩,
    hfb,
    hfk,
    hfps,
    fun x hx hk => hdisj x (Or.inr hx) x hk rfl,
    fun x hx hb => hpsb x hx x hb rfl,
    fun x hx hk => hdisj x (Or.inl hx) x hk rfl,
    h.fresh
  ⟩

theorem JpParts.not_gen
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (h : JpParts f bn ps t b k s)
    {g₁ g₂ : NameGenerator} (hle : NGLe s.ngen g₁)
    {x : FVarId}
    (hx : x = f ∨ x ∈ ps.toList.map (·.fvarId) ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k)
    : ¬ GenRange g₁ g₂ x := fun hr =>
  h.fresh.not_genRange hle (Code.mem_binders_jp.2 hx) hr

theorem LPre.jp_k_b
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    {s s₁ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hb : LOut b b' s s₁)
    : LPre k s₁ := by
  have hj := hp.jp
  exact ⟨
    Code.InLCtx.frame hb.fr
      (fun x hx h =>
        h.elim (fun hb' => hj.bk x hb' hx) (hj.not_gen (NGLe.refl _) (.inr (.inr (.inr hx)))))
      hj.pk.inl,
    hj.pk.nodup,
    hj.pk.fresh.mono hb.ngle,
    hj.pk.norc
  ⟩

theorem LPre.jp_b_k
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k k' : Code .impure}
    {s s₁ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hk : LOut k k' s s₁)
    : LPre b s₁ := by
  have hj := hp.jp
  exact ⟨
    Code.InLCtx.frame hk.fr
      (fun x hx h =>
        h.elim (fun hk' => hj.bk x hx hk') (hj.not_gen (NGLe.refl _) (.inr (.inr (.inl hx)))))
      hj.pb.inl,
    hj.pb.nodup,
    hj.pb.fresh.mono hk.ngle,
    hj.pb.norc
  ⟩

theorem LPre.jp_k_bw
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k : Code .impure}
    {s s₁ s₂ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hb : LOut b b' s s₁)
    (hs₂ : s₂.lctx = s₁.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩) (hg₂ : s₂.ngen = s₁.ngen)
    : LPre k s₂ := by
  have hj := hp.jp
  have hk := hp.jp_k_b hb
  have hw : LCtxFrame (· = f) s₁.lctx s₂.lctx := by
    have hfun₁ : (s₁.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩ := by
      rw [hb.fr.funs f ?_]
      · exact hj.fun_eq
      · rintro (h | h)
        · exact hj.fb h
        · exact hj.not_gen (NGLe.refl _) (.inl rfl) h
    rw [hs₂]
    exact LCtxFrame.addFunDecl _ _ ⟨f, bn, ps, t, b'⟩ rfl fun ht =>
      LCtx.TypesClosed.funParams ht (j := f) (d := ⟨f, bn, ps, t, b⟩) hfun₁ rfl
  exact
    ⟨Code.InLCtx.frame hw (fun x hx he => hj.fk (he ▸ hx)) hk.inl, hk.nodup, hg₂ ▸ hk.fresh, hk.norc⟩

/--
Any local-context frame touching only `f`, `b`, `k`, or freshly generated variables preserves the
parameter and `let` entries of `ps`.
-/
theorem JpParts.params_frame
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k : Code .impure}
    {s : CompilerM.State} (hj : JpParts f bn ps t b k s)
    {l₁ l₂ : LCtx} {g₁ g₂ : NameGenerator} (hle : NGLe s.ngen g₁)
    (hfr : LCtxFrame (fun x => x = f ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k ∨ GenRange g₁ g₂ x)
      l₁ l₂)
    {x : FVarId} (hx : x ∈ ps.toList.map (·.fvarId))
    : (l₂.params .impure)[x]? = (l₁.params .impure)[x]?
      ∧ (l₂.letDecls .impure)[x]? = (l₁.letDecls .impure)[x]? := by
  have hn : ¬(x = f ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k ∨ GenRange g₁ g₂ x) := by
    rintro (rfl | h | h | h)
    · exact hj.fps hx
    · exact hj.psb x hx h
    · exact hj.psk x hx h
    · exact hj.not_gen hle (.inr (.inl hx)) h
  exact ⟨hfr.params x hn, hfr.lets x hn⟩

/-- Assemble `LOut` for a join point from an optional parameter update and a combined body/cont frame. -/
theorem LOut.jp_mk
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ sEnd : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s)
    (hP : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId))
    (hfrP : LCtxFrame (· ∈ ps.toList.map (·.fvarId)) s.lctx s₁.lctx)
    (hletsP : ∀ x : FVarId, (s₁.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?)
    (hrecdP : ∀ q ∈ ps'.toList, (s₁.lctx.params .impure)[q.fvarId]? = some q)
    (hst₁ : StoreEq s s₁)
    (hfrR : LCtxFrame
      (fun x => x = f ∨ x ∈ Code.binders b ∨ x ∈ Code.binders k ∨ GenRange s.ngen sEnd.ngen x)
      s₁.lctx sEnd.lctx)
    (hfun : (sEnd.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps', t, b'⟩)
    (hbinl : Code.InLCtx sEnd.lctx b') (hkinl : Code.InLCtx sEnd.lctx k')
    (hfp : FreshPerm (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps', t, b'⟩ k') s.ngen sEnd.ngen)
    (hrc : Code.NoRC b' ∧ Code.NoRC k') (hstR : StoreEq s₁ sEnd)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps', t, b'⟩ k') s sEnd := by
  have hj := hp.jp
  refine ⟨
    Code.inLCtx_jp.2 ⟨hfun, fun q hq => ?_, hbinl, hkinl⟩,
    hfrP.trans' hfrR
      (fun x hx => .inl (Code.mem_binders_jp.2 (.inr (.inl hx))))
      (fun x hx => by
        rcases hx with rfl | hx | hx | hx
        · exact .inl (Code.mem_binders_jp.2 (.inl rfl))
        · exact .inl (Code.mem_binders_jp.2 (.inr (.inr (.inl hx))))
        · exact .inl (Code.mem_binders_jp.2 (.inr (.inr (.inr hx))))
        · exact .inr hx),
    hfp,
    (Code.noRC_jp ⟨f, bn, ps', t, b'⟩ k').2 hrc,
    hst₁.trans hstR
  ⟩
  have hq' : q.fvarId ∈ ps.toList.map (·.fvarId) := hP ▸ List.mem_map_of_mem hq
  have ⟨hpar, hlet⟩ := hj.params_frame (NGLe.refl _) hfrR hq'
  rw [hpar, hlet, hletsP]
  refine ⟨hrecdP q hq, ?_⟩
  obtain ⟨q₀, hq₀, he⟩ := List.mem_map.1 hq'
  rw [← he]
  exact (hj.params q₀ hq₀).2

/--
General `p → b → w → k` join-point composition covering `jp_pbwk`, `jp_bwk`, and `jp_bk`.
-/
theorem LOut.jp_bwk_gen
    {f : FVarId} {bn : Name} {ps ps' : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ s₂ s₃ s₄ : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s)
    (hP : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId))
    (hfrP : LCtxFrame (· ∈ ps.toList.map (·.fvarId)) s.lctx s₁.lctx)
    (hletsP : ∀ x : FVarId, (s₁.lctx.letDecls .impure)[x]? = (s.lctx.letDecls .impure)[x]?)
    (hrecdP : ∀ q ∈ ps'.toList, (s₁.lctx.params .impure)[q.fvarId]? = some q)
    (hg₁ : s₁.ngen = s.ngen) (hst₁ : StoreEq s s₁)
    (hb : LOut b b' s₁ s₂)
    (hw : LCtxFrame (· = f) s₂.lctx s₃.lctx)
    (hfun₃ : (s₃.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps', t, b'⟩)
    (hg₃ : s₃.ngen = s₂.ngen) (hst₃ : StoreEq s₂ s₃)
    (hk : LOut k k' s₃ s₄)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps', t, b'⟩ k') s s₄ := by
  have hj := hp.jp
  have l₁ : NGLe s.ngen s₁.ngen := hg₁ ▸ NGLe.refl _
  have l₃ : NGLe s.ngen s₃.ngen := hg₃ ▸ l₁.trans hb.ngle
  have hb_avoid_k : ∀ x ∈ Code.binders b', ¬(x ∈ Code.binders k ∨ GenRange s₃.ngen s₄.ngen x) :=
    hb.avoid
      (fun x hx h => h.elim (hj.bk x hx) (hj.not_gen l₃ (.inr (.inr (.inl hx)))))
      (fun x hx h => h.elim (fun hk' => hj.pk.fresh.not_genRange l₁ hk' hx)
        (fun h' => GenRange.disj (hg₃ ▸ Nat.le_refl _) hx h'))
  have hb_avoid_f : ∀ x ∈ Code.binders b', ¬ x = f :=
    hb.avoid (fun x hx he => hj.fb (he ▸ hx)) (fun x hx he => hj.not_gen l₁ (.inl he) hx)
  have hnf : ¬(f ∈ Code.binders k ∨ GenRange s₃.ngen s₄.ngen f) := fun h =>
    h.elim hj.fk (hj.not_gen l₃ (.inl rfl))
  refine LOut.jp_mk hp hP hfrP hletsP hrecdP hst₁
    ((hb.fr.trans' hw
      (fun _ hx => hx.elim (fun h => .inr (.inl h))
        (fun h => .inr (.inr (.inr (GenRange.of_le l₁ (hg₃ ▸ hk.ngle.2) h)))))
      (fun _ hx => .inl hx)).trans' hk.fr
      (fun _ hx => hx)
      (fun _ hx => hx.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (GenRange.of_le l₃ (Nat.le_refl _) h))))))
    (by rw [hk.fr.funs f hnf]; exact hfun₃)
    (Code.InLCtx.frame hk.fr hb_avoid_k (Code.InLCtx.frame hw hb_avoid_f hb.inl))
    hk.inl
    ?_
    ⟨hb.norc, hk.norc⟩
    ((hb.st.trans hst₃).trans hk.st)
  obtain ⟨ts, hf, dr, hpm⟩ := FreshPerm.jp' f bn ps t hb.fp (hg₃ ▸ hk.fp)
  exact ⟨ts, hg₁ ▸ hf, dr, by simpa [Code.binders, hP] using hpm⟩

/-- `S.go` and `Code.insertResetReuse` on a join point: the value, its update, the continuation. -/
theorem LOut.jp_bwk
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ s₂ s₃ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hb : LOut b b' s s₁)
    (hs₂ : s₂.lctx = s₁.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩) (hg₂ : s₂.ngen = s₁.ngen)
    (hst₂ : StoreEq s₁ s₂) (hk : LOut k k' s₂ s₃)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps, t, b'⟩ k') s s₃ := by
  have hj := hp.jp
  have hfun₁ : (s₁.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩ := by
    rw [hb.fr.funs f (fun h => h.elim hj.fb (hj.not_gen (NGLe.refl _) (.inl rfl)))]; exact hj.fun_eq
  exact LOut.jp_bwk_gen hp rfl (LCtxFrame.refl _ _) (fun _ => rfl) (fun q hq => (hj.params q hq).1)
    rfl (StoreEq.refl _) hb
    (hs₂ ▸ LCtxFrame.addFunDecl _ _ ⟨f, bn, ps, t, b'⟩ rfl fun ht =>
      LCtx.TypesClosed.funParams ht (j := f) (d := ⟨f, bn, ps, t, b⟩) hfun₁ rfl)
    (by rw [hs₂]; exact LCtx.funDecls_addFunDecl_self) hg₂ hst₂ hk

/-- `D.go` on a join point: the continuation, the value, its update. -/
theorem LOut.jp_kbw
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b b' k k' : Code .impure}
    {s s₁ s₂ s₃ : CompilerM.State} (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hk : LOut k k' s s₁)
    (hb : LOut b b' s₁ s₂) (hs₃ : s₃.lctx = s₂.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩)
    (hg₃ : s₃.ngen = s₂.ngen) (hst₃ : StoreEq s₂ s₃)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps, t, b'⟩ k') s s₃ := by
  have hj := hp.jp
  have l₁ := hk.ngle
  have hk_avoid_b : ∀ x ∈ Code.binders k', ¬(x ∈ Code.binders b ∨ GenRange s₁.ngen s₂.ngen x) :=
    hk.avoid
      (fun x hx h => h.elim (fun hb' => hj.bk x hb' hx) (hj.not_gen l₁ (.inr (.inr (.inr hx)))))
      (fun x hx h => h.elim (fun hb' => hj.pb.fresh.not_genRange (NGLe.refl _) hb' hx)
        (fun h' => GenRange.disj (Nat.le_refl _) hx h'))
  have hfun₂ : (s₂.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩ := by
    rw [hb.fr.funs f (fun h => h.elim hj.fb (hj.not_gen l₁ (.inl rfl))),
      hk.fr.funs f (fun h => h.elim hj.fk (hj.not_gen (NGLe.refl _) (.inl rfl)))]
    exact hj.fun_eq
  have hw : LCtxFrame (· = f) s₂.lctx s₃.lctx :=
    hs₃ ▸ LCtxFrame.addFunDecl _ _ ⟨f, bn, ps, t, b'⟩ rfl fun ht =>
      LCtx.TypesClosed.funParams ht (j := f) (d := ⟨f, bn, ps, t, b⟩) hfun₂ rfl
  have hk_avoid_f : ∀ x ∈ Code.binders k', ¬ x = f :=
    hk.avoid (fun x hx he => hj.fk (he ▸ hx)) (fun x hx he => hj.not_gen (NGLe.refl _) (.inl he) hx)
  have hb_avoid_f : ∀ x ∈ Code.binders b', ¬ x = f :=
    hb.avoid (fun x hx he => hj.fb (he ▸ hx)) (fun x hx he => hj.not_gen l₁ (.inl he) hx)
  exact LOut.jp_mk hp rfl (LCtxFrame.refl _ _) (fun _ => rfl) (fun q hq => (hj.params q hq).1)
    (StoreEq.refl _)
    ((hk.fr.trans' hb.fr
      (fun _ hx => hx.elim (fun h => .inr (.inr (.inl h)))
        (fun h => .inr (.inr (.inr (GenRange.of_le (NGLe.refl _) (hg₃ ▸ hb.ngle.2) h)))))
      (fun _ hx => hx.elim (fun h => .inr (.inl h))
        (fun h => .inr (.inr (.inr (GenRange.of_le l₁ (hg₃ ▸ Nat.le_refl _) h)))))).trans' hw
      (fun _ hx => hx) (fun _ hx => .inl hx))
    (by rw [hs₃]; exact LCtx.funDecls_addFunDecl_self)
    (Code.InLCtx.frame hw hb_avoid_f hb.inl)
    (Code.InLCtx.frame hw hk_avoid_f (Code.InLCtx.frame hb.fr hk_avoid_b hk.inl))
    (hg₃ ▸ FreshPerm.jp f bn ps t hk.fp hb.fp)
    ⟨hb.norc, hk.norc⟩
    ((hk.st.trans hb.st).trans hst₃)

/-- `S.go` on a join point whose value it does not change: the value, then the continuation. -/
theorem LOut.jp_bk
    {f : FVarId} {bn : Name} {ps : Array (Param .impure)} {t : Expr} {b k k' : Code .impure}
    {s s₁ s₂ : CompilerM.State}
    (hp : LPre (.jp ⟨f, bn, ps, t, b⟩ k) s) (hb : LOut b b s s₁) (hk : LOut k k' s₁ s₂)
    : LOut (.jp ⟨f, bn, ps, t, b⟩ k) (.jp ⟨f, bn, ps, t, b⟩ k') s s₂ := by
  have hj := hp.jp
  have hfun₁ : (s₁.lctx.funDecls .impure)[f]? = some ⟨f, bn, ps, t, b⟩ := by
    rw [hb.fr.funs f (fun h => h.elim hj.fb (hj.not_gen (NGLe.refl _) (.inl rfl)))]; exact hj.fun_eq
  exact LOut.jp_bwk_gen hp rfl (LCtxFrame.refl _ _) (fun _ => rfl) (fun q hq => (hj.params q hq).1)
    rfl (StoreEq.refl _) hb (LCtxFrame.refl _ _) hfun₁ rfl (StoreEq.refl _) hk

/-! ### The token of `S` -/

/-- `S` on `c`: a fresh token `w`, `S.go` from `s₁`, and the `reset` binding `w` recorded. -/
theorem LOut.token
    {c c' : Code .impure} {s₀ s₁ s₂ s₃ : CompilerM.State} {w : FVarId} {d : LetDecl .impure}
    (hp : LPre c s₀) (hs₁ : s₁.lctx = s₀.lctx) (hst₁ : StoreEq s₀ s₁)
    (hf₁ : Fresh s₀.ngen s₁.ngen [w]) (hgo : LOut c c' s₁ s₂) (hd : d.fvarId = w)
    (ht : d.type.hasFVar = false) (hs₃ : s₃.lctx = s₂.lctx.addLetDecl d) (hg₃ : s₃.ngen = s₂.ngen)
    (hst₃ : StoreEq s₂ s₃)
    : LOut c (.let d c') s₀ s₃ := by
  have l₁ := Fresh.ngle hf₁
  have h02 := LOut.ngen hs₁ hst₁ l₁ hgo
  have hwr : GenRange s₀.ngen s₁.ngen w := hf₁.2.2.2 w (List.mem_singleton_self w)
  have hw : LCtxFrame (· = w) s₂.lctx s₃.lctx := by
    rw [hs₃, ← hd]; exact LCtxFrame.addLetDecl _ _ ht
  have hwc' : ∀ x ∈ Code.binders c', ¬ x = w :=
    hgo.avoid
      (fun x hx he => hp.fresh.not_genRange (NGLe.refl _) hx (he ▸ hwr))
      (fun x hx he => GenRange.disj (Nat.le_refl _) hwr (he ▸ hx))
  obtain ⟨ts, hf, dr, hperm⟩ := hgo.fp
  refine ⟨
    Code.inLCtx_let.2 ⟨?_, Code.InLCtx.frame hw hwc' hgo.inl⟩,
    h02.fr.trans' hw
      (fun x hx =>
        hx.imp id fun hx => GenRange.of_le (NGLe.refl _) (by rw [hg₃]; exact Nat.le_refl _) hx)
      (fun x hx => .inr (hx ▸ GenRange.of_le (NGLe.refl _) (by rw [hg₃]; exact hgo.ngle.2) hwr)),
    ⟨[w] ++ ts, hg₃ ▸ hf₁.trans hf, dr, ?_⟩,
    ⟨trivial, hgo.norc⟩,
    h02.st.trans hst₃
  ⟩
  · show ((s₃.lctx.letDecls .impure))[d.fvarId]? = some d
    rw [hs₃]
    show ((s₂.lctx.letDecls .impure).insert d.fvarId d)[d.fvarId]? = some d
    simp
  · simp only [Code.binders, hd, List.cons_append]
    classical
    rw [List.perm_iff_count] at hperm ⊢
    intro x
    have c := hperm x
    simp only [List.count_cons, List.count_append, List.count_nil] at c ⊢
    omega

/-- Erasing `k'` and returning `d` keeps `LOut` from `k`. -/
theorem LOut.erase_return
    {k k' : Code .impure} {s s₁ : CompilerM.State} (ho : LOut k k' s s₁) (d : FVarId)
    : LOut k (.return d) s { s₁ with lctx := s₁.lctx.eraseCode k' } :=
  ⟨
    trivial,
    ho.fr.trans' (LCtxFrame.eraseCode k' s₁.lctx) (fun _ hx => hx) (fun _ hx => ho.fp.genRange hx),
    ⟨[], Fresh.nil ho.ngle, Code.binders k, by simp [Code.binders]⟩,
    trivial,
    ho.st
  ⟩

/-! ### `cases` -/

theorem Code.binders_cases_cons
    {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {as : List (Alt .impure)}
    : Code.binders (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩)
      = Code.binders a.getCode ++ Code.binders (.cases ⟨tn, rt, d, ⟨as⟩⟩) := by
  simp only [Code.binders]; cases a <;> rfl

theorem Code.inLCtx_cases_cons
    {l : LCtx} {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {as : List (Alt .impure)}
    : Code.InLCtx l (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩)
      ↔ Code.InLCtx l a.getCode ∧ Code.InLCtx l (.cases ⟨tn, rt, d, ⟨as⟩⟩) := by
  cases a with
  | alt _ _ _ h => nomatch h
  | _ => simp only [Code.all_cases_mk, Alts.all_cons, Code.HeadInLCtx, true_and]

theorem LPre.cases_head
    {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {as : List (Alt .impure)}
    {s : CompilerM.State} (h : LPre (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩) s)
    : LPre a.getCode s := by
  have hn := h.nodup
  rw [Code.binders_cases_cons] at hn
  exact ⟨
    (Code.inLCtx_cases_cons.1 h.inl).1,
    (List.nodup_append.1 hn).1,
    h.fresh.sub fun x hx => by rw [Code.binders_cases_cons]; exact List.mem_append_left _ hx,
    ((Alts.all_cons _ _).1 h.norc.2).1
  ⟩

theorem LPre.cases_tail
    {tn : Name} {rt : Expr} {d : FVarId} {a : Alt .impure} {as : List (Alt .impure)}
    {s s₁ : CompilerM.State} {b : Code .impure}
    (h : LPre (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩) s) (ha : LOut a.getCode b s s₁)
    : LPre (.cases ⟨tn, rt, d, ⟨as⟩⟩) s₁ := by
  have hn := h.nodup
  rw [Code.binders_cases_cons] at hn
  have hf := h.fresh
  rw [Code.binders_cases_cons] at hf
  have hfr : NGFresh s.ngen (Code.binders (.cases ⟨tn, rt, d, ⟨as⟩⟩)) :=
    hf.sub fun x hx => List.mem_append_right _ hx
  refine ⟨
    Code.InLCtx.frame ha.fr
      (fun x hx h' =>
        h'.elim
          (fun ha' => (List.nodup_append.1 hn).2.2 x ha' x hx rfl)
          (fun hr => hfr.not_genRange (NGLe.refl _) hx hr))
      (Code.inLCtx_cases_cons.1 h.inl).2,
    (List.nodup_append.1 hn).2.1,
    hfr.mono ha.ngle,
    ⟨trivial, ((Alts.all_cons _ _).1 h.norc.2).2⟩
  ⟩

theorem LOut.cases_nil
    {tn : Name} {rt : Expr} {d : FVarId} {s : CompilerM.State}
    (h : LPre (.cases ⟨tn, rt, d, ⟨[]⟩⟩) s)
    : LOut (.cases ⟨tn, rt, d, ⟨[]⟩⟩) (.cases ⟨tn, rt, d, ⟨[]⟩⟩) s s :=
  LOut.refl h

theorem LOut.cases_cons
    {tn : Name} {rt : Expr} {d : FVarId} {a b : Alt .impure} {as bs : List (Alt .impure)}
    {s s₁ s₂ : CompilerM.State}
    (hp : LPre (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩) s) (ha : LOut a.getCode b.getCode s s₁)
    (hr : LOut (.cases ⟨tn, rt, d, ⟨as⟩⟩) (.cases ⟨tn, rt, d, ⟨bs⟩⟩) s₁ s₂)
    : LOut (.cases ⟨tn, rt, d, ⟨a :: as⟩⟩) (.cases ⟨tn, rt, d, ⟨b :: bs⟩⟩) s s₂ := by
  have hn := hp.nodup
  rw [Code.binders_cases_cons] at hn
  have hf := hp.fresh
  rw [Code.binders_cases_cons] at hf
  have l₁ := ha.ngle
  have l₂ := hr.ngle
  have hav
      : ∀ x ∈ Code.binders b.getCode,
        ¬(x ∈ Code.binders (.cases ⟨tn, rt, d, ⟨as⟩⟩) ∨ GenRange s₁.ngen s₂.ngen x) :=
    ha.avoid
      (fun x hx h' =>
        h'.elim
          (fun hr' => (List.nodup_append.1 hn).2.2 x hx x hr' rfl)
          (fun hg => hf.not_genRange l₁ (List.mem_append_left _ hx) hg))
      (fun x hx h' =>
        h'.elim
          (fun hr' => hf.not_genRange (NGLe.refl _) (List.mem_append_right _ hr') hx)
          (fun hg => GenRange.disj (Nat.le_refl _) hx hg))
  obtain ⟨ts₁, hf₁, dr₁, hp₁⟩ := ha.fp
  obtain ⟨ts₂, hf₂, dr₂, hp₂⟩ := hr.fp
  refine ⟨
    Code.inLCtx_cases_cons.2 ⟨Code.InLCtx.frame hr.fr hav ha.inl, hr.inl⟩,
    ha.fr.trans' hr.fr (fun x hx => ?_) (fun x hx => ?_),
    ⟨ts₁ ++ ts₂, hf₁.trans hf₂, dr₁ ++ dr₂, ?_⟩,
    ⟨trivial, (Alts.all_cons _ _).2 ⟨ha.norc, hr.norc.2⟩⟩,
    ha.st.trans hr.st
  ⟩
  · rw [Code.binders_cases_cons]
    rcases hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    · exact .inr (GenRange.of_le (NGLe.refl _) l₂.2 hx)
  · rw [Code.binders_cases_cons]
    rcases hx with hx | hx
    · exact .inl (List.mem_append_right _ hx)
    · exact .inr (GenRange.of_le l₁ (Nat.le_refl _) hx)
  · rw [Code.binders_cases_cons, Code.binders_cases_cons]
    classical
    rw [List.perm_iff_count] at hp₁ hp₂ ⊢
    intro x
    have c₁ := hp₁ x
    have c₂ := hp₂ x
    simp only [List.count_append] at c₁ c₂ ⊢
    omega

/--
Two post-passing triples of the same deterministic program combine into one with both outputs.
-/
theorem triple_conj
    {α : Type} {x : ReuseM α} {E : Exception → Prop} {P₁ P₂ : RAssn}
    {O₁ O₂ : Context → CompilerM.Context → CompilerM.State → α → CompilerM.State → Prop}
    (h₁ : ∀ post : α → RAssn,
      ⦃fun r c s => P₁ r c s ∧ ∀ a s', O₁ r c s a s' → post a r c s'⦄ x ⦃post; E⦄)
    (h₂ : ∀ post : α → RAssn,
      ⦃fun r c s => P₂ r c s ∧ ∀ a s', O₂ r c s a s' → post a r c s'⦄ x ⦃post; E⦄)
    (post : α → RAssn)
    : ⦃fun r c s => P₁ r c s ∧ P₂ r c s ∧ ∀ a s', O₁ r c s a s' → O₂ r c s a s' → post a r c s'⦄
      x
      ⦃post; E⦄ :=
  CompilerM.triple_conj_reader h₁ h₂ post

/-- `triple_conj` for a program returning a pair. -/
theorem triple_conj₂
    {β γ : Type} {x : ReuseM (β × γ)} {E : Exception → Prop} {P₁ P₂ : RAssn}
    {O₁ O₂ : Context → CompilerM.Context → CompilerM.State → β → γ → CompilerM.State → Prop}
    (h₁ : ∀ post : β × γ → RAssn,
      ⦃fun r c s => P₁ r c s ∧ ∀ a b s', O₁ r c s a b s' → post (a, b) r c s'⦄ x ⦃post; E⦄)
    (h₂ : ∀ post : β × γ → RAssn,
      ⦃fun r c s => P₂ r c s ∧ ∀ a b s', O₂ r c s a b s' → post (a, b) r c s'⦄ x ⦃post; E⦄)
    (post : β × γ → RAssn)
    : ⦃fun r c s =>
      P₁ r c s ∧ P₂ r c s ∧ ∀ a b s', O₁ r c s a b s' → O₂ r c s a b s' → post (a, b) r c s'⦄
      x
      ⦃post; E⦄ :=
  Triple.of_pre
    (triple_conj
      (O₁ := fun r c s p s' => O₁ r c s p.1 p.2 s')
      (O₂ := fun r c s p s' => O₂ r c s p.1 p.2 s')
      (fun post => Triple.of_pre (h₁ post) fun _ _ _ h => ⟨h.1, fun a b s' => h.2 (a, b) s'⟩)
      (fun post => Triple.of_pre (h₂ post) fun _ _ _ h => ⟨h.1, fun a b s' => h.2 (a, b) s'⟩)
      post)
    fun _ _ _ h => ⟨h.1, h.2.1, fun p s' => h.2.2 p.1 p.2 s'⟩

/--
`mapM` over the alternatives of a `cases` in a monad over `CompilerM`, each step an `LOut` of the
code of its alternative, with an invariant `I` that the steps keep and a relation `Rel` that may be
weakened to larger generator ranges.
-/
theorem alts_mapM_lout
    {m : Type → Type} {Pred EPosts Rd : Type} [Monad m] [LawfulMonad m] [PartialOrder Pred]
    [PartialOrder EPosts] [MonadicWP m Pred EPosts] [MonadicWP.IsLaxDistrib m]
    [StateAssn Pred Rd CompilerM.State]
    {β : Type} {E : EPosts} (f : Alt .impure → m β) (code : β → Alt .impure)
    (Rel : Alt .impure → β → NameGenerator → NameGenerator → Prop)
    (I : Rd → CompilerM.State → Prop)
    (tn : Name) (rt : Expr) (d : FVarId)
    (hRel : ∀ a b g₁ g₂ G₁ G₂, Rel a b g₁ g₂ → NGLe G₁ g₁ → NGLe g₂ G₂ → Rel a b G₁ G₂)
    (xs : Array (Alt .impure))
    (hI : ∀ a ∈ xs, ∀ r s s' b, I r s → LOut a.getCode (code b).getCode s s' → I r s')
    (post : Array β → Pred)
    : Triple (xs.mapM f)
      (StateAssn.pp
        (fun r s =>
          (∀ a ∈ xs, ∀ post : β → Pred,
              Triple (f a)
                (StateAssn.pp
                  (fun r s => LPre a.getCode s ∧ I r s)
                  (fun _ s b s' => LOut a.getCode (code b).getCode s s' ∧ Rel a b s.ngen s'.ngen)
                  post)
                post E)
            ∧ LPre (.cases ⟨tn, rt, d, xs⟩) s ∧ I r s)
        (fun _ s bs s' =>
          LOut (.cases ⟨tn, rt, d, xs⟩) (.cases ⟨tn, rt, d, bs.map code⟩) s s'
            ∧ AlphaEqv.ListRel (fun a b => Rel a b s.ngen s'.ngen) xs.toList bs.toList)
        post)
      post E := by
  refine ⟨StateAssn.pp_elim
    (fun _ _ h => h.1)
    fun hf =>
      PartialOrder.rel_trans
        (StateAssn.pp_mono (g := id)
          (fun _ _ h => ⟨h.2.1, h.2.2, fun _ ha => ha⟩)
          fun _ _ _ _ _ h => ⟨by have := h.1; rw [← Array.toList_map] at this; exact this, h.2⟩)
        (Array.mapM_pp f E
          (fun l r s => LPre (.cases ⟨tn, rt, d, ⟨l⟩⟩) s ∧ I r s ∧ ∀ a ∈ l, a ∈ xs.toList)
          (fun a r s => LPre a.getCode s ∧ I r s)
          (fun a _ s b s' => LOut a.getCode (code b).getCode s s' ∧ Rel a b s.ngen s'.ngen)
          (fun l _ s bs s' =>
            LOut (.cases ⟨tn, rt, d, ⟨l⟩⟩) (.cases ⟨tn, rt, d, ⟨bs.map code⟩⟩) s s'
              ∧ AlphaEqv.ListRel (fun a b => Rel a b s.ngen s'.ngen) l bs)
          (fun _ _ _ _ hp => ⟨hp.1.cases_head, hp.2.1⟩)
          (fun _ _ _ _ _ _ hp hb => ⟨
            hp.1.cases_tail hb.1,
            hI _ (Array.mem_toList_iff.1 (hp.2.2 _ (by simp))) _ _ _ _ hp.2.1 hb.1,
            fun a ha => hp.2.2 a (by simp [ha])
          ⟩)
          (fun _ _ hp => ⟨LOut.cases_nil hp.1, trivial⟩)
          (fun _ _ _ _ _ _ _ _ hp hb hbs => ⟨
            LOut.cases_cons hp.1 hb.1 hbs.1,
            hRel _ _ _ _ _ _ hb.2 (NGLe.refl _) hbs.1.ngle,
            AlphaEqv.ListRel.imp (fun _ _ h => hRel _ _ _ _ _ _ h hb.1.ngle (NGLe.refl _)) hbs.2
          ⟩)
          xs
          (fun a ha => hf a ha)
          post).le_wp⟩

/-- `alts_mapM_lout` in `ReaderT ρ CompilerM`, unfolded so that `vcgen` uses it directly. -/
theorem alts_mapM_loutR
    {ρ β : Type} {E : Exception → Prop}
    (f : Alt .impure → ReaderT ρ CompilerM β) (code : β → Alt .impure)
    (Rel : Alt .impure → β → NameGenerator → NameGenerator → Prop) (I : ρ → CompilerM.State → Prop)
    (tn : Name) (rt : Expr) (d : FVarId)
    (hRel : ∀ a b g₁ g₂ G₁ G₂, Rel a b g₁ g₂ → NGLe G₁ g₁ → NGLe g₂ G₂ → Rel a b G₁ G₂)
    (xs : Array (Alt .impure))
    (hI : ∀ a ∈ xs, ∀ r s s' b, I r s → LOut a.getCode (code b).getCode s s' → I r s')
    (post : Array β → ρ → CompilerM.Assn)
    : ⦃fun r c s =>
      ((∀ a ∈ xs, ∀ post : β → ρ → CompilerM.Assn,
            ⦃fun r c s =>
              (LPre a.getCode s ∧ I r s)
                ∧ ∀ b s',
                  LOut a.getCode (code b).getCode s s' → Rel a b s.ngen s'.ngen → post b r c s'⦄
            f a
            ⦃post; E⦄)
          ∧ LPre (.cases ⟨tn, rt, d, xs⟩) s ∧ I r s)
        ∧ ∀ bs s',
          LOut (.cases ⟨tn, rt, d, xs⟩) (.cases ⟨tn, rt, d, bs.map code⟩) s s'
            → AlphaEqv.ListRel (fun a b => Rel a b s.ngen s'.ngen) xs.toList bs.toList
            → post bs r c s'⦄
      xs.mapM f
      ⦃post; E⦄ := by
  have h :=
    alts_mapM_lout (E := E) f code Rel
      (fun r s => I r.1 s)
      tn rt d hRel xs
      (fun a ha r s s' b => hI a ha r.1 s s' b)
      post
  unfold_pp at h
  exact h

/-- `alts_mapM_lout` in `CompilerM`, unfolded so that `vcgen` uses it directly. -/
theorem alts_mapM_loutC
    {β : Type} {E : Exception → Prop} (f : Alt .impure → CompilerM β) (code : β → Alt .impure)
    (Rel : Alt .impure → β → NameGenerator → NameGenerator → Prop)
    (I : CompilerM.State → Prop)
    (tn : Name) (rt : Expr) (d : FVarId)
    (hRel : ∀ a b g₁ g₂ G₁ G₂, Rel a b g₁ g₂ → NGLe G₁ g₁ → NGLe g₂ G₂ → Rel a b G₁ G₂)
    (xs : Array (Alt .impure))
    (hI : ∀ a ∈ xs, ∀ s s' b, I s → LOut a.getCode (code b).getCode s s' → I s')
    (post : Array β → CompilerM.Assn)
    : ⦃fun c s =>
      ((∀ a ∈ xs, ∀ post : β → CompilerM.Assn,
            ⦃fun c s =>
              (LPre a.getCode s ∧ I s)
                ∧ ∀ b s',
                  LOut a.getCode (code b).getCode s s' → Rel a b s.ngen s'.ngen → post b c s'⦄
            f a
            ⦃post; E⦄)
          ∧ LPre (.cases ⟨tn, rt, d, xs⟩) s ∧ I s)
        ∧ ∀ bs s',
          LOut (.cases ⟨tn, rt, d, xs⟩) (.cases ⟨tn, rt, d, bs.map code⟩) s s'
            → AlphaEqv.ListRel (fun a b => Rel a b s.ngen s'.ngen) xs.toList bs.toList
            → post bs c s'⦄
      xs.mapM f
      ⦃post; E⦄ := by
  have h :=
    alts_mapM_lout (E := E) f code Rel
      (fun _ s => I s)
      tn rt d hRel xs
      (fun a ha _ s s' b => hI a ha s s' b)
      post
  unfold_pp at h
  exact h

/-! ## `S` -/

theorem listRel_fst_eq
    : ∀ {xs : List (Alt .impure)} {ps : List (Alt .impure × Bool)},
      AlphaEqv.ListRel (fun a p => p.2 = false → p.1 = a) xs ps → (ps.map Prod.snd).any id = false
        → ps.map Prod.fst = xs
  | [], [], _, _ => rfl
  | a :: as, p :: ps, ⟨h, hs⟩, hany => by
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff, id] at hany ⊢
    rw [h hany.1, listRel_fst_eq hs hany.2]
  | [], _ :: _, h, _
  | _ :: _, [], h, _ =>
    h.elim

theorem S_go_lctx (info : CtorInfo) (w : FVarId)
    : ∀ c : Code .impure, ∀ post : Code .impure × Bool → RAssn,
      ⦃fun r ctx s =>
        LPre c s ∧ ∀ c' b s', LOut c c' s s' ∧ (b = false → c' = c) → post (c', b) r ctx s'⦄
      S.go info w c
      ⦃post; fun _ => True⦄ := by
  intro c
  induction c using S.go.induct with
  | case11 _ _ hne ih | case8 _ _ _ _ _ _ _ ih | case9 _ _ _ _ _ ih | case10 _ _ _ _ ih =>
    intro post
    have := ih
    clear ih
    rw [S.go]
    vcgen
    all_goals first | exact hne | skip
    · rename_i hp _; first | exact hp.let | exact hp.letValues | exact hp.sset | exact hp.uset
    · rename_i hp h s' hk hb
      simp only [Code.updateCont!]
      first
      | exact h _ _ _ ⟨LOut.let hp hk, fun h0 => by rw [hb h0]⟩
      | exact h _ _ _ ⟨LOut.letValues hp hk, fun h0 => by rw [hb h0]⟩
      | exact h _ _ _ ⟨LOut.sset hk, fun h0 => by rw [hb h0]⟩
      | exact h _ _ _ ⟨LOut.uset hk, fun h0 => by rw [hb h0]⟩
  | case4 | case5 | case6 | case7 =>
    intro post
    rw [S.go]
    vcgen
    rename_i hp h
    exact h _ _ _ ⟨LOut.refl hp, fun _ => rfl⟩
  | case12 | case13 | case14 | case15 | case16 =>
    intro post
    exact ⟨fun _ _ _ h => nomatch h.1.norc.root⟩
  | case1 fv bn ty info' ys hc k ih =>
    intro post
    have := ih
    clear ih
    rw [S.go]
    vcgen
    all_goals
      first
      | exact ‹LPre _ _›.let
      | (
          apply ‹∀ c' b s', LOut _ c' _ s' ∧ _ → post (c', b) _ _ s'›
          first
          | (
              simp only [Code.updateCont!]
              rename_i hk hb
              exact ⟨LOut.let ‹LPre _ _› hk, fun h0 => by rw [hb h0]⟩
            )
          | exact ⟨LOut.update ‹LPre _ _› rfl rfl, by simp⟩
        )
  | case2 decl k ihv ihk =>
    intro post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hv := ihv
    have hk := ihk
    clear ihv ihk
    rw [S.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    · rename_i hp _; exact hp.jp.pb
    · rename_i hp h b' ch s₁ hb hbc hch
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      let s₂ : CompilerM.State := { s₁ with lctx := s₁.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩ }
      exact h _ _ _ ⟨
        LOut.jp_bwk (s₂ := s₂) hp hb rfl rfl (StoreEq.refl _)
          (LOut.refl (hp.jp_k_bw (s₂ := s₂) hb rfl rfl)),
        by simp [hch]
      ⟩
    · rename_i hp _ _ _ _ hb _ _; exact hp.jp_k_b hb
    · rename_i hp h b' ch s₁ hb hbc hch k' ch' s₂ hk hkc
      obtain rfl := hbc (by simpa using hch)
      simp only [Code.updateCont!]
      exact h _ _ _ ⟨LOut.jp_bk hp hb hk, fun h0 => by rw [hkc h0]⟩
  | case3 cs ih =>
    intro post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hstep : ∀ a ∈ alts, ∀ post' : Alt .impure × Bool → RAssn,
        ⦃fun r c s =>
          (LPre a.getCode s ∧ True)
            ∧ ∀ b s', LOut a.getCode b.1.getCode s s' → (b.2 = false → b.1 = a) → post' b r c s'⦄
        (do
          let __x ← S.go info w a.getCode
          pure (a.updateCode __x.fst, __x.snd) : ReuseM (Alt .impure × Bool))
        ⦃post'; fun _ => True⦄ := fun a ha post' => by
      have iha := ih a ha
      clear ih
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt _ k _ | default k =>
        simp only [Alt.getCode] at iha ⊢
        vcgen
        · rename_i hp _; exact hp
        · grind [Alt.updateCode]
    clear ih
    have hm : ∀ post' : Array (Alt .impure × Bool) → RAssn,
        ⦃fun r c s =>
          LPre (Code.cases ⟨tn, rt, d, alts⟩) s
            ∧ ∀ bs s',
              LOut (Code.cases ⟨tn, rt, d, alts⟩) (Code.cases ⟨tn, rt, d, bs.map Prod.fst⟩) s s'
                → AlphaEqv.ListRel (fun a p => p.2 = false → p.1 = a) alts.toList bs.toList
                → post' bs r c s'⦄
        (alts.mapM fun a => do
          let __x ← S.go info w a.getCode
          pure (a.updateCode __x.fst, __x.snd))
        ⦃post'; fun _ => True⦄ := fun post' =>
      ⟨fun r c s ⟨hp, h⟩ =>
        (alts_mapM_loutR (β := Alt .impure × Bool) (E := fun _ => True)
          (fun a => do
            let __x ← S.go info w a.getCode
            pure (a.updateCode __x.fst, __x.snd))
          Prod.fst
          (fun a p _ _ => p.2 = false → p.1 = a)
          (fun _ _ => True)
          tn rt d
          (fun _ _ _ _ _ _ h _ _ => h)
          alts
          (fun _ _ _ _ _ _ h _ => h)
          post').le_wp r c s ⟨⟨hstep, hp, trivial⟩, h⟩⟩
    rw [S.go]
    dsimp only [Cases.alts]
    vcgen [hm]
    · rename_i hp _; exact hp
    · rename_i hp h s' ho hr
      simp only [Code.updateAlts!, Cases.updateAlts, Array.fst_unzip,
        Array.snd_unzip]
      refine h _ _ _ ⟨ho, fun h0 => ?_⟩
      rcases alts with ⟨alts⟩
      rcases result with ⟨result⟩
      have := listRel_fst_eq hr (by simpa using h0)
      simp only [List.map_toArray, this]

theorem S_lctx (x : FVarId) (info : CtorInfo) (c : Code .impure) (post : Code .impure → RAssn)
    : ⦃fun r ctx s => LPre c s ∧ ∀ c' s', LOut c c' s s' → post c' r ctx s'⦄
      S x info c
      ⦃post; fun _ => True⦄ := by
  have hgo := fun w => S_go_lctx info w c
  rw [S]
  vcgen
  · rename_i hp _
    exact hp.ngen rfl (Fresh.ngle (Fresh.next _))
  · rename_i s hp h s₂ ho _ _
    exact h _ _
      (LOut.token (s₁ := { s with ngen := s.ngen.next }) hp rfl (StoreEq.refl _) (Fresh.next _) ho
        rfl (Expr.hasFVar_const _ _) rfl rfl (StoreEq.refl _))
  · rename_i s hp h s₂ ho hb hch
    obtain rfl := hb (by simpa using hch)
    exact h _ _
      (LOut.ngen (s₁ := { s with ngen := s.ngen.next }) rfl (StoreEq.refl _)
        (Fresh.ngle (Fresh.next _)) ho)

/-! ## `D` -/

theorem D_go_lctx (x : FVarId) (info : CtorInfo)
    : ∀ c (post : Code .impure × Bool → RAssn),
      ⦃fun r ctx s => LPre c s ∧ ∀ c' b s', LOut c c' s s' → post (c', b) r ctx s'⦄
      D.go x info c
      ⦃post; fun _ => True⦄ := by
  apply D.go.induct x
    (motive2 := fun c =>
      ∀ post : Code .impure → RAssn,
        ⦃fun r ctx s => LPre c s ∧ ∀ c' s', LOut c c' s s' → post c' r ctx s'⦄
        D x info c
        ⦃post; fun _ => True⦄)
  case case20 =>
    intro c ih post
    have hgo := ih
    clear ih
    rw [D]
    vcgen [S_lctx]
    · rename_i hp _; exact hp
    · rename_i hp h s₁ ho _; exact h _ _ ho
    · rename_i hp h s₁ ho _; exact ho.toPre hp
    · rename_i hp h s₁ ho _ c'' s₂ hS; exact h _ _ (ho.trans hS)
  case case11 | case12 | case13 | case14 =>
    intros
    rename_i post
    rw [D.go]
    vcgen
    rename_i hp h _
    exact h _ _ _ (LOut.refl hp)
  case case3 | case5 | case7 | case9 =>
    intros
    rename_i hcu post
    rw [D.go]
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcu)]
    vcgen
    rename_i hp h
    exact h _ _ _ (LOut.refl hp)
  case case15 | case16 | case17 | case18 | case19 =>
    intros
    exact ⟨fun _ _ _ h => nomatch h.1.norc.root⟩
  case case4 | case6 | case8 | case10 =>
    intros
    rename_i hcu ih post
    have hk := ih
    clear ih
    rw [D.go]
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcu)]
    vcgen [S_lctx]
    all_goals
      first
      | (rename_i hp _; first | exact hp.let | exact hp.letValues | exact hp.sset | exact hp.uset)
      | (
          rename_i hp h k' b s₁ hk _ _ s₂ hS
          simp only [Code.updateCont!]
          first
          | exact h _ _ _ (LOut.let hp (hk.trans hS))
          | exact h _ _ _ (LOut.letValues hp (hk.trans hS))
          | exact h _ _ _ (LOut.sset (hk.trans hS))
          | exact h _ _ _ (LOut.uset (hk.trans hS))
        )
      | (
          rename_i hp h k' b s₁ hk _ _
          first | exact hk.toPre hp.let | exact hk.toPre hp.letValues | exact hk.toPre hp.sset | exact hk.toPre hp.uset
        )
      | (
          rename_i hp h k' b s₁ hk _ _
          simp only [Code.updateCont!]
          first
          | exact h _ _ _ (LOut.let hp hk)
          | exact h _ _ _ (LOut.letValues hp hk)
          | exact h _ _ _ (LOut.sset hk)
          | exact h _ _ _ (LOut.uset hk)
        )
      | (
          rename_i hp h k' b s₁ hk _
          simp only [Code.updateCont!]
          first
          | exact h _ _ _ (LOut.let hp hk)
          | exact h _ _ _ (LOut.letValues hp hk)
          | exact h _ _ _ (LOut.sset hk)
          | exact h _ _ _ (LOut.uset hk)
        )
  case case2 =>
    intro decl k ihk ihv post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hk := ihk
    have hv := ihv
    clear ihk ihv
    rw [D.go]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    · rename_i hp _; exact hp.jp.pk
    · rename_i hp _ _ _ _ hk; exact hp.jp_b_k hk
    · rename_i hp h k' _ s₁ hk b' _ s₂ hb
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _ _
        (LOut.jp_kbw (s₃ := { s₂ with lctx := s₂.lctx.addFunDecl ⟨f, bn, ps, t, b'⟩ }) hp hk hb rfl
          rfl (StoreEq.refl _))
  case case1 =>
    intro cs ih post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hm
        : ∀ post' : Array (Alt .impure) → RAssn,
          ⦃fun r c s =>
            LPre (.cases ⟨tn, rt, d, alts⟩) s
              ∧ ∀ bs s',
                LOut (.cases ⟨tn, rt, d, alts⟩) (.cases ⟨tn, rt, d, bs⟩) s s' → post' bs r c s'⦄
          (Cases.mk tn rt d alts).alts.mapMonoM (·.mapCodeM (D x info))
          ⦃post'; fun _ => True⦄ := by
      intro post'
      have hm :=
        alts_mapM_loutR
          (E := fun _ => True)
          (·.mapCodeM (D x info)) id
          (fun _ _ _ _ => True)
          (fun _ _ => True)
          tn rt d
          (fun _ _ _ _ _ _ h _ _ => h)
          alts
          (fun _ _ _ _ _ _ h _ => h)
          post'
      rw [Array.mapMonoM_eq_mapM]
      refine ⟨fun r c s h =>
        hm.le_wp r c s ⟨⟨?_, h.1, trivial⟩, fun bs s' ho _ => h.2 bs s' (by simpa using ho)⟩⟩
      intro a ha post''
      have iha := ih a ha
      clear ih
      rw [Alt.mapCodeM_eq]
      cases a with
      | alt _ _ _ h => nomatch h
      | ctorAlt _ k _ | default k =>
        simp only [Alt.getCode] at iha ⊢
        vcgen
        · rename_i hp _; exact hp
        · grind [Alt.updateCode]
    clear ih
    rw [D.go]
    vcgen
    · rename_i hp _ _ _; exact hp
    · simp_all [Code.updateAlts!, Cases.updateAlts]
    · rename_i hp h _ _; exact h _ _ _ (LOut.refl hp)

theorem D_lctx (x : FVarId) (info : CtorInfo) (c : Code .impure) (post : Code .impure → RAssn)
    : ⦃fun r ctx s => LPre c s ∧ ∀ c' s', LOut c c' s s' → post c' r ctx s'⦄
      D x info c
      ⦃post; fun _ => True⦄ := by
  have hgo := D_go_lctx x info c
  rw [D]
  vcgen [S_lctx]
  · rename_i hp _; exact hp
  · rename_i hp h s₁ ho _; exact h _ _ ho
  · rename_i hp h s₁ ho _; exact ho.toPre hp
  · rename_i hp h s₁ ho _ c'' s₂ hS; exact h _ _ (ho.trans hS)

/-! ## `Code.insertResetReuse` -/

theorem insertResetReuse_lctx
    : ∀ c (post : Code .impure → RAssn),
      ⦃fun r ctx s => LPre c s ∧ ∀ c' s', LOut c c' s s' → post c' r ctx s'⦄
      c.insertResetReuse
      ⦃post; fun _ => True⦄ := by
  intro c
  induction c using Code.insertResetReuse.induct with
  | case3 _ _ _ k ih | case4 decl k ih | case5 _ _ _ k _ ih | case6 _ _ _ _ _ k _ ih =>
    intro post
    have := ih
    clear ih
    rw [Code.insertResetReuse]
    vcgen
    · rename_i hp _; first | exact hp.let | exact hp.letValues | exact hp.sset | exact hp.uset
    · rename_i hp h k' s' hk
      simp only [Code.updateCont!]
      first
      | exact h _ _ (LOut.let hp hk)
      | exact h _ _ (LOut.letValues hp hk)
      | exact h _ _ (LOut.sset hk)
      | exact h _ _ (LOut.uset hk)
  | case7 | case8 | case9 | case10 =>
    intro post
    rw [Code.insertResetReuse]
    vcgen
    rename_i hp h
    exact h _ _ (LOut.refl hp)
  | case11 | case12 | case13 | case14 | case15 =>
    intro post
    exact ⟨fun _ _ _ h => nomatch h.1.norc.root⟩
  | case2 decl k ihv ihk =>
    intro post
    rcases decl with ⟨f, bn, ps, t, b⟩
    simp only [FunDecl.value] at ihv
    have hv := ihv
    have hk := ihk
    clear ihv ihk
    rw [Code.insertResetReuse]
    simp only [FunDecl.value, FunDecl.updateValue, FunDecl.params, FunDecl.type]
    vcgen
    · rename_i hp _; exact hp.jp.pb
    · rename_i hp _ s₁ hb
      exact hp.jp_k_bw (s₂ := { s₁ with lctx := s₁.lctx.addFunDecl ⟨f, bn, ps, t, value⟩ }) hb rfl
        rfl
    · rename_i hp h s₁ hb s₃ hk
      simp only [Code.updateFun!, FunDecl.fvarId, FunDecl.binderName]
      exact h _ _
        (LOut.jp_bwk (s₂ := { s₁ with lctx := s₁.lctx.addFunDecl ⟨f, bn, ps, t, value⟩ }) hp hb rfl
          rfl (StoreEq.refl _) hk)
  | case1 cs ih =>
    intro post
    rcases cs with ⟨tn, rt, d, alts⟩
    have hD := D_lctx
    have hstep : ∀ (alreadyFound borrowed : Bool),
        ∀ a ∈ alts, ∀ post' : Alt .impure → RAssn,
          ⦃fun r c s =>
            (LPre a.getCode s ∧ True)
              ∧ ∀ b s', LOut a.getCode (id b).getCode s s' → True → post' b r c s'⦄
          (do
            let alt ← a.mapCodeM (·.insertResetReuse)
            match alt with
            | .ctorAlt info k =>
              if !(← read).relaxedReuse && reconstructsDiscr d info k then
                eraseCode k
                return alt.updateCode (.return d)
              if info.isScalar || alreadyFound || borrowed then
                return alt
              else
                return alt.updateCode (← D d info k)
            | .default .. => return alt : ReuseM (Alt .impure))
          ⦃post'; fun _ => True⦄ := fun alreadyFound borrowed a ha post' => by
      have iha := ih a ha
      clear ih
      cases a with
      | ctorAlt i k hk =>
        rw [Alt.mapCodeM_eq]
        simp only [Alt.getCode] at iha ⊢
        vcgen
        all_goals
          first
          | assumption
          | (
              exfalso
              have heq := ‹Alt.updateCode _ _ = _›
              simp [Alt.updateCode] at heq
              done
            )
          | skip
        all_goals
          try
            (
              have heq := ‹Alt.updateCode _ _ = _›
              simp only [Alt.updateCode, Alt.ctorAlt.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
            )
        all_goals try simp only [Alt.updateCode]
        all_goals
          first
          | exact ‹LOut _ _ _ _›.toPre ‹LPre _ _›
          | (
              apply ‹∀ b s', LOut k _ _ s' → post' b _ _ s'›
              first
              | exact ‹LOut k _ _ _›.trans ‹LOut _ _ _ _›
              | exact ‹LOut k _ _ _›.erase_return d
              | exact ‹LOut k _ _ _›
            )
      | default k =>
        rw [Alt.mapCodeM_eq]
        simp only [Alt.getCode] at iha ⊢
        vcgen
        all_goals
          first
          | assumption
          | (
              exfalso
              have heq := ‹Alt.updateCode _ _ = _›
              simp [Alt.updateCode] at heq
              done
            )
          | skip
        rename_i h k' s' ho _ _
        simp only [Alt.updateCode]
        exact h _ _ ho
      | alt _ _ _ h => nomatch h
    clear ih
    rw [Code.insertResetReuse]
    refine ⟨fun r c s ⟨hp, h⟩ => ?_⟩
    simp only [Cases.alts, Cases.discr, ReaderT.wp_apply_eq, MonadReader.read, readThe,
      MonadReaderOf.read, ReaderT.read, MonadWithReader.withReader, MonadWithReaderOf.withReader,
      ReaderT.run, withTheReader, Bind.bind, Pure.pure, ReaderT.bind, ReaderT.pure,
      StateT.wp_apply_eq, Except.wp_apply_eq, StateT.run, StateT.bind, StateT.pure,
      Except.bind, Except.pure]
    split
    · trivial
    · rename_i v heq
      have hm := (alts_mapM_loutR (β := Alt .impure)
        (E := fun _ => True)
        (fun (a : Alt .impure) => (do
          let alt ← a.mapCodeM (·.insertResetReuse)
          match alt with
          | .ctorAlt info k =>
            if !(← read).relaxedReuse && reconstructsDiscr d info k then
              eraseCode k
              return alt.updateCode (.return d)
            if info.isScalar || r.alreadyFound.contains d ||
                r.ownedness.getD d Ownedness.bot == Ownedness.borrow then
              return alt
            else
              return alt.updateCode (← D d info k)
          | .default .. => return alt : ReuseM (Alt .impure)))
        id
        (fun _ _ _ _ => True)
        (fun _ _ => True)
        tn rt d
        (fun _ _ _ _ _ _ h _ _ => h)
        alts
        (fun _ _ _ _ _ _ h _ => h)
        (fun alts' _ c' s' => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! alts') r c' s')).le_wp
        { r with alreadyFound := r.alreadyFound.insert d } c s
        ⟨⟨hstep (r.alreadyFound.contains d) (r.ownedness.getD d .bot == .borrow), hp, trivial⟩,
          fun alts' s' ho _ => by
            simp only [Code.updateAlts!, Cases.updateAlts]
            exact h _ _ (by simpa using ho)⟩
      simp only [ReaderT.wp_apply_eq, StateT.wp_apply_eq, Except.wp_apply_eq,
        ReaderT.run, StateT.run, Bind.bind, Pure.pure] at hm
      have hmap_eq : ∀ (f₁ f₂ : Alt .impure → ReuseM (Alt .impure)),
          (∀ a, f₁ a = f₂ a) →
          Array.mapM f₁ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s =
          Array.mapM f₂ alts
            { alreadyFound := r.alreadyFound.insert d, relaxedReuse := r.relaxedReuse,
              ownedness := r.ownedness } c s := fun f₁ f₂ hf => by rw [funext hf]
      exact Eq.ndrec
        (motive := fun x =>
          pushExcept (fun y => post ((Code.cases ⟨tn, rt, d, alts⟩).updateAlts! y.fst) r c y.snd)
            (fun _ => True) x)
        hm
        ((hmap_eq _ _ fun a =>
          congrArg (ReaderT.bind (a.mapCodeM fun x => x.insertResetReuse)) (funext fun alt => by
            cases alt with
            | ctorAlt _ _ _ | default _ => rfl
            | alt _ _ _ hh => nomatch hh)).trans heq)

end Lean.Compiler.LCNF.ResetReuseSpec
