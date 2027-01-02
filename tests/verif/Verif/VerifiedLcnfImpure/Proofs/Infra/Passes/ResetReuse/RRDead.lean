module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.RRLemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ReadIn
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.SetsFollow
import all Lean.Compiler.LCNF.Basic

/-!
`Code.RRDead X T JL W c₁ c₂` refines `Code.RR` for the liveness of reset targets and tokens: every
inserted `reset` resets a variable of the fixed set `X`, its token is in `T`, and its target is not
read after it, where the join points outside `c₂` read as `JL` says and those of `c₂` read as their
bodies in `c₂`. `W` are the tokens in scope that the inserted `reuse`s may use, and the token of an
inserted `reuse` is not read after it.

If the reset targets of `c₁` are disjoint from `X` and `T`, the `reset`s of `c₁` that are dead
stay dead (`Code.RRDead.resetsDead`), and likewise for the tokens of its `reuse`s
(`Code.RRDead.reusesDead`). Two steps with disjoint target and token sets compose
(`Code.RRDead.trans`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem

abbrev VarSet := FVarId → Prop

@[grind]
def VarSet.add (W : VarSet) (w : FVarId) : VarSet := fun y => y = w ∨ W y

/-- The join point reads in the continuation of `jp j ps b`, as in `Code.ReadIn`. -/
@[grind]
def JLExt (JL : FVarId → FVarId → Prop) (j : FVarId) (ps : Array (Param .impure)) (b : Code .impure)
    : FVarId → FVarId → Prop := fun j' y =>
  if j' = j then Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId) else JL j' y

mutual

/-- `Code.ReadIn JL c y` only depends on `JL · y`. -/
theorem Code.ReadIn.mono_at
    {JL JL' : FVarId → FVarId → Prop} {y : FVarId} (hJ : ∀ j, JL' j y → JL j y)
    : ∀ c : Code .impure, Code.ReadIn JL' c y → Code.ReadIn JL c y
  | .let decl k, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.mono_at hJ k))
  | .letValues ps _ _ k _, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (And.imp_right (Code.ReadIn.mono_at hJ k))
  | .jp ⟨j, _, ps, _, b⟩ k, h => by
    simp only [Code.ReadIn] at h ⊢
    refine Code.ReadIn.mono_at (fun j' hz => ?_) k h
    by_cases hj : j' = j
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact ⟨Code.ReadIn.mono_at hJ b hz.1, hz.2⟩
    · simp only [hj, ↓ reduceIte] at hz ⊢
      exact hJ j' hz
  | .jmp j as, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_left (hJ j)
  | .cases ⟨_, _, d, ⟨alts⟩⟩, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Alts.ReadIn.mono_at hJ alts)
  | .return x, h =>
    h
  | .returnValues _ _, h =>
    h
  | .unreach _, h =>
    h
  | .sset x _ _ _ _ k _, h
  | .uset x _ _ k _, h => by
    simp only [Code.ReadIn] at h ⊢
    exact h.imp_right (Or.imp_right (Code.ReadIn.mono_at hJ k))
  | .oset .., h
  | .setTag .., h
  | .inc .., h
  | .dec .., h
  | .del .., h
  | .fun .., h => by
    simp only [Code.ReadIn] at h

theorem Alts.ReadIn.mono_at
    {JL JL' : FVarId → FVarId → Prop} {y : FVarId} (hJ : ∀ j, JL' j y → JL j y)
    : ∀ alts : List (Alt .impure), Alts.ReadIn JL' alts y → Alts.ReadIn JL alts y
  | [], h => h
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => by
    simp only [Alts.ReadIn] at h ⊢
    exact h.imp (Code.ReadIn.mono_at hJ k) (Alts.ReadIn.mono_at hJ alts)

end

/-! ## The relation -/

mutual

inductive Code.RRDeadCore (allowRec : Bool) (X T : VarSet)
  : (FVarId → FVarId → Prop) → VarSet → Code .impure → Code .impure → Prop
  | reset {JL W c₁ c₂} (w : FVarId) (bn : Name) (ty : Expr) (n : Nat) (x : FVarId)
    : X x → T w → ¬ Code.ReadIn JL c₂ x → Code.RRDeadCore allowRec X T JL (W.add w) c₁ c₂
      → Code.RRDeadCore allowRec X T JL W c₁ (.let ⟨w, bn, ty, .reset n x⟩ c₂)
  | let {JL W} (decl : LetDecl .impure) {k₁ k₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.let decl k₁) (.let decl k₂)
  | letValues {JL W} (ps : Array (Param .impure)) (f : Name) (args : Array (Arg .impure)) {k₁ k₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.letValues ps f args k₁) (.letValues ps f args k₂)
  | reuse
    {JL W}
    (decl : LetDecl .impure) (w : FVarId) (i : CtorInfo) (u : Bool) (ys : Array (Arg .impure))
    {k₁ k₂}
    : W w → ¬ Code.ReadIn JL k₂ w → decl.value = .ctor i ys
      → Code.RRDeadCore allowRec X T JL W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.let decl k₁)
        (.let { decl with value := .reuse w i u ys } k₂)
  | reconstruct {JL W} (x : FVarId) (info : CtorInfo) {c₁}
    : allowRec = true → IsReconstruct x info c₁
      → Code.RRDeadCore allowRec X T JL W c₁ (.return x)
  | jp {JL W} (j : FVarId) (bn : Name) (ps₁ ps₂ : Array (Param .impure)) (ty : Expr) {b₁ b₂ k₁ k₂}
    : Params.BorrowEq ps₁ ps₂ → Code.RRDeadCore allowRec X T JL W b₁ b₂
      → Code.RRDeadCore allowRec X T (JLExt JL j ps₂ b₂) W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.jp ⟨j, bn, ps₁, ty, b₁⟩ k₁)
        (.jp ⟨j, bn, ps₂, ty, b₂⟩ k₂)
  | cases {JL W} (tn : Name) (rt : Expr) (d : FVarId) {alts₁ alts₂}
    : Alts.RRDeadCore allowRec X T JL W alts₁ alts₂
      → Code.RRDeadCore allowRec X T JL W (.cases ⟨tn, rt, d, ⟨alts₁⟩⟩)
        (.cases ⟨tn, rt, d, ⟨alts₂⟩⟩)
  | sset {JL W} (x : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr) {k₁ k₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.sset x i offset y ty k₁) (.sset x i offset y ty k₂)
  | uset {JL W} (x : FVarId) (i : Nat) (y : FVarId) {k₁ k₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂
      → Code.RRDeadCore allowRec X T JL W (.uset x i y k₁) (.uset x i y k₂)
  | return {JL W} (x : FVarId) : Code.RRDeadCore allowRec X T JL W (.return x) (.return x)
  | returnValues {JL W} (args : Array (Arg .impure))
    : Code.RRDeadCore allowRec X T JL W (.returnValues args) (.returnValues args)
  | jmp {JL W} (j : FVarId) (args : Array (Arg .impure))
    : Code.RRDeadCore allowRec X T JL W (.jmp j args) (.jmp j args)
  | unreach {JL W} (type : Expr) : Code.RRDeadCore allowRec X T JL W (.unreach type) (.unreach type)

inductive Alts.RRDeadCore (allowRec : Bool) (X T : VarSet)
  : (FVarId → FVarId → Prop) → VarSet → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {JL W} : Alts.RRDeadCore allowRec X T JL W [] []
  | ctorAlt {JL W} (info : CtorInfo) {k₁ k₂ alts₁ alts₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂ → Alts.RRDeadCore allowRec X T JL W alts₁ alts₂
      → Alts.RRDeadCore allowRec X T JL W (.ctorAlt info k₁ :: alts₁) (.ctorAlt info k₂ :: alts₂)
  | default {JL W} {k₁ k₂ alts₁ alts₂}
    : Code.RRDeadCore allowRec X T JL W k₁ k₂ → Alts.RRDeadCore allowRec X T JL W alts₁ alts₂
      → Alts.RRDeadCore allowRec X T JL W (.default k₁ :: alts₁) (.default k₂ :: alts₂)

end

abbrev Code.RRDead := Code.RRDeadCore true

abbrev Alts.RRDead := Alts.RRDeadCore true

mutual

/-- The discriminants of the `cases` of `c` are in `P`. -/
def Code.DiscrsIn (P : VarSet) : Code .impure → Prop
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.DiscrsIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.DiscrsIn P b ∧ Code.DiscrsIn P k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ => P d ∧ Alts.DiscrsIn P alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.DiscrsIn (P : VarSet) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.DiscrsIn P k ∧ Alts.DiscrsIn P alts

end

mutual

/-- The join points declared in `c`. -/
def Code.jps : Code .impure → List FVarId
  | .let _ k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.jps k
  | .jp ⟨j, _, _, _, b⟩ k => j :: (Code.jps b ++ Code.jps k)
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.jps alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.jps : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.jps k ++ Alts.jps alts

end

/-! ## Basic properties -/

mutual

/-- A condition on all code holds of the join points. -/
theorem Code.All.jps {P : Code .impure → Prop}
    : ∀ {c : Code .impure},
      Code.All P c → ∀ j ∈ Code.jps c, ∃ decl k, decl.fvarId = j ∧ P (.jp decl k)
  | .jp ⟨i, n, ps, t, b⟩ k, h, j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨⟨j, n, ps, t, b⟩, k, rfl, h.1⟩
    · exact (List.mem_append.1 hj).elim (Code.All.jps h.2.1 j) (Code.All.jps h.2.2 j)
  | .cases ⟨_, _, _, ⟨_⟩⟩, h, j, hj =>
    Alts.All.jps h.2 j hj
  | .let _ k, h, j, hj
  | .oset _ _ _ k _, h, j, hj
  | .uset _ _ _ k _, h, j, hj
  | .sset _ _ _ _ _ k _, h, j, hj
  | .setTag _ _ k _, h, j, hj
  | .inc _ _ _ _ k _, h, j, hj
  | .dec _ _ _ _ _ k _, h, j, hj
  | .del _ k _, h, j, hj
  | .letValues _ _ _ k _, h, j, hj =>
    Code.All.jps (c := k) h.2 j hj
  | .jmp .., _, _, hj
  | .return .., _, _, hj
  | .returnValues .., _, _, hj
  | .unreach .., _, _, hj
  | .fun .., _, _, hj =>
    nomatch hj

theorem Alts.All.jps {P : Code .impure → Prop}
    : ∀ {alts : List (Alt .impure)},
      Alts.All P alts → ∀ j ∈ Alts.jps alts, ∃ decl k, decl.fvarId = j ∧ P (.jp decl k)
  | [], _, _, hj => nomatch hj
  | .ctorAlt _ _ _ :: _, h, j, hj
  | .default _ :: _, h, j, hj
  | .alt _ _ _ _ :: _, h, j, hj =>
    (List.mem_append.1 hj).elim (Code.All.jps h.1 j) (Alts.All.jps h.2 j)

end

theorem IsReconstruct.readIn_discr
    {JL : FVarId → FVarId → Prop} {x : FVarId} {info : CtorInfo} {c : Code .impure}
    (h : IsReconstruct x info c) : Code.ReadIn JL c x := by
  obtain ⟨hpos, _, _, hgo⟩ := h
  rcases hsz : info.size with _ | n
  · omega
  · rw [hsz] at hgo
    cases c with
    | «let» d next =>
      obtain ⟨hv, _⟩ := hgo
      simp only [Code.ReadIn, hv, LetValue.fv]
      exact .inl trivial
    | _ => exact hgo.elim

theorem IsReconstructGo.jps_nil {x : FVarId} {info : CtorInfo}
    : ∀ {n : Nat} {acc : List FVarId} {c : Code .impure},
      IsReconstructGo x info n acc c → Code.jps c = []
  | 0, _, .let _ (.return _), _ => rfl
  | _ + 1, _, .let _ next, ⟨_, hgo⟩ => by simp only [Code.jps]; exact IsReconstructGo.jps_nil hgo
  | 0, _, .let _ (.let ..), h | 0, _, .let _ (.jp ..), h | 0, _, .let _ (.cases ..), h
  | 0, _, .let _ (.sset ..), h | 0, _, .let _ (.uset ..), h | 0, _, .let _ (.oset ..), h
  | 0, _, .let _ (.setTag ..), h | 0, _, .let _ (.inc ..), h | 0, _, .let _ (.dec ..), h
  | 0, _, .let _ (.del ..), h | 0, _, .let _ (.letValues ..), h
  | 0, _, .let _ (.returnValues ..), h | 0, _, .let _ (.jmp ..), h | 0, _, .let _ (.unreach ..), h
  | 0, _, .letValues .., h | 0, _, .returnValues .., h
  | 0, _, .jp .., h | 0, _, .cases .., h | 0, _, .sset .., h | 0, _, .uset .., h
  | 0, _, .oset .., h | 0, _, .setTag .., h | 0, _, .inc .., h | 0, _, .dec .., h
  | 0, _, .del .., h | 0, _, .jmp .., h | 0, _, .return .., h | 0, _, .unreach .., h
  | _ + 1, _, .letValues .., h | _ + 1, _, .returnValues .., h
  | _ + 1, _, .jp .., h | _ + 1, _, .cases .., h | _ + 1, _, .sset .., h | _ + 1, _, .uset .., h
  | _ + 1, _, .oset .., h | _ + 1, _, .setTag .., h | _ + 1, _, .inc .., h | _ + 1, _, .dec .., h
  | _ + 1, _, .del .., h | _ + 1, _, .jmp .., h | _ + 1, _, .return .., h | _ + 1, _, .unreach .., h =>
    h.elim

theorem IsReconstruct.jps_nil {x : FVarId} {info : CtorInfo} {c : Code .impure}
    (h : IsReconstruct x info c) : Code.jps c = [] :=
  IsReconstructGo.jps_nil h.2.2.2

mutual

theorem Code.RRDeadCore.refl {b : Bool} {X T : VarSet}
    : ∀ {JL : FVarId → FVarId → Prop} {W : VarSet} (c : Code .impure),
      Code.NoRC c → Code.RRDeadCore b X T JL W c c
  | _, _, .let decl k, h => .let decl (Code.RRDeadCore.refl k h.2)
  | _, _, .letValues ps f args k _, h => .letValues ps f args (Code.RRDeadCore.refl k h.2)
  | _, _, .jp ⟨j, bn, ps, t, b⟩ k, h =>
    .jp j bn ps ps t (Params.BorrowEq.refl ps) (Code.RRDeadCore.refl b h.2.1)
      (Code.RRDeadCore.refl k h.2.2)
  | _, _, .cases ⟨tn, rt, d, ⟨alts⟩⟩, h =>
    .cases tn rt d (Alts.RRDeadCore.refl alts h.2)
  | _, _, .sset x i o y t k _, h =>
    .sset x i o y t (Code.RRDeadCore.refl k h.2)
  | _, _, .uset x i y k _, h =>
    .uset x i y (Code.RRDeadCore.refl k h.2)
  | _, _, .return x, _ =>
    .return x
  | _, _, .returnValues args _, _ =>
    .returnValues args
  | _, _, .jmp j as, _ =>
    .jmp j as
  | _, _, .unreach t, _ =>
    .unreach t
  | _, _, .oset .., h
  | _, _, .setTag .., h
  | _, _, .inc .., h
  | _, _, .dec .., h
  | _, _, .del .., h =>
    nomatch h.root

theorem Alts.RRDeadCore.refl {b : Bool} {X T : VarSet}
    : ∀ {JL : FVarId → FVarId → Prop} {W : VarSet} (alts : List (Alt .impure)),
      Alts.NoRC alts → Alts.RRDeadCore b X T JL W alts alts
  | _, _, [], _ => .nil
  | _, _, .ctorAlt info k _ :: alts, h =>
    .ctorAlt info (Code.RRDeadCore.refl k h.1) (Alts.RRDeadCore.refl alts h.2)
  | _, _, .default k :: alts, h => .default (Code.RRDeadCore.refl k h.1) (Alts.RRDeadCore.refl alts h.2)

end

theorem Code.RRDead.refl {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet}
    (c : Code .impure) (h : Code.NoRC c) : Code.RRDead X T JL W c c :=
  Code.RRDeadCore.refl c h

/-- Reads of variables that are neither reset nor tokens are reads of the input. -/
theorem Code.RRDeadCore.readIn
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {y : FVarId} (hX : ¬ X y) (hW : ¬ W y)
    {JL₁ JL₂ : FVarId → FVarId → Prop} (hJ : ∀ j, JL₂ j y → JL₁ j y)
    : Code.ReadIn JL₂ c₂ y → Code.ReadIn JL₁ c₁ y := by
  induction h using
        Code.RRDeadCore.rec
          (motive_2 := fun _ W alts₁ alts₂ _ =>
            ¬ W y
              → ∀ {JL₁ JL₂ : FVarId → FVarId → Prop},
                (∀ j, JL₂ j y → JL₁ j y) → Alts.ReadIn JL₂ alts₂ y → Alts.ReadIn JL₁ alts₁ y)
      generalizing JL₁ JL₂
    <;> grind [Code.ReadIn, Alts.ReadIn, LetValue.fv, IsReconstruct.readIn_discr]

theorem Code.RRDeadCore.mono_rec
    {b₁ b₂ : Bool} (hb : b₁ = true → b₂ = true)
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b₁ X T JL W c₁ c₂)
    : Code.RRDeadCore b₂ X T JL W c₁ c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun JL W alts₁ alts₂ _ => Alts.RRDeadCore b₂ X T JL W alts₁ alts₂)
    <;> grind [Code.RRDeadCore, Alts.RRDeadCore]

theorem Code.RRDeadCore.mono
    {b : Bool} {X T X' : VarSet} {JL JL' : FVarId → FVarId → Prop} {W W' : VarSet}
    {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂) (hX : ∀ x, X x → X' x) (hW : ∀ w, W w → W' w)
    (hJ : ∀ x, X x ∨ T x ∨ W x → ∀ j, JL' j x → JL j x)
    : Code.RRDeadCore b X' T JL' W' c₁ c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          ∀ {JL' : FVarId → FVarId → Prop} {W' : VarSet},
            (∀ w, W w → W' w) → (∀ x, X x ∨ T x ∨ W x → ∀ j, JL' j x → JL j x)
              → Alts.RRDeadCore b X' T JL' W' alts₁ alts₂)
    generalizing JL' W'
  case jp j bn ps₁ ps₂ ty _ _ _ _ hp _ _ ihb ihk =>
    refine .jp j bn ps₁ ps₂ ty hp (ihb hW hJ) (ihk hW fun x hx j' hj' => ?_)
    have := @Code.ReadIn.mono_at _ _ x (hJ x hx)
    grind
  all_goals grind [Code.RRDeadCore, Alts.RRDeadCore, Code.ReadIn.mono_at]

theorem Code.RRDeadCore.monoT
    {b : Bool} {X T T' : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂) (hT : ∀ x, T x → T' x)
    : Code.RRDeadCore b X T' JL W c₁ c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun JL W alts₁ alts₂ _ => Alts.RRDeadCore b X T' JL W alts₁ alts₂)
    <;> grind [Code.RRDeadCore, Alts.RRDeadCore]

theorem Code.RRDeadCore.eq_of_isReconstructGo
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {x : FVarId} {info : CtorInfo}
    : ∀ {n : Nat} {acc : List FVarId} {a b : Code .impure},
      Code.RRDeadCore false X T JL W a b → IsReconstructGo x info n acc b → a = b
  | 0, acc, a, .let d (.return r), h, ⟨hv, hr⟩ => by
    cases h with
    | reset => simp at hv
    | reuse => simp at hv
    | «let» _ hk =>
      cases hk with
      | «return» => rfl
      | reconstruct _ _ hrec _ => cases hrec
  | n + 1, acc, a, .let d next, h, ⟨hv, hgo⟩ => by
    cases h with
    | reset => simp at hv
    | reuse => simp at hv
    | «let» _ hk =>
      exact congrArg (Code.let d) (Code.RRDeadCore.eq_of_isReconstructGo hk hgo)
  | 0, _, _, .let _ (.let ..), _, h | 0, _, _, .let _ (.jp ..), _, h
  | 0, _, _, .let _ (.cases ..), _, h | 0, _, _, .let _ (.sset ..), _, h
  | 0, _, _, .let _ (.uset ..), _, h | 0, _, _, .let _ (.oset ..), _, h
  | 0, _, _, .let _ (.setTag ..), _, h | 0, _, _, .let _ (.inc ..), _, h
  | 0, _, _, .let _ (.dec ..), _, h | 0, _, _, .let _ (.del ..), _, h
  | 0, _, _, .let _ (.letValues ..), _, h | 0, _, _, .let _ (.returnValues ..), _, h
  | 0, _, _, .let _ (.jmp ..), _, h | 0, _, _, .let _ (.unreach ..), _, h
  | 0, _, _, .letValues .., _, h | 0, _, _, .returnValues .., _, h
  | 0, _, _, .jp .., _, h | 0, _, _, .cases .., _, h | 0, _, _, .sset .., _, h
  | 0, _, _, .uset .., _, h | 0, _, _, .oset .., _, h | 0, _, _, .setTag .., _, h
  | 0, _, _, .inc .., _, h | 0, _, _, .dec .., _, h | 0, _, _, .del .., _, h
  | 0, _, _, .jmp .., _, h | 0, _, _, .return .., _, h | 0, _, _, .unreach .., _, h
  | _ + 1, _, _, .letValues .., _, h | _ + 1, _, _, .returnValues .., _, h
  | _ + 1, _, _, .jp .., _, h | _ + 1, _, _, .cases .., _, h | _ + 1, _, _, .sset .., _, h
  | _ + 1, _, _, .uset .., _, h | _ + 1, _, _, .oset .., _, h | _ + 1, _, _, .setTag .., _, h
  | _ + 1, _, _, .inc .., _, h | _ + 1, _, _, .dec .., _, h | _ + 1, _, _, .del .., _, h
  | _ + 1, _, _, .jmp .., _, h | _ + 1, _, _, .return .., _, h | _ + 1, _, _, .unreach .., _, h =>
    h.elim

theorem Code.RRDeadCore.eq_of_isReconstruct
    {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {x : FVarId} {info : CtorInfo}
    {a b : Code .impure}
    (h : Code.RRDeadCore false X T JL W a b) (hr : IsReconstruct x info b) : a = b :=
  Code.RRDeadCore.eq_of_isReconstructGo h hr.2.2.2

mutual

/--
Composition of steps with disjoint target sets: the `reset`s and `reuse`s of the first step are
ordinary `let`s for the second one, which does not read the targets of the first one.
At most one of the two steps may perform `reconstruct`.
-/
theorem Code.RRDeadCore.trans
    {b₁ b₂ : Bool} (hbb : b₁ = false ∨ b₂ = false)
    {X₁ X₂ X T₁ T₂ T : VarSet} {JL : FVarId → FVarId → Prop} {W₁ W₂ W : VarSet}
    {a b c : Code .impure}
    (h₁ : Code.RRDeadCore b₁ X₁ T₁ JL W₁ a b) (h₂ : Code.RRDeadCore b₂ X₂ T₂ JL W₂ b c)
    (hd : ∀ x, X₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hT : ∀ w, W₂ w → T₂ w) (hT₁ : ∀ w, W₁ w → T₁ w)
    (hTT : ∀ x, T₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hX₁ : ∀ x, X₁ x → X x) (hX₂ : ∀ x, X₂ x → X x)
    (hTs₁ : ∀ x, T₁ x → T x) (hTs₂ : ∀ x, T₂ x → T x) (hW₁ : ∀ w, W₁ w → W w)
    (hW₂ : ∀ w, W₂ w → W w)
    : Code.RRDeadCore (b₁ || b₂) X T JL W a c :=
  match h₂ with
  | .reset w bn ty n x hx hw hr h₂ =>
    .reset w bn ty n x (hX₂ x hx) (hTs₂ w hw) hr
      (h₁.trans hbb h₂ hd
        (fun _ h => h.elim (· ▸ hw) (hT _))
        hT₁ hTT hX₁ hX₂ hTs₁ hTs₂
        (fun _ h => .inr (hW₁ _ h))
        (fun _ h => h.imp_right (hW₂ _)))
  | .let decl h₂ =>
    match h₁ with
    | .reset w bn ty n x hx hw hr h₁ =>
      .reset w bn ty n x (hX₁ x hx) (hTs₁ w hw)
        (fun hr' => hr (h₂.readIn (hd x hx).1 (fun h => (hd x hx).2 (hT _ h)) (fun _ h => h) hr'))
        (h₁.trans hbb h₂ hd hT
          (fun _ h => h.elim (· ▸ hw) (hT₁ _))
          hTT hX₁ hX₂ hTs₁ hTs₂
          (fun _ h => h.imp_right (hW₁ _))
          (fun _ h => .inr (hW₂ _ h)))
    | .let _ h₁ =>
      .let decl (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
    | .reuse d w i u ys hw hrd hv h₁ =>
      .reuse d w i u ys (hW₁ _ hw)
        (fun hr' =>
          hrd (h₂.readIn (hTT w (hT₁ w hw)).1
            (fun h => (hTT w (hT₁ w hw)).2 (hT _ h))
            (fun _ h => h)
            hr'))
        hv (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .letValues ps f args h₂ =>
    match h₁ with
    | .letValues _ _ _ h₁ =>
      .letValues ps f args (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .reuse decl w i u ys hw hrd hv h₂ =>
    match h₁, hv with
    | .reset .., hv => nomatch hv
    | .let _ h₁, hv =>
      .reuse decl w i u ys (hW₂ _ hw) hrd hv
        (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
    | .reuse .., hv => nomatch hv
  | .reconstruct x info hrec hr => by
    have hb₁ : b₁ = false := by
      rcases hbb with h | h
      · exact h
      · rw [h] at hrec; cases hrec
    subst hb₁
    have heq := Code.RRDeadCore.eq_of_isReconstruct h₁ hr
    subst heq
    exact .reconstruct x info (by simp [hrec]) hr
  | .jp j bn ps₂ ps₃ ty hp₂ hb₂ hk₂ =>
    match h₁ with
    | .jp _ _ ps₁ _ _ hp₁ hb₁ hk₁ =>
      .jp j bn ps₁ ps₃ ty (hp₁.trans hp₂)
        (hb₁.trans hbb hb₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        ((hk₁.mono
            (fun _ h => h)
            (fun _ h => h)
            fun x hx j' hj' => by
              have hn : ¬ X₂ x ∧ ¬ W₂ x := by
                rcases hx with hx | hx | hx
                · exact ⟨(hd x hx).1, fun h => (hd x hx).2 (hT _ h)⟩
                · exact ⟨(hTT x hx).1, fun h => (hTT x hx).2 (hT _ h)⟩
                · exact ⟨(hTT x (hT₁ x hx)).1, fun h => (hTT x (hT₁ x hx)).2 (hT _ h)⟩
              unfold JLExt at hj' ⊢
              split at hj'
              · simp only [‹_ = _›, ↓ reduceIte]
                rw [hp₂.fvarIds] at hj'
                exact ⟨hb₂.readIn hn.1 hn.2 (fun _ h => h) hj'.1, hj'.2⟩
              · simp only [‹¬ _ = _›, ↓ reduceIte]; exact hj').trans hbb hk₂ hd hT hT₁ hTT hX₁ hX₂
          hTs₁ hTs₂ hW₁ hW₂)
  | .cases tn rt d h₂ =>
    match h₁ with
    | .cases _ _ _ h₁ =>
      .cases tn rt d (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .sset x i o y ty h₂ =>
    match h₁ with
    | .sset _ _ _ _ _ h₁ =>
      .sset x i o y ty (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .uset x i y h₂ =>
    match h₁ with
    | .uset _ _ _ h₁ =>
      .uset x i y (h₁.trans hbb h₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .return x =>
    match h₁ with
    | .return _ => .return x
    | .reconstruct _ info hrec hr => .reconstruct x info (by simp [hrec]) hr
  | .returnValues args =>
    match h₁ with
    | .returnValues _ => .returnValues args
  | .jmp j as =>
    match h₁ with
    | .jmp _ _ => .jmp j as
  | .unreach t =>
    match h₁ with
    | .unreach _ => .unreach t

theorem Alts.RRDeadCore.trans
    {b₁ b₂ : Bool} (hbb : b₁ = false ∨ b₂ = false)
    {X₁ X₂ X T₁ T₂ T : VarSet} {JL : FVarId → FVarId → Prop} {W₁ W₂ W : VarSet}
    {a b c : List (Alt .impure)}
    (h₁ : Alts.RRDeadCore b₁ X₁ T₁ JL W₁ a b) (h₂ : Alts.RRDeadCore b₂ X₂ T₂ JL W₂ b c)
    (hd : ∀ x, X₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hT : ∀ w, W₂ w → T₂ w) (hT₁ : ∀ w, W₁ w → T₁ w)
    (hTT : ∀ x, T₁ x → ¬ X₂ x ∧ ¬ T₂ x) (hX₁ : ∀ x, X₁ x → X x) (hX₂ : ∀ x, X₂ x → X x)
    (hTs₁ : ∀ x, T₁ x → T x) (hTs₂ : ∀ x, T₂ x → T x) (hW₁ : ∀ w, W₁ w → W w)
    (hW₂ : ∀ w, W₂ w → W w)
    : Alts.RRDeadCore (b₁ || b₂) X T JL W a c :=
  match h₂ with
  | .nil =>
    match h₁ with
    | .nil => .nil
  | .ctorAlt info hk₂ ha₂ =>
    match h₁ with
    | .ctorAlt _ hk₁ ha₁ =>
      .ctorAlt info (hk₁.trans hbb hk₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        (ha₁.trans hbb ha₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
  | .default hk₂ ha₂ =>
    match h₁ with
    | .default hk₁ ha₁ =>
      .default (hk₁.trans hbb hk₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)
        (ha₁.trans hbb ha₂ hd hT hT₁ hTT hX₁ hX₂ hTs₁ hTs₂ hW₁ hW₂)

end

theorem Code.RRDeadCore.resetsIn
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {P : VarSet} (hX : ∀ x, X x → P x)
    : Code.ResetsIn P c₁ → Code.ResetsIn P c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.ResetsIn P alts₁ → Alts.ResetsIn P alts₂)
    <;> grind [Code.ResetsIn, Alts.ResetsIn]

theorem Code.RRDeadCore.discrsIn
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {P : VarSet}
    : Code.DiscrsIn P c₁ → Code.DiscrsIn P c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.DiscrsIn P alts₁ → Alts.DiscrsIn P alts₂)
    <;> grind [Code.DiscrsIn, Alts.DiscrsIn]

theorem Code.RRDeadCore.jps
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    : Code.jps c₂ = Code.jps c₁ := by
  induction h using
      Code.RRDeadCore.rec (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.jps alts₂ = Alts.jps alts₁)
    <;> grind [Code.jps, Alts.jps, IsReconstruct.jps_nil]

/--
The `reset`s of `c₁` stay dead in `c₂` when their targets `P` are neither reset again nor
tokens, and the join points outside read them at most as for `c₁`; the inserted ones are dead by
definition.
-/
theorem Code.RRDeadCore.resetsDead
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {P : VarSet} {JL₁ : FVarId → FVarId → Prop}
    (hP : ∀ y, P y → ¬ X y ∧ ¬ T y) (hW : ∀ y, P y → ¬ W y) (hJ : ∀ y, P y → ∀ j, JL j y → JL₁ j y)
    : Code.ResetsIn P c₁ → Code.ResetsDead JL₁ c₁ → Code.ResetsDead JL c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          (∀ y, P y → ¬ W y)
            → ∀ {JL₁ : FVarId → FVarId → Prop},
              (∀ y, P y → ∀ j, JL j y → JL₁ j y) → Alts.ResetsIn P alts₁ → Alts.ResetsDead JL₁ alts₁
                → Alts.ResetsDead JL alts₂)
    generalizing JL₁
  case jp JL W j _ ps₁ ps₂ _ _ _ _ _ hp hb hk ihb ihk =>
    refine fun hr hrd => ⟨ihb hW hJ hr.1 hrd.1, ihk hW (fun y hy j' hj' => ?_) hr.2 hrd.2⟩
    have := @hb.readIn _ _ _ _ _ _ _ y (hP y hy).1 (hW y hy) _ _ (hJ y hy)
    grind
  all_goals
    grind [Code.ResetsIn, Alts.ResetsIn, Code.ResetsDead, Alts.ResetsDead, Code.RRDeadCore.readIn]

theorem Alts.RRDeadCore.infos
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet}
    {alts₁ alts₂ : List (Alt .impure)}
    (h : Alts.RRDeadCore b X T JL W alts₁ alts₂)
    : alts₂.map Alt.info? = alts₁.map Alt.info? := by
  induction h using Alts.RRDeadCore.rec (motive_1 := fun _ _ _ _ _ => True) <;> simp_all [Alt.info?]

/--
`Code.RRDeadCore` preserves a condition on the instructions that holds of the inserted `reset`s,
of `return`s, that the change of a `ctor` into a `reuse` preserves, and that does not depend on
borrow annotations.
-/
theorem Code.RRDeadCore.allH
    {H : Head → Prop} (hreset : ∀ w bn ty n x, H (.let ⟨w, bn, ty, .reset n x⟩))
    (hreuse : ∀ (decl : LetDecl .impure) w (i : CtorInfo) u ys,
      decl.value = .ctor i ys → H (.let decl)
        → H (.let { decl with value := .reuse w i u ys }))
    (hjp : ∀ j bn ps₁ ps₂ t, Params.BorrowEq ps₁ ps₂ → H (.jp j bn ps₁ t) → H (.jp j bn ps₂ t))
    (hret : ∀ x, H (.return x))
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    : Code.AllH H c₁ → Code.AllH H c₂ := by
  induction h using
    Code.RRDeadCore.rec (motive_2 := fun _ _ as as' _ => Alts.AllH H as → Alts.AllH H as') with
  | reset w bn ty n x _ _ _ _ ih => exact fun hc => ⟨hreset w bn ty n x, ih hc⟩
  | «let» d _ ih => exact fun hc => ⟨hc.1, ih hc.2⟩
  | letValues _ _ _ _ ih => exact fun hc => ⟨hc.1, ih hc.2⟩
  | reuse d w i u ys _ _ hv _ ih => exact fun hc => ⟨hreuse d w i u ys hv hc.1, ih hc.2⟩
  | reconstruct x _ _ _ => exact fun _ => hret x
  | jp j bn ps₁ ps₂ t hp _ _ ihb ihk =>
    exact fun hc => ⟨hjp j bn ps₁ ps₂ t hp hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | cases tn rt d h ih =>
    exact fun hc => ⟨
      by
        simpa only [Head.lift_cases, Cases.alts, Cases.typeName, Cases.resultType, Cases.discr,
            h.infos]
          using hc.1,
      ih hc.2
    ⟩
  | sset _ _ _ _ _ _ ih | uset _ _ _ _ ih => exact fun hc => ⟨hc.1, ih hc.2⟩
  | ctorAlt _ _ _ ihk iha hc | default _ _ ihk iha hc => exact ⟨ihk hc.1, iha hc.2⟩
  | nil => trivial
  | _ => exact id

theorem Code.RRDeadCore.noRC
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    : Code.NoRC c₁ → Code.NoRC c₂ :=
  h.allH (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ => trivial)

theorem Code.RRDeadCore.jfv
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {y : FVarId}
    : Code.jfv c₂ y → Code.jfv c₁ y := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun _ _ alts₁ alts₂ _ => Alts.jfv alts₂ y → Alts.jfv alts₁ y)
    <;> grind [Code.jfv, Alts.jfv]

mutual

theorem Code.jps_sub : ∀ (c : Code .impure) {j : FVarId}, j ∈ Code.jps c → j ∈ Code.binders c
  | .let _ k, _, h => List.mem_cons_of_mem _ (Code.jps_sub k h)
  | .letValues ps _ _ k _, _, h => by
    simp only [Code.jps] at h
    simp only [Code.binders, List.mem_append]
    exact .inr (Code.jps_sub k h)
  | .jp ⟨_, _, _, _, b⟩ k, _, h => by
    simp only [Code.jps, List.mem_cons, List.mem_append] at h
    simp only [Code.binders, List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inr (Code.jps_sub b h))
    · exact .inr (Code.jps_sub k h)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, h =>
    Alts.jps_sub alts h
  | .oset _ _ _ k _, _, h
  | .uset _ _ _ k _, _, h
  | .sset _ _ _ _ _ k _, _, h
  | .setTag _ _ k _, _, h
  | .inc _ _ _ _ k _, _, h
  | .dec _ _ _ _ _ k _, _, h
  | .del _ k _, _, h =>
    Code.jps_sub k h
  | .jmp .., _, h
  | .return .., _, h
  | .returnValues .., _, h
  | .unreach .., _, h
  | .fun .., _, h => by
    simp [Code.jps] at h

theorem Alts.jps_sub
    : ∀ (alts : List (Alt .impure)) {j : FVarId}, j ∈ Alts.jps alts → j ∈ Alts.binders alts
  | [], _, h => by simp [Alts.jps] at h
  | .ctorAlt _ k _ :: alts, _, h
  | .default k :: alts, _, h
  | .alt _ _ k _ :: alts, _, h => by
    simp only [Alts.jps, List.mem_append] at h
    simp only [Alts.binders, List.mem_append]
    exact h.imp (Code.jps_sub k) (Alts.jps_sub alts)

end

mutual

/-- The token of every `reuse` of `c` is not read after the `reuse`. -/
def Code.ReusesDead (JL : FVarId → FVarId → Prop) : Code .impure → Prop
  | .let decl k =>
    (∀ w info u as h, decl.value = .reuse w info u as h → ¬ Code.ReadIn JL k w)
      ∧ Code.ReusesDead JL k
  | .jp ⟨j, _, ps, _, b⟩ k =>
    Code.ReusesDead JL b ∧ Code.ReusesDead
      (fun j' y =>
        if j' = j then
          Code.ReadIn JL b y ∧ y ∉ ps.toList.map (·.fvarId)
        else
          JL j' y)
      k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReusesDead JL alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReusesDead JL k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReusesDead (JL : FVarId → FVarId → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReusesDead JL k ∧ Alts.ReusesDead JL alts

end

/-- The token of every `reuse` of the body is not read after the `reuse`. -/
def Decl.ReusesDead (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ReusesDead (fun _ _ => False) c
  | .extern .. => True

mutual

/-- The tokens of the `reuse`s of `c` are in `P`. -/
def Code.ReusesIn (P : VarSet) : Code .impure → Prop
  | .let decl k => (∀ w info u as h, decl.value = .reuse w info u as h → P w) ∧ Code.ReusesIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.ReusesIn P b ∧ Code.ReusesIn P k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.ReusesIn P alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReusesIn P k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReusesIn (P : VarSet) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReusesIn P k ∧ Alts.ReusesIn P alts

end

theorem Code.RRDeadCore.reusesIn
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {P : VarSet} (hT : ∀ x, T x → P x) (hW : ∀ x, W x → P x)
    : Code.ReusesIn P c₁ → Code.ReusesIn P c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun _ W alts₁ alts₂ _ =>
          (∀ x, W x → P x) → Alts.ReusesIn P alts₁ → Alts.ReusesIn P alts₂)
    <;> grind [Code.ReusesIn, Alts.ReusesIn]

/--
The `reuse`s of `c₁` stay dead in `c₂` when their tokens `P` are neither reset nor tokens of the
step, and the join points outside read them at most as for `c₁`; the inserted ones are dead by
definition.
-/
theorem Code.RRDeadCore.reusesDead
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {P : VarSet} {JL₁ : FVarId → FVarId → Prop}
    (hP : ∀ y, P y → ¬ X y ∧ ¬ T y ∧ ¬ W y) (hJ : ∀ y, P y → ∀ j, JL j y → JL₁ j y)
    : Code.ReusesIn P c₁ → Code.ReusesDead JL₁ c₁ → Code.ReusesDead JL c₂ := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun JL W alts₁ alts₂ _ =>
          (∀ y, P y → ¬ X y ∧ ¬ T y ∧ ¬ W y)
            → ∀ {JL₁ : FVarId → FVarId → Prop},
              (∀ y, P y → ∀ j, JL j y → JL₁ j y) → Alts.ReusesIn P alts₁ → Alts.ReusesDead JL₁ alts₁
                → Alts.ReusesDead JL alts₂)
    generalizing JL₁
  case jp JL W j _ ps₁ ps₂ _ _ _ _ _ hp hb hk ihb ihk =>
    refine fun hr hrd => ⟨ihb hP hJ hr.1 hrd.1, ihk hP (fun y hy j' hj' => ?_) hr.2 hrd.2⟩
    have := @hb.readIn _ _ _ _ _ _ _ y (hP y hy).1 (hP y hy).2.2 _ _ (hJ y hy)
    grind
  all_goals
    grind [Code.ReusesIn, Alts.ReusesIn, Code.ReusesDead, Alts.ReusesDead, Code.RRDeadCore.readIn]

/-- The free variables of `c₂` are those of `c₁`, reset targets, and tokens in scope. -/
theorem Code.RRDeadCore.fv
    {b : Bool} {X T : VarSet} {JL : FVarId → FVarId → Prop} {W : VarSet} {c₁ c₂ : Code .impure}
    (h : Code.RRDeadCore b X T JL W c₁ c₂)
    {y : FVarId}
    : Code.fv c₂ y → Code.fv c₁ y ∨ X y ∨ W y := by
  induction h using
      Code.RRDeadCore.rec
        (motive_2 := fun _ W alts₁ alts₂ _ => Alts.fv alts₂ y → Alts.fv alts₁ y ∨ X y ∨ W y)
    <;> grind [Code.fv, Alts.fv, LetValue.fv, IsReconstruct.fv_discr]

end Lean.Compiler.LCNF.ResetReuseSpec
