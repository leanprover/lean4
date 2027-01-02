module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.InternalizeProof
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Init.Meta.Defs
import all Verif.VerifiedLcnfImpure.Base.LCtx
import Std.Data.HashMap.Lemmas

/-!
The vocabulary of the passes for the compiler state: the variables the name generator generates
(`GenFrom`, `GenRange`, `NGFresh`, `LetsFresh`), the fields of the state that a code transformation
keeps (`StoreEq`), and the entries of the local context that it changes (`LCtxFrame`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF

open Sem InternalizeSpec

/-! ## Name generators -/

/-- The variables that `g` generates from now on. -/
def GenFrom (g : NameGenerator) (y : FVarId) : Prop := ∃ i, g.idx ≤ i ∧ y = ⟨.num g.namePrefix i⟩

/-- The variables that `g` generates before it becomes `g'`. -/
def GenRange (g g' : NameGenerator) (y : FVarId) : Prop :=
  ∃ i, g.idx ≤ i ∧ i < g'.idx ∧ y = ⟨.num g.namePrefix i⟩

/--
`g` generates none of the variables `L` from now on (`NGenFresh` is `NGFresh` of `Decl.vars`).
-/
def NGFresh (g : NameGenerator) (L : List FVarId) : Prop :=
  ∀ y ∈ L, ∀ i, g.idx ≤ i → y ≠ ⟨.num g.namePrefix i⟩

/-- `g` generates no variable that `l` records as a `let` declaration. -/
def LetsFresh (g : NameGenerator) (l : LCtx) : Prop :=
  ∀ y, GenFrom g y → (l.letDecls .impure)[y]? = none

theorem GenFrom.mono {g g' : NameGenerator} (h : NGLe g g') {y : FVarId} (hy : GenFrom g' y)
    : GenFrom g y := by
  grind [NGLe, GenFrom]

theorem GenRange.genFrom {g g' : NameGenerator} {y : FVarId} (h : GenRange g g' y)
    : GenFrom g y := by
  obtain ⟨i, hi, _, rfl⟩ := h; exact ⟨i, hi, rfl⟩

/-- No variable is generated both before `g'` and after a later `g''`. -/
theorem GenRange.not_genFrom
    {g g' g'' : NameGenerator} {y : FVarId}
    (h : GenRange g g' y) (h' : GenFrom g'' y) (hle : g'.idx ≤ g''.idx)
    : False := by
  grind [GenRange, GenFrom]

/-- The variables generated in two consecutive ranges are distinct. -/
theorem GenRange.disj
    {g₁ g₂ g₃ g₄ : NameGenerator} (hle : g₂.idx ≤ g₃.idx)
    {y : FVarId} (h₁ : GenRange g₁ g₂ y) (h₂ : GenRange g₃ g₄ y)
    : False :=
  h₁.not_genFrom h₂.genFrom hle

theorem GenRange.mono
    {g₁ g₂ g₁' g₂' : NameGenerator}
    (hp : g₁'.namePrefix = g₁.namePrefix) (h₁ : g₁'.idx ≤ g₁.idx) (h₂ : g₂.idx ≤ g₂'.idx)
    {y : FVarId} (h : GenRange g₁ g₂ y)
    : GenRange g₁' g₂' y := by
  grind [GenRange]

theorem GenRange.of_le
    {G₁ g₁ g₂ G₂ : NameGenerator} (h₁ : NGLe G₁ g₁) (h₂ : g₂.idx ≤ G₂.idx)
    {y : FVarId} (h : GenRange g₁ g₂ y)
    : GenRange G₁ G₂ y :=
  GenRange.mono h₁.1.symm h₁.2 h₂ h

theorem GenRange.le
    {g g' g'' : NameGenerator} {x : FVarId} (h : GenRange g g' x) (hle : g'.idx ≤ g''.idx)
    : GenRange g g'' x :=
  h.of_le (NGLe.refl _) hle

theorem GenRange.not_gen {g g' g'' : NameGenerator} {x : FVarId} (h : GenRange g g' x)
    : ¬ GenRange g' g'' x :=
  h.disj (Nat.le_refl _)

theorem GenRange.trans {g₁ g₂ g₃ : NameGenerator} (h₁ : NGLe g₁ g₂) (h₂ : NGLe g₂ g₃) {x : FVarId}
    : GenRange g₁ g₂ x ∨ GenRange g₂ g₃ x → GenRange g₁ g₃ x
  | .inl h => h.of_le (NGLe.refl _) h₂.2
  | .inr h => h.of_le h₁ (Nat.le_refl _)

theorem GenRange.split {g₁ g₂ g₃ : NameGenerator} (h₁ : NGLe g₁ g₂) {x : FVarId}
    : GenRange g₁ g₃ x → GenRange g₁ g₂ x ∨ GenRange g₂ g₃ x := by
  grind [NGLe, GenRange]

theorem GenRange.curr (g : NameGenerator) : GenRange g g.next ⟨g.curr⟩ :=
  ⟨g.idx, Nat.le_refl _, by simp [NameGenerator.next], rfl⟩

theorem GenRange.irrefl (g : NameGenerator) (x : FVarId) : ¬ GenRange g g x := by grind [GenRange]

/-- A variable generated before `g'` is not generated from `g'` on. -/
theorem GenRange.vfresh {g g' : NameGenerator} {x : FVarId} (h : GenRange g g' x)
    : ∀ i, g'.idx ≤ i → x ≠ ⟨.num g'.namePrefix i⟩ := fun i hi he =>
  h.not_genFrom ⟨i, hi, he⟩ (Nat.le_refl _)

/-- A variable that `g'` generates from now on was not generated before. -/
theorem not_genRange_of_le {g g' : NameGenerator} {i : Nat} (hi : g'.idx ≤ i)
    : ¬ GenRange g g' ⟨.num g'.namePrefix i⟩ := fun h =>
  h.not_genFrom ⟨i, hi, rfl⟩ (Nat.le_refl _)

theorem NGFresh.mono {g g' : NameGenerator} {L : List FVarId} (h : NGFresh g L) (hle : NGLe g g')
    : NGFresh g' L := fun y hy i hi => by
  have := h y hy i (Nat.le_trans hle.2 hi); rwa [hle.1]

theorem NGFresh.sub
    {g : NameGenerator} {L L' : List FVarId} (h : NGFresh g L) (hs : ∀ y ∈ L', y ∈ L)
    : NGFresh g L' := fun y hy =>
  h y (hs y hy)

theorem NGFresh.not_genFrom
    {g : NameGenerator} {L : List FVarId} (h : NGFresh g L) {y : FVarId} (hy : y ∈ L)
    : ¬ GenFrom g y := fun ⟨i, hi, he⟩ =>
  h y hy i hi he

theorem NGFresh.not_genRange
    {g g₁ g₂ : NameGenerator} {L : List FVarId} (h : NGFresh g L) (hle : NGLe g g₁)
    {x : FVarId} (hx : x ∈ L) (hr : GenRange g₁ g₂ x)
    : False :=
  h.not_genFrom hx (hr.genFrom.mono hle)

theorem NGFresh.not_gen
    {V : List FVarId} {g g' : NameGenerator} (h : NGFresh g V) {x : FVarId} (hx : x ∈ V)
    : ¬ GenRange g g' x :=
  h.not_genRange (NGLe.refl _) hx

theorem NGenFresh.mono
    {g g' : NameGenerator} {d : Decl .impure} (h : NGenFresh g d) (hle : NGLe g g')
    : NGenFresh g' d :=
  NGFresh.mono (L := Decl.vars d) h hle

theorem NGenFresh.not_genRange
    {g g₁ g₂ : NameGenerator} {d : Decl .impure} (h : NGenFresh g d) (hle : NGLe g g₁)
    {x : FVarId} (hx : x ∈ Decl.vars d) (hr : GenRange g₁ g₂ x)
    : False :=
  NGFresh.not_genRange (L := Decl.vars d) h hle hx hr

/-! ### Generated lists -/

namespace InternalizeSpec

theorem Fresh.ngle {g g' : NameGenerator} {ts : List FVarId} (h : Fresh g g' ts) : NGLe g g' :=
  ⟨h.1, h.2.1⟩

theorem Fresh.genRange
    {g g' : NameGenerator} {xs : List FVarId} (h : Fresh g g' xs) {x : FVarId} (hx : x ∈ xs)
    : GenRange g g' x :=
  h.2.2.2 x hx

theorem Fresh.ngfresh {g g' : NameGenerator} {ts : List FVarId} (hf : Fresh g g' ts)
    : NGFresh g' ts := fun _ ht =>
  (hf.genRange ht).vfresh

theorem Fresh.not_mem_of_ngfresh
    {g g' : NameGenerator} {ts L : List FVarId} (hf : Fresh g g' ts) (h : NGFresh g L)
    {t : FVarId} (ht : t ∈ ts)
    : t ∉ L := fun hl =>
  h.not_gen hl (hf.genRange ht)

theorem Fresh.nil {g g' : NameGenerator} (h : NGLe g g') : Fresh g g' [] :=
  ⟨h.1, h.2, List.nodup_nil, by simp⟩

theorem Fresh.curr_not_mem
    {g g' : NameGenerator} {ts : List FVarId} (h : Fresh g g' ts)
    {g'' : NameGenerator} (hle : NGLe g' g'')
    : (⟨g''.curr⟩ : FVarId) ∉ ts := fun hm =>
  (h.genRange hm).disj hle.2 (GenRange.curr g'')

theorem Fresh.snoc_curr
    {g g' g'' : NameGenerator} {ts : List FVarId} (h : Fresh g g' ts) (hle : NGLe g' g'')
    : Fresh g g''.next (ts ++ [⟨g''.curr⟩]) := by
  have := (h.trans (Fresh.nil hle)).trans (Fresh.next g'')
  simpa using this

theorem Fresh.left {g g' : NameGenerator} {xs ys : List FVarId} (h : Fresh g g' (xs ++ ys))
    : Fresh g g' xs :=
  ⟨h.1, h.2.1, (List.nodup_append.1 h.2.2.1).1, fun x hx => h.2.2.2 x (List.mem_append_left _ hx)⟩

theorem Fresh.right {g g' : NameGenerator} {xs ys : List FVarId} (h : Fresh g g' (xs ++ ys))
    : Fresh g g' ys := ⟨
  h.1,
  h.2.1,
  (List.nodup_append.1 h.2.2.1).2.1,
  fun x hx => h.2.2.2 x (List.mem_append_right _ hx)
⟩

theorem Fresh.disjoint
    {g g' : NameGenerator} {xs ys : List FVarId} (h : Fresh g g' (xs ++ ys))
    {x : FVarId} (hx : x ∈ xs)
    : x ∉ ys := fun hy =>
  (List.nodup_append.1 h.2.2.1).2.2 x hx x hy rfl

end InternalizeSpec

/-! ## The local context -/

/--
`l'` agrees with `l` outside of the variables `X`, and closed types of `l` remain closed in `l'`.
-/
structure Sem.LCtxFrame (X : FVarId → Prop) (l l' : LCtx) : Prop where
  lets : ∀ x, ¬ X x → (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?
  params : ∀ x, ¬ X x → (l'.params .impure)[x]? = (l.params .impure)[x]?
  funs : ∀ x, ¬ X x → (l'.funDecls .impure)[x]? = (l.funDecls .impure)[x]?
  types : LCtx.TypesClosed l → LCtx.TypesClosed l'

theorem Sem.LCtxFrame.refl (X : FVarId → Prop) (l : LCtx) : LCtxFrame X l l :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩

theorem Sem.LCtxFrame.trans'
    {X Y Z : FVarId → Prop} {l₁ l₂ l₃ : LCtx}
    (h₁ : LCtxFrame X l₁ l₂) (h₂ : LCtxFrame Y l₂ l₃) (hX : ∀ x, X x → Z x) (hY : ∀ x, Y x → Z x)
    : LCtxFrame Z l₁ l₃ := ⟨
  fun x hx => (h₂.lets x fun h => hx (hY x h)).trans (h₁.lets x fun h => hx (hX x h)),
  fun x hx => (h₂.params x fun h => hx (hY x h)).trans (h₁.params x fun h => hx (hX x h)),
  fun x hx => (h₂.funs x fun h => hx (hY x h)).trans (h₁.funs x fun h => hx (hX x h)),
  fun h => h₂.types (h₁.types h)
⟩

theorem Sem.LCtxFrame.trans
    {X : FVarId → Prop} {l₁ l₂ l₃ : LCtx} (h₁ : LCtxFrame X l₁ l₂) (h₂ : LCtxFrame X l₂ l₃)
    : LCtxFrame X l₁ l₃ :=
  h₁.trans' h₂ (fun _ h => h) (fun _ h => h)

theorem Sem.LCtxFrame.mono
    {X Y : FVarId → Prop} {l l' : LCtx} (h : LCtxFrame X l l') (hXY : ∀ x, X x → Y x)
    : LCtxFrame Y l l' :=
  h.trans' (LCtxFrame.refl X l') hXY hXY

theorem Sem.LCtxFrame.addLetDecl (l : LCtx) (d : LetDecl .impure) (hd : d.type.hasFVar = false)
    : LCtxFrame (· = d.fvarId) l (l.addLetDecl d) := by
  refine
    ⟨fun x hx => ?_, fun _ _ => rfl, fun _ _ => rfl, fun h => ⟨fun x d' hd' => ?_, h.2.1, h.2.2⟩⟩
  · grind [beq_eq_false_iff_ne, LCtxModel.addLetDecl, LCtxModel.letDecls]
  · simp only [LCtxModel.addLetDecl, LCtxModel.letDecls, Std.HashMap.getElem?_insert] at hd'
    split at hd'
    · cases hd'; exact hd
    · exact h.1 x d' hd'

theorem Sem.LCtxFrame.addParam
    (l : LCtx) (p : Param .impure) (hp : LCtx.TypesClosed l → p.type.hasFVar = false)
    : LCtxFrame (· = p.fvarId) l (l.addParam p) := by
  refine ⟨fun _ _ => rfl, fun x hx => ?_, fun _ _ => rfl, fun h => ⟨h.1, fun x q hq => ?_, h.2.2⟩⟩
  · grind [beq_eq_false_iff_ne, LCtxModel.addParam, LCtxModel.params]
  · simp only [LCtxModel.addParam, LCtxModel.params, Std.HashMap.getElem?_insert] at hq
    split at hq
    · cases hq; exact hp h
    · exact h.2.1 x q hq

theorem Sem.LCtxFrame.addFunDecl
    (X : FVarId → Prop) (l : LCtx) (d : FunDecl .impure)
    (hd : X d.fvarId) (hps : LCtx.TypesClosed l → ∀ p ∈ d.params.toList, p.type.hasFVar = false)
    : LCtxFrame X l (l.addFunDecl d) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_, fun h => ⟨h.1, h.2.1, fun x d' h' => ?_⟩⟩
  · grind [beq_eq_false_iff_ne, LCtxModel.addFunDecl, LCtxModel.funDecls]
  · simp only [LCtxModel.addFunDecl, LCtxModel.funDecls, Std.HashMap.getElem?_insert] at h'
    split at h'
    · cases h'; exact hps h
    · exact h.2.2 x d' h'

/-- A frame keeps the `let` declarations of a name generator's future variables out. -/
theorem LetsFresh.frame
    {X : FVarId → Prop} {g : NameGenerator} {l l' : LCtx}
    (h : LetsFresh g l) (hf : LCtxFrame X l l') (hX : ∀ y, GenFrom g y → ¬ X y)
    : LetsFresh g l' := fun y hy =>
  (hf.lets y (hX y hy)).trans (h y hy)

/-- A step that keeps the `let` entries of the variables generated after it keeps `LetsFresh`. -/
theorem LetsFresh.of_eq
    {g g' : NameGenerator} {l l' : LCtx} (h : LetsFresh g l) (hle : NGLe g g')
    (hl : ∀ y, GenFrom g' y → (l'.letDecls .impure)[y]? = (l.letDecls .impure)[y]?)
    : LetsFresh g' l' := fun y hy =>
  (hl y hy).trans (h y (hy.mono hle))

/-- A step that only changes the entries of the variables it generates keeps `LetsFresh`. -/
theorem LetsFresh.step
    {g g' : NameGenerator} {l l' : LCtx} (h : LetsFresh g l) (hle : NGLe g g')
    (hl : ∀ x, ¬ GenRange g g' x → (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?)
    : LetsFresh g' l' :=
  h.of_eq hle fun _ hy => hl _ fun hg => hg.not_genFrom hy (Nat.le_refl _)

namespace Sem

/--
A pass that keeps the entries of the local context outside of the variables of its input and
the ones it generates keeps `LetsFresh`.
-/
theorem letsFresh_step
    {g g' : NameGenerator} {l l' : LCtx} {ds : List (Decl .impure)} (hl : LetsFresh g l)
    (hng : ∀ d ∈ ds, NGenFresh g d) (hp : g'.namePrefix = g.namePrefix) (hi : g.idx ≤ g'.idx)
    (hfr : ∀ x,
      ¬((∃ d ∈ ds, x ∈ Decl.vars d) ∨ GenRange g g' x)
        → (l'.letDecls .impure)[x]? = (l.letDecls .impure)[x]?)
    : LetsFresh g' l' := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := hy
  rw [hfr _ ?_]
  · exact hl _ ⟨j, Nat.le_trans hi hj, by rw [hp]⟩
  · rintro (⟨d, hd, hx⟩ | hr)
    · exact hng d hd _ hx j (Nat.le_trans hi hj) (by rw [hp])
    · exact GenRange.not_genFrom hr ⟨j, hj, rfl⟩ (Nat.le_refl _)

end Sem

end Lean.Compiler.LCNF
