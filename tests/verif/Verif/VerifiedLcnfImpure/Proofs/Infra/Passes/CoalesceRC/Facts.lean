module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Typed
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Semantics.Impure.Wp
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Wp
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Semantics.Heap.Contracts
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Adequacy.Defs
import all Lean.Compiler.LCNF.Basic

/-!
`coalesceRC` only changes the counts of `inc`s and `dec`s or drops them (`CoalRel`), so it keeps the
binders, the free variables, the well-formedness of `cases`, the types, the nullary calls and the
Impure-level semantics, which ignores reference counting instructions.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.CoalSpec

open ImpureType Sem
open Sem.Impure

/-- `c'` is `c` with the counts of `inc`s and `dec`s changed and some of them dropped. -/
inductive CoalRel : Code .impure → Code .impure → Prop
  | refl {c} : CoalRel c c
  | incK {x n n' chk p k k' h} : CoalRel k k' → CoalRel (.inc x n chk p k h) (.inc x n' chk p k' h)
  | incD {x n chk p k k' h} : CoalRel k k' → CoalRel (.inc x n chk p k h) k'
  | decK {x n n' chk p o k k' h}
    : CoalRel k k' → CoalRel (.dec x n chk p o k h) (.dec x n' chk p o k' h)
  | decD {x n chk p o k k' h} : CoalRel k k' → CoalRel (.dec x n chk p o k h) k'
  | let_ {decl k k'} : CoalRel k k' → CoalRel (.let decl k) (.let decl k')
  | letValues {rs f as k k' h} : CoalRel k k' → CoalRel (.letValues rs f as k h) (.letValues rs f as k' h)
  | jp {decl k k' b'}
    : CoalRel decl.value b' → CoalRel k k'
      → CoalRel (.jp decl k) (.jp ⟨decl.fvarId, decl.binderName, decl.params, decl.type, b'⟩ k')
  | cases {c}
    : (∀ alt ∈ c.alts.toList, CoalRel alt.getCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode))
      → CoalRel (.cases c) (.cases ⟨c.typeName, c.resultType, c.discr, coalAlts c.alts⟩)
  | del {x k k' h} : CoalRel k k' → CoalRel (.del x k h) (.del x k' h)
  | oset {x i y k k' h} : CoalRel k k' → CoalRel (.oset x i y k h) (.oset x i y k' h)
  | uset {x i y k k' h} : CoalRel k k' → CoalRel (.uset x i y k h) (.uset x i y k' h)
  | sset {x i o y ty k k' h} : CoalRel k k' → CoalRel (.sset x i o y ty k h) (.sset x i o y ty k' h)
  | setTag {x i k k' h} : CoalRel k k' → CoalRel (.setTag x i k h) (.setTag x i k' h)

theorem coal_rel : ∀ (I D : FVarId → Nat) (c : Code .impure), CoalRel c (Code.coal I D c) := by
  intro I D c
  induction I, D, c using Code.coal.induct with
  | case1 I D x n chk p k h hI ih => rw [Code.coal]; simp only [hI, ↓ reduceIte]; exact .incK ih
  | case2 I D x n chk p k h hI ih => rw [Code.coal]; simp only [hI, ↓ reduceIte]; exact .incD ih
  | case3 I D x n chk p o k h hd ih => rw [Code.coal]; simp only [hd, ↓ reduceIte]; exact .decD ih
  | case4 I D x n chk p o k h hd ih =>
    rw [Code.coal]; simp only [hd, ↓ reduceIte, Bool.false_eq_true]; exact .decK ih
  | case5 => rw [Code.coal]; exact .let_ ‹_›
  | case6 => rw [Code.coal]; exact .letValues ‹_›
  | case7 _ _ _ _ ihb ihk => rw [Code.coal]; exact .jp ihb ihk
  | case8 _ _ c ih => rw [coal_cases]; exact .cases fun alt h => ih alt (Array.mem_toList_iff.1 h)
  | case9 => rw [Code.coal]; exact .del ‹_›
  | case10 => rw [Code.coal]; exact .oset ‹_›
  | case11 => rw [Code.coal]; exact .uset ‹_›
  | case12 => rw [Code.coal]; exact .sset ‹_›
  | case13 => rw [Code.coal]; exact .setTag ‹_›
  | case14 | case15 | case16 | case17 => rw [Code.coal]; exact .refl
  | case18 _ _ _ _ h => cases h

def g0 (alt : Alt .impure) : Alt .impure :=
  alt.updateCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)

theorem coalAlts_mk (alts : List (Alt .impure)) : coalAlts ⟨alts⟩ = ⟨alts.map g0⟩ := by
  simp [coalAlts, g0]

@[simp]
theorem g0_ctor (i : CtorInfo) (k : Code .impure) (h : Purity.impure = .impure)
    : g0 (.ctorAlt i k h) = .ctorAlt i (Code.coal (fun _ => 0) (fun _ => 0) k) h := by
  simp [g0, Alt.updateCode, Alt.getCode]

@[simp]
theorem g0_default (k : Code .impure)
    : g0 (.default k) = .default (Code.coal (fun _ => 0) (fun _ => 0) k) := by
  simp [g0, Alt.updateCode, Alt.getCode]

/-- Lifting a property of the code of the alternatives to the coalesced alternatives. -/
theorem alts_lift
    {P : Code .impure → Code .impure → Prop} {AP : List (Alt .impure) → List (Alt .impure) → Prop}
    (hnil : AP [] [])
    (hctor : ∀ i k h L L',
      P k (Code.coal (fun _ => 0) (fun _ => 0) k) → AP L L'
        → AP (.ctorAlt i k h :: L) (.ctorAlt i (Code.coal (fun _ => 0) (fun _ => 0) k) h :: L'))
    (hdef : ∀ k L L',
      P k (Code.coal (fun _ => 0) (fun _ => 0) k) → AP L L'
        → AP (.default k :: L) (.default (Code.coal (fun _ => 0) (fun _ => 0) k) :: L'))
    : ∀ (L : List (Alt .impure)),
      (∀ alt ∈ L, P alt.getCode (Code.coal (fun _ => 0) (fun _ => 0) alt.getCode)) → AP L (L.map g0)
  | [], _ => hnil
  | a :: L, h => by
    have ih := alts_lift hnil hctor hdef L fun alt ha => h alt (List.mem_cons_of_mem _ ha)
    have ha := h a List.mem_cons_self
    cases a with
    | ctorAlt i k hh => rw [List.map_cons, g0_ctor]; exact hctor i k hh L _ ha ih
    | default k => rw [List.map_cons, g0_default]; exact hdef k L _ ha ih
    | alt _ _ _ hh => nomatch hh

/-! ## Conditions on all instructions -/

theorem getCode_g0 (a : Alt .impure)
    : (g0 a).getCode = Code.coal (fun _ => 0) (fun _ => 0) a.getCode := by
  cases a with
  | ctorAlt | default => simp [Alt.getCode]
  | alt _ _ _ h => nomatch h

theorem info_g0 (a : Alt .impure) : Alt.info? (g0 a) = Alt.info? a := by
  cases a with
  | ctorAlt | default => simp [Alt.info?]
  | alt _ _ _ h => nomatch h

/--
`CoalRel` preserves a condition on the instructions that does not depend on the counts of `inc` and
`dec`.
-/
theorem CoalRel.allH
    {H : Head → Prop} (hinc : ∀ x n n' chk p, H (.inc x n chk p) → H (.inc x n' chk p))
    (hdec : ∀ x n n' chk p o, H (.dec x n chk p o) → H (.dec x n' chk p o))
    {c c' : Code .impure} (h : CoalRel c c')
    : Code.AllH H c → Code.AllH H c' := by
  induction h with
  | refl => exact id
  | incD _ ih | decD _ ih => exact fun hc => ih hc.2
  | incK _ ih => exact fun hc => ⟨hinc _ _ _ _ _ hc.1, ih hc.2⟩
  | decK _ ih => exact fun hc => ⟨hdec _ _ _ _ _ _ hc.1, ih hc.2⟩
  | jp _ _ ihb ihk =>
    exact fun hc =>
      have hc := (Code.all_jp _ _).1 hc; (Code.all_jp _ _).2 ⟨hc.1, ihb hc.2.1, ihk hc.2.2⟩
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    intro hc
    have hc := (Code.all_cases _).1 hc
    refine (Code.all_cases _).2 ⟨?_, fun a ha => ?_⟩
    · simpa only [Head.lift_cases, Cases.alts, Cases.typeName, Cases.resultType, Cases.discr,
          coalAlts_mk, List.map_map, Function.comp_def, info_g0]
        using hc.1
    · grind [Cases.alts, coalAlts_mk, getCode_g0]
  | _ => simp_all

theorem CoalRel.binders {c c' : Code .impure} (h : CoalRel c c')
    : Code.binders c' = Code.binders c := by
  induction h with
  | refl => rfl
  | incD _ ih | decD _ ih => simpa [Code.binders] using ih
  | jp _ _ ihb ihk => simp only [binders_jp]; rw [← ihb, ← ihk]; rfl
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts, coalAlts_mk, Code.binders]
    exact alts_lift
      (P := fun k k' => Code.binders k' = Code.binders k)
      (AP := fun L L' => Alts.binders L' = Alts.binders L)
      rfl
      (fun _ _ _ _ _ h1 h2 => by simp [Alts.binders, h1, h2])
      (fun _ _ _ h1 h2 => by simp [Alts.binders, h1, h2])
      alts ih
  | _ => simp [Code.binders, *]

theorem CoalRel.fv {c c' : Code .impure} (h : CoalRel c c') : ∀ x, Code.fv c' x → Code.fv c x := by
  induction h with
  | jp _ _ ihb ihk =>
    intro x hx
    rw [Code.fv_jp] at hx ⊢
    exact hx.imp (fun h => ⟨h.1, ihb x h.2⟩) (ihk x)
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts, coalAlts_mk, Code.fv]
    intro x hx
    refine hx.imp id
      (alts_lift
        (P := fun k k' => ∀ x, Code.fv k' x → Code.fv k x)
        (AP := fun L L' => ∀ x, Alts.fv L' x → Alts.fv L x)
        (fun _ h => h)
        (fun _ _ _ _ _ _ _ => by grind [Alts.fv])
        (fun _ _ _ _ _ => by grind [Alts.fv])
        alts ih x)
  | _ => grind [Code.fv]

theorem CoalRel.jfv {c c' : Code .impure} (h : CoalRel c c')
    : ∀ x, Code.jfv c' x → Code.jfv c x := by
  induction h with
  | refl => exact fun _ h => h
  | @jp decl _ _ _ _ _ ihb ihk =>
    rcases decl with ⟨j, bn, ps, ty, body⟩
    intro x hx
    simp only [Code.jfv] at hx ⊢
    exact hx.imp (ihb x) (fun h => ⟨h.1, ihk x h.2⟩)
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts, coalAlts_mk, Code.jfv]
    exact alts_lift
      (P := fun k k' => ∀ x, Code.jfv k' x → Code.jfv k x)
      (AP := fun L L' => ∀ x, Alts.jfv L' x → Alts.jfv L x)
      (fun _ h => h)
      (fun _ _ _ _ _ _ _ => by grind [Alts.jfv])
      (fun _ _ _ _ _ => by grind [Alts.jfv])
      alts ih
  | _ => simp_all [Code.jfv]

theorem CoalRel.casesWF {c c' : Code .impure} (h : CoalRel c c')
    : Code.CasesWF c → Code.CasesWF c' :=
  h.allH (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ => id)

theorem CoalRel.impureTypesKnown {c c' : Code .impure} (h : CoalRel c c')
    : Code.ImpureTypesKnown c → Code.ImpureTypesKnown c' :=
  h.allH (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ => id)

theorem CoalRel.nullaryIn {P : Name → Prop} {c c' : Code .impure} (h : CoalRel c c')
    : Code.NullaryIn P c → Code.NullaryIn P c' :=
  h.allH (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ => id)

theorem CoalRel.indicesInBounds {c c' : Code .impure} (h : CoalRel c c')
    : Code.IndicesInBounds c → Code.IndicesInBounds c' :=
  h.allH (fun _ _ _ _ _ => id) (fun _ _ _ _ _ _ => id)

theorem CoalRel.decsDead {c c' : Code .impure} (h : CoalRel c c')
    : Code.DecsDead c → Code.DecsDead c' := by
  induction h with
  | refl => exact id
  | incD _ ih | incK _ ih => exact ih
  | decD _ ih => exact fun hd => ih hd.2
  | decK h ih => exact fun hd => ⟨fun hfv => hd.1 (h.fv _ hfv), ih hd.2⟩
  | @jp decl _ _ _ _ _ ihb ihk =>
    rcases decl with ⟨j, bn, ps, ty, body⟩
    exact fun hd => ⟨ihb hd.1, ihk hd.2⟩
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    simp only [Cases.alts, coalAlts_mk, Code.DecsDead]
    exact alts_lift
      (P := fun k k' => Code.DecsDead k → Code.DecsDead k')
      (AP := fun L L' => Alts.DecsDead L → Alts.DecsDead L')
      id
      (fun _ _ _ _ _ h1 h2 hd => ⟨h1 hd.1, h2 hd.2⟩)
      (fun _ _ _ h1 h2 hd => ⟨h1 hd.1, h2 hd.2⟩)
      alts ih
  | let_ _ ih | letValues _ ih | del _ ih | oset _ ih | uset _ ih | sset _ ih | setTag _ ih =>
    exact ih

section
variable {sig : Sigs} {Δ : Env}

theorem CoalRel.impureWp {c c' : Code .impure} (h : CoalRel c c')
    : ∀ J ρ t Q, Code.Wp sig Δ J ρ t Q c → Code.Wp sig Δ J ρ t Q c' := by
  induction h with
  | refl => exact fun _ _ _ _ h => h
  | incD _ ih | decD _ ih => intro J ρ t Q hw; cases hw; exact ih _ _ _ _ ‹_›
  | let_ _ ih =>
    exact fun J ρ t Q (.let K hK hty hk) => .let K hK hty fun t' r hr => ih _ _ _ _ (hk t' r hr)
  | letValues _ ih =>
    exact fun J ρ t Q (.letValues K hev hvc hk) =>
      .letValues K hev hvc fun t' rvs hr => ih _ _ _ _ (hk t' rvs hr)
  | @jp decl _ _ _ _ _ ihb ihk =>
    rcases decl with ⟨j, bn, ps, ty, body⟩
    intro J ρ t Q hw
    simp only [impureWp_unfold] at hw ⊢
    intro Jj hJj
    exact ihk _ _ _ _ (hw Jj fun t' vs hl ht hb => hJj t' vs hl ht (ihb _ _ _ _ hb))
  | @cases c _ ih =>
    rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
    intro J ρ t Q hw
    simp only [Cases.alts, coalAlts_mk] at hw ⊢
    refine Code.Wp.cases_of_altsRel (c := ⟨tn, rt, d, ⟨alts⟩⟩)
      (R := fun k k' => k' = Code.coal (fun _ => 0) (fun _ => 0) k)
      rfl rfl
      (alts_lift
        (P := fun k k' => k' = _)
        trivial
        (fun _ _ _ _ _ hk hL => ⟨⟨rfl, hk⟩, hL⟩)
        (fun _ _ _ hk hL => ⟨hk, hL⟩)
        alts
        fun _ _ => rfl)
      (fun a ha _ _ hab hw => hab ▸ ih a ha J ρ t Q hw)
      hw
  | incK _ ih | decK _ ih | del _ ih | oset _ ih | uset _ ih | sset _ ih | setTag _ ih =>
    intro J ρ t Q hw
    cases hw <;> constructor <;> first | assumption | exact ih _ _ _ _ ‹_›
end

end Lean.Compiler.LCNF.CoalSpec
