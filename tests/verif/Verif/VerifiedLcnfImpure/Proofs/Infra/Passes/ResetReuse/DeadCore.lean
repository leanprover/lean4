module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ResetReuse.DeadR
import all Lean.Compiler.LCNF.Basic
import all Init.Meta.Defs

/-!
`collectResets c` adds exactly the reset targets of `c` to its set (`collectResets_dead`). A run of
`insertResetReuseCore` keeps the resets of its input dead and only adds dead resets
(`core_dead`).
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ResetReuseSpec

open Sem InternalizeSpec ResetReuseProof

/-! ## One run of `insertResetReuseCore` -/

/-- The variables outside `T` that are not borrowed according to `own`. -/
def XOwn (T : VarSet) (own : Std.HashMap FVarId Ownedness) : VarSet := fun y =>
  ¬ T y ∧ own.getD y .bot ≠ .borrow

mutual

theorem Code.ReusesIn.mono {P Q : VarSet} (h : ∀ y, P y → Q y)
    : ∀ c : Code .impure, Code.ReusesIn P c → Code.ReusesIn Q c
  | .let _ k, hr => ⟨fun w i u as hh hv => h w (hr.1 w i u as hh hv), Code.ReusesIn.mono h k hr.2⟩
  | .jp ⟨_, _, _, _, b⟩ k, hr => ⟨Code.ReusesIn.mono h b hr.1, Code.ReusesIn.mono h k hr.2⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, hr => Alts.ReusesIn.mono h alts hr
  | .oset _ _ _ k _, hr
  | .uset _ _ _ k _, hr
  | .sset _ _ _ _ _ k _, hr
  | .setTag _ _ k _, hr
  | .inc _ _ _ _ k _, hr
  | .dec _ _ _ _ _ k _, hr
  | .del _ k _, hr
  | .letValues _ _ _ k _, hr =>
    Code.ReusesIn.mono h k hr
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.ReusesIn.mono {P Q : VarSet} (h : ∀ y, P y → Q y)
    : ∀ alts : List (Alt .impure), Alts.ReusesIn P alts → Alts.ReusesIn Q alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, hr
  | .default k :: alts, hr
  | .alt _ _ k _ :: alts, hr =>
    ⟨Code.ReusesIn.mono h k hr.1, Alts.ReusesIn.mono h alts hr.2⟩

end

/--
The facts of one run of `insertResetReuseCore` with ownedness map `own` that turned `c` into `c'`,
generating from `g` to `g'` and resetting only variables outside `U`.
-/
def CoreOut
    (U : VarSet) (own : Std.HashMap FVarId Ownedness) (c c' : Code .impure) (g g' : NameGenerator)
    : Prop :=
  Code.ResetsDead (fun _ _ => False) c' ∧ Code.ReusesDead (fun _ _ => False) c'
    ∧ Code.RRDead (XOwn U own) (GenRange g g') (fun _ _ => False) (fun _ => False) c c'

theorem core_dead
    (T U : VarSet) (hTU : ∀ y, T y → U y)
    (g₀ : NameGenerator) (hT : ∀ i, g₀.idx ≤ i → T ⟨.num g₀.namePrefix i⟩)
    (decl : Decl .impure) (c : Code .impure) (hv : decl.value = .code c)
    (post : Decl .impure → RAssn)
    : ⦃fun r ctx s =>
      LPre c s ∧ RPre g₀ U [] c s ∧ Code.ResetsIn (fun y => ¬ T y) c
        ∧ Code.ResetsDead (fun _ _ => False) c
        ∧ (r.relaxedReuse = false → Code.ResetsIn (fun _ => False) c)
        ∧ Code.ReusesIn (fun y => U y ∧ ¬ GenFrom s.ngen y) c ∧ Code.ReusesDead (fun _ _ => False) c
        ∧ ∀ c' s',
          LOut c c' s s' → CoreOut U r.ownedness c c' s.ngen s'.ngen
            → post { decl with value := .code c' } r ctx s'⦄
      decl.insertResetReuseCore
      ⦃post; fun _ => True⦄ := by
  refine ⟨fun r ctx s h => ?_⟩
  refine (?_ : ⦃fun r' ctx' s' => r' = r ∧ ctx' = ctx ∧ s' = s⦄
    decl.insertResetReuseCore
    ⦃post; fun _ => True⦄).le_wp r ctx s ⟨rfl, rfl, rfl⟩
  have hng : NGLe g₀ s.ngen := (h.2.1 : DPre g₀ [] c s ∧ _).1.ngle
  have hc := triple_conj (insertResetReuse_lctx c) (insertResetReuse_dead T U hTU g₀ hT c [])
  have hcol
      : ∀ post : Unit × Lean.PersistentHashSet FVarId → CompilerM.Assn,
        ⦃fun ctx s => ∀ p, CollectRel c ∅ p.2 → post p ctx s⦄
        (Decl.insertResetReuseCore.collectResets c ∅ : CompilerM _)
        ⦃post⦄ := fun post =>
    ⟨fun ctx s h' =>
      (StateTCompilerM.run_triple _ ∅
          (collectResets_dead c h.1.norc (fun u st => post (u, st)))).le_wp ctx s
        (fun st' => h' ((), st'))⟩
  have hfin
      : ∀ (af : PersistentHashSet FVarId) (P : VarSet) c' (s' : CompilerM.State),
        Code.ResetsIn P c → (∀ y, P y → af.contains y = true ∧ ¬ T y)
          → ROut U [] af r.ownedness s.ngen s'.ngen c c'
          → CoreOut U r.ownedness c c' s.ngen s'.ngen := by
    intro af P c' s' hP hPa hro
    have hrr := hro (fun _ _ => False) (fun _ => JLEnv.bot) nofun
    have hgT : ∀ y, GenRange s.ngen s'.ngen y → T y := fun y hy => by
      obtain ⟨i, hi, _, rfl⟩ := hy
      rw [hng.1]
      exact hT i (Nat.le_trans hng.2 hi)
    refine ⟨
      hrr.resetsDead (P := P)
        (fun y hy => ⟨
          fun hx => (by have h₁ := hx.1; rw [(hPa y hy).1] at h₁; cases h₁),
          fun hg => (hPa y hy).2 (hgT y hg)
        ⟩)
        (fun _ _ h => h)
        (fun _ _ _ h => h)
        hP h.2.2.2.1,
      hrr.reusesDead
        (fun y hy => ⟨fun hx => hx.2.1 hy.1, fun hg => hy.2 hg.genFrom, id⟩)
        (fun _ _ _ h => h)
        h.2.2.2.2.2.1 h.2.2.2.2.2.2.1,
      hrr.mono (fun _ hx => hx.2) (fun _ h => h) fun _ _ _ h => h
    ⟩
  unfold Decl.insertResetReuseCore
  rw [hv, DeclValue.mapCodeM_code]
  vcgen [Spec.withReader_ReaderT]
  all_goals first | exact h.1 | exact h.2.1 | skip
  case vc4 =>
    rename_i hr _ st hcr c' s' ho hro
    subst_vars
    refine h.2.2.2.2.2.2.2 c' s' ho
      (hfin st (fun y => st.contains y = true) c' s' hcr.2.1 (fun y hy => ⟨hy, ?_⟩) hro)
    rcases hcr.2.2 _ h.2.2.1 y hy with h0 | h0
    · rw [show (∅ : PersistentHashSet FVarId) = {} from rfl,
          PersistentHashSet.contains_empty_fvarId]
        at h0
      cases h0
    · exact h0
  rename_i hr c' s' ho hro
  exact h.2.2.2.2.2.2.2 c' s' ho
    (hfin ∅ (fun _ => False) c' s' (h.2.2.2.2.1 (Bool.eq_false_iff.2 hr)) (fun _ h => h.elim) hro)

end Lean.Compiler.LCNF.ResetReuseSpec
