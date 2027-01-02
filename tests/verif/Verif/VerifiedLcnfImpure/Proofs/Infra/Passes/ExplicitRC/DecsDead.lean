module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.CoalesceRC.Spec
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.InsLive
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Model
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Sem
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Equiv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Params
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Cases
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetOk
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.LetCtx
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Extend
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Code
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Typing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Dead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitRC.Main
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPreElimDead
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInv
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Verif.VerifiedLcnfImpure.Passes.ExplicitRC
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types
import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.FVarIdMap

/-!
No `dec x` in the output of `explicitRc` has `x` free in its continuation
(`CoalSpec.Decl.DecsDead`). The pass decrements a variable only when it is dead, and only once on
each path (`Code.RcInsDead`). A dead variable may still be free in the rest of the input as the
value stored by an `sset` or `uset`, but such a value is a scalar, and the pass only decrements
variables of object type (`VmOk`).
-/

namespace Lean.Compiler.LCNF.ExplicitRcModel

open Sem

/-! ## Inserted instructions -/

mutual

/--
`c'` is `c` with `inc` and `dec` instructions inserted, where `B` holds the variables in scope and
`D` the ones that may still be incremented or decremented. A `dec x` of a variable that is not free
in the rest of `c` removes `x` from `D`, and no binder of `c` is in scope before.
-/
inductive Code.RcInsDead
  : (FVarId → Prop) → (FVarId → Prop) → Code .impure → Code .impure → Prop
  | inc {B D c c' x n chk p h}
    : D x → Code.RcInsDead B D c c' → Code.RcInsDead B D c (.inc x n chk p c' h)
  | dec {B D c c' x n chk p o h}
    : D x → B x → ¬ Code.fv c x → Code.RcInsDead B (fun y => y ≠ x ∧ D y) c c'
      → Code.RcInsDead B D c (.dec x n chk p o c' h)
  | let_ {B D x bn ty v v' k k'}
    : ¬ B x → RenameOk v v'
      → Code.RcInsDead (fun y => y = x ∨ B y) (fun y => y = x ∨ D y) k k'
      → Code.RcInsDead B D (.let ⟨x, bn, ty, v⟩ k) (.let ⟨x, bn, ty, v'⟩ k')
  | letValues {B D ps f as k k' h}
    : (∀ p ∈ ps.toList, ¬ B p.fvarId)
      → Code.RcInsDead (fun y => y ∈ ps.toList.map (·.fvarId) ∨ B y)
        (fun y => y ∈ ps.toList.map (·.fvarId) ∨ D y) k k'
      → Code.RcInsDead B D (.letValues ps f as k h) (.letValues ps f as k' h)
  | jp {B D j bn ps ps' ty b b' k k'}
    : ps'.toList.map (·.fvarId) = ps.toList.map (·.fvarId) → (∀ p ∈ ps.toList, ¬ B p.fvarId)
      → Code.RcInsDead (fun y => y ∈ ps.toList.map (·.fvarId) ∨ B y)
        (fun y => y ∈ ps.toList.map (·.fvarId) ∨ D y) b b'
      → Code.RcInsDead B D k k'
      → Code.RcInsDead B D (.jp ⟨j, bn, ps, ty, b⟩ k) (.jp ⟨j, bn, ps', ty, b'⟩ k')
  | cases {B D tn rt d alts alts'}
    : Alts.RcInsDead B D alts alts'
      → Code.RcInsDead B D (.cases ⟨tn, rt, d, ⟨alts⟩⟩) (.cases ⟨tn, rt, d, ⟨alts'⟩⟩)
  | jmp {B D j as} : Code.RcInsDead B D (.jmp j as) (.jmp j as)
  | ret {B D x} : Code.RcInsDead B D (.return x) (.return x)
  | returnValues {B D as h} : Code.RcInsDead B D (.returnValues as h) (.returnValues as h)
  | unreach {B D ty} : Code.RcInsDead B D (.unreach ty) (.unreach ty)
  | uset {B D x i y k k' h}
    : Code.RcInsDead B D k k' → Code.RcInsDead B D (.uset x i y k h) (.uset x i y k' h)
  | sset {B D x i off y ty k k' h}
    : Code.RcInsDead B D k k'
      → Code.RcInsDead B D (.sset x i off y ty k h) (.sset x i off y ty k' h)

inductive Alts.RcInsDead
  : (FVarId → Prop) → (FVarId → Prop) → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {B D} : Alts.RcInsDead B D [] []
  | ctor {B D info k k' h as as'}
    : Code.RcInsDead B D k k' → Alts.RcInsDead B D as as'
      → Alts.RcInsDead B D (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {B D k k' as as'}
    : Code.RcInsDead B D k k' → Alts.RcInsDead B D as as'
      → Alts.RcInsDead B D (.default k :: as) (.default k' :: as')

end

mutual

theorem Code.RcInsDead.mono {B D D' : FVarId → Prop} {c c' : Code .impure}
    (h : Code.RcInsDead B D c c') (hD : ∀ y, D y → D' y) : Code.RcInsDead B D' c c' :=
  match h with
  | .inc hx h => .inc (hD _ hx) (h.mono hD)
  | .dec hx hb hf h => .dec (hD _ hx) hb hf (h.mono fun y hy => ⟨hy.1, hD y hy.2⟩)
  | .let_ hb hr h => .let_ hb hr (h.mono fun y => Or.imp_right (hD y))
  | .letValues hb h => .letValues hb (h.mono fun y => Or.imp_right (hD y))
  | .jp hids hb hbd hk => .jp hids hb (hbd.mono fun y => Or.imp_right (hD y)) (hk.mono hD)
  | .cases h => .cases (Alts.RcInsDead.mono h hD)
  | .jmp => .jmp
  | .ret => .ret
  | .returnValues => .returnValues
  | .unreach => .unreach
  | .uset h => .uset (h.mono hD)
  | .sset h => .sset (h.mono hD)

theorem Alts.RcInsDead.mono {B D D' : FVarId → Prop} {as as' : List (Alt .impure)}
    (h : Alts.RcInsDead B D as as') (hD : ∀ y, D y → D' y) : Alts.RcInsDead B D' as as' :=
  match h with
  | .nil => .nil
  | .ctor hk ha => .ctor (hk.mono hD) (Alts.RcInsDead.mono ha hD)
  | .default hk ha => .default (hk.mono hD) (Alts.RcInsDead.mono ha hD)

end

theorem not_mem_params {B : FVarId → Prop} {ps : Array (Param .impure)}
    (h : ∀ p ∈ ps.toList, ¬ B p.fvarId) {y : FVarId} (hy : B y)
    : y ∉ ps.toList.map (·.fvarId) := fun hm => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  exact h p hp hy

mutual

/-- The free variables in scope of the output are free in the input or may still be counted. -/
theorem Code.RcInsDead.fv {B D : FVarId → Prop} {c c' : Code .impure}
    (h : Code.RcInsDead B D c c') : ∀ y, B y → Code.fv c' y → Code.fv c y ∨ D y :=
  match h with
  | .inc hx h => fun y hb hy => hy.elim (fun he => .inr (he ▸ hx)) (h.fv y hb)
  | .dec hx _ _ h => fun y hb hy =>
    hy.elim (fun he => .inr (he ▸ hx)) fun hy => (h.fv y hb hy).imp_right And.right
  | .let_ (x := x) hbx hr h => fun y hb hy => by
    have hne : y ≠ x := fun he => hbx (he ▸ hb)
    rcases hy with hy | ⟨-, hy⟩
    · exact .inl (.inl ((hr.fv_iff y).1 hy))
    · rcases h.fv y (.inr hb) hy with hy | hy | hy
      · exact .inl (.inr ⟨hne, hy⟩)
      · exact absurd hy hne
      · exact .inr hy
  | .letValues hbp h => fun y hb hy => by
    have hnp := not_mem_params hbp hb
    rcases hy with hy | ⟨-, hy⟩
    · exact .inl (.inl hy)
    · rcases h.fv y (.inr hb) hy with hy | hy | hy
      · exact .inl (.inr ⟨hnp, hy⟩)
      · exact absurd hy hnp
      · exact .inr hy
  | .jp _ hbp hbd hk => fun y hb hy => by
    have hnp := not_mem_params hbp hb
    rcases hy with ⟨-, hy⟩ | hy
    · rcases hbd.fv y (.inr hb) hy with hy | hy | hy
      · exact .inl (.inl ⟨hnp, hy⟩)
      · exact absurd hy hnp
      · exact .inr hy
    · exact (hk.fv y hb hy).imp_left .inr
  | .cases h => fun y hb hy => by
    rcases hy with rfl | hy
    · exact .inl (.inl rfl)
    · exact (Alts.RcInsDead.fv h y hb hy).imp_left .inr
  | .jmp | .ret | .returnValues | .unreach => fun _ _ hy => .inl hy
  | .uset h | .sset h => fun y hb hy => by
    rcases hy with rfl | rfl | hy
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact (h.fv y hb hy).imp_left fun h => .inr (.inr h)

theorem Alts.RcInsDead.fv {B D : FVarId → Prop} {as as' : List (Alt .impure)}
    (h : Alts.RcInsDead B D as as') : ∀ y, B y → Alts.fv as' y → Alts.fv as y ∨ D y :=
  match h with
  | .nil => fun _ _ hy => .inl hy
  | .ctor hk ha | .default hk ha => fun y hb hy =>
    hy.elim (fun hy => (hk.fv y hb hy).imp_left .inl)
      fun hy => (Alts.RcInsDead.fv ha y hb hy).imp_left .inr

end

mutual

theorem Code.RcInsDead.decsDead {B D : FVarId → Prop} {c c' : Code .impure}
    (h : Code.RcInsDead B D c c') : CoalSpec.Code.DecsDead c' :=
  match h with
  | .inc _ h => h.decsDead
  | .dec (x := x) _ hb hf h =>
    ⟨fun hx => hf ((h.fv x hb hx).resolve_right fun h => h.1 rfl), h.decsDead⟩
  | .let_ _ _ h => h.decsDead
  | .letValues _ h => h.decsDead
  | .jp _ _ hb hk => ⟨hb.decsDead, hk.decsDead⟩
  | .cases h => Alts.RcInsDead.decsDead h
  | .jmp | .ret | .returnValues | .unreach => trivial
  | .uset h | .sset h => h.decsDead

theorem Alts.RcInsDead.decsDead {B D : FVarId → Prop} {as as' : List (Alt .impure)}
    (h : Alts.RcInsDead B D as as') : CoalSpec.Alts.DecsDead as' :=
  match h with
  | .nil => trivial
  | .ctor hk ha | .default hk ha => ⟨hk.decsDead, Alts.RcInsDead.decsDead ha⟩

end

/-! ## Prefixes of `inc`s and `dec`s -/

section Prefix

variable {B D : FVarId → Prop} {c : Code .impure}

theorem Code.RcPrefix.rcInsDead_incs {ctx PI k k'}
    (h : Code.RcPrefix ctx PI (fun _ => False) k k') (hc : Code.RcInsDead B D c k)
    (hI : ∀ x, PI x → D x) : Code.RcInsDead B D c k' := by
  induction h with
  | refl => exact hc
  | inc _ _ hx ih => exact .inc (hI _ hx) ih
  | decAnnot _ hx | decPlain _ hx => exact hx.elim

/-- A possibly inserted `dec x` of a variable that is dead in `c`. -/
theorem rcInsDead_decOpt {P : Prop} {x : FVarId} {k k' : Code .impure}
    (hk : k' = k ∨ (P ∧ ∃ n chk p o h, k' = .dec x n chk p o k h))
    (hx : P → D x ∧ B x ∧ ¬ Code.fv c x)
    (hc : Code.RcInsDead B (fun y => D y ∧ (P → y ≠ x)) c k)
    : Code.RcInsDead B D c k' := by
  rcases hk with rfl | ⟨hp, n, chk, p, o, h, rfl⟩
  · exact hc.mono fun _ h => h.1
  · obtain ⟨hd, hb, hf⟩ := hx hp
    exact .dec hd hb hf (hc.mono fun y h => ⟨h.2 hp, h.1⟩)

theorem addDecF_shape (ctx : Context) (x : FVarId) (k : Code .impure)
    : addDecF ctx x k = k ∨ ∃ n chk p o h, addDecF ctx x k = .dec x n chk p o k h := by
  unfold addDecF
  dsimp only
  split
  · split
    · exact .inr ⟨_, _, _, _, rfl, rfl⟩
    · exact .inl rfl
  · exact .inr ⟨_, _, _, _, rfl, rfl⟩

/-- The condition under which `addDecIfNeededF` inserts a `dec`. -/
def DecNeeded (ctx : Context) (L : LiveVars) (x : FVarId) : Prop :=
  (ctx.varMap.get! x).isPossibleRef = true ∧ L.borrows.contains x = false
    ∧ L.vars.contains x = false

theorem addDecIfNeededF_shape (ctx : Context) (L : LiveVars) (x : FVarId) (k : Code .impure)
    : addDecIfNeededF ctx L x k = k
      ∨ (DecNeeded ctx L x ∧ ∃ n chk p o h, addDecIfNeededF ctx L x k = .dec x n chk p o k h) := by
  unfold addDecIfNeededF
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases addDecF_shape ctx x k with h | h
    · exact .inl h
    · exact .inr ⟨⟨hc.1.1, hc.1.2, hc.2⟩, h⟩
  · exact .inl rfl

/-- `dec`s of distinct variables, each dead in `c`, inserted by folding over `l`. -/
theorem rcInsDead_foldl_decs {α : Type} (step : Code .impure → α → Code .impure) (var : α → FVarId)
    (P : α → Prop)
    (hP : ∀ a, P a → D (var a) ∧ B (var a) ∧ ¬ Code.fv c (var a))
    : ∀ (l : List α),
      (∀ k a, a ∈ l → step k a = k ∨ (P a ∧ ∃ n chk p o h, step k a = .dec (var a) n chk p o k h))
      → l.Pairwise (fun a b => P a → P b → var a ≠ var b) → ∀ {k : Code .impure},
      Code.RcInsDead B (fun y => D y ∧ ¬ ∃ a ∈ l, P a ∧ var a = y) c k
        → Code.RcInsDead B D c (l.foldl step k)
  | [], _, _, _, hc => hc.mono fun _ h => h.1
  | a :: l, hstep, hl, k, hc => by
    rw [List.foldl_cons]
    refine rcInsDead_foldl_decs step var P hP l (fun k b hb => hstep k b (.tail _ hb))
      (List.pairwise_cons.1 hl).2 ?_
    refine rcInsDead_decOpt (P := P a) (hstep k a (.head _)) (fun hp => ?_) (hc.mono fun y h => ?_)
    · obtain ⟨hd, hb, hf⟩ := hP a hp
      exact ⟨⟨hd, fun ⟨b, hb', hpb, he⟩ => (List.pairwise_cons.1 hl).1 b hb' hp hpb he.symm⟩, hb, hf⟩
    · refine ⟨⟨h.1, fun ⟨b, hb, hpb, he⟩ => h.2 ⟨b, .tail _ hb, hpb, he⟩⟩, fun hp he => ?_⟩
      exact h.2 ⟨a, .head _, hp, he.symm⟩

theorem rcInsDead_addIncF {ctx : Context} {x : FVarId} {k : Code .impure} {n : Nat} (hx : D x)
    (h : Code.RcInsDead B D c k) : Code.RcInsDead B D c (addIncF ctx x k n) := by
  unfold addIncF
  split
  · exact h
  · exact .inc hx h

theorem rcInsDead_foldl_incs {α : Type} {ctx : Context} (var : α → FVarId)
    : ∀ (l : List α), (∀ a ∈ l, D (var a)) → ∀ {k : Code .impure}, Code.RcInsDead B D c k
      → Code.RcInsDead B D c (l.foldl (fun k a => addIncF ctx (var a) k) k)
  | [], _, _, h => h
  | a :: l, hl, _, h =>
    rcInsDead_foldl_incs var l (fun b hb => hl b (.tail _ hb))
      (rcInsDead_addIncF (hl a (.head _)) h)

theorem rcInsDead_addDecIfNeededF {ctx : Context} {L : LiveVars} {x : FVarId} {k : Code .impure}
    {Din : FVarId → Prop} (h : Code.RcInsDead B Din c k)
    (hx : DecNeeded ctx L x → D x ∧ B x ∧ ¬ Code.fv c x)
    (hin : ∀ y, Din y → D y ∧ (DecNeeded ctx L x → y ≠ x))
    : Code.RcInsDead B D c (addDecIfNeededF ctx L x k) :=
  rcInsDead_decOpt (addDecIfNeededF_shape ctx L x k) hx (h.mono hin)

/-- The `dec`s of the dead parameters `l` that are not live in `L`. -/
theorem rcInsDead_deadSteps (ctx : Context) {Din : FVarId → Prop}
    : ∀ (l : List (Param .impure)) (L : LiveVars) {D : FVarId → Prop} {k : Code .impure},
      (l.map (·.fvarId)).Nodup
      → (∀ p ∈ l, DecNeeded ctx L p.fvarId → D p.fvarId ∧ B p.fvarId ∧ ¬ Code.fv c p.fvarId)
      → (∀ y, Din y → D y ∧ ∀ p ∈ l, y = p.fvarId → L.vars.contains y = true)
      → Code.RcInsDead B Din c k
      → Code.RcInsDead B D c (l.foldl (deadStep ctx) (k, L)).1
  | [], _, _, _, _, _, hin, h => h.mono fun y hy => (hin y hy).1
  | p :: l, L, D, k, hnd, hP, hin, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rw [List.foldl_cons]
    have hc : ∀ q ∈ l, (L.erase p.fvarId).vars.contains q.fvarId = L.vars.contains q.fvarId ∧
        (L.erase p.fvarId).borrows.contains q.fvarId = L.borrows.contains q.fvarId := by
      intro q hq
      have hne : (p.fvarId == q.fvarId) = false := by
        simpa [beq_eq_false_iff_ne] using fun he => hnd.1 q hq he.symm
      simp only [LiveVars.erase, Std.HashSet.contains_erase, hne]
      exact ⟨rfl, rfl⟩
    refine rcInsDead_deadSteps ctx l (L.erase p.fvarId) (D := D) hnd.2 (fun q hq hd => ?_)
      (Din := fun y => D y ∧ ∀ q ∈ l, y = q.fvarId → L.vars.contains y = true) (fun y hy => ?_) ?_
    · exact hP q (.tail _ hq) (by
        obtain ⟨h₁, h₂, h₃⟩ := hd
        exact ⟨h₁, (hc q hq).2 ▸ h₂, (hc q hq).1 ▸ h₃⟩)
    · refine ⟨hy.1, fun q hq he => ?_⟩
      subst he
      rw [(hc q hq).1]
      exact hy.2 q hq rfl
    · refine rcInsDead_addDecIfNeededF h (fun hd => ?_) (fun y hy => ?_)
      · obtain ⟨h₁, h₂, h₃⟩ := hP p (.head _) hd
        exact ⟨⟨h₁, fun q hq he => absurd he.symm (hnd.1 q hq)⟩, h₂, h₃⟩
      · obtain ⟨hD, hl⟩ := hin y hy
        refine ⟨⟨hD, fun q hq he => hl q (.tail _ hq) he⟩, fun hd he => ?_⟩
        have h₃ : L.vars.contains p.fvarId = false := hd.2.2
        rw [← he, hl p (.head _) he] at h₃
        exact Bool.noConfusion h₃

/-- The variable of an argument. -/
def argVar : Arg .impure → FVarId
  | .fvar x => x
  | .erased => default

/-- The `dec`s after a full application of the arguments that are dead in `L`. -/
theorem rcInsDead_addDecAfterFullAppF (ctx : Context) (L : LiveVars) (args : Array (Arg .impure))
    (ps : Array (Param .impure)) {Din : FVarId → Prop} {k : Code .impure}
    (h : Code.RcInsDead B Din c k)
    (hP : ∀ z, Arg.fvar z ∈ args → (ctx.varMap.get! z).isPossibleRef = true
      → L.vars.contains z = false → D z ∧ B z ∧ ¬ Code.fv c z)
    (hin : ∀ y, Din y → D y ∧ (Arg.fvar y ∈ args → L.vars.contains y = true))
    : Code.RcInsDead B D c (addDecAfterFullAppF ctx L args ps k) := by
  let P : Nat → Prop := fun i =>
    i < args.size ∧ ∃ z, args[i]! = .fvar z ∧ (ctx.varMap.get! z).isPossibleRef = true
      ∧ isFirstOcc args i = true ∧ L.vars.contains z = false
  have hstep : ∀ k i, i ∈ List.range args.size → decStep ctx L args ps k i = k
      ∨ (P i ∧ ∃ n chk p o h, decStep ctx L args ps k i = .dec (argVar args[i]!) n chk p o k h) := by
    intro k i hi
    unfold decStep
    split
    · exact .inl rfl
    · rename_i z hz
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        rcases addDecF_shape ctx z k with he | he
        · exact .inl he
        · exact .inr ⟨⟨List.mem_range.1 hi, z, hz, hc.1.1.1.1, hc.1.1.1.2, hc.1.2⟩,
            by simpa [argVar, hz] using he⟩
      · exact .inl rfl
  unfold addDecAfterFullAppF
  refine rcInsDead_foldl_decs (decStep ctx L args ps) (fun i => argVar args[i]!) P
    (fun i ⟨hi, z, hz, hp, _, hl⟩ => by
      simpa [argVar, hz] using hP z (getElem!_mem_args hi hz) hp hl)
    _ hstep ((List.pairwise_lt_range (n := args.size)).imp fun {i j} hij hPi hPj he => ?_)
    (h.mono fun y hy => ⟨(hin y hy).1, fun ⟨i, hi, ⟨hi', z, hz, _, _, hl⟩, he⟩ => ?_⟩)
  · obtain ⟨-, z, hz, -, hfi, -⟩ := hPi
    obtain ⟨-, z', hz', -, hfj, -⟩ := hPj
    simp only [argVar, hz, hz'] at he
    subst he
    have := firstOcc_unique hfi hfj (hz.trans hz'.symm)
    omega
  · simp only [argVar, hz] at he
    subst he
    rw [(hin _ hy).2 (getElem!_mem_args hi' hz)] at hl
    exact Bool.noConfusion hl

/-- The prologue of an alternative: `inc`s of variables live in `L`, `dec`s of those dead in `altL`. -/
theorem rcInsDead_addPrologF (ctx : Context) (L altL : LiveVars) {Din : FVarId → Prop}
    {k : Code .impure} (h : Code.RcInsDead B Din c k)
    (hI : ∀ y, L.vars.contains y = true → D y)
    (hP : ∀ y, L.vars.contains y = true → altL.vars.contains y = false
      → (ctx.varMap.get! y).isPossibleRef = true → B y ∧ ¬ Code.fv c y)
    (hin : ∀ y, Din y → D y ∧ altL.vars.contains y = true)
    : Code.RcInsDead B D c (addPrologF ctx L altL k) := by
  obtain ⟨hndd, hmd⟩ :=
    sortedProlog_spec ctx L
      (fun x => ! altL.vars.contains x && (ctx.varMap.get! x).isPossibleRef && ! L.borrows.contains x)
  obtain ⟨-, hmi⟩ :=
    sortedProlog_spec ctx L
      (fun x => altL.vars.contains x && L.borrows.contains x && ! altL.borrows.contains x)
  rw [addPrologF_eq]
  generalize sortedProlog ctx L
        (fun x => altL.vars.contains x && L.borrows.contains x && ! altL.borrows.contains x)
      = li
    at hmi ⊢
  generalize sortedProlog ctx L (fun x =>
        ! altL.vars.contains x && (ctx.varMap.get! x).isPossibleRef && ! L.borrows.contains x)
      = ld
    at hndd hmd ⊢
  refine rcInsDead_foldl_incs Prod.fst li
    (fun a ha => hI a.1 ((hmi a.1).1 (List.mem_map_of_mem ha)).1) ?_
  refine rcInsDead_foldl_decs (fun k p => addDecF ctx p.1 k) Prod.fst (· ∈ ld) (fun a ha => ?_) ld
    (fun k a ha => ?_) ((List.pairwise_map.1 hndd).imp fun h _ _ => h)
    (h.mono fun y hy => ⟨(hin y hy).1, fun ⟨a, ha, _, he⟩ => ?_⟩)
  · obtain ⟨hL, hg⟩ := (hmd a.1).1 (List.mem_map_of_mem ha)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
    exact ⟨hI _ hL, hP _ hL hg.1.1 hg.1.2⟩
  · rcases addDecF_shape ctx a.1 k with he | he
    · exact .inl he
    · exact .inr ⟨ha, he⟩
  · obtain ⟨-, hg⟩ := (hmd a.1).1 (List.mem_map_of_mem ha)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
    rw [he, (hin y hy).2] at hg
    exact Bool.noConfusion hg.1.1

end Prefix

/-! ## Free variables of the input -/

theorem refine_ty {K : KCtx} {d y : FVarId} {info : CtorInfo} {i : KInfo} (hy : K y = some i)
    : ∃ i', K.refine d info y = some i' ∧ i'.ty = i.ty := by
  by_cases hyd : y = d
  · subst hyd; rw [refine_self hy]; exact ⟨_, rfl, by split <;> rfl⟩
  · rw [KCtx.refine_ne _ hyd]; exact ⟨i, hy, rfl⟩

theorem Alts.fv_iff {alts : List (Alt .impure)} {y : FVarId}
    : Alts.fv alts y ↔ ∃ a ∈ alts, Code.fv a.getCode y := by
  induction alts with
  | nil => simp [Alts.fv]
  | cons a alts ih => cases a <;> simp [Alts.fv, Alt.getCode, ih]

section Free

variable {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

/--
A free variable of RcPre-typed code with an object type is live in it: the other free variables
are the values stored by `sset` and `uset`, which are scalars.
-/
theorem Code.RcPre.liveIn_of_fv
    : ∀ {c : Code .impure} {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {y : FVarId} {i : KInfo},
      Code.RcPre S R retTy rl? JK K E c → K y = some i → IsObjTy i.ty → Code.fv c y
        → Code.LiveIn JK.live c y
  | .let decl k, JK, K, E, y, i, hpre, hy, ho, hf => by
    rcases hf with hf | ⟨hne, hf⟩
    · exact .inl hf
    · exact .inr ⟨hne, Code.RcPre.liveIn_of_fv hpre.2.2.2.2
        (by rw [KCtx.bind_ne _ _ _ _ _ hne]; exact hy) ho hf⟩
  | .letValues ps _ args k _, JK, K, E, y, i, hpre, hy, ho, hf => by
    rcases hf with hf | ⟨hnp, hf⟩
    · exact .inl hf
    · exact .inr ⟨hnp, Code.RcPre.liveIn_of_fv hpre.2.2.2.2.2.2
        (by rw [KCtx.bindParams_not_mem hnp]; exact hy) ho hf⟩
  | .jp ⟨j, bn, ps, ty, b⟩ k, JK, K, E, y, i, hpre, hy, ho, hf => by
    obtain ⟨-, -, -, hjt, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    show Code.LiveIn (jpLive JK.live j ps b) k y
    rw [← jpPre_live]
    rcases hf with ⟨hnp, hf⟩ | hf
    · have hlb :=
        Code.RcPre.liveIn_of_fv hpb (by rw [KCtx.bindParams_not_mem hnp]; exact hy) ho hf
      refine ExplicitBoxingSpec.Code.RcPre.jumpsTo_liveIn hpk' (by simpa using hjt) ?_
        (by simp [hy])
      rw [jpPre_live]
      simp only [jpLive, ite_true]
      exact ⟨hlb, hnp⟩
    · exact Code.RcPre.liveIn_of_fv hpk' hy ho hf
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, JK, K, E, y, i, hpre, hy, ho, hf => by
    obtain ⟨-, i₀, hd, -, -, halts, -⟩ := hpre
    rcases hf with rfl | hf
    · exact .inl rfl
    refine .inr (Alts.liveIn_iff.2 ?_)
    obtain ⟨a, ha, hf⟩ := Alts.fv_iff.1 hf
    have hap := alts_rcPre_mem halts a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (a := a)
        (Array.mem_toList_iff.1 ha)
    match a, ha, hap, hlt, hf with
    | .ctorAlt info k h, ha, hap, hlt, hf =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      obtain ⟨i', hi', hty⟩ := refine_ty (d := d) (info := info) hy
      exact ⟨_, ha, Code.RcPre.liveIn_of_fv hap hi' (hty ▸ ho) hf⟩
    | .default k, ha, hap, hlt, hf =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      exact ⟨_, ha, Code.RcPre.liveIn_of_fv hap hy ho hf⟩
  | .jmp _ _, _, _, _, _, _, _, _, _, hf => .inr hf
  | .return _, _, _, _, _, _, _, _, _, hf => hf
  | .returnValues .., _, _, _, _, _, _, _, _, hf => hf
  | .sset _ _ _ z _ k _, JK, K, E, y, i, hpre, hy, ho, hf => by
    obtain ⟨-, -, ⟨iz, hiz, -, hty⟩, hob, -, hk⟩ := hpre
    rcases hf with rfl | rfl | hf
    · exact .inl rfl
    · rw [hy] at hiz; cases hiz; exact absurd (hty ▸ ho) hob
    · exact .inr (Code.RcPre.liveIn_of_fv hk hy ho hf)
  | .uset _ _ z k _, JK, K, E, y, i, hpre, hy, ho, hf => by
    obtain ⟨-, -, ⟨iz, hiz, -, hsc⟩, -, hk⟩ := hpre
    rcases hf with rfl | rfl | hf
    · exact .inl rfl
    · rw [hy] at hiz; cases hiz; exact absurd ho (not_isObjTy_of_scalar hsc)
    · exact .inr (Code.RcPre.liveIn_of_fv hk hy ho hf)
  | .unreach _, _, _, _, _, _, _, _, _, hf => hf.elim
  | .oset .., _, _, _, _, _, hpre, _, _, _
  | .setTag .., _, _, _, _, _, hpre, _, _, _
  | .inc .., _, _, _, _, _, hpre, _, _, _
  | .dec .., _, _, _, _, _, hpre, _, _, _
  | .del .., _, _, _, _, _, hpre, _, _, _
  | .fun .., _, _, _, _, _, hpre, _, _, _ =>
    hpre.elim
termination_by c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

end Free

/-! ## Object types of the decremented variables -/

/-- The variables that the pass views as possibly references have object types in `K`. -/
def VmOk (ctx : Context) (K : KCtx) : Prop :=
  ∀ y i, K y = some i → (ctx.varMap.get! y).isPossibleRef = true → IsObjTy i.ty

theorem varMap_get!_insert (m : VarMap) (x z : FVarId) (vi : VarInfo)
    : (m.insert x vi).get! z = if z = x then vi else m.get! z := by
  split
  · rename_i h; subst h; exact treeMap_get!_of_get? (by rw [varMap_get?_insert]; simp)
  · rename_i h; exact treeMap_get!_congr (by rw [varMap_get?_insert]; simp [h])

theorem varMap_get!_of_none {m : VarMap} {y : FVarId} (h : m.get? y = none) : m.get! y = default := by
  have key
      : ∀ t : FVarIdMap.Tree VarInfo, Std.TreeMap.get? t y = none → Std.TreeMap.get! t y = default := by
    intro t h
    simp only [Std.TreeMap.get!_eq_getElem!, Std.TreeMap.getElem!_eq_get!_getElem?,
      ← Std.TreeMap.get?_eq_getElem?, h]
    rfl
  exact key m h

namespace VmOk

variable {ctx ctx' : Context} {K : KCtx}

theorem congr (h : VmOk ctx K) (he : ctx'.varMap = ctx.varMap) : VmOk ctx' K := by
  intro y i hy hp; rw [he] at hp; exact h y i hy hp

theorem insert (h : VmOk ctx K) {x : FVarId} {vi : VarInfo} {ty : Expr} {kd : RcKind}
    {c : Option CtorInfo} {u : Prop} (he : ctx'.varMap = ctx.varMap.insert x vi)
    (hvi : vi.isPossibleRef = true → IsObjTy ty)
    : VmOk ctx' (K.bind x ty kd c u) := by
  intro y i hy hp
  rw [he, varMap_get!_insert] at hp
  by_cases hyx : y = x
  · subst hyx
    rw [KCtx.bind_self] at hy
    cases hy
    simp only [↓reduceIte] at hp
    exact hvi hp
  · rw [KCtx.bind_ne _ _ _ _ _ hyx] at hy
    simp only [hyx, ↓reduceIte] at hp
    exact h y i hy hp

theorem letCtx (h : VmOk ctx K) (decl : LetDecl .impure) {kd : RcKind} {c : Option CtorInfo}
    {u : Prop} : VmOk (ExplicitRcModel.letCtx ctx decl) (K.bind decl.fvarId decl.type kd c u) :=
  h.insert (vi := letVI ctx decl)
    (by rw [letCtx_eq, Context.addDerivedLetDecl_varMap]; rfl) isObjTy_of_possibleRef

theorem paramCtx (h : VmOk ctx K) (p : Param .impure)
    : VmOk (ExplicitRcModel.paramCtx ctx p) (K.bind p.fvarId p.type .obj none p.borrow) :=
  h.insert (vi := paramVI ctx p)
    (by
      unfold ExplicitRcModel.paramCtx
      dsimp only
      split <;> simp only [Context.addUnconditionalBorrow, addDerivedValue_fields] <;> rfl)
    isObjTy_of_possibleRef

theorem paramsCtx : ∀ (l : List (Param .impure)) {ctx : Context} {K : KCtx}, VmOk ctx K
    → VmOk (l.foldl ExplicitRcModel.paramCtx ctx) (K.bindParams l)
  | [], _, _, h => h
  | p :: l, _, _, h => paramsCtx l (h.paramCtx p)

theorem paramsCtx' (h : VmOk ctx K) (ps : Array (Param .impure))
    : VmOk (ExplicitRcModel.paramsCtx ctx ps) (K.bindParams ps.toList) := by
  unfold ExplicitRcModel.paramsCtx
  rw [← Array.foldl_toList]
  exact paramsCtx _ h

theorem refine (h : VmOk ctx K) {d : FVarId} {c : CtorInfo} {i : KInfo} (hd : K d = some i)
    (hobj : c.isRef = true → IsObjTy i.ty) : VmOk (ctorAltCtx ctx d c) (K.refine d c) := by
  intro y i' hy hp
  by_cases hyd : y = d
  · subst hyd
    obtain ⟨i'', hi'', hty⟩ := refine_ty (d := y) (info := c) hd
    rw [hi''] at hy
    cases hy
    rw [hty]
    have hg := ctorAltCtx_get? ctx y y c
    simp only [↓reduceIte] at hg
    cases hv : ctx.varMap.get? y with
    | none =>
      rw [hv, Option.map_none] at hg
      rw [varMap_get!_of_none hg] at hp
      cases hp
    | some vi =>
      rw [hv, Option.map_some] at hg
      rw [treeMap_get!_of_get? hg] at hp
      exact hobj hp
  · rw [KCtx.refine_ne _ hyd] at hy
    have hg := ctorAltCtx_get? ctx d y c
    simp only [hyd, ↓reduceIte] at hg
    rw [treeMap_get!_congr hg] at hp
    exact h y i' hy hp

end VmOk

/-! ## The model inserts `dec`s of dead variables -/

theorem bindParams_isSome_iff {K : KCtx}
    : ∀ {ps : List (Param .impure)} {y : FVarId},
      (K.bindParams ps y).isSome ↔ y ∈ ps.map (·.fvarId) ∨ (K y).isSome
  | [], _ => by simp [KCtx.bindParams]
  | p :: ps, y => by
    simp only [KCtx.bindParams, List.map_cons, List.mem_cons]
    rw [bindParams_isSome_iff, KCtx.bind_isSome_iff]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

/-- `AltRel` with `Code.RcInsDead` for the code. -/
def AltDeadRel (B D : FVarId → Prop) : Alt .impure → Alt .impure → Prop
  | .ctorAlt i k _, .ctorAlt i' k' _ => i' = i ∧ Code.RcInsDead B D k k'
  | .default k, .default k' => Code.RcInsDead B D k k'
  | _, _ => False

theorem alts_dead_map {B D : FVarId → Prop}
    (l : List (Alt .impure)) (f : Alt .impure → Alt .impure) (hf : ∀ a ∈ l, AltDeadRel B D a (f a))
    : Alts.RcInsDead B D l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have ha := hf a (by simp)
    have hl := ih fun b hb => hf b (by simp [hb])
    rw [List.map_cons]
    revert ha
    cases a <;> cases f _ <;> simp only [AltDeadRel] <;> intro ha
    all_goals first | exact ha.elim | skip
    · obtain ⟨rfl, hk⟩ := ha; exact .ctor hk hl
    · exact .default ha hl

section Main

variable {S : Sigs} {R : FVarId → Prop} {retTy : Expr} {rl? : Option ResultLayout}

theorem not_fv_of_dead {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure}
    {ctx : Context} {x : FVarId}
    (hpre : Code.RcPre S R retTy rl? JK K E c) (hvm : VmOk ctx K) (hK : (K x).isSome)
    (hp : (ctx.varMap.get! x).isPossibleRef = true) (hl : ¬ Code.LiveIn JK.live c x)
    : ¬ Code.fv c x := fun hf => by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hK
  exact hl (Code.RcPre.liveIn_of_fv hpre hi (hvm x i hi hp) hf)

/-- `dec`s of distinct variables that are dead in `L`. -/
theorem dead_decs {ctx : Context} {L : LiveVars} {B D Lv : FVarId → Prop} {c k : Code .impure}
    (zs : List FVarId) (hnd : zs.Nodup)
    (hz : ∀ z ∈ zs, DecNeeded ctx L z → D z ∧ B z ∧ ¬ Code.fv c z)
    (hlive : ∀ y, Lv y → D y ∧ L.vars.contains y = true) (h : Code.RcInsDead B Lv c k)
    : Code.RcInsDead B D c (zs.foldl (fun k z => addDecIfNeededF ctx L z k) k) :=
  rcInsDead_foldl_decs _ id (fun z => z ∈ zs ∧ DecNeeded ctx L z) (fun z ⟨hzs, hd⟩ => hz z hzs hd) zs
    (fun k z hzs => (addDecIfNeededF_shape ctx L z k).imp_right fun ⟨hd, he⟩ => ⟨⟨hzs, hd⟩, he⟩)
    (hnd.imp fun h _ _ => h)
    (h.mono fun y hy => ⟨(hlive y hy).1, fun ⟨z, _, ⟨_, hd⟩, he⟩ => by
      have h₃ := hd.2.2
      rw [show z = y from he, (hlive y hy).2] at h₃
      exact Bool.noConfusion h₃⟩)

variable (sp : Name → Array (Param .impure))

theorem dead_letCodeF {ctx : Context} {L : LiveVars} {JL : FVarId → FVarId → Prop}
    {B D : FVarId → Prop} {x : FVarId} {bn : Name} {ty : Expr} {v : LetValue .impure}
    {k k' : Code .impure}
    (h : Code.RcInsDead (fun y => y = x ∨ B y) (Code.LiveIn JL k) k k')
    (hL : ∀ y, L.vars.contains y = true ↔ Code.LiveIn JL k y)
    (hbx : ¬ B x) (hfv : ∀ y, LetValue.fv v y → D y ∧ B y)
    (hDk : ∀ y, y ≠ x → Code.LiveIn JL k y → D y)
    (hnf : ∀ y, (y = x ∨ LetValue.fv v y) → (ctx.varMap.get! y).isPossibleRef = true
      → L.vars.contains y = false → ¬ Code.fv k y)
    : Code.RcInsDead B D (.let ⟨x, bn, ty, v⟩ k) (letCodeF sp ctx L ⟨x, bn, ty, v⟩ k') := by
  have hxv : ¬ LetValue.fv v x := fun hx => hbx (hfv x hx).2
  have hD₁ : ∀ y, Code.LiveIn JL k y → y = x ∨ D y := fun y hy => by
    by_cases hyx : y = x
    · exact .inl hyx
    · exact .inr (hDk y hyx hy)
  have decs
      : ∀ (zs : List FVarId) {D' : FVarId → Prop}, zs.Nodup → (∀ z ∈ zs, z = x ∨ LetValue.fv v z)
        → (∀ z ∈ zs, D' z ∨ ¬ DecNeeded ctx L z) → (∀ y, Code.LiveIn JL k y → D' y)
        → Code.RcInsDead (fun y => y = x ∨ B y) D' k
          (zs.foldl (fun k z => addDecIfNeededF ctx L z k) k') := by
    intro zs D' hnd hzs hzD hlD
    refine dead_decs zs hnd (fun z hz hd => ⟨(hzD z hz).resolve_right (· hd), ?_, ?_⟩)
      (fun y hy => ⟨hlD y hy, (hL y).2 hy⟩) h
    · rcases hzs z hz with rfl | hz'
      · exact .inl rfl
      · exact .inr (hfv z hz').2
    · exact hnf z (hzs z hz) hd.1 hd.2.2
  have hlet
      : ∀ v' : LetValue .impure, RenameOk v v' → ∀ {k₁ : Code .impure},
        Code.RcInsDead (fun y => y = x ∨ B y) (fun y => y = x ∨ D y) k k₁
          → Code.RcInsDead B D (.let ⟨x, bn, ty, v⟩ k) (.let ⟨x, bn, ty, v'⟩ k₁) :=
    fun _ hr _ hk => .let_ hbx hr hk
  have hx1 :=
    decs [x] (by simp) (by simp) (by simp) hD₁
  cases v with
  | ctor _ args _ | pap _ args _ =>
    exact (rcPrefix_addIncBeforeF ctx L args _ _).rcInsDead_incs (hlet _ (.inl rfl) hx1)
      fun z hz => (hfv z hz).1
  | reuse _ _ _ args _ =>
    exact (rcPrefix_addIncBeforeF ctx L args _ _).rcInsDead_incs (hlet _ (.inl rfl) hx1)
      fun z hz => (hfv z (.inr hz)).1
  | fvar f args =>
    refine (rcPrefix_addIncBeforeF ctx L (args.push (.fvar f)) _ _).rcInsDead_incs
      (hlet _ (.inl rfl) hx1) fun z hz => (hfv z ?_).1
    rcases Array.mem_push.1 hz with hz | hz
    · exact .inr hz
    · cases hz; exact .inl rfl
  | oproj _ y _ =>
    have hy : y ≠ x := fun he => hxv (he ▸ rfl)
    have hxy := decs [x, y] (D' := fun y => y = x ∨ D y) (by simp [Ne.symm hy])
      (by simp [LetValue.fv]) (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact .inl (.inl rfl)
        · exact .inl (.inr (hfv z rfl).1)) hD₁
    dsimp only [letCodeF]
    split
    · exact hlet _ (.inl rfl) hxy
    · exact hlet _ (.inl rfl) (rcInsDead_addIncF (.inl rfl) hxy)
  | uproj _ y _ | sproj _ _ y _ | unbox y _ =>
    have hy : y ≠ x := fun he => hxv (he ▸ rfl)
    exact hlet _ (.inl rfl) (decs [x, y] (D' := fun y => y = x ∨ D y) (by simp [Ne.symm hy])
      (by simp [LetValue.fv]) (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact .inl (.inl rfl)
        · exact .inl (.inr (hfv z rfl).1)) hD₁)
  | fap f args _ =>
    have hxa : Arg.fvar x ∉ args := hxv
    have hx2 :=
      decs [x] (D' := fun y => (y = x ∨ D y) ∧ (Arg.fvar y ∈ args → L.vars.contains y = true))
        (by simp) (by simp) (by simp [hxa]) fun y hy => ⟨hD₁ y hy, fun _ => (hL y).2 hy⟩
    refine (rcPrefix_addIncBeforeF ctx L args _ _).rcInsDead_incs
      (hlet _ (renameOk_borrowedValue L x _) ?_) fun z hz => (hfv z hz).1
    exact rcInsDead_addDecAfterFullAppF ctx L args _ hx2
      (fun z hz hp hl => ⟨.inr (hfv z hz).1, .inr (hfv z hz).2, hnf z (.inr hz) hp hl⟩)
      fun y hy => hy
  | lit | erased | box | reset | isShared | proj | const =>
    exact hlet _ (.inl rfl) hx1

theorem codeF_rcInsDead
    : ∀ (jpp : FVarId → Array (Param .impure)) (c : Code .impure) (ctx : Context)
        {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {B D : FVarId → Prop},
      Code.RcPre S R retTy rl? JK K E c → JLOf ctx JK → (∀ j y, JK.live j y → (K y).isSome)
        → (∀ y, B y ↔ (K y).isSome) → VmOk ctx K → (∀ y, Code.LiveIn JK.live c y → D y)
        → Code.RcInsDead B D c (codeF sp jpp ctx c).1
  | jpp, .let ⟨x, bn, ty, v⟩ k, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    have hJ' : JLOf (letCtx ctx ⟨x, bn, ty, v⟩) JK := by
      rw [JLOf, jlOf_eq (letCtx_jp ctx _)]; exact hJ
    have hx : K x = none := hpre.1
    have hvm' :=
      hvm.letCtx ⟨x, bn, ty, v⟩ (kd := LetValue.rcKind v) (c := LetValue.ctor? v)
        (u := LetValue.Unowned R K x v)
    have hk := hpre.2.2.2.2
    have ih :=
      codeF_rcInsDead jpp k _ hk hJ' (fun j y hy => KCtx.bind_isSome (hJK j y hy))
        (B := fun y => y = x ∨ B y) (fun y => by rw [KCtx.bind_isSome_iff, hB])
        hvm' (D := Code.LiveIn JK.live k)
        (fun _ h => h)
    have hL := codeF_live sp jpp k _ hk hJ'
    rw [codeF]
    exact dead_letCodeF sp ih hL (fun hb => by rw [hB, hx] at hb; cases hb)
      (fun y hy => ⟨hD y (.inl hy), (hB y).2 (fv_dom hpre.2.1 y hy)⟩)
      (fun y hne hy => hD y (.inr ⟨hne, hy⟩))
      (fun y hy hp hl => not_fv_of_dead hk hvm'
        (by
          rw [KCtx.bind_isSome_iff]
          exact hy.imp id fun hy => fv_dom hpre.2.1 y hy)
        hp (fun hl' => by rw [← hL, hl] at hl'; cases hl'))
  | jpp, .letValues results f args k _, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    obtain ⟨hfr, hnd, -, -, -, ⟨_, -, -, -, hlive⟩, hk⟩ := hpre
    have hJ' : JLOf (paramsCtx ctx results) JK := by
      rw [JLOf, jlOf_eq (paramsCtx_jp ctx results)]; exact hJ
    have hvm' := hvm.paramsCtx' results
    have hB' : ∀ y, (y ∈ results.toList.map (·.fvarId) ∨ B y)
        ↔ (K.bindParams results.toList y).isSome := fun y => by
      rw [bindParams_isSome_iff, hB]
    have ih :=
      codeF_rcInsDead jpp k (paramsCtx ctx results) hk hJ'
        (fun j y hy => KCtx.bindParams_isSome (hJK j y hy)) hB' hvm'
        (D := Code.LiveIn JK.live k) (fun _ h => h)
    have hLk := codeF_live sp jpp k (paramsCtx ctx results) hk hJ'
    have hargs : ∀ y, Arg.fvar y ∈ args → (K y).isSome := fun y hy => by
      obtain ⟨i, hi, -⟩ := toRc_live (hlive _ (Array.mem_toList_iff.2 hy)); simp [hi]
    have hnr : ∀ y, Arg.fvar y ∈ args → y ∉ results.toList.map (·.fvarId) := fun y hy hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      have := hargs _ hy
      rw [(hfr r hr).1] at this
      cases this
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_eq, deadSteps_snd]
    refine (rcPrefix_addIncBeforeF ..).rcInsDead_incs
      (.letValues (fun p hp hb => by rw [hB, (hfr p hp).1] at hb; cases hb) ?_)
      (fun y hy => hD y (.inl hy))
    refine rcInsDead_addDecAfterFullAppF _ _ args _
      (rcInsDead_deadSteps _ results.toList _ hnd (fun p hp hd => ?_) (fun y hy => ?_) ih)
      (fun z hz hp hl => ?_) fun y hy => hy
    · refine ⟨⟨.inl (List.mem_map_of_mem hp), fun ha => absurd (List.mem_map_of_mem hp) (hnr _ ha)⟩,
        .inl (List.mem_map_of_mem hp), not_fv_of_dead hk hvm' ((hB' _).1 (.inl (List.mem_map_of_mem hp)))
          hd.1 fun hl => ?_⟩
      rw [← hLk, hd.2.2] at hl
      cases hl
    · refine ⟨⟨?_, fun ha => (eraseAll_vars _ _ y).2 ⟨(hLk y).2 hy, hnr y ha⟩⟩,
        fun _ _ _ => (hLk y).2 hy⟩
      by_cases hyr : y ∈ results.toList.map (·.fvarId)
      · exact .inl hyr
      · exact .inr (hD y (.inr ⟨hyr, hy⟩))
    · refine ⟨.inr (hD z (.inl hz)), .inr ((hB z).2 (hargs z hz)),
        not_fv_of_dead hk hvm' (KCtx.bindParams_isSome (hargs z hz)) hp fun hl' => ?_⟩
      have := (eraseAll_vars _ _ z).2 ⟨(hLk z).2 hl', hnr z hz⟩
      rw [hl] at this
      cases this
  | jpp, .jp ⟨j, bn, ps, ty, b⟩ k, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    obtain ⟨-, hfr, hnd, hjt, hpb, hpk⟩ := hpre
    have hpk' : Code.RcPre S R retTy rl? (JK.set j (jpPre JK ps b)) K (fun _ => False) k := hpk
    have hJb : JLOf (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) JK := by
      rw [JLOf, jlOf_eq (jpBodyCtx_jp ctx ⟨j, bn, ps, ty, b⟩ k)]; exact hJ
    have hvmb : VmOk (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) (K.bindParams ps.toList) :=
      (hvm.paramsCtx' ps).congr (jpBodyCtx_fields ctx ⟨j, bn, ps, ty, b⟩ k).1
    have hBb : ∀ y, (y ∈ ps.toList.map (·.fvarId) ∨ B y) ↔ (K.bindParams ps.toList y).isSome :=
      fun y => by rw [bindParams_isSome_iff, hB]
    have ihb :=
      codeF_rcInsDead jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb hJb
        (fun j y hy => KCtx.bindParams_isSome (hJK j y hy)) hBb hvmb
        (D := Code.LiveIn JK.live b) (fun _ h => h)
    have hLb := codeF_live sp jpp b (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) hpb hJb
    have ihk :=
      codeF_rcInsDead
        (fun x =>
          if x == j then jpParamsF ps (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2
          else jpp x)
        k _ hpk' (hJ.jp j ps b hLb) (jpPre_dom hpb hJK) hB (hvm.congr rfl) (D := D)
        (fun y hy => hD y (by rw [jpPre_live] at hy; exact hy))
    rw [codeF]
    dsimp only
    rw [addDecForDeadParamsF_jpParamsF, addDecForDeadParamsF_eq, deadSteps_snd]
    refine .jp (jpParamsF_fvarIds_eq ps _) (fun p hp hb => by rw [hB, hfr p hp] at hb; cases hb)
      (rcInsDead_deadSteps _ ps.toList _ hnd (fun p hp hd => ?_) (fun y hy => ?_) ihb) ihk
    · refine ⟨.inl (List.mem_map_of_mem hp), .inl (List.mem_map_of_mem hp),
        not_fv_of_dead hpb hvmb ((hBb _).1 (.inl (List.mem_map_of_mem hp))) hd.1 fun hl => ?_⟩
      have h₃ : (codeF sp jpp (jpBodyCtx ctx ⟨j, bn, ps, ty, b⟩ k) b).2.vars.contains p.fvarId
          = false := hd.2.2
      rw [(hLb _).2 hl] at h₃
      cases h₃
    · refine ⟨?_, fun _ _ _ => (hLb y).2 hy⟩
      by_cases hyp : y ∈ ps.toList.map (·.fvarId)
      · exact .inl hyp
      · refine .inr (hD y ?_)
        have hyK : (K y).isSome := by
          have := Code.liveIn_dom hpb (fun j z hz => KCtx.bindParams_isSome (hJK j z hz)) y hy
          rwa [KCtx.bindParams_not_mem hyp] at this
        have := ExplicitBoxingSpec.Code.RcPre.jumpsTo_liveIn hpk' (by simpa using hjt)
          (by rw [jpPre_live]; simp only [jpLive, ite_true]; exact ⟨hy, hyp⟩)
          (by simpa [Option.isSome_iff_ne_none] using hyK)
        rw [jpPre_live] at this
        exact this
  | jpp, .cases ⟨tn, rt, d, ⟨alts⟩⟩, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    have hLc := codeF_live sp jpp _ ctx hpre hJ
    have hdom := Code.liveIn_dom hpre hJK
    obtain ⟨-, i, hd, -, -, halts, hobj⟩ := hpre
    rw [codeF] at hLc ⊢
    simp only [Cases.alts, arr_map_mk, List.map_map] at hLc ⊢
    refine .cases (alts_dead_map _ _ fun a ha => ?_)
    have hap := alts_rcPre_mem halts a ha
    have hlt :=
      Sem.sizeOf_lt_cases (tn := tn) (rt := rt) (d := d) (alts := ⟨alts⟩) (by simpa using ha)
    have hcl : ∀ y, Code.LiveIn JK.live a.getCode y → D y := fun y hy =>
      hD y (.inr (Alts.liveIn_iff.2 ⟨a, ha, hy⟩))
    match a, ha, hap, hlt, hcl with
    | .ctorAlt info k h, ha, hap, hlt, hcl =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      have hvm' := hvm.refine hd fun hr => hobj info (List.mem_map_of_mem (f := Alt.info?) ha) hr
      have hB' : ∀ y, B y ↔ (K.refine d info y).isSome := fun y => by rw [refine_isSome]; exact hB y
      have ih :=
        codeF_rcInsDead jpp k (ctorAltCtx ctx d info) hap hJ
          (fun j y hy => KCtx.refine_isSome (hJK j y hy)) hB' hvm' (D := Code.LiveIn JK.live k)
          (fun _ h => h)
      have hLk := codeF_live sp jpp k (ctorAltCtx ctx d info) hap hJ
      simp only [Function.comp_apply, Alt.updateCode, AltDeadRel]
      refine ⟨trivial, rcInsDead_addPrologF _ _ _ ih (fun y hy => hD y ((hLc y).1 hy))
        (fun y hy hn hp => ⟨(hB y).2 (hdom y ((hLc y).1 hy)), ?_⟩)
        fun y hy => ⟨hcl y hy, (hLk y).2 hy⟩⟩
      refine not_fv_of_dead hap hvm' ((hB' y).1 ((hB y).2 (hdom y ((hLc y).1 hy)))) hp fun hl => ?_
      have h₃ : (codeF sp jpp (ctorAltCtx ctx d info) k).2.vars.contains y = false := hn
      rw [(hLk _).2 hl] at h₃
      cases h₃
    | .default k, ha, hap, hlt, hcl =>
      have : sizeOf k < sizeOf (Code.cases ⟨tn, rt, d, ⟨alts⟩⟩) := hlt
      have ih :=
        codeF_rcInsDead jpp k ctx hap hJ hJK hB hvm (D := Code.LiveIn JK.live k) (fun _ h => h)
      have hLk := codeF_live sp jpp k ctx hap hJ
      simp only [Function.comp_apply, Alt.updateCode, AltDeadRel]
      refine rcInsDead_addPrologF _ _ _ ih (fun y hy => hD y ((hLc y).1 hy))
        (fun y hy hn hp => ⟨(hB y).2 (hdom y ((hLc y).1 hy)), ?_⟩)
        fun y hy => ⟨hcl y hy, (hLk y).2 hy⟩
      refine not_fv_of_dead hap hvm ((hdom y ((hLc y).1 hy))) hp fun hl => ?_
      have h₃ : (codeF sp jpp ctx k).2.vars.contains y = false := hn
      rw [(hLk _).2 hl] at h₃
      cases h₃
  | jpp, .jmp j as, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcInsDead_incs .jmp fun y hy => hD y (.inr hy)
  | jpp, .return x, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    rw [codeF]
    dsimp only
    split
    · exact rcInsDead_addIncF (hD x rfl) .ret
    · exact .ret
  | jpp, .returnValues args _, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    rw [codeF]
    exact (rcPrefix_addIncBeforeF ..).rcInsDead_incs .returnValues fun y hy => hD y hy
  | jpp, .uset x _ z k _, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    rw [codeF]
    exact .uset (codeF_rcInsDead jpp k ctx hpre.2.2.2.2 hJ hJK hB hvm fun y hy => hD y (.inr hy))
  | jpp, .sset x _ _ z _ k _, ctx, JK, K, E, B, D, hpre, hJ, hJK, hB, hvm, hD => by
    rw [codeF]
    exact .sset (codeF_rcInsDead jpp k ctx hpre.2.2.2.2.2 hJ hJK hB hvm fun y hy => hD y (.inr hy))
  | jpp, .unreach _, ctx, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [codeF]; exact .unreach
  | _, .oset .., _, _, _, _, _, _, hpre, _, _, _, _, _
  | _, .setTag .., _, _, _, _, _, _, hpre, _, _, _, _, _
  | _, .inc .., _, _, _, _, _, _, hpre, _, _, _, _, _
  | _, .dec .., _, _, _, _, _, _, hpre, _, _, _, _, _
  | _, .del .., _, _, _, _, _, _, hpre, _, _, _, _, _
  | _, .fun .., _, _, _, _, _, _, hpre, _, _, _, _, _ =>
    hpre.elim
termination_by _ c => sizeOf c
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | (simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec, Array.mk.sizeOf_spec] at *; omega)

theorem declF_decsDead (jpp : FVarId → Array (Param .impure)) {decl : Decl .impure}
    (hpre : Decl.RcPre S decl) (hu : Decl.UniqueBinders decl)
    : CoalSpec.Decl.DecsDead (declF sp jpp decl) := by
  cases hv : decl.value with
  | extern e => simp [declF, hv, DeclValue.mapCode, CoalSpec.Decl.DecsDead]
  | code c =>
    unfold Decl.RcPre at hpre
    unfold Decl.UniqueBinders at hu
    rw [hv] at hpre hu
    have hnd := (List.nodup_append.1 hu).1
    have hJ := JLOf.paramsCtx_empty (collectResetTargets c) decl.params
    have hB₀ : ∀ y, y ∈ decl.params.toList.map (·.fvarId)
        ↔ (KCtx.bindParams (fun _ => none) decl.params.toList y).isSome := fun y => by
      rw [bindParams_isSome_iff]; simp
    have hvm₀ :
        VmOk (paramsCtx { resetTargets := collectResetTargets c } decl.params)
          (KCtx.bindParams (fun _ => none) decl.params.toList) :=
      VmOk.paramsCtx' (fun _ _ h => by simp at h) decl.params
    have ih :=
      codeF_rcInsDead sp jpp c _ hpre hJ (fun j y ⟨_, h, _⟩ => by cases h) hB₀ hvm₀
        (D := Code.LiveIn (JPreCtx.live fun _ => none) c) (fun _ h => h)
    have hL := codeF_live sp jpp c _ hpre hJ
    have hins :=
      rcInsDead_deadSteps _ decl.params.toList _ (D := fun y => y ∈ decl.params.toList.map (·.fvarId))
        hnd (fun p hp hd => ⟨List.mem_map_of_mem hp, List.mem_map_of_mem hp,
          not_fv_of_dead hpre hvm₀ ((hB₀ _).1 (List.mem_map_of_mem hp)) hd.1 fun hl => by
            rw [← hL, hd.2.2] at hl; cases hl⟩)
        (fun y hy => ⟨(hB₀ y).2 (Code.liveIn_dom hpre (fun j y ⟨_, h, _⟩ => by cases h) y hy),
          fun _ _ _ => (hL y).2 hy⟩)
        ih
    rw [← addDecForDeadParamsF_eq] at hins
    simp only [declF, hv, DeclValue.mapCode, CoalSpec.Decl.DecsDead]
    exact hins.decsDead

end Main

end Lean.Compiler.LCNF.ExplicitRcModel

public section

namespace Lean.Compiler.LCNF

open Sem

theorem explicitRc_decsDead
    {d d' : Array (Decl .impure)} {ctx : CompilerM.Context} {s s' : CompilerM.State}
    (h : ExplicitRcSpec.Runs d ctx s d' s') (hin : RcInputOk d s)
    : ∀ x ∈ d', CoalSpec.Decl.DecsDead x := by
  obtain ⟨s'', hrun', -⟩ :=
    ExplicitRcModel.explicitRc_run d ctx s (rcSupported_of_rcPre hin.rcPre) (jumpsIn_of_rcPre hin.rcPre)
  unfold ExplicitRcSpec.Runs at h
  rw [hrun'] at h
  cases h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Array.mem_map.1 hx
  exact ExplicitRcModel.declF_decsDead _ _ (hin.rcPre y hy) (hin.wf.decls y hy).uniqueBinders

end Lean.Compiler.LCNF

end
