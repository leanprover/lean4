module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Heap.Wp
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Lemmas
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Attr
import all Lean.Compiler.LCNF.Basic

/-!
Metatheory of the Heap-level semantics in `Semantics/Heap/Wp.lean`: environment lemmas, determinism
of `lean_dec_ref`, monotonicity, and the weakening, inversion and join point lemmas of
`Heap.Code.Wp`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Heap

/-! ## Environments -/

namespace Heap.ValEnv

theorem set_apply (ρ : ValEnv) (x : FVarId) (v : Val) (y : FVarId)
    : ρ.set x v y = if y = x then some v else ρ y :=
  rfl

@[simp]
theorem set_same (ρ : ValEnv) (x : FVarId) (v : Val) : ρ.set x v x = some v := by simp [set_apply]

@[simp]
theorem set_ne (ρ : ValEnv) {x y : FVarId} (v : Val) (h : y ≠ x) : ρ.set x v y = ρ y := by
  simp [set_apply, h]

@[simp]
theorem bindAll_nil_left (ρ : ValEnv) (vs : List Val) : ρ.bindAll [] vs = ρ := by cases vs <;> rfl

@[simp]
theorem bindAll_nil_right (ρ : ValEnv) (ps : List (Param .impure)) : ρ.bindAll ps [] = ρ := by
  cases ps <;> rfl

@[simp]
theorem bindAll_cons
    (ρ : ValEnv) (p : Param .impure) (ps : List (Param .impure)) (v : Val) (vs : List Val)
    : ρ.bindAll (p :: ps) (v :: vs) = (ρ.set p.fvarId v).bindAll ps vs :=
  rfl

theorem set_comm (ρ : ValEnv) {x y : FVarId} (h : x ≠ y) (v w : Val)
    : (ρ.set x v).set y w = (ρ.set y w).set x v := by
  funext z; simp only [set_apply]; split <;> split <;> simp_all

theorem bindAll_agree
    {ρ₁ ρ₂ : ValEnv} {ps : List (Param .impure)} {vs : List Val} (hlen : vs.length = ps.length)
    {x : FVarId} (h : x ∉ ps.map (·.fvarId) → ρ₁ x = ρ₂ x)
    : ρ₁.bindAll ps vs x = ρ₂.bindAll ps vs x := by
  induction ps generalizing ρ₁ ρ₂ vs with
  | nil => simpa using h
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [bindAll_cons]
      refine ih (by simpa using hlen) fun hx => ?_
      by_cases hp : x = p.fvarId
      · simp [hp]
      · simp only [List.map_cons, List.mem_cons, hp, false_or] at h
        simp [set_ne _ _ hp, h hx]

theorem evalArg_congr {ρ₁ ρ₂ : ValEnv} {a : Arg .impure} (h : ∀ x, a = .fvar x → ρ₁ x = ρ₂ x)
    : ρ₁.evalArg a = ρ₂.evalArg a := by
  cases a with
  | erased => rfl
  | fvar y => exact h y rfl
  | type _ h => nomatch h

theorem evalArgs_congr
    {ρ₁ ρ₂ : ValEnv} {as : Array (Arg .impure)} (h : ∀ x, Arg.fvar x ∈ as → ρ₁ x = ρ₂ x)
    : ρ₁.evalArgs as = ρ₂.evalArgs as := by
  rcases as with ⟨as⟩
  simp only [evalArgs, List.mem_toArray] at *
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha : ρ₁.evalArg a = ρ₂.evalArg a := evalArg_congr fun y hy => h y (by simp [hy])
    simp only [List.mapM_cons, ha, ih fun x hx => h x (by simp [hx])]

theorem agree_set
    {ρ₁ ρ₂ : ValEnv} {S : FVarId → Prop} {y : FVarId} (v : Val) (h : ∀ x, x ≠ y → S x → ρ₁ x = ρ₂ x)
    : ∀ x, S x → ρ₁.set y v x = ρ₂.set y v x := by
  intro x hx
  by_cases hxy : x = y
  · simp [hxy]
  · simp [set_ne _ _ hxy, h x hxy hx]

end Heap.ValEnv

namespace Heap.JEnv

theorem set_apply (J : JEnv) (j : FVarId) (Jj : Impure.Trace → List Val → State → Prop) (i : FVarId)
    : J.set j Jj i = if i = j then Jj else J i :=
  rfl

@[simp]
theorem set_same (J : JEnv) (j : FVarId) (Jj : Impure.Trace → List Val → State → Prop)
    : J.set j Jj j = Jj := by
  simp [set_apply]

@[simp]
theorem set_ne (J : JEnv) {j i : FVarId} (Jj : Impure.Trace → List Val → State → Prop) (h : i ≠ j)
    : J.set j Jj i = J i := by
  simp [set_apply, h]

theorem set_imp
    {J J' : JEnv} {S : FVarId → Prop}
    (j : FVarId)
    {Jj Jj' : Impure.Trace → List Val → State → Prop} (hj : ∀ t vs σ, Jj t vs σ → Jj' t vs σ)
    (h : ∀ i t vs σ, i ≠ j → S i → J i t vs σ → J' i t vs σ)
    : ∀ i t vs σ, S i → J.set j Jj i t vs σ → J'.set j Jj' i t vs σ := by
  intro i t vs σ hi
  simp only [JEnv.set_apply]
  split
  · exact hj t vs σ
  · exact h i t vs σ ‹_› hi

end Heap.JEnv

/-! ## Annotations of reference counting instructions -/

theorem Heap.State.inc?_persistent_eq_none
    {σ : Heap.State} {a : Addr} {rc : Nat} {d : ObjData} (h : σ.heap a = some ⟨rc + 1, d⟩)
    (n : Nat) (check : Bool)
    : σ.inc? (.ptr a) n check true = none := by
  simp [State.inc?, h]

theorem Heap.State.inc?_box_eq_none (σ : Heap.State) (m n : Nat) (persistent : Bool)
    : σ.inc? (.box m) n false persistent = none :=
  rfl

/-! ## Orders on environments -/

/-- `Δ₁` is stronger than `Δ₂`: every contract derivable from `Δ₁` is derivable from `Δ₂`. -/
def Heap.Env.Le (Δ₁ Δ₂ : Env) : Prop := ∀ f args t σ P, Δ₁ f args t σ P → Δ₂ f args t σ P

theorem Heap.Env.Le.refl (Δ : Env) : Δ.Le Δ := fun _ _ _ _ _ => id

theorem Heap.Env.Le.trans {Δ₁ Δ₂ Δ₃ : Env} (h₁ : Δ₁.Le Δ₂) (h₂ : Δ₂.Le Δ₃) : Δ₁.Le Δ₃ :=
  fun f as t σ P h => h₂ f as t σ P (h₁ f as t σ P h)

/-! ## Monotonicity -/

theorem Heap.State.alloc_mono
    {σ : Heap.State} {d : ObjData} {K₁ K₂ : Val → Heap.State → Prop}
    (hK : ∀ r σ', K₁ r σ' → K₂ r σ') (h : σ.alloc d K₁)
    : σ.alloc d K₂ :=
  ⟨h.1, fun a ha => hK _ _ (h.2 a ha)⟩

theorem DecRefN_mono {a : Addr} {K₁ K₂ : Heap.State → Prop} (hK : ∀ σ, K₁ σ → K₂ σ)
    : ∀ n σ, DecRefN a n σ K₁ → DecRefN a n σ K₂
  | 0, _, h => hK _ h
  | n + 1, _, ⟨σ', hd, h⟩ => ⟨σ', hd, DecRefN_mono hK n σ' h⟩

theorem ReleaseFields_mono {a : Addr} {K₁ K₂ : Heap.State → Prop} (hK : ∀ σ, K₁ σ → K₂ σ)
    : ∀ is σ, ReleaseFields a is σ K₁ → ReleaseFields a is σ K₂
  | [], _, h => hK _ h
  | i :: is, σ, h => by
    simp only [ReleaseFields, Option.Holds_bind, Option.Holds_pure] at h ⊢
    obtain ⟨c, hc, v, hv, σ₁, hd, σ₂, hσ₂, h⟩ := h
    exact ⟨c, hc, v, hv, σ₁, hd, σ₂, hσ₂, ReleaseFields_mono hK is _ h⟩

theorem Heap.Val.hasTy_tobject {v : Val} (h : v.isObj = true) : v.HasTy ImpureType.tobject := h

theorem Heap.Val.hasTy_scalar {ty : Expr} {t : ScalarTy} {b : BitVec t.width}
    (ht : ScalarTy.ofExpr? ty = some t) : (Val.scalar ⟨t, b⟩).HasTy ty := by
  unfold Val.HasTy
  split
  all_goals first | (cases ht; done) | skip
  rw [ht]
  exact ⟨b, rfl⟩

theorem Heap.Val.HasTys.length_eq
    : {ps : List (Param .impure)} → {vs : List Val} → Val.HasTys ps vs → vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [Val.HasTys.length_eq h]
  | [], _ :: _, h
  | _ :: _, [], h =>
    h.elim

theorem Heap.Val.HasTys.of_types_eq
    : {ps₁ ps₂ : List (Param .impure)} → {vs : List Val}
      → ps₁.map (·.type) = ps₂.map (·.type) → Val.HasTys ps₁ vs → Val.HasTys ps₂ vs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, he, ⟨hv, hvs⟩ => by
    simp only [List.map_cons, List.cons.injEq] at he
    exact ⟨he.1 ▸ hv, Val.HasTys.of_types_eq he.2 hvs⟩
  | [], _ :: _, _, he, _
  | _ :: _, [], _, he, _ => by
    simp at he
  | [], [], _ :: _, _, h
  | _ :: _, _ :: _, [], _, h =>
    h.elim

theorem Heap.Call.mono
    {S : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Heap.Post} (hK : ∀ t r σ', K₁ t r σ' → K₂ t r σ')
    {f args t σ} (h : Heap.Call S Δ₁ f args t σ K₁)
    : Heap.Call S Δ₂ f args t σ K₂ := by
  obtain ⟨ha, P, hP, hPK⟩ := h
  exact ⟨ha, P, hΔ _ _ _ _ _ hP, fun t' r σ' hr ht => hK _ r σ' (hPK t' r σ' hr ht)⟩

theorem Heap.ValuesCall.mono
    {S : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Impure.Trace → List Val → Heap.State → Prop}
    (hK : ∀ t rvs σ', K₁ t rvs σ' → K₂ t rvs σ')
    {rs f args t σ} (h : Heap.ValuesCall S Δ₁ rs f args t σ K₁)
    : Heap.ValuesCall S Δ₂ rs f args t σ K₂ := by
  simp only [Heap.ValuesCall, Option.Holds_bind, Option.Holds_some] at h ⊢
  obtain ⟨rl, hrl, hcall⟩ := h
  refine ⟨rl, hrl, Heap.Call.mono hΔ (fun t' rv σ' hr => ?_) hcall⟩
  obtain ⟨⟨objs, tag⟩, hu, hrest⟩ := hr
  refine ⟨⟨objs, tag⟩, hu, ?_⟩
  cases rv with
  | single _ => exact hrest
  | multi rvs =>
    simp only [Option.Holds_pure] at hrest ⊢
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hK t' rvs σ' hrest.2.2.2⟩

theorem Heap.ValuesCall.strengthen
    {S : Sigs} {Δ : Env} {rs f args t σ}
    {K : Impure.Trace → List Val → Heap.State → Prop}
    (h : Heap.ValuesCall S Δ rs f args t σ K)
    : Heap.ValuesCall S Δ rs f args t σ fun t' rvs σ' =>
      rvs.length = rs.length ∧ Val.HasTys rs rvs ∧ K t' rvs σ' := by
  simp only [Heap.ValuesCall, Option.Holds_bind, Option.Holds_some] at h ⊢
  obtain ⟨rl, hrl, hcall⟩ := h
  refine ⟨rl, hrl, Heap.Call.mono (.refl _) (fun t' rv σ' hr => ?_) hcall⟩
  obtain ⟨⟨objs, tag⟩, hu, hrest⟩ := hr
  refine ⟨⟨objs, tag⟩, hu, ?_⟩
  cases rv with
  | single _ => exact hrest
  | multi rvs =>
    simp only [Option.Holds_pure] at hrest ⊢
    exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩

theorem Heap.Return.mono
    {v : Val} {rl? : Option ResultLayout} {σ : Heap.State}
    {K₁ K₂ : RetVal → Heap.State → Prop} (hK : ∀ r σ', K₁ r σ' → K₂ r σ')
    (h : Heap.Return v rl? σ K₁)
    : Heap.Return v rl? σ K₂ := by
  unfold Heap.Return at h ⊢
  cases rl? with
  | none => exact hK _ _ h
  | some rl =>
    cases v with
    | ptr a =>
      simp only [Option.Holds_bind] at h ⊢
      obtain ⟨c, hc, hrest⟩ := h
      refine ⟨c, hc, ?_⟩
      split at hrest
      · rename_i hcond
        rw [ite_eq_left hcond]
        simp only [Option.Holds_bind, Option.Holds_some] at hrest ⊢
        obtain ⟨σ₁, hinc, σ', hdec, hk⟩ := hrest
        exact ⟨σ₁, hinc, σ', hdec, hK _ _ hk⟩
      · rename_i hcond
        rw [ite_eq_right hcond]
        exact hrest
    | _ => exact h

private theorem list_dropLast_append_getLast {α : Type _} : ∀ (l : List α) (h : l ≠ []),
    l.dropLast ++ [l.getLast h] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: l, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b l), List.cons_append,
      List.getLast_cons (List.cons_ne_nil b l)]
    exact congrArg (a :: ·) (list_dropLast_append_getLast (b :: l) (List.cons_ne_nil b l))

theorem Heap.RetVal.UnpackMulti_eq_some {rv : RetVal} {objs : List Val} {tag : Nat}
    : rv.UnpackMulti = some (objs, tag)
      ↔ ∃ (cidx : BitVec ScalarTy.uint8.width),
        rv = .multi (objs ++ [Heap.Val.scalar ⟨.uint8, cidx⟩]) ∧ objs ≠ [] ∧ cidx.toNat = tag
          ∧ tag ≤ maxCtorTag ∧ objs.all Val.isObj = true := by
  unfold RetVal.UnpackMulti
  cases rv with
  | single _ => simp
  | multi vs =>
    dsimp only
    constructor
    · intro h
      split at h
      · rename_i hlen
        have hne_vs : vs ≠ [] := by intro hemp; subst hemp; simp at hlen
        have hne_dl : vs.dropLast ≠ [] := by
          intro hemp
          have : vs.dropLast.length = 0 := by simp [hemp]
          simp only [List.length_dropLast] at this
          omega
        cases hlast : vs.getLast hne_vs with
        | scalar sv =>
          rcases sv with ⟨st, cidx⟩
          cases st with
          | uint8 =>
            rw [hlast] at h
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨cidx, ?_, hne_dl, rfl, hc.1, hc.2⟩
              rw [← hlast, list_dropLast_append_getLast vs hne_vs]
            · simp at h
          | _ => rw [hlast] at h; simp at h
        | _ => rw [hlast] at h; simp at h
      · simp at h
    · rintro ⟨cidx, hrv, hne, rfl, htag, hall⟩
      cases hrv
      have hpos : 0 < objs.length := by cases objs <;> simp_all
      simp [hall, hpos]
      exact htag

theorem Heap.RetVal.PackMulti_eq_some {vs : List Val} {rv : RetVal}
    : RetVal.PackMulti vs = some rv
      ↔ ∃ (objs : List Val) (cidx : BitVec ScalarTy.uint8.width),
        vs = objs ++ [Heap.Val.scalar ⟨.uint8, cidx⟩] ∧ objs ≠ [] ∧ cidx.toNat ≤ maxCtorTag
          ∧ objs.all Val.isObj = true ∧ rv = .multi vs := by
  unfold RetVal.PackMulti
  constructor
  · intro h
    split at h
    · rename_i hlen
      have hne_vs : vs ≠ [] := by intro hemp; subst hemp; simp at hlen
      have hne_dl : vs.dropLast ≠ [] := by
        intro hemp
        have : vs.dropLast.length = 0 := by simp [hemp]
        simp only [List.length_dropLast] at this
        omega
      cases hlast : vs.getLast hne_vs with
      | scalar sv =>
        rcases sv with ⟨st, cidx⟩
        cases st with
        | uint8 =>
          rw [hlast] at h
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Option.pure_def, Option.some.injEq] at h
            refine ⟨vs.dropLast, cidx, ?_, hne_dl, hc.1, hc.2, h.symm⟩
            rw [← hlast, list_dropLast_append_getLast vs hne_vs]
          · simp at h
        | _ => rw [hlast] at h; simp at h
      | _ => rw [hlast] at h; simp at h
    · simp at h
  · rintro ⟨objs, cidx, rfl, hne, htag, hall, rfl⟩
    have hpos : 0 < objs.length := by cases objs <;> simp_all
    simp [hall, hpos]
    exact htag

theorem Heap.RetVal.UnpackMulti_of_PackMulti {vs : List Val} {rv : RetVal}
    (h : RetVal.PackMulti vs = some rv)
    : ∃ (objs : List Val) (cidx : BitVec ScalarTy.uint8.width),
      vs = objs ++ [Heap.Val.scalar ⟨.uint8, cidx⟩] ∧ rv = .multi vs
        ∧ rv.UnpackMulti = some (objs, cidx.toNat) := by
  obtain ⟨objs, cidx, rfl, hne, htag, hall, rfl⟩ := RetVal.PackMulti_eq_some.1 h
  exact ⟨objs, cidx, rfl, rfl, RetVal.UnpackMulti_eq_some.2 ⟨cidx, rfl, hne, rfl, htag, hall⟩⟩

theorem Heap.ApplyExact.mono
    {S : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Heap.Post} (hK : ∀ t r σ', K₁ t r σ' → K₂ t r σ')
    {a : Addr} {args : List Val} {t : Impure.Trace} {σ : Heap.State}
    (h : Heap.ApplyExact S Δ₁ a args t σ K₁)
    : Heap.ApplyExact S Δ₂ a args t σ K₂ := by
  simp only [Heap.ApplyExact, Option.Holds_bind] at h ⊢
  obtain ⟨⟨rc, d⟩, ha, h⟩ := h
  refine ⟨⟨rc, d⟩, ha, ?_⟩
  cases d <;> simp only [Option.Holds_none] at h ⊢
  by_cases hrc : rc = 1 <;> simp only [hrc, ↓reduceIte, Option.Holds_pure] at h ⊢
  · exact Heap.Call.mono hΔ (fun t' rv σ' ⟨hs, hk⟩ => ⟨hs, hK t' rv σ' hk⟩) h
  · obtain ⟨σ₁, σ₂, h1, h2, h3⟩ := h
    exact ⟨σ₁, σ₂, h1, h2, Heap.Call.mono hΔ (fun t' rv σ' ⟨hs, hk⟩ => ⟨hs, hK t' rv σ' hk⟩) h3⟩

theorem Heap.FixArgs.mono
    {a : Addr} {args : List Val} {t : Impure.Trace} {K₁ K₂ : Heap.Post}
    (hK : ∀ r σ', K₁ t r σ' → K₂ t r σ') {σ : Heap.State}
    (h : Heap.FixArgs a args t σ K₁)
    : Heap.FixArgs a args t σ K₂ := by
  simp only [Heap.FixArgs, Option.Holds_bind] at h ⊢
  obtain ⟨⟨rc, d⟩, ha, h⟩ := h
  refine ⟨⟨rc, d⟩, ha, ?_⟩
  cases d <;> simp only [Option.Holds_none, Option.Holds_some] at h ⊢
  refine State.alloc_mono (fun r σ' h => ?_) h
  split at h <;> simp only [Option.Holds_bind, Option.Holds_some] at h ⊢ <;> grind

theorem Heap.Apply_take_exact
    {S : Sigs} {Δ : Env} {a : Addr} {rc arity : Nat} {f : Name} {fixed args : List Val}
    {t : Impure.Trace} {σ : Heap.State} {K : Heap.Post}
    (ha : σ.heap a = some ⟨rc, .clo f arity fixed⟩) (hobj : S.ObjConv f)
    (hall : args.all (·.isObj) = true)
    (h1 : fixed.length < arity) (h2 : arity < fixed.length + args.length)
    : Heap.Apply S Δ (.ptr a) (args.take (arity - fixed.length)) t σ K
      ↔ Heap.ApplyExact S Δ a (args.take (arity - fixed.length)) t σ K := by
  rw [Heap.Apply.eq_def]
  have hne : (args.take (arity - fixed.length)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    have hlen : 0 < (args.take (arity - fixed.length)).length := by
      simp only [List.length_take]; omega
    exact ⟨(args.take (arity - fixed.length))[0], List.getElem_mem hlen⟩
  have hall' : (args.take (arity - fixed.length)).all (·.isObj) = true :=
    List.all_eq_true.2 fun v hv => List.all_eq_true.1 hall v (List.mem_of_mem_take hv)
  have heq : arity = fixed.length + (args.take (arity - fixed.length)).length := by
    simp only [List.length_take]; omega
  simp only [hne, hall', Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte, ha, hobj, h1,
    true_and]
  rw [ite_eq_left heq]

theorem Heap.Apply.mono
    {S : Sigs} {Δ₁ Δ₂ : Env} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Heap.Post} (hK : ∀ t r σ', K₁ t r σ' → K₂ t r σ')
    : ∀ {fn args t σ}, Heap.Apply S Δ₁ fn args t σ K₁ → Heap.Apply S Δ₂ fn args t σ K₂ := by
  intro fn args t σ
  induction h : args.length using Nat.strongRecOn generalizing fn args t σ with
  | _ n ih =>
    subst h
    have ih'
        : ∀ {fn r t σ},
          (args.drop r).length < args.length → Heap.Apply S Δ₁ fn (args.drop r) t σ K₁
            → Heap.Apply S Δ₂ fn (args.drop r) t σ K₂ := fun hlt =>
      ih _ hlt rfl
    rcases args with _ | ⟨a₀, as⟩
    · intro h; rw [Heap.Apply.eq_def] at h; simp at h
    rw [Heap.Apply.eq_def S Δ₁, Heap.Apply.eq_def S Δ₂]
    dsimp only
    (repeat' split) <;>
      first
        | exact id
        | exact fun ⟨σ', hd, hk⟩ => ⟨σ', hd, hK _ _ _ hk⟩
        | (refine fun ⟨hobj, hrest⟩ => ⟨hobj, ?_⟩
           first
            | exact hrest
            | exact Heap.ApplyExact.mono hΔ hK hrest
            | exact Heap.ApplyExact.mono hΔ
                (fun t' rv σ₂ hr => by
                  cases rv with
                  | single newF =>
                    exact ih' (by simp only [List.length_drop, List.length_cons]; omega) hr
                  | multi _ => exact hr) hrest
            | (have hall : (a₀ :: as).all (·.isObj) = true := by grind
               rw [Heap.Apply_take_exact ‹_› hobj hall ‹_› ‹_›] at hrest ⊢
               exact Heap.ApplyExact.mono hΔ
                 (fun t' rv σ₂ hr => by
                   cases rv with
                   | single newF =>
                     exact ih' (by simp only [List.length_drop, List.length_cons]; omega) hr
                   | multi _ => exact hr) hrest)
            | exact Heap.FixArgs.mono (hK t) hrest)

theorem Heap.State.allocCtor_mono
    {σ : Heap.State} {info : CtorInfo} {objs : List Val} {K₁ K₂ : Val → Heap.State → Prop}
    (hK : ∀ r σ', K₁ r σ' → K₂ r σ') (h : σ.allocCtor info objs K₁)
    : σ.allocCtor info objs K₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, State.alloc_mono hK h.2.2.2.2⟩

theorem Heap.State.lit_mono
    {σ : Heap.State} {l : LitValue} {K₁ K₂ : Val → Heap.State → Prop}
    (hK : ∀ r σ', K₁ r σ' → K₂ r σ') (h : σ.lit l K₁)
    : σ.lit l K₂ := by
  unfold State.lit at h ⊢
  split <;> (try split at h) <;> grind [State.alloc_mono]

theorem Heap.State.boxScalar_mono
    {σ : Heap.State} {sv : ScalarVal} {K₁ K₂ : Val → Heap.State → Prop}
    (hK : ∀ r σ', K₁ r σ' → K₂ r σ') (h : σ.boxScalar sv K₁)
    : σ.boxScalar sv K₂ := by
  rcases sv with ⟨t, v⟩
  cases t <;> simp only [State.boxScalar] at h ⊢
  all_goals
    first
    | exact hK _ _ h
    | exact State.alloc_mono hK h
    | split at h <;> split <;> first | contradiction | exact hK _ _ h | exact State.alloc_mono hK h

theorem Heap.State.dec_mono
    {σ : Heap.State} {v : Val} {n : Nat} {check persistent : Bool} {objs? : Option Nat}
    {K₁ K₂ : Heap.State → Prop} (hK : ∀ σ', K₁ σ' → K₂ σ') (h : σ.dec v n check persistent objs? K₁)
    : σ.dec v n check persistent objs? K₂ := by
  unfold State.dec at h ⊢
  (repeat' split at h) <;> grind [DecRefN_mono]

theorem Heap.LetValue.wp_mono
    {S : Sigs} {Δ₁ Δ₂ : Env} {ρ : ValEnv} {type : Expr} {v : LetValue .impure} {t : Impure.Trace}
    {σ : Heap.State} (hΔ : Δ₁.Le Δ₂)
    {K₁ K₂ : Impure.Trace → Val → Heap.State → Prop} (hK : ∀ t r σ', K₁ t r σ' → K₂ t r σ')
    : LetValue.wp S Δ₁ ρ type v t σ K₁ → LetValue.wp S Δ₂ ρ type v t σ K₂ := by
  cases v with
  | fvar f as =>
    simp only [LetValue.wp, Option.Holds_bind]
    rintro ⟨fn, hfn, vs, hvs, hap⟩
    refine ⟨fn, hfn, vs, hvs, Heap.Apply.mono hΔ (fun t' rv σ' hr => ?_) hap⟩
    cases rv with
    | single w => exact hK t' w σ' hr
    | multi _ => exact hr
  | fap f as _ =>
    simp only [LetValue.wp, Option.Holds_bind]
    rintro ⟨vs, hvs, h⟩
    refine ⟨vs, hvs, ?_⟩
    cases vs <;> cases hgl : σ.globals f <;> simp only [hgl, Option.Holds_some] at h ⊢
    case nil.some v => exact hK t v σ h
    all_goals
      refine Heap.Call.mono hΔ (fun t' rv σ' hr => ?_) h
      cases hrl : S.resultLayout f <;> simp only [hrl] at hr ⊢
      · cases rv with
        | single w => exact hK t' w σ' hr
        | multi _ => exact hr
      · obtain ⟨⟨objs, tag⟩, hu, hlen, hal⟩ := hr
        exact ⟨⟨objs, tag⟩, hu, hlen, State.alloc_mono (hK t') hal⟩
  | _ =>
    simp only [LetValue.wp, Option.Holds_bind] <;> (repeat' split)
      <;> grind [Heap.Apply.mono, Heap.Call.mono, State.alloc_mono, State.allocCtor_mono,
        State.lit_mono, State.boxScalar_mono, ReleaseFields_mono]

/-! ## Free variables -/

theorem Heap.LetValue.wp_congr_env
    {S} {Δ : Env} {type t σ K} {ρ₁ ρ₂ : ValEnv} {v : LetValue .impure}
    (h : ∀ x, LetValue.fv v x → ρ₁ x = ρ₂ x)
    : LetValue.wp S Δ ρ₁ type v t σ K = LetValue.wp S Δ ρ₂ type v t σ K := by
  have hargs
      : ∀ as : Array (Arg .impure),
        (∀ x, .fvar x ∈ as → LetValue.fv v x) → ρ₁.evalArgs as = ρ₂.evalArgs as := fun as has =>
    ValEnv.evalArgs_congr fun x hx => h x (has x hx)
  cases v <;> simp only [LetValue.fv] at h hargs <;> simp only [LetValue.wp]
  case fvar f as => rw [h f (.inl rfl), hargs as fun _ => .inr]
  case ctor => rw [hargs _ fun _ => id]
  case fap => rw [hargs _ fun _ => id]
  case pap => rw [hargs _ fun _ => id]
  case reuse y _ _ as _ => rw [h y (.inl rfl), hargs as fun _ => .inr]
  all_goals first | rfl | rw [h _ rfl]

/-! ## The judgment `Heap.Code.Wp` -/

mutual

/--
Weakening: weaker contracts, join points (on the join points that `c` jumps to), and postcondition,
and an environment that agrees on the free variables of `c`.
-/
theorem Heap.Code.Wp.weaken {S} {Δ : Env} {rl? : Option ResultLayout}
    : {J : JEnv} → {ρ : ValEnv} → {t : Impure.Trace} → {Q : Heap.Post} → {c : Code .impure}
      → {σ : Heap.State} → Code.Wp S Δ rl? J ρ t Q c σ
      → ∀ {Δ' : Env} {J' : JEnv} {ρ' : ValEnv} {Q' : Heap.Post},
        Δ.Le Δ' → (∀ j t vs σ, Code.jfv c j → J j t vs σ → J' j t vs σ)
          → (∀ t r σ, Q t r σ → Q' t r σ) → (∀ x, Code.fv c x → ρ x = ρ' x)
          → Code.Wp S Δ' rl? J' ρ' t Q' c σ
  | _, _, _, _, _, _, .let K hv hty hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    refine .let K ?_ hty fun t' r σ' h =>
      (hk t' r σ' h).weaken hΔ hJ hQ (ValEnv.agree_set r fun x hx hk => hρ x (.inr ⟨hx, hk⟩))
    rw [← LetValue.wp_congr_env fun x hx => hρ x (.inl hx)]
    exact LetValue.wp_mono hΔ (fun _ _ _ => id) hv
  | _, _, _, _, _, _, .jp (j := j) Jj hJj hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .jp Jj
      (fun t' vs σ' h =>
        (hJj t' vs σ' h).weaken hΔ
          (fun i t'' ws σ'' hi => hJ i t'' ws σ'' (.inl hi))
          hQ
          fun x hn hx => hρ x (.inl ⟨hn, hx⟩))
      (hk.weaken hΔ
        (JEnv.set_imp j (fun _ _ _ => id) fun i t' ws σ' hij hi => hJ i t' ws σ' (.inr ⟨hij, hi⟩))
        hQ fun x hx => hρ x (.inr hx))
  | _, _, _, _, _, _, .jmp has h, _, _, _, _, _, hJ, _, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .jmp ((ValEnv.evalArgs_congr hρ).symm.trans has) (hJ _ _ _ _ rfl h)
  | _, _, _, _, _, _, .cases hd ht hsel hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    obtain ⟨a, ha, hak⟩ := selectAlt_mem hsel
    simp only [Code.jfv] at hJ
    refine .cases ((hρ _ ((Code.fv_cases _ _).2 (.inl rfl))).symm.trans hd) ht hsel
      (hk.weaken hΔ
        (fun j t vs σ hj => hJ j t vs σ (Alts.jfv_of_mem ha (hak ▸ hj)))
        hQ
        fun x hx => ?_)
    exact hρ x ((Code.fv_cases _ x).2 (.inr ⟨a, by simp [Cases.alts, ha], hak ▸ hx⟩))
  | _, _, _, _, _, _, .ret hx h, _, _, _, _, _, _, hQ, hρ => by
    simp only [Code.fv] at hρ
    exact .ret ((hρ _ rfl).symm.trans hx) (Heap.Return.mono (hQ _) h)
  | _, _, _, _, _, _, .oset hx hy hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .oset ((hρ _ (.inl rfl)).symm.trans hx)
      ((ValEnv.evalArg_congr fun z hz => hρ z (.inr (.inl hz))).symm.trans hy) hs
      (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr (.inr hz)))
  | _, _, _, _, _, _, .uset hx hy hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .uset ((hρ _ (.inl rfl)).symm.trans hx) ((hρ _ (.inr (.inl rfl))).symm.trans hy) hs
      (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr (.inr hz)))
  | _, _, _, _, _, _, .sset hx hy ht hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .sset ((hρ _ (.inl rfl)).symm.trans hx) ((hρ _ (.inr (.inl rfl))).symm.trans hy) ht hs
      (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr (.inr hz)))
  | _, _, _, _, _, _, .setTag hx hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .setTag ((hρ _ (.inl rfl)).symm.trans hx) hs
      (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr hz))
  | _, _, _, _, _, _, .inc hx hs hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .inc ((hρ _ (.inl rfl)).symm.trans hx) hs (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr hz))
  | _, _, _, _, _, _, .dec K hx hd hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .dec K ((hρ _ (.inl rfl)).symm.trans hx) hd fun σ' h =>
      (hk σ' h).weaken hΔ hJ hQ fun z hz => hρ z (.inr hz)
  | _, _, _, _, _, _, .delBox hx hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .delBox ((hρ _ (.inl rfl)).symm.trans hx) (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr hz))
  | _, _, _, _, _, _, .delPtr hx ha hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    exact .delPtr ((hρ _ (.inl rfl)).symm.trans hx) ha
      (hk.weaken hΔ hJ hQ fun z hz => hρ z (.inr hz))
  | _, _, _, _, _, _, .letValues K has hcall hk, _, _, _, _, hΔ, hJ, hQ, hρ => by
    simp only [Code.jfv, Code.fv] at hJ hρ
    refine .letValues _ ((ValEnv.evalArgs_congr fun z hz => hρ z (.inl hz)).symm.trans has)
      (ValuesCall.mono hΔ (fun _ _ _ => id) (ValuesCall.strengthen hcall))
      fun t' rvs σ' ⟨hlen, _, hr⟩ =>
        (hk t' rvs σ' hr).weaken hΔ hJ hQ fun z hz =>
          ValEnv.bindAll_agree hlen fun hn => hρ z (.inr ⟨hn, hz⟩)
  | _, _, _, _, _, _, .returnValues hrl has hlen hpk hq, _, _, _, _, _, _, hQ, hρ => by
    simp only [Code.fv] at hρ
    exact .returnValues hrl ((ValEnv.evalArgs_congr hρ).symm.trans has) hlen hpk (hQ _ _ _ hq)

theorem Heap.Code.WpJp.weaken {S} {Δ : Env} {rl? : Option ResultLayout}
    : {J : JEnv} → {ρ : ValEnv} → {Q : Heap.Post} → {j : FVarId} → {ps : Array (Param .impure)}
      → {body : Code .impure} → {t : Impure.Trace} → {vs : List Val} → {σ : Heap.State}
      → Code.WpJp S Δ rl? J ρ Q j ps body t vs σ
      → ∀ {Δ' : Env} {J' : JEnv} {ρ' : ValEnv} {Q' : Heap.Post},
        Δ.Le Δ' → (∀ i t ws σ, Code.jfv body i → J i t ws σ → J' i t ws σ)
          → (∀ t r σ, Q t r σ → Q' t r σ)
          → (∀ x, x ∉ ps.toList.map (·.fvarId) → Code.fv body x → ρ x = ρ' x)
          → Code.WpJp S Δ' rl? J' ρ' Q' j ps body t vs σ
  | _, _, _, j, _, _, _, _, _, .intro Jj hJj hlen hty hb, _, _, _, _, hΔ, hJ, hQ, hρ =>
    .intro Jj
      (fun t' ws σ' h => (hJj t' ws σ' h).weaken hΔ hJ hQ hρ)
      hlen hty
      (hb.weaken hΔ (JEnv.set_imp j (fun _ _ _ => id) fun i t' ws σ' _ hi => hJ i t' ws σ' hi) hQ
        fun x hx => ValEnv.bindAll_agree (by simpa using hlen) fun hn => hρ x hn hx)

end

/-- Updating a variable that `c` does not read is irrelevant. -/
theorem Heap.Code.Wp.set_of_not_fv
    {S} {Δ : Env} {rl? : Option ResultLayout} {J ρ t Q σ} {c : Code .impure} {x : FVarId}
    (h : ¬ Code.fv c x) (v : Val)
    : Code.Wp S Δ rl? J (ρ.set x v) t Q c σ ↔ Code.Wp S Δ rl? J ρ t Q c σ :=
  have hρ : ∀ y, Code.fv c y → ρ.set x v y = ρ y := fun _ hy =>
    ValEnv.set_ne _ _ fun he => h (he ▸ hy)
  ⟨
    fun hw => hw.weaken (.refl _) (fun _ _ _ _ _ => id) (fun _ _ _ => id) hρ,
    fun hw => hw.weaken (.refl _) (fun _ _ _ _ _ => id) (fun _ _ _ => id) fun y hy => (hρ y hy).symm
  ⟩

/--
The arguments and states that enter a join point satisfy every invariant closed under its body.
-/
theorem Heap.Code.WpJp.lfp
    {S} {Δ : Env} {rl? : Option ResultLayout} {J ρ Q j ps body}
    {L : Impure.Trace → List Val → Heap.State → Prop}
    (hL : ∀ t ws σ',
      ws.length = ps.size → Val.HasTys ps.toList ws
        → Code.Wp S Δ rl? (J.set j L) (ρ.bindAll ps.toList ws) t Q body σ'
        → L t ws σ')
    : ∀ {t vs σ}, Code.WpJp S Δ rl? J ρ Q j ps body t vs σ → L t vs σ
  | _, _, _, .intro _ hJj hlen hty hb =>
    hL _ _ _ hlen hty
      (hb.weaken (.refl _)
        (JEnv.set_imp j (fun t ws σ' h => Code.WpJp.lfp hL (hJj t ws σ' h)) fun _ _ _ _ _ _ => id)
        (fun _ _ _ => id)
        fun _ _ => rfl)

/-! ## Unfolding by one rule -/

section Unfold

variable
  {S : Sigs} {Δ : Env} {rl? : Option ResultLayout} {J : JEnv} {ρ : ValEnv} {t : Impure.Trace}
  {Q : Heap.Post} {σ : Heap.State}

@[heapWp_unfold]
theorem Heap.Code.Wp.let_iff {decl : LetDecl .impure} {k : Code .impure}
    : Code.Wp S Δ rl? J ρ t Q (.let decl k) σ
      ↔ LetValue.wp S Δ ρ decl.type decl.value t σ fun t' r σ' =>
        r.HasTy decl.type ∧ Code.Wp S Δ rl? J (ρ.set decl.fvarId r) t' Q k σ' :=
  ⟨fun | .let _ hv hty hk => LetValue.wp_mono (.refl _) (fun t' r σ' h => ⟨hty t' r σ' h, hk t' r σ' h⟩) hv,
   fun h => .let _ h (fun _ _ _ hr => hr.1) fun _ _ _ hr => hr.2⟩

/--
A join point declaration amounts to the jumps to it lying in every invariant closed under its body.
-/
@[heapWp_unfold]
theorem Heap.Code.Wp.jp_iff
    {j : FVarId} {n : Name} {ps : Array (Param .impure)} {ty : Expr} {body k : Code .impure}
    : Code.Wp S Δ rl? J ρ t Q (.jp ⟨j, n, ps, ty, body⟩ k) σ
      ↔ ∀ Jj : Impure.Trace → List Val → Heap.State → Prop,
        (∀ t' vs σ',
            vs.length = ps.size → Val.HasTys ps.toList vs
              → Code.Wp S Δ rl? (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body σ'
              → Jj t' vs σ')
          → Code.Wp S Δ rl? (J.set j Jj) ρ t Q k σ := by
  refine ⟨
    fun h L hL => ?_,
    fun h => .jp _ (fun _ _ _ => id) (h _ fun _ _ _ hlen hty hb => .intro _ (fun _ _ _ => id) hlen hty hb)
  ⟩
  cases h with
  | jp Jj hJj hk =>
    exact hk.weaken (.refl _)
      (JEnv.set_imp j (fun t' vs σ' h => (hJj t' vs σ' h).lfp hL) fun _ _ _ _ _ _ => id)
      (fun _ _ _ => id)
      fun _ _ => rfl

theorem Heap.Code.Wp.jp_iff' {decl : FunDecl .impure} {k : Code .impure}
    : Code.Wp S Δ rl? J ρ t Q (.jp decl k) σ
      ↔ ∀ Jj : Impure.Trace → List Val → Heap.State → Prop,
        (∀ t' vs σ',
            vs.length = decl.params.size → Val.HasTys decl.params.toList vs
              → Code.Wp S Δ rl? (J.set decl.fvarId Jj) (ρ.bindAll decl.params.toList vs) t' Q
                decl.value σ'
              → Jj t' vs σ')
          → Code.Wp S Δ rl? (J.set decl.fvarId Jj) ρ t Q k σ := by
  cases decl; exact Code.Wp.jp_iff

@[heapWp_unfold]
theorem Heap.Code.Wp.jmp_iff {j : FVarId} {as : Array (Arg .impure)}
    : Code.Wp S Δ rl? J ρ t Q (.jmp j as) σ
      ↔ match ρ.evalArgs as with
        | some vs => J j t vs σ
        | none => False := by
  refine ⟨fun | .jmp has h => by simp only [has]; exact h, fun h => ?_⟩
  split at h
  · exact .jmp ‹_› h
  · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.cases_iff {c : Cases .impure}
    : Code.Wp S Δ rl? J ρ t Q (.cases c) σ
      ↔ ∃ dv tag k,
        ρ c.discr = some dv ∧ σ.tag? dv = some tag ∧ selectAlt tag c.alts.toList = some k
          ∧ Code.Wp S Δ rl? J ρ t Q k σ := by
  rcases c with ⟨tn, rt, d, ⟨alts⟩⟩
  exact ⟨
    fun | .cases hd ht hsel hk => ⟨_, _, _, hd, ht, hsel, hk⟩,
    fun ⟨_, _, _, hd, ht, hsel, hk⟩ => .cases hd ht hsel hk
  ⟩

@[heapWp_unfold]
theorem Heap.Code.Wp.return_iff {x : FVarId}
    : Code.Wp S Δ rl? J ρ t Q (.return x) σ
      ↔ match ρ x with
        | some v => Heap.Return v rl? σ (Q t)
        | none => False := by
  refine ⟨fun | .ret hx h => by simp only [hx]; exact h, fun h => ?_⟩
  split at h
  · exact .ret ‹_› h
  · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.unreach_iff {ty : Expr} : Code.Wp S Δ rl? J ρ t Q (.unreach ty) σ ↔ False :=
  ⟨nofun, False.elim⟩

@[heapWp_unfold]
theorem Heap.Code.Wp.oset_iff {x : FVarId} {i : Nat} {y : Arg .impure} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.oset x i y k h) σ
      ↔ match ρ x, ρ.evalArg y with
        | some xv, some yv =>
          match σ.modifyCtor? xv (·.setObj? i yv) with
          | some σ' => Code.Wp S Δ rl? J ρ t Q k σ'
          | none => False
        | _, _ => False := by
  refine ⟨fun | .oset hx hy hs hk => by simp only [hx, hy, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .oset ‹_› ‹_› ‹_› h

@[heapWp_unfold]
theorem Heap.Code.Wp.uset_iff {x : FVarId} {i : Nat} {y : FVarId} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.uset x i y k h) σ
      ↔ match ρ x, ρ y with
        | some xv, some yv =>
          match σ.modifyCtor? xv (·.setUSize? i yv) with
          | some σ' => Code.Wp S Δ rl? J ρ t Q k σ'
          | none => False
        | _, _ => False := by
  refine ⟨fun | .uset hx hy hs hk => by simp only [hx, hy, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .uset ‹_› ‹_› ‹_› h

@[heapWp_unfold]
theorem Heap.Code.Wp.sset_iff {x : FVarId} {n off : Nat} {y : FVarId} {ty : Expr} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.sset x n off y ty k h) σ
      ↔ match ρ x, ρ y, ScalarTy.ofExpr? ty with
        | some xv, some yv, some st =>
          match σ.modifyCtor? xv (·.setScalar? n off st yv) with
          | some σ' => Code.Wp S Δ rl? J ρ t Q k σ'
          | none => False
        | _, _, _ => False := by
  refine ⟨fun | .sset hx hy ht hs hk => by simp only [hx, hy, ht, hs]; exact hk, fun h => ?_⟩
  (repeat' split at h) <;> first | exact h.elim | exact .sset ‹_› ‹_› ‹_› ‹_› h

@[heapWp_unfold]
theorem Heap.Code.Wp.setTag_iff {x : FVarId} {cidx : Nat} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.setTag x cidx k h) σ
      ↔ match ρ x >>= (σ.modifyCtor? · (·.setTag? cidx)) with
        | some σ' => Code.Wp S Δ rl? J ρ t Q k σ'
        | none => False := by
  refine ⟨fun | .setTag hx hs hk => ?_, fun h => ?_⟩
  · simp only [hx, Option.bind_eq_bind, Option.bind_some, hs]; exact hk
  split at h
  · next heq =>
      obtain ⟨xv, hx, hs⟩ := Option.bind_eq_some_iff.1 heq
      exact .setTag hx hs h
  · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.inc_iff {x : FVarId} {n : Nat} {check persistent : Bool} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.inc x n check persistent k h) σ
      ↔ match ρ x >>= (σ.inc? · n check persistent) with
        | some σ' => Code.Wp S Δ rl? J ρ t Q k σ'
        | none => False := by
  refine ⟨fun | .inc hx hs hk => ?_, fun h => ?_⟩
  · simp only [hx, Option.bind_eq_bind, Option.bind_some, hs]; exact hk
  split at h
  · next heq =>
      obtain ⟨xv, hx, hs⟩ := Option.bind_eq_some_iff.1 heq
      exact .inc hx hs h
  · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.dec_iff
    {x : FVarId} {n : Nat} {check persistent : Bool} {objs? : Option Nat} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.dec x n check persistent objs? k h) σ
      ↔ match ρ x with
        | some xv => σ.dec xv n check persistent objs? (Code.Wp S Δ rl? J ρ t Q k)
        | none => False := by
  refine ⟨fun | .dec _ hx hd hk => by simp only [hx]; exact State.dec_mono hk hd, fun h => ?_⟩
  split at h
  · exact .dec _ ‹_› h fun _ => id
  · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.del_iff {x : FVarId} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.del x k h) σ
      ↔ match ρ x with
        | some (.box _) => Code.Wp S Δ rl? J ρ t Q k σ
        | some (.ptr a) =>
          match σ.heap a with
          | some ⟨1, .ctor _⟩ => Code.Wp S Δ rl? J ρ t Q k (σ.free a)
          | _ => False
        | _ => False := by
  refine ⟨
    fun
      | .delBox hx hk => by simp only [hx]; exact hk
      | .delPtr hx ha hk => by simp only [hx, ha]; exact hk,
    fun h => ?_
  ⟩
  (repeat' split at h) <;> first | exact h.elim | exact .delBox ‹_› h | exact .delPtr ‹_› ‹_› h

@[heapWp_unfold]
theorem Heap.Code.Wp.letValues_iff {rs : Array (Param .impure)} {f : Name}
    {as : Array (Arg .impure)} {k : Code .impure} {h}
    : Code.Wp S Δ rl? J ρ t Q (.letValues rs f as k h) σ
      ↔ match ρ.evalArgs as with
        | some vs =>
          Heap.ValuesCall S Δ rs.toList f vs t σ fun t' rvs σ' =>
            Code.Wp S Δ rl? J (ρ.bindAll rs.toList rvs) t' Q k σ'
        | none => False := by
  refine ⟨fun | .letValues _ has hcall hk => ?_, fun h => ?_⟩
  · simp only [has]
    exact ValuesCall.mono (.refl _) hk hcall
  · split at h
    · exact .letValues _ ‹_› h fun _ _ _ => id
    · exact h.elim

@[heapWp_unfold]
theorem Heap.Code.Wp.returnValues_iff {as : Array (Arg .impure)} {h}
    : Code.Wp S Δ rl? J ρ t Q (.returnValues as h) σ
      ↔ match rl?, ρ.evalArgs as with
        | some rl, some vs =>
          vs.length = rl.numObjs + 1 ∧
            match RetVal.PackMulti vs with
            | some rv => Q t rv σ
            | none => False
        | _, _ => False := by
  refine ⟨fun | .returnValues hrl has hlen hpk hq => ?_, fun h => ?_⟩
  · simp only [hrl, has, hpk]; exact ⟨hlen, hq⟩
  · (repeat' split at h) <;>
      first | exact h.elim | exact h.2.elim | exact .returnValues rfl ‹_› h.1 ‹_› h.2

@[heapWp_unfold]
theorem Heap.Code.Wp.fun_iff {decl : FunDecl .impure} {k h}
    : Code.Wp S Δ rl? J ρ t Q (.fun decl k h) σ ↔ False :=
  ⟨nofun, False.elim⟩

end Unfold

/-! ## `cases` and join points -/

/-- Refinement of a `cases` whose alternatives are replaced pointwise by refinements. -/
theorem Heap.Code.Wp.cases_of_altsRel
    {S} {Δ : Env} {rl? : Option ResultLayout} {J ρ t Q σ} {R : Code .impure → Code .impure → Prop}
    {c : Cases .impure} {alts' : Array (Alt .impure)}
    (hr : AltsRel (fun _ => R) c.alts.toList alts'.toList)
    (hR : ∀ k k', R k k' → Code.Wp S Δ rl? J ρ t Q k σ → Code.Wp S Δ rl? J ρ t Q k' σ)
    : Code.Wp S Δ rl? J ρ t Q (.cases c) σ → Code.Wp S Δ rl? J ρ t Q (.cases (c.updateAlts alts')) σ := by
  rw [Code.Wp.cases_iff, Code.Wp.cases_iff]
  rintro ⟨dv, tag, k, h₁, h₂, h₃, h₄⟩
  obtain ⟨-, k', hk', hR'⟩ := hr.selectAlt h₃
  rcases c with ⟨_, _, _, _⟩
  exact ⟨dv, tag, k', h₁, h₂, hk', hR k k' hR' h₄⟩

/-- Congruence of refinement for join point declarations. -/
theorem Heap.Code.Wp.jp_of_refine
    {S} {Δ : Env} {rl? : Option ResultLayout} {J ρ t Q σ} {j : FVarId} {n₁ n₂ : Name}
    {ps : Array (Param .impure)} {ty₁ ty₂ : Expr} {body₁ body₂ k₁ k₂ : Code .impure}
    (hb : ∀ Jj t' vs σ',
      vs.length = ps.size → Val.HasTys ps.toList vs
        → Code.Wp S Δ rl? (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body₁ σ'
        → Code.Wp S Δ rl? (J.set j Jj) (ρ.bindAll ps.toList vs) t' Q body₂ σ')
    (hk : ∀ Jj, Code.Wp S Δ rl? (J.set j Jj) ρ t Q k₁ σ → Code.Wp S Δ rl? (J.set j Jj) ρ t Q k₂ σ)
    : Code.Wp S Δ rl? J ρ t Q (.jp ⟨j, n₁, ps, ty₁, body₁⟩ k₁) σ
      → Code.Wp S Δ rl? J ρ t Q (.jp ⟨j, n₂, ps, ty₂, body₂⟩ k₂) σ := by
  simp only [Code.Wp.jp_iff]
  exact fun h Jj hJj =>
    hk Jj (h Jj fun t' vs σ' hlen hty hb₁ => hJj t' vs σ' hlen hty (hb Jj t' vs σ' hlen hty hb₁))

end Lean.Compiler.LCNF.Sem
