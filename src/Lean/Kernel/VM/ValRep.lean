/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Cache
public import Lean.Kernel.VM.Compare
public import Lean.Kernel.VM.Run
public import Lean.Kernel.VM.Spec
import Init.ByCases
import Init.Data.Array.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Init.Data.Option.Lemmas
import Init.Omega
import Init.Tactics

/-!
# Step-indexed value refinement and runtime soundness (`Run` → `Spec`)

`ValRep cfg k W v t` relates a runtime `Value` `v` to a closed `Spec.Term` `t` at step budget `k`
under an append-only proof table `W : Array Spec.Term` assigning a closed `Spec.Term` to each
allocated thunk cell in `State.heap`, paired with `HeapOk cfg k W s.heap`.
-/

namespace Lean.Kernel.VM

@[expose] public section

namespace Spec.Term

def ClosedAt (d : Nat) : Spec.Term → Prop
  | .var i => i < d
  | .app f a => ClosedAt d f ∧ ClosedAt d a
  | .lam b => ClosedAt (d + 1) b
  | .letE a b => ClosedAt d a ∧ ClosedAt (d + 1) b
  | .pi _ a b => ClosedAt d a ∧ ClosedAt (d + 1) b
  | .proj _ _ e => ClosedAt d e
  | _ => True

abbrev Closed (t : Spec.Term) : Prop := ClosedAt 0 t

theorem ClosedAt.mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) {t : Spec.Term} (h : ClosedAt d₁ t) :
    ClosedAt d₂ t := by
  induction t generalizing d₁ d₂ with
  | var i => dsimp [ClosedAt] at h ⊢; omega
  | app f a ihf iha => exact ⟨ihf hle h.1, iha hle h.2⟩
  | lam b ih => exact ih (by omega) h
  | letE a b iha ihb => exact ⟨iha hle h.1, ihb (by omega) h.2⟩
  | pi _ a b iha ihb => exact ⟨iha hle h.1, ihb (by omega) h.2⟩
  | proj _ _ e ih => exact ih hle h
  | _ => trivial

theorem subst_of_closedAt (d m : Nat) {t x : Spec.Term} (ht : ClosedAt m t) (hmd : m ≤ d) :
    Spec.subst t x d = t := by
  induction t generalizing d m with
  | var i =>
    dsimp [ClosedAt] at ht
    have hne : (i == d) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [Spec.subst, hne]
  | app f a ihf iha =>
    dsimp [ClosedAt] at ht
    simp [Spec.subst, ihf d m ht.1 hmd, iha d m ht.2 hmd]
  | lam b ih =>
    dsimp [ClosedAt] at ht
    simp [Spec.subst, ih (d + 1) (m + 1) ht (by omega)]
  | letE a b iha ihb =>
    dsimp [ClosedAt] at ht
    simp [Spec.subst, iha d m ht.1 hmd, ihb (d + 1) (m + 1) ht.2 (by omega)]
  | pi _ a b iha ihb =>
    dsimp [ClosedAt] at ht
    simp [Spec.subst, iha d m ht.1 hmd, ihb (d + 1) (m + 1) ht.2 (by omega)]
  | proj _ _ e ih =>
    dsimp [ClosedAt] at ht
    simp [Spec.subst, ih d m ht hmd]
  | _ => rfl

theorem subst_closed {t x : Spec.Term} (ht : Closed t) (d : Nat := 0) :
    Spec.subst t x d = t :=
  subst_of_closedAt d 0 ht (Nat.zero_le d)

theorem ClosedAt.subst {d : Nat} {t x : Spec.Term} (ht : ClosedAt (d + 1) t) (hx : Closed x) :
    ClosedAt d (Spec.subst t x d) := by
  induction t generalizing d with
  | var i =>
    dsimp [ClosedAt] at ht
    simp only [Spec.subst]
    by_cases heq : i = d
    · simp [heq, hx.mono (Nat.zero_le d)]
    · have hne : (i == d) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ite_false]
      dsimp [ClosedAt]; omega
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | lam b ih => exact ih ht
  | letE a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
  | pi _ a b iha ihb => exact ⟨iha ht.1, ihb ht.2⟩
  | proj _ _ e ih => exact ih ht
  | _ => trivial

theorem closedAt_read (e : Expr) (d : Nat) (free : Nat → Spec.Term)
    (hfree : ∀ j, Closed (free j)) :
    ClosedAt d (Spec.read e d free) := by
  induction e generalizing d with
  | bvar i =>
    simp only [Spec.read]
    split
    · next hlt => exact hlt
    · exact (hfree _).mono (Nat.zero_le d)
  | app f a ihf iha => exact ⟨ihf d, iha d⟩
  | lam _ _ b _ _ ih => exact ih (d + 1)
  | forallE _ dm b _ ihd ihb => exact ⟨ihd d, ihb (d + 1)⟩
  | letE _ _ x b _ _ ihx ihb => exact ⟨ihx d, ihb (d + 1)⟩
  | proj _ _ s ih => exact ih d
  | mdata _ s ih => exact ih d
  | _ => trivial

theorem closed_term (e : Expr) : Closed (Spec.term e) :=
  closedAt_read e 0 (fun _ => .stuck) (fun _ => trivial)

theorem subst_read (e : Expr) (d : Nat) (free : Nat → Spec.Term) (x : Spec.Term)
    (hfree : ∀ j, Closed (free j)) :
    Spec.subst (Spec.read e (d + 1) free) x d =
      Spec.read e d (fun | 0 => x | j + 1 => free j) := by
  induction e generalizing d with
  | bvar i =>
    simp only [Spec.read]
    by_cases hlt : i < d
    · have hlt1 : i < d + 1 := by omega
      have hne : (i == d) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hlt, hlt1, Spec.subst, hne]
    · by_cases heq : i = d
      · subst heq
        simp [Nat.lt_irrefl, Spec.subst]
      · have hgt : ¬ (i < d + 1) := by omega
        obtain ⟨j, hj⟩ : ∃ j, i - d = j + 1 := ⟨i - d - 1, by omega⟩
        have hj' : i - (d + 1) = j := by omega
        simp only [hlt, hgt, ite_false, hj, hj']
        exact subst_closed (hfree j) d
  | app f a ihf iha => simp [Spec.read, Spec.subst, ihf d, iha d]
  | lam _ _ b _ _ ih => simp [Spec.read, Spec.subst, ih (d + 1)]
  | forallE _ dm b _ ihd ihb => simp [Spec.read, Spec.subst, ihd d, ihb (d + 1)]
  | letE _ _ v b _ _ ihv ihb => simp [Spec.read, Spec.subst, ihv d, ihb (d + 1)]
  | proj _ _ s ih => simp [Spec.read, Spec.subst, ih d]
  | mdata _ s ih => simp [Spec.read, ih d]
  | _ => rfl

def appList (f : Spec.Term) (args : List Spec.Term) : Spec.Term :=
  args.foldl .app f

@[simp] theorem appList_nil (f : Spec.Term) : appList f [] = f := rfl
@[simp] theorem appList_cons (f a : Spec.Term) (as : List Spec.Term) :
    appList f (a :: as) = appList (.app f a) as := rfl

theorem appList_append (f : Spec.Term) (as bs : List Spec.Term) :
    appList f (as ++ bs) = appList (appList f as) bs := by
  simp [appList, List.foldl_append]

theorem Closed.appList {f : Spec.Term} {args : List Spec.Term}
    (hf : Closed f) (ha : ∀ x ∈ args, Closed x) :
    Closed (appList f args) := by
  induction args generalizing f with
  | nil => exact hf
  | cons a as ih =>
    exact ih ⟨hf, ha a List.mem_cons_self⟩ (fun x hx => ha x (List.mem_cons_of_mem a hx))

theorem eval_appList {env : Decls} {limit : Nat} (fuel : Nat) (f : Spec.Term)
    (args extra : List Spec.Term) :
    Spec.eval env limit (fuel + args.length) (appList f args) extra =
      Spec.eval env limit fuel f (args ++ extra) := by
  induction args generalizing f fuel with
  | nil => simp
  | cons a as ih =>
    have hlen : fuel + (a :: as).length = (fuel + 1) + as.length := by simp; omega
    rw [appList_cons, hlen, ih (fuel + 1) (.app f a)]
    rfl

end Spec.Term

/-! ## Fuel monotonicity and determinism of `Spec.eval` -/

namespace ValRep

theorem sameData_mono_eval {env : Decls} {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {c₁ c₂ : Nat} (hc : c₁ ≤ c₂) {xs ys : List Spec.Term}
    (h : Spec.sameData env ev₁ c₁ xs ys = true) :
    Spec.sameData env ev₂ c₂ xs ys = true := by
  induction c₁ generalizing c₂ xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp [Spec.sameData] at h ⊢
  | succ c₁ ihc =>
    cases xs with
    | nil =>
      cases ys <;> simp [Spec.sameData] at h ⊢
    | cons x xs =>
      cases ys with
      | nil => simp [Spec.sameData] at h
      | cons y ys =>
        obtain ⟨c₂', rfl⟩ : ∃ c₂', c₂ = c₂' + 1 := ⟨c₂ - 1, by omega⟩
        simp only [Spec.sameData] at h ⊢
        cases hx : ev₁ x [] with
        | none => simp [hx] at h
        | some a =>
          cases hy : ev₁ y [] with
          | none => simp [hx, hy] at h
          | some b =>
            simp only [hx, hy] at h
            rw [ih _ _ _ hx, ih _ _ _ hy]
            cases hcmp : Spec.compareHead env a b with
            | none => simp [hcmp] at h
            | some p =>
              simp only [hcmp] at h ⊢
              exact ihc (by omega) h

theorem bind_guard_eq_some {p : Prop} [Decidable p] {f : Unit → Option α} {v : α}
    (h : (guard p >>= f) = some v) : p ∧ f () = some v := by
  by_cases hp : p
  · simp [guard, hp, pure, bind, Option.bind] at h
    exact ⟨hp, h⟩
  · simp [guard, hp, failure, Alternative.failure, bind, Option.bind] at h

theorem bind_guard_of_some {p : Prop} [Decidable p] {f : Unit → Option α} {v : α}
    (hp : p) (hf : f () = some v) : (guard p >>= f) = some v := by
  simp [guard, hp, pure, bind, Option.bind, hf]

theorem binary_mono_eval {op : Nat → Nat → Option Spec.Value} {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.binary op ev₁ args = some sv) :
    Spec.binary op ev₂ args = some sv := by
  cases args with
  | nil => simp [Spec.binary] at h
  | cons x rest =>
    cases rest with
    | nil => simp [Spec.binary] at h
    | cons y rest₂ =>
      cases rest₂ with
      | cons _ _ => simp [Spec.binary] at h
      | nil =>
        dsimp only [Spec.binary, bind, Option.bind] at h ⊢
        cases hx : ev₁ x [] with
        | none => simp [hx] at h
        | some va =>
          rw [hx] at h; rw [ih _ _ _ hx]
          cases va <;> dsimp only at h ⊢
          case nat a =>
            cases hy : ev₁ y [] with
            | none => simp [hy] at h
            | some vb =>
              rw [hy] at h; rw [ih _ _ _ hy]
              cases vb <;> first | exact h | simp at h
          all_goals simp at h

theorem unfoldBytes_mono_eval {env : Decls} {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {name : Name} {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.unfoldBytes env ev₁ name args = some sv) :
    Spec.unfoldBytes env ev₂ name args = some sv := by
  unfold Spec.unfoldBytes at h ⊢
  cases hf : env.find? name with
  | none => simp [hf] at h
  | some info =>
    cases info <;> simp only [hf] at h ⊢
    case defnInfo d =>
      have ⟨hp, hev⟩ := bind_guard_eq_some h
      exact bind_guard_of_some hp (ih _ _ _ hev)
    all_goals simp at h

theorem eqRec_mono_eval {env : Decls} {c₁ c₂ : Nat} (hc : c₁ ≤ c₂) {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.eqRec env c₁ ev₁ args = some sv) :
    Spec.eqRec env c₂ ev₂ args = some sv := by
  match args with
  | ty :: x :: m :: refl :: y :: pf :: extra =>
    unfold Spec.eqRec at h ⊢
    have ⟨hcond, hev⟩ := bind_guard_eq_some h
    have hq : Spec.isQuot ev₁ y = true → Spec.isQuot ev₂ y = true := by
      unfold Spec.isQuot
      cases hy : ev₁ y [] with
      | none => simp
      | some vy => rw [ih _ _ _ hy]; exact id
    have hsd : Spec.sameData env ev₁ c₁ [x] [y] = true →
        Spec.sameData env ev₂ c₂ [x] [y] = true :=
      sameData_mono_eval ih hc
    have hcond₂ : (pf.isAppOfArity ``Eq.refl 2 || ty.isProp env 0 ||
        (pf.isAppOfArity ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport env && Spec.isQuot ev₂ y) ||
        Spec.sameData env ev₂ c₂ [x] [y]) = true := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond ⊢
      rcases hcond with ((h1 | h2) | ⟨⟨h3a, h3b⟩, h3c⟩) | h4
      · exact .inl (.inl (.inl h1))
      · exact .inl (.inl (.inr h2))
      · exact .inl (.inr ⟨⟨h3a, h3b⟩, hq h3c⟩)
      · exact .inr (hsd h4)
    exact bind_guard_of_some hcond₂ (ih _ _ _ hev)
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    simp [Spec.eqRec] at h

theorem primitive?_isNone_eq (env : Decls) (limit c₁ c₂ : Nat) (n : Name) (arity : Nat) :
    (Spec.primitive? env limit c₁ n arity).isNone =
      (Spec.primitive? env limit c₂ n arity).isNone := by
  unfold Spec.primitive?
  split <;> try rfl
  by_cases heq : Spec.hasEqRec env = true <;> simp [heq]

theorem primitive_mono_eval {env : Decls} {limit c₁ c₂ : Nat} (hc : c₁ ≤ c₂)
    {n : Name} {arity : Nat}
    {op₁ : Spec.Eval → List Spec.Term → Option Spec.Value}
    (hop : Spec.primitive? env limit c₁ n arity = some op₁)
    {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {args : List Spec.Term} {sv : Spec.Value}
    (h : op₁ ev₁ args = some sv) :
    ∃ op₂, Spec.primitive? env limit c₂ n arity = some op₂ ∧ op₂ ev₂ args = some sv := by
  unfold Spec.primitive? at hop ⊢
  split at hop
  · cases hop; exact ⟨_, rfl, h⟩
  · cases hop
    refine ⟨_, rfl, ?_⟩
    match args with
    | [x] =>
      dsimp only [bind, Option.bind] at h ⊢
      cases hx : ev₁ x [] with
      | none => simp [hx] at h
      | some vx =>
        rw [hx] at h; rw [ih _ _ _ hx]
        cases vx <;> first | exact h | simp at h
    | [] | _ :: _ :: _ => simp at h
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · cases hop; exact ⟨_, rfl, binary_mono_eval ih h⟩
  · by_cases heq : Spec.hasEqRec env = true
    · simp only [heq, ite_true, Option.some.injEq] at hop ⊢
      subst hop; exact ⟨_, rfl, eqRec_mono_eval hc ih h⟩
    · simp [heq] at hop
  · cases hop
    refine ⟨_, rfl, ?_⟩
    match args with
    | [x] =>
      dsimp only [bind, Option.bind] at h ⊢
      cases hx : ev₁ x [] with
      | none => simp [hx] at h
      | some vx =>
        rw [hx] at h; rw [ih _ _ _ hx]
        cases vx <;> first | exact h | exact unfoldBytes_mono_eval ih h
    | [] | _ :: _ :: _ => simp at h
  · cases hop
    refine ⟨_, rfl, ?_⟩
    match args with
    | [x, i] =>
      dsimp only [bind, Option.bind] at h ⊢
      cases hx : ev₁ x [] with
      | none => simp [hx] at h
      | some vx =>
        rw [hx] at h; rw [ih _ _ _ hx]
        cases vx
        case bytes b =>
          dsimp only at h ⊢
          cases hi : ev₁ i [] with
          | none => simp [hi] at h
          | some vi =>
            rw [hi] at h; rw [ih _ _ _ hi]
            cases vi <;> first | exact h | simp at h
        all_goals exact unfoldBytes_mono_eval ih h
    | [] | [_] | _ :: _ :: _ :: _ => simp at h
  · contradiction

theorem step_mono_eval {env : Decls} {limit c₁ c₂ : Nat} (hc : c₁ ≤ c₂) {ev₁ ev₂ : Spec.Eval}
    (ih : ∀ t args sv, ev₁ t args = some sv → ev₂ t args = some sv)
    {t : Spec.Term} {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.step env limit c₁ ev₁ t args = some sv) :
    Spec.step env limit c₂ ev₂ t args = some sv := by
  cases t with
  | app f x => exact ih _ _ _ h
  | lam b =>
    cases args with
    | nil => simp [Spec.step] at h
    | cons x xs => exact ih _ _ _ h
  | letE a b => exact ih _ _ _ h
  | pi _ _ _ => simpa [Spec.step] using h
  | lit l => cases l <;> simpa [Spec.step] using h
  | byteList _ _ => simpa [Spec.step] using h
  | var _ | stuck => simp [Spec.step] at h
  | proj s i e =>
    dsimp only [Spec.step, Option.bind] at h ⊢
    cases he : ev₁ e [] with
    | none => simp [he] at h
    | some ve =>
      rw [he] at h; rw [ih _ _ _ he]
      cases ve with
      | ctor c fs =>
        unfold Spec.project at h ⊢
        cases hc : env.find? c with
        | none => simp [hc] at h
        | some info =>
          cases info <;> simp only [hc] at h ⊢
          case ctorInfo ci =>
            have ⟨hg, hrest⟩ := bind_guard_eq_some h
            refine bind_guard_of_some hg ?_
            dsimp only [bind, Option.bind] at hrest ⊢
            cases hfi : fs[i]? with
            | none => simp [hfi] at hrest
            | some fld =>
              rw [hfi] at hrest
              exact ih _ _ _ hrest
          all_goals simp at h
      | str _ | bytes _ => simpa [Spec.project] using h
      | _ => simp [Spec.project] at h
  | const n arity =>
    simp only [Spec.step, Spec.constant] at h ⊢
    cases hp : Spec.primitive? env limit c₁ n arity with
    | some op₁ =>
      simp only [hp] at h
      obtain ⟨op₂, hp₂, h₂⟩ := primitive_mono_eval hc hp ih h
      simpa [hp₂] using h₂
    | none =>
      have hp₂ : Spec.primitive? env limit c₂ n arity = none :=
        Option.isNone_iff_eq_none.mp
          ((primitive?_isNone_eq env limit c₁ c₂ n arity).symm.trans
            (Option.isNone_iff_eq_none.mpr hp))
      simp only [hp, hp₂] at h ⊢
      cases hf : env.find? n with
      | none => simp [hf, bind, Option.bind] at h
      | some info =>
        simp only [hf, bind, Option.bind] at h ⊢
        have ⟨hlen, hbody⟩ := bind_guard_eq_some h
        refine bind_guard_of_some hlen ?_
        cases info with
        | defnInfo d =>
          have ⟨hs, hd⟩ := bind_guard_eq_some hbody
          exact bind_guard_of_some hs (ih _ _ _ hd)
        | recInfo r =>
          unfold Spec.recursor at hbody ⊢
          cases hm : args[r.getMajorIdx]? with
          | none => simp [hm, bind, Option.bind] at hbody
          | some major =>
            simp only [hm, bind, Option.bind] at hbody ⊢
            cases hi : env.find? r.getMajorInduct with
            | none => simp [hi] at hbody
            | some iinfo =>
              cases iinfo <;> simp only [hi] at hbody ⊢
              case inductInfo ind =>
                cases hty : ind.type.getForallBody <;> simp only [hty] at hbody ⊢
                case sort u =>
                  have ⟨hcr, hmaj_b⟩ := bind_guard_eq_some hbody
                  refine bind_guard_of_some hcr ?_
                  cases hmaj : ev₁ major [] with
                  | none => rw [hmaj] at hmaj_b; nomatch hmaj_b
                  | some vmaj =>
                    rw [hmaj] at hmaj_b
                    rw [ih _ _ _ hmaj]
                    dsimp only at hmaj_b ⊢
                    cases hunp : Spec.unpack ind vmaj with
                    | none => rw [hunp] at hmaj_b; nomatch hmaj_b
                    | some cf =>
                      rcases cf with ⟨ctor, fields⟩
                      rw [hunp] at hmaj_b
                      dsimp only at hmaj_b ⊢
                      unfold Spec.branch at hmaj_b ⊢
                      cases hrule : r.rules.find? (·.ctor == ctor) with
                      | none => simp [hrule, bind, Option.bind] at hmaj_b
                      | some rule =>
                        simp only [hrule, bind, Option.bind] at hmaj_b ⊢
                        have ⟨hnf, hrhs⟩ := bind_guard_eq_some hmaj_b
                        exact bind_guard_of_some hnf (ih _ _ _ hrhs)
                all_goals simp at hbody
              all_goals simp at hbody
        | quotInfo q =>
          dsimp only at hbody ⊢
          cases hqk : q.kind <;> simp only [hqk] at hbody
          · simp at hbody
          · match args with
            | [_, _, _] => exact hbody
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hbody
          · match args with
            | _ :: _ :: _ :: f :: _ :: major :: extra =>
              dsimp only [bind, Option.bind] at hbody ⊢
              cases hmaj : ev₁ major [] with
              | none => rw [hmaj] at hbody; nomatch hbody
              | some vmaj =>
                rw [hmaj] at hbody
                rw [ih _ _ _ hmaj]
                cases vmaj <;> first | exact ih _ _ _ hbody | nomatch hbody
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
              simp at hbody
          · simp at hbody
        | _ => exact hbody

theorem eval_mono {env : Decls} {maxBytes f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    {t : Spec.Term} {args : List Spec.Term} {sv : Spec.Value}
    (h : Spec.eval env maxBytes f₁ t args = some sv) :
    Spec.eval env maxBytes f₂ t args = some sv := by
  induction f₁ generalizing f₂ t args sv with
  | zero => simp [Spec.eval] at h
  | succ f₁ ih =>
    obtain ⟨f₂', rfl⟩ : ∃ f₂', f₂ = f₂' + 1 := ⟨f₂ - 1, by omega⟩
    exact step_mono_eval (by omega) (@ih f₂' (by omega)) h

theorem sameData_mono_fuel {env : Decls} {maxBytes f₁ f₂ c₁ c₂ : Nat}
    (hf : f₁ ≤ f₂) (hc : c₁ ≤ c₂) {xs ys : List Spec.Term}
    (h : Spec.sameData env (Spec.eval env maxBytes f₁) c₁ xs ys = true) :
    Spec.sameData env (Spec.eval env maxBytes f₂) c₂ xs ys = true :=
  sameData_mono_eval (fun _ _ _ => eval_mono hf) hc h

theorem eval_det {env : Decls} {maxBytes f₁ f₂ : Nat}
    {t : Spec.Term} {args : List Spec.Term} {sv₁ sv₂ : Spec.Value}
    (h₁ : Spec.eval env maxBytes f₁ t args = some sv₁)
    (h₂ : Spec.eval env maxBytes f₂ t args = some sv₂) :
    sv₁ = sv₂ := by
  have h₁' := eval_mono (Nat.le_max_left f₁ f₂) h₁
  have h₂' := eval_mono (Nat.le_max_right f₁ f₂) h₂
  rw [h₁'] at h₂'
  exact Option.some.inj h₂'

end ValRep

/-! ## `EvalTo`, `ReducesTo`, `WordSpec`, and `ListSpec` -/

def EvalTo (env : Decls) (maxBytes : Nat) (t : Spec.Term) (sv : Spec.Value) : Prop :=
  ∃ fuel, Spec.eval env maxBytes fuel t [] = some sv

theorem EvalTo.det {env : Decls} {maxBytes : Nat} {t : Spec.Term} {sv₁ sv₂ : Spec.Value}
    (h₁ : EvalTo env maxBytes t sv₁) (h₂ : EvalTo env maxBytes t sv₂) :
    sv₁ = sv₂ := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  exact ValRep.eval_det hf₁ hf₂

structure ReducesTo (env : Decls) (maxBytes : Nat) (t' t : Spec.Term) : Prop where
  closed_lhs : Spec.Term.Closed t'
  closed_rhs : Spec.Term.Closed t
  step : ∀ (fuel : Nat) (args : List Spec.Term) (sv : Spec.Value),
    Spec.eval env maxBytes fuel t args = some sv →
    ∃ fuel', Spec.eval env maxBytes fuel' t' args = some sv

namespace ReducesTo

theorem refl {env : Decls} {maxBytes : Nat} {t : Spec.Term} (ht : Spec.Term.Closed t) :
    ReducesTo env maxBytes t t :=
  ⟨ht, ht, fun fuel _ _ h => ⟨fuel, h⟩⟩

theorem trans {env : Decls} {maxBytes : Nat} {t₁ t₂ t₃ : Spec.Term}
    (h₁₂ : ReducesTo env maxBytes t₁ t₂) (h₂₃ : ReducesTo env maxBytes t₂ t₃) :
    ReducesTo env maxBytes t₁ t₃ :=
  ⟨h₁₂.closed_lhs, h₂₃.closed_rhs, fun fuel args sv h => by
    obtain ⟨f₂, hf₂⟩ := h₂₃.step fuel args sv h
    exact h₁₂.step f₂ args sv hf₂⟩

theorem app {env : Decls} {maxBytes : Nat} {f' f a : Spec.Term}
    (hf : ReducesTo env maxBytes f' f) (ha : Spec.Term.Closed a) :
    ReducesTo env maxBytes (.app f' a) (.app f a) := by
  refine ⟨⟨hf.closed_lhs, ha⟩, ⟨hf.closed_rhs, ha⟩, fun fuel args sv h => ?_⟩
  cases fuel with
  | zero => simp [Spec.eval] at h
  | succ fuel =>
    obtain ⟨fuel', hf'⟩ := hf.step fuel (a :: args) sv h
    exact ⟨fuel' + 1, hf'⟩

theorem appList {env : Decls} {maxBytes : Nat} {f' f : Spec.Term} {args : List Spec.Term}
    (hf : ReducesTo env maxBytes f' f) (ha : ∀ x ∈ args, Spec.Term.Closed x) :
    ReducesTo env maxBytes (Spec.Term.appList f' args) (Spec.Term.appList f args) := by
  induction args generalizing f' f with
  | nil => exact hf
  | cons a as ih =>
    exact ih (hf.app (ha a List.mem_cons_self)) (fun x hx => ha x (List.mem_cons_of_mem a hx))

theorem evalTo {env : Decls} {maxBytes : Nat} {t' t : Spec.Term} {sv : Spec.Value}
    (hr : ReducesTo env maxBytes t' t) (he : EvalTo env maxBytes t sv) :
    EvalTo env maxBytes t' sv := by
  obtain ⟨fuel, hf⟩ := he
  exact hr.step fuel [] sv hf

theorem letE {env : Decls} {maxBytes : Nat} {a b : Spec.Term}
    (ha : Spec.Term.Closed a) (hb : Spec.Term.ClosedAt 1 b) :
    ReducesTo env maxBytes (.letE a b) (Spec.subst b a) :=
  ⟨⟨ha, hb⟩, hb.subst ha, fun fuel _ _ h => ⟨fuel + 1, h⟩⟩

theorem beta {env : Decls} {maxBytes : Nat} {b a : Spec.Term}
    (hb : Spec.Term.ClosedAt 1 b) (ha : Spec.Term.Closed a) :
    ReducesTo env maxBytes (.app (.lam b) a) (Spec.subst b a) :=
  ⟨⟨hb, ha⟩, hb.subst ha, fun fuel _ _ h => ⟨fuel + 2, h⟩⟩

theorem proj {env : Decls} {maxBytes : Nat} (s : Name) (idx : Nat) {e' e : Spec.Term}
    (he : ReducesTo env maxBytes e' e) :
    ReducesTo env maxBytes (.proj s idx e') (.proj s idx e) := by
  refine ⟨he.closed_lhs, he.closed_rhs, fun fuel args sv h => ?_⟩
  cases fuel with
  | zero => simp [Spec.eval] at h
  | succ f =>
    have hstep_f : Spec.step env maxBytes f (Spec.eval env maxBytes f) (.proj s idx e) args = some sv := h
    simp only [Spec.eval, Spec.step, Option.bind] at h
    cases hev : Spec.eval env maxBytes f e [] with
    | none => simp [hev] at h
    | some ve =>
      rw [hev] at h
      obtain ⟨f', hf'⟩ := he.step f [] ve hev
      have hf'_F : Spec.eval env maxBytes (max f f') e' [] = some ve :=
        ValRep.eval_mono (Nat.le_max_right f f') hf'
      have hproj_F := ValRep.step_mono_eval (c₂ := max f f') (ev₂ := Spec.eval env maxBytes (max f f'))
        (Nat.le_max_left f f')
        (fun _ _ _ => ValRep.eval_mono (Nat.le_max_left f f')) hstep_f
      have hev_F : Spec.eval env maxBytes (max f f') e [] = some ve :=
        ValRep.eval_mono (Nat.le_max_left f f') hev
      simp only [Spec.step, Option.bind, hev_F] at hproj_F
      exact ⟨max f f' + 1, by simp [Spec.eval, Spec.step, Option.bind, hf'_F, hproj_F]⟩

end ReducesTo

def FinSpec (env : Decls) (maxBytes : Nat) (n : Nat) (t : Spec.Term) : Prop :=
  Spec.Term.Closed t ∧
    ∃ tNat tPf, Spec.Term.Closed tNat ∧ Spec.Term.Closed tPf ∧
      EvalTo env maxBytes tNat (.nat n) ∧
      EvalTo env maxBytes t (.ctor ``Fin.mk [tNat, tPf])

def BvSpec (env : Decls) (maxBytes : Nat) (n : Nat) (t : Spec.Term) : Prop :=
  Spec.Term.Closed t ∧
    ∃ tFin, FinSpec env maxBytes n tFin ∧
      EvalTo env maxBytes t (.ctor ``BitVec.ofFin [tFin])

def UWordSpec (env : Decls) (maxBytes : Nat) (ctorName : Name) (n : Nat) (t : Spec.Term) : Prop :=
  Spec.Term.Closed t ∧
    ∃ tBv, BvSpec env maxBytes n tBv ∧
      EvalTo env maxBytes t (.ctor ctorName [tBv])

def WordSpec (env : Decls) (maxBytes : Nat) : WordKind → Nat → Spec.Term → Prop
  | .fin, n, t => FinSpec env maxBytes n t
  | .bitvec, n, t => BvSpec env maxBytes n t
  | .u8, n, t => UWordSpec env maxBytes ``UInt8.ofBitVec n t
  | .u16, n, t => UWordSpec env maxBytes ``UInt16.ofBitVec n t
  | .u32, n, t => UWordSpec env maxBytes ``UInt32.ofBitVec n t
  | .u64, n, t => UWordSpec env maxBytes ``UInt64.ofBitVec n t
  | .i8, n, t =>
    Spec.Term.Closed t ∧
      ∃ tU, UWordSpec env maxBytes ``UInt8.ofBitVec n tU ∧
        EvalTo env maxBytes t (.ctor ``Int8.ofUInt8 [tU])
  | .i16, n, t =>
    Spec.Term.Closed t ∧
      ∃ tU, UWordSpec env maxBytes ``UInt16.ofBitVec n tU ∧
        EvalTo env maxBytes t (.ctor ``Int16.ofUInt16 [tU])
  | .i32, n, t =>
    Spec.Term.Closed t ∧
      ∃ tU, UWordSpec env maxBytes ``UInt32.ofBitVec n tU ∧
        EvalTo env maxBytes t (.ctor ``Int32.ofUInt32 [tU])
  | .i64, n, t =>
    Spec.Term.Closed t ∧
      ∃ tU, UWordSpec env maxBytes ``UInt64.ofBitVec n tU ∧
        EvalTo env maxBytes t (.ctor ``Int64.ofUInt64 [tU])

theorem WordSpec.closed {env : Decls} {maxBytes : Nat} {k : WordKind} {n : Nat} {t : Spec.Term}
    (h : WordSpec env maxBytes k n t) : Spec.Term.Closed t := by
  cases k <;> exact h.1

theorem WordSpec.of_reducesTo {env : Decls} {maxBytes : Nat} {k : WordKind} {n : Nat}
    {t' t : Spec.Term} (hr : ReducesTo env maxBytes t' t) (h : WordSpec env maxBytes k n t) :
    WordSpec env maxBytes k n t' := by
  cases k
  · obtain ⟨_, tNat, tPf, hc1, hc2, he1, he2⟩ := h
    exact ⟨hr.closed_lhs, tNat, tPf, hc1, hc2, he1, hr.evalTo he2⟩
  all_goals
    obtain ⟨_, tSub, hSub, he⟩ := h
    exact ⟨hr.closed_lhs, tSub, hSub, hr.evalTo he⟩

def ListSpec (env : Decls) (maxBytes : Nat) : List Spec.Term → Spec.Term → Prop
  | [], t => Spec.Term.Closed t ∧ EvalTo env maxBytes t (.ctor ``List.nil [])
  | x :: xs, t =>
    Spec.Term.Closed t ∧ Spec.Term.Closed x ∧
      ∃ tTail, ListSpec env maxBytes xs tTail ∧
        EvalTo env maxBytes t (.ctor ``List.cons [x, tTail])

def CtorEvalTo (env : Decls) (maxBytes : Nat) (t : Spec.Term) (name : Name)
    (ts : List Spec.Term) : Prop :=
  EvalTo env maxBytes t (.ctor name ts) ∨
  (name = ``ByteArray.mk ∧
    ∃ b : ByteArray,
      ts = [.proj ``ByteArray 0 (.lit (.byteArrayVal b))] ∧
      EvalTo env maxBytes t (.bytes b) ∧
      ∀ (i : Nat) (hi : i < b.size),
        WordSpec env maxBytes .u8 (b[i]'hi).toNat
          (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b[i]'hi).toNat)))) ∨
  (name = ``String.ofByteArray ∧
    ∃ s : String,
      ts = [.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))] ∧
      EvalTo env maxBytes t (.str s))

theorem CtorEvalTo.of_reducesTo {env : Decls} {maxBytes : Nat} {t' t : Spec.Term}
    {name : Name} {ts : List Spec.Term}
    (hr : ReducesTo env maxBytes t' t) (h : CtorEvalTo env maxBytes t name ts) :
    CtorEvalTo env maxBytes t' name ts := by
  rcases h with he | ⟨hnm, b, hts, he, hbytes⟩ | ⟨hnm, s, hts, he⟩
  · exact .inl (hr.evalTo he)
  · exact .inr (.inl ⟨hnm, b, hts, hr.evalTo he, hbytes⟩)
  · exact .inr (.inr ⟨hnm, s, hts, hr.evalTo he⟩)

theorem CtorEvalTo.evalTo_of_ne {env : Decls} {maxBytes : Nat} {t : Spec.Term}
    {name : Name} {ts : List Spec.Term}
    (hB : name ≠ ``ByteArray.mk) (hS : name ≠ ``String.ofByteArray)
    (h : CtorEvalTo env maxBytes t name ts) :
    EvalTo env maxBytes t (.ctor name ts) := by
  rcases h with he | ⟨hnm, _⟩ | ⟨hnm, _⟩
  · exact he
  · exact False.elim (hB hnm)
  · exact False.elim (hS hnm)

theorem name_str_ne {p₁ p₂ : Name} {s₁ s₂ : String} (hs : s₁ ≠ s₂) :
    Name.str p₁ s₁ ≠ Name.str p₂ s₂ :=
  fun h => hs (Name.str.inj h).2

theorem ListSpec.closed {env : Decls} {maxBytes : Nat} {xs : List Spec.Term} {t : Spec.Term}
    (h : ListSpec env maxBytes xs t) : Spec.Term.Closed t := by
  cases xs <;> exact h.1

theorem ListSpec.elem_closed {env : Decls} {maxBytes : Nat} {xs : List Spec.Term} {t : Spec.Term}
    (h : ListSpec env maxBytes xs t) : ∀ x ∈ xs, Spec.Term.Closed x := by
  induction xs generalizing t with
  | nil => intro _ hx; contradiction
  | cons hd tl ih =>
    obtain ⟨_, hhd, tTail, htl, _⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hhd
    · exact ih htl x hmem

theorem ListSpec.of_reducesTo {env : Decls} {maxBytes : Nat} {xs : List Spec.Term}
    {t' t : Spec.Term} (hr : ReducesTo env maxBytes t' t) (h : ListSpec env maxBytes xs t) :
    ListSpec env maxBytes xs t' := by
  cases xs with
  | nil => exact ⟨hr.closed_lhs, hr.evalTo h.2⟩
  | cons hd tl =>
    obtain ⟨_, hhd, tTail, htl, he⟩ := h
    exact ⟨hr.closed_lhs, hhd, tTail, htl, hr.evalTo he⟩

/-! ## Thunk worlds and step-indexed `ValRep` / `HeapOk` -/

def WorldExt (W₁ W₂ : Array Spec.Term) : Prop :=
  W₁.size ≤ W₂.size ∧ ∀ i, i < W₁.size → W₂[i]? = W₁[i]?

namespace WorldExt

theorem refl (W : Array Spec.Term) : WorldExt W W :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem trans {W₁ W₂ W₃ : Array Spec.Term} (h₁₂ : WorldExt W₁ W₂) (h₂₃ : WorldExt W₂ W₃) :
    WorldExt W₁ W₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun i hi => by
    rw [h₂₃.2 i (Nat.lt_of_lt_of_le hi h₁₂.1), h₁₂.2 i hi]⟩

theorem push (W : Array Spec.Term) (t : Spec.Term) : WorldExt W (W.push t) := by
  refine ⟨by simp, fun i hi => ?_⟩
  have hne : i ≠ W.size := by omega
  simp [Array.getElem?_push, hne]

theorem getElem? {W₁ W₂ : Array Spec.Term} (hw : WorldExt W₁ W₂) {addr : Nat} {t : Spec.Term}
    (h : W₁[addr]? = some t) : W₂[addr]? = some t := by
  have hlt : addr < W₁.size := by
    by_cases hlt : addr < W₁.size
    · exact hlt
    · simp [Array.getElem?_eq_none (by omega : W₁.size ≤ addr)] at h
  rw [hw.2 addr hlt, h]

end WorldExt

theorem lex3_1 {a₁ b₁ c₁ a₂ b₂ c₂ : Nat} (ha : a₁ < a₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a₁, b₁, c₁) (a₂, b₂, c₂) :=
  Prod.Lex.left _ _ ha

theorem lex3_2 {a b₁ c₁ b₂ c₂ : Nat} (hb : b₁ < b₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b₁, c₁) (a, b₂, c₂) :=
  Prod.Lex.right _ (Prod.Lex.left _ _ hb)

theorem lex3_3 {a b c₁ c₂ : Nat} (hc : c₁ < c₂) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (a, b, c₁) (a, b, c₂) :=
  Prod.Lex.right _ (Prod.Lex.right _ hc)

macro "valrep_decreasing" : tactic =>
  `(tactic| all_goals (
    simp_wf
    try simp only [Value.size] at *
    first
      | (apply lex3_1; omega)
      | (apply lex3_2; omega)
      | (apply lex3_3; omega)))

mutual

def ValRep (cfg : Run.Config) (k : Nat) (W : Array Spec.Term) (v : Value) (t : Spec.Term) : Prop :=
  match v with
  | .erased | .stuck _ => Spec.Term.Closed t
  | .thunk addr =>
    ∃ t₀, W[addr]? = some t₀ ∧ ReducesTo cfg.env cfg.maxBytes t t₀
  | .nat n =>
    Spec.Term.Closed t ∧ EvalTo cfg.env cfg.maxBytes t (.nat n)
  | .int (.ofNat n) =>
    Spec.Term.Closed t ∧
      ∃ t₀, Spec.Term.Closed t₀ ∧
        EvalTo cfg.env cfg.maxBytes t₀ (.nat n) ∧
        EvalTo cfg.env cfg.maxBytes t (.ctor ``Int.ofNat [t₀])
  | .int (.negSucc n) =>
    Spec.Term.Closed t ∧
      ∃ t₀, Spec.Term.Closed t₀ ∧
        EvalTo cfg.env cfg.maxBytes t₀ (.nat n) ∧
        EvalTo cfg.env cfg.maxBytes t (.ctor ``Int.negSucc [t₀])
  | .word kind n =>
    WordSpec cfg.env cfg.maxBytes kind n t
  | .quot inner =>
    Spec.Term.Closed t ∧
      ∃ tInner, EvalTo cfg.env cfg.maxBytes t (.quot tInner) ∧
        ValRep cfg k W inner tInner
  | .type head args =>
    Spec.Term.Closed t ∧
      ∃ ts, EvalTo cfg.env cfg.maxBytes t (.type head ts) ∧
        ts.length = args.size ∧
        ∀ (i : Nat) (hi : i < args.size) (hti : i < ts.length),
          have _ : args[i].size < (Value.type head args).size := Value.array_elem_size_lt hi
          ValRep cfg k W args[i] ts[i]
  | .ctor name tag fields =>
    Spec.Term.Closed t ∧
      ∃ ts, CtorEvalTo cfg.env cfg.maxBytes t name ts ∧
        ts.length = fields.size ∧
        ∀ (i : Nat) (hi : i < fields.size) (hti : i < ts.length),
          have _ : fields[i].size < (Value.ctor name tag fields).size := Value.array_elem_size_lt hi
          ValRep cfg k W fields[i] ts[i]
  | .array isVec xs =>
    Spec.Term.Closed t ∧ xs.WF ∧
      ∃ tList elemTerms,
        (if isVec then
          ∃ tArr tPf, Spec.Term.Closed tArr ∧ Spec.Term.Closed tPf ∧
            EvalTo cfg.env cfg.maxBytes t (.ctor ``Vector.mk [tArr, tPf]) ∧
            EvalTo cfg.env cfg.maxBytes tArr (.ctor ``Array.mk [tList])
        else
          EvalTo cfg.env cfg.maxBytes t (.ctor ``Array.mk [tList])) ∧
        ListSpec cfg.env cfg.maxBytes elemTerms tList ∧
        elemTerms.length = xs.toList.length ∧
        ∀ (i : Nat) (hi : i < xs.toList.length) (hti : i < elemTerms.length),
          have _ : xs.toList[i].size < (Value.array isVec xs).size := Value.parray_elem_size_lt hi
          ValRep cfg k W xs.toList[i] elemTerms[i]
  | .fn arity code fenv =>
    Spec.Term.Closed t ∧ 0 < arity ∧
      ∀ (j : Nat) (hj : j < k) (W' : Array Spec.Term), WorldExt W W' →
      ∀ (argVals : Array Value) (argTerms : List Spec.Term),
        argVals.size = arity → argTerms.length = arity →
        (∀ (i : Nat) (hvi : i < argVals.size) (hti : i < argTerms.length),
          ValRep cfg j W' argVals[i] argTerms[i]) →
        ∀ (depth : Nat) (s : State) (hs : s.steps ≤ j) (r : Run.StepResult s.steps),
          HeapOk cfg j W' s.heap →
          Run.eval cfg depth code (fenv ++ argVals) s = some r →
          have _ : r.state.steps < k := Nat.lt_of_le_of_lt (Nat.le_trans r.le hs) hj
          ∃ W'', WorldExt W' W'' ∧
            HeapOk cfg r.state.steps W'' r.state.heap ∧
            ValRep cfg r.state.steps W'' r.val (Spec.Term.appList t argTerms)
termination_by (k, 0, v.size)
decreasing_by valrep_decreasing

def HeapOk (cfg : Run.Config) (k : Nat) (W : Array Spec.Term) (heap : Array ThunkCell) : Prop :=
  heap.size = W.size ∧
  (∀ (i : Nat) (hi : i < W.size), Spec.Term.Closed W[i]) ∧
  ∀ (addr : Nat) (ha : addr < heap.size) (hwa : addr < W.size),
    match heap[addr] with
    | .blackhole => True
    | .val w => ValRep cfg k W w W[addr]
    | .uneval code fenv =>
      ∀ (j : Nat) (hj : j < k) (W' : Array Spec.Term), WorldExt W W' →
      ∀ (depth : Nat) (s : State) (hs : s.steps ≤ j) (r : Run.StepResult s.steps),
        HeapOk cfg j W' s.heap →
        Run.eval cfg depth code fenv s = some r →
        have _ : r.state.steps < k := Nat.lt_of_le_of_lt (Nat.le_trans r.le hs) hj
        ∃ W'', WorldExt W' W'' ∧
          HeapOk cfg r.state.steps W'' r.state.heap ∧
          ValRep cfg r.state.steps W'' r.val W[addr]
termination_by (k, 1, 0)
decreasing_by valrep_decreasing

end

def EnvRep (cfg : Run.Config) (k : Nat) (W : Array Spec.Term)
    (valEnv : Array Value) (termEnv : List Spec.Term) : Prop :=
  valEnv.size = termEnv.length ∧
  ∀ (i : Nat) (hv : i < valEnv.size) (ht : i < termEnv.length),
    ValRep cfg k W valEnv[i] termEnv[i]

namespace ValRep

theorem closed {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} {v : Value} {t : Spec.Term}
    (hv : ValRep cfg k W v t) : Spec.Term.Closed t := by
  cases v with
  | erased | stuck _ => unfold ValRep at hv; exact hv
  | thunk _ => unfold ValRep at hv; obtain ⟨_, _, hr⟩ := hv; exact hr.closed_lhs
  | nat _ => unfold ValRep at hv; exact hv.1
  | int i => cases i <;> (unfold ValRep at hv; exact hv.1)
  | word _ _ => unfold ValRep at hv; exact hv.closed
  | quot _ | type _ _ | ctor _ _ _ | array _ _ | fn _ _ _ =>
    unfold ValRep at hv; exact hv.1

theorem of_erased {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} {t : Spec.Term}
    (ht : Spec.Term.Closed t) : ValRep cfg k W .erased t := by
  unfold ValRep; exact ht

theorem of_stuck {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} {r : Name} {t : Spec.Term}
    (ht : Spec.Term.Closed t) : ValRep cfg k W (.stuck r) t := by
  unfold ValRep; exact ht

theorem of_nat {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} {n : Nat} {t : Spec.Term}
    (ht : Spec.Term.Closed t) (he : EvalTo cfg.env cfg.maxBytes t (.nat n)) :
    ValRep cfg k W (.nat n) t := by
  unfold ValRep; exact ⟨ht, he⟩

theorem mono_steps {cfg : Run.Config} {k₁ k₂ : Nat} {W : Array Spec.Term}
    (hle : k₁ ≤ k₂) : ∀ {v : Value} {t : Spec.Term}, ValRep cfg k₂ W v t → ValRep cfg k₁ W v t
  | .erased, _, hv | .stuck _, _, hv | .thunk _, _, hv | .nat _, _, hv | .word _ _, _, hv => by
    unfold ValRep at hv ⊢; exact hv
  | .int i, _, hv => by
    cases i <;> (unfold ValRep at hv ⊢; exact hv)
  | .quot inner, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, tInner, he, hInner⟩ := hv
    exact ⟨hc, tInner, he, mono_steps hle hInner⟩
  | .type head args, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, ts, he, hlen, hargs⟩ := hv
    refine ⟨hc, ts, he, hlen, fun i hi hti => ?_⟩
    have _ : args[i].size < (Value.type head args).size := Value.array_elem_size_lt hi
    exact mono_steps hle (hargs i hi hti)
  | .ctor name tag fields, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, ts, he, hlen, hfs⟩ := hv
    refine ⟨hc, ts, he, hlen, fun i hi hti => ?_⟩
    have _ : fields[i].size < (Value.ctor name tag fields).size := Value.array_elem_size_lt hi
    exact mono_steps hle (hfs i hi hti)
  | .array isVec xs, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, hwf, tList, elemTerms, harr, hls, hlen, hels⟩ := hv
    refine ⟨hc, hwf, tList, elemTerms, harr, hls, hlen, fun i hi hti => ?_⟩
    have _ : xs.toList[i].size < (Value.array isVec xs).size := Value.parray_elem_size_lt hi
    exact mono_steps hle (hels i hi hti)
  | .fn arity code fenv, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, har, hfn⟩ := hv
    exact ⟨hc, har, fun j hj => hfn j (Nat.lt_of_lt_of_le hj hle)⟩
termination_by v => v.size
decreasing_by all_goals (simp_wf; simp only [Value.size] at *; omega)

theorem heapOk_mono_steps {cfg : Run.Config} {k₁ k₂ : Nat} {W : Array Spec.Term}
    {heap : Array ThunkCell} (hle : k₁ ≤ k₂) (hh : HeapOk cfg k₂ W heap) :
    HeapOk cfg k₁ W heap := by
  unfold HeapOk at hh ⊢
  obtain ⟨hsz, hwc, hcells⟩ := hh
  refine ⟨hsz, hwc, fun addr ha hwa => ?_⟩
  have hcell := hcells addr ha hwa
  cases h : heap[addr] with
  | uneval _ _ =>
    rw [h] at hcell
    dsimp only at hcell ⊢
    intro j hj
    exact hcell j (Nat.lt_of_lt_of_le hj hle)
  | blackhole => trivial
  | val _ =>
    rw [h] at hcell
    dsimp only at hcell ⊢
    exact mono_steps hle hcell

theorem mono_world {cfg : Run.Config} {k : Nat} {W₁ W₂ : Array Spec.Term}
    (hw : WorldExt W₁ W₂) : ∀ {v : Value} {t : Spec.Term}, ValRep cfg k W₁ v t → ValRep cfg k W₂ v t
  | .erased, _, hv | .stuck _, _, hv | .nat _, _, hv | .word _ _, _, hv => by
    unfold ValRep at hv ⊢; exact hv
  | .int i, _, hv => by
    cases i <;> (unfold ValRep at hv ⊢; exact hv)
  | .thunk addr, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨t₀, hget, hr⟩ := hv
    exact ⟨t₀, hw.getElem? hget, hr⟩
  | .quot inner, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, tInner, he, hInner⟩ := hv
    exact ⟨hc, tInner, he, mono_world hw hInner⟩
  | .type head args, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, ts, he, hlen, hargs⟩ := hv
    refine ⟨hc, ts, he, hlen, fun i hi hti => ?_⟩
    have _ : args[i].size < (Value.type head args).size := Value.array_elem_size_lt hi
    exact mono_world hw (hargs i hi hti)
  | .ctor name tag fields, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, ts, he, hlen, hfs⟩ := hv
    refine ⟨hc, ts, he, hlen, fun i hi hti => ?_⟩
    have _ : fields[i].size < (Value.ctor name tag fields).size := Value.array_elem_size_lt hi
    exact mono_world hw (hfs i hi hti)
  | .array isVec xs, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, hwf, tList, elemTerms, harr, hls, hlen, hels⟩ := hv
    refine ⟨hc, hwf, tList, elemTerms, harr, hls, hlen, fun i hi hti => ?_⟩
    have _ : xs.toList[i].size < (Value.array isVec xs).size := Value.parray_elem_size_lt hi
    exact mono_world hw (hels i hi hti)
  | .fn arity code fenv, _, hv => by
    unfold ValRep at hv ⊢
    obtain ⟨hc, har, hfn⟩ := hv
    exact ⟨hc, har, fun j hj W' hw' => hfn j hj W' (hw.trans hw')⟩
termination_by v => v.size
decreasing_by all_goals (simp_wf; simp only [Value.size] at *; omega)

theorem of_reducesTo {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {v : Value} {t' t : Spec.Term} (hr : ReducesTo cfg.env cfg.maxBytes t' t)
    (hv : ValRep cfg k W v t) :
    ValRep cfg k W v t' := by
  cases v with
  | erased | stuck _ =>
    unfold ValRep; exact hr.closed_lhs
  | thunk addr =>
    unfold ValRep at hv ⊢
    obtain ⟨t₀, hget, hr₀⟩ := hv
    exact ⟨t₀, hget, hr.trans hr₀⟩
  | nat n =>
    unfold ValRep at hv ⊢
    exact ⟨hr.closed_lhs, hr.evalTo hv.2⟩
  | int i =>
    cases i with
    | ofNat n =>
      unfold ValRep at hv ⊢
      obtain ⟨_, t₀, hc₀, he₀, he⟩ := hv
      exact ⟨hr.closed_lhs, t₀, hc₀, he₀, hr.evalTo he⟩
    | negSucc n =>
      unfold ValRep at hv ⊢
      obtain ⟨_, t₀, hc₀, he₀, he⟩ := hv
      exact ⟨hr.closed_lhs, t₀, hc₀, he₀, hr.evalTo he⟩
  | word kind n =>
    unfold ValRep at hv ⊢
    exact hv.of_reducesTo hr
  | quot inner =>
    unfold ValRep at hv ⊢
    obtain ⟨_, tInner, he, hInner⟩ := hv
    exact ⟨hr.closed_lhs, tInner, hr.evalTo he, hInner⟩
  | type head args =>
    unfold ValRep at hv ⊢
    obtain ⟨_, ts, he, hlen, hargs⟩ := hv
    exact ⟨hr.closed_lhs, ts, hr.evalTo he, hlen, hargs⟩
  | ctor name tag fields =>
    unfold ValRep at hv ⊢
    obtain ⟨_, ts, he, hlen, hfs⟩ := hv
    exact ⟨hr.closed_lhs, ts, he.of_reducesTo hr, hlen, hfs⟩
  | array isVec xs =>
    unfold ValRep at hv ⊢
    obtain ⟨_, hwf, tList, elemTerms, harr, hls, hlen, hels⟩ := hv
    refine ⟨hr.closed_lhs, hwf, tList, elemTerms, ?_, hls, hlen, hels⟩
    cases isVec with
    | false => exact hr.evalTo harr
    | true =>
      obtain ⟨tArr, tPf, hcA, hcP, heV, heA⟩ := harr
      exact ⟨tArr, tPf, hcA, hcP, hr.evalTo heV, heA⟩
  | fn arity code fenv =>
    unfold ValRep at hv ⊢
    obtain ⟨_, har, hfn⟩ := hv
    refine ⟨hr.closed_lhs, har, fun j hj W' hw' argVals argTerms hsz hlen hargs depth s hs r hh heval => ?_⟩
    have _ : r.state.steps < k := Nat.lt_of_le_of_lt (Nat.le_trans r.le hs) hj
    obtain ⟨W'', hw'', hh'', hres⟩ := hfn j hj W' hw' argVals argTerms hsz hlen hargs depth s hs r hh heval
    have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact (hargs i (by omega) hi).closed
    exact ⟨W'', hw'', hh'', of_reducesTo (hr.appList hclosedArgs) hres⟩
termination_by (k, 0, v.size)
decreasing_by valrep_decreasing

end ValRep

namespace EnvRep

theorem nil {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} :
    EnvRep cfg k W #[] [] :=
  ⟨rfl, fun _ hv _ => by simp at hv⟩

theorem closed_terms {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vs : Array Value} {ts : List Spec.Term} (h : EnvRep cfg k W vs ts) :
    ∀ x ∈ ts, Spec.Term.Closed x := by
  intro x hx
  have hlen := h.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (h.2 i (by omega) hi).closed

theorem mono_steps {cfg : Run.Config} {k₁ k₂ : Nat} {W : Array Spec.Term}
    {vs : Array Value} {ts : List Spec.Term} (hle : k₁ ≤ k₂) (h : EnvRep cfg k₂ W vs ts) :
    EnvRep cfg k₁ W vs ts :=
  ⟨h.1, fun i hv ht => ValRep.mono_steps hle (h.2 i hv ht)⟩

theorem mono_world {cfg : Run.Config} {k : Nat} {W₁ W₂ : Array Spec.Term}
    {vs : Array Value} {ts : List Spec.Term} (hw : WorldExt W₁ W₂) (h : EnvRep cfg k W₁ vs ts) :
    EnvRep cfg k W₂ vs ts :=
  ⟨h.1, fun i hv ht => ValRep.mono_world hw (h.2 i hv ht)⟩

theorem push {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vs : Array Value} {ts : List Spec.Term} {v : Value} {t : Spec.Term}
    (he : EnvRep cfg k W vs ts) (hv : ValRep cfg k W v t) :
    EnvRep cfg k W (vs.push v) (ts ++ [t]) := by
  have hlen := he.1
  refine ⟨by simp [hlen], fun i hvi hti => ?_⟩
  by_cases hlt : i < vs.size
  · have hlt' : i < ts.length := by omega
    rw [Array.getElem_push_lt hlt, List.getElem_append_left hlt']
    exact he.2 i hlt hlt'
  · have heq : i = vs.size := by simp at hvi; omega
    subst heq
    rw [Array.getElem_push_eq]
    simpa [hlen] using hv

theorem append {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vs₁ vs₂ : Array Value} {ts₁ ts₂ : List Spec.Term}
    (h₁ : EnvRep cfg k W vs₁ ts₁) (h₂ : EnvRep cfg k W vs₂ ts₂) :
    EnvRep cfg k W (vs₁ ++ vs₂) (ts₁ ++ ts₂) := by
  have hlen₁ := h₁.1
  have hlen₂ := h₂.1
  refine ⟨by simp [hlen₁, hlen₂], fun i hvi hti => ?_⟩
  by_cases hlt : i < vs₁.size
  · have hlt' : i < ts₁.length := by omega
    rw [Array.getElem_append_left hlt, List.getElem_append_left hlt']
    exact h₁.2 i hlt hlt'
  · have hge : vs₁.size ≤ i := by omega
    have hge' : ts₁.length ≤ i := by omega
    rw [Array.getElem_append_right hge, List.getElem_append_right hge']
    have hsz : i - ts₁.length = i - vs₁.size := by omega
    simp only [hsz]
    exact h₂.2 (i - vs₁.size) (by simp at hvi; omega) (by simp at hti; omega)

end EnvRep

/-! ## Heap update lemmas and `force_sound` / `apply_sound` -/

namespace ValRep

theorem heapOk_empty (cfg : Run.Config) (k : Nat) :
    HeapOk cfg k #[] #[] := by
  unfold HeapOk
  exact ⟨rfl, fun _ h => by simp at h, fun _ h _ => by simp at h⟩

theorem heapOk_set_blackhole {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {heap : Array ThunkCell} (hh : HeapOk cfg k W heap) (addr : Nat) :
    HeapOk cfg k W (heap.setIfInBounds addr .blackhole) := by
  unfold HeapOk at hh ⊢
  obtain ⟨hsz, hwc, hcells⟩ := hh
  refine ⟨by simp [hsz], hwc, fun i hi hwi => ?_⟩
  have hi' : i < heap.size := by simpa using hi
  rw [Array.getElem_setIfInBounds]
  by_cases heq : addr = i
  · simp [heq]
  · simp only [heq, ite_false]
    exact hcells i hi' hwi

theorem heapOk_set_val {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {heap : Array ThunkCell} {addr : Nat} {v : Value} {t : Spec.Term}
    (hh : HeapOk cfg k W heap) (hwget : W[addr]? = some t) (hv : ValRep cfg k W v t) :
    HeapOk cfg k W (heap.setIfInBounds addr (.val v)) := by
  unfold HeapOk at hh ⊢
  obtain ⟨hsz, hwc, hcells⟩ := hh
  refine ⟨by simp [hsz], hwc, fun i hi hwi => ?_⟩
  have hi' : i < heap.size := by simpa using hi
  rw [Array.getElem_setIfInBounds]
  by_cases heq : addr = i
  · subst heq
    have ht : W[addr] = t := by
      rw [Array.getElem?_eq_getElem hwi] at hwget
      exact Option.some.inj hwget
    simp [ht, hv]
  · simp only [heq, ite_false]
    exact hcells i hi' hwi

theorem tick?_heap {s s₁ : State} {hlt : s₁.steps < s.steps}
    (h : Run.tick? s = some ⟨s₁, hlt⟩) : s₁.heap = s.heap := by
  rcases s with ⟨steps, heap⟩
  cases steps with
  | zero => simp [Run.tick?] at h
  | succ k =>
    simp only [Run.tick?, Option.some.injEq, Subtype.mk.injEq] at h
    rw [← h]

theorem force_sound {cfg : Run.Config} :
    ∀ {n : Nat} {depth : Nat} {W : Array Spec.Term} {v : Value} {t : Spec.Term}
      {s : State} {r : Run.StepResult s.steps},
      s.steps = n →
      ValRep cfg s.steps W v t →
      HeapOk cfg s.steps W s.heap →
      Run.force cfg depth v s = some r →
      ∃ W', WorldExt W W' ∧
        HeapOk cfg r.state.steps W' r.state.heap ∧
        ValRep cfg r.state.steps W' r.val t ∧
        ¬ (r.val matches .thunk _) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro depth W v t s r hsn hv hh hf
    cases v with
    | thunk addr =>
      unfold Run.force at hf
      unfold ValRep at hv
      obtain ⟨t₀, hwget, hr₀⟩ := hv
      have hh' := hh
      unfold HeapOk at hh'
      obtain ⟨hsz, hwc, hcells⟩ := hh'
      cases hcell_opt : s.heap[addr]? with
      | none => simp [hcell_opt] at hf
      | some cell =>
        have ha : addr < s.heap.size := by
          by_cases hlt : addr < s.heap.size
          · exact hlt
          · simp [Array.getElem?_eq_none (by omega : s.heap.size ≤ addr)] at hcell_opt
        have hwa : addr < W.size := by omega
        have hcell_eq : s.heap[addr] = cell := by
          rw [Array.getElem?_eq_getElem ha] at hcell_opt
          exact Option.some.inj hcell_opt
        have ht₀_eq : W[addr] = t₀ := by
          rw [Array.getElem?_eq_getElem hwa] at hwget
          exact Option.some.inj hwget
        have hcell_ok := hcells addr ha hwa
        rw [hcell_eq, ht₀_eq] at hcell_ok
        simp only [hcell_opt] at hf
        cases cell with
        | blackhole => simp at hf
        | val w =>
          dsimp only at hcell_ok
          cases hw_case : w with
          | thunk addr₂ =>
            rw [hw_case] at hf hcell_ok
            simp only at hf
            cases htick : Run.tick? s with
            | none => simp [htick] at hf
            | some s₁_sub =>
              rcases s₁_sub with ⟨s₁, hlt⟩
              simp only [htick] at hf
              cases hrec : Run.force cfg depth (.thunk addr₂) s₁ with
              | none => simp [hrec] at hf
              | some r₁ =>
                simp only [hrec, Option.some.injEq] at hf
                subst hf
                have hs₁_lt : s₁.steps < n := hsn ▸ hlt
                have hw_s₁ : ValRep cfg s₁.steps W (.thunk addr₂) t₀ :=
                  mono_steps (Nat.le_of_lt hlt) hcell_ok
                have hh_s₁ : HeapOk cfg s₁.steps W s₁.heap := by
                  rw [tick?_heap htick]
                  exact heapOk_mono_steps (Nat.le_of_lt hlt) hh
                obtain ⟨W', hw', hh', hv', hnt⟩ := ih s₁.steps hs₁_lt rfl hw_s₁ hh_s₁ hrec
                exact ⟨W', hw', hh', of_reducesTo hr₀ hv', hnt⟩
          | _ =>
            rw [hw_case] at hf hcell_ok
            simp only [Option.some.injEq] at hf
            subst hf
            refine ⟨W, WorldExt.refl W, hh, of_reducesTo hr₀ hcell_ok, ?_⟩
            cases hw_case <;> simp
        | uneval code fenv =>
          dsimp only at hcell_ok
          cases depth with
          | zero => simp at hf
          | succ depth' =>
            simp only at hf
            cases htick : Run.tick? s with
            | none => simp [htick] at hf
            | some s₁_sub =>
              rcases s₁_sub with ⟨s₁, hlt⟩
              simp only [htick] at hf
              let s₂ : State := { s₁ with heap := s₁.heap.setIfInBounds addr .blackhole }
              have hh_s₂ : HeapOk cfg s₁.steps W s₂.heap := by
                dsimp [s₂]
                rw [tick?_heap htick]
                exact heapOk_set_blackhole (heapOk_mono_steps (Nat.le_of_lt hlt) hh) addr
              cases hev : Run.eval cfg depth' code fenv s₂ with
              | none => simp [s₂, hev] at hf
              | some r₁ =>
                simp only [s₂, hev] at hf
                obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
                  hcell_ok s₁.steps hlt W (WorldExt.refl W) depth' s₂ (Nat.le_refl _) r₁ hh_s₂ hev
                cases hforce₂ : Run.force cfg depth' r₁.val r₁.state with
                | none => simp [hforce₂] at hf
                | some r₂ =>
                  simp only [hforce₂, Option.some.injEq] at hf
                  subst hf
                  have hr₁_lt : r₁.state.steps < n := hsn ▸ Nat.lt_of_le_of_lt r₁.le hlt
                  obtain ⟨W₂, hw₂, hh₂, hv₂, hnt₂⟩ := ih r₁.state.steps hr₁_lt rfl hv₁ hh₁ hforce₂
                  have hw₀₂ : WorldExt W W₂ := hw₁.trans hw₂
                  have hh₃ : HeapOk cfg r₂.state.steps W₂ (r₂.state.heap.setIfInBounds addr (.val r₂.val)) :=
                    heapOk_set_val hh₂ (hw₀₂.getElem? hwget) hv₂
                  exact ⟨W₂, hw₀₂, hh₃, of_reducesTo hr₀ hv₂, hnt₂⟩
    | _ =>
      unfold Run.force at hf
      simp only [Option.some.injEq] at hf
      subst hf
      exact ⟨W, WorldExt.refl W, hh, hv, by simp⟩

theorem apply_sound {cfg : Run.Config} :
    ∀ {n : Nat} {depth : Nat} {W : Array Spec.Term} {fn : Value} {tFn : Spec.Term}
      {args : Array Value} {argTerms : List Spec.Term}
      {s : State} {r : Run.StepResult s.steps},
      s.steps = n →
      ValRep cfg s.steps W fn tFn →
      EnvRep cfg s.steps W args argTerms →
      HeapOk cfg s.steps W s.heap →
      Run.apply cfg depth fn args s = some r →
      ∃ W', WorldExt W W' ∧
        HeapOk cfg r.state.steps W' r.state.heap ∧
        ValRep cfg r.state.steps W' r.val (Spec.Term.appList tFn argTerms) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro depth W fn tFn args argTerms s r hsn hfn hargs hh happ
    unfold Run.apply at happ
    cases hforce : Run.force cfg depth fn s with
    | none => simp [hforce] at happ
    | some rf =>
      simp only [hforce] at happ
      obtain ⟨W₁, hw₁, hh₁, hrf, _⟩ := force_sound hsn hfn hh hforce
      have hargs₁ : EnvRep cfg rf.state.steps W₁ args argTerms :=
        (hargs.mono_steps rf.le).mono_world hw₁
      by_cases hemp : args.isEmpty = true
      · simp only [hemp, ite_true, Option.some.injEq] at happ
        subst happ
        have hnil : argTerms = [] := by
          cases argTerms with
          | nil => rfl
          | cons _ _ =>
            have h0 : args.size = 0 := by simpa using hemp
            have := hargs.1; simp [h0] at this
        subst hnil
        exact ⟨W₁, hw₁, hh₁, hrf⟩
      · simp only [hemp, Bool.false_eq_true, ite_false] at happ
        have hclosedGoal : Spec.Term.Closed (Spec.Term.appList tFn argTerms) :=
          Spec.Term.Closed.appList hfn.closed hargs.closed_terms
        cases hv : rf.val with
        | fn arity code fenv =>
          rw [hv] at happ hrf
          unfold ValRep at hrf
          obtain ⟨hcf, har, hclos⟩ := hrf
          have har_ne : (arity == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [har_ne, Bool.false_eq_true, ite_false] at happ
          by_cases hlt_ar : args.size < arity
          · simp only [hlt_ar, ite_true, Option.some.injEq] at happ
            subst happ
            refine ⟨W₁, hw₁, hh₁, ?_⟩
            unfold ValRep
            refine ⟨hclosedGoal, by omega,
              fun j hj W' hw' remVals remTerms hrsz hrlen hrem depth₂ s₂ hs₂ r₂ hh₂ hev₂ => ?_⟩
            have _ : r₂.state.steps < rf.state.steps := Nat.lt_of_le_of_lt (Nat.le_trans r₂.le hs₂) hj
            have hargs_j : EnvRep cfg j W' args argTerms :=
              (hargs₁.mono_steps (Nat.le_of_lt hj)).mono_world hw'
            have hcomb_sz : (args ++ remVals).size = arity := by simp; omega
            have hcomb_len : (argTerms ++ remTerms).length = arity := by
              have := hargs.1; simp; omega
            have hcomb_rep : ∀ (i : Nat) (hvi : i < (args ++ remVals).size)
                (hti : i < (argTerms ++ remTerms).length),
                ValRep cfg j W' (args ++ remVals)[i] (argTerms ++ remTerms)[i] := by
              intro i hvi hti
              by_cases hi1 : i < args.size
              · have hi1' : i < argTerms.length := by have := hargs.1; omega
                simp only [Array.getElem_append_left hi1, List.getElem_append_left hi1']
                exact hargs_j.2 i hi1 hi1'
              · have hge1 : args.size ≤ i := by omega
                have hge1' : argTerms.length ≤ i := by have := hargs.1; omega
                simp only [Array.getElem_append_right hge1, List.getElem_append_right hge1']
                have hsub : i - argTerms.length = i - args.size := by have := hargs.1; omega
                simp only [hsub]
                exact hrem (i - args.size) (by simp at hvi; omega) (by simp at hti; omega)
            have happ_assoc : fenv ++ args ++ remVals = fenv ++ (args ++ remVals) := by
              cases fenv; cases args; cases remVals; simp
            rw [happ_assoc] at hev₂
            obtain ⟨W'', hw'', hh'', hres⟩ :=
              hclos j hj W' hw' (args ++ remVals) (argTerms ++ remTerms)
                hcomb_sz hcomb_len hcomb_rep depth₂ s₂ hs₂ r₂ hh₂ hev₂
            rw [Spec.Term.appList_append] at hres
            exact ⟨W'', hw'', hh'', hres⟩
          · simp only [hlt_ar, ite_false] at happ
            by_cases heq_ar : (args.size == arity) = true
            · simp only [heq_ar, ite_true] at happ
              have hsz_eq : args.size = arity := beq_iff_eq.mp heq_ar
              have hlen_eq : argTerms.length = arity := by have := hargs.1; omega
              cases htick : Run.tick? rf.state with
              | none => simp [htick] at happ
              | some s₁_sub =>
                rcases s₁_sub with ⟨s₁, hlt⟩
                simp only [htick] at happ
                cases hev : Run.eval cfg depth code (fenv ++ args) s₁ with
                | none => simp [hev] at happ
                | some r₁ =>
                  simp only [hev, Option.some.injEq] at happ
                  subst happ
                  have hargs_s₁ := hargs₁.mono_steps (Nat.le_of_lt hlt)
                  have hh_s₁ : HeapOk cfg s₁.steps W₁ s₁.heap := by
                    rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hh₁
                  obtain ⟨W₂, hw₂, hh₂, hv₂⟩ :=
                    hclos s₁.steps hlt W₁ (WorldExt.refl W₁) args argTerms hsz_eq hlen_eq
                      (fun i hvi hti => hargs_s₁.2 i hvi hti)
                      depth s₁ (Nat.le_refl _) r₁ hh_s₁ hev
                  exact ⟨W₂, hw₁.trans hw₂, hh₂, hv₂⟩
            · simp only [heq_ar, Bool.false_eq_true, ite_false] at happ
              have hgt_ar : arity < args.size := by
                have hne : args.size ≠ arity :=
                  beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heq_ar)
                omega
              cases depth with
              | zero => simp at happ
              | succ depth' =>
                simp only at happ
                cases htick : Run.tick? rf.state with
                | none => simp [htick] at happ
                | some s₁_sub =>
                  rcases s₁_sub with ⟨s₁, hlt⟩
                  simp only [htick] at happ
                  let headArgs := args.extract 0 arity
                  let tailArgs := args.extract arity args.size
                  let headTerms := argTerms.take arity
                  let tailTerms := argTerms.drop arity
                  have hhead_sz : headArgs.size = arity := by simp [headArgs]; omega
                  have hhead_len : headTerms.length = arity := by
                    have := hargs.1; simp [headTerms]; omega
                  have hargs_s₁ := hargs₁.mono_steps (Nat.le_of_lt hlt)
                  have hh_s₁ : HeapOk cfg s₁.steps W₁ s₁.heap := by
                    rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hh₁
                  have hhead_rep : ∀ (i : Nat) (hvi : i < headArgs.size) (hti : i < headTerms.length),
                      ValRep cfg s₁.steps W₁ headArgs[i] headTerms[i] := by
                    intro i hvi hti
                    have hi_a : i < args.size := by rw [hhead_sz] at hvi; omega
                    have hi_t : i < argTerms.length := by rw [← hargs.1]; exact hi_a
                    have ha_eq : headArgs[i]'hvi = args[i]'hi_a := by
                      simp [headArgs, Array.getElem_extract]
                    have ht_eq : headTerms[i]'hti = argTerms[i]'hi_t := List.getElem_take
                    rw [ha_eq, ht_eq]
                    exact hargs_s₁.2 i hi_a hi_t
                  cases hev : Run.eval cfg depth' code (fenv ++ headArgs) s₁ with
                  | none => simp [headArgs, hev] at happ
                  | some r₁ =>
                    simp only [headArgs, hev] at happ
                    obtain ⟨W₂, hw₂, hh₂, hv₁⟩ :=
                      hclos s₁.steps hlt W₁ (WorldExt.refl W₁) headArgs headTerms
                        hhead_sz hhead_len hhead_rep depth' s₁ (Nat.le_refl _) r₁ hh_s₁ hev
                    have htail_rep : EnvRep cfg r₁.state.steps W₂ tailArgs tailTerms := by
                      refine ⟨by have := hargs.1; simp [tailArgs, tailTerms]; omega, fun i hvi hti => ?_⟩
                      have hi_off : arity + i < args.size := by simp [tailArgs] at hvi; omega
                      have hi_to : arity + i < argTerms.length := by rw [← hargs.1]; exact hi_off
                      have ha_eq : tailArgs[i]'hvi = args[arity + i]'hi_off := by
                        simp [tailArgs, Array.getElem_extract]
                      have ht_eq : tailTerms[i]'hti = argTerms[arity + i]'hi_to := List.getElem_drop
                      rw [ha_eq, ht_eq]
                      exact ValRep.mono_world hw₂ (ValRep.mono_steps r₁.le (hargs_s₁.2 _ hi_off hi_to))
                    cases happ₂ : Run.apply cfg (depth' + 1) r₁.val tailArgs r₁.state with
                    | none => simp [tailArgs, happ₂] at happ
                    | some r₂ =>
                      simp only [tailArgs, happ₂, Option.some.injEq] at happ
                      subst happ
                      have hr₁_lt : r₁.state.steps < n :=
                        hsn ▸ Nat.lt_of_le_of_lt r₁.le (Nat.lt_of_lt_of_le hlt rf.le)
                      obtain ⟨W₃, hw₃, hh₃, hv₃⟩ :=
                        ih r₁.state.steps hr₁_lt rfl hv₁ htail_rep hh₂ happ₂
                      rw [← Spec.Term.appList_append, List.take_append_drop] at hv₃
                      exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, hv₃⟩
        | _ =>
          rw [hv] at happ
          simp only [Option.some.injEq] at happ
          subst happ
          exact ⟨W₁, hw₁, hh₁, of_stuck hclosedGoal⟩

/-! ## Standard `Init` facts and `sameData_sound` -/

macro "from_std_init" h:ident : tactic =>
  `(tactic| (
    have h' := $h
    unfold Compare.checkStdInit at h'
    simp only [Bool.and_eq_true] at h'
    repeat (first | exact h'.2 | exact h' | rcases h' with ⟨h', _⟩)))

theorem stdInit_ctor {env : Decls} {indName ctorName : Name}
    {numLevels numParams numFields dataCount : Nat}
    (h : Compare.hasStandardCtor env indName ctorName numLevels numParams numFields dataCount = true) :
    ∃ ind ci,
      env.find? indName = some (.inductInfo ind) ∧
      env.find? ctorName = some (.ctorInfo ci) ∧
      ci.levelParams.length = numLevels ∧
      ci.induct = indName ∧
      ci.numParams = numParams ∧
      ci.numFields = numFields ∧
      Spec.dataFields env ctorName numFields = dataCount := by
  unfold Compare.hasStandardCtor at h
  cases hi : env.find? indName with
  | none => simp [hi] at h
  | some iinfo =>
    cases iinfo <;> try (simp [hi] at h; done)
    case inductInfo ind =>
      cases hc : env.find? ctorName with
      | none => simp [hi, hc] at h
      | some cinfo =>
        cases cinfo <;> try (simp [hi, hc] at h; done)
        case ctorInfo ci =>
          simp only [hi, hc, Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨ind, ci, rfl, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem literalLayout_props {env : Decls} {indName ctorName : Name} {fields : Nat}
    (h : Spec.literalLayout env indName ctorName fields = true) :
    ∃ ind ci,
      env.find? indName = some (.inductInfo ind) ∧
      env.find? ctorName = some (.ctorInfo ci) ∧
      ind.hasEta = true ∧
      ci.induct = indName ∧
      ind.ctors = [ctorName] ∧
      ci.numParams = 0 ∧
      ci.numFields = fields ∧
      Spec.dataFields env ctorName fields = 1 := by
  unfold Spec.literalLayout at h
  dsimp only [Id.run] at h
  cases hi : env.find? indName with
  | none => simp [hi] at h
  | some iinfo =>
    cases iinfo <;> try (simp [hi] at h; done)
    case inductInfo ind =>
      cases cinfo : env.find? ctorName with
      | none => simp [hi, cinfo] at h
      | some ci0 =>
        cases ci0 <;> try (simp [hi, cinfo] at h; done)
        case ctorInfo ci =>
          simp only [hi, cinfo, pure, Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨ind, ci, rfl, rfl, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem step_ctor_sameData {env : Decls} {maxBytes : Nat}
    {indName ctorName : Name} {numLevels numParams numFields : Nat}
    (hCtor : Compare.hasStandardCtor env indName ctorName numLevels numParams numFields 1 = true)
    {xa xb subA subB : Spec.Term} {tailA tailB restA restB : List Spec.Term} {c : Nat}
    (hxa : EvalTo env maxBytes xa (.ctor ctorName (subA :: tailA)))
    (hxb : EvalTo env maxBytes xb (.ctor ctorName (subB :: tailB)))
    (hlenA : (subA :: tailA).length = numFields)
    (hlenB : (subB :: tailB).length = numFields)
    (hsub : ∃ f, Spec.sameData env (Spec.eval env maxBytes f) c (subA :: restA) (subB :: restB) = true) :
    ∃ f', Spec.sameData env (Spec.eval env maxBytes f') (c + 1) (xa :: restA) (xb :: restB) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hdf⟩ := stdInit_ctor hCtor
  obtain ⟨fa, hfa⟩ := hxa
  obtain ⟨fb, hfb⟩ := hxb
  obtain ⟨fs, hfs⟩ := hsub
  let F := max (max fa fb) fs
  refine ⟨F, ?_⟩
  have hfa' := eval_mono (Nat.le_trans (Nat.le_max_left fa fb) (Nat.le_max_left _ fs)) hfa
  have hfb' := eval_mono (Nat.le_trans (Nat.le_max_right fa fb) (Nat.le_max_left _ fs)) hfb
  have hfs' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ fs) (Nat.le_refl _) hfs
  have heq_len : ((subA :: tailA).length == (subB :: tailB).length) = true :=
    beq_iff_eq.mpr (hlenA.trans hlenB.symm)
  dsimp only [F, Spec.sameData]
  rw [hfa', hfb']
  dsimp only [Spec.compareHead]
  rw [beq_self_eq_true, heq_len]
  simpa [F, hlenA, hdf] using hfs'

theorem word_sameData_sound {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {kind : WordKind} {n : Nat} {ta tb : Spec.Term}
    (ha : WordSpec cfg.env cfg.maxBytes kind n ta)
    (hb : WordSpec cfg.env cfg.maxBytes kind n tb)
    {restA restB : List Spec.Term} {remChecks fuel₀ : Nat}
    (hrest : Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes fuel₀) remChecks restA restB = true) :
    ∃ fuel checks, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes fuel)
      checks (ta :: restA) (tb :: restB) = true := by
  have hFin : Compare.hasStandardCtor cfg.env ``Fin ``Fin.mk 0 1 2 1 = true := by from_std_init hStd
  have hBv : Compare.hasStandardCtor cfg.env ``BitVec ``BitVec.ofFin 0 1 1 1 = true := by from_std_init hStd
  have fin_case {xa xb : Spec.Term}
      (hxa : WordSpec cfg.env cfg.maxBytes .fin n xa)
      (hxb : WordSpec cfg.env cfg.maxBytes .fin n xb) :
      ∃ f, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes f) (remChecks + 2) (xa :: restA) (xb :: restB) = true := by
    obtain ⟨_, na, _, _, _, hna, hea⟩ := hxa
    obtain ⟨_, nb, _, _, _, hnb, heb⟩ := hxb
    apply step_ctor_sameData hFin hea heb rfl rfl
    obtain ⟨fna, hfna⟩ := hna
    obtain ⟨fnb, hfnb⟩ := hnb
    let F := max (max fna fnb) fuel₀
    refine ⟨F, ?_⟩
    have hfna' := eval_mono (Nat.le_trans (Nat.le_max_left fna fnb) (Nat.le_max_left _ fuel₀)) hfna
    have hfnb' := eval_mono (Nat.le_trans (Nat.le_max_right fna fnb) (Nat.le_max_left _ fuel₀)) hfnb
    have hrest' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ fuel₀) (Nat.le_refl _) hrest
    dsimp only [F, Spec.sameData]
    rw [hfna', hfnb']
    simpa [F, Spec.compareHead] using hrest'
  have bv_case {xa xb : Spec.Term}
      (hxa : WordSpec cfg.env cfg.maxBytes .bitvec n xa)
      (hxb : WordSpec cfg.env cfg.maxBytes .bitvec n xb) :
      ∃ f, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes f) (remChecks + 3) (xa :: restA) (xb :: restB) = true := by
    obtain ⟨_, fa, hfa, hea⟩ := hxa
    obtain ⟨_, fb, hfb, heb⟩ := hxb
    exact step_ctor_sameData hBv hea heb rfl rfl (fin_case hfa hfb)
  cases kind with
  | fin => obtain ⟨f, hf⟩ := fin_case ha hb; exact ⟨f, _, hf⟩
  | bitvec => obtain ⟨f, hf⟩ := bv_case ha hb; exact ⟨f, _, hf⟩
  | u8 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt8 ``UInt8.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ba, hba, hea⟩ := ha; obtain ⟨_, bb, hbb, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hU hea heb rfl rfl (bv_case hba hbb); exact ⟨f, _, hf⟩
  | u16 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt16 ``UInt16.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ba, hba, hea⟩ := ha; obtain ⟨_, bb, hbb, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hU hea heb rfl rfl (bv_case hba hbb); exact ⟨f, _, hf⟩
  | u32 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt32 ``UInt32.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ba, hba, hea⟩ := ha; obtain ⟨_, bb, hbb, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hU hea heb rfl rfl (bv_case hba hbb); exact ⟨f, _, hf⟩
  | u64 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt64 ``UInt64.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ba, hba, hea⟩ := ha; obtain ⟨_, bb, hbb, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hU hea heb rfl rfl (bv_case hba hbb); exact ⟨f, _, hf⟩
  | i8 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt8 ``UInt8.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    have hI : Compare.hasStandardCtor cfg.env ``Int8 ``Int8.ofUInt8 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ua, ⟨_, ba, hba, heua⟩, hea⟩ := ha; obtain ⟨_, ub, ⟨_, bb, hbb, heub⟩, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hI hea heb rfl rfl (step_ctor_sameData hU heua heub rfl rfl (bv_case hba hbb))
    exact ⟨f, _, hf⟩
  | i16 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt16 ``UInt16.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    have hI : Compare.hasStandardCtor cfg.env ``Int16 ``Int16.ofUInt16 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ua, ⟨_, ba, hba, heua⟩, hea⟩ := ha; obtain ⟨_, ub, ⟨_, bb, hbb, heub⟩, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hI hea heb rfl rfl (step_ctor_sameData hU heua heub rfl rfl (bv_case hba hbb))
    exact ⟨f, _, hf⟩
  | i32 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt32 ``UInt32.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    have hI : Compare.hasStandardCtor cfg.env ``Int32 ``Int32.ofUInt32 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ua, ⟨_, ba, hba, heua⟩, hea⟩ := ha; obtain ⟨_, ub, ⟨_, bb, hbb, heub⟩, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hI hea heb rfl rfl (step_ctor_sameData hU heua heub rfl rfl (bv_case hba hbb))
    exact ⟨f, _, hf⟩
  | i64 =>
    have hU : Compare.hasStandardCtor cfg.env ``UInt64 ``UInt64.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    have hI : Compare.hasStandardCtor cfg.env ``Int64 ``Int64.ofUInt64 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ua, ⟨_, ba, hba, heua⟩, hea⟩ := ha; obtain ⟨_, ub, ⟨_, bb, hbb, heub⟩, heb⟩ := hb
    obtain ⟨f, hf⟩ := step_ctor_sameData hI hea heb rfl rfl (step_ctor_sameData hU heua heub rfl rfl (bv_case hba hbb))
    exact ⟨f, _, hf⟩

theorem eval_type_arity {env : Decls} {maxBytes : Nat} :
    ∀ {fuel : Nat} {t : Spec.Term} {args : List Spec.Term} {h : Option Name} {xs : List Spec.Term},
      Spec.eval env maxBytes fuel t args = some (.type h xs) →
      match h with
      | none => xs.length = 2
      | some name => ∃ ind, env.find? name = some (.inductInfo ind) ∧ xs.length = ind.numParams + ind.numIndices := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [Spec.eval] at h
  | succ fuel ih =>
    intro t args hd xs h
    cases t with
    | app f x => exact ih h
    | lam b =>
      cases args with
      | nil => simp [Spec.eval, Spec.step] at h
      | cons a as => exact ih h
    | letE a b => exact ih h
    | pi dep a b =>
      simp only [Spec.eval, Spec.step] at h
      split at h
      · simp at h
      · cases h; rfl
    | lit l =>
      cases l <;> (simp only [Spec.eval, Spec.step] at h; split at h <;> simp at h)
    | byteList b i =>
      simp only [Spec.eval, Spec.step] at h
      split at h
      · simp at h
      · split at h <;> simp at h
    | var _ | stuck => simp [Spec.eval, Spec.step] at h
    | proj s i e =>
      dsimp only [Spec.eval, Spec.step, Option.bind] at h
      cases he : Spec.eval env maxBytes fuel e [] with
      | none => simp [he] at h
      | some ve =>
        rw [he] at h
        cases ve with
        | str _ | bytes _ =>
          simp only [Spec.project] at h
          split at h <;> simp at h
        | ctor c fs =>
          unfold Spec.project at h
          cases hc : env.find? c with
          | none => simp [hc] at h
          | some info =>
            cases info <;> try (simp [hc] at h; done)
            case ctorInfo ci =>
              simp only [hc] at h
              have ⟨_, hrest⟩ := bind_guard_eq_some h
              dsimp only [bind, Option.bind] at hrest
              cases hfi : fs[i]? with
              | none => simp [hfi] at hrest
              | some fld => rw [hfi] at hrest; exact ih hrest
        | _ => simp [Spec.project] at h
    | const n arity =>
      simp only [Spec.eval, Spec.step, Spec.constant] at h
      cases hp : Spec.primitive? env maxBytes fuel n arity with
      | some op =>
        simp only [hp] at h
        unfold Spec.primitive? at hp
        have not_type_numeral {k : Nat} {sv : Spec.Value} (hn : Spec.numeral maxBytes k = some sv) :
            sv ≠ .type hd xs := by
          unfold Spec.numeral at hn
          split at hn <;> intro heq <;> subst heq <;> simp at hn
        have not_type_binary {f : Nat → Nat → Option Spec.Value}
            (hf : ∀ a b sv, f a b = some sv → sv ≠ .type hd xs)
            (hb : Spec.binary f (Spec.eval env maxBytes fuel) args = some (.type hd xs)) : False := by
          cases args with
          | nil => simp [Spec.binary] at hb
          | cons x r1 =>
            cases r1 with
            | nil => simp [Spec.binary] at hb
            | cons y r2 =>
              cases r2 with
              | cons _ _ => simp [Spec.binary] at hb
              | nil =>
                dsimp only [Spec.binary, bind, Option.bind] at hb
                cases hx : Spec.eval env maxBytes fuel x [] with
                | none => simp [hx] at hb
                | some va =>
                  rw [hx] at hb
                  cases va <;> try (simp at hb; done)
                  case nat a =>
                    dsimp only at hb
                    cases hy : Spec.eval env maxBytes fuel y [] with
                    | none => simp [hy] at hb
                    | some vb =>
                      rw [hy] at hb
                      cases vb <;> try (simp at hb; done)
                      case nat b => exact hf a b _ hb rfl
        split at hp
        · cases hp; dsimp only at h; split at h <;> simp at h
        · cases hp
          match args with
          | [x] =>
            dsimp only [bind, Option.bind] at h
            cases hx : Spec.eval env maxBytes fuel x [] with
            | none => simp [hx] at h
            | some vx =>
              rw [hx] at h
              cases vx <;> try (simp at h; done)
              case nat a => exact False.elim (not_type_numeral h rfl)
          | [] | _ :: _ :: _ => simp at h
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ hs => by simp [Spec.bool] at hs; subst hs; simp) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ hs => by simp [Spec.bool] at hs; subst hs; simp) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ hs => by split at hs <;> first | simp at hs | exact not_type_numeral hs) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ hs => by split at hs <;> first | simp at hs | exact not_type_numeral hs) h)
        · cases hp; exact False.elim (not_type_binary (fun _ _ _ => not_type_numeral) h)
        · split at hp
          · cases hp
            match args with
            | _ :: _ :: _ :: refl :: _ :: _ :: extra =>
              unfold Spec.eqRec at h
              have ⟨_, hev⟩ := bind_guard_eq_some h
              exact ih hev
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
              simp [Spec.eqRec] at h
          · contradiction
        · cases hp
          match args with
          | [x] =>
            dsimp only [bind, Option.bind] at h
            cases hx : Spec.eval env maxBytes fuel x [] with
            | none => simp [hx] at h
            | some vx =>
              rw [hx] at h
              dsimp only at h
              cases vx
              case bytes b => exact False.elim (not_type_numeral h rfl)
              all_goals
                unfold Spec.unfoldBytes at h
                cases hfn : env.find? ``ByteArray.size with
                | none => rw [hfn] at h; nomatch h
                | some info =>
                  rw [hfn] at h
                  cases info <;> dsimp only at h <;> try contradiction
                  case defnInfo d =>
                    exact ih (bind_guard_eq_some h).2
          | [] | _ :: _ :: _ => simp at h
        · cases hp
          match args with
          | [x, idx] =>
            dsimp only [bind, Option.bind] at h
            cases hx : Spec.eval env maxBytes fuel x [] with
            | none => simp [hx] at h
            | some vx =>
              rw [hx] at h
              dsimp only at h
              cases vx
              case bytes b =>
                dsimp only at h
                cases hi : Spec.eval env maxBytes fuel idx [] with
                | none => rw [hi] at h; nomatch h
                | some vi =>
                  rw [hi] at h
                  dsimp only at h
                  cases vi <;> dsimp only at h <;> try contradiction
                  case nat j => exact False.elim (not_type_numeral h rfl)
              all_goals
                unfold Spec.unfoldBytes at h
                cases hfn : env.find? ``ByteArray.getAsNat! with
                | none => rw [hfn] at h; nomatch h
                | some info =>
                  rw [hfn] at h
                  cases info <;> dsimp only at h <;> try contradiction
                  case defnInfo d =>
                    exact ih (bind_guard_eq_some h).2
          | [] | [_] | _ :: _ :: _ :: _ => simp at h
        · contradiction
      | none =>
        simp only [hp] at h
        cases hf : env.find? n with
        | none => simp [hf, bind, Option.bind] at h
        | some info =>
          simp only [hf, bind, Option.bind] at h
          have ⟨_, hbody⟩ := bind_guard_eq_some h
          cases info with
          | defnInfo d =>
            have ⟨_, hev⟩ := bind_guard_eq_some hbody
            exact ih hev
          | thmInfo t =>
            dsimp only [bind, Option.bind] at hbody
            cases hs : Spec.proofConstructor? env t.type args.length <;> simp [hs, pure] at hbody
          | ctorInfo c =>
            by_cases hc_ok : (args.length == c.numParams + c.numFields) = true
            · simp [hc_ok, guard, pure] at hbody
            · simp [hc_ok, guard, failure, Alternative.failure] at hbody
          | inductInfo ind =>
            have ⟨hg, hret⟩ := bind_guard_eq_some hbody
            simp only [pure, Option.some.injEq, Spec.Value.type.injEq] at hret
            rcases hret with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hg
            exact ⟨ind, hf, hg.2⟩
          | recInfo r =>
            unfold Spec.recursor at hbody
            cases hm : args[r.getMajorIdx]? with
            | none => simp [hm, bind, Option.bind] at hbody
            | some major =>
              simp only [hm, bind, Option.bind] at hbody
              cases hi : env.find? r.getMajorInduct with
              | none => simp [hi] at hbody
              | some iinfo =>
                cases iinfo <;> try (simp [hi] at hbody; done)
                case inductInfo ind =>
                  simp only [hi] at hbody
                  cases hty : ind.type.getForallBody <;> try (simp [hty] at hbody; done)
                  case sort u =>
                    simp only [hty] at hbody
                    have ⟨_, hmaj_b⟩ := bind_guard_eq_some hbody
                    cases hmaj : Spec.eval env maxBytes fuel major [] with
                    | none => rw [hmaj] at hmaj_b; nomatch hmaj_b
                    | some vmaj =>
                      rw [hmaj] at hmaj_b
                      dsimp only at hmaj_b
                      cases hunp : Spec.unpack ind vmaj with
                      | none => rw [hunp] at hmaj_b; nomatch hmaj_b
                      | some cf =>
                        rcases cf with ⟨ctor, fields⟩
                        rw [hunp] at hmaj_b
                        dsimp only at hmaj_b
                        unfold Spec.branch at hmaj_b
                        cases hrule : r.rules.find? (·.ctor == ctor) with
                        | none => simp [hrule, bind, Option.bind] at hmaj_b
                        | some rule =>
                          simp only [hrule, bind, Option.bind] at hmaj_b
                          have ⟨_, hrhs⟩ := bind_guard_eq_some hmaj_b
                          exact ih hrhs
          | quotInfo q =>
            dsimp only at hbody
            cases hqk : q.kind <;> simp only [hqk] at hbody
            · simp at hbody
            · match args with
              | [_, _, _] => simp [pure] at hbody
              | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hbody
            · match args with
              | _ :: _ :: _ :: f :: _ :: major :: extra =>
                dsimp only [bind, Option.bind] at hbody
                cases hmaj : Spec.eval env maxBytes fuel major [] with
                | none => rw [hmaj] at hbody; nomatch hbody
                | some vmaj =>
                  rw [hmaj] at hbody
                  cases vmaj <;> first | exact ih hbody | nomatch hbody
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
                simp at hbody
            · simp at hbody
          | axiomInfo _ | opaqueInfo _ => simp at hbody

theorem compareHead_lengths_eq {env : Decls} {maxBytes fuel : Nat}
    {x y : Spec.Term} {a b : Spec.Value} {as bs : List Spec.Term}
    (ha : Spec.eval env maxBytes fuel x [] = some a)
    (hb : Spec.eval env maxBytes fuel y [] = some b)
    (hcmp : Spec.compareHead env a b = some (as, bs)) :
    as.length = bs.length := by
  cases a with
  | nat _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    split at hcmp <;> simp at hcmp; rcases hcmp with ⟨rfl, rfl⟩; rfl
  | str _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    · split at hcmp <;> simp at hcmp; rcases hcmp with ⟨rfl, rfl⟩; rfl
    · split at hcmp <;> simp at hcmp
      next hcond =>
        rcases hcmp with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have := hcond.1.1; simp [List.length_take]; omega
  | bytes _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    · split at hcmp <;> simp at hcmp; rcases hcmp with ⟨rfl, rfl⟩; rfl
    · split at hcmp <;> simp at hcmp
      next hcond =>
        rcases hcmp with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have := hcond.1.1; simp [List.length_take]; omega
  | quot _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    simp at hcmp; rcases hcmp with ⟨rfl, rfl⟩; rfl
  | type _ _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    split at hcmp <;> simp at hcmp
    next hnh =>
      rcases hcmp with ⟨rfl, rfl⟩
      have hhead : _ = _ := beq_iff_eq.mp hnh
      subst hhead
      have hta := eval_type_arity ha
      have htb := eval_type_arity hb
      split at hta
      · omega
      · obtain ⟨ind₁, hf₁, hl₁⟩ := hta
        obtain ⟨ind₂, hf₂, hl₂⟩ := htb
        rw [hf₁] at hf₂; cases hf₂; omega
  | ctor _ _ =>
    cases b <;> simp only [Spec.compareHead] at hcmp
    all_goals try contradiction
    · split at hcmp <;> simp at hcmp
      next hcond =>
        rcases hcmp with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have := hcond.1.1; simp [List.length_take]; omega
    · split at hcmp <;> simp at hcmp
      next hcond =>
        rcases hcmp with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have := hcond.1.1; simp [List.length_take]; omega
    · split at hcmp <;> simp at hcmp
      next hcond =>
        rcases hcmp with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        simp [List.length_take, hcond.2]

theorem sameData_append {env : Decls} {ev : Spec.Eval} {c₁ c₂ : Nat}
    {xs₁ ys₁ xs₂ ys₂ : List Spec.Term}
    (h₁ : Spec.sameData env ev c₁ xs₁ ys₁ = true)
    (h₂ : Spec.sameData env ev c₂ xs₂ ys₂ = true) :
    Spec.sameData env ev (c₁ + c₂) (xs₁ ++ xs₂) (ys₁ ++ ys₂) = true := by
  induction c₁ generalizing xs₁ ys₁ with
  | zero =>
    cases xs₁ <;> cases ys₁ <;> simp [Spec.sameData] at h₁
    simpa using h₂
  | succ c₁ ih =>
    cases xs₁ with
    | nil =>
      cases ys₁ <;> simp [Spec.sameData] at h₁
      simpa using sameData_mono_eval (fun _ _ _ h => h) (by omega : c₂ ≤ c₁ + 1 + c₂) h₂
    | cons x xs₁ =>
      cases ys₁ with
      | nil => simp [Spec.sameData] at h₁
      | cons y ys₁ =>
        simp only [Spec.sameData] at h₁
        cases hx : ev x [] with
        | none => simp [hx] at h₁
        | some a =>
          cases hy : ev y [] with
          | none => simp [hx, hy] at h₁
          | some b =>
            simp only [hx, hy] at h₁
            cases hcmp : Spec.compareHead env a b with
            | none => simp [hcmp] at h₁
            | some p =>
              simp only [hcmp] at h₁
              have hrec := ih h₁
              rw [List.append_assoc, List.append_assoc] at hrec
              have hadd : c₁ + 1 + c₂ = (c₁ + c₂) + 1 := by omega
              rw [hadd]
              simp [Spec.sameData, hx, hy, hcmp, hrec]

theorem sameData_split {env : Decls} {maxBytes fuel c : Nat}
    {xs₁ ys₁ xs₂ ys₂ : List Spec.Term} (hlen : xs₁.length = ys₁.length)
    (h : Spec.sameData env (Spec.eval env maxBytes fuel) c (xs₁ ++ xs₂) (ys₁ ++ ys₂) = true) :
    ∃ c₁ c₂, c₁ + c₂ = c ∧
      Spec.sameData env (Spec.eval env maxBytes fuel) c₁ xs₁ ys₁ = true ∧
      Spec.sameData env (Spec.eval env maxBytes fuel) c₂ xs₂ ys₂ = true := by
  induction c generalizing xs₁ ys₁ with
  | zero =>
    cases xs₁ with
    | nil =>
      cases ys₁ with
      | nil => exact ⟨0, 0, rfl, rfl, by simpa using h⟩
      | cons _ _ => simp at hlen
    | cons _ _ =>
      cases ys₁ <;> simp [Spec.sameData] at hlen h
  | succ c ih =>
    cases xs₁ with
    | nil =>
      cases ys₁ with
      | nil => exact ⟨0, c + 1, by omega, rfl, by simpa using h⟩
      | cons _ _ => simp at hlen
    | cons x xs₁ =>
      cases ys₁ with
      | nil => simp at hlen
      | cons y ys₁ =>
        simp only [List.cons_append, Spec.sameData] at h
        cases hx : Spec.eval env maxBytes fuel x [] with
        | none => simp [hx] at h
        | some a =>
          cases hy : Spec.eval env maxBytes fuel y [] with
          | none => simp [hx, hy] at h
          | some b =>
            simp only [hx, hy] at h
            cases hcmp : Spec.compareHead env a b with
            | none => simp [hcmp] at h
            | some p =>
              simp only [hcmp] at h
              rw [← List.append_assoc, ← List.append_assoc] at h
              have hp_len : p.1.length = p.2.length := compareHead_lengths_eq hx hy hcmp
              have hxy_len : xs₁.length = ys₁.length := by simpa using hlen
              have hlen' : (p.1 ++ xs₁).length = (p.2 ++ ys₁).length := by simp [hp_len, hxy_len]
              obtain ⟨c₁, c₂, hc_eq, h₁, h₂⟩ := ih hlen' h
              refine ⟨c₁ + 1, c₂, by omega, ?_, h₂⟩
              simp [Spec.sameData, hx, hy, hcmp, h₁]

theorem step_ctor_sameData_inv {env : Decls} {maxBytes fuel c : Nat}
    {indName ctorName : Name} {numLevels numParams numFields : Nat}
    (hCtor : Compare.hasStandardCtor env indName ctorName numLevels numParams numFields 1 = true)
    {xa xb subA subB : Spec.Term} {tailA tailB : List Spec.Term}
    (hxa : EvalTo env maxBytes xa (.ctor ctorName (subA :: tailA)))
    (hxb : EvalTo env maxBytes xb (.ctor ctorName (subB :: tailB)))
    (hlenA : (subA :: tailA).length = numFields)
    (hlenB : (subB :: tailB).length = numFields)
    (hsd : Spec.sameData env (Spec.eval env maxBytes fuel) c [xa] [xb] = true) :
    ∃ c', c = c' + 1 ∧
      Spec.sameData env (Spec.eval env maxBytes fuel) c' [subA] [subB] = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hdf⟩ := stdInit_ctor hCtor
  obtain ⟨fa, hfa⟩ := hxa
  obtain ⟨fb, hfb⟩ := hxb
  cases c with
  | zero => simp [Spec.sameData] at hsd
  | succ c' =>
    refine ⟨c', rfl, ?_⟩
    simp only [Spec.sameData] at hsd
    cases h1 : Spec.eval env maxBytes fuel xa [] with
    | none => simp [h1] at hsd
    | some va =>
      cases h2 : Spec.eval env maxBytes fuel xb [] with
      | none => simp [h1, h2] at hsd
      | some vb =>
        have hva : va = .ctor ctorName (subA :: tailA) := eval_det h1 hfa
        have hvb : vb = .ctor ctorName (subB :: tailB) := eval_det h2 hfb
        subst hva hvb
        have heq_len : ((subA :: tailA).length == (subB :: tailB).length) = true :=
          beq_iff_eq.mpr (hlenA.trans hlenB.symm)
        rw [h1, h2] at hsd
        dsimp only [Spec.compareHead] at hsd
        rw [beq_self_eq_true, heq_len] at hsd
        simpa [hlenA, hdf] using hsd

theorem u8_sameData_eq {env : Decls} {maxBytes fuel c n₁ n₂ : Nat} {t₁ t₂ : Spec.Term}
    (hStd : Compare.checkStdInit env = true)
    (h₁ : WordSpec env maxBytes .u8 n₁ t₁)
    (h₂ : WordSpec env maxBytes .u8 n₂ t₂)
    (hsd : Spec.sameData env (Spec.eval env maxBytes fuel) c [t₁] [t₂] = true) :
    n₁ = n₂ := by
  have hU8 : Compare.hasStandardCtor env ``UInt8 ``UInt8.ofBitVec 0 0 1 1 = true := by from_std_init hStd
  have hBv : Compare.hasStandardCtor env ``BitVec ``BitVec.ofFin 0 1 1 1 = true := by from_std_init hStd
  have hFin : Compare.hasStandardCtor env ``Fin ``Fin.mk 0 1 2 1 = true := by from_std_init hStd
  obtain ⟨_, bv₁, ⟨_, fin₁, ⟨_, nat₁, pf₁, _, _, hnat₁, heFin₁⟩, heBv₁⟩, heU₁⟩ := h₁
  obtain ⟨_, bv₂, ⟨_, fin₂, ⟨_, nat₂, pf₂, _, _, hnat₂, heFin₂⟩, heBv₂⟩, heU₂⟩ := h₂
  obtain ⟨c₁, _, hsd₁⟩ := step_ctor_sameData_inv hU8 heU₁ heU₂ rfl rfl hsd
  obtain ⟨c₂, _, hsd₂⟩ := step_ctor_sameData_inv hBv heBv₁ heBv₂ rfl rfl hsd₁
  obtain ⟨c₃, _, hsd₃⟩ := step_ctor_sameData_inv hFin heFin₁ heFin₂ rfl rfl hsd₂
  obtain ⟨fn₁, hfn₁⟩ := hnat₁
  obtain ⟨fn₂, hfn₂⟩ := hnat₂
  cases c₃ with
  | zero => simp [Spec.sameData] at hsd₃
  | succ c₄ =>
    simp only [Spec.sameData] at hsd₃
    cases he1 : Spec.eval env maxBytes fuel nat₁ [] with
    | none => simp [he1] at hsd₃
    | some va =>
      cases he2 : Spec.eval env maxBytes fuel nat₂ [] with
      | none => simp [he1, he2] at hsd₃
      | some vb =>
        have hva : va = .nat n₁ := eval_det he1 hfn₁
        have hvb : vb = .nat n₂ := eval_det he2 hfn₂
        subst hva hvb
        by_cases hn : n₁ = n₂
        · exact hn
        · have hne : (n₁ == n₂) = false := beq_eq_false_iff_ne.mpr hn
          simp [he1, he2, Spec.compareHead, hne] at hsd₃

theorem byteList_sameData_loop {env : Decls} {maxBytes fuel : Nat}
    (hStd : Compare.checkStdInit env = true)
    {b₁ b₂ : ByteArray}
    (hw₁ : ∀ (i : Nat) (hi : i < b₁.size),
      WordSpec env maxBytes .u8 (b₁[i]'hi).toNat
        (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₁[i]'hi).toNat))))
    (hw₂ : ∀ (i : Nat) (hi : i < b₂.size),
      WordSpec env maxBytes .u8 (b₂[i]'hi).toNat
        (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi).toNat)))) :
    ∀ {c : Nat} (i : Nat),
      Spec.sameData env (Spec.eval env maxBytes fuel) c [.byteList b₁ i] [.byteList b₂ i] = true →
      b₁.size - i = b₂.size - i ∧
        ∀ (j : Nat), i ≤ j → (hj₁ : j < b₁.size) → (hj₂ : j < b₂.size) →
          (b₁[j]'hj₁).toNat = (b₂[j]'hj₂).toNat := by
  have hCons : Compare.hasStandardCtor env ``List ``List.cons 1 1 2 2 = true := by from_std_init hStd
  obtain ⟨_, _, _, _, _, _, _, _, hdfCons⟩ := stdInit_ctor hCons
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro i hsd
    cases c with
    | zero => simp [Spec.sameData] at hsd
    | succ c' =>
      cases fuel with
      | zero => simp [Spec.sameData, Spec.eval] at hsd
      | succ f' =>
        by_cases hi₁ : i < b₁.size
        · have hev₁ : Spec.eval env maxBytes (f' + 1) (.byteList b₁ i) [] =
              some (.ctor ``List.cons
                [.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₁[i]'hi₁).toNat)),
                 .byteList b₁ (i + 1)]) := by
            simp [Spec.eval, Spec.step, hi₁]
          by_cases hi₂ : i < b₂.size
          · have hev₂ : Spec.eval env maxBytes (f' + 1) (.byteList b₂ i) [] =
                some (.ctor ``List.cons
                  [.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi₂).toNat)),
                   .byteList b₂ (i + 1)]) := by
              simp [Spec.eval, Spec.step, hi₂]
            dsimp only [Spec.sameData] at hsd
            rw [hev₁, hev₂] at hsd
            dsimp only [Spec.compareHead] at hsd
            rw [beq_self_eq_true] at hsd
            have hsd_split : Spec.sameData env (Spec.eval env maxBytes (f' + 1)) c'
                ([.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₁[i]'hi₁).toNat))] ++ [.byteList b₁ (i + 1)])
                ([.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi₂).toNat))] ++ [.byteList b₂ (i + 1)]) = true := by
              simpa [hdfCons] using hsd
            obtain ⟨c₁, c₂, hceq, hu_sd, htl_sd⟩ :=
              sameData_split (xs₁ := [.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₁[i]'hi₁).toNat))])
                (ys₁ := [.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi₂).toNat))]) rfl hsd_split
            have hi_eq : (b₁[i]'hi₁).toNat = (b₂[i]'hi₂).toNat :=
              u8_sameData_eq hStd (hw₁ i hi₁) (hw₂ i hi₂) hu_sd
            obtain ⟨hrem, hj_eq⟩ := ih c₂ (by omega) (i + 1) htl_sd
            refine ⟨by omega, fun j hij hj₁ hj₂ => ?_⟩
            by_cases hji : j = i
            · subst hji; exact hi_eq
            · exact hj_eq j (by omega) hj₁ hj₂
          · have hev₂ : Spec.eval env maxBytes (f' + 1) (.byteList b₂ i) [] =
                some (.ctor ``List.nil []) := by
              simp [Spec.eval, Spec.step, hi₂]
            have hne_cn : (``List.cons == ``List.nil) = false :=
              beq_eq_false_iff_ne.mpr (name_str_ne (by decide))
            dsimp only [Spec.sameData] at hsd
            rw [hev₁, hev₂] at hsd
            simp [Spec.compareHead, hne_cn] at hsd
        · have hev₁ : Spec.eval env maxBytes (f' + 1) (.byteList b₁ i) [] =
              some (.ctor ``List.nil []) := by
            simp [Spec.eval, Spec.step, hi₁]
          by_cases hi₂ : i < b₂.size
          · have hev₂ : Spec.eval env maxBytes (f' + 1) (.byteList b₂ i) [] =
                some (.ctor ``List.cons
                  [.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi₂).toNat)),
                   .byteList b₂ (i + 1)]) := by
              simp [Spec.eval, Spec.step, hi₂]
            have hne_nc : (``List.nil == ``List.cons) = false :=
              beq_eq_false_iff_ne.mpr (name_str_ne (by decide))
            dsimp only [Spec.sameData] at hsd
            rw [hev₁, hev₂] at hsd
            simp [Spec.compareHead, hne_nc] at hsd
          · exact ⟨by omega, fun j hij hj₁ _ => False.elim (by omega)⟩

theorem byteArray_proj_sameData_eq {env : Decls} {maxBytes fuel c : Nat}
    (hStd : Compare.checkStdInit env = true)
    {b₁ b₂ : ByteArray}
    (hw₁ : ∀ (i : Nat) (hi : i < b₁.size),
      WordSpec env maxBytes .u8 (b₁[i]'hi).toNat
        (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₁[i]'hi).toNat))))
    (hw₂ : ∀ (i : Nat) (hi : i < b₂.size),
      WordSpec env maxBytes .u8 (b₂[i]'hi).toNat
        (.app (.const ``UInt8.ofNat 0) (.lit (.natVal (b₂[i]'hi).toNat))))
    (hsd : Spec.sameData env (Spec.eval env maxBytes fuel) c
      [.proj ``ByteArray 0 (.lit (.byteArrayVal b₁))]
      [.proj ``ByteArray 0 (.lit (.byteArrayVal b₂))] = true) :
    b₁ = b₂ := by
  have hArr : Compare.hasStandardCtor env ``Array ``Array.mk 1 1 1 1 = true := by from_std_init hStd
  obtain ⟨_, _, _, _, _, _, _, _, hdfArr⟩ := stdInit_ctor hArr
  cases c with
  | zero => simp [Spec.sameData] at hsd
  | succ c' =>
    cases fuel with
    | zero => simp [Spec.sameData, Spec.eval] at hsd
    | succ f1 =>
      cases f1 with
      | zero => simp [Spec.sameData, Spec.eval, Spec.step] at hsd
      | succ f2 =>
        have hp1 : Spec.eval env maxBytes (f2 + 2) (.proj ``ByteArray 0 (.lit (.byteArrayVal b₁))) [] =
            some (.ctor ``Array.mk [.byteList b₁ 0]) := by
          simp [Spec.eval, Spec.step, Spec.project]
        have hp2 : Spec.eval env maxBytes (f2 + 2) (.proj ``ByteArray 0 (.lit (.byteArrayVal b₂))) [] =
            some (.ctor ``Array.mk [.byteList b₂ 0]) := by
          simp [Spec.eval, Spec.step, Spec.project]
        dsimp only [Spec.sameData] at hsd
        rw [hp1, hp2] at hsd
        dsimp only [Spec.compareHead] at hsd
        rw [beq_self_eq_true] at hsd
        have hsd' : Spec.sameData env (Spec.eval env maxBytes (f2 + 2)) c'
            [.byteList b₁ 0] [.byteList b₂ 0] = true := by
          simpa [hdfArr] using hsd
        obtain ⟨hsz, hj_eq⟩ := byteList_sameData_loop hStd hw₁ hw₂ 0 hsd'
        simp only [Nat.sub_zero] at hsz
        rcases b₁ with ⟨a₁⟩
        rcases b₂ with ⟨a₂⟩
        congr 1
        refine Array.ext hsz fun j hj₁ hj₂ => ?_
        have hnat : (a₁[j]'hj₁).toNat = (a₂[j]'hj₂).toNat := hj_eq j (Nat.zero_le j) hj₁ hj₂
        generalize a₁[j]'hj₁ = x₁ at hnat ⊢
        generalize a₂[j]'hj₂ = x₂ at hnat ⊢
        rcases x₁ with ⟨⟨v₁, _⟩⟩
        rcases x₂ with ⟨⟨v₂, _⟩⟩
        change v₁ = v₂ at hnat
        subst hnat
        rfl

theorem listSpec_sameData_sound {env : Decls} {maxBytes : Nat}
    (hCons : Compare.hasStandardCtor env ``List ``List.cons 1 1 2 2 = true)
    {elemsA elemsB : List Spec.Term} (hlen : elemsA.length = elemsB.length)
    {la lb : Spec.Term}
    (hla : ListSpec env maxBytes elemsA la)
    (hlb : ListSpec env maxBytes elemsB lb)
    {restA restB : List Spec.Term} {remChecks fuel₀ : Nat}
    (hrest : Spec.sameData env (Spec.eval env maxBytes fuel₀) remChecks
      (elemsA ++ restA) (elemsB ++ restB) = true) :
    ∃ fuel, Spec.sameData env (Spec.eval env maxBytes fuel)
      (remChecks + elemsA.length + 1) (la :: restA) (lb :: restB) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, hdfCons⟩ := stdInit_ctor hCons
  induction elemsA generalizing elemsB la lb restA restB remChecks fuel₀ with
  | nil =>
    cases elemsB with
    | cons _ _ => simp at hlen
    | nil =>
      obtain ⟨_, fa, hfa⟩ := hla
      obtain ⟨_, fb, hfb⟩ := hlb
      let F := max (max fa fb) fuel₀
      refine ⟨F, ?_⟩
      have hfa' := eval_mono (Nat.le_trans (Nat.le_max_left fa fb) (Nat.le_max_left _ fuel₀)) hfa
      have hfb' := eval_mono (Nat.le_trans (Nat.le_max_right fa fb) (Nat.le_max_left _ fuel₀)) hfb
      have hrest' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ fuel₀) (Nat.le_refl _) hrest
      have hdf0 : Spec.dataFields env ``List.nil 0 = 0 := rfl
      dsimp only [F, Spec.sameData]
      rw [hfa', hfb']
      simpa [F, Spec.compareHead, hdf0] using hrest'
  | cons a as ih =>
    cases elemsB with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨_, _, tlA, htla, fa, hfa⟩ := hla
      obtain ⟨_, _, tlB, htlb, fb, hfb⟩ := hlb
      have hsplit_in : Spec.sameData env (Spec.eval env maxBytes fuel₀) remChecks
          ([a] ++ (as ++ restA)) ([b] ++ (bs ++ restB)) = true := by simpa using hrest
      obtain ⟨c₁, c₂, hc_eq, ha_b, has_bs⟩ := sameData_split (xs₁ := [a]) (ys₁ := [b]) rfl hsplit_in
      obtain ⟨f_tl, h_tl⟩ := ih (by simp at hlen; omega) htla htlb has_bs
      let F := max (max fa fb) (max fuel₀ f_tl)
      refine ⟨F, ?_⟩
      have hfa' := eval_mono (f₂ := F)
        (Nat.le_trans (Nat.le_max_left fa fb) (Nat.le_max_left (max fa fb) (max fuel₀ f_tl))) hfa
      have hfb' := eval_mono (f₂ := F)
        (Nat.le_trans (Nat.le_max_right fa fb) (Nat.le_max_left (max fa fb) (max fuel₀ f_tl))) hfb
      have ha_b' := sameData_mono_fuel (f₂ := F)
        (Nat.le_trans (Nat.le_max_left fuel₀ f_tl) (Nat.le_max_right _ _))
        (Nat.le_refl _) ha_b
      have h_tl' := sameData_mono_fuel (f₂ := F)
        (Nat.le_trans (Nat.le_max_right fuel₀ f_tl) (Nat.le_max_right _ _))
        (Nat.le_refl _) h_tl
      have hcomb := sameData_append ha_b' h_tl'
      have hcnt : remChecks + (a :: as).length + 1 = (c₁ + (c₂ + as.length + 1)) + 1 := by
        simp; omega
      rw [hcnt]
      dsimp only [F, Spec.sameData]
      rw [hfa', hfb']
      dsimp only [Spec.compareHead]
      simpa [F, hdfCons] using hcomb

theorem sameData_sound {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true) :
    ∀ {n : Nat} {depth : Nat} {W : Array Spec.Term}
      {pairs : List (Value × Value)} {termA termB : List Spec.Term}
      {s : State} {s' : State} {hle : s'.steps ≤ s.steps},
      s.steps = n →
      (hlenA : termA.length = pairs.length) →
      (hlenB : termB.length = pairs.length) →
      (∀ (i : Nat) (hp : i < pairs.length),
        ValRep cfg s.steps W pairs[i].1 (termA[i]'(by omega)) ∧
        ValRep cfg s.steps W pairs[i].2 (termB[i]'(by omega))) →
      HeapOk cfg s.steps W s.heap →
      Run.sameData cfg depth pairs s = some ⟨(true, s'), hle⟩ →
      ∃ W', WorldExt W W' ∧
        HeapOk cfg s'.steps W' s'.heap ∧
        ∃ fuel checks,
          Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes fuel) checks termA termB = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro depth W pairs termA termB s s' hle hsn hlenA hlenB hpairs hh hsd
    cases pairs with
    | nil =>
      cases termA <;> simp at hlenA
      cases termB <;> simp at hlenB
      unfold Run.sameData at hsd
      have heq := Option.some.inj hsd
      have hst : s = s' := congrArg (·.1.2) heq
      subst hst
      exact ⟨W, WorldExt.refl W, hh, 0, 0, by simp [Spec.sameData]⟩
    | cons hd rest =>
      rcases hd with ⟨vx, vy⟩
      cases termA with
      | nil => simp at hlenA
      | cons tx restA =>
        cases termB with
        | nil => simp at hlenB
        | cons ty restB =>
          unfold Run.sameData at hsd
          cases htick : Run.tick? s with
          | none => simp [htick] at hsd
          | some s₁_sub =>
            rcases s₁_sub with ⟨s₁, hlt⟩
            simp only [htick] at hsd
            have hh₁ : HeapOk cfg s₁.steps W s₁.heap := by
              rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hh
            have ⟨hvx₀, hvy₀⟩ := hpairs 0 (by simp)
            have hvx₁ : ValRep cfg s₁.steps W vx tx := mono_steps (Nat.le_of_lt hlt) hvx₀
            cases hfx : Run.force cfg depth vx s₁ with
            | none => simp [hfx] at hsd
            | some rx =>
              simp only [hfx] at hsd
              obtain ⟨W₁, hw₁, hh_rx, hrx_rep, _⟩ := force_sound rfl hvx₁ hh₁ hfx
              have hvy_rx : ValRep cfg rx.state.steps W₁ vy ty :=
                mono_world hw₁ (mono_steps (Nat.le_trans rx.le (Nat.le_of_lt hlt)) hvy₀)
              cases hfy : Run.force cfg depth vy rx.state with
              | none => simp [hfy] at hsd
              | some ry =>
                simp only [hfy] at hsd
                obtain ⟨W₂, hw₂, hh_ry, hry_rep, _⟩ := force_sound rfl hvy_rx hh_rx hfy
                have hw₀₂ : WorldExt W W₂ := hw₁.trans hw₂
                have hry_lt : ry.state.steps < s.steps :=
                  Nat.lt_of_le_of_lt ry.le (Nat.lt_of_le_of_lt rx.le hlt)
                have hrx_ry : ValRep cfg ry.state.steps W₂ rx.val tx :=
                  mono_world hw₂ (mono_steps ry.le hrx_rep)
                cases hcmp : Compare.compareHead cfg.env rx.val ry.val with
                | none => simp [hcmp] at hsd
                | some more =>
                  simp only [hcmp] at hsd
                  cases hrec : Run.sameData cfg depth (more ++ rest) ry.state with
                  | none => simp [hrec] at hsd
                  | some rrec =>
                    simp only [hrec, Option.some.injEq] at hsd
                    have htrue : rrec.1.1 = true := congrArg (·.1.1) hsd
                    have hs'_eq : s' = rrec.1.2 := (congrArg (·.1.2) hsd).symm
                    rcases rrec with ⟨⟨b_res, s_res⟩, hle_res⟩
                    dsimp at htrue hs'_eq
                    subst b_res s_res
                    have hrest_rep : ∀ (i : Nat) (hi : i < rest.length),
                        ValRep cfg ry.state.steps W₂ rest[i].1 (restA[i]'(by simp at hlenA; omega)) ∧
                        ValRep cfg ry.state.steps W₂ rest[i].2 (restB[i]'(by simp at hlenB; omega)) := by
                      intro i hi
                      have ⟨h1, h2⟩ := hpairs (i + 1) (by simp; omega)
                      exact ⟨mono_world hw₀₂ (mono_steps (Nat.le_of_lt hry_lt) h1),
                             mono_world hw₀₂ (mono_steps (Nat.le_of_lt hry_lt) h2)⟩
                    have run_ih {moreA moreB : List Spec.Term}
                        (hmA : moreA.length = more.length)
                        (hmB : moreB.length = more.length)
                        (hmore_rep : ∀ (i : Nat) (hi : i < more.length),
                          ValRep cfg ry.state.steps W₂ more[i].1 (moreA[i]'(by omega)) ∧
                          ValRep cfg ry.state.steps W₂ more[i].2 (moreB[i]'(by omega))) :
                        ∃ W', WorldExt W W' ∧ HeapOk cfg s'.steps W' s'.heap ∧
                          ∃ fuel₀ checks₀, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes fuel₀)
                            checks₀ (moreA ++ restA) (moreB ++ restB) = true := by
                      have hcomb_rep : ∀ (i : Nat) (hi : i < (more ++ rest).length),
                          ValRep cfg ry.state.steps W₂ (more ++ rest)[i].1
                            ((moreA ++ restA)[i]'(by simp [hmA] at hi hlenA ⊢; omega)) ∧
                          ValRep cfg ry.state.steps W₂ (more ++ rest)[i].2
                            ((moreB ++ restB)[i]'(by simp [hmB] at hi hlenB ⊢; omega)) := by
                        intro i hi
                        by_cases him : i < more.length
                        · have himA : i < moreA.length := by omega
                          have himB : i < moreB.length := by omega
                          simp only [List.getElem_append_left him, List.getElem_append_left himA,
                            List.getElem_append_left himB]
                          exact hmore_rep i him
                        · have hgem : more.length ≤ i := by omega
                          have hgemA : moreA.length ≤ i := by omega
                          have hgemB : moreB.length ≤ i := by omega
                          simp only [List.getElem_append_right hgem, List.getElem_append_right hgemA,
                            List.getElem_append_right hgemB, hmA, hmB]
                          exact hrest_rep (i - more.length) (by simp at hi; omega)
                      obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ :=
                        ih ry.state.steps (hsn ▸ hry_lt) rfl
                          (by simp at hlenA ⊢; omega) (by simp at hlenB ⊢; omega)
                          hcomb_rep hh_ry hrec
                      exact ⟨W₃, hw₀₂.trans hw₃, hh₃, f₀, c₀, hf₀⟩
                    cases hv1 : rx.val <;> cases hv2 : ry.val <;>
                      (rw [hv1] at hcmp hrx_ry; rw [hv2] at hcmp hry_rep;
                       unfold ValRep at hrx_ry hry_rep;
                       simp only [Compare.compareHead] at hcmp)
                    all_goals try contradiction
                    case nat.nat x y =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        have hxy : x = y := beq_iff_eq.mp heq; subst hxy
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ := run_ih (moreA := []) (moreB := []) rfl rfl (by intro _ h; simp at h)
                        obtain ⟨_, fa, hfa⟩ := hrx_ry
                        obtain ⟨_, fb, hfb⟩ := hry_rep
                        let F := max (max fa fb) f₀
                        refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                        have hfa' := eval_mono (Nat.le_trans (Nat.le_max_left fa fb) (Nat.le_max_left _ f₀)) hfa
                        have hfb' := eval_mono (Nat.le_trans (Nat.le_max_right fa fb) (Nat.le_max_left _ f₀)) hfb
                        have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                        dsimp only [F, Spec.sameData]
                        rw [hfa', hfb']
                        simpa [F, Spec.compareHead] using hf₀'
                    case int.int i₁ i₂ =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        have hii : i₁ = i₂ := beq_iff_eq.mp heq; subst hii
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ := run_ih (moreA := []) (moreB := []) rfl rfl (by intro _ h; simp at h)
                        refine ⟨W₃, hw₃, hh₃, ?_⟩
                        cases i₁ with
                        | ofNat m =>
                          have hInt : Compare.hasStandardCtor cfg.env ``Int ``Int.ofNat 0 0 1 1 = true := by from_std_init hStd
                          obtain ⟨_, na, _, ⟨fna, hfna⟩, hea⟩ := hrx_ry
                          obtain ⟨_, nb, _, ⟨fnb, hfnb⟩, heb⟩ := hry_rep
                          have hsub : ∃ f, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes f)
                              (c₀ + 1) (na :: restA) (nb :: restB) = true := by
                            let F := max (max fna fnb) f₀
                            refine ⟨F, ?_⟩
                            have hfna' := eval_mono (Nat.le_trans (Nat.le_max_left fna fnb) (Nat.le_max_left _ f₀)) hfna
                            have hfnb' := eval_mono (Nat.le_trans (Nat.le_max_right fna fnb) (Nat.le_max_left _ f₀)) hfnb
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            dsimp only [F, Spec.sameData]
                            rw [hfna', hfnb']
                            simpa [F, Spec.compareHead] using hf₀'
                          obtain ⟨f', hf'⟩ := step_ctor_sameData hInt hea heb rfl rfl hsub
                          exact ⟨f', c₀ + 2, hf'⟩
                        | negSucc m =>
                          have hInt : Compare.hasStandardCtor cfg.env ``Int ``Int.negSucc 0 0 1 1 = true := by from_std_init hStd
                          obtain ⟨_, na, _, ⟨fna, hfna⟩, hea⟩ := hrx_ry
                          obtain ⟨_, nb, _, ⟨fnb, hfnb⟩, heb⟩ := hry_rep
                          have hsub : ∃ f, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes f)
                              (c₀ + 1) (na :: restA) (nb :: restB) = true := by
                            let F := max (max fna fnb) f₀
                            refine ⟨F, ?_⟩
                            have hfna' := eval_mono (Nat.le_trans (Nat.le_max_left fna fnb) (Nat.le_max_left _ f₀)) hfna
                            have hfnb' := eval_mono (Nat.le_trans (Nat.le_max_right fna fnb) (Nat.le_max_left _ f₀)) hfnb
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            dsimp only [F, Spec.sameData]
                            rw [hfna', hfnb']
                            simpa [F, Spec.compareHead] using hf₀'
                          obtain ⟨f', hf'⟩ := step_ctor_sameData hInt hea heb rfl rfl hsub
                          exact ⟨f', c₀ + 2, hf'⟩
                    case word.word k₁ x k₂ y =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq
                        rcases heq with ⟨rfl, rfl⟩
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ := run_ih (moreA := []) (moreB := []) rfl rfl (by intro _ h; simp at h)
                        exact ⟨W₃, hw₃, hh₃, word_sameData_sound hStd hrx_ry hry_rep (by simpa using hf₀)⟩
                    case array.array isV₁ xs₁ isV₂ xs₂ =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq
                        rcases heq with ⟨rfl, hsz_eq⟩
                        obtain ⟨_, hwf₁, tl₁, el₁, harr₁, hls₁, hlen₁, hel₁⟩ := hrx_ry
                        obtain ⟨_, hwf₂, tl₂, el₂, harr₂, hls₂, hlen₂, hel₂⟩ := hry_rep
                        have htl_len₁ : xs₁.size = xs₁.toList.length := PArray.size_eq hwf₁
                        have htl_len₂ : xs₂.size = xs₂.toList.length := PArray.size_eq hwf₂
                        have hzip_len : (xs₁.toList.zip xs₂.toList).length = xs₁.toList.length := by
                          simp; omega
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ :=
                          run_ih (moreA := el₁) (moreB := el₂)
                            (by omega) (by omega)
                            (fun i hi => by
                              have hi1 : i < xs₁.toList.length := by omega
                              have hi2 : i < xs₂.toList.length := by omega
                              simp only [List.getElem_zip]
                              exact ⟨hel₁ i hi1 (by omega), hel₂ i hi2 (by omega)⟩)
                        have hCons : Compare.hasStandardCtor cfg.env ``List ``List.cons 1 1 2 2 = true := by from_std_init hStd
                        have hArr : Compare.hasStandardCtor cfg.env ``Array ``Array.mk 1 1 1 1 = true := by from_std_init hStd
                        obtain ⟨f_list, hf_list⟩ := listSpec_sameData_sound hCons (by omega) hls₁ hls₂ hf₀
                        cases isV₁ with
                        | false =>
                          obtain ⟨f_arr, hf_arr⟩ := step_ctor_sameData hArr harr₁ harr₂ rfl rfl ⟨f_list, hf_list⟩
                          exact ⟨W₃, hw₃, hh₃, f_arr, _, hf_arr⟩
                        | true =>
                          have hVec : Compare.hasStandardCtor cfg.env ``Vector ``Vector.mk 1 2 2 1 = true := by from_std_init hStd
                          obtain ⟨tArr₁, _, _, _, heV₁, heA₁⟩ := harr₁
                          obtain ⟨tArr₂, _, _, _, heV₂, heA₂⟩ := harr₂
                          obtain ⟨f_arr, hf_arr⟩ := step_ctor_sameData hArr heA₁ heA₂ rfl rfl ⟨f_list, hf_list⟩
                          obtain ⟨f_vec, hf_vec⟩ := step_ctor_sameData hVec heV₁ heV₂ rfl rfl ⟨f_arr, hf_arr⟩
                          exact ⟨W₃, hw₃, hh₃, f_vec, _, hf_vec⟩
                    case ctor.ctor c₁ _ fs₁ c₂ _ fs₂ =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq
                        rcases heq with ⟨rfl, hsz_eq⟩
                        obtain ⟨_, ts₁, hce₁, hlen₁, hfs₁⟩ := hrx_ry
                        obtain ⟨_, ts₂, hce₂, hlen₂, hfs₂⟩ := hry_rep
                        let nd := Spec.dataFields cfg.env c₁ fs₁.size
                        have hzip_len : ((fs₁.toList.take nd).zip (fs₂.toList.take nd)).length =
                            min nd fs₁.size := by simp [hsz_eq]
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ :=
                          run_ih (moreA := ts₁.take nd) (moreB := ts₂.take nd)
                            (by simp [nd, hlen₁, hsz_eq]) (by simp [nd, hlen₂, hsz_eq])
                            (fun i hi => by
                              rw [hzip_len] at hi
                              have hi_fs₁ : i < fs₁.size := by omega
                              have hi_fs₂ : i < fs₂.size := by omega
                              simp only [List.getElem_zip, List.getElem_take, Array.getElem_toList]
                              exact ⟨hfs₁ i hi_fs₁ (by omega), hfs₂ i hi_fs₂ (by omega)⟩)
                        have hLitBA : Spec.literalLayout cfg.env ``ByteArray ``ByteArray.mk 1 = true := by
                          from_std_init hStd
                        have hLitStr : Spec.literalLayout cfg.env ``String ``String.ofByteArray 2 = true := by
                          from_std_init hStd
                        rcases hce₁ with ⟨fc₁, hfc₁⟩ | ⟨rfl, b₁, rfl, ⟨fc₁, hfc₁⟩, hwb₁⟩ | ⟨rfl, s₁, rfl, ⟨fc₁, hfc₁⟩⟩
                        · rcases hce₂ with ⟨fc₂, hfc₂⟩ | ⟨rfl, b₂, rfl, ⟨fc₂, hfc₂⟩, _⟩ | ⟨rfl, s₂, rfl, ⟨fc₂, hfc₂⟩⟩
                          · let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            have hts_eq : (ts₁.length == ts₂.length) = true := beq_iff_eq.mpr (by omega)
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            dsimp only [Spec.compareHead]
                            rw [beq_self_eq_true, hts_eq]
                            simpa [F, nd, hlen₁] using hf₀'
                          · have hfs1 : fs₁.size = 1 := by simp at hlen₂; omega
                            have hdf1 : nd = 1 := by
                              dsimp [nd]; rw [hfs1]; exact (literalLayout_props hLitBA).choose_spec.choose_spec.2.2.2.2.2.2.2
                            let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            have hts1 : ts₁.length = 1 := by omega
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead, hts1, hLitBA, hdf1] using hf₀'
                          · have hfs2 : fs₁.size = 2 := by simp at hlen₂; omega
                            have hdf1 : nd = 1 := by
                              dsimp [nd]; rw [hfs2]; exact (literalLayout_props hLitStr).choose_spec.choose_spec.2.2.2.2.2.2.2
                            let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            have hts2 : ts₁.length = 2 := by omega
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead, hts2, hLitStr, hdf1] using hf₀'
                        · have hfs1 : fs₁.size = 1 := by simpa using hlen₁.symm
                          have hdf1 : nd = 1 := by
                            dsimp [nd]; rw [hfs1]; exact (literalLayout_props hLitBA).choose_spec.choose_spec.2.2.2.2.2.2.2
                          rcases hce₂ with ⟨fc₂, hfc₂⟩ | ⟨_, b₂, rfl, ⟨fc₂, hfc₂⟩, hwb₂⟩ | ⟨hbad, _⟩
                          · let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            have hts1 : ts₂.length = 1 := by omega
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead, hts1, hLitBA, hdf1] using hf₀'
                          · rw [hdf1] at hf₀
                            simp only [List.take_succ_cons, List.take_zero] at hf₀
                            obtain ⟨c₁, c₂, _, hHead, hRest⟩ :=
                              sameData_split (xs₁ := [.proj ``ByteArray 0 (.lit (.byteArrayVal b₁))])
                                (ys₁ := [.proj ``ByteArray 0 (.lit (.byteArrayVal b₂))]) rfl hf₀
                            have hbeq_b : b₁ = b₂ := byteArray_proj_sameData_eq hStd hwb₁ hwb₂ hHead
                            subst hbeq_b
                            let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₂ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hRest' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hRest
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead] using hRest'
                          · nomatch hbad
                        · have hfs2 : fs₁.size = 2 := by simpa using hlen₁.symm
                          have hdf1 : nd = 1 := by
                            dsimp [nd]; rw [hfs2]; exact (literalLayout_props hLitStr).choose_spec.choose_spec.2.2.2.2.2.2.2
                          rcases hce₂ with ⟨fc₂, hfc₂⟩ | ⟨hbad, _⟩ | ⟨_, s₂, rfl, ⟨fc₂, hfc₂⟩⟩
                          · let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                            have hts2 : ts₂.length = 2 := by omega
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead, hts2, hLitStr, hdf1] using hf₀'
                          · nomatch hbad
                          · rw [hdf1] at hf₀
                            simp only [List.take_succ_cons, List.take_zero] at hf₀
                            obtain ⟨c₁, c₂, _, hHead, hRest⟩ :=
                              sameData_split (xs₁ := [.lit (.byteArrayVal s₁.toUTF8)])
                                (ys₁ := [.lit (.byteArrayVal s₂.toUTF8)]) rfl hf₀
                            have hs_eq : s₁ = s₂ := by
                              cases c₁ with
                              | zero => simp [Spec.sameData] at hHead
                              | succ c₁' =>
                                cases f₀ with
                                | zero => simp [Spec.sameData, Spec.eval] at hHead
                                | succ f₀' =>
                                  by_cases hutf : s₁.toByteArray = s₂.toByteArray
                                  · rcases s₁ with ⟨ba₁, _⟩
                                    rcases s₂ with ⟨ba₂, _⟩
                                    dsimp at hutf
                                    subst hutf
                                    rfl
                                  · simp [Spec.sameData, Spec.eval, Spec.step, Spec.compareHead, hutf] at hHead
                            subst hs_eq
                            let F := max (max fc₁ fc₂) f₀
                            refine ⟨W₃, hw₃, hh₃, F, c₂ + 1, ?_⟩
                            have hfc₁' := eval_mono (Nat.le_trans (Nat.le_max_left fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₁
                            have hfc₂' := eval_mono (Nat.le_trans (Nat.le_max_right fc₁ fc₂) (Nat.le_max_left _ f₀)) hfc₂
                            have hRest' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hRest
                            dsimp only [F, Spec.sameData]
                            rw [hfc₁', hfc₂']
                            simpa [F, Spec.compareHead] using hRest'
                    case quot.quot q₁ q₂ =>
                      simp at hcmp; subst hcmp
                      obtain ⟨_, tq₁, ⟨fq₁, hfq₁⟩, hrep₁⟩ := hrx_ry
                      obtain ⟨_, tq₂, ⟨fq₂, hfq₂⟩, hrep₂⟩ := hry_rep
                      obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ :=
                        run_ih (moreA := [tq₁]) (moreB := [tq₂]) rfl rfl
                          (fun i hi => by
                            have hi0 : i = 0 := by simp at hi; omega
                            subst hi0; exact ⟨hrep₁, hrep₂⟩)
                      let F := max (max fq₁ fq₂) f₀
                      refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                      have hfq₁' := eval_mono (Nat.le_trans (Nat.le_max_left fq₁ fq₂) (Nat.le_max_left _ f₀)) hfq₁
                      have hfq₂' := eval_mono (Nat.le_trans (Nat.le_max_right fq₁ fq₂) (Nat.le_max_left _ f₀)) hfq₂
                      have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                      dsimp only [F, Spec.sameData]
                      rw [hfq₁', hfq₂']
                      simpa [F, Spec.compareHead] using hf₀'
                    case type.type h₁ as₁ h₂ as₂ =>
                      split at hcmp <;> simp at hcmp
                      next heq =>
                        subst hcmp
                        simp only [Bool.and_eq_true, beq_iff_eq] at heq
                        rcases heq with ⟨rfl, hsz_eq⟩
                        obtain ⟨_, ts₁, ⟨ft₁, hft₁⟩, hlen₁, hargs₁⟩ := hrx_ry
                        obtain ⟨_, ts₂, ⟨ft₂, hft₂⟩, hlen₂, hargs₂⟩ := hry_rep
                        have hzip_len : (as₁.toList.zip as₂.toList).length = as₁.size := by
                          simp [hsz_eq]
                        obtain ⟨W₃, hw₃, hh₃, f₀, c₀, hf₀⟩ :=
                          run_ih (moreA := ts₁) (moreB := ts₂)
                            (by omega) (by omega)
                            (fun i hi => by
                              rw [hzip_len] at hi
                              simp only [List.getElem_zip, Array.getElem_toList]
                              exact ⟨hargs₁ i hi (by omega), hargs₂ i (by omega) (by omega)⟩)
                        let F := max (max ft₁ ft₂) f₀
                        refine ⟨W₃, hw₃, hh₃, F, c₀ + 1, ?_⟩
                        have hft₁' := eval_mono (Nat.le_trans (Nat.le_max_left ft₁ ft₂) (Nat.le_max_left _ f₀)) hft₁
                        have hft₂' := eval_mono (Nat.le_trans (Nat.le_max_right ft₁ ft₂) (Nat.le_max_left _ f₀)) hft₂
                        have hf₀' := sameData_mono_fuel (f₂ := F) (Nat.le_max_right _ f₀) (Nat.le_refl _) hf₀
                        dsimp only [F, Spec.sameData]
                        rw [hft₁', hft₂']
                        simpa [F, Spec.compareHead] using hf₀'

theorem sameData_sound_fuel {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {depth : Nat} {W : Array Spec.Term}
    {pairs : List (Value × Value)} {termA termB : List Spec.Term}
    {s s' : State} {hle : s'.steps ≤ s.steps}
    (hlenA : termA.length = pairs.length)
    (hlenB : termB.length = pairs.length)
    (hpairs : ∀ (i : Nat) (hp : i < pairs.length),
      ValRep cfg s.steps W pairs[i].1 (termA[i]'(by omega)) ∧
      ValRep cfg s.steps W pairs[i].2 (termB[i]'(by omega)))
    (hh : HeapOk cfg s.steps W s.heap)
    (hsd : Run.sameData cfg depth pairs s = some ⟨(true, s'), hle⟩) :
    ∃ W', WorldExt W W' ∧
      HeapOk cfg s'.steps W' s'.heap ∧
      ∃ fuel, Spec.sameData cfg.env (Spec.eval cfg.env cfg.maxBytes fuel) fuel termA termB = true := by
  obtain ⟨W', hw', hh', f, c, hsc⟩ := sameData_sound hStd rfl hlenA hlenB hpairs hh hsd
  exact ⟨W', hw', hh', max f c, sameData_mono_fuel (Nat.le_max_left f c) (Nat.le_max_right f c) hsc⟩

/-! ## `packCtor`, `unpackFor`, and `evalNatOp` soundness -/

theorem ofList_go_append (l₁ l₂ : List Value) (acc : Value) :
    Value.ofList.go (l₁ ++ l₂) acc = Value.ofList.go l₂ (Value.ofList.go l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons h t ih => exact ih (.ctor ``List.cons 1 #[h, acc])

@[simp] theorem ofList_nil : Value.ofList [] = .ctor ``List.nil 0 #[] := rfl

@[simp] theorem ofList_cons (x : Value) (xs : List Value) :
    Value.ofList (x :: xs) = .ctor ``List.cons 1 #[x, Value.ofList xs] := by
  simp [Value.ofList, List.reverse_cons, ofList_go_append]
  rfl

theorem ofList_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : List Value} {terms : List Spec.Term} {tList : Spec.Term}
    (hlen : terms.length = vals.length)
    (hls : ListSpec cfg.env cfg.maxBytes terms tList)
    (hels : ∀ (i : Nat) (hv : i < vals.length) (ht : i < terms.length),
      ValRep cfg k W vals[i] terms[i]) :
    ValRep cfg k W (Value.ofList vals) tList := by
  induction vals generalizing terms tList with
  | nil =>
    cases terms with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [ofList_nil]
      unfold ValRep
      exact ⟨hls.1, [], .inl hls.2, rfl, fun _ hi _ => by simp at hi⟩
  | cons v vs ih =>
    cases terms with
    | nil => simp at hlen
    | cons tm tms =>
      obtain ⟨hc, _, tTail, htl, he⟩ := hls
      simp only [ofList_cons]
      have htail_rep : ValRep cfg k W (Value.ofList vs) tTail :=
        ih (by simp at hlen; omega) htl (fun i hv ht => hels (i + 1) (by simp; omega) (by simp; omega))
      unfold ValRep
      refine ⟨hc, [tm, tTail], .inl he, rfl, fun i hi hti => ?_⟩
      cases i with
      | zero => exact hels 0 (by simp) (by simp)
      | succ j =>
        have hj0 : j = 0 := by simp at hi; omega
        subst hj0
        exact htail_rep

theorem toList?_go_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term} :
    ∀ {fuel : Nat} {v : Value} {t : Spec.Term} {acc res : Array Value},
      ValRep cfg k W v t →
      Value.toList?.go fuel v acc = some res →
      ∃ (tailVals : List Value) (tailTerms : List Spec.Term),
        res.toList = acc.toList ++ tailVals ∧
        ListSpec cfg.env cfg.maxBytes tailTerms t ∧
        tailTerms.length = tailVals.length ∧
        ∀ (i : Nat) (hv : i < tailVals.length) (ht : i < tailTerms.length),
          ValRep cfg k W tailVals[i] tailTerms[i] := by
  intro fuel
  induction fuel with
  | zero =>
    intro v t acc res hv hgo
    cases v <;> try (simp [Value.toList?.go] at hgo; done)
    case ctor name tag fs =>
      simp only [Value.toList?.go] at hgo
      split at hgo
      · next hnil =>
        cases hgo
        simp only [Bool.and_eq_true, beq_iff_eq] at hnil
        rcases hnil with ⟨rfl, hemp⟩
        have hfs0 : fs.size = 0 := by simpa using hemp
        unfold ValRep at hv
        obtain ⟨hc, ts, hce, hts_len, _⟩ := hv
        have he := hce.evalTo_of_ne (name_str_ne (by decide)) (name_str_ne (by decide))
        cases ts with
        | nil => exact ⟨[], [], by simp, ⟨hc, he⟩, rfl, fun _ h _ => by simp at h⟩
        | cons _ _ => simp [hfs0] at hts_len
      · contradiction
  | succ fuel ih =>
    intro v t acc res hv hgo
    cases v <;> try (simp [Value.toList?.go] at hgo; done)
    case ctor name tag fs =>
      simp only [Value.toList?.go] at hgo
      split at hgo
      · next hnil =>
        cases hgo
        simp only [Bool.and_eq_true, beq_iff_eq] at hnil
        rcases hnil with ⟨rfl, hemp⟩
        have hfs0 : fs.size = 0 := by simpa using hemp
        unfold ValRep at hv
        obtain ⟨hc, ts, hce, hts_len, _⟩ := hv
        have he := hce.evalTo_of_ne (name_str_ne (by decide)) (name_str_ne (by decide))
        cases ts with
        | nil => exact ⟨[], [], by simp, ⟨hc, he⟩, rfl, fun _ h _ => by simp at h⟩
        | cons _ _ => simp [hfs0] at hts_len
      · split at hgo
        · next hcons =>
          have ⟨hname, hsz_b⟩ := Bool.and_eq_true_iff.mp hcons
          have hname_eq : name = ``List.cons := beq_iff_eq.mp hname
          have hfs2 : fs.size = 2 := beq_iff_eq.mp hsz_b
          subst hname_eq
          unfold ValRep at hv
          obtain ⟨hc, ts, hce, hts_len, hfs_rep⟩ := hv
          have he := hce.evalTo_of_ne (name_str_ne (by decide)) (name_str_ne (by decide))
          match ts with
          | [tHead, tTail] =>
            have h0_rep : ValRep cfg k W (fs[0]'(by omega)) tHead := hfs_rep 0 (by omega) (by simp)
            have h1_rep : ValRep cfg k W (fs[1]'(by omega)) tTail := hfs_rep 1 (by omega) (by simp)
            obtain ⟨restVals, restTerms, hres_eq, hls_tl, hlen_tl, hels_tl⟩ := ih h1_rep hgo
            refine ⟨fs[0]'(by omega) :: restVals, tHead :: restTerms, ?_,
              ⟨hc, h0_rep.closed, tTail, hls_tl, he⟩, by simp [hlen_tl], ?_⟩
            · rw [hres_eq]; cases acc; simp
            · intro i hvi hti
              cases i with
              | zero => exact h0_rep
              | succ j => exact hels_tl j (by simp at hvi; omega) (by simp at hti; omega)
          | [] | [_] => simp [hfs2] at hts_len
          | _ :: _ :: _ :: _ => simp [hfs2] at hts_len; omega
        · contradiction

theorem packCtor_sound {cfg : Run.Config} (_hStd : Compare.checkStdInit cfg.env = true)
    {k : Nat} {W : Array Spec.Term} {name : Name} {tag : Nat}
    {fields : Array Value} {fieldTerms : List Spec.Term} {t : Spec.Term} {v : Value}
    (ht : Spec.Term.Closed t)
    (he : EvalTo cfg.env cfg.maxBytes t
      (if name == ``Nat.zero && fields.isEmpty then .nat 0
       else if name == ``Nat.succ && fields.size == 1 then
         match fields[0]! with
         | .nat n => .nat (n + 1)
         | _ => .ctor name fieldTerms
       else .ctor name fieldTerms))
    (hfields : EnvRep cfg k W fields fieldTerms)
    (hpack : Run.packCtor cfg.maxBytes name tag fields = some v) :
    ValRep cfg k W v t := by
  unfold Run.packCtor at hpack
  by_cases h0 : (name == ``Nat.zero && fields.isEmpty) = true
  · simp only [h0, ite_true, Option.some.injEq] at hpack he
    subst hpack
    exact of_nat ht he
  · simp only [h0, Bool.false_eq_true, ite_false] at hpack he
    by_cases h1 : (name == ``Nat.succ && fields.size == 1) = true
    · simp only [h1, ite_true] at hpack he
      have hf0_lt : 0 < fields.size := by
        have := (Bool.and_eq_true_iff.mp h1).2
        have := beq_iff_eq.mp this; omega
      have hbang : fields[0]! = fields[0]'hf0_lt := getElem!_pos fields 0 hf0_lt
      rw [hbang] at hpack he
      cases hfv : fields[0]'hf0_lt <;> simp only [hfv] at hpack he
      case nat n =>
        split at hpack <;> simp at hpack
        subst hpack; exact of_nat ht he
      all_goals (simp at hpack; subst hpack; exact of_stuck ht)
    · simp only [h1, Bool.false_eq_true, ite_false] at hpack he
      have get0 (hsz : 1 ≤ fields.size) :
          fields[0]! = fields[0]'(by omega) ∧
          ValRep cfg k W (fields[0]'(by omega)) (fieldTerms[0]'(by have := hfields.1; omega)) := by
        refine ⟨getElem!_pos fields 0 (by omega),
          hfields.2 0 (by omega) (by have := hfields.1; omega)⟩
      have list1 (ts : List Spec.Term) (hl : ts.length = 1) : ts = [ts[0]'(by omega)] := by
        cases ts with
        | nil => simp at hl
        | cons x xs => cases xs with | nil => rfl | cons _ _ => simp at hl
      have list2 (ts : List Spec.Term) (hl : ts.length = 2) :
          ts = [ts[0]'(by omega), ts[1]'(by omega)] := by
        cases ts with
        | nil => simp at hl
        | cons x xs =>
          cases xs with
          | nil => simp at hl
          | cons y ys => cases ys with | nil => rfl | cons _ _ => simp at hl; omega
      split at hpack
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
        have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
        cases hfv : fields[0]'(by omega) <;> simp only [hfv, Option.some.injEq] at hpack hr0
        case nat n =>
          subst hpack
          unfold ValRep at hr0 ⊢
          rw [list1 fieldTerms (by have := hfields.1; omega)] at he
          exact ⟨ht, _, hr0.1, hr0.2, he⟩
        all_goals (subst hpack; exact of_stuck ht)
      · split at hpack
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
          have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
          cases hfv : fields[0]'(by omega) <;> simp only [hfv, Option.some.injEq] at hpack hr0
          case nat n =>
            subst hpack
            unfold ValRep at hr0 ⊢
            rw [list1 fieldTerms (by have := hfields.1; omega)] at he
            exact ⟨ht, _, hr0.1, hr0.2, he⟩
          all_goals (subst hpack; exact of_stuck ht)
        · split at hpack
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
            have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
            have hr1 := hfields.2 1 (by omega) (by have := hfields.1; omega)
            cases hfv : fields[0]'(by omega) <;> simp only [hfv, Option.some.injEq] at hpack hr0
            case nat n =>
              subst hpack
              unfold ValRep at hr0 ⊢
              rw [list2 fieldTerms (by have := hfields.1; omega)] at he
              exact ⟨ht, _, _, hr0.1, hr1.closed, hr0.2, he⟩
            all_goals (subst hpack; exact of_stuck ht)
          · split at hpack
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
              have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
              cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
              case word wk n =>
                cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                · unfold ValRep at hr0 ⊢
                  rw [list1 fieldTerms (by have := hfields.1; omega)] at he
                  exact ⟨ht, _, hr0, he⟩
                all_goals exact of_stuck ht
              all_goals (simp at hpack; subst hpack; exact of_stuck ht)
            · split at hpack
              · next hc =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                case word wk n =>
                  cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                  case bitvec =>
                    unfold ValRep at hr0 ⊢
                    rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                  all_goals exact of_stuck ht
                all_goals (simp at hpack; subst hpack; exact of_stuck ht)
              · split at hpack
                · next hc =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                  have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                  cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                  case word wk n =>
                    cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                    case bitvec =>
                      unfold ValRep at hr0 ⊢
                      rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                    all_goals exact of_stuck ht
                  all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                · split at hpack
                  · next hc =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                    have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                    cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                    case word wk n =>
                      cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                      case bitvec =>
                        unfold ValRep at hr0 ⊢
                        rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                      all_goals exact of_stuck ht
                    all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                  · split at hpack
                    · next hc =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                      have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                      cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                      case word wk n =>
                        cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                        case bitvec =>
                          unfold ValRep at hr0 ⊢
                          rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                        all_goals exact of_stuck ht
                      all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                    · split at hpack
                      · next hc =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                        have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                        cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                        case word wk n =>
                          cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                          case u8 =>
                            unfold ValRep at hr0 ⊢
                            rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                          all_goals exact of_stuck ht
                        all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                      · split at hpack
                        · next hc =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                          have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                          cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                          case word wk n =>
                            cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                            case u16 =>
                              unfold ValRep at hr0 ⊢
                              rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                            all_goals exact of_stuck ht
                          all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                        · split at hpack
                          · next hc =>
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                            have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                            cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                            case word wk n =>
                              cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                              case u32 =>
                                unfold ValRep at hr0 ⊢
                                rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                              all_goals exact of_stuck ht
                            all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                          · split at hpack
                            · next hc =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                              have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                              cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                              case word wk n =>
                                cases wk <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                                case u64 =>
                                  unfold ValRep at hr0 ⊢
                                  rw [list1 fieldTerms (by have := hfields.1; omega)] at he; exact ⟨ht, _, hr0, he⟩
                                all_goals exact of_stuck ht
                              all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                            · split at hpack
                              · next hc =>
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                                have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                                cases htl : (fields[0]'(by omega)).toList? maxItems with
                                | some xs =>
                                  simp only [htl, Option.some.injEq] at hpack
                                  subst hpack
                                  rw [list1 fieldTerms (by have := hfields.1; omega)] at he
                                  obtain ⟨tailVals, tailTerms, hxs_eq, hls, hlen_t, hels_t⟩ :=
                                    toList?_go_valRep hr0 htl
                                  simp at hxs_eq
                                  unfold ValRep
                                  refine ⟨ht, PArray.wf_ofArray xs, _, tailTerms, he, hls, ?_, ?_⟩
                                  · rw [PArray.toList_ofArray, hxs_eq]; exact hlen_t
                                  · intro i hi hti
                                    dsimp only
                                    have hi_tv : i < tailVals.length := by
                                      rw [PArray.toList_ofArray, hxs_eq] at hi; exact hi
                                    have hget_eq : (PArray.ofArray xs).toList[i] = tailVals[i] := by
                                      simp [PArray.toList_ofArray, hxs_eq]
                                    rw [hget_eq]
                                    exact hels_t i hi_tv hti
                                | none =>
                                  simp only [htl] at hpack
                                  cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack
                                  case ctor c _ _ =>
                                    split at hpack <;> simp at hpack
                                    subst hpack; exact of_stuck ht
                                  all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                              · split at hpack
                                · next hc =>
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hsz⟩
                                  have ⟨hb, hr0⟩ := get0 (by omega); rw [hb] at hpack
                                  have hr1 := hfields.2 1 (by omega) (by have := hfields.1; omega)
                                  cases hfv : fields[0]'(by omega) <;> simp only [hfv] at hpack hr0
                                  case array isV xs =>
                                    cases isV <;> simp only [Option.some.injEq] at hpack <;> subst hpack
                                    · unfold ValRep at hr0 ⊢
                                      obtain ⟨hcA, hwf, tList, elemTerms, heA, hls, hlen_e, hels_e⟩ := hr0
                                      rw [list2 fieldTerms (by have := hfields.1; omega)] at he
                                      exact ⟨ht, hwf, tList, elemTerms, ⟨_, _, hcA, hr1.closed, he, heA⟩,
                                        hls, hlen_e, hels_e⟩
                                    · exact of_stuck ht
                                  all_goals (simp at hpack; subst hpack; exact of_stuck ht)
                                · simp only [Option.some.injEq] at hpack
                                  subst hpack
                                  unfold ValRep
                                  exact ⟨ht, fieldTerms, .inl he, hfields.1.symm,
                                    fun i hi hti => hfields.2 i hi hti⟩

theorem word_unpack_sound {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {k : Nat} {W : Array Spec.Term} {wk : WordKind} {n : Nat} {t : Spec.Term}
    (hw : WordSpec cfg.env cfg.maxBytes wk n t) :
    ∃ ci fieldTerms,
      cfg.env.find? wk.ctorName = some (.ctorInfo ci) ∧
      ci.induct = wk.inductName ∧
      EvalTo cfg.env cfg.maxBytes t (.ctor wk.ctorName fieldTerms) ∧
      EnvRep cfg k W (wk.unpackFields n) fieldTerms := by
  have env1 {v : Value} {tm : Spec.Term} (hr : ValRep cfg k W v tm) : EnvRep cfg k W #[v] [tm] :=
    ⟨rfl, fun i hi _ => by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hr⟩
  cases wk with
  | fin =>
    have hC : Compare.hasStandardCtor cfg.env ``Fin ``Fin.mk 0 1 2 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tNat, tPf, hcNat, hcPf, heNat, he⟩ := hw
    refine ⟨ci, [tNat, tPf], hci, hind, he, ⟨rfl, fun i hi _ => ?_⟩⟩
    cases i with
    | zero => exact of_nat hcNat heNat
    | succ j =>
      have hj0 : j = 0 := by simp [WordKind.unpackFields] at hi; omega
      subst hj0; exact of_erased hcPf
  | bitvec =>
    have hC : Compare.hasStandardCtor cfg.env ``BitVec ``BitVec.ofFin 0 1 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | u8 =>
    have hC : Compare.hasStandardCtor cfg.env ``UInt8 ``UInt8.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | u16 =>
    have hC : Compare.hasStandardCtor cfg.env ``UInt16 ``UInt16.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | u32 =>
    have hC : Compare.hasStandardCtor cfg.env ``UInt32 ``UInt32.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | u64 =>
    have hC : Compare.hasStandardCtor cfg.env ``UInt64 ``UInt64.ofBitVec 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | i8 =>
    have hC : Compare.hasStandardCtor cfg.env ``Int8 ``Int8.ofUInt8 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | i16 =>
    have hC : Compare.hasStandardCtor cfg.env ``Int16 ``Int16.ofUInt16 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | i32 =>
    have hC : Compare.hasStandardCtor cfg.env ``Int32 ``Int32.ofUInt32 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩
  | i64 =>
    have hC : Compare.hasStandardCtor cfg.env ``Int64 ``Int64.ofUInt64 0 0 1 1 = true := by from_std_init hStd
    obtain ⟨_, ci, _, hci, _, hind, _, _, _⟩ := stdInit_ctor hC
    obtain ⟨_, tSub, hSub, he⟩ := hw
    exact ⟨ci, [tSub], hci, hind, he, env1 (by unfold ValRep; exact hSub)⟩

theorem unpackFor_nonCtor_sound {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {k : Nat} {W : Array Spec.Term} {induct : Name} {v : Value} {t : Spec.Term}
    {ctor : Name} {fs : Array Value}
    (hNotNat : induct ≠ ``Nat)
    (hNotCtor : ∀ c tag fvals, v ≠ .ctor c tag fvals)
    (hv : ValRep cfg k W v t)
    (hunp : Run.unpackFor cfg.env induct v = some (ctor, fs)) :
    ∃ ci fieldTerms,
      cfg.env.find? ctor = some (.ctorInfo ci) ∧
      ci.induct = induct ∧
      EvalTo cfg.env cfg.maxBytes t (.ctor ctor fieldTerms) ∧
      EnvRep cfg k W fs fieldTerms := by
  unfold Run.unpackFor at hunp
  cases v with
  | ctor c tag fvals => exact False.elim (hNotCtor c tag fvals rfl)
  | nat n =>
    cases n <;> (dsimp only at hunp; split at hunp <;> simp at hunp; next h => exact False.elim (hNotNat (beq_iff_eq.mp h)))
  | int i =>
    cases i with
    | ofNat n =>
      dsimp only at hunp
      split at hunp <;> simp at hunp
      next hind =>
        rcases hunp with ⟨rfl, rfl⟩
        have hC : Compare.hasStandardCtor cfg.env ``Int ``Int.ofNat 0 0 1 1 = true := by from_std_init hStd
        obtain ⟨_, ci, _, hci, _, hi_eq, _, _, _⟩ := stdInit_ctor hC
        unfold ValRep at hv
        obtain ⟨_, t₀, hc₀, he₀, he⟩ := hv
        refine ⟨ci, [t₀], hci, hi_eq.trans (beq_iff_eq.mp hind).symm, he, ⟨rfl, fun idx hvi _ => ?_⟩⟩
        have h0 : idx = 0 := by simp at hvi; omega
        subst h0; exact of_nat hc₀ he₀
    | negSucc n =>
      dsimp only at hunp
      split at hunp <;> simp at hunp
      next hind =>
        rcases hunp with ⟨rfl, rfl⟩
        have hC : Compare.hasStandardCtor cfg.env ``Int ``Int.negSucc 0 0 1 1 = true := by from_std_init hStd
        obtain ⟨_, ci, _, hci, _, hi_eq, _, _, _⟩ := stdInit_ctor hC
        unfold ValRep at hv
        obtain ⟨_, t₀, hc₀, he₀, he⟩ := hv
        refine ⟨ci, [t₀], hci, hi_eq.trans (beq_iff_eq.mp hind).symm, he, ⟨rfl, fun idx hvi _ => ?_⟩⟩
        have h0 : idx = 0 := by simp at hvi; omega
        subst h0; exact of_nat hc₀ he₀
  | word wk n =>
    dsimp only at hunp
    split at hunp <;> simp at hunp
    next hind =>
      rcases hunp with ⟨rfl, rfl⟩
      unfold ValRep at hv
      obtain ⟨ci, fts, hci, hi_eq, he, hrep⟩ := word_unpack_sound hStd hv
      exact ⟨ci, fts, hci, hi_eq.trans (beq_iff_eq.mp hind).symm, he, hrep⟩
  | array isVec xs =>
    cases isVec with
    | false =>
      dsimp only at hunp
      split at hunp <;> simp at hunp
      next hind =>
        rcases hunp with ⟨rfl, rfl⟩
        have hC : Compare.hasStandardCtor cfg.env ``Array ``Array.mk 1 1 1 1 = true := by from_std_init hStd
        obtain ⟨_, ci, _, hci, _, hi_eq, _, _, _⟩ := stdInit_ctor hC
        unfold ValRep at hv
        obtain ⟨_, _, tList, elemTerms, heA, hls, hlen_e, hels_e⟩ := hv
        have hlist_rep := ofList_valRep hlen_e hls (fun i hi hti => hels_e i hi hti)
        refine ⟨ci, [tList], hci, hi_eq.trans (beq_iff_eq.mp hind).symm, heA, ⟨rfl, fun idx hvi _ => ?_⟩⟩
        have h0 : idx = 0 := by simp at hvi; omega
        subst h0; exact hlist_rep
    | true =>
      dsimp only at hunp
      split at hunp <;> simp at hunp
      next hind =>
        rcases hunp with ⟨rfl, rfl⟩
        have hC : Compare.hasStandardCtor cfg.env ``Vector ``Vector.mk 1 2 2 1 = true := by from_std_init hStd
        obtain ⟨_, ci, _, hci, _, hi_eq, _, _, _⟩ := stdInit_ctor hC
        unfold ValRep at hv
        obtain ⟨_, hwf, tList, elemTerms, ⟨tArr, tPf, hcA, hcP, heV, heA⟩, hls, hlen_e, hels_e⟩ := hv
        have harr_rep : ValRep cfg k W (.array false xs) tArr := by
          unfold ValRep
          exact ⟨hcA, hwf, tList, elemTerms, heA, hls, hlen_e, hels_e⟩
        refine ⟨ci, [tArr, tPf], hci, hi_eq.trans (beq_iff_eq.mp hind).symm, heV, ⟨rfl, fun idx hvi _ => ?_⟩⟩
        cases idx with
        | zero => exact harr_rep
        | succ j =>
          have hj0 : j = 0 := by simp at hvi; omega
          subst hj0; exact of_erased hcP
  | _ => simp at hunp

theorem reducesTo_byteArrayLit {env : Decls} {maxBytes : Nat} {t : Spec.Term} {b : ByteArray}
    (ht : Spec.Term.Closed t) (he : EvalTo env maxBytes t (.bytes b)) :
    ReducesTo env maxBytes t (.lit (.byteArrayVal b)) := by
  obtain ⟨f, hf⟩ := he
  refine ⟨ht, trivial, fun fuel extra sv hpe => ?_⟩
  cases fuel with
  | zero => simp [Spec.eval] at hpe
  | succ f₀ =>
    dsimp only [Spec.eval, Spec.step] at hpe
    cases extra with
    | nil => simp at hpe; subst hpe; exact ⟨f, hf⟩
    | cons _ _ => simp at hpe

theorem reducesTo_strLit {env : Decls} {maxBytes : Nat} {t : Spec.Term} {s : String}
    (ht : Spec.Term.Closed t) (he : EvalTo env maxBytes t (.str s)) :
    ReducesTo env maxBytes t (.lit (.strVal s)) := by
  obtain ⟨f, hf⟩ := he
  refine ⟨ht, trivial, fun fuel extra sv hpe => ?_⟩
  cases fuel with
  | zero => simp [Spec.eval] at hpe
  | succ f₀ =>
    dsimp only [Spec.eval, Spec.step] at hpe
    cases extra with
    | nil => simp at hpe; subst hpe; exact ⟨f, hf⟩
    | cons _ _ => simp at hpe

theorem unpackFor_proj_reducesTo {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {k : Nat} {W : Array Spec.Term} {induct : Name} {v : Value} {t : Spec.Term}
    {ctor : Name} {fs : Array Value}
    (hNotNat : induct ≠ ``Nat)
    (hv : ValRep cfg k W v t)
    (hunp : Run.unpackFor cfg.env induct v = some (ctor, fs)) :
    ∃ fieldTerms,
      EnvRep cfg k W fs fieldTerms ∧
      ∀ (idx : Nat) (hlt : idx < fieldTerms.length),
        ReducesTo cfg.env cfg.maxBytes (.proj induct idx t) (fieldTerms[idx]'hlt) := by
  have from_ctor_eval {ci : ConstructorVal} {fieldTerms : List Spec.Term}
      (hci : cfg.env.find? ctor = some (.ctorInfo ci))
      (hind : ci.induct = induct)
      (he : EvalTo cfg.env cfg.maxBytes t (.ctor ctor fieldTerms))
      (hrep : EnvRep cfg k W fs fieldTerms) :
      ∃ ft, EnvRep cfg k W fs ft ∧
        ∀ (idx : Nat) (hlt : idx < ft.length),
          ReducesTo cfg.env cfg.maxBytes (.proj induct idx t) (ft[idx]'hlt) := by
    obtain ⟨fS, hfS⟩ := he
    refine ⟨fieldTerms, hrep, fun idx hlt => ?_⟩
    refine ⟨hv.closed, hrep.closed_terms _ (List.getElem_mem hlt), fun fuel extra sv hpe => ?_⟩
    let F := max fuel fS
    refine ⟨F + 1, ?_⟩
    have hfS' := eval_mono (Nat.le_max_right fuel fS) hfS
    have hpe' := eval_mono (Nat.le_max_left fuel fS) hpe
    simp [F, Spec.eval, Spec.step, hfS', Spec.project, hci, hind, guard, pure,
      bind, Option.bind, List.getElem?_eq_getElem hlt, hpe']
  cases v with
  | ctor c tag fvals =>
    unfold Run.unpackFor at hunp
    dsimp only at hunp
    cases hc : cfg.env.find? c with
    | none => simp [hc] at hunp
    | some info =>
      cases info <;> simp only [hc] at hunp
      case ctorInfo ci =>
        split at hunp <;> simp at hunp
        next hind_b =>
          rcases hunp with ⟨rfl, rfl⟩
          have hind : ci.induct = induct := beq_iff_eq.mp hind_b
          have hv_closed := hv.closed
          unfold ValRep at hv
          obtain ⟨_, ts, hce, hlen, hfs⟩ := hv
          have hrep : EnvRep cfg k W fvals ts := ⟨hlen.symm, fun i hi hti => hfs i hi hti⟩
          rcases hce with he | ⟨rfl, b, rfl, heB, _⟩ | ⟨rfl, s, rfl, heS⟩
          · exact from_ctor_eval hc hind he hrep
          · have hLit : Spec.literalLayout cfg.env ``ByteArray ``ByteArray.mk 1 = true := by
              from_std_init hStd
            obtain ⟨_, ci', _, hci', _, hi_eq, _, _, _, _⟩ := literalLayout_props hLit
            have hci_eq : ci = ci' := ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans hci'))
            have hind_ba : induct = ``ByteArray := by rw [← hind, hci_eq, hi_eq]
            subst hind_ba
            refine ⟨[.proj ``ByteArray 0 (.lit (.byteArrayVal b))], hrep, fun idx hlt => ?_⟩
            have h0 : idx = 0 := by simp at hlt; omega
            subst h0
            exact (reducesTo_byteArrayLit hv_closed heB).proj ``ByteArray 0
          · have hLit : Spec.literalLayout cfg.env ``String ``String.ofByteArray 2 = true := by
              from_std_init hStd
            obtain ⟨_, ci', _, hci', _, hi_eq, _, _, _, _⟩ := literalLayout_props hLit
            have hci_eq : ci = ci' := ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans hci'))
            have hind_str : induct = ``String := by rw [← hind, hci_eq, hi_eq]
            subst hind_str
            refine ⟨[.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))], hrep,
              fun idx hlt => ?_⟩
            cases idx with
            | zero =>
              obtain ⟨fS, hfS⟩ := heS
              refine ⟨hv_closed, trivial, fun fuel extra sv hpe => ?_⟩
              cases fuel with
              | zero => simp [Spec.eval] at hpe
              | succ f₀ =>
                dsimp only [List.getElem_cons_zero, Spec.eval, Spec.step] at hpe
                cases extra with
                | nil =>
                  simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at hpe
                  subst hpe
                  exact ⟨fS + 1, by simp [Spec.eval, Spec.step, hfS, Option.bind, Spec.project]⟩
                | cons _ _ => simp at hpe
            | succ j =>
              have hj0 : j = 0 := by simp at hlt; omega
              subst hj0
              exact (reducesTo_strLit hv_closed heS).proj ``String 1
      all_goals simp at hunp
  | nat n =>
    obtain ⟨ci, fts, hci, hind, he, hrep⟩ :=
      unpackFor_nonCtor_sound hStd hNotNat (fun _ _ _ h => by cases h) hv hunp
    exact from_ctor_eval hci hind he hrep
  | int i =>
    obtain ⟨ci, fts, hci, hind, he, hrep⟩ :=
      unpackFor_nonCtor_sound hStd hNotNat (fun _ _ _ h => by cases h) hv hunp
    exact from_ctor_eval hci hind he hrep
  | word wk n =>
    obtain ⟨ci, fts, hci, hind, he, hrep⟩ :=
      unpackFor_nonCtor_sound hStd hNotNat (fun _ _ _ h => by cases h) hv hunp
    exact from_ctor_eval hci hind he hrep
  | array isV xs =>
    obtain ⟨ci, fts, hci, hind, he, hrep⟩ :=
      unpackFor_nonCtor_sound hStd hNotNat (fun _ _ _ h => by cases h) hv hunp
    exact from_ctor_eval hci hind he hrep
  | _ => simp [Run.unpackFor] at hunp

theorem unpackFor_cases_sound {cfg : Run.Config} (hStd : Compare.checkStdInit cfg.env = true)
    {k : Nat} {W : Array Spec.Term} {induct : Name} (ind : InductiveVal)
    (hIndFind : cfg.env.find? induct = some (.inductInfo ind))
    (hIndName : ind.name = induct)
    {v : Value} {t : Spec.Term} {ctor : Name} {fs : Array Value}
    (hv : ValRep cfg k W v t)
    (hunp : Run.unpackFor cfg.env induct v = some (ctor, fs)) :
    ∃ (sv : Spec.Value) (fieldTerms : List Spec.Term),
      EvalTo cfg.env cfg.maxBytes t sv ∧
      Spec.unpack ind sv = some (ctor, fieldTerms) ∧
      EnvRep cfg k W fs fieldTerms := by
  cases v with
  | ctor c tag fvals =>
    unfold Run.unpackFor at hunp
    dsimp only at hunp
    cases hc : cfg.env.find? c with
    | none => simp [hc] at hunp
    | some info =>
      cases info <;> simp only [hc] at hunp
      case ctorInfo ci =>
        split at hunp <;> simp at hunp
        next hind_b =>
          rcases hunp with ⟨rfl, rfl⟩
          have hind : ci.induct = induct := beq_iff_eq.mp hind_b
          unfold ValRep at hv
          obtain ⟨_, ts, hce, hlen, hfs⟩ := hv
          have hrep : EnvRep cfg k W fvals ts := ⟨hlen.symm, fun i hi hti => hfs i hi hti⟩
          rcases hce with he | ⟨rfl, b, rfl, heB, _⟩ | ⟨rfl, s, rfl, heS⟩
          · exact ⟨.ctor c ts, ts, he, rfl, hrep⟩
          · have hLit : Spec.literalLayout cfg.env ``ByteArray ``ByteArray.mk 1 = true := by
              from_std_init hStd
            obtain ⟨ind', ci', hind', hci', heta', hi_eq, _, _, _, _⟩ := literalLayout_props hLit
            have hci_eq : ci = ci' := ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans hci'))
            have hind_ba : induct = ``ByteArray := by rw [← hind, hci_eq, hi_eq]
            subst hind_ba
            have hind_eq : ind = ind' :=
              ConstantInfo.inductInfo.inj (Option.some.inj (hIndFind.symm.trans hind'))
            subst hind_eq
            exact ⟨.bytes b, [.proj ``ByteArray 0 (.lit (.byteArrayVal b))], heB,
              by simp [Spec.unpack, heta', hIndName], hrep⟩
          · have hLit : Spec.literalLayout cfg.env ``String ``String.ofByteArray 2 = true := by
              from_std_init hStd
            obtain ⟨ind', ci', hind', hci', heta', hi_eq, _, _, _, _⟩ := literalLayout_props hLit
            have hci_eq : ci = ci' := ConstantInfo.ctorInfo.inj (Option.some.inj (hc.symm.trans hci'))
            have hind_str : induct = ``String := by rw [← hind, hci_eq, hi_eq]
            subst hind_str
            have hind_eq : ind = ind' :=
              ConstantInfo.inductInfo.inj (Option.some.inj (hIndFind.symm.trans hind'))
            subst hind_eq
            exact ⟨.str s, [.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))], heS,
              by simp [Spec.unpack, heta', hIndName], hrep⟩
      all_goals simp at hunp
  | nat n =>
    by_cases hNat : induct = ``Nat
    · subst hNat
      unfold Run.unpackFor at hunp
      unfold ValRep at hv
      cases n with
      | zero =>
        simp at hunp; rcases hunp with ⟨rfl, rfl⟩
        exact ⟨.nat 0, [], hv.2, rfl, EnvRep.nil⟩
      | succ m =>
        simp at hunp; rcases hunp with ⟨rfl, rfl⟩
        refine ⟨.nat (m + 1), [.lit (.natVal m)], hv.2, rfl, ⟨rfl, fun i hi _ => ?_⟩⟩
        have h0 : i = 0 := by simp at hi; omega
        subst h0
        exact of_nat trivial ⟨1, rfl⟩
    · obtain ⟨_, fieldTerms, _, _, he, hrep⟩ :=
        unpackFor_nonCtor_sound hStd hNat (fun _ _ _ h => by cases h) hv hunp
      exact ⟨.ctor ctor fieldTerms, fieldTerms, he, rfl, hrep⟩
  | int i =>
    by_cases hNat : induct = ``Nat
    · subst hNat; cases i <;> simp [Run.unpackFor] at hunp
    · obtain ⟨_, fieldTerms, _, _, he, hrep⟩ :=
        unpackFor_nonCtor_sound hStd hNat (fun _ _ _ h => by cases h) hv hunp
      exact ⟨.ctor ctor fieldTerms, fieldTerms, he, rfl, hrep⟩
  | word wk n =>
    by_cases hNat : induct = ``Nat
    · subst hNat; cases wk <;> simp [Run.unpackFor, WordKind.inductName] at hunp
    · obtain ⟨_, fieldTerms, _, _, he, hrep⟩ :=
        unpackFor_nonCtor_sound hStd hNat (fun _ _ _ h => by cases h) hv hunp
      exact ⟨.ctor ctor fieldTerms, fieldTerms, he, rfl, hrep⟩
  | array isV xs =>
    by_cases hNat : induct = ``Nat
    · subst hNat; cases isV <;> simp [Run.unpackFor] at hunp
    · obtain ⟨_, fieldTerms, _, _, he, hrep⟩ :=
        unpackFor_nonCtor_sound hStd hNat (fun _ _ _ h => by cases h) hv hunp
      exact ⟨.ctor ctor fieldTerms, fieldTerms, he, rfl, hrep⟩
  | _ => simp [Run.unpackFor] at hunp

def _root_.Lean.Kernel.VM.NatOp.constName : NatOp → Name
  | .succ => ``Nat.succ
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .div => ``Nat.div
  | .mod => ``Nat.mod
  | .gcd => ``Nat.gcd
  | .land => ``Nat.land
  | .lor => ``Nat.lor
  | .xor => ``Nat.xor
  | .pow => ``Nat.pow
  | .shiftLeft => ``Nat.shiftLeft
  | .shiftRight => ``Nat.shiftRight
  | .beq => ``Nat.beq
  | .ble => ``Nat.ble

theorem ofBool_valRep {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {b : Bool} {t : Spec.Term} (ht : Spec.Term.Closed t)
    (he : EvalTo cfg.env cfg.maxBytes t (.ctor (if b then ``Bool.true else ``Bool.false) [])) :
    ValRep cfg k W (.ofBool b) t := by
  cases b <;> (unfold ValRep; exact ⟨ht, [], .inl he, rfl, fun _ h _ => by simp at h⟩)

theorem evalNatOp_sound {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {op : NatOp} {args : Array Value} {argTerms : List Spec.Term} {v : Value}
    (hargs : EnvRep cfg k W args argTerms)
    (heval : Run.evalNatOp cfg op args = some v) :
    ValRep cfg k W v (Spec.Term.appList (.const op.constName 0) argTerms) := by
  have hclosedGoal : Spec.Term.Closed (Spec.Term.appList (.const op.constName 0) argTerms) :=
    Spec.Term.Closed.appList trivial hargs.closed_terms
  have checkNum_sound {n : Nat} {tGoal : Spec.Term} (htc : Spec.Term.Closed tGoal)
      (hchk : Run.checkNum cfg.maxBytes n = some v)
      (hspec : Spec.numBytes n ≤ cfg.maxBytes → EvalTo cfg.env cfg.maxBytes tGoal (.nat n)) :
      ValRep cfg k W v tGoal := by
    unfold Run.checkNum at hchk
    split at hchk <;> simp at hchk
    next hle =>
      subst hchk
      exact of_nat htc (hspec hle)
  unfold Run.evalNatOp at heval
  by_cases hsucc : op = .succ
  · subst hsucc
    dsimp only at heval
    by_cases hsz : (args.size == 1) = true
    · simp only [hsz, dite_true] at heval
      have h0 : 0 < args.size := by have := beq_iff_eq.mp hsz; omega
      have hlen1 : argTerms.length = 1 := by have := hargs.1; have := beq_iff_eq.mp hsz; omega
      match argTerms, hlen1 with
      | [tx], _ =>
        have hr0 : ValRep cfg k W (args[0]'h0) tx := hargs.2 0 h0 (by simp)
        cases hv0 : args[0]'h0 <;> simp only [hv0] at heval hr0
        case nat a =>
          unfold ValRep at hr0
          refine checkNum_sound hclosedGoal heval fun hle => ?_
          obtain ⟨_, fa, hfa⟩ := hr0
          refine ⟨fa + 2, ?_⟩
          simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, NatOp.constName,
            hfa, Spec.numeral, hle]
        all_goals (simp at heval; subst heval; exact of_stuck hclosedGoal)
    · simp only [hsz, Bool.false_eq_true, dite_false, Option.some.injEq] at heval
      subst heval; exact of_stuck hclosedGoal
  · by_cases hsz : (args.size == 2) = true
    · have hsz2 : args.size = 2 := beq_iff_eq.mp hsz
      have h0 : 0 < args.size := by omega
      have h1 : 1 < args.size := by omega
      have hlen2 : argTerms.length = 2 := by have := hargs.1; omega
      match argTerms, hlen2 with
      | [tx, ty], _ =>
        have hr0 : ValRep cfg k W (args[0]'h0) tx := hargs.2 0 h0 (by simp)
        have hr1 : ValRep cfg k W (args[1]'h1) ty := hargs.2 1 h1 (by simp)
        have bin_num {f : Nat → Nat → Nat} {op' : NatOp}
            (hprim : ∀ fuel, Spec.primitive? cfg.env cfg.maxBytes fuel op'.constName 0 =
              some (Spec.binary fun a b => Spec.numeral cfg.maxBytes (f a b)))
            {a b : Nat}
            (hfa : EvalTo cfg.env cfg.maxBytes tx (.nat a))
            (hfb : EvalTo cfg.env cfg.maxBytes ty (.nat b))
            (hchk : Run.checkNum cfg.maxBytes (f a b) = some v) :
            ValRep cfg k W v (Spec.Term.appList (.const op'.constName 0) [tx, ty]) := by
          have hc' : Spec.Term.Closed (Spec.Term.appList (.const op'.constName 0) [tx, ty]) :=
            ⟨⟨trivial, hr0.closed⟩, hr1.closed⟩
          refine checkNum_sound hc' hchk fun hle => ?_
          obtain ⟨fx, hfx⟩ := hfa
          obtain ⟨fy, hfy⟩ := hfb
          let F := max fx fy
          refine ⟨F + 3, ?_⟩
          have hfx' := eval_mono (Nat.le_max_left fx fy) hfx
          have hfy' := eval_mono (Nat.le_max_right fx fy) hfy
          dsimp only [F]
          simp [Spec.Term.appList, Spec.eval, Spec.step, Spec.constant, hprim,
            Spec.binary, hfx', hfy', Spec.numeral, hle]
        have bin_bool {p : Nat → Nat → Bool} {op' : NatOp}
            (hprim : ∀ fuel, Spec.primitive? cfg.env cfg.maxBytes fuel op'.constName 0 =
              some (Spec.binary fun a b => Spec.bool (p a b)))
            {a b : Nat}
            (hfa : EvalTo cfg.env cfg.maxBytes tx (.nat a))
            (hfb : EvalTo cfg.env cfg.maxBytes ty (.nat b)) :
            ValRep cfg k W (.ofBool (p a b)) (Spec.Term.appList (.const op'.constName 0) [tx, ty]) := by
          have hc' : Spec.Term.Closed (Spec.Term.appList (.const op'.constName 0) [tx, ty]) :=
            ⟨⟨trivial, hr0.closed⟩, hr1.closed⟩
          refine ofBool_valRep hc' ?_
          obtain ⟨fx, hfx⟩ := hfa
          obtain ⟨fy, hfy⟩ := hfb
          let F := max fx fy
          refine ⟨F + 3, ?_⟩
          have hfx' := eval_mono (Nat.le_max_left fx fy) hfx
          have hfy' := eval_mono (Nat.le_max_right fx fy) hfy
          dsimp only [F]
          simp [Spec.Term.appList, Spec.eval, Spec.step, Spec.constant, hprim,
            Spec.binary, hfx', hfy', Spec.bool]
        cases op <;> try (exact False.elim (hsucc rfl))
        all_goals dsimp only at heval; simp only [hsz, dite_true] at heval
        case pow =>
          cases hv0 : args[0]'h0 <;> simp only [hv0] at heval hr0
          case nat a =>
            unfold ValRep at hr0
            cases hv1 : args[1]'h1 <;> simp only [hv1] at heval hr1
            case nat b =>
              unfold ValRep at hr1
              simp at heval
              obtain ⟨⟨⟨_, hb_le⟩, hab_le⟩, hchk⟩ := heval
              refine checkNum_sound ⟨⟨trivial, hr0.1⟩, hr1.1⟩ hchk fun hle => ?_
              obtain ⟨fx, hfx⟩ := hr0.2
              obtain ⟨fy, hfy⟩ := hr1.2
              let F := max fx fy
              refine ⟨F + 3, ?_⟩
              have hfx' := eval_mono (Nat.le_max_left fx fy) hfx
              have hfy' := eval_mono (Nat.le_max_right fx fy) hfy
              dsimp only [F]
              simp [Spec.Term.appList, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
                NatOp.constName, Spec.binary, hfx', hfy', Spec.numeral, hle, hb_le]
              exact hab_le
            all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.1⟩, hr1.closed⟩)
          all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.closed⟩, hr1.closed⟩)
        case shiftLeft =>
          cases hv0 : args[0]'h0 <;> simp only [hv0] at heval hr0
          case nat a =>
            unfold ValRep at hr0
            cases hv1 : args[1]'h1 <;> simp only [hv1] at heval hr1
            case nat b =>
              unfold ValRep at hr1
              simp at heval
              obtain ⟨⟨⟨_, hb_le⟩, hab_le⟩, hchk⟩ := heval
              refine checkNum_sound ⟨⟨trivial, hr0.1⟩, hr1.1⟩ hchk fun hle => ?_
              obtain ⟨fx, hfx⟩ := hr0.2
              obtain ⟨fy, hfy⟩ := hr1.2
              let F := max fx fy
              refine ⟨F + 3, ?_⟩
              have hfx' := eval_mono (Nat.le_max_left fx fy) hfx
              have hfy' := eval_mono (Nat.le_max_right fx fy) hfy
              dsimp only [F]
              simp [Spec.Term.appList, Spec.eval, Spec.step, Spec.constant, Spec.primitive?,
                NatOp.constName, Spec.binary, hfx', hfy', Spec.numeral, hle, hb_le]
              exact hab_le
            all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.1⟩, hr1.closed⟩)
          all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.closed⟩, hr1.closed⟩)
        all_goals
          cases hv0 : args[0]'h0 <;> simp only [hv0] at heval hr0
          case nat a =>
            unfold ValRep at hr0
            cases hv1 : args[1]'h1 <;> simp only [hv1] at heval hr1
            case nat b =>
              unfold ValRep at hr1
              first
                | exact bin_num (fun _ => rfl) hr0.2 hr1.2 heval
                | (simp only [Option.some.injEq] at heval; subst heval; exact bin_bool (fun _ => rfl) hr0.2 hr1.2)
            all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.1⟩, hr1.closed⟩)
          all_goals (simp at heval; subst heval; exact of_stuck ⟨⟨trivial, hr0.closed⟩, hr1.closed⟩)
    · cases op <;> try (exact False.elim (hsucc rfl))
      all_goals
        dsimp only at heval
        simp only [hsz, Bool.false_eq_true, dite_false, Option.some.injEq] at heval
        subst heval
        exact of_stuck (Spec.Term.Closed.appList trivial hargs.closed_terms)

end ValRep

/-! ## `CacheExt`, `CompiledDecl`, `Cache.Valid`, `CodeValid`, and `execute_sound` -/

def CacheExt (c₁ c₂ : Cache) : Prop :=
  ∀ idx d, c₁.getDecl? idx = some d → c₂.getDecl? idx = some d

namespace CacheExt

theorem refl (c : Cache) : CacheExt c c := fun _ _ h => h

theorem trans {c₁ c₂ c₃ : Cache} (h₁₂ : CacheExt c₁ c₂) (h₂₃ : CacheExt c₂ c₃) :
    CacheExt c₁ c₃ := fun idx d h => h₂₃ idx d (h₁₂ idx d h)

theorem markStdInit (c : Cache) : CacheExt c c.markStdInit := fun _ _ h => h

theorem markStdScalar (c : Cache) : CacheExt c c.markStdScalar := fun _ _ h => h

theorem markStdArray (c : Cache) : CacheExt c c.markStdArray := fun _ _ h => h

theorem addUnknown (c : Cache) (n : Name) : CacheExt c (c.addUnknown n) := fun _ _ h => h

theorem addDecl {c : Cache} (hwf : c.decls.WF) (n : Name) (d : Decl) :
    CacheExt c (c.addDecl n d).2 := by
  intro idx d₀ hget
  unfold Cache.getDecl? at hget ⊢
  unfold Cache.addDecl
  dsimp only
  rw [PArray.get?_eq hwf] at hget
  rw [PArray.get?_eq (PArray.wf_push hwf), PArray.toList_push hwf]
  have hlt : idx < c.decls.toList.length := by
    by_cases h : idx < c.decls.toList.length
    · exact h
    · simp [List.getElem?_eq_none (by omega : c.decls.toList.length ≤ idx)] at hget
  rwa [List.getElem?_append_left hlt]

theorem addDecls {c : Cache} (hwf : c.decls.WF) (ds : List (Name × Decl)) :
    CacheExt c (c.addDecls ds) := by
  induction ds generalizing c with
  | nil => exact refl c
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    exact (addDecl hwf n d).trans (ih (PArray.wf_push hwf))

end CacheExt

def DeclStepOk (cfg : Run.Config) (k : Nat) (d : Decl) : Prop :=
  ∀ (j : Nat) (_hj : j < k)
    (W : Array Spec.Term) (argVals : Array Value) (argTerms : List Spec.Term),
    argVals.size = d.arity →
    EnvRep cfg j W argVals argTerms →
    ∀ (depth : Nat) (s : State) (_hs : s.steps ≤ j) (r : Run.StepResult s.steps),
      HeapOk cfg j W s.heap →
      Run.eval cfg depth d.code argVals s = some r →
      ∃ W', WorldExt W W' ∧
        HeapOk cfg r.state.steps W' r.state.heap ∧
        ValRep cfg r.state.steps W' r.val
          (Spec.Term.appList (.const d.name d.numLevels) argTerms)

def AllDeclsOk (cfg : Run.Config) (k : Nat) : Prop :=
  ∀ idx d, cfg.cache.getDecl? idx = some d → DeclStepOk cfg k d

theorem AllDeclsOk.mono {cfg : Run.Config} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (h : AllDeclsOk cfg k₂) : AllDeclsOk cfg k₁ :=
  fun idx d hget j hj => h idx d hget j (Nat.lt_of_lt_of_le hj hle)

def CompiledDecl (env : Decls) (maxBytes : Nat) (cache : Cache) (d : Decl) : Prop :=
  ∀ (cfg : Run.Config),
    cfg.env = env → cfg.maxBytes = maxBytes →
    Compare.checkStdInit env = true →
    CacheExt cache cfg.cache →
    ∀ (k : Nat), AllDeclsOk cfg k → DeclStepOk cfg (k + 1) d

theorem CompiledDecl.mono_cache {env : Decls} {maxBytes : Nat} {c₁ c₂ : Cache} {d : Decl}
    (hext : CacheExt c₁ c₂) (hd : CompiledDecl env maxBytes c₁ d) :
    CompiledDecl env maxBytes c₂ d :=
  fun cfg henv hmb hstd hc => hd cfg henv hmb hstd (hext.trans hc)

namespace Cache

def CoreValid (env : Decls) (maxBytes : Nat) (cache : Cache) : Prop :=
  cache.decls.WF ∧
  (cache.stdInit = true → Compare.checkStdInit env = true) ∧
  ∀ idx d, cache.getDecl? idx = some d → CompiledDecl env maxBytes cache d

theorem coreValid_empty (env : Decls) (maxBytes : Nat) : CoreValid env maxBytes Cache.empty := by
  refine ⟨PArray.wf_empty, fun h => by simp [Cache.empty] at h, fun idx d hget => ?_⟩
  unfold Cache.empty Cache.getDecl? at hget
  rw [PArray.get?_eq PArray.wf_empty] at hget
  simp [PArray.empty, PArray.toList, PNode.toList] at hget

theorem coreValid_markStdInit {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) (hStd : Compare.checkStdInit env = true) :
    CoreValid env maxBytes cache.markStdInit :=
  ⟨h.1, fun _ => hStd, fun idx d hget => (h.2.2 idx d hget).mono_cache (CacheExt.markStdInit cache)⟩

theorem coreValid_markStdScalar {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) :
    CoreValid env maxBytes cache.markStdScalar :=
  ⟨h.1, h.2.1, fun idx d hget => (h.2.2 idx d hget).mono_cache (CacheExt.markStdScalar cache)⟩

theorem coreValid_markStdArray {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) :
    CoreValid env maxBytes cache.markStdArray :=
  ⟨h.1, h.2.1, fun idx d hget => (h.2.2 idx d hget).mono_cache (CacheExt.markStdArray cache)⟩

theorem coreValid_addUnknown {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) (n : Name) :
    CoreValid env maxBytes (cache.addUnknown n) :=
  ⟨h.1, h.2.1, fun idx d hget => (h.2.2 idx d hget).mono_cache (CacheExt.addUnknown cache n)⟩

theorem coreValid_addDecl {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) (n : Name) (d : Decl)
    (hd : CompiledDecl env maxBytes (cache.addDecl n d).2 d) :
    CoreValid env maxBytes (cache.addDecl n d).2 := by
  have hext : CacheExt cache (cache.addDecl n d).2 := CacheExt.addDecl h.1 n d
  refine ⟨PArray.wf_push h.1, h.2.1, fun idx d' hget => ?_⟩
  unfold Cache.getDecl? Cache.addDecl at hget
  dsimp only at hget
  rw [PArray.get?_eq (PArray.wf_push h.1), PArray.toList_push h.1] at hget
  by_cases hlt : idx < cache.decls.toList.length
  · rw [List.getElem?_append_left hlt, ← PArray.get?_eq h.1] at hget
    exact (h.2.2 idx d' hget).mono_cache hext
  · by_cases heq : idx = cache.decls.toList.length
    · subst heq
      simp at hget; subst hget; exact hd
    · have hge : (cache.decls.toList ++ [d]).length ≤ idx := by simp; omega
      rw [List.getElem?_eq_none hge] at hget
      contradiction

theorem wf_addDecls {c : Cache} (hwf : c.decls.WF) (ds : List (Name × Decl)) :
    (c.addDecls ds).decls.WF := by
  induction ds generalizing c with
  | nil => exact hwf
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    exact ih (PArray.wf_push hwf)

theorem toList_addDecls {c : Cache} (hwf : c.decls.WF) (ds : List (Name × Decl)) :
    (c.addDecls ds).decls.toList = c.decls.toList ++ ds.map Prod.snd := by
  induction ds generalizing c with
  | nil => simp [Cache.addDecls]
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    rw [Cache.addDecls, ih (PArray.wf_push hwf)]
    unfold Cache.addDecl
    dsimp only
    rw [PArray.toList_push hwf, List.append_assoc]
    rfl

theorem stdInit_addDecls (c : Cache) (ds : List (Name × Decl)) :
    (c.addDecls ds).stdInit = c.stdInit := by
  induction ds generalizing c with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    exact ih _

theorem stdScalar_addDecls (c : Cache) (ds : List (Name × Decl)) :
    (c.addDecls ds).stdScalar = c.stdScalar := by
  induction ds generalizing c with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    exact ih _

theorem stdArray_addDecls (c : Cache) (ds : List (Name × Decl)) :
    (c.addDecls ds).stdArray = c.stdArray := by
  induction ds generalizing c with
  | nil => rfl
  | cons p ds ih =>
    rcases p with ⟨n, d⟩
    exact ih _

theorem addDecls_getDecl? {c : Cache} (hwf : c.decls.WF) (ds : List (Name × Decl))
    {j : Nat} (hj : j < ds.length) :
    (c.addDecls ds).getDecl? (c.decls.size + j) = some ds[j].2 := by
  unfold Cache.getDecl?
  rw [PArray.get?_eq (wf_addDecls hwf ds), toList_addDecls hwf ds, PArray.size_eq hwf]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp [Nat.add_sub_cancel_left, hj]

theorem coreValid_addDecls {env : Decls} {maxBytes : Nat} {cache : Cache}
    (h : CoreValid env maxBytes cache) (ds : List (Name × Decl))
    (hds : ∀ p ∈ ds, CompiledDecl env maxBytes (cache.addDecls ds) p.2) :
    CoreValid env maxBytes (cache.addDecls ds) := by
  have hwf' := wf_addDecls h.1 ds
  have hext := CacheExt.addDecls h.1 ds
  refine ⟨hwf', fun hsi => h.2.1 (by rwa [stdInit_addDecls] at hsi), fun idx d' hget => ?_⟩
  unfold Cache.getDecl? at hget
  rw [PArray.get?_eq hwf', toList_addDecls h.1 ds] at hget
  by_cases hlt : idx < cache.decls.toList.length
  · rw [List.getElem?_append_left hlt, ← PArray.get?_eq h.1] at hget
    exact (h.2.2 idx d' hget).mono_cache hext
  · have hge : cache.decls.toList.length ≤ idx := by omega
    rw [List.getElem?_append_right hge] at hget
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
    exact hds p hp

theorem allDeclsOk_of_coreValid {cfg : Run.Config}
    (hStd : Compare.checkStdInit cfg.env = true)
    (hValid : CoreValid cfg.env cfg.maxBytes cfg.cache) :
    ∀ k, AllDeclsOk cfg k := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hj; omega
  | succ k ih =>
    intro idx d hget
    exact hValid.2.2 idx d hget cfg rfl rfl hStd (CacheExt.refl cfg.cache) k ih

end Cache

def CodeValid (env : Decls) (maxBytes : Nat) (cache : Cache)
    (code : Code) (termEnv : List Spec.Term) (t : Spec.Term) : Prop :=
  (∀ x ∈ termEnv, Spec.Term.Closed x) →
  Spec.Term.Closed t ∧
  ∀ (cfg : Run.Config),
    cfg.env = env → cfg.maxBytes = maxBytes →
    Compare.checkStdInit env = true →
    CacheExt cache cfg.cache →
    ∀ (k : Nat), AllDeclsOk cfg k →
    ∀ (W : Array Spec.Term) (valEnv : Array Value),
      EnvRep cfg k W valEnv termEnv →
      ∀ (depth : Nat) (s : State) (_hs : s.steps ≤ k) (r : Run.StepResult s.steps),
        HeapOk cfg k W s.heap →
        Run.eval cfg depth code valEnv s = some r →
        ∃ W', WorldExt W W' ∧
          HeapOk cfg r.state.steps W' r.state.heap ∧
          ValRep cfg r.state.steps W' r.val t

namespace ValRep

theorem codeValid_mono_cache {env : Decls} {maxBytes : Nat} {c₁ c₂ : Cache}
    {code : Code} {termEnv : List Spec.Term} {t : Spec.Term}
    (hext : CacheExt c₁ c₂) (hc : CodeValid env maxBytes c₁ code termEnv t) :
    CodeValid env maxBytes c₂ code termEnv t := by
  intro hclosed
  obtain ⟨htc, hrun⟩ := hc hclosed
  exact ⟨htc, fun cfg henv hmb hstd hce => hrun cfg henv hmb hstd (hext.trans hce)⟩

theorem codeValid_of_reducesTo {env : Decls} {maxBytes : Nat} {cache : Cache}
    {code : Code} {termEnv : List Spec.Term} {t' t : Spec.Term}
    (hr : (∀ x ∈ termEnv, Spec.Term.Closed x) → ReducesTo env maxBytes t' t)
    (hc : CodeValid env maxBytes cache code termEnv t) :
    CodeValid env maxBytes cache code termEnv t' := by
  intro hclosed
  have hr' := hr hclosed
  obtain ⟨_, hrun⟩ := hc hclosed
  refine ⟨hr'.closed_lhs, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  obtain ⟨W', hw', hh', hv'⟩ := hrun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev
  subst henv hmb
  exact ⟨W', hw', hh', of_reducesTo hr' hv'⟩

theorem codeValid_natLit {env : Decls} {maxBytes : Nat} {cache : Cache}
    {termEnv : List Spec.Term} (n : Nat) :
    CodeValid env maxBytes cache (.val (.nat n)) termEnv (.lit (.natVal n)) := by
  intro _
  refine ⟨trivial, fun cfg _ _ _ _ k _ W valEnv _ depth s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh, of_nat trivial ⟨1, rfl⟩⟩

theorem codeValid_val {env : Decls} {maxBytes : Nat} {cache : Cache}
    {v : Value} {termEnv : List Spec.Term} {t : Spec.Term}
    (ht : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed t)
    (hv : (∀ x ∈ termEnv, Spec.Term.Closed x) →
      Compare.checkStdInit env = true →
      ∀ (cfg : Run.Config), cfg.env = env → cfg.maxBytes = maxBytes →
      ∀ (k : Nat) (W : Array Spec.Term), ValRep cfg k W v t) :
    CodeValid env maxBytes cache (.val v) termEnv t := by
  intro hclosed
  refine ⟨ht hclosed, fun cfg henv hmb hstd _ k _ W _ _ _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh,
    hv hclosed hstd cfg henv hmb s.steps W⟩

theorem codeValid_erased {env : Decls} {maxBytes : Nat} {cache : Cache}
    {termEnv : List Spec.Term} {t : Spec.Term}
    (ht : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed t) :
    CodeValid env maxBytes cache .erased termEnv t := by
  intro hclosed
  refine ⟨ht hclosed, fun cfg _ _ _ _ k _ W _ _ _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh, of_erased (ht hclosed)⟩

theorem codeValid_stuck {env : Decls} {maxBytes : Nat} {cache : Cache}
    {termEnv : List Spec.Term} {t : Spec.Term} (reason : Name)
    (ht : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed t) :
    CodeValid env maxBytes cache (.stuck reason) termEnv t := by
  intro hclosed
  refine ⟨ht hclosed, fun cfg _ _ _ _ k _ W _ _ _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh, of_stuck (ht hclosed)⟩

theorem codeValid_var {env : Decls} {maxBytes : Nat} {cache : Cache}
    {termEnv : List Spec.Term} (idx : Nat) (hidx : idx < termEnv.length) :
    CodeValid env maxBytes cache (.var idx) termEnv termEnv[idx] := by
  intro hclosed
  have htc : Spec.Term.Closed termEnv[idx] := hclosed _ (List.getElem_mem hidx)
  refine ⟨htc, fun cfg _ _ _ _ k _ W valEnv henvRep _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  have hv_lt : idx < valEnv.size := by have := henvRep.1; omega
  simp only [Array.getElem?_eq_getElem hv_lt, Option.some.injEq] at hev
  subst hev
  exact ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh, mono_steps hs (henvRep.2 idx hv_lt hidx)⟩

theorem codeValid_letE {env : Decls} {maxBytes : Nat} {cache : Cache}
    {val body : Code} {termEnv : List Spec.Term} {tVal tBody : Spec.Term}
    (hBodyClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.ClosedAt 1 tBody)
    (hVal : CodeValid env maxBytes cache val termEnv tVal)
    (hBody : CodeValid env maxBytes cache body (termEnv ++ [tVal]) (Spec.subst tBody tVal)) :
    CodeValid env maxBytes cache (.letE val body) termEnv (.letE tVal tBody) := by
  intro hclosed
  obtain ⟨htVal, hrunVal⟩ := hVal hclosed
  have hclosed' : ∀ x ∈ termEnv ++ [tVal], Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hclosed x h1
    · rcases List.mem_singleton.mp h2 with rfl; exact htVal
  obtain ⟨_, hrunBody⟩ := hBody hclosed'
  have htBody1 := hBodyClosed hclosed
  refine ⟨⟨htVal, htBody1⟩, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases hev₁ : Run.eval cfg depth' val valEnv s with
    | none => simp [hev₁] at hev
    | some r₁ =>
      simp only [hev₁] at hev
      obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
        hrunVal cfg henv hmb hstd hce k hall W valEnv henvRep depth' s hs r₁ hh hev₁
      cases hev₂ : Run.eval cfg (depth' + 1) body (valEnv.push r₁.val) r₁.state with
      | none => simp [hev₂] at hev
      | some r₂ =>
        simp only [hev₂, Option.some.injEq] at hev
        subst hev
        have hr₁_k : r₁.state.steps ≤ k := Nat.le_trans r₁.le hs
        have hall₁ : AllDeclsOk cfg r₁.state.steps := hall.mono hr₁_k
        have henv₁ : EnvRep cfg r₁.state.steps W₁ (valEnv.push r₁.val) (termEnv ++ [tVal]) :=
          (((henvRep.mono_steps hr₁_k).mono_world hw₁).push hv₁)
        obtain ⟨W₂, hw₂, hh₂, hv₂⟩ :=
          hrunBody cfg henv hmb hstd hce r₁.state.steps hall₁ W₁ (valEnv.push r₁.val)
            henv₁ (depth' + 1) r₁.state (Nat.le_refl _) r₂ hh₁ hev₂
        subst henv hmb
        exact ⟨W₂, hw₁.trans hw₂, hh₂, of_reducesTo (ReducesTo.letE htVal htBody1) hv₂⟩

theorem heapOk_push_uneval {env : Decls} {maxBytes : Nat} {cache : Cache}
    {code : Code} {termEnv : List Spec.Term} {t : Spec.Term}
    (hclosed : ∀ x ∈ termEnv, Spec.Term.Closed x)
    (hCode : CodeValid env maxBytes cache code termEnv t)
    {cfg : Run.Config} (henv : cfg.env = env) (hmb : cfg.maxBytes = maxBytes)
    (hstd : Compare.checkStdInit env = true) (hce : CacheExt cache cfg.cache)
    {k : Nat} (hall : AllDeclsOk cfg k)
    {W : Array Spec.Term} {valEnv : Array Value} {heap : Array ThunkCell}
    (henvRep : EnvRep cfg k W valEnv termEnv)
    (hh : HeapOk cfg k W heap) :
    WorldExt W (W.push t) ∧
      HeapOk cfg k (W.push t) (heap.push (.uneval code valEnv)) ∧
      ValRep cfg k (W.push t) (.thunk heap.size) t := by
  obtain ⟨htc, hrun⟩ := hCode hclosed
  unfold HeapOk at hh
  obtain ⟨hsz, hwc, hcells⟩ := hh
  let hw' : WorldExt W (W.push t) := WorldExt.push W t
  refine ⟨hw', ?_, ?_⟩
  · unfold HeapOk
    refine ⟨by simp [hsz], fun i hi => ?_, fun addr ha hwa => ?_⟩
    · by_cases hlt : i < W.size
      · rw [Array.getElem_push_lt hlt]; exact hwc i hlt
      · have heq : i = W.size := by simp at hi; omega
        subst heq; simp [Array.getElem_push_eq, htc]
    · by_cases hlt : addr < heap.size
      · have hlt_w : addr < W.size := by omega
        simp only [Array.getElem_push_lt hlt, Array.getElem_push_lt hlt_w]
        have hcell := hcells addr hlt hlt_w
        cases hc_eq : heap[addr] with
        | uneval _ _ =>
          rw [hc_eq] at hcell; dsimp only at hcell ⊢
          intro j hj W'' hw''; exact hcell j hj W'' (hw'.trans hw'')
        | blackhole => trivial
        | val _ =>
          rw [hc_eq] at hcell; dsimp only at hcell ⊢
          exact mono_world hw' hcell
      · have heq : addr = heap.size := by simp at ha; omega
        subst heq
        rw [Array.getElem_push_eq]
        simp only [hsz, Array.getElem_push_eq]
        intro j hj W'' hw'' depth₂ s₂ hs₂ r₂ hh₂ hev₂
        have henv_j : EnvRep cfg j W'' valEnv termEnv :=
          (henvRep.mono_steps (Nat.le_of_lt hj)).mono_world (hw'.trans hw'')
        have hall_j : AllDeclsOk cfg j := hall.mono (Nat.le_of_lt hj)
        exact hrun cfg henv hmb hstd hce j hall_j W'' valEnv henv_j depth₂ s₂ hs₂ r₂ hh₂ hev₂
  · unfold ValRep
    refine ⟨t, ?_, ?_⟩
    · simp [hsz]
    · subst henv hmb; exact ReducesTo.refl htc

theorem codeValid_delay {env : Decls} {maxBytes : Nat} {cache : Cache}
    {body : Code} {termEnv : List Spec.Term} {t : Spec.Term}
    (hBody : CodeValid env maxBytes cache body termEnv t) :
    CodeValid env maxBytes cache (.delay body) termEnv t := by
  intro hclosed
  obtain ⟨htc, _⟩ := hBody hclosed
  refine ⟨htc, fun cfg henv hmb hstd hce k hall W valEnv henvRep _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  obtain ⟨hw', hh', hv'⟩ := heapOk_push_uneval hclosed hBody henv hmb hstd hce
    (hall.mono hs) (henvRep.mono_steps hs) (heapOk_mono_steps hs hh)
  exact ⟨W.push t, hw', hh', hv'⟩

theorem closedAt_of_subst {d : Nat} {t x : Spec.Term}
    (h : Spec.Term.ClosedAt d (Spec.subst t x d)) :
    Spec.Term.ClosedAt (d + 1) t := by
  induction t generalizing d with
  | var i =>
    simp only [Spec.subst] at h
    by_cases heq : i = d
    · dsimp [Spec.Term.ClosedAt]; omega
    · have hne : (i == d) = false := beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ite_false] at h
      dsimp [Spec.Term.ClosedAt] at h ⊢; omega
  | app f a ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam b ih => exact ih h
  | letE a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | pi _ a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | proj _ _ e ih => exact ih h
  | _ => trivial

theorem codeValid_closure {env : Decls} {maxBytes : Nat} {cache : Cache}
    {arity : Nat} {body : Code} {termEnv : List Spec.Term} {t : Spec.Term}
    (har : 0 < arity)
    (htc : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed t)
    (hBody : ∀ (argTerms : List Spec.Term),
      argTerms.length = arity →
      (∀ x ∈ argTerms, Spec.Term.Closed x) →
      CodeValid env maxBytes cache body (termEnv ++ argTerms) (Spec.Term.appList t argTerms)) :
    CodeValid env maxBytes cache (.closure arity body) termEnv t := by
  intro hclosed
  have ht := htc hclosed
  refine ⟨ht, fun cfg henv hmb hstd hce k hall W valEnv henvRep _ s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  simp only [Option.some.injEq] at hev
  subst hev
  refine ⟨W, WorldExt.refl W, heapOk_mono_steps hs hh, ?_⟩
  unfold ValRep
  refine ⟨ht, har, fun j hj W' hw' argVals argTerms hsz hlen hargs depth₂ s₂ hs₂ r₂ hh₂ hev₂ => ?_⟩
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hargs i (by omega) hi).closed
  have hclosedAll : ∀ x ∈ termEnv ++ argTerms, Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hclosed x h1
    · exact hclosedArgs x h2
  obtain ⟨_, hrunBody⟩ := hBody argTerms hlen hclosedArgs hclosedAll
  have henv_j : EnvRep cfg j W' valEnv termEnv :=
    (henvRep.mono_steps (Nat.le_trans (Nat.le_of_lt hj) hs)).mono_world hw'
  have hargs_j : EnvRep cfg j W' argVals argTerms :=
    ⟨hsz.trans hlen.symm, fun i hvi hti => hargs i hvi hti⟩
  have hall_j : AllDeclsOk cfg j := hall.mono (Nat.le_trans (Nat.le_of_lt hj) hs)
  exact hrunBody cfg henv hmb hstd hce j hall_j W' (valEnv ++ argVals)
    (henv_j.append hargs_j) depth₂ s₂ hs₂ r₂ hh₂ hev₂

theorem codeValid_lam1 {env : Decls} {maxBytes : Nat} {cache : Cache}
    {body : Code} {termEnv : List Spec.Term} {b : Spec.Term}
    (hBody : ∀ (tArg : Spec.Term), Spec.Term.Closed tArg →
      CodeValid env maxBytes cache body (termEnv ++ [tArg]) (Spec.subst b tArg)) :
    CodeValid env maxBytes cache (.closure 1 body) termEnv (.lam b) := by
  have hb1 : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.ClosedAt 1 b := by
    intro hclosed
    have hclosed0 : ∀ x ∈ termEnv ++ [.lit (.natVal 0)], Spec.Term.Closed x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hclosed x h1
      · rcases List.mem_singleton.mp h2 with rfl; trivial
    exact closedAt_of_subst ((hBody (.lit (.natVal 0)) trivial hclosed0).1)
  refine codeValid_closure Nat.zero_lt_one hb1 ?_
  intro argTerms hlen hclosedArgs
  match argTerms, hlen with
  | [tArg], _ =>
    have hcArg : Spec.Term.Closed tArg := hclosedArgs tArg List.mem_cons_self
    refine codeValid_of_reducesTo (fun hall => ?_) (hBody tArg hcArg)
    have hclosedEnv : ∀ x ∈ termEnv, Spec.Term.Closed x :=
      fun x hx => hall x (List.mem_append_left _ hx)
    exact ReducesTo.beta (hb1 hclosedEnv) hcArg

theorem evalArgs_sound {cfg : Run.Config}
    (hStd : Compare.checkStdInit cfg.env = true)
    {cache : Cache} (hce : CacheExt cache cfg.cache)
    {termEnv : List Spec.Term} (hclosed : ∀ x ∈ termEnv, Spec.Term.Closed x)
    {cs : Array Code} {argTerms : List Spec.Term} (hlen : argTerms.length = cs.size)
    (hcs : ∀ (j : Nat) (hj : j < cs.size),
      CodeValid cfg.env cfg.maxBytes cache cs[j] termEnv (argTerms[j]'(by omega))) :
    ∀ (i : Nat) (_hi : i ≤ cs.size)
      {depth : Nat} {forceEach : Bool} {W : Array Spec.Term}
      {acc : Array Value} {accTerms : List Spec.Term} {valEnv : Array Value}
      {s s' : State} {res : Array Value} {hle : s'.steps ≤ s.steps},
      AllDeclsOk cfg s.steps →
      EnvRep cfg s.steps W valEnv termEnv →
      EnvRep cfg s.steps W acc accTerms →
      HeapOk cfg s.steps W s.heap →
      Run.evalArgs cfg depth forceEach cs i acc valEnv s = some ⟨(res, s'), hle⟩ →
      ∃ W', WorldExt W W' ∧
        HeapOk cfg s'.steps W' s'.heap ∧
        EnvRep cfg s'.steps W' res (accTerms ++ argTerms.drop i) := by
  intro i
  induction hrem : cs.size - i using Nat.strongRecOn generalizing i with
  | ind rem ih =>
    intro hi depth forceEach W acc accTerms valEnv s s' res hle hall henvRep hacc hh heva
    unfold Run.evalArgs at heva
    by_cases hlt : i < cs.size
    · simp only [hlt, dite_true] at heva
      cases hev₁ : Run.eval cfg depth cs[i] valEnv s with
      | none => simp [hev₁] at heva
      | some r₁ =>
        simp only [hev₁] at heva
        obtain ⟨_, hrun_i⟩ := hcs i hlt hclosed
        obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
          hrun_i cfg rfl rfl hStd hce s.steps hall W valEnv henvRep depth s (Nat.le_refl _) r₁ hh hev₁
        have hdrop_eq : argTerms.drop i = (argTerms[i]'(by omega)) :: argTerms.drop (i + 1) :=
          List.drop_eq_getElem_cons (by omega)
        by_cases hfe : forceEach = true
        · simp only [hfe, ite_true] at heva
          cases hforce : Run.force cfg depth r₁.val r₁.state with
          | none => simp [hforce] at heva
          | some r₂ =>
            simp only [hforce] at heva
            obtain ⟨W₂, hw₂, hh₂, hv₂, _⟩ := force_sound rfl hv₁ hh₁ hforce
            cases hrec : Run.evalArgs cfg depth true cs (i + 1) (acc.push r₂.val) valEnv r₂.state with
            | none => simp [hrec] at heva
            | some rrec =>
              simp only [hrec, Option.some.injEq] at heva
              have hres_eq : rrec.1.1 = res := congrArg (·.1.1) heva
              have hs'_eq : rrec.1.2 = s' := congrArg (·.1.2) heva
              rcases rrec with ⟨⟨res₀, s₀⟩, hle₀⟩
              dsimp at hres_eq hs'_eq; subst hres_eq hs'_eq
              have hr₂_s : r₂.state.steps ≤ s.steps := Nat.le_trans r₂.le r₁.le
              have hw₀₂ : WorldExt W W₂ := hw₁.trans hw₂
              have hacc₂ : EnvRep cfg r₂.state.steps W₂ (acc.push r₂.val) (accTerms ++ [argTerms[i]'(by omega)]) :=
                ((hacc.mono_steps hr₂_s).mono_world hw₀₂).push hv₂
              have henv₂ : EnvRep cfg r₂.state.steps W₂ valEnv termEnv :=
                (henvRep.mono_steps hr₂_s).mono_world hw₀₂
              obtain ⟨W₃, hw₃, hh₃, hres_rep⟩ :=
                ih (cs.size - (i + 1)) (by omega) (i + 1) rfl (by omega)
                  (hall.mono hr₂_s) henv₂ hacc₂ hh₂ hrec
              rw [List.append_assoc, List.singleton_append, ← hdrop_eq] at hres_rep
              exact ⟨W₃, hw₀₂.trans hw₃, hh₃, hres_rep⟩
        · simp only [hfe, Bool.false_eq_true, ite_false] at heva
          cases hrec : Run.evalArgs cfg depth false cs (i + 1) (acc.push r₁.val) valEnv r₁.state with
          | none => simp [hrec] at heva
          | some rrec =>
            simp only [hrec, Option.some.injEq] at heva
            have hres_eq : rrec.1.1 = res := congrArg (·.1.1) heva
            have hs'_eq : rrec.1.2 = s' := congrArg (·.1.2) heva
            rcases rrec with ⟨⟨res₀, s₀⟩, hle₀⟩
            dsimp at hres_eq hs'_eq; subst hres_eq hs'_eq
            have hacc₁ : EnvRep cfg r₁.state.steps W₁ (acc.push r₁.val) (accTerms ++ [argTerms[i]'(by omega)]) :=
              ((hacc.mono_steps r₁.le).mono_world hw₁).push hv₁
            have henv₁ : EnvRep cfg r₁.state.steps W₁ valEnv termEnv :=
              (henvRep.mono_steps r₁.le).mono_world hw₁
            obtain ⟨W₃, hw₃, hh₃, hres_rep⟩ :=
              ih (cs.size - (i + 1)) (by omega) (i + 1) rfl (by omega)
                (hall.mono r₁.le) henv₁ hacc₁ hh₁ hrec
            rw [List.append_assoc, List.singleton_append, ← hdrop_eq] at hres_rep
            exact ⟨W₃, hw₁.trans hw₃, hh₃, hres_rep⟩
    · simp only [hlt, dite_false, Option.some.injEq] at heva
      have hres_eq : acc = res := congrArg (·.1.1) heva
      have hs'_eq : s = s' := congrArg (·.1.2) heva
      subst hres_eq hs'_eq
      have heq_sz : i = cs.size := by omega
      have hdrop_nil : argTerms.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop_nil, List.append_nil]
      exact ⟨W, WorldExt.refl W, hh, hacc⟩

theorem codeValid_app {env : Decls} {maxBytes : Nat} {cache : Cache}
    {fn : Code} {args : Array Code} {termEnv argTerms : List Spec.Term} {tFn : Spec.Term}
    (hlen : argTerms.length = args.size)
    (hFn : CodeValid env maxBytes cache fn termEnv tFn)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega))) :
    CodeValid env maxBytes cache (.app fn args) termEnv (Spec.Term.appList tFn argTerms) := by
  intro hclosed
  obtain ⟨htFn, hrunFn⟩ := hFn hclosed
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by omega) hclosed).1
  refine ⟨Spec.Term.Closed.appList htFn hclosedArgs,
    fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases hevf : Run.eval cfg depth' fn valEnv s with
    | none => simp [hevf] at hev
    | some rf =>
      simp only [hevf] at hev
      obtain ⟨W₁, hw₁, hh₁, hrf⟩ :=
        hrunFn cfg rfl rfl hstd hce k hall W valEnv henvRep depth' s hs rf hh hevf
      cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv rf.state with
      | none => simp [heva] at hev
      | some rargs =>
        rcases rargs with ⟨⟨argVals, s₁⟩, hle₁⟩
        rw [Array.mkEmpty_eq, heva] at hev
        dsimp only at hev
        have hrf_k : rf.state.steps ≤ k := Nat.le_trans rf.le hs
        obtain ⟨W₂, hw₂, hh₂, hargRep⟩ :=
          evalArgs_sound hstd hce hclosed hlen hArgs 0 (Nat.zero_le _)
            (accTerms := []) (hall.mono hrf_k)
            ((henvRep.mono_steps hrf_k).mono_world hw₁)
            EnvRep.nil hh₁ heva
        change EnvRep _ _ _ _ argTerms at hargRep
        cases happ : Run.apply cfg (depth' + 1) rf.val argVals s₁ with
        | none => simp [happ] at hev
        | some r₂ =>
          simp only [happ, Option.some.injEq] at hev
          subst hev
          obtain ⟨W₃, hw₃, hh₃, hv₃⟩ :=
            apply_sound rfl (mono_world hw₂ (mono_steps hle₁ hrf)) hargRep hh₂ happ
          exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, hv₃⟩

theorem codeValid_app1 {env : Decls} {maxBytes : Nat} {cache : Cache}
    {fn arg : Code} {termEnv : List Spec.Term} {tFn tArg : Spec.Term}
    (hFn : CodeValid env maxBytes cache fn termEnv tFn)
    (hArg : CodeValid env maxBytes cache arg termEnv tArg) :
    CodeValid env maxBytes cache (.app fn #[arg]) termEnv (.app tFn tArg) := by
  refine codeValid_app (argTerms := [tArg]) rfl hFn fun i hi => ?_
  have h0 : i = 0 := by simp at hi; omega
  subst h0; exact hArg

theorem codeValid_call {env : Decls} {maxBytes : Nat} {cache : Cache}
    {declIdx : Nat} {d : Decl} {args : Array Code} {termEnv argTerms : List Spec.Term}
    (hDecl : cache.getDecl? declIdx = some d)
    (hlen : argTerms.length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega))) :
    CodeValid env maxBytes cache (.call declIdx args) termEnv
      (Spec.Term.appList (.const d.name d.numLevels) argTerms) := by
  intro hclosed
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by omega) hclosed).1
  have hclosedGoal : Spec.Term.Closed (Spec.Term.appList (.const d.name d.numLevels) argTerms) :=
    Spec.Term.Closed.appList trivial hclosedArgs
  refine ⟨hclosedGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨argVals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hargRep⟩ :=
        evalArgs_sound hstd hce hclosed hlen hArgs 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ argTerms at hargRep
      have hget_cfg : cfg.cache.getDecl? declIdx = some d := hce declIdx d hDecl
      simp only [hget_cfg] at hev
      have hd_ok : DeclStepOk cfg s₁.steps d :=
        (hall.mono (Nat.le_trans hle₁ hs)) declIdx d hget_cfg
      by_cases har0 : (d.arity == 0) = true
      · simp only [har0, ite_true] at hev
        have har_eq0 : d.arity = 0 := beq_iff_eq.mp har0
        cases htick : Run.tick? s₁ with
        | none => simp [htick] at hev
        | some s₂_sub =>
          rcases s₂_sub with ⟨s₂, hlt⟩
          simp only [htick] at hev
          have hh₂ : HeapOk cfg s₂.steps W₁ s₂.heap := by
            rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hh₁
          cases hevd : Run.eval cfg depth' d.code #[] s₂ with
          | none => simp [hevd] at hev
          | some r₁ =>
            simp only [hevd] at hev
            obtain ⟨W₂, hw₂, hh_r₁, hv_r₁⟩ :=
              hd_ok s₂.steps hlt W₁ #[] [] har_eq0.symm EnvRep.nil depth' s₂ (Nat.le_refl _) r₁ hh₂ hevd
            simp only [Spec.Term.appList_nil] at hv_r₁
            by_cases hemp : argVals.isEmpty = true
            · simp only [hemp, ite_true, Option.some.injEq] at hev
              subst hev
              have hnil : argTerms = [] := by
                cases argTerms with
                | nil => rfl
                | cons _ _ =>
                  have h0 : argVals.size = 0 := by simpa using hemp
                  have := hargRep.1; simp [h0] at this
              subst hnil
              exact ⟨W₂, hw₁.trans hw₂, hh_r₁, hv_r₁⟩
            · simp only [hemp, Bool.false_eq_true, ite_false] at hev
              cases happ : Run.apply cfg (depth' + 1) r₁.val argVals r₁.state with
              | none => simp [happ] at hev
              | some r₂ =>
                simp only [happ, Option.some.injEq] at hev
                subst hev
                have harg_r₁ := (hargRep.mono_steps (Nat.le_trans r₁.le (Nat.le_of_lt hlt))).mono_world hw₂
                obtain ⟨W₃, hw₃, hh₃, hv₃⟩ := apply_sound rfl hv_r₁ harg_r₁ hh_r₁ happ
                exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, hv₃⟩
      · simp only [har0, Bool.false_eq_true, ite_false] at hev
        have har_pos : 0 < d.arity := by
          have := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr har0); omega
        by_cases heq_ar : (argVals.size == d.arity) = true
        · simp only [heq_ar, ite_true] at hev
          cases htick : Run.tick? s₁ with
          | none => simp [htick] at hev
          | some s₂_sub =>
            rcases s₂_sub with ⟨s₂, hlt⟩
            simp only [htick] at hev
            have hh₂ : HeapOk cfg s₂.steps W₁ s₂.heap := by
              rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hh₁
            cases hevd : Run.eval cfg (depth' + 1) d.code argVals s₂ with
            | none => simp [hevd] at hev
            | some r₁ =>
              simp only [hevd, Option.some.injEq] at hev
              subst hev
              obtain ⟨W₂, hw₂, hh₂', hv₂'⟩ :=
                hd_ok s₂.steps hlt W₁ argVals argTerms (beq_iff_eq.mp heq_ar)
                  (hargRep.mono_steps (Nat.le_of_lt hlt)) (depth' + 1) s₂ (Nat.le_refl _) r₁ hh₂ hevd
              exact ⟨W₂, hw₁.trans hw₂, hh₂', hv₂'⟩
        · simp only [heq_ar, Bool.false_eq_true, ite_false] at hev
          have hfn_rep : ValRep cfg s₁.steps W₁ (.fn d.arity d.code #[]) (.const d.name d.numLevels) := by
            unfold ValRep
            refine ⟨trivial, har_pos, fun j hj W' hw' avs ats hsz hl ha depth₂ s₂ hs₂ r₂ hh₂ hev₂ => ?_⟩
            have hemp : (#[] : Array Value) ++ avs = avs := by cases avs; simp
            rw [hemp] at hev₂
            have ha_rep : EnvRep cfg j W' avs ats :=
              ⟨hsz.trans hl.symm, fun i hvi hti => ha i hvi hti⟩
            obtain ⟨W'', hw'', hh'', hv''⟩ := hd_ok j hj W' avs ats hsz ha_rep depth₂ s₂ hs₂ r₂ hh₂ hev₂
            exact ⟨W'', hw'', hh'', hv''⟩
          cases happ : Run.apply cfg (depth' + 1) (.fn d.arity d.code #[]) argVals s₁ with
          | none => simp [happ] at hev
          | some r₂ =>
            simp only [happ, Option.some.injEq] at hev
            subst hev
            obtain ⟨W₂, hw₂, hh₂, hv₂⟩ := apply_sound rfl hfn_rep hargRep hh₁ happ
            exact ⟨W₂, hw₁.trans hw₂, hh₂, hv₂⟩

theorem codeValid_natOp {env : Decls} {maxBytes : Nat} {cache : Cache}
    (op : NatOp) {args : Array Code} {termEnv argTerms : List Spec.Term}
    (hlen : argTerms.length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega))) :
    CodeValid env maxBytes cache (.prim (.nat op) args) termEnv
      (Spec.Term.appList (.const op.constName 0) argTerms) := by
  intro hclosed
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by omega) hclosed).1
  refine ⟨Spec.Term.Closed.appList trivial hclosedArgs,
    fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' true args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvalRep⟩ :=
        evalArgs_sound hstd hce hclosed hlen hArgs 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ argTerms at hvalRep
      cases hop : Run.evalNatOp cfg op vals with
      | none => simp [hop] at hev
      | some v =>
        simp only [hop, Option.some.injEq] at hev
        subst hev
        exact ⟨W₁, hw₁, hh₁, evalNatOp_sound hvalRep hop⟩

theorem codeValid_scalarOp {env : Decls} {maxBytes : Nat} {cache : Cache}
    (op : ScalarOp) {args : Array Code} {termEnv argTerms : List Spec.Term} {tGoal : Spec.Term}
    (hGoalClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tGoal)
    (hlen : argTerms.length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega)))
    (hEval : (∀ x ∈ termEnv, Spec.Term.Closed x) →
      Compare.checkStdInit env = true →
      ∀ (cfg : Run.Config), cfg.env = env → cfg.maxBytes = maxBytes →
      ∀ (k : Nat) (W : Array Spec.Term) (vals : Array Value),
        EnvRep cfg k W vals argTerms →
        ∀ v, Scalar.evalScalarOp maxBytes env.maxExponent? env.maxShift? op vals = some v →
          ValRep cfg k W v tGoal) :
    CodeValid env maxBytes cache (.prim (.scalar op) args) termEnv tGoal := by
  intro hclosed
  refine ⟨hGoalClosed hclosed,
    fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' true args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvalRep⟩ :=
        evalArgs_sound hstd hce hclosed hlen hArgs 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ argTerms at hvalRep
      cases hop : Scalar.evalScalarOp cfg.maxBytes cfg.env.maxExponent? cfg.env.maxShift? op vals with
      | none => simp [hop] at hev
      | some v =>
        simp only [hop, Option.some.injEq] at hev
        subst hev
        exact ⟨W₁, hw₁, hh₁, hEval hclosed hstd cfg rfl rfl s₁.steps W₁ vals hvalRep v hop⟩

theorem codeValid_arrayOp {env : Decls} {maxBytes : Nat} {cache : Cache}
    (op : ArrayOp) {args : Array Code} {termEnv argTerms : List Spec.Term} {tGoal : Spec.Term}
    (hGoalClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tGoal)
    (hlen : argTerms.length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega)))
    (hEval : (∀ x ∈ termEnv, Spec.Term.Closed x) →
      Compare.checkStdInit env = true →
      ∀ (cfg : Run.Config), cfg.env = env → cfg.maxBytes = maxBytes →
      ∀ (k : Nat) (W : Array Spec.Term) (vals : Array Value),
        EnvRep cfg k W vals argTerms →
        ∀ v, Arrays.evalArrayOp maxBytes op vals = some v →
          ValRep cfg k W v tGoal) :
    CodeValid env maxBytes cache (.prim (.array op) args) termEnv tGoal := by
  intro hclosed
  refine ⟨hGoalClosed hclosed,
    fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' true args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvalRep⟩ :=
        evalArgs_sound hstd hce hclosed hlen hArgs 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ argTerms at hvalRep
      cases hop : Arrays.evalArrayOp cfg.maxBytes op vals with
      | none => simp [hop] at hev
      | some v =>
        simp only [hop, Option.some.injEq] at hev
        subst hev
        exact ⟨W₁, hw₁, hh₁, hEval hclosed hstd cfg rfl rfl s₁.steps W₁ vals hvalRep v hop⟩

theorem codeValid_list {env : Decls} {maxBytes : Nat} {cache : Cache}
    {elems : Array Code} {termEnv elemTerms : List Spec.Term} {tList : Spec.Term}
    (hlen : elemTerms.length = elems.size)
    (hElems : ∀ (i : Nat) (hi : i < elems.size),
      CodeValid env maxBytes cache elems[i] termEnv (elemTerms[i]'(by omega)))
    (hListSpec : (∀ x ∈ termEnv, Spec.Term.Closed x) → ListSpec env maxBytes elemTerms tList) :
    CodeValid env maxBytes cache (.list elems) termEnv tList := by
  intro hclosed
  have hls := hListSpec hclosed
  refine ⟨hls.closed, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  split at hev
  · simp at hev
  · cases depth with
    | zero => simp at hev
    | succ depth' =>
      simp only at hev
      cases heva : Run.evalArgs cfg depth' true elems 0 #[] valEnv s with
      | none => simp [heva] at hev
      | some rargs =>
        rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
        rw [Array.mkEmpty_eq, heva] at hev
        simp only [Option.some.injEq] at hev
        subst hev
        obtain ⟨W₁, hw₁, hh₁, hvalRep⟩ :=
          evalArgs_sound hstd hce hclosed hlen hElems 0 (Nat.zero_le _)
            (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
            EnvRep.nil (heapOk_mono_steps hs hh) heva
        change EnvRep _ _ _ _ elemTerms at hvalRep
        refine ⟨W₁, hw₁, hh₁, ofList_valRep (by simpa using hvalRep.1.symm) hls (fun i hv ht => ?_)⟩
        rw [Array.getElem_toList]
        exact hvalRep.2 i (by simpa using hv) ht

theorem codeValid_array {env : Decls} {maxBytes : Nat} {cache : Cache}
    (isVec : Bool) {elems : Array Code} {termEnv elemTerms : List Spec.Term}
    {tList tGoal : Spec.Term}
    (hlen : elemTerms.length = elems.size)
    (hElems : ∀ (i : Nat) (hi : i < elems.size),
      CodeValid env maxBytes cache elems[i] termEnv (elemTerms[i]'(by omega)))
    (hListSpec : (∀ x ∈ termEnv, Spec.Term.Closed x) → ListSpec env maxBytes elemTerms tList)
    (hGoalClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tGoal)
    (hArrEval : (∀ x ∈ termEnv, Spec.Term.Closed x) →
      if isVec then
        ∃ tArr tPf, Spec.Term.Closed tArr ∧ Spec.Term.Closed tPf ∧
          EvalTo env maxBytes tGoal (.ctor ``Vector.mk [tArr, tPf]) ∧
          EvalTo env maxBytes tArr (.ctor ``Array.mk [tList])
      else
        EvalTo env maxBytes tGoal (.ctor ``Array.mk [tList])) :
    CodeValid env maxBytes cache (.array isVec elems) termEnv tGoal := by
  intro hclosed
  have hls := hListSpec hclosed
  have hgc := hGoalClosed hclosed
  have hae := hArrEval hclosed
  refine ⟨hgc, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  split at hev
  · simp at hev
  · cases depth with
    | zero => simp at hev
    | succ depth' =>
      simp only at hev
      cases heva : Run.evalArgs cfg depth' true elems 0 #[] valEnv s with
      | none => simp [heva] at hev
      | some rargs =>
        rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
        rw [Array.mkEmpty_eq, heva] at hev
        simp only [Option.some.injEq] at hev
        subst hev
        obtain ⟨W₁, hw₁, hh₁, hvalRep⟩ :=
          evalArgs_sound hstd hce hclosed hlen hElems 0 (Nat.zero_le _)
            (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
            EnvRep.nil (heapOk_mono_steps hs hh) heva
        change EnvRep _ _ _ _ elemTerms at hvalRep
        refine ⟨W₁, hw₁, hh₁, ?_⟩
        unfold ValRep
        refine ⟨hgc, PArray.wf_ofArray vals, tList, elemTerms, hae, hls, ?_, ?_⟩
        · rw [PArray.toList_ofArray]; exact hvalRep.1.symm
        · intro i hi hti
          have hvi : i < vals.size := by rw [PArray.toList_ofArray] at hi; simpa using hi
          have hget : (PArray.ofArray vals).toList[i] = vals[i] := by
            simp [PArray.toList_ofArray]
          dsimp only
          rw [hget]
          exact hvalRep.2 i hvi hti

theorem codeValid_natAdd {env : Decls} {maxBytes : Nat} {cache : Cache}
    {a b : Code} {termEnv : List Spec.Term} {ta tb : Spec.Term}
    (ha : CodeValid env maxBytes cache a termEnv ta)
    (hb : CodeValid env maxBytes cache b termEnv tb) :
    CodeValid env maxBytes cache (.prim (.nat .add) #[a, b]) termEnv
      (.app (.app (.const ``Nat.add 0) ta) tb) := by
  refine codeValid_natOp .add (argTerms := [ta, tb]) rfl fun i hi => ?_
  cases i with
  | zero => exact ha
  | succ j =>
    have hj0 : j = 0 := by simp at hi; omega
    subst hj0; exact hb

theorem codeValid_natBeq {env : Decls} {maxBytes : Nat} {cache : Cache}
    {a b : Code} {termEnv : List Spec.Term} {ta tb : Spec.Term}
    (ha : CodeValid env maxBytes cache a termEnv ta)
    (hb : CodeValid env maxBytes cache b termEnv tb) :
    CodeValid env maxBytes cache (.prim (.nat .beq) #[a, b]) termEnv
      (.app (.app (.const ``Nat.beq 0) ta) tb) := by
  refine codeValid_natOp .beq (argTerms := [ta, tb]) rfl fun i hi => ?_
  cases i with
  | zero => exact ha
  | succ j =>
    have hj0 : j = 0 := by simp at hi; omega
    subst hj0; exact hb

/-! ## `Spec.read`, `eval_appList`, `ReducesTo`, and remaining `CodeValid` combinators -/

theorem read_closedAt (e : Expr) (depth : Nat) (free : Nat → Spec.Term)
    (hfree : ∀ j, Spec.Term.Closed (free j)) :
    Spec.Term.ClosedAt depth (Spec.read e depth free) := by
  induction e generalizing depth with
  | bvar i =>
    simp only [Spec.read]
    by_cases hlt : i < depth
    · simp [hlt, Spec.Term.ClosedAt]
    · simp only [hlt, ite_false]
      exact (hfree (i - depth)).mono (Nat.zero_le depth)
  | app f a ihf iha => exact ⟨ihf depth, iha depth⟩
  | lam _ _ b _ _ ihb => exact ihb (depth + 1)
  | forallE _ d b _ ihd ihb => exact ⟨ihd depth, ihb (depth + 1)⟩
  | letE _ _ v b _ _ ihv ihb => exact ⟨ihv depth, ihb (depth + 1)⟩
  | proj _ _ s ih => exact ih depth
  | mdata _ b ih => exact ih depth
  | _ => trivial

theorem term_closed (e : Expr) : Spec.Term.Closed (Spec.term e) :=
  read_closedAt e 0 (fun _ => .stuck) (fun _ => trivial)

theorem subst_read (e : Expr) (depth : Nat) (free : Nat → Spec.Term) (x : Spec.Term)
    (hfree : ∀ j, Spec.Term.Closed (free j)) :
    Spec.subst (Spec.read e (depth + 1) free) x depth =
      Spec.read e depth (fun j => if j == 0 then x else free (j - 1)) := by
  induction e generalizing depth with
  | bvar i =>
    simp only [Spec.read]
    by_cases hlt : i < depth
    · have hlt1 : i < depth + 1 := by omega
      have hne : (i == depth) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [hlt, hlt1, Spec.subst, hne]
    · by_cases heq : i = depth
      · subst heq
        have hlt1 : i < i + 1 := Nat.lt_succ_self i
        simp [hlt, hlt1, Spec.subst]
      · have hgt : ¬ (i < depth + 1) := by omega
        have hne0 : ((i - depth) == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hsub : i - depth - 1 = i - (depth + 1) := by omega
        simp only [hlt, hgt, ite_false, hne0, Bool.false_eq_true, hsub]
        exact Spec.Term.subst_of_closedAt depth 0 (hfree _) (Nat.zero_le depth)
  | app f a ihf iha =>
    simp only [Spec.read, Spec.subst, ihf depth, iha depth]
  | lam _ _ b _ _ ihb =>
    simp only [Spec.read, Spec.subst, ihb (depth + 1)]
  | forallE _ d b _ ihd ihb =>
    simp only [Spec.read, Spec.subst, ihd depth, ihb (depth + 1)]
  | letE _ _ v b _ _ ihv ihb =>
    simp only [Spec.read, Spec.subst, ihv depth, ihb (depth + 1)]
  | proj _ _ s ih =>
    simp only [Spec.read, Spec.subst, ih depth]
  | mdata _ b ih =>
    simp only [Spec.read, ih depth]
  | const _ _ | lit _ | sort _ | fvar _ | mvar _ =>
    rfl

theorem eval_appList (env : Decls) (maxBytes fuel : Nat) (fn : Spec.Term)
    (args extra : List Spec.Term) :
    Spec.eval env maxBytes (fuel + args.length) (Spec.Term.appList fn args) extra =
      Spec.eval env maxBytes fuel fn (args ++ extra) := by
  induction args generalizing fn fuel with
  | nil => rfl
  | cons a as ih =>
    have hcons : Spec.Term.appList fn (a :: as) = Spec.Term.appList (.app fn a) as := rfl
    have hadd : fuel + (a :: as).length = (fuel + 1) + as.length := by simp; omega
    rw [hcons, hadd, ih (fuel + 1) (.app fn a)]
    rfl

theorem eval_of_eval_appList {env : Decls} {maxBytes fuel F : Nat}
    {fn : Spec.Term} {args extra : List Spec.Term} {sv : Spec.Value}
    (hev : Spec.eval env maxBytes fuel (Spec.Term.appList fn args) extra = some sv)
    (hle : fuel ≤ F) :
    Spec.eval env maxBytes F fn (args ++ extra) = some sv := by
  have h1 : Spec.eval env maxBytes (fuel + args.length) (Spec.Term.appList fn args) extra = some sv :=
    eval_mono (Nat.le_add_right fuel args.length) hev
  rw [eval_appList] at h1
  exact eval_mono hle h1

theorem compiledDecl_of_codeValid {env : Decls} {maxBytes : Nat} {cache : Cache} {d : Decl}
    (hBody : ∀ (argTerms : List Spec.Term),
      argTerms.length = d.arity →
      (∀ x ∈ argTerms, Spec.Term.Closed x) →
      CodeValid env maxBytes cache d.code argTerms
        (Spec.Term.appList (.const d.name d.numLevels) argTerms)) :
    CompiledDecl env maxBytes cache d := by
  intro cfg henv hmb hstd hce k hall j hj W argVals argTerms hsz hargRep depth s hs r hh hev
  have hlen : argTerms.length = d.arity := hargRep.1.symm.trans hsz
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := hargRep.closed_terms
  obtain ⟨_, hrun⟩ := hBody argTerms hlen hclosedArgs hclosedArgs
  exact hrun cfg henv hmb hstd hce j (hall.mono (Nat.le_of_lt_succ hj)) W argVals hargRep
    depth s hs r hh hev

theorem reducesTo_defn {env : Decls} {maxBytes : Nat} {n : Name} {ulen : Nat}
    {d : DefinitionVal}
    (hf : env.find? n = some (.defnInfo d))
    (hnp : ∀ fuel, Spec.primitive? env maxBytes fuel n ulen = none)
    (hlvl : (ConstantInfo.defnInfo d).levelParams.length = ulen)
    (hsafe : (d.safety == .safe) = true) :
    ReducesTo env maxBytes (.const n ulen) (Spec.term d.value) := by
  refine ⟨trivial, term_closed d.value, fun fuel args sv hev => ?_⟩
  refine ⟨fuel + 1, ?_⟩
  simp [Spec.eval, Spec.step, Spec.constant, hnp fuel, hf, hlvl, hsafe, guard, pure,
    bind, Option.bind, hev]

theorem reducesTo_proj_ctor {env : Decls} {maxBytes : Nat}
    {s ctorName : Name} {ulen idx : Nat} {ci : ConstructorVal}
    {paramTerms fieldTerms : List Spec.Term}
    (hf : env.find? ctorName = some (.ctorInfo ci))
    (hnp : ∀ fuel, Spec.primitive? env maxBytes fuel ctorName ulen = none)
    (hlvl : (ConstantInfo.ctorInfo ci).levelParams.length = ulen)
    (hind : ci.induct = s)
    (hlenP : paramTerms.length = ci.numParams)
    (hlenF : fieldTerms.length = ci.numFields)
    (hclosedP : ∀ x ∈ paramTerms, Spec.Term.Closed x)
    (hclosedF : ∀ x ∈ fieldTerms, Spec.Term.Closed x)
    (hidx : idx < fieldTerms.length) :
    ReducesTo env maxBytes
      (.proj s idx (Spec.Term.appList (.const ctorName ulen) (paramTerms ++ fieldTerms)))
      fieldTerms[idx] := by
  have hclosedAll : ∀ x ∈ paramTerms ++ fieldTerms, Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hclosedP x h1
    · exact hclosedF x h2
  refine ⟨Spec.Term.Closed.appList trivial hclosedAll,
    hclosedF _ (List.getElem_mem hidx), fun fuel extra sv hev => ?_⟩
  let F := max fuel 1 + (paramTerms ++ fieldTerms).length
  refine ⟨F + 1, ?_⟩
  have hctor_ev : Spec.eval env maxBytes F
      (Spec.Term.appList (.const ctorName ulen) (paramTerms ++ fieldTerms)) [] =
      some (.ctor ctorName fieldTerms) := by
    dsimp only [F]
    rw [eval_appList, List.append_nil]
    cases hmax : max fuel 1 with
    | zero => omega
    | succ f₀ =>
      have hdrop : (paramTerms ++ fieldTerms).drop ci.numParams = fieldTerms := by
        rw [← hlenP]; exact List.drop_left
      simp [Spec.eval, Spec.step, Spec.constant, hnp f₀, hf, hlvl, hlenP, hlenF, hdrop,
        guard, pure, bind, Option.bind]
  have hev' := eval_mono (f₂ := F)
    (Nat.le_trans (Nat.le_max_left fuel 1) (Nat.le_add_right _ _)) hev
  simp [Spec.eval, Spec.step, hctor_ev, Spec.project, hf, hind, guard, pure, bind, Option.bind,
    List.getElem?_eq_getElem hidx, hev']

private theorem mem_of_mem_take {α : Type u} {n : Nat} {x : α} {l : List α}
    (h : x ∈ l.take n) : x ∈ l := by
  induction n generalizing l with
  | zero => simp at h
  | succ m ih =>
    cases l with
    | nil => simp at h
    | cons a as =>
      simp only [List.take_succ_cons, List.mem_cons] at h ⊢
      rcases h with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (ih htl)

theorem reducesTo_recursor {env : Decls} {maxBytes : Nat}
    {rName : Name} {ulen : Nat} {r : RecursorVal} {ind : InductiveVal} {u : Level}
    {recArgs fieldTerms : List Spec.Term} {tMajor : Spec.Term}
    {sv : Spec.Value} {ctor : Name} {rule : RecursorRule}
    (hr : env.find? rName = some (.recInfo r))
    (hnp : ∀ fuel, Spec.primitive? env maxBytes fuel rName ulen = none)
    (hlvl : (ConstantInfo.recInfo r).levelParams.length = ulen)
    (hind : env.find? r.getMajorInduct = some (.inductInfo ind))
    (hsort : ind.type.getForallBody = .sort u)
    (hcan : Spec.canReduceRec r ind u = true)
    (hFirstLe : r.getFirstIndexIdx ≤ r.getMajorIdx + 1)
    (hlenArgs : recArgs.length = r.getMajorIdx + 1)
    (hclosedArgs : ∀ x ∈ recArgs, Spec.Term.Closed x)
    (hmajor : recArgs[r.getMajorIdx]? = some tMajor)
    (hevalMaj : EvalTo env maxBytes tMajor sv)
    (hunpack : Spec.unpack ind sv = some (ctor, fieldTerms))
    (hclosedFields : ∀ x ∈ fieldTerms, Spec.Term.Closed x)
    (hrule : r.rules.find? (·.ctor == ctor) = some rule)
    (hnfields : rule.nfields = fieldTerms.length) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const rName ulen) recArgs)
      (Spec.Term.appList (Spec.term rule.rhs) (recArgs.take r.getFirstIndexIdx ++ fieldTerms)) := by
  have hclosedRhsArgs : ∀ x ∈ recArgs.take r.getFirstIndexIdx ++ fieldTerms, Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hclosedArgs x (mem_of_mem_take h1)
    · exact hclosedFields x h2
  refine ⟨Spec.Term.Closed.appList trivial hclosedArgs,
    Spec.Term.Closed.appList (term_closed rule.rhs) hclosedRhsArgs,
    fun fuel extra svOut hev => ?_⟩
  obtain ⟨fMaj, hfMaj⟩ := hevalMaj
  let rhsArgs := recArgs.take r.getFirstIndexIdx ++ fieldTerms
  let F := max fuel fMaj
  refine ⟨(F + 1) + recArgs.length, ?_⟩
  rw [eval_appList]
  have hfMaj' : Spec.eval env maxBytes F tMajor [] = some sv :=
    eval_mono (Nat.le_max_right _ _) hfMaj
  have hev_rhs : Spec.eval env maxBytes F (Spec.term rule.rhs) (rhsArgs ++ extra) = some svOut :=
    eval_of_eval_appList hev (Nat.le_max_left _ _)
  have hidx_maj : (recArgs ++ extra)[r.getMajorIdx]? = some tMajor := by
    rw [List.getElem?_append_left (by omega)]
    exact hmajor
  have htake : (recArgs ++ extra).take r.getFirstIndexIdx = recArgs.take r.getFirstIndexIdx := by
    have hle : r.getFirstIndexIdx ≤ recArgs.length := by omega
    exact List.take_append_of_le_length hle
  have hdrop : (recArgs ++ extra).drop (r.getMajorIdx + 1) = extra := by
    rw [← hlenArgs]; exact List.drop_left
  simp only [Spec.eval, Spec.step, Spec.constant, hnp F, hr, hlvl, beq_self_eq_true, guard,
    ite_true, pure, bind, Option.bind, Spec.recursor, hidx_maj, hind, hsort, hcan, hfMaj', hunpack,
    Spec.branch, hrule, hnfields, htake, hdrop]
  simpa [rhsArgs, List.append_assoc] using hev_rhs

theorem codeValid_bind {env : Decls} {maxBytes : Nat} {cache : Cache}
    {val body : Code} {termEnv : List Spec.Term} {tVal tGoal : Spec.Term}
    (hVal : CodeValid env maxBytes cache val termEnv tVal)
    (hBody : CodeValid env maxBytes cache body (termEnv ++ [tVal]) tGoal) :
    CodeValid env maxBytes cache (.letE val body) termEnv tGoal := by
  intro hclosed
  obtain ⟨htVal, hrunVal⟩ := hVal hclosed
  have hclosed' : ∀ x ∈ termEnv ++ [tVal], Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hclosed x h1
    · rcases List.mem_singleton.mp h2 with rfl; exact htVal
  obtain ⟨htGoal, hrunBody⟩ := hBody hclosed'
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases hev₁ : Run.eval cfg depth' val valEnv s with
    | none => simp [hev₁] at hev
    | some r₁ =>
      simp only [hev₁] at hev
      obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
        hrunVal cfg henv hmb hstd hce k hall W valEnv henvRep depth' s hs r₁ hh hev₁
      cases hev₂ : Run.eval cfg (depth' + 1) body (valEnv.push r₁.val) r₁.state with
      | none => simp [hev₂] at hev
      | some r₂ =>
        simp only [hev₂, Option.some.injEq] at hev
        subst hev
        have hr₁_k : r₁.state.steps ≤ k := Nat.le_trans r₁.le hs
        have henv₁ : EnvRep cfg r₁.state.steps W₁ (valEnv.push r₁.val) (termEnv ++ [tVal]) :=
          ((henvRep.mono_steps hr₁_k).mono_world hw₁).push hv₁
        obtain ⟨W₂, hw₂, hh₂, hv₂⟩ :=
          hrunBody cfg henv hmb hstd hce r₁.state.steps (hall.mono hr₁_k) W₁
            (valEnv.push r₁.val) henv₁ (depth' + 1) r₁.state (Nat.le_refl _) r₂ hh₁ hev₂
        exact ⟨W₂, hw₁.trans hw₂, hh₂, hv₂⟩

theorem codeValid_ctor {env : Decls} {maxBytes : Nat} {cache : Cache}
    {ctorName : Name} {numLevels tag : Nat} {ci : ConstructorVal}
    {fields : Array Code} {termEnv paramTerms fieldTerms : List Spec.Term}
    (hCtor : env.find? ctorName = some (.ctorInfo ci))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel ctorName numLevels = none)
    (hNotZero : ctorName ≠ ``Nat.zero)
    (hNotSucc : ctorName ≠ ``Nat.succ)
    (hLvl : (ConstantInfo.ctorInfo ci).levelParams.length = numLevels)
    (hParamsLen : paramTerms.length = ci.numParams)
    (hFieldsLen : fieldTerms.length = ci.numFields)
    (hCodeLen : fieldTerms.length = fields.size)
    (hParamsClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → ∀ x ∈ paramTerms, Spec.Term.Closed x)
    (hFields : ∀ (j : Nat) (hj : j < fields.size),
      CodeValid env maxBytes cache fields[j] termEnv (fieldTerms[j]'(by omega))) :
    CodeValid env maxBytes cache (.ctor ctorName tag fields) termEnv
      (Spec.Term.appList (.const ctorName numLevels) (paramTerms ++ fieldTerms)) := by
  intro hclosed
  have hclosedF : ∀ x ∈ fieldTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (hFields j (by omega) hclosed).1
  have hclosedAll : ∀ x ∈ paramTerms ++ fieldTerms, Spec.Term.Closed x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact hParamsClosed hclosed x h1
    · exact hclosedF x h2
  have htGoal : Spec.Term.Closed
      (Spec.Term.appList (.const ctorName numLevels) (paramTerms ++ fieldTerms)) :=
    Spec.Term.Closed.appList trivial hclosedAll
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' true fields 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rf =>
      rcases rf with ⟨⟨fvals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hfrep⟩ :=
        evalArgs_sound hstd hce hclosed hCodeLen hFields 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ fieldTerms at hfrep
      cases hpack : Run.packCtor cfg.maxBytes ctorName tag fvals with
      | none => simp [hpack] at hev
      | some v =>
        simp only [hpack, Option.some.injEq] at hev
        subst hev
        have hevalCtor : EvalTo cfg.env cfg.maxBytes
            (Spec.Term.appList (.const ctorName numLevels) (paramTerms ++ fieldTerms))
            (.ctor ctorName fieldTerms) := by
          refine ⟨1 + (paramTerms ++ fieldTerms).length, ?_⟩
          rw [eval_appList, List.append_nil]
          have hdrop : (paramTerms ++ fieldTerms).drop ci.numParams = fieldTerms := by
            rw [← hParamsLen]; exact List.drop_left
          simp [Spec.eval, Spec.step, Spec.constant, hNotPrim 0, hCtor, hLvl, hParamsLen,
            hFieldsLen, hdrop, guard, pure, bind, Option.bind]
        have hnz : (ctorName == ``Nat.zero) = false := beq_eq_false_iff_ne.mpr hNotZero
        have hns : (ctorName == ``Nat.succ) = false := beq_eq_false_iff_ne.mpr hNotSucc
        have hevalPack : EvalTo cfg.env cfg.maxBytes
            (Spec.Term.appList (.const ctorName numLevels) (paramTerms ++ fieldTerms))
            (if ctorName == ``Nat.zero && fvals.isEmpty then .nat 0
             else if ctorName == ``Nat.succ && fvals.size == 1 then
               match fvals[0]! with | .nat n => .nat (n + 1) | _ => .ctor ctorName fieldTerms
             else .ctor ctorName fieldTerms) := by
          simpa [hnz, hns] using hevalCtor
        exact ⟨W₁, hw₁, hh₁, packCtor_sound hstd htGoal hevalPack hfrep hpack⟩

theorem codeValid_pprod {env : Decls} {maxBytes : Nat} {cache : Cache}
    {numLevels : Nat} {ci : ConstructorVal}
    {cFst cSnd : Code} {termEnv paramTerms fieldTerms : List Spec.Term}
    (hCtor : env.find? ``PProd.mk = some (.ctorInfo ci))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel ``PProd.mk numLevels = none)
    (hLvl : (ConstantInfo.ctorInfo ci).levelParams.length = numLevels)
    (hParamsLen : paramTerms.length = ci.numParams)
    (hFieldsLen : fieldTerms.length = ci.numFields)
    (hTwo : fieldTerms.length = 2)
    (hParamsClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → ∀ x ∈ paramTerms, Spec.Term.Closed x)
    (hFst : CodeValid env maxBytes cache cFst termEnv (fieldTerms[0]'(by omega)))
    (hSnd : CodeValid env maxBytes cache cSnd termEnv (fieldTerms[1]'(by omega))) :
    CodeValid env maxBytes cache (.pprod cFst cSnd) termEnv
      (Spec.Term.appList (.const ``PProd.mk numLevels) (paramTerms ++ fieldTerms)) := by
  match fieldTerms, hTwo with
  | [tFst, tSnd], _ =>
    intro hclosed
    obtain ⟨htFst, _⟩ := hFst hclosed
    obtain ⟨htSnd, _⟩ := hSnd hclosed
    have hclosedAll : ∀ x ∈ paramTerms ++ [tFst, tSnd], Spec.Term.Closed x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hParamsClosed hclosed x h1
      · simp at h2; rcases h2 with rfl | rfl <;> assumption
    have htGoal : Spec.Term.Closed
        (Spec.Term.appList (.const ``PProd.mk numLevels) (paramTerms ++ [tFst, tSnd])) :=
      Spec.Term.Closed.appList trivial hclosedAll
    refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep _ s hs r hh hev => ?_⟩
    subst henv hmb
    unfold Run.eval at hev
    simp only [Option.some.injEq] at hev
    subst hev
    have hall_s := hall.mono hs
    have henv_s := henvRep.mono_steps hs
    have hh_s := heapOk_mono_steps hs hh
    obtain ⟨hw₁, hh₁, hv₁⟩ := heapOk_push_uneval hclosed hFst rfl rfl hstd hce hall_s henv_s hh_s
    obtain ⟨hw₂, hh₂, hv₂⟩ := heapOk_push_uneval hclosed hSnd rfl rfl hstd hce hall_s
      (henv_s.mono_world hw₁) hh₁
    have hv₁' : ValRep cfg s.steps ((W.push tFst).push tSnd) (.thunk s.heap.size) tFst :=
      mono_world hw₂ hv₁
    have hv₂' : ValRep cfg s.steps ((W.push tFst).push tSnd) (.thunk (s.heap.size + 1)) tSnd := by
      simpa using hv₂
    have hevalCtor : EvalTo cfg.env cfg.maxBytes
        (Spec.Term.appList (.const ``PProd.mk numLevels) (paramTerms ++ [tFst, tSnd]))
        (.ctor ``PProd.mk [tFst, tSnd]) := by
      refine ⟨1 + (paramTerms ++ [tFst, tSnd]).length, ?_⟩
      rw [eval_appList, List.append_nil]
      have hdrop : (paramTerms ++ [tFst, tSnd]).drop ci.numParams = [tFst, tSnd] := by
        rw [← hParamsLen]; exact List.drop_left
      simp [Spec.eval, Spec.step, Spec.constant, hNotPrim 0, hCtor, hLvl, hParamsLen,
        ← hFieldsLen, hdrop, guard, pure, bind, Option.bind]
    refine ⟨(W.push tFst).push tSnd, hw₁.trans hw₂, hh₂, ?_⟩
    unfold ValRep
    refine ⟨htGoal, [tFst, tSnd], .inl hevalCtor, rfl, fun i hi _ => ?_⟩
    cases i with
    | zero => exact hv₁'
    | succ j =>
      have hj0 : j = 0 := by simp at hi; omega
      subst hj0; exact hv₂'

theorem codeValid_thmEta {env : Decls} {maxBytes : Nat} {cache : Cache}
    {thmName : Name} {numLevels : Nat} {ti : TheoremVal} {ci : ConstructorVal}
    {termEnv argTerms : List Spec.Term}
    (hThm : env.find? thmName = some (.thmInfo ti))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel thmName numLevels = none)
    (hNotZero : ci.name ≠ ``Nat.zero)
    (hNotSucc : ci.name ≠ ``Nat.succ)
    (hLvl : (ConstantInfo.thmInfo ti).levelParams.length = numLevels)
    (hProofCtor : Spec.proofConstructor? env ti.type argTerms.length = some ci)
    (hArgsClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → ∀ x ∈ argTerms, Spec.Term.Closed x) :
    CodeValid env maxBytes cache
      (.ctor ci.name 0 (Array.replicate ci.numFields (.stuck `thmField)))
      termEnv (Spec.Term.appList (.const thmName numLevels) argTerms) := by
  intro hclosed
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const thmName numLevels) argTerms) :=
    Spec.Term.Closed.appList trivial (hArgsClosed hclosed)
  let fieldTerms := List.replicate ci.numFields Spec.Term.stuck
  have hFields : ∀ (j : Nat) (hj : j < (Array.replicate ci.numFields (Code.stuck `thmField)).size),
      CodeValid env maxBytes cache
        ((Array.replicate ci.numFields (Code.stuck `thmField))[j]'hj)
        termEnv (fieldTerms[j]'(by simp [fieldTerms] at hj ⊢; exact hj)) := by
    intro j hj
    simp only [Array.getElem_replicate, fieldTerms, List.getElem_replicate]
    exact codeValid_stuck `thmField (fun _ => trivial)
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' true
        (Array.replicate ci.numFields (.stuck `thmField)) 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rf =>
      rcases rf with ⟨⟨fvals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hfrep⟩ :=
        evalArgs_sound hstd hce hclosed (by simp [fieldTerms]) hFields 0 (Nat.zero_le _)
          (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ fieldTerms at hfrep
      cases hpack : Run.packCtor cfg.maxBytes ci.name 0 fvals with
      | none => simp [hpack] at hev
      | some v =>
        simp only [hpack, Option.some.injEq] at hev
        subst hev
        have hevalThm : EvalTo cfg.env cfg.maxBytes
            (Spec.Term.appList (.const thmName numLevels) argTerms)
            (.ctor ci.name fieldTerms) := by
          refine ⟨1 + argTerms.length, ?_⟩
          rw [eval_appList, List.append_nil]
          simp [Spec.eval, Spec.step, Spec.constant, hNotPrim 0, hThm, hLvl, hProofCtor,
            fieldTerms, guard, pure, bind, Option.bind]
        have hnz : (ci.name == ``Nat.zero) = false := beq_eq_false_iff_ne.mpr hNotZero
        have hns : (ci.name == ``Nat.succ) = false := beq_eq_false_iff_ne.mpr hNotSucc
        have hevalPack : EvalTo cfg.env cfg.maxBytes
            (Spec.Term.appList (.const thmName numLevels) argTerms)
            (if ci.name == ``Nat.zero && fvals.isEmpty then .nat 0
             else if ci.name == ``Nat.succ && fvals.size == 1 then
               match fvals[0]! with | .nat n => .nat (n + 1) | _ => .ctor ci.name fieldTerms
             else .ctor ci.name fieldTerms) := by
          simpa [hnz, hns] using hevalThm
        exact ⟨W₁, hw₁, hh₁, packCtor_sound hstd htGoal hevalPack hfrep hpack⟩

theorem codeValid_proj {env : Decls} {maxBytes : Nat} {cache : Cache}
    {induct : Name} {idx : Nat} {struct : Code} {termEnv : List Spec.Term} {tStruct : Spec.Term}
    (hStruct : CodeValid env maxBytes cache struct termEnv tStruct) :
    CodeValid env maxBytes cache (.proj induct idx struct) termEnv (.proj induct idx tStruct) := by
  intro hclosed
  obtain ⟨htStruct, hrunS⟩ := hStruct hclosed
  refine ⟨htStruct, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases hev₁ : Run.eval cfg depth' struct valEnv s with
    | none => simp [hev₁] at hev
    | some r₁ =>
      simp only [hev₁] at hev
      obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
        hrunS cfg rfl rfl hstd hce k hall W valEnv henvRep depth' s hs r₁ hh hev₁
      cases hforce₁ : Run.force cfg depth' r₁.val r₁.state with
      | none => simp [hforce₁] at hev
      | some r₂ =>
        simp only [hforce₁] at hev
        obtain ⟨W₂, hw₂, hh₂, hv₂, _⟩ := force_sound rfl hv₁ hh₁ hforce₁
        by_cases hNat : (induct == ``Nat) = true
        · simp only [hNat, ite_true, Option.some.injEq] at hev
          subst hev
          exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htStruct⟩
        · simp only [hNat, Bool.false_eq_true, ite_false] at hev
          have hNotNat : induct ≠ ``Nat := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hNat)
          cases hunp : Run.unpackFor cfg.env induct r₂.val with
          | none =>
            simp only [hunp, Option.some.injEq] at hev
            subst hev
            exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htStruct⟩
          | some cf =>
            rcases cf with ⟨ctor, fs⟩
            simp only [hunp] at hev
            obtain ⟨fieldTerms, hfs_rep, hRedProj⟩ :=
              unpackFor_proj_reducesTo hstd hNotNat hv₂ hunp
            cases hfld : fs[idx]? with
            | none =>
              simp only [hfld, Option.some.injEq] at hev
              subst hev
              exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htStruct⟩
            | some fld =>
              simp only [hfld] at hev
              cases hforce₂ : Run.force cfg (depth' + 1) fld r₂.state with
              | none => simp [hforce₂] at hev
              | some r₃ =>
                simp only [hforce₂, Option.some.injEq] at hev
                subst hev
                have hlt_fs : idx < fs.size := by
                  by_cases h : idx < fs.size
                  · exact h
                  · simp [Array.getElem?_eq_none (by omega : fs.size ≤ idx)] at hfld
                have hlt_ft : idx < fieldTerms.length := by have := hfs_rep.1; omega
                have hfld_eq : fs[idx]'hlt_fs = fld := by
                  simpa [Array.getElem?_eq_getElem hlt_fs] using hfld
                have hfld_rep : ValRep cfg r₂.state.steps W₂ fld (fieldTerms[idx]'hlt_ft) := by
                  rw [← hfld_eq]; exact hfs_rep.2 idx hlt_fs hlt_ft
                obtain ⟨W₃, hw₃, hh₃, hv₃, _⟩ := force_sound rfl hfld_rep hh₂ hforce₂
                exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, of_reducesTo (hRedProj idx hlt_ft) hv₃⟩

theorem codeValid_cases {env : Decls} {maxBytes : Nat} {cache : Cache}
    {induct : Name} (ind : InductiveVal)
    (hIndFind : env.find? induct = some (.inductInfo ind))
    (hIndName : ind.name = induct)
    {scrut : Code} {branches : Array (Name × Nat × Code)}
    {termEnv : List Spec.Term} {tScrut tGoal : Spec.Term}
    (hGoalClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tGoal)
    (hScrut : CodeValid env maxBytes cache scrut termEnv tScrut)
    (hBranches : ∀ (i : Nat) (hi : i < branches.size)
      (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = branches[i].2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes tScrut sv →
      Spec.unpack ind sv = some (branches[i].1, fieldTerms) →
      CodeValid env maxBytes cache branches[i].2.2 (termEnv ++ fieldTerms) tGoal) :
    CodeValid env maxBytes cache (.cases induct scrut branches) termEnv tGoal := by
  intro hclosed
  have htGoal := hGoalClosed hclosed
  obtain ⟨_, hrunScrut⟩ := hScrut hclosed
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases hev₁ : Run.eval cfg depth' scrut valEnv s with
    | none => simp [hev₁] at hev
    | some r₁ =>
      simp only [hev₁] at hev
      obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
        hrunScrut cfg rfl rfl hstd hce k hall W valEnv henvRep depth' s hs r₁ hh hev₁
      cases hforce : Run.force cfg depth' r₁.val r₁.state with
      | none => simp [hforce] at hev
      | some r₂ =>
        simp only [hforce] at hev
        obtain ⟨W₂, hw₂, hh₂, hv₂, _⟩ := force_sound rfl hv₁ hh₁ hforce
        have hw₀₂ : WorldExt W W₂ := hw₁.trans hw₂
        have hr₂_k : r₂.state.steps ≤ k := Nat.le_trans r₂.le (Nat.le_trans r₁.le hs)
        cases hunp : Run.unpackFor cfg.env induct r₂.val with
        | none =>
          simp only [hunp, Option.some.injEq] at hev
          subst hev
          exact ⟨W₂, hw₀₂, hh₂, of_stuck htGoal⟩
        | some cf =>
          rcases cf with ⟨ctor, fs⟩
          simp only [hunp] at hev
          obtain ⟨sv, fieldTerms, hevalScrut, hspecUnp, hfs_rep⟩ :=
            unpackFor_cases_sound hstd ind hIndFind hIndName hv₂ hunp
          have hclosedFields : ∀ x ∈ fieldTerms, Spec.Term.Closed x := hfs_rep.closed_terms
          have hclosedAll : ∀ x ∈ termEnv ++ fieldTerms, Spec.Term.Closed x := by
            intro x hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact hclosed x h1
            · exact hclosedFields x h2
          have henv₂ : EnvRep cfg r₂.state.steps W₂ valEnv termEnv :=
            (henvRep.mono_steps hr₂_k).mono_world hw₀₂
          have hall₂ : AllDeclsOk cfg r₂.state.steps := hall.mono hr₂_k
          have find_loop : ∀ (i : Nat) (_hi : i ≤ branches.size)
              (r₃ : Run.StepResult r₂.state.steps),
              Run.findBranch branches i ctor fs.size valEnv fs cfg (depth' + 1) r₂.state = some r₃ →
              ∃ W₃, WorldExt W₂ W₃ ∧
                HeapOk cfg r₃.state.steps W₃ r₃.state.heap ∧
                ValRep cfg r₃.state.steps W₃ r₃.val tGoal := by
            intro i
            induction hrem : branches.size - i using Nat.strongRecOn generalizing i with
            | ind rem ih =>
              intro hi r₃ hfb
              unfold Run.findBranch at hfb
              by_cases hlt : i < branches.size
              · simp only [hlt, dite_true] at hfb
                by_cases hmatch : (branches[i].1 == ctor && branches[i].2.1 == fs.size) = true
                · simp only [hmatch, ite_true] at hfb
                  have ⟨hctor_eq, hnf_eq⟩ := Bool.and_eq_true_iff.mp hmatch
                  have hc_eq : branches[i].1 = ctor := beq_iff_eq.mp hctor_eq
                  have hn_eq : branches[i].2.1 = fs.size := beq_iff_eq.mp hnf_eq
                  have hnext_rep : EnvRep cfg r₂.state.steps W₂
                      (if fs.isEmpty then valEnv else valEnv ++ fs) (termEnv ++ fieldTerms) := by
                    by_cases hemp : fs.isEmpty = true
                    · simp only [hemp, ite_true]
                      have hfs0 : fs.size = 0 := by simpa using hemp
                      have hft_nil : fieldTerms = [] := by
                        cases fieldTerms with
                        | nil => rfl
                        | cons _ _ => have := hfs_rep.1; simp [hfs0] at this
                      simpa [hft_nil] using henv₂
                    · simp only [hemp, Bool.false_eq_true, ite_false]
                      exact henv₂.append hfs_rep
                  have hbr_cv := hBranches i hlt sv fieldTerms
                    (hfs_rep.1.symm.trans hn_eq.symm) hclosedFields hevalScrut
                    (hc_eq ▸ hspecUnp)
                  obtain ⟨_, hrunBr⟩ := hbr_cv hclosedAll
                  exact hrunBr cfg rfl rfl hstd hce r₂.state.steps hall₂ W₂ _ hnext_rep
                    (depth' + 1) r₂.state (Nat.le_refl _) r₃ hh₂ hfb
                · simp only [hmatch, Bool.false_eq_true, ite_false] at hfb
                  exact ih (branches.size - (i + 1)) (by omega) (i + 1) rfl (by omega) r₃ hfb
              · simp only [hlt, dite_false, Option.some.injEq] at hfb
                subst hfb
                exact ⟨W₂, WorldExt.refl W₂, hh₂, of_stuck htGoal⟩
          cases hfb : Run.findBranch branches 0 ctor fs.size valEnv fs cfg (depth' + 1) r₂.state with
          | none => simp [hfb] at hev
          | some r₃ =>
            simp only [hfb, Option.some.injEq] at hev
            subst hev
            obtain ⟨W₃, hw₃, hh₃, hv₃⟩ := find_loop 0 (Nat.zero_le _) r₃ hfb
            exact ⟨W₃, hw₀₂.trans hw₃, hh₃, hv₃⟩

theorem codeValid_type_arrow {env : Decls} {maxBytes : Nat} {cache : Cache}
    {cDom cCod : Code} {termEnv : List Spec.Term} {tDom tBody : Spec.Term}
    (hBodyClosed : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.ClosedAt 1 tBody)
    (hDom : CodeValid env maxBytes cache cDom termEnv tDom)
    (hCod : CodeValid env maxBytes cache cCod termEnv (Spec.subst tBody .stuck)) :
    CodeValid env maxBytes cache (.type none #[cDom, cCod]) termEnv (.pi false tDom tBody) := by
  intro hclosed
  obtain ⟨htDom, _⟩ := hDom hclosed
  have htBody := hBodyClosed hclosed
  have hArgs : ∀ (i : Nat) (hi : i < #[cDom, cCod].size),
      CodeValid env maxBytes cache (#[cDom, cCod][i]'hi) termEnv
        ([tDom, Spec.subst tBody .stuck][i]'(by simp at hi ⊢; exact hi)) := by
    intro i hi
    cases i with
    | zero => exact hDom
    | succ j =>
      have hj0 : j = 0 := by simp at hi; omega
      subst hj0; exact hCod
  refine ⟨⟨htDom, htBody⟩, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' false #[cDom, cCod] 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨argVals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      simp only [Option.some.injEq] at hev
      subst hev
      obtain ⟨W₁, hw₁, hh₁, hrep⟩ :=
        evalArgs_sound hstd hce hclosed (argTerms := [tDom, Spec.subst tBody .stuck]) rfl hArgs
          0 (Nat.zero_le _) (accTerms := []) (hall.mono hs) (henvRep.mono_steps hs)
          EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ [tDom, Spec.subst tBody .stuck] at hrep
      refine ⟨W₁, hw₁, hh₁, ?_⟩
      unfold ValRep
      exact ⟨⟨htDom, htBody⟩, [tDom, Spec.subst tBody .stuck], ⟨1, rfl⟩, hrep.1.symm,
        fun i hi hti => hrep.2 i hi hti⟩

theorem codeValid_type_induct {env : Decls} {maxBytes : Nat} {cache : Cache}
    {indName : Name} {ind : InductiveVal} {args : Array Code}
    {termEnv argTerms : List Spec.Term}
    (hInd : env.find? indName = some (.inductInfo ind))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel indName 0 = none)
    (hLvl : (ConstantInfo.inductInfo ind).levelParams.length = 0)
    (hArity : argTerms.length = ind.numParams + ind.numIndices)
    (hLen : argTerms.length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv (argTerms[i]'(by omega))) :
    CodeValid env maxBytes cache (.type (some indName) args) termEnv
      (Spec.Term.appList (.const indName 0) argTerms) := by
  intro hclosed
  have hclosedArgs : ∀ x ∈ argTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by omega) hclosed).1
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const indName 0) argTerms) :=
    Spec.Term.Closed.appList trivial hclosedArgs
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only at hev
    cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨argVals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      simp only [Option.some.injEq] at hev
      subst hev
      obtain ⟨W₁, hw₁, hh₁, hrep⟩ :=
        evalArgs_sound hstd hce hclosed hLen hArgs 0 (Nat.zero_le _) (accTerms := [])
          (hall.mono hs) (henvRep.mono_steps hs) EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ argTerms at hrep
      refine ⟨W₁, hw₁, hh₁, ?_⟩
      unfold ValRep
      refine ⟨htGoal, argTerms, ⟨1 + argTerms.length, ?_⟩, hrep.1.symm,
        fun i hi hti => hrep.2 i hi hti⟩
      rw [eval_appList, List.append_nil]
      have hlp_nil : (ConstantInfo.inductInfo ind).levelParams = [] :=
        List.eq_nil_of_length_eq_zero hLvl
      simp [Spec.eval, Spec.step, Spec.constant, hNotPrim 0, hInd, hlp_nil, hArity,
        guard, pure, bind, Option.bind]

theorem EnvRep.extract_tail {cfg : Run.Config} {k : Nat} {W : Array Spec.Term}
    {vals : Array Value} {terms : List Spec.Term}
    (h : EnvRep cfg k W vals terms) (m : Nat) :
    EnvRep cfg k W (vals.extract m vals.size) (terms.drop m) := by
  refine ⟨by simp [h.1], fun i hvi hti => ?_⟩
  simp only [Array.getElem_extract, List.getElem_drop]
  exact h.2 (m + i) (by simp at hvi; omega) (by simp at hti; omega)

theorem forceOrApply_sound {cfg : Run.Config} {depth : Nat} {W : Array Spec.Term}
    {reflVal : Value} {tRefl : Spec.Term} {extra : Array Value} {extraTerms : List Spec.Term}
    {s : State} {r : Run.StepResult s.steps}
    (hRefl : ValRep cfg s.steps W reflVal tRefl)
    (hExtra : EnvRep cfg s.steps W extra extraTerms)
    (hh : HeapOk cfg s.steps W s.heap)
    (hrun : (if extra.isEmpty then Run.force cfg depth reflVal s
             else Run.apply cfg depth reflVal extra s) = some r) :
    ∃ W', WorldExt W W' ∧
      HeapOk cfg r.state.steps W' r.state.heap ∧
      ValRep cfg r.state.steps W' r.val (Spec.Term.appList tRefl extraTerms) := by
  by_cases hemp : extra.isEmpty = true
  · simp only [hemp, ite_true] at hrun
    have hnil : extraTerms = [] := by
      cases extraTerms with
      | nil => rfl
      | cons _ _ =>
        have h0 : extra.size = 0 := by simpa using hemp
        have := hExtra.1; simp [h0] at this
    subst hnil
    obtain ⟨W', hw', hh', hv', _⟩ := force_sound rfl hRefl hh hrun
    exact ⟨W', hw', hh', hv'⟩
  · simp only [hemp, Bool.false_eq_true, ite_false] at hrun
    exact apply_sound rfl hRefl hExtra hh hrun

theorem codeValid_quotMk {env : Decls} {maxBytes : Nat} {cache : Cache}
    {qName : Name} {numLevels : Nat} {qi : QuotVal} {cX : Code}
    {termEnv : List Spec.Term} {tA tR tX : Spec.Term}
    (hQuot : env.find? qName = some (.quotInfo qi))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel qName numLevels = none)
    (hLvl : (ConstantInfo.quotInfo qi).levelParams.length = numLevels)
    (hKind : qi.kind = .ctor)
    (hcA : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tA)
    (hcR : (∀ x ∈ termEnv, Spec.Term.Closed x) → Spec.Term.Closed tR)
    (hX : CodeValid env maxBytes cache cX termEnv tX) :
    CodeValid env maxBytes cache (.prim .quotMk #[.erased, .erased, cX]) termEnv
      (Spec.Term.appList (.const qName numLevels) [tA, tR, tX]) := by
  intro hclosed
  obtain ⟨htX, hrunX⟩ := hX hclosed
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const qName numLevels) [tA, tR, tX]) :=
    ⟨⟨⟨trivial, hcA hclosed⟩, hcR hclosed⟩, htX⟩
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp at hev
    cases hevX : Run.eval cfg depth' cX valEnv s with
    | none => simp [hevX] at hev
    | some rx =>
      simp only [hevX, Option.some.injEq] at hev
      subst hev
      obtain ⟨W₁, hw₁, hh₁, hv₁⟩ :=
        hrunX cfg rfl rfl hstd hce k hall W valEnv henvRep depth' s hs rx hh hevX
      refine ⟨W₁, hw₁, hh₁, ?_⟩
      unfold ValRep
      refine ⟨htGoal, tX, ⟨4, ?_⟩, hv₁⟩
      have hev4 := eval_appList cfg.env cfg.maxBytes 1 (.const qName numLevels) [tA, tR, tX] []
      simp only [List.length_cons, List.length_nil, List.append_nil] at hev4
      rw [show (4 : Nat) = 1 + 3 from rfl, hev4]
      simp [Spec.eval, Spec.step, Spec.constant, hNotPrim 0, hQuot, hLvl, hKind,
        guard, pure, bind, Option.bind]

theorem codeValid_quotLift {env : Decls} {maxBytes : Nat} {cache : Cache}
    {qName : Name} {numLevels : Nat} {qi : QuotVal} {args : Array Code}
    {termEnv extraTerms : List Spec.Term} {tA tR tB tF tH tMajor : Spec.Term}
    (hQuot : env.find? qName = some (.quotInfo qi))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel qName numLevels = none)
    (hLvl : (ConstantInfo.quotInfo qi).levelParams.length = numLevels)
    (hKind : qi.kind = .lift)
    (hLen : ([tA, tR, tB, tF, tH, tMajor] ++ extraTerms).length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv
        (([tA, tR, tB, tF, tH, tMajor] ++ extraTerms)[i]'(by omega))) :
    CodeValid env maxBytes cache (.prim .quotLift args) termEnv
      (Spec.Term.appList (.const qName numLevels) ([tA, tR, tB, tF, tH, tMajor] ++ extraTerms)) := by
  intro hclosed
  let allTerms := [tA, tR, tB, tF, tH, tMajor] ++ extraTerms
  have hclosedAll : ∀ x ∈ allTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by simp [allTerms] at hi hLen; omega) hclosed).1
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const qName numLevels) allTerms) :=
    Spec.Term.Closed.appList trivial hclosedAll
  have hsz6 : ¬ (args.size < 6) := by simp at hLen; omega
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only [hsz6, ite_false] at hev
    cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvrep⟩ :=
        evalArgs_sound hstd hce hclosed hLen hArgs 0 (Nat.zero_le _) (accTerms := [])
          (hall.mono hs) (henvRep.mono_steps hs) EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ allTerms at hvrep
      have hv6 : vals.size ≥ 6 := by have := hvrep.1; simp [allTerms] at this; omega
      simp only [hv6, dite_true] at hev
      have hF_rep : ValRep cfg s₁.steps W₁ (vals[3]'(by omega)) tF := by
        simpa [allTerms] using hvrep.2 3 (by omega) (by simp [allTerms])
      have hMaj_rep : ValRep cfg s₁.steps W₁ (vals[5]'(by omega)) tMajor := by
        simpa [allTerms] using hvrep.2 5 (by omega) (by simp [allTerms])
      have hExtra_rep : EnvRep cfg s₁.steps W₁ (vals.extract 6 vals.size) extraTerms := by
        simpa [allTerms] using EnvRep.extract_tail hvrep 6
      cases hfq : Run.force cfg depth' (vals[5]'(by omega)) s₁ with
      | none => simp [hfq] at hev
      | some rq =>
        simp only [hfq] at hev
        obtain ⟨W₂, hw₂, hh₂, hvq, _⟩ := force_sound rfl hMaj_rep hh₁ hfq
        cases hqv : rq.val with
        | quot rep =>
          rw [hqv] at hev hvq
          dsimp only at hev
          unfold ValRep at hvq
          obtain ⟨_, tInner, ⟨fMaj, hfMaj⟩, hrep_inner⟩ := hvq
          have hF₂ := mono_world hw₂ (mono_steps rq.le hF_rep)
          have hEx₂ := (hExtra_rep.mono_steps rq.le).mono_world hw₂
          have hcomb_rep : EnvRep cfg rq.state.steps W₂
              (#[rep] ++ vals.extract 6 vals.size) (tInner :: extraTerms) := by
            have h1 : EnvRep cfg rq.state.steps W₂ #[rep] [tInner] :=
              ⟨rfl, fun i hi _ => by
                cases i with
                | zero => exact hrep_inner
                | succ _ => simp at hi⟩
            exact h1.append hEx₂
          cases happ : Run.apply cfg (depth' + 1) (vals[3]'(by omega))
              (#[rep] ++ vals.extract 6 vals.size) rq.state with
          | none => simp [happ] at hev
          | some res =>
            simp only [happ, Option.some.injEq] at hev
            subst hev
            obtain ⟨W₃, hw₃, hh₃, hv₃⟩ := apply_sound rfl hF₂ hcomb_rep hh₂ happ
            have hr_ql : ReducesTo cfg.env cfg.maxBytes
                (Spec.Term.appList (.const qName numLevels) allTerms)
                (Spec.Term.appList tF (tInner :: extraTerms)) := by
              have hcEx : ∀ x ∈ extraTerms, Spec.Term.Closed x := hEx₂.closed_terms
              have hcF : Spec.Term.Closed tF := hF_rep.closed
              refine ⟨htGoal, Spec.Term.Closed.appList hcF (fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · exact hrep_inner.closed
                  · exact hcEx x hmem),
                fun fuel outExtra svOut hevOut => ?_⟩
              let F := max fuel fMaj
              refine ⟨(F + 1) + allTerms.length, ?_⟩
              rw [eval_appList]
              have hfMaj' := eval_mono (f₂ := F) (Nat.le_max_right fuel fMaj) hfMaj
              have hevOut' := eval_of_eval_appList (F := F) hevOut (Nat.le_max_left fuel fMaj)
              have hall_app : allTerms ++ outExtra =
                  tA :: tR :: tB :: tF :: tH :: tMajor :: (extraTerms ++ outExtra) := by
                simp [allTerms]
              rw [hall_app]
              simp only [Spec.eval, Spec.step, Spec.constant, hNotPrim F, hQuot,
                hLvl, hKind, beq_self_eq_true, guard, ite_true, pure, bind, Option.bind, hfMaj']
              simpa using hevOut'
            exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, of_reducesTo hr_ql hv₃⟩
        | _ =>
          rw [hqv] at hev
          simp only [Option.some.injEq] at hev
          subst hev
          exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htGoal⟩

theorem codeValid_quotRecCheck {env : Decls} {maxBytes : Nat} {cache : Cache}
    {args : Array Code} {termEnv extraTerms : List Spec.Term}
    {tTy tX tM tRefl tY tPf : Spec.Term}
    (hHasEq : Spec.hasEqRec env = true)
    (hQuotTr : (tPf.isAppOfArity ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport env) = true)
    (hLen : ([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms).length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv
        (([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms)[i]'(by omega))) :
    CodeValid env maxBytes cache (.prim .quotRecCheck args) termEnv
      (Spec.Term.appList (.const ``Eq.rec 2) ([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms)) := by
  intro hclosed
  let allTerms := [tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms
  have hclosedAll : ∀ x ∈ allTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by simp [allTerms] at hi hLen; omega) hclosed).1
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const ``Eq.rec 2) allTerms) :=
    Spec.Term.Closed.appList trivial hclosedAll
  have hsz6 : ¬ (args.size < 6) := by simp at hLen; omega
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only [hsz6, ite_false] at hev
    cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvrep⟩ :=
        evalArgs_sound hstd hce hclosed hLen hArgs 0 (Nat.zero_le _) (accTerms := [])
          (hall.mono hs) (henvRep.mono_steps hs) EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ allTerms at hvrep
      have hv6 : vals.size ≥ 6 := by have := hvrep.1; simp [allTerms] at this; omega
      simp only [hv6, dite_true] at hev
      have hRefl_rep : ValRep cfg s₁.steps W₁ (vals[3]'(by omega)) tRefl := by
        simpa [allTerms] using hvrep.2 3 (by omega) (by simp [allTerms])
      have hY_rep : ValRep cfg s₁.steps W₁ (vals[4]'(by omega)) tY := by
        simpa [allTerms] using hvrep.2 4 (by omega) (by simp [allTerms])
      have hExtra_rep : EnvRep cfg s₁.steps W₁ (vals.extract 6 vals.size) extraTerms := by
        simpa [allTerms] using EnvRep.extract_tail hvrep 6
      cases hfy : Run.force cfg depth' (vals[4]'(by omega)) s₁ with
      | none => simp [hfy] at hev
      | some ry =>
        simp only [hfy] at hev
        obtain ⟨W₂, hw₂, hh₂, hvy, _⟩ := force_sound rfl hY_rep hh₁ hfy
        cases hyv : ry.val with
        | quot rep =>
          rw [hyv] at hev hvy
          dsimp only at hev
          unfold ValRep at hvy
          obtain ⟨_, tInner, ⟨fY, hfY⟩, _⟩ := hvy
          have hRefl₂ := mono_world hw₂ (mono_steps ry.le hRefl_rep)
          have hEx₂ := (hExtra_rep.mono_steps ry.le).mono_world hw₂
          cases hfa : (if (vals.extract 6 vals.size).isEmpty then
              Run.force cfg (depth' + 1) (vals[3]'(by omega)) ry.state
            else Run.apply cfg (depth' + 1) (vals[3]'(by omega))
              (vals.extract 6 vals.size) ry.state) with
          | none =>
            by_cases hemp : (vals.extract 6 vals.size).isEmpty = true <;> simp [hemp] at hfa hev <;> simp [hfa] at hev
          | some r₃ =>
            have hr_eq : some (r₃.widen (Nat.le_trans ry.le hle₁)) = some r := by
              by_cases hemp : (vals.extract 6 vals.size).isEmpty = true <;> simp [hemp] at hfa hev <;> simpa [hfa] using hev
            simp only [Option.some.injEq] at hr_eq
            subst hr_eq
            obtain ⟨W₃, hw₃, hh₃, hv₃⟩ := forceOrApply_sound hRefl₂ hEx₂ hh₂ hfa
            have hr_eqRec : ReducesTo cfg.env cfg.maxBytes
                (Spec.Term.appList (.const ``Eq.rec 2) allTerms)
                (Spec.Term.appList tRefl extraTerms) := by
              refine ⟨htGoal, Spec.Term.Closed.appList hRefl_rep.closed hEx₂.closed_terms,
                fun fuel outExtra svOut hevOut => ?_⟩
              let F := max fuel fY
              refine ⟨(F + 1) + allTerms.length, ?_⟩
              rw [eval_appList]
              have hfY' := eval_mono (f₂ := F) (Nat.le_max_right fuel fY) hfY
              have hevOut' := eval_of_eval_appList (F := F) hevOut (Nat.le_max_left fuel fY)
              have hall_app : allTerms ++ outExtra =
                  tTy :: tX :: tM :: tRefl :: tY :: tPf :: (extraTerms ++ outExtra) := by
                simp [allTerms]
              rw [hall_app]
              have hisQ : Spec.isQuot (Spec.eval cfg.env cfg.maxBytes F) tY = true := by
                simp [Spec.isQuot, hfY']
              have ⟨hpf6, hqtr⟩ := Bool.and_eq_true_iff.mp hQuotTr
              simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hHasEq,
                Spec.eqRec, hpf6, hqtr, hisQ, guard, pure, bind, Option.bind, hevOut']
            exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, of_reducesTo hr_eqRec hv₃⟩
        | _ =>
          rw [hyv] at hev
          simp only [Option.some.injEq] at hev
          subst hev
          exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htGoal⟩

theorem reducesTo_eqRec_skip {env : Decls} {maxBytes : Nat}
    {tTy tX tM tRefl tY tPf : Spec.Term} {extraTerms : List Spec.Term}
    (hHasEq : Spec.hasEqRec env = true)
    (hSkip : (tPf.isAppOfArity ``Eq.refl 2 || tTy.isProp env 0) = true)
    (hClosedAll : ∀ x ∈ [tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms, Spec.Term.Closed x) :
    ReducesTo env maxBytes
      (Spec.Term.appList (.const ``Eq.rec 2) ([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms))
      (Spec.Term.appList tRefl extraTerms) := by
  let allTerms := [tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms
  have hcRefl : Spec.Term.Closed tRefl := hClosedAll tRefl (by simp)
  have hcExtra : ∀ x ∈ extraTerms, Spec.Term.Closed x :=
    fun x hx => hClosedAll x (List.mem_append_right _ hx)
  refine ⟨Spec.Term.Closed.appList trivial hClosedAll,
    Spec.Term.Closed.appList hcRefl hcExtra,
    fun fuel outExtra svOut hevOut => ?_⟩
  have hevOut' := eval_of_eval_appList (F := fuel) hevOut (Nat.le_refl fuel)
  refine ⟨(fuel + 1) + allTerms.length, ?_⟩
  rw [eval_appList]
  have hall_app : allTerms ++ outExtra =
      tTy :: tX :: tM :: tRefl :: tY :: tPf :: (extraTerms ++ outExtra) := by
    simp [allTerms]
  rw [hall_app]
  have hguard : (tPf.isAppOfArity ``Eq.refl 2 || tTy.isProp env 0 ||
      (tPf.isAppOfArity ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport env &&
        Spec.isQuot (Spec.eval env maxBytes fuel) tY) ||
      Spec.sameData env (Spec.eval env maxBytes fuel) fuel [tX] [tY]) = true := by
    rcases Bool.or_eq_true_iff.mp hSkip with h1 | h2
    · simp [h1]
    · simp [h2]
  simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hHasEq,
    Spec.eqRec, hguard, guard, pure, bind, Option.bind, hevOut']

theorem codeValid_eqRec {env : Decls} {maxBytes : Nat} {cache : Cache}
    {args : Array Code} {termEnv extraTerms : List Spec.Term}
    {tTy tX tM tRefl tY tPf : Spec.Term}
    (hHasEq : Spec.hasEqRec env = true)
    (hLen : ([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms).length = args.size)
    (hArgs : ∀ (i : Nat) (hi : i < args.size),
      CodeValid env maxBytes cache args[i] termEnv
        (([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms)[i]'(by omega))) :
    CodeValid env maxBytes cache (.prim .eqRec args) termEnv
      (Spec.Term.appList (.const ``Eq.rec 2) ([tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms)) := by
  intro hclosed
  let allTerms := [tTy, tX, tM, tRefl, tY, tPf] ++ extraTerms
  have hclosedAll : ∀ x ∈ allTerms, Spec.Term.Closed x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (hArgs i (by simp [allTerms] at hi hLen; omega) hclosed).1
  have htGoal : Spec.Term.Closed (Spec.Term.appList (.const ``Eq.rec 2) allTerms) :=
    Spec.Term.Closed.appList trivial hclosedAll
  have hsz6 : ¬ (args.size < 6) := by simp at hLen; omega
  refine ⟨htGoal, fun cfg henv hmb hstd hce k hall W valEnv henvRep depth s hs r hh hev => ?_⟩
  subst henv hmb
  unfold Run.eval at hev
  cases depth with
  | zero => simp at hev
  | succ depth' =>
    simp only [hsz6, ite_false] at hev
    cases heva : Run.evalArgs cfg depth' false args 0 #[] valEnv s with
    | none => simp [heva] at hev
    | some rargs =>
      rcases rargs with ⟨⟨vals, s₁⟩, hle₁⟩
      rw [Array.mkEmpty_eq, heva] at hev
      dsimp only at hev
      obtain ⟨W₁, hw₁, hh₁, hvrep⟩ :=
        evalArgs_sound hstd hce hclosed hLen hArgs 0 (Nat.zero_le _) (accTerms := [])
          (hall.mono hs) (henvRep.mono_steps hs) EnvRep.nil (heapOk_mono_steps hs hh) heva
      change EnvRep _ _ _ _ allTerms at hvrep
      have hv6 : vals.size ≥ 6 := by have := hvrep.1; simp [allTerms] at this; omega
      simp only [hv6, dite_true] at hev
      have hX_rep : ValRep cfg s₁.steps W₁ (vals[1]'(by omega)) tX := by
        simpa [allTerms] using hvrep.2 1 (by omega) (by simp [allTerms])
      have hRefl_rep : ValRep cfg s₁.steps W₁ (vals[3]'(by omega)) tRefl := by
        simpa [allTerms] using hvrep.2 3 (by omega) (by simp [allTerms])
      have hY_rep : ValRep cfg s₁.steps W₁ (vals[4]'(by omega)) tY := by
        simpa [allTerms] using hvrep.2 4 (by omega) (by simp [allTerms])
      have hExtra_rep : EnvRep cfg s₁.steps W₁ (vals.extract 6 vals.size) extraTerms := by
        simpa [allTerms] using EnvRep.extract_tail hvrep 6
      have cmp_valOk : ∀ {k₀ : Nat} {W₀ : Array Spec.Term} {a b : Value}
          {more : List (Value × Value)},
          (∃ t, ValRep cfg k₀ W₀ a t) →
          (∃ t, ValRep cfg k₀ W₀ b t) →
          Compare.compareHead cfg.env a b = some more →
          ∀ p ∈ more, (∃ t, ValRep cfg k₀ W₀ p.1 t) ∧ (∃ t, ValRep cfg k₀ W₀ p.2 t) := by
        intro k₀ W₀ a b more ⟨ta, ha⟩ ⟨tb, hb⟩ hcmp p hp
        have zip_mem : ∀ {l₁ l₂ : List Value} {q : Value × Value},
            q ∈ l₁.zip l₂ → q.1 ∈ l₁ ∧ q.2 ∈ l₂ := by
          intro l₁
          induction l₁ with
          | nil => intro _ _ h; simp at h
          | cons x xs ihz =>
            intro l₂ q h
            cases l₂ with
            | nil => simp at h
            | cons y ys =>
              rcases List.mem_cons.mp h with rfl | htl
              · exact ⟨List.mem_cons_self, List.mem_cons_self⟩
              · obtain ⟨h1, h2⟩ := ihz htl
                exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem y h2⟩
        cases a <;> cases b <;>
          (unfold ValRep at ha hb; simp only [Compare.compareHead] at hcmp)
        all_goals try contradiction
        case nat.nat => split at hcmp <;> simp at hcmp; subst hcmp; simp at hp
        case int.int => split at hcmp <;> simp at hcmp; subst hcmp; simp at hp
        case word.word => split at hcmp <;> simp at hcmp; subst hcmp; simp at hp
        case quot.quot q₁ q₂ =>
          simp at hcmp; subst hcmp
          rcases List.mem_singleton.mp hp with rfl
          obtain ⟨_, t₁, _, h₁⟩ := ha; obtain ⟨_, t₂, _, h₂⟩ := hb
          exact ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
        case type.type _ as₁ _ as₂ =>
          split at hcmp <;> simp at hcmp
          next =>
            subst hcmp
            obtain ⟨hm₁, hm₂⟩ := zip_mem hp
            obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hm₁
            obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hm₂
            obtain ⟨_, ts₁, _, hl₁, hfs₁⟩ := ha
            obtain ⟨_, ts₂, _, hl₂, hfs₂⟩ := hb
            have hlt₁ : i₁ < as₁.size := by simpa using hi₁
            have hlt₂ : i₂ < as₂.size := by simpa using hi₂
            rw [← heq₁, ← heq₂]
            simp only [Array.getElem_toList]
            exact ⟨⟨_, hfs₁ i₁ hlt₁ (by omega)⟩, ⟨_, hfs₂ i₂ hlt₂ (by omega)⟩⟩
        case ctor.ctor _ _ fs₁ _ _ fs₂ =>
          split at hcmp <;> simp at hcmp
          next =>
            subst hcmp
            obtain ⟨hm₁, hm₂⟩ := zip_mem hp
            have hm₁' : p.1 ∈ fs₁.toList := mem_of_mem_take (by simpa using hm₁)
            have hm₂' : p.2 ∈ fs₂.toList := mem_of_mem_take (by simpa using hm₂)
            obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hm₁'
            obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hm₂'
            obtain ⟨_, ts₁, _, hl₁, hfs₁⟩ := ha
            obtain ⟨_, ts₂, _, hl₂, hfs₂⟩ := hb
            have hlt₁ : i₁ < fs₁.size := by simpa using hi₁
            have hlt₂ : i₂ < fs₂.size := by simpa using hi₂
            rw [← heq₁, ← heq₂]
            simp only [Array.getElem_toList]
            exact ⟨⟨_, hfs₁ i₁ hlt₁ (by omega)⟩, ⟨_, hfs₂ i₂ hlt₂ (by omega)⟩⟩
        case array.array _ xs₁ _ xs₂ =>
          split at hcmp <;> simp at hcmp
          next =>
            subst hcmp
            obtain ⟨hm₁, hm₂⟩ := zip_mem hp
            obtain ⟨i₁, hi₁, heq₁⟩ := List.getElem_of_mem hm₁
            obtain ⟨i₂, hi₂, heq₂⟩ := List.getElem_of_mem hm₂
            obtain ⟨_, _, _, el₁, _, _, hl₁, hel₁⟩ := ha
            obtain ⟨_, _, _, el₂, _, _, hl₂, hel₂⟩ := hb
            rw [← heq₁, ← heq₂]
            exact ⟨⟨_, hel₁ i₁ hi₁ (by omega)⟩, ⟨_, hel₂ i₂ hi₂ (by omega)⟩⟩
      have sd_heapOk : ∀ (n : Nat) {W₀ : Array Spec.Term} {ps : List (Value × Value)}
          {st st' : State} {ok₀ : Bool} {hle₀ : st'.steps ≤ st.steps},
          st.steps = n →
          (∀ p ∈ ps, (∃ t, ValRep cfg st.steps W₀ p.1 t) ∧ (∃ t, ValRep cfg st.steps W₀ p.2 t)) →
          HeapOk cfg st.steps W₀ st.heap →
          Run.sameData cfg depth' ps st = some ⟨(ok₀, st'), hle₀⟩ →
          ∃ W', WorldExt W₀ W' ∧ HeapOk cfg st'.steps W' st'.heap := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro W₀ ps st st' ok₀ hle₀ hsn hps hhp hsd₀
          cases ps with
          | nil =>
            unfold Run.sameData at hsd₀
            have hst : st = st' := congrArg (·.1.2) (Option.some.inj hsd₀)
            subst hst
            exact ⟨W₀, WorldExt.refl W₀, hhp⟩
          | cons pq rest =>
            rcases pq with ⟨px, py⟩
            unfold Run.sameData at hsd₀
            cases htick : Run.tick? st with
            | none => simp [htick] at hsd₀
            | some st₁_sub =>
              rcases st₁_sub with ⟨st₁, hlt⟩
              simp only [htick] at hsd₀
              have hhp₁ : HeapOk cfg st₁.steps W₀ st₁.heap := by
                rw [tick?_heap htick]; exact heapOk_mono_steps (Nat.le_of_lt hlt) hhp
              obtain ⟨⟨tx₀, hpx₀⟩, ⟨ty₀, hpy₀⟩⟩ := hps (px, py) List.mem_cons_self
              cases hfx : Run.force cfg depth' px st₁ with
              | none => simp [hfx] at hsd₀
              | some rx =>
                simp only [hfx] at hsd₀
                obtain ⟨Wa, hwa, hha, hvxa, _⟩ :=
                  force_sound rfl (mono_steps (Nat.le_of_lt hlt) hpx₀) hhp₁ hfx
                cases hfy : Run.force cfg depth' py rx.state with
                | none => simp [hfy] at hsd₀
                | some ry =>
                  simp only [hfy] at hsd₀
                  obtain ⟨Wb, hwb, hhb, hvyb, _⟩ :=
                    force_sound rfl
                      (mono_world hwa (mono_steps (Nat.le_trans rx.le (Nat.le_of_lt hlt)) hpy₀))
                      hha hfy
                  have hwab : WorldExt W₀ Wb := hwa.trans hwb
                  have hry_lt : ry.state.steps < st.steps :=
                    Nat.lt_of_le_of_lt ry.le (Nat.lt_of_le_of_lt rx.le hlt)
                  cases hcmp : Compare.compareHead cfg.env rx.val ry.val with
                  | none =>
                    simp only [hcmp, Option.some.injEq] at hsd₀
                    have hst : ry.state = st' := congrArg (·.1.2) hsd₀
                    subst hst
                    exact ⟨Wb, hwab, hhb⟩
                  | some more =>
                    simp only [hcmp] at hsd₀
                    cases hrec : Run.sameData cfg depth' (more ++ rest) ry.state with
                    | none => simp [hrec] at hsd₀
                    | some rrec =>
                      simp only [hrec, Option.some.injEq] at hsd₀
                      have hok_eq : rrec.1.1 = ok₀ := congrArg (·.1.1) hsd₀
                      have hst_eq : rrec.1.2 = st' := congrArg (·.1.2) hsd₀
                      rcases rrec with ⟨⟨ok_r, st_r⟩, hle_r⟩
                      dsimp at hok_eq hst_eq; subst hok_eq hst_eq
                      have hmore_ok := cmp_valOk
                        ⟨tx₀, mono_world hwb (mono_steps ry.le hvxa)⟩
                        ⟨ty₀, hvyb⟩ hcmp
                      have hall_ps : ∀ p ∈ more ++ rest,
                          (∃ t, ValRep cfg ry.state.steps Wb p.1 t) ∧
                          (∃ t, ValRep cfg ry.state.steps Wb p.2 t) := by
                        intro p hp
                        rcases List.mem_append.mp hp with hm | hr
                        · exact hmore_ok p hm
                        · obtain ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩ := hps p (List.mem_cons_of_mem _ hr)
                          exact ⟨⟨t1, mono_world hwab (mono_steps (Nat.le_of_lt hry_lt) h1)⟩,
                                 ⟨t2, mono_world hwab (mono_steps (Nat.le_of_lt hry_lt) h2)⟩⟩
                      obtain ⟨Wc, hwc, hhc⟩ :=
                        ih ry.state.steps (hsn ▸ hry_lt) rfl hall_ps hhb hrec
                      exact ⟨Wc, hwab.trans hwc, hhc⟩
      cases hsd : Run.sameData cfg depth' [(vals[1]'(by omega), vals[4]'(by omega))] s₁ with
      | none => simp [hsd] at hev
      | some rsd =>
        rcases rsd with ⟨⟨ok, s₂⟩, hle₂⟩
        simp only [hsd] at hev
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hev
          subst hev
          obtain ⟨W₂, hw₂, hh₂⟩ := sd_heapOk s₁.steps rfl
            (fun p hp => by
              rcases List.mem_singleton.mp hp with rfl
              exact ⟨⟨tX, hX_rep⟩, ⟨tY, hY_rep⟩⟩)
            hh₁ hsd
          exact ⟨W₂, hw₁.trans hw₂, hh₂, of_stuck htGoal⟩
        | true =>
          simp only [ite_true] at hev
          obtain ⟨W₂, hw₂, hh₂, fSD, hfSD⟩ :=
            sameData_sound_fuel hstd (termA := [tX]) (termB := [tY]) rfl rfl
              (fun i hi => by
                have h0 : i = 0 := by simp at hi; omega
                subst h0; exact ⟨hX_rep, hY_rep⟩)
              hh₁ hsd
          have hRefl₂ := mono_world hw₂ (mono_steps hle₂ hRefl_rep)
          have hEx₂ := (hExtra_rep.mono_steps hle₂).mono_world hw₂
          cases hfa : (if (vals.extract 6 vals.size).isEmpty then
              Run.force cfg (depth' + 1) (vals[3]'(by omega)) s₂
            else Run.apply cfg (depth' + 1) (vals[3]'(by omega))
              (vals.extract 6 vals.size) s₂) with
          | none =>
            by_cases hemp : (vals.extract 6 vals.size).isEmpty = true <;> simp [hemp] at hfa hev <;> simp [hfa] at hev
          | some r₃ =>
            have hr_eq : some (r₃.widen (Nat.le_trans hle₂ hle₁)) = some r := by
              by_cases hemp : (vals.extract 6 vals.size).isEmpty = true <;> simp [hemp] at hfa hev <;> simpa [hfa] using hev
            simp only [Option.some.injEq] at hr_eq
            subst hr_eq
            obtain ⟨W₃, hw₃, hh₃, hv₃⟩ := forceOrApply_sound hRefl₂ hEx₂ hh₂ hfa
            have hr_eqRec : ReducesTo cfg.env cfg.maxBytes
                (Spec.Term.appList (.const ``Eq.rec 2) allTerms)
                (Spec.Term.appList tRefl extraTerms) := by
              refine ⟨htGoal, Spec.Term.Closed.appList hRefl_rep.closed hEx₂.closed_terms,
                fun fuel outExtra svOut hevOut => ?_⟩
              let F := max fuel fSD
              refine ⟨(F + 1) + allTerms.length, ?_⟩
              rw [eval_appList]
              have hfSD' := sameData_mono_fuel (f₂ := F) (c₂ := F)
                (Nat.le_max_right fuel fSD) (Nat.le_max_right fuel fSD) hfSD
              have hevOut' := eval_of_eval_appList (F := F) hevOut (Nat.le_max_left fuel fSD)
              have hall_app : allTerms ++ outExtra =
                  tTy :: tX :: tM :: tRefl :: tY :: tPf :: (extraTerms ++ outExtra) := by
                simp [allTerms]
              rw [hall_app]
              simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hHasEq,
                Spec.eqRec, hfSD', guard, pure, bind, Option.bind, hevOut']
            exact ⟨W₃, (hw₁.trans hw₂).trans hw₃, hh₃, of_reducesTo hr_eqRec hv₃⟩

/-! ## Top-level `Run.execute` soundness -/

theorem execute_observe_sound {env : Decls} {maxBytes : Nat} {cache : Cache}
    {code : Code} {t : Spec.Term} {fuel maxDepth : Nat} {b : Bool}
    (hCache : Cache.CoreValid env maxBytes cache)
    (hCode : CodeValid env maxBytes cache code [] t)
    (hExec : (Run.execute env cache code fuel maxDepth maxBytes).answer =
      if b then .true else .false) :
    ∃ specFuel, Spec.observe (Spec.eval env maxBytes specFuel t []) =
      if b then .true else .false := by
  unfold Run.execute at hExec
  have hEns : ∀ c', Run.ensureStdInit env cache = some c' →
      Compare.checkStdInit env = true ∧ Cache.CoreValid env maxBytes c' ∧ CacheExt cache c' := by
    intro c' hens
    unfold Run.ensureStdInit at hens
    by_cases hsi : cache.stdInit = true
    · simp only [hsi, ite_true, Option.some.injEq] at hens
      subst hens
      exact ⟨hCache.2.1 hsi, hCache, CacheExt.refl cache⟩
    · simp only [hsi, Bool.false_eq_true, ite_false] at hens
      split at hens <;> simp at hens
      next hchk =>
        subst hens
        exact ⟨hchk, Cache.coreValid_markStdInit hCache hchk, CacheExt.markStdInit cache⟩
  cases hens : Run.ensureStdInit env cache with
  | none =>
    simp only [hens] at hExec
    cases b <;> simp at hExec
  | some cache' =>
    obtain ⟨hStd, hValid', hExt⟩ := hEns cache' hens
    simp only [hens] at hExec
    let cfg : Run.Config := { env, cache := cache', maxBytes, maxDepth }
    let s₀ : State := { steps := fuel }
    cases hev : Run.eval cfg maxDepth code #[] s₀ with
    | none =>
      simp only [cfg, s₀, hev] at hExec
      cases b <;> simp at hExec
    | some r₁ =>
      simp only [cfg, s₀, hev] at hExec
      have hall : AllDeclsOk cfg fuel :=
        Cache.allDeclsOk_of_coreValid (cfg := cfg) hStd hValid' fuel
      obtain ⟨_, hrun⟩ := hCode (fun _ hx => by simp at hx)
      obtain ⟨W₁, _, hh₁, hv₁⟩ :=
        hrun cfg rfl rfl hStd hExt fuel hall #[] #[] EnvRep.nil
          maxDepth s₀ (Nat.le_refl _) r₁ (heapOk_empty cfg fuel) hev
      cases hforce : Run.force cfg maxDepth r₁.val r₁.state with
      | none =>
        simp only [cfg, hforce] at hExec
        cases b <;> simp at hExec
      | some r₂ =>
        simp only [cfg, hforce] at hExec
        obtain ⟨W₂, _, _, hv₂, _⟩ := force_sound rfl hv₁ hh₁ hforce
        cases hval : r₂.val with
        | ctor name tag fs =>
          rw [hval] at hExec hv₂
          unfold ValRep at hv₂
          obtain ⟨_, ts, hce, hlen_ts, _⟩ := hv₂
          by_cases htrue : (fs.isEmpty && name == ``Bool.true) = true
          · simp only [htrue, ite_true] at hExec
            cases b with
            | false => simp at hExec
            | true =>
              have ⟨hemp, hnm⟩ := Bool.and_eq_true_iff.mp htrue
              have hnm_eq : name = ``Bool.true := beq_iff_eq.mp hnm
              have hts_nil : ts = [] := by
                cases ts with
                | nil => rfl
                | cons _ _ =>
                  have h0 : fs.size = 0 := by simpa using hemp
                  simp [h0] at hlen_ts
              subst hnm_eq hts_nil
              obtain ⟨specFuel, hspec⟩ := hce.evalTo_of_ne (name_str_ne (by decide)) (name_str_ne (by decide))
              exact ⟨specFuel, by simp [cfg, hspec, Spec.observe]⟩
          · simp only [htrue, Bool.false_eq_true, ite_false] at hExec
            by_cases hfalse : (fs.isEmpty && name == ``Bool.false) = true
            · simp only [hfalse, ite_true] at hExec
              cases b with
              | true => simp at hExec
              | false =>
                have ⟨hemp, hnm⟩ := Bool.and_eq_true_iff.mp hfalse
                have hnm_eq : name = ``Bool.false := beq_iff_eq.mp hnm
                have hts_nil : ts = [] := by
                  cases ts with
                  | nil => rfl
                  | cons _ _ =>
                    have h0 : fs.size = 0 := by simpa using hemp
                    simp [h0] at hlen_ts
                subst hnm_eq hts_nil
                obtain ⟨specFuel, hspec⟩ := hce.evalTo_of_ne (name_str_ne (by decide)) (name_str_ne (by decide))
                exact ⟨specFuel, by simp [cfg, hspec, Spec.observe]⟩
            · simp only [hfalse, Bool.false_eq_true, ite_false] at hExec
              cases b <;> simp at hExec
        | _ =>
          rw [hval] at hExec
          dsimp only at hExec
          cases b <;> simp at hExec

theorem execute_evalBool_sound {env : Decls} {maxBytes : Nat} {cache : Cache}
    {e : Expr} {code : Code} {fuel maxDepth : Nat} {b : Bool}
    (hCache : Cache.CoreValid env maxBytes cache)
    (hClosed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (hCode : CodeValid env maxBytes cache code [] (Spec.term e))
    (hExec : (Run.execute env cache code fuel maxDepth maxBytes).answer =
      if b then .true else .false) :
    ∃ specFuel, Spec.evalBool env e specFuel maxBytes = if b then .true else .false := by
  obtain ⟨specFuel, hobs⟩ := execute_observe_sound hCache hCode hExec
  exact ⟨specFuel, by simp [Spec.evalBool, hClosed, hobs]⟩

end ValRep

end

end Lean.Kernel.VM


