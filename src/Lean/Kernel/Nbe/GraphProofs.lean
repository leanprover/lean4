/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Init.Data.List.Control
import Init.Data.Array.Zip
import Init.Data.Int.Lemmas
import Init.Data.Nat.Div.Basic
import Init.Data.List.Nat.Range
import Init.Data.UInt.Lemmas
import Init.Data.UInt.Bitwise
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.TakeDrop
import Init.Data.Array.Lemmas
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.DeriveProofs
import all Lean.Kernel.Nbe.Graph
import all Lean.Kernel.Nbe.ByteEq
import all Lean.Kernel.Nbe.ByteEqProofs
import all Lean.Kernel.Nbe.ListDecisionProofs
import all Lean.Kernel.Nbe.Derive
import all Lean.Declaration
import all Lean.Expr
import Init.Data.List.Find
import Init.Data.List.Range
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.TakeDrop
import Init.Data.Option.Lemmas
import Init.ByCases

/-!
A cached value represents the result for every substitution represented by
the key. The proof uses the live-variable mask to transfer the substitution
between matching keys. It then simulates evaluation by direct substitution.
-/

namespace Lean.Kernel.Nbe.Graph

section

open Machine Soundness

variable {ctx : Context} {σ : Nat → Spec.Term} {m n : UInt64} {i : Nat}
  {a b : Cell} {xs ys : Args} {t : Spec.Term} {ts : List Spec.Term}

def Live (m : UInt64) (i : Nat) : Prop := m = -1 ∨ m.toNat.testBit i

theorem Live.nonzero (h : Live m i) : m ≠ 0 := by
  intro e; subst m; simp [Live, show (0 : UInt64) ≠ -1 by decide] at h

theorem Live.low (h : Live m 0) : m &&& 1 ≠ 0 := by
  rcases h with h | h
  · subst m; decide
  · simp only [Nat.testBit_zero, decide_eq_true_eq] at h
    rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change m.toNat &&& 1 ≠ 0
    simp [Nat.and_one_is_mod, h]

theorem Live.left (h : Live m i) : Live (m ||| n) i := by
  rcases h with h | h
  · exact .inl (by simp [h])
  · exact .inr (by simp [UInt64.toNat_or, Nat.testBit_or, h])

theorem Live.right (h : Live n i) : Live (m ||| n) i := by
  rw [UInt64.or_comm]; exact h.left

theorem Live.next (h : Live m (i+1)) : Live (shift m) i := by
  unfold shift; split
  · rename_i hm; exact .inl (eq_of_beq hm)
  · rename_i hn
    simp only [beq_iff_eq] at hn
    have e := h.resolve_left hn
    right
    rw [UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
    change m.toNat.testBit (1+i) = true
    rw [Nat.add_comm]; exact e

theorem Live.var (i : Nat) : Live (C.var i).free i := by
  simp only [C.free]
  split
  · rename_i h
    right
    rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    have hi : i.toUInt64.toNat % 64 = i := by
      change i % 2^64 % 64 = i; omega
    rw [hi]
    simp [show i < 64 by omega, Nat.testBit_zero]
  · exact .inl rfl

theorem sameVars_at (h : (sameVars m xs ys).val = true) (hi : Live m i)
    (hy : ys[i]? = some b) : ∃ a, xs[i]? = some a ∧ (same a b).val = true := by
  induction i generalizing m xs ys with
  | zero =>
    cases ys <;> simp at hy
    subst b
    cases xs <;> simp [sameVars, hi.nonzero, hi.low, withPtrEq] at h
    exact ⟨_, rfl, h.1⟩
  | succ i ih =>
    cases ys <;> simp at hy
    cases xs <;> simp [sameVars, hi.nonzero, withPtrEq] at h
    exact ih h.2 hi.next hy

-- Assignments are proof parameters. Symbolic strings can only be
-- observed by an equality test against another symbolic string.
class Labels where
  values : Array String
  ok : ∀ {i j : Nat} {x y : String}, values[i]? = some x → values[j]? = some y →
    ByteEq.compare? x y = some (i == j)

def Decided (ctx : Context) (j : Job) : Prop :=
  ∃ b p, Closed b ∧ Closed p ∧ Gives j (.ctor ``Decidable.intro [b,p]) ∧
    Gives (call ctx b []) (.ctor ``Bool.true [])

def Index (ctx : Context) (x : Spec.Term) (n : Nat) : Prop :=
  ∃ v p, Closed x ∧ Closed v ∧ Closed p ∧ Gives (call ctx x []) (.ctor ``Fin.mk [v,p]) ∧
    Gives (call ctx v []) (.nat n)

def More (ctx : Context) (t : Spec.Term) : Prop :=
  ∃ x xs, Closed x ∧ Closed xs ∧ Gives (call ctx t []) (.ctor ``List.cons [x,xs])

def Picked (ctx : Context) (j : Job) : Int → Prop
  | .negSucc 0 => Gives j (.ctor ``List.nil [])
  | .negSucc (m+1) => ∃ x xs, Index ctx x m ∧ Closed xs ∧ Gives j (.ctor ``List.cons [x,xs]) ∧ More ctx xs
  | .ofNat m => ∃ x xs, Index ctx x m ∧ Closed xs ∧ Gives j (.ctor ``List.cons [x,xs]) ∧
      Gives (call ctx xs []) (.ctor ``List.nil [])

def Fact.Holds (ctx : Context) (t : Spec.Term) : Fact → Prop
  | .pair i j => ∃ a b, Index ctx a i ∧ Index ctx b j ∧ Gives (call ctx t []) (.ctor ``Prod.mk [a,b])
  | .more => More ctx t
  | .picked z => Picked ctx (call ctx t []) z
  | .bit => Gives (call ctx t []) (.ctor ``Bool.true [])
  | .decision => Decided ctx (call ctx t [])
  | .predicate size => ∀ x i, Index ctx x i → i < size → Decided ctx (call ctx t [x])

variable [labels : Labels]

inductive Rep (ctx : Context) : Cell → Spec.Term → Prop where
  | dead {t : Spec.Term} (ht : Closed t) : Rep ctx .dead t
  | demand {a : Cell} {t u : Spec.Term} {h : UInt64}
      (ht : Closed t) (ha : Rep ctx a u) (he : ∀ v, Gives (call ctx u []) v → Gives (call ctx t []) v) :
      Rep ctx (.demand a h) t
  | fact {f : Fact} {t : Spec.Term} (ht : Closed t) (h : Fact.Holds ctx t f) : Rep ctx (.fact f) t
  | label {i : Nat} {x : String} (h : labels.values[i]? = some x) :
      Rep ctx (.label i) (.lit (.strVal x))
  | fin {n : Nat} {t x pf : Spec.Term} (ht : Closed t) (hp : Closed pf)
      (h : Gives (call ctx t []) (.ctor ``Fin.mk [x,pf])) (hx : Closed x)
      (hn : Gives (call ctx x []) (.nat n)) : Rep ctx (.fin n) t
  | known {n : Nat} {t : Spec.Term} (ht : Closed t) (h : Gives (call ctx t []) (.nat n)) : Rep ctx (.known n) t
  | ref {e : Expr} {xs : Args} {σ : Nat → Spec.Term} {h : UInt64}
      (hs : ∀ i, Closed (σ i))
      (hb : ∀ i a, Live (compile e).free i → xs[i]? = some a → Rep ctx a (σ i)) :
      Rep ctx (.ref (compile e) xs h) (Spec.read e 0 σ)

theorem Rep.closed (h : Rep ctx a t) : Closed t := by
  cases h with
  | label => intro _ _; rfl
  | fact ht | dead ht | known ht | fin ht | demand ht => exact ht
  | ref hs => exact read_closed _ _ hs

theorem Rep.transfer (h : Rep ctx a t) (he : (same a b).val = true) : Rep ctx b t := by
  induction h generalizing b with
  | dead ht => cases b <;> simp [same] at he; exact .dead ht
  | demand ht ha hconv ih =>
    cases b <;> simp [same, withPtrEq] at he <;> try contradiction
    exact .demand ht (ih he) hconv
  | fact ht hh =>
    cases b <;> simp [same] at he
    subst_vars; exact .fact ht hh
  | label hv =>
    cases b <;> simp [same] at he
    subst_vars; exact .label hv
  | fin ht hp hg hx hn =>
    cases b <;> simp [same] at he
    subst_vars; exact .fin ht hp hg hx hn
  | known ht hg =>
    cases b <;> simp [same] at he
    subst_vars; exact .known ht hg
  | ref hs _ ih =>
    cases b <;> simp [same, sameCode, withPtrEq] at he
    rw [← he.1.2]
    refine .ref hs ?_
    intro i a hi ha
    obtain ⟨b,hb,hba⟩ := sameVars_at he.2 hi ha
    exact ih i b hi hb hba

def Bound (ctx : Context) (m : UInt64) (xs : Args) (σ : Nat → Spec.Term) :=
  ∀ i a, Live m i → xs[i]? = some a → Rep ctx a (σ i)

theorem Bound.left (h : Bound ctx (m ||| n) xs σ) : Bound ctx m xs σ :=
  fun i a hi => h i a hi.left

theorem Bound.right (h : Bound ctx (m ||| n) xs σ) : Bound ctx n xs σ :=
  fun i a hi => h i a hi.right

theorem Bound.cons (h : Bound ctx (shift m) xs σ) (ha : Rep ctx a t) :
    Bound ctx m (a::xs) (push σ t) := by
  intro i b hi hb
  cases i with
  | zero => simp at hb; subst b; exact ha
  | succ i => exact h i _ hi.next hb

omit [Labels] in
theorem getVar_eq (xs : Args) (i : Nat) : getVar xs i = xs[i]?.getD .dead := by
  induction xs generalizing i <;> cases i <;> simp [getVar, *]

theorem delay_ok {e : Expr} (hs : ∀ i, Closed (σ i)) (hb : Bound ctx (compile e).free xs σ) :
    Rep ctx (delay (compile e) xs) (Spec.read e 0 σ) := by
  generalize he : compile e = c at hb ⊢
  cases c with
  | var i =>
    have hv : Spec.read e 0 σ = σ i := by
      clear hb
      induction e with
      | mdata _ _ ih => exact ih he
      | lit l => cases l <;> cases he
      | app => rw [compile] at he; split at he <;> contradiction
      | _ => simp [compile, Spec.read] at * <;> subst_vars <;> rfl
    rw [hv]
    simp only [delay, getVar_eq]
    cases hx : xs[i]? with
    | none => exact .dead (hs i)
    | some a => exact hb i a (Live.var i) hx
  | fail => exact .dead (read_closed _ _ hs)
  | lit n =>
    have hv : Spec.read e 0 σ = .lit (.natVal n) := by
      clear hb
      induction e with
      | mdata _ _ ih => exact ih he
      | lit l => cases l <;> simp [compile, Spec.read] at *; exact he
      | app => rw [compile] at he; split at he <;> contradiction
      | _ => cases he
    rw [hv]
    exact .known (by intro _ _; rfl) (.step ⟨0,fun _ _ => rfl⟩)
  | _ =>
    simp only [delay]
    rw [← he] at hb ⊢
    split
    · exact .ref hs (by intro i a _ h; simp at h)
    · exact .ref hs hb

inductive Many (ctx : Context) : Args → List Spec.Term → Prop where
  | nil : Many ctx [] []
  | cons {a : Cell} {t : Spec.Term} {xs : Args} {ts : List Spec.Term} : Rep ctx a t → Many ctx xs ts → Many ctx (a::xs) (t::ts)

theorem Many.len (h : Many ctx xs ts) : xs.length = ts.length := by
  induction h <;> simp [*]

theorem Many.take (h : Many ctx xs ts) (n : Nat) : Many ctx (xs.take n) (ts.take n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons a b ih =>
    cases n
    · exact .nil
    · exact .cons a (ih _)

theorem Many.drop (h : Many ctx xs ts) (n : Nat) : Many ctx (xs.drop n) (ts.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons a b ih =>
    cases n
    · exact .cons a b
    · exact ih _

theorem Many.append {us : List Spec.Term} (h : Many ctx xs ts) (h' : Many ctx ys us) :
    Many ctx (xs ++ ys) (ts ++ us) := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact .cons a ih

theorem Many.get (h : Many ctx xs ts) (hx : xs[i]? = some a) :
    ∃ t, ts[i]? = some t ∧ Rep ctx a t := by
  induction h generalizing i with
  | nil => simp at hx
  | cons hd _ ih =>
    cases i
    · simp at hx; subst_vars; exact ⟨_,rfl,hd⟩
    · exact ih hx

inductive Val (ctx : Context) : V → Spec.Value → Prop where
  | int {s : Name} {n : Nat} {t : Spec.Term} : Closed t → Gives (call ctx t []) (.nat n) →
      Val ctx (.int s n) (.ctor s [t])
  | num {n : Nat} : Val ctx (.num n) (.nat n)
  | ctor {c : Name} {xs : Args} {ts : List Spec.Term} : Many ctx xs ts → Val ctx (.ctor c xs) (.ctor c ts)
  | quot {a : Cell} {t : Spec.Term} : Rep ctx a t → Val ctx (.quot a) (.quot t)

def Returns (ctx : Context) (j : Job) (v : V) :=
  v ≠ .bad → ∃ w, Val ctx v w ∧ Gives j w

namespace Scan

def Reduces (ctx : Context) (t u : Spec.Term) : Prop :=
  ∀ v, Gives (call ctx u []) v → Gives (call ctx t []) v

def Guarded (ctx : Context) (c : Spec.Term) (b : Option Bool) :=
  ∀ w, b = some w → Gives (call ctx (.proj ``Decidable 0 c) []) (.ctor (Derive.DecideList.boolName w) [])

-- Quantify over all terms represented by the row key, including all
-- representations of the index and the zero used by the guard.
def Test (ctx : Context) (eq z f : Cell) (i : Nat) (b : Bool) : Prop :=
  ∀ {e u v a j t}, Rep ctx eq e → Rep ctx f a → Rep ctx (.fin i) j →
    Closed u → Reduces ctx u (.app a j) → Rep ctx z t → Closed v → Reduces ctx v t →
    Guarded ctx (.app (.app e u) v) (some b)

inductive Mask (ctx : Context) (eq z f : Cell) : Nat → Nat → List Bool → Prop where
  | nil {i : Nat} : Mask ctx eq z f i 0 []
  | cons {i n : Nat} {b : Bool} {bs : List Bool} :
      Test ctx eq z f i b → Mask ctx eq z f (i+1) n bs → Mask ctx eq z f i (n+1) (b::bs)

theorem Mask.transfer {eq z f eq' z' f' : Cell} {n : Nat} {bs : List Bool}
    (h : Mask ctx eq' z' f' i n bs) (he : matchesCell eq eq')
    (hz : matchesCell z z') (hf : matchesCell f f') : Mask ctx eq z f i n bs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (fun e a j u hu t => h (e.transfer he) (a.transfer hf) j u hu (t.transfer hz)) ih

end Scan

def Checked (ctx : Context) (k : Nat) (ts us : List Spec.Term) (r : Bool) :=
  r = true → ∃ n, ∀ m ≥ n, Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes m) k ts us

namespace Grid

abbrev Point := Nat → Nat

inductive Reads (ρ : Point) : Data → Int → Prop where
  | val {z : Int} : Reads ρ (.val z) z
  | node {i : Nat} {xs : Array Data} {x z} (h : xs[ρ i % xs.size]? = some x) (r : Reads ρ x z) :
      Reads ρ (.node i xs) z

def Axes (ctx : Context) (ρ : Point) (xs : Scope) (σ : Nat → Spec.Term) :=
  ∀ j a, xs[j]? = some a → ∀ c, a.cells[ρ a.id % a.cells.size]? = some c → Rep ctx c (σ j)

def enc : Int → V
  | .ofNat n => .int ``Int.ofNat n
  | .negSucc n => .int ``Int.negSucc n

def Body (ctx : Context) (xs : Scope) (e : Expr) (d : Data) :=
  ∀ ρ z σ, (∀ i, Closed (σ i)) → Axes ctx ρ xs σ → Reads ρ d z →
    Returns ctx (call ctx (Spec.read e 0 σ) []) (enc z)

end Grid

namespace Scan
def inst (ts : List Spec.Term) (i : Nat) := ts[i]?.getD .stuck

theorem delay_many {xs : Args} {ts : List Spec.Term} (e : Expr) (h : Many ctx xs ts) :
    Rep ctx (delay (compile e) xs) (Spec.read e 0 (inst ts)) := by
  apply delay_ok
  · intro j
    induction h generalizing j with
    | nil => intro _ _; rfl
    | cons hd _ ih =>
      cases j
      · exact hd.closed
      · exact ih _
  · intro j a _ ha
    obtain ⟨_,ht,hr⟩ := h.get ha
    simpa [inst,ht] using hr

end Scan

def Slot.Valid (ctx : Context) : Slot → Prop
  | .empty => True
  | .key a v => ∀ t, Rep ctx a t → Returns ctx (call ctx t []) v
  | .sameData x y => ∀ t u, Rep ctx x t → Rep ctx y u → Checked ctx Spec.maxDataChecks [t] [u] true
  | .row eq z f n bs => Scan.Mask ctx eq z f 0 n bs
  | .grid s xs d => ∀ v, ctx.env.find? s = some (.defnInfo v) →
      Grid.Body ctx xs v.value.getLambdaBody d

def Valid (s : S ctx) := ∀ (i : Nat) (a : Slot), s.memo[i]? = some a → Slot.Valid ctx a

theorem Valid.initial (ctx : Context) (n : Nat) (watch := Watch.none) : Valid (Graph.initial ctx n watch) := by
  intro i a h
  simp only [Graph.initial, Array.getElem?_replicate] at h
  split at h <;> cases h
  exact True.intro

theorem Valid.insert {s : S ctx} (hs : Valid s) (i : Nat) {a : Slot} (ha : Slot.Valid ctx a) :
    Valid {s with memo := s.memo.setIfInBounds i a} := by
  intro j b e
  simp only [Array.getElem?_setIfInBounds] at e
  split at e
  · split at e
    · cases e; exact ha
    · contradiction
  · exact hs j b e

theorem Valid.store {s : S ctx} {v : V} (hs : Valid s)
    (hv : ∀ t, Rep ctx a t → Returns ctx (call ctx t []) v) :
    Valid (storeResult s a v) :=
  hs.insert _ (a := .key a v) hv

theorem Valid.hit {s : S ctx} {v : V} (hs : Valid s) (ha : Rep ctx a t)
    (he : cached? s a = some v) : Returns ctx (call ctx t []) v := by
  unfold cached? at he
  split at he <;> try contradiction
  split at he
  · rename_i k w h
    split at he
    · rename_i eq
      cases he
      have hh := hs _ _ h
      simp only [Slot.Valid] at hh
      exact hh _ (ha.transfer eq)
    · contradiction
  · contradiction

def Ens {α : Type} (x : M ctx α) (p : α → Prop) : Prop :=
  ∀ s, Valid s → Valid (x s).2 ∧ p (x s).1

variable {α β : Type} {p q : α → Prop} {x : M ctx α} {go : Eval ctx}
  {j k : Job} {arg : Args}

theorem Ens.bind {q : β → Prop} {f : α → M ctx β} (hx : Ens x p)
    (hf : ∀ a, p a → Ens (f a) q) : Ens (x >>= f) q := by
  intro s hs
  have ⟨hv, hp⟩ := hx s hs
  exact hf _ hp _ hv

theorem Ens.mono (hx : Ens x p) (h : ∀ a, p a → q a) : Ens x q :=
  fun s hs => ⟨(hx s hs).1, h _ (hx s hs).2⟩

theorem Ens.pure {v : α} (h : p v) : Ens (pure v : M ctx α) p :=
  fun _ hs => ⟨hs,h⟩

theorem Ens.bad : Ens (Pure.pure .bad : M ctx V) (Returns ctx j) :=
  .pure fun h => False.elim (h rfl)

theorem Ens.lift {x : M ctx V} (hx : Ens x (Returns ctx j))
    (hf : ∀ w, Gives j w → Gives k w) : Ens x (Returns ctx k) := by
  apply hx.mono
  intro v hv hn
  obtain ⟨w, hw, hg⟩ := hv hn
  exact ⟨w,hw,hf _ hg⟩

def Correct (go : Eval ctx) :=
  ∀ {e : Expr} {xs arg : Args} {σ : Nat → Spec.Term} {ts : List Spec.Term},
    (∀ i, Closed (σ i)) → Bound ctx (compile e).free xs σ → Many ctx arg ts →
    Ens (go (compile e) xs arg) (Returns ctx (call ctx (Spec.read e 0 σ) ts))

theorem Correct.body (hg : Correct go) (e : Expr) (ha : Many ctx arg ts) :
    Ens (go (compile e) [] arg) (Returns ctx (call ctx (Spec.term e) ts)) :=
  hg (fun _ _ _ => rfl) (by intro i a _ h; simp at h) ha

theorem Decided.returns (h : Decided ctx j) :
    Returns ctx j (.ctor ``Decidable.intro [.fact .bit,.dead]) := by
  obtain ⟨b,p,hb,hp,hj,h⟩ := h
  exact fun _ => ⟨_,.ctor (.cons (.fact hb h) (.cons (.dead hp) .nil)),hj⟩

theorem Correct.force (hg : Correct go) (ha : Rep ctx a t) :
    Ens (Graph.force go a) (Returns ctx (call ctx t [])) := by
  induction ha with
  | dead => rw [Graph.force]; exact .bad
  | demand _ _ he ih => rw [Graph.force]; exact ih.lift he
  | @fact f t ht hh =>
    cases f with
    | pair i j =>
      obtain ⟨_,_,⟨_,_,h₁,h₂,h₃,h₄,h₅⟩,⟨_,_,k₁,k₂,k₃,k₄,k₅⟩,h⟩ := hh
      exact .pure (fun _ => ⟨_,.ctor (.cons (.fin h₁ h₃ h₄ h₂ h₅)
        (.cons (.fin k₁ k₃ k₄ k₂ k₅) .nil)),h⟩)
    | more =>
      obtain ⟨_,_,hx,hy,h⟩ := hh
      exact .pure (fun _ => ⟨_,.ctor (.cons (.dead hx) (.cons (.dead hy) .nil)),h⟩)
    | picked z =>
      cases z with
      | negSucc m =>
        cases m with
        | zero => exact .pure (fun _ => ⟨_,.ctor .nil,hh⟩)
        | succ m =>
          obtain ⟨_,_,⟨_,_,hx,hu,hp,hg,hi⟩,hy,h,hr⟩ := hh
          exact .pure (fun _ => ⟨_,.ctor (.cons (.fin hx hp hg hu hi) (.cons (.fact hy hr) .nil)),h⟩)
      | ofNat m =>
        obtain ⟨_,_,⟨_,_,hx,hu,hp,hg,hi⟩,hy,h,hr⟩ := hh
        exact .pure (fun _ => ⟨_,.ctor (.cons (.fin hx hp hg hu hi) (.cons (.fact hy hr) .nil)),h⟩)
    | bit => exact .pure (fun _ => ⟨_,.ctor .nil,hh⟩)
    | decision => exact .pure (Decided.returns hh)
    | predicate => exact .bad
  | label _ => rw [Graph.force]; exact .bad
  | fin _ hp h hx hn =>
    rw [Graph.force]
    exact .pure (fun _ => ⟨_, .ctor (.cons (.known hx hn) (.cons (.dead hp) .nil)),h⟩)
  | known _ h => rw [Graph.force]; exact .pure (fun _ => ⟨_, .num, h⟩)
  | @ref e xs σ h hs hb _ =>
    intro s hv
    simp only [Graph.force]
    split
    · rename_i eq; exact ⟨hv,hv.hit (.ref hs hb) eq⟩
    · have hgo := hg (e := e) hs hb .nil s hv
      refine ⟨hgo.1.store ?_, hgo.2⟩
      intro t ht
      generalize he : compile e = c at ht ⊢
      cases ht with
      | @ref f _ _ _ hs' hb' => exact (hg (e := f) hs' hb' .nil s hv).2

theorem Correct.applyCell (hg : Correct go) (ha : Rep ctx a t) (hx : Many ctx arg ts) :
    Ens (Graph.applyCell go a arg) (Returns ctx (call ctx t ts)) := by
  cases hx with
  | nil => exact hg.force ha
  | cons h ht =>
    cases ha with
    | @fact f t _ hh =>
      cases f <;> try exact .bad
      cases ht <;> try exact .bad
      simp only [Graph.applyCell]
      apply (hg.force h).bind
      intro v hv
      split <;> try exact .bad
      obtain ⟨_,hv,hi⟩ := hv (by simp)
      cases hv; rename_i hfs
      cases hfs; rename_i v _ hv hfs
      cases hfs; rename_i p _ hp hfs
      cases hfs
      apply (hg.force hv).bind
      intro v hv'
      split <;> try exact .bad
      obtain ⟨_,hv',hn⟩ := hv' (by simp)
      cases hv'
      split <;> try exact .bad
      rename_i lt
      exact .pure (Decided.returns (hh _ _ ⟨_,_,h.closed,hv.closed,hp.closed,hi,hn⟩ lt))
    | dead | known | label | fin | demand => exact .bad
    | ref hs hb => exact hg hs hb (.cons h ht)

end

section

variable [labels : Labels]

open Machine Soundness
variable {ctx : Context} {xs ys arg : Args} {ts us : List Spec.Term} {go : Eval ctx}
  {a b : Cell} {t u : Spec.Term} {v w : V} {j : Job} {s : Name} {k : Nat}

theorem Returns.expand (h : Returns ctx j v) : Returns ctx j (Graph.expand v) := by
  cases v <;> try exact h
  obtain ⟨_,hv,hg⟩ := h (by intro eq; cases eq)
  cases hv
  exact fun _ => ⟨_,.ctor (.cons (.known (by assumption) (by assumption)) .nil),hg⟩

theorem compare_ok (ha : Returns ctx (call ctx t []) v) (hb : Returns ctx (call ctx u []) w)
    (h : compareHead ctx.env v w = some (xs,ys)) :
    ∃ as bs, Many ctx xs as ∧ Many ctx ys bs ∧ ∃ n, ∀ m ≥ n,
      ((call ctx t [] m).bind fun l => (call ctx u [] m).bind fun r =>
        Spec.compareHead ctx.env l r) = some (as,bs) := by
  obtain ⟨l,hl,n,hn⟩ := ha (by intro e; subst v; cases w <;> cases h)
  obtain ⟨r,hr,k,hk⟩ := hb (by intro e; subst w; cases v <;> cases h)
  suffices ∃ as bs, Many ctx xs as ∧ Many ctx ys bs ∧ Spec.compareHead ctx.env l r = some (as,bs) by
    obtain ⟨as,bs,ha,hb,he⟩ := this
    exact ⟨as,bs,ha,hb,max n k,fun m hm => by rw [hn m (by omega), hk m (by omega)]; exact he⟩
  cases hl <;> cases hr <;> simp only [compareHead] at h <;> try contradiction
  · split at h
    · rename_i he; cases h; exact ⟨_,_,.nil,.nil,by simp [Spec.compareHead, he]⟩
    · contradiction
  · rename_i x _ _ _ y
    split at h
    · rename_i he; cases h
      refine ⟨_,_,x.take _,y.take _,?_⟩
      simp only [Spec.compareHead, ← x.len, ← y.len, he, ↓reduceIte]
    · contradiction
  · rename_i x _ _ y; cases h
    exact ⟨_,_,.cons x .nil,.cons y .nil,rfl⟩

theorem Correct.check (hg : Correct go) (hx : Many ctx xs ts) (hy : Many ctx ys us) (k : Nat) :
    Ens (Graph.check go k xs ys) (Checked ctx k ts us) := by
  induction k generalizing xs ys ts us with
  | zero =>
    cases hx <;> cases hy <;> simp only [Graph.check] <;> apply Ens.pure <;> intro h <;>
      first | contradiction | exact ⟨0,fun _ _ => rfl⟩
  | succ k ih =>
    cases hx <;> cases hy <;> simp only [Graph.check]
    · exact .pure (fun _ => ⟨0,fun _ _ => rfl⟩)
    · exact .pure (by intro h; contradiction)
    · exact .pure (by intro h; contradiction)
    rename_i x xt _ _ _ _ y yt
    refine (hg.force x).bind fun v hv => (hg.force y).bind fun w hw => ?_
    split
    · rename_i as bs he
      obtain ⟨us,vs,hu,hv,n,hn⟩ := compare_ok hv.expand hw.expand he
      apply (ih (hu.append xt) (hv.append yt)).mono
      intro r hr eq
      obtain ⟨l,hl⟩ := hr eq
      refine ⟨max l n, fun m hm => ?_⟩
      have g := hn m (by omega)
      simp only [call, Option.bind_eq_some_iff] at g
      obtain ⟨a,ha,b,hb,hc⟩ := g
      rw [Spec.sameData, ha, hb]
      simp only [hc]
      exact hl m (by omega)
    · exact .pure (by intro h; contradiction)

theorem result_ok {o : Option Spec.Value} (h : ∃ n, ∀ m ≥ n, j m = o) :
    Ens (pure (result o) : M ctx V) (Returns ctx j) := by
  apply Ens.pure
  intro hn
  unfold result at hn ⊢
  split at hn <;> try contradiction
  · exact ⟨_, .num, h⟩
  · exact ⟨_, .ctor .nil, h⟩

abbrev operation (ctx : Context) (op : Spec.Eval → List Spec.Term → Option Spec.Value)
    (ts : List Spec.Term) : Job := fun n => op (Spec.eval ctx.env ctx.maxBytes n) ts

abbrev constant (ctx : Context) (s : Name) (k : Nat) (ts : List Spec.Term) :=
  operation ctx (fun ev => Spec.constant ctx.env ctx.maxBytes ev s k) ts

theorem primitive_ok {op : Spec.Eval → List Spec.Term → Option Spec.Value} {d : Def}
    (h : Spec.primitive? ctx.env ctx.maxBytes s k = some op)
    (he : Ens (execute go s arg d) (Returns ctx (operation ctx op ts))) :
    Ens (execute go s arg d) (Returns ctx (constant ctx s k ts)) := by
  apply he.lift
  intro w hw
  obtain ⟨i,hi⟩ := hw
  exact ⟨i,fun n hn => by simp [constant, operation, Spec.constant, h]; exact hi n hn⟩

theorem binary_ok (hg : Correct go) (ha : Many ctx arg ts)
    (op : Nat → Nat → Option Spec.Value) :
    Ens (execute go s arg (.op op)) (Returns ctx (operation ctx (Spec.binary op) ts)) := by
  simp only [execute]
  split <;> try exact .bad
  cases ha with | cons hx ha =>
   cases ha with | cons hy ha =>
    cases ha
    apply (hg.force hx).bind
    intro x h
    cases x <;> try exact .bad
    obtain ⟨a,ha,i,hi⟩ := h (by intro eq; cases eq)
    cases ha
    apply (hg.force hy).bind
    intro y h
    cases y <;> try exact .bad
    obtain ⟨b,hb,k,hk⟩ := h (by intro eq; cases eq)
    cases hb
    apply result_ok
    refine ⟨max i k,fun n hn => ?_⟩
    simp only [call] at hi hk
    simp [operation, Spec.binary, hi n (by omega), hk n (by omega), bind, Option.bind]

theorem Rep.project (h : Rep ctx a t) : Rep ctx (Graph.project a) t := by
  cases h with
  | @ref e xs σ hash hs hb =>
    cases xs with
    | nil => exact .ref hs hb
    | cons x xs =>
      apply Rep.ref hs
      intro i a hi ha
      cases i with
      | zero => exact hb 0 a hi ha
      | succ => simp at ha
  | dead h => exact .dead h
  | demand h k r => exact .demand h k r
  | fin a b c d e => exact .fin a b c d e
  | known h k => exact .known h k
  | label h => exact .label h
  | fact h k => exact .fact h k

theorem Correct.checkAndStore (hg : Correct go) (hx : Rep ctx a t) (hy : Rep ctx b u) (i : Nat) :
    Ens (Graph.checkAndStore go a b i) (Checked ctx Spec.maxDataChecks [t] [u]) := by
  intro s hs
  obtain ⟨hv,hr⟩ := hg.check (.cons hx .nil) (.cons hy .nil) Spec.maxDataChecks s hs
  simp only [Graph.checkAndStore]
  generalize he : Graph.check go Spec.maxDataChecks [a] [b] s = res at *
  rcases res with ⟨_|_,t'⟩
  · exact ⟨hv,hr⟩
  · refine ⟨hv.insert _ (a := .sameData a b) ?_, hr⟩
    intro t u hx hy
    have r := (hg.check (.cons hx .nil) (.cons hy .nil) Spec.maxDataChecks s hs).2
    rw [he] at r
    exact r

theorem Correct.checkAt (hg : Correct go) (hx : Rep ctx a t) (hy : Rep ctx b u) (i : Nat) :
    Ens (Graph.checkAt go a b i) (Checked ctx Spec.maxDataChecks [t] [u]) := by
  intro s hs
  simp only [Graph.checkAt]
  split
  · exact hg.check (.cons hx .nil) (.cons hy .nil) Spec.maxDataChecks s hs
  split <;> try exact hg.checkAndStore hx hy i s hs
  rename_i x y he
  split <;> try exact hg.checkAndStore hx hy i s hs
  rename_i h
  have hh := hs _ _ he
  simp only [Slot.Valid] at hh
  exact ⟨hs, hh _ _ (hx.transfer (Bool.and_eq_true _ _ |>.mp h).1)
    (hy.transfer (Bool.and_eq_true _ _ |>.mp h).2)⟩

theorem Correct.verifyData (hg : Correct go) (hx : Rep ctx a t) (hy : Rep ctx b u) :
    Ens (Graph.verifyData go a b) (Checked ctx Spec.maxDataChecks [t] [u]) := by
  have full := hg.check (.cons hx .nil) (.cons hy .nil) Spec.maxDataChecks
  simp only [Graph.verifyData]
  split
  · apply (hg.checkAt hx.project hy _).bind
    intro b hb
    cases b
    · exact full
    · exact .pure hb
  · exact full

theorem eqrec_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (execute go s arg .eqrec) (Returns ctx (operation ctx (Spec.eqRec ctx.env) ts)) := by
  simp only [execute]
  split <;> try exact .bad
  cases ha; rename_i h; cases h; rename_i x h; cases h; rename_i h
  cases h; rename_i z h; cases h; rename_i y h; cases h; rename_i rest
  apply (hg.verifyData x y).bind
  intro b hb
  cases b
  · exact .bad
  obtain ⟨l,hl⟩ := hb rfl
  apply (hg.applyCell z rest).lift
  intro w hw
  obtain ⟨k,hk⟩ := hw
  refine ⟨max k l,fun n hn => ?_⟩
  simp [operation, Spec.eqRec, hl n (by omega), guard]
  exact hk _ (by omega)

theorem unpack_ok {fs : Args} {n : Name} (h : Returns ctx (call ctx t []) v)
    (he : unpack v = some (n,fs)) :
    ∃ b us, Gives (call ctx t []) b ∧ Many ctx fs us ∧ (∀ ind, Spec.unpack ind b = some (n,us)) ∧ (∀ ind, shape ind b = some (n,us)) := by
  obtain ⟨b,hb,hg⟩ := h (by intro eq; subst v; contradiction)
  cases hb with
  | num =>
    rename_i k
    cases k <;> cases he
    · exact ⟨_,_,hg,.nil, fun _ => rfl,fun _ => rfl⟩
    · refine ⟨_,_,hg,.cons (.known (t := .lit (.natVal _)) ?_ ?_) .nil, fun _ => rfl,fun _ => rfl⟩
      · intro _ _; rfl
      · exact .step ⟨0,fun _ _ => rfl⟩
  | int hc hi => cases he; exact ⟨_,_,hg,.cons (.known hc hi) .nil,fun _ => rfl,fun _ => rfl⟩
  | ctor hfs => cases he; exact ⟨_,_,hg,hfs,fun _ => rfl,fun _ => rfl⟩
  | quot => contradiction

theorem recursor_ok {r : RecursorVal} (hg : Correct go) (ha : Many ctx arg ts)
    (hr : (recInduct? ctx r).isSome) :
    Ens (execute go s arg (.recu r.getMajorIdx r.getFirstIndexIdx (r.rules.map rule)))
      (Returns ctx (operation ctx (fun ev => Spec.recursor ctx.env ev r) ts)) := by
  simp only [execute]
  split <;> try exact .bad
  rename_i a ha'
  obtain ⟨x,hx,ax⟩ := ha.get ha'
  apply (hg.force ax).bind
  intro v hv
  split <;> try exact .bad
  rename_i n fs he
  obtain ⟨b,us,⟨k,hk⟩,hu,hshape,_⟩ := unpack_ok hv he
  rw [List.find?_map]
  split <;> try exact .bad
  rename_i name l body hb
  obtain ⟨rv,hrv,eq⟩ := Option.map_eq_some_iff.mp hb
  cases eq
  split <;> try exact .bad
  rename_i hn
  have hf : rv.nfields = us.length := by simpa [hu.len] using hn
  apply (hg.body _ (((ha.take _).append hu).append (ha.drop _))).lift
  intro w hw
  obtain ⟨m,hm⟩ := hw
  refine ⟨max m k, fun i hi => ?_⟩
  change r.rules.find? (fun v => v.ctor == n) = some rv at hrv
  simp only [call] at hk hm
  simp only [recInduct?] at hr
  split at hr <;> try contradiction
  rename_i ind hi'
  split at hr <;> try contradiction
  rename_i u hu'
  split at hr <;> try contradiction
  rename_i hcan
  simp [operation, Spec.recursor, hx, hi', hu', hcan, guard, hk i (by omega), hshape,
    Spec.branch, hrv, hf, bind, Option.bind]
  simpa using hm i (by omega)

omit [Labels] in
theorem push_ok {σ : Nat → Spec.Term} (hs : ∀ i, Closed (σ i)) (ht : Closed t) :
    ∀ i, Closed (push σ t i) := by
  intro i; cases i with
  | zero => exact ht
  | succ i => exact hs i

theorem Bound.hide (h : Bound ctx m xs σ) (hs : ∀ i, Closed (σ i)) : Bound ctx m (hideLast xs) σ := by
  intro i x hi hx
  cases xs with
  | nil => exact h i x hi hx
  | cons y ys =>
    cases i with
    | zero =>
      simp [hideLast] at hx
      subst x
      exact .dead (hs 0)
    | succ i => exact h (i+1) x hi hx

theorem memo_ok (hg : Correct go) (e : Expr) (ha : Many ctx arg ts)
    (hn : arg.length = e.getNumHeadLambdas)
    (hs : ∀ i, Closed (σ i)) (hb : ∀ m, Bound ctx m xs σ) (trial : Bool) :
    Ens (force go (delay (compile e.getLambdaBody)
      (if trial then hideLast (arg.reverse ++ xs) else arg.reverse ++ xs)))
      (Returns ctx (call ctx (Spec.read e 0 σ) ts)) := by
  induction e generalizing arg ts xs σ with
  | lam _ _ b _ _ ih =>
    cases ha with
    | nil => simp [Expr.getNumHeadLambdas] at hn
    | cons h ht =>
      simp only [Expr.getNumHeadLambdas, List.length_cons, Nat.succ.injEq] at hn
      simp only [Expr.getLambdaBody, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      apply (ih ht hn (push_ok hs h.closed) (fun m => (hb (shift m)).cons h)).lift
      intro w hw
      apply Gives.step
      simp only [Spec.read, Spec.step, read_push b σ hs]
      exact hw
  | mdata _ _ ih => exact ih ha hn hs hb
  | _ =>
    simp only [Expr.getNumHeadLambdas,List.length_eq_zero_iff] at hn
    subst arg
    cases ha
    simp only [Expr.getLambdaBody,List.reverse_nil,List.nil_append]
    apply hg.force
    apply delay_ok hs
    split
    · exact (hb _).hide hs
    · exact hb _

theorem memo_body (hg : Correct go) (e : Expr) (ha : Many ctx arg ts)
    (hn : arg.length = e.getNumHeadLambdas) (trial : Bool) :
    Ens (force go (delay (compile e.getLambdaBody)
      (if trial then hideLast arg.reverse else arg.reverse)))
      (Returns ctx (call ctx (Spec.term e) ts)) := by
  simpa only [Spec.term, List.append_nil] using memo_ok hg e ha hn (xs := []) (σ := fun _ => .stuck)
    (fun _ _ _ => rfl) (by intro _ _ _ _ h; simp at h) trial

theorem indexVal_ok (hg : Correct go) (ha : Rep ctx a t) :
    Ens (indexVal go a) (fun r => ∀ i, r = some i → Index ctx t i) := by
  unfold indexVal
  split
  · cases ha with | fin ht hp hg hx hn => exact .pure (by intro i he; cases he; exact ⟨_,_,ht,hx,hp,hg,hn⟩)
  apply (hg.force ha).bind
  intro _ hv
  split
  case h_2 => exact .pure (by simp)
  obtain ⟨_,hw,hr⟩ := hv (by simp)
  cases hw; rename_i h; cases h; rename_i hx h; cases h; rename_i hp h; cases h
  apply (hg.force hx).bind
  intro _ hw
  split
  case h_2 => exact .pure (by simp)
  obtain ⟨_,h,hn⟩ := hw (by simp)
  cases h
  apply Ens.pure; intro _ he; cases he
  exact ⟨_,_,ha.closed,hx.closed,hp.closed,hr,hn⟩

theorem indexPair_ok (hg : Correct go) (ha : Rep ctx a t) :
    Ens (indexPair go a) (fun r => ∀ c, r = some c → Rep ctx c t) := by
  unfold indexPair
  apply (hg.force ha).bind
  intro _ hv
  split
  case h_2 => exact .pure (by simp)
  obtain ⟨_,hw,hr⟩ := hv (by simp)
  cases hw; rename_i h; cases h; rename_i hx h; cases h; rename_i hy h; cases h
  apply (indexVal_ok hg hx).bind
  intro _ hi
  split
  case h_2 => exact .pure (by simp)
  apply (indexVal_ok hg hy).bind
  intro _ hj
  split
  case h_2 => exact .pure (by simp)
  apply Ens.pure; intro _ he; cases he
  exact .fact ha.closed ⟨_,_,hi _ rfl,hj _ rfl,hr⟩

theorem Index.rep {n : Nat} (h : Index ctx t n) : Rep ctx (.fin n) t := by
  obtain ⟨_,_,ht,hx,hp,hg,hn⟩ := h
  exact .fin ht hp hg hx hn

theorem tabArgs_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (tabArgs go arg) (fun r => ∀ cs, r = some cs → Many ctx cs ts) := by
  unfold tabArgs
  split
  · cases ha; rename_i a ha; cases ha; rename_i b ha; cases ha; rename_i x ha
    cases ha; rename_i y ha; cases ha
    apply (indexVal_ok hg a).bind; intro _ hi; split
    case h_2 => exact .pure (by simp)
    apply (indexVal_ok hg b).bind; intro _ hj; split
    case h_2 => exact .pure (by simp)
    apply (indexVal_ok hg x).bind; intro _ hk; split
    case h_2 => exact .pure (by simp)
    apply (indexVal_ok hg y).bind; intro _ hl; split
    case h_2 => exact .pure (by simp)
    apply Ens.pure; intro _ he; cases he
    exact .cons (hi _ rfl).rep (.cons (hj _ rfl).rep (.cons (hk _ rfl).rep (.cons (hl _ rfl).rep .nil)))
  · dsimp only
    split
    case h_2 => exact .pure (by simp)
    rename_i p x y he
    let n := arg.length - 3
    have hh := ha.drop n
    change arg.drop n = _ at he
    rw [he] at hh
    generalize he' : ts.drop n = tail at hh
    cases hh; rename_i hp hh; cases hh; rename_i hx hh; cases hh; rename_i hy hh; cases hh
    apply (indexPair_ok hg hp).bind; intro _ hi; split
    case h_2 => exact .pure (by simp)
    apply (indexVal_ok hg hx).bind; intro _ hk; split
    case h_2 => exact .pure (by simp)
    apply (indexVal_ok hg hy).bind; intro _ hl; split
    case h_2 => exact .pure (by simp)
    apply Ens.pure; intro _ heq; cases heq
    have he := (ha.take n).append (.cons (hi _ rfl) (.cons (hk _ rfl).rep (.cons (hl _ rfl).rep .nil)))
    rw [← he',List.take_append_drop] at he
    exact he

omit [Labels] in
theorem tabulate_ok {σ : Nat → Spec.Term} {n : Nat} {w : Spec.Value}
    (h : Gives (call ctx (Spec.read (tabulate n) 0 σ) ts) w) :
    Gives (call ctx (σ 0) (((List.range n).map fun i => σ (i+1)) ++ ts)) w := by
  induction n generalizing ts with
  | zero => exact h
  | succ n ih =>
    simp only [tabulate,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Spec.read] at h
    simpa [List.range_succ] using ih h.unapp

theorem tab_ok (hg : Correct go) (ha : Many ctx arg ts) (e : Expr) (n : Nat) :
    Ens (execute go s arg (.tab (compile e) (compile (tabulate n)) n))
      (Returns ctx (call ctx (Spec.term e) ts)) := by
  simp only [execute]
  split
  case isFalse => exact hg.body e ha
  rename_i hn
  apply (tabArgs_ok hg ha).bind
  intro _ hc
  split
  case h_2 => exact hg.body e ha
  have hf : Rep ctx (delay (compile e) []) (Spec.term e) :=
    delay_ok (fun _ _ _ => rfl) (by simp [Bound])
  apply (hg.force (Scan.delay_many (tabulate n) (.cons hf (hc _ rfl)))).lift
  intro _ hw
  have he := tabulate_ok hw
  have hlen : n = ts.length := (eq_of_beq hn).symm.trans ha.len
  have hl : ((List.range n).map fun i => Scan.inst (Spec.term e :: ts) (i+1)) = ts := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ hi
      simp [Scan.inst,List.getElem?_eq_getElem hi]
  rw [hl,List.append_nil] at he
  exact he

theorem definition_ok (hg : Correct go) (ha : Many ctx arg ts) (e : Expr) :
    Ens (execute go s arg (definition e)) (Returns ctx (call ctx (Spec.term e) ts)) := by
  simp only [definition]
  split
  · exact tab_ok hg ha e _
  split
  · simp only [execute, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hn
      apply (memo_body hg e ha (eq_of_beq hn) true).bind
      intro v hv
      cases v
      · exact hg.body e ha
      all_goals exact .pure hv
    · exact hg.body e ha
  split
  · simp only [execute, Bool.not_false, ↓reduceIte]
    split
    · rename_i hn
      exact memo_body hg e ha (eq_of_beq hn) false
    · exact hg.body e ha
  exact hg.body e ha

theorem ordinary_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (execute go s arg (ordinary ctx s k)) (Returns ctx (constant ctx s k ts)) := by
  unfold ordinary
  split
  · exact .bad
  rename_i hp
  simp at hp
  split
  · exact .bad
  rename_i info he
  split
  · exact .bad
  rename_i hk
  simp at hk
  cases info <;> dsimp only <;> try exact .bad
  case defnInfo d =>
    split <;> try exact .bad
    rename_i hd
    have e := (Bool.and_eq_true _ _).mp hd |>.1
    apply (definition_ok hg ha d.value).lift
    intro w hw
    obtain ⟨n,hn⟩ := hw
    refine ⟨n,fun i hi => ?_⟩
    simp [constant, operation, Spec.constant, hp, he, hk, guard, e, bind, Option.bind]
    exact hn i hi
  case ctorInfo c =>
    simp only [execute]
    split <;> try exact .bad
    rename_i hc
    apply Ens.pure
    intro _
    refine ⟨_,.ctor (ha.drop _),0,fun _ _ => ?_⟩
    simp [constant, operation, Spec.constant, hp, he, hk, guard, ← ha.len, eq_of_beq hc, bind, Option.bind]
  case recInfo r =>
    split <;> try exact .bad
    rename_i h
    apply (recursor_ok (r := r) hg ha ((Bool.and_eq_true _ _).mp h).1).lift
    intro w hw
    obtain ⟨n,hn⟩ := hw
    refine ⟨n,fun i hi => ?_⟩
    simp [constant, operation, Spec.constant, hp, he, hk, guard, bind, Option.bind]
    exact hn i hi
  case quotInfo q =>
    cases hq : q.kind <;> dsimp only <;> try exact .bad
    case ctor =>
      simp only [execute]
      split <;> try exact .bad
      cases ha; rename_i h; cases h; rename_i h; cases h; rename_i hx h; cases h
      apply Ens.pure
      intro _
      refine ⟨_,.quot hx,0,fun _ _ => ?_⟩
      simp [constant, operation, Spec.constant, hp, he, hk, guard, hq, bind, Option.bind]
    case lift =>
      simp only [execute]
      split <;> try exact .bad
      cases ha; rename_i h; cases h; rename_i h; cases h; rename_i h
      cases h; rename_i f h; cases h; rename_i h; cases h; rename_i m ht
      apply (hg.force m).bind
      intro v hv
      cases v <;> try exact .bad
      obtain ⟨b,hb,l,hl⟩ := hv (by intro eq; cases eq)
      cases hb; rename_i hrep
      apply (hg.applyCell f (.cons hrep ht)).lift
      intro w hw
      obtain ⟨n,hn⟩ := hw
      refine ⟨max n l,fun i hi => ?_⟩
      simp only [call] at hl
      simp [constant, operation, Spec.constant, hp, he, hk, guard, hq, hl i (by omega), bind, Option.bind]
      exact hn i (by omega)

end

namespace Fuse

variable [labels : Labels]
open Machine Soundness Derive

variable {ctx : Context} {σ : Nat → Spec.Term} {c : Case} {o : Op}
  {x y z n m i : Nat} {s : Name} {p a b : Pattern} {r : Leaf} {f : F}

omit [Labels] in
theorem op_name (h : parseOp s = some o) : s = o.name := by
  unfold parseOp at h
  split at h <;> cases h <;> rfl

omit [Labels] in
theorem op_primitive (ctx : Context) (o : Op) :
    Spec.primitive? ctx.env ctx.maxBytes o.name 0 =
      some (Spec.binary (fun x y => Spec.numeral ctx.maxBytes (o.apply x y))) := by
  cases o <;> rfl

omit [Labels] in
theorem op_ok {u v : Spec.Term}
    (hu : Gives (call ctx u []) (.nat x)) (hv : Gives (call ctx v []) (.nat y))
    (h : checked ctx.maxBytes (o.apply x y) = some n) :
    Gives (call ctx (.const o.name 0) [u,v]) (.nat n) := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  unfold checked at h
  split at h <;> try contradiction
  rename_i hlim
  cases h
  apply Gives.step
  refine ⟨max i j,fun k hk => ?_⟩
  simp only [call] at hi hj
  simp [Spec.step,Spec.constant,op_primitive,Spec.binary,hi k (by omega),hj k (by omega),
    Spec.numeral,hlim,bind,Option.bind]

omit [Labels] in
theorem succ_ok {u : Spec.Term} (hu : Gives (call ctx u []) (.nat x))
    (h : checked ctx.maxBytes (x+1) = some n) :
    Gives (call ctx (.const ``Nat.succ 0) [u]) (.nat n) := by
  obtain ⟨i,hi⟩ := hu
  unfold checked at h
  split at h <;> try contradiction
  rename_i hlim
  cases h
  apply Gives.step
  refine ⟨i,fun k hk => ?_⟩
  simp only [call] at hi
  simp [Spec.step,Spec.constant,Spec.primitive?,hi k hk,Spec.numeral,hlim,bind,Option.bind]

structure Inputs (ctx : Context) (σ : Nat → Spec.Term) (x y z : Nat) : Prop where
  closed : ∀ i, Closed (σ i)
  lhs : Gives (call ctx (σ 2) []) (.nat x)
  rhs : Gives (call ctx (σ 3) []) (.nat y)
  pred : Gives (call ctx (σ 6) []) (.nat z)

omit [Labels] in
theorem formula_ok (hin : Inputs ctx σ x y z) (hc : holds ctx σ c)
    (hf : formula ctx c i p = some f) (he : f.eval ctx.maxBytes x y z = some n) :
    Gives (call ctx (fill σ p) []) (.nat n) := by
  induction i generalizing p f n with
  | zero => contradiction
  | succ i ih =>
    rw [formula, obind] at hf
    obtain ⟨h,hh,hf⟩ := hf
    apply run_ok hin.closed hc hh
    split at hf <;> try contradiction
    · split at hf <;> try contradiction
      rename_i hi
      cases hf
      simp only [Bool.or_eq_true,beq_iff_eq] at hi
      rcases hi with (h|h)|h <;> subst_vars <;> cases he
      · exact hin.lhs
      · exact hin.rhs
      · exact hin.pred
    · cases hf; cases he; exact ⟨0,fun _ _ => rfl⟩
    · rw [obind] at hf
      obtain ⟨a,ha,eq⟩ := hf
      cases eq
      rw [F.eval, obind] at he
      obtain ⟨u,hu,h⟩ := he
      exact succ_ok (ih ha hu) h
    · simp only [obind] at hf
      obtain ⟨op,ho,a,ha,b,hb,eq⟩ := hf
      cases eq
      rw [op_name ho]
      simp only [F.eval, obind] at he
      obtain ⟨u,hu,v,hv,h⟩ := he
      exact op_ok (ih ha hu) (ih hb hv) h

omit [Labels] in
theorem F.evalBinary_eq (f : F) (l x y z : Nat) :
    f.evalBinary l x y z = f.eval l x y z := by
  unfold F.evalBinary
  split <;> rfl

theorem leaf_ok (hin : Inputs ctx σ x y z) (hc : holds ctx σ c)
    (hr : leaf ctx c p = some r) :
    Returns ctx (call ctx (fill σ p) []) (r.eval ctx.maxBytes x y z) := by
  rw [leaf, leafFrom, obind] at hr
  obtain ⟨h,hh,hr⟩ := hr
  split at hr <;> try contradiction
  rw [guarded, obind] at hr
  obtain ⟨hb,f,hf,eq⟩ := hr
  cases eq
  intro hn
  simp only [Leaf.eval, F.evalBinary_eq] at hn ⊢
  split at hn <;> try contradiction
  rename_i he
  refine ⟨_, .int ?_ (formula_ok hin hc hf he), ?_⟩
  · exact fill_closed hin.closed hb
  · exact run_ok hin.closed hc hh ⟨0,fun _ _ => rfl⟩

omit [Labels] in
theorem F.independent {f : F} (h : f.stable) (l x y z : Nat) :
    f.eval l x y z = f.eval l x y 0 := by
  induction f with
  | num => rfl
  | var i =>
    simp [F.stable] at h
    rcases h with rfl | rfl <;> rfl
  | succ a ih => rw [F.eval, F.eval, ih h]
  | op _ a b ia ib =>
    simp only [F.stable, Bool.and_eq_true] at h
    rw [F.eval, F.eval, ia h.1, ib h.2]

theorem tree_ok {σ : Nat → Nat → Spec.Term} {t : Spec.Term}
    (hin : ∀ z, Inputs ctx (σ z) x y z) (hc : ∀ z, holds ctx (σ z) c)
    (ht : ∀ z, fill (σ z) p = t)
    (hz : ∀ z, σ z 6 = .lit (.natVal z)) :
    Returns ctx (call ctx t []) ((tree ctx c p).eval ctx.maxBytes x y) := by
  simp only [tree]
  split
  · rename_i s a b he
    split <;> try exact fun h => False.elim (h rfl)
    rename_i op u v zeroLeaf succLeaf hop hu hv hl hr
    split <;> try exact fun h => False.elim (h rfl)
    rename_i hst
    simp only [Bool.and_eq_true] at hst
    rw [Tree.eval, F.evalBinary_eq]
    split <;> try exact fun h => False.elim (h rfl)
    all_goals
      rename_i h
      rw [F.eval] at h
      simp only [obind] at h
      obtain ⟨i,hi,j,hj,hij⟩ := h
      have ha := fun z => formula_ok (hin z) (hc z) hu ((F.independent hst.1 _ _ _ z).trans hi)
      have hb := fun z => formula_ok (hin z) (hc z) hv ((F.independent hst.2 _ _ _ z).trans hj)
      have hg := fun z => op_ok (ha z) (hb z) hij
    · rw [← ht 0]
      apply leaf_ok (hin 0) _ hl
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [op_name hop]
        exact ⟨_,hg 0,fun _ => rfl⟩
      · exact hc _ d hd
    · rename_i z
      rw [← ht z]
      apply leaf_ok (hin z) _ hr
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · rw [op_name hop]
        refine ⟨_,hg z,fun _ => ?_⟩
        simp [shape, Spec.unpack,succ,fill,hz]
      · exact hc _ d hd
  · split <;> try exact fun h => False.elim (h rfl)
    rename_i hl
    rw [← ht 0]
    exact leaf_ok (hin 0) (hc 0) hl

theorem arith_ok {a b u v : Spec.Term} {l r : Name}
    (ha : Closed a) (hb : Closed b) (hu : Closed u) (hv : Closed v)
    (h₁ : Gives (call ctx a []) (.ctor l [u])) (h₂ : Gives (call ctx b []) (.ctor r [v]))
    (h₃ : Gives (call ctx u []) (.nat x)) (h₄ : Gives (call ctx v []) (.nat y)) :
    Returns ctx (call ctx (.const s 0) [a,b]) (((deriveCases ctx s).select l r).eval ctx.maxBytes x y) := by
  let σ := fun z => slots a b u v .stuck .stuck (.lit (.natVal z))
  have hi : ∀ z, Inputs ctx (σ z) x y z := fun z =>
    ⟨slots_closed ha hb hu hv (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl),
      h₃,h₄,.step ⟨0,fun _ _ => rfl⟩⟩
  have hc : ∀ z, holds ctx (σ z) (signCase l r) := by
    intro z d hd
    simp [signCase] at hd
    rcases hd with rfl|rfl
    · exact ⟨_,h₁,fun _ => rfl⟩
    · exact ⟨_,h₂,fun _ => rfl⟩
  have hw := tree_ok (p := arith s) (t := .app (.app (.const s 0) a) b)
    hi hc (fun _ => rfl) (fun _ => rfl)
  unfold Cases.select
  split <;> try exact fun h => False.elim (h rfl)
  all_goals
    intro h
    obtain ⟨w,hw,hg⟩ := hw h
    exact ⟨w,hw,hg.unapp.unapp⟩

end Fuse

section

variable [labels : Labels]

open Machine Soundness
variable {ctx : Context} {xs ys arg : Args} {ts us : List Spec.Term} {go : Eval ctx}
  {a b : Cell} {t u : Spec.Term} {v w : V} {j : Job} {s : Name} {k : Nat}

theorem resolve_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (execute go s arg (resolve ctx s k)) (Returns ctx (constant ctx s k ts)) := by
  unfold resolve
  split
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 => exact primitive_ok rfl (binary_ok hg ha _)
  · apply primitive_ok (op := fun _ args => if args.isEmpty then some (.nat 0) else none) rfl
    cases ha
    · exact .pure (fun _ => ⟨_, .num,0,fun _ _ => rfl⟩)
    · exact .bad
  · apply primitive_ok (op := fun ev args => do
      let [x] := args | none
      let .nat n ← ev x [] | none
      Spec.numeral ctx.maxBytes (n+1)) rfl
    simp only [execute]
    split <;> try exact .bad
    cases ha; rename_i x h; cases h
    apply (hg.force x).bind
    intro v hv
    cases v <;> try exact .bad
    obtain ⟨a,ha,i,hi⟩ := hv (by intro eq; cases eq)
    cases ha
    apply result_ok
    refine ⟨i,fun n hn => ?_⟩
    simp only [call] at hi
    simp [operation,hi n hn,bind,Option.bind]
  · split
    · rename_i h
      exact primitive_ok (by simp [Spec.primitive?,h]) (eqrec_ok hg ha)
    · exact .bad

  · exact ordinary_ok hg ha

end

section

variable [labels : Labels]

open Machine Soundness
variable {ctx : Context} {xs ys arg : Args} {ts us : List Spec.Term} {go : Eval ctx}
  {a b : Cell} {t u : Spec.Term} {v w : V} {j : Job} {s : Name} {k : Nat}

namespace Select
open Derive

def binding (ts us : List Spec.Term) (i : Nat) :=
  if i < 16 then us[i]?.getD .stuck else ts[i-16]?.getD .stuck

theorem get_ok (h : Many ctx xs ts) (i : Nat) : Rep ctx (getVar xs i) (ts[i]?.getD .stuck) := by
  rw [getVar_eq]
  cases hx : xs[i]? with
  | none =>
    have hn : ts[i]? = none := by
      rw [List.getElem?_eq_none_iff, ← h.len]
      exact List.getElem?_eq_none_iff.mp hx
    rw [hn]; exact .dead (by intro _ _; rfl)
  | some a =>
    obtain ⟨t,ht,hr⟩ := h.get hx
    rw [ht]; exact hr

theorem lookup_ok (hx : Many ctx xs ts) (hy : Many ctx ys us) (i : Nat) :
    Rep ctx (lookup xs ys i) (binding ts us i) := by
  simp only [lookup,binding]
  split <;> exact get_ok (by assumption) _

theorem map_ok (hx : Many ctx xs ts) (hy : Many ctx ys us)
    {ps : List Pattern} {is : List Nat} (h : ps.mapM hole? = some is) :
    Many ctx (is.map (lookup xs ys)) (ps.map (fill (binding ts us))) := by
  induction ps generalizing is with
  | nil => cases h; exact .nil
  | cons p ps ih =>
    simp only [List.mapM_cons,obind] at h
    obtain ⟨i,hi,rest,hr,he⟩ := h
    cases he
    cases p <;> cases hi
    exact .cons (lookup_ok hx hy _) (ih hr)

omit [Labels] in
theorem input_ok {σ : Nat → Spec.Term} {n : Nat} {w : Spec.Value}
    (h : Gives (call ctx (fill σ (input s k n)) ts) w) :
    Gives (call ctx (.const s k) (((List.range n).map fun i => σ (i+16)) ++ ts)) w := by
  induction n generalizing ts with
  | zero => exact h
  | succ n ih =>
    simp only [input, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, fill] at h
    simpa [List.range_succ] using ih h.unapp

def ValidRule (ctx : Context) (s : Name) (k : Nat) (t : Table) (b : Branch) :=
  b.fields ≤ 16 ∧ ∃ ps, run ctx.env ctx.maxBytes (test t.major b.ctor b.fields)
    (input s k t.arity) = some (.call b.fn ps) ∧ ps.mapM hole? = some b.args

omit [Labels] in
theorem tables_ok {t : Table} {b : Branch} {i n : Nat} {cs : List (Name × Nat)}
    (ht : t ∈ tables ctx s k i n cs) (hb : b ∈ t.rules.get) : ValidRule ctx s k t b := by
  unfold tables at ht
  split at ht
  · cases ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  change b ∈ cs.filterMap (fun (c,m) => branch? ctx s k j i c m) at hb
  obtain ⟨⟨c,m⟩,_,he⟩ := List.mem_filterMap.mp hb
  change branch? ctx s k j i c m = some b at he
  rw [branch?,guarded] at he
  simp only [obind] at he
  obtain ⟨hm,h,hh,he⟩ := he
  split at he <;> try contradiction
  rw [obind] at he
  obtain ⟨is,hi,he⟩ := he
  cases he
  exact ⟨hm,_,hh,hi⟩

omit [Labels] in
theorem detect_ok {t : Table} {b : Branch} (ht : t ∈ detect ctx s k) (hb : b ∈ t.rules.get) :
    ValidRule ctx s k t b := by
  simp only [detect,Id.run] at ht
  repeat first | exact tables_ok ht hb | cases ht | split at ht

theorem select_ok {t : Table} {b : Branch}
    (hg : Correct go) (hx : Many ctx xs ts) (hy : Many ctx ys us)
    (ht : t.arity = xs.length) (h : ValidRule ctx s k t b)
    (hm : ∃ w, Gives (call ctx (ts[t.major]?.getD .stuck) []) w ∧
        ∀ ind, shape ind w = some (b.ctor,us))
    (hf : b.fields = ys.length) :
    Ens (applyCell go (lookup xs ys b.fn) (b.args.map (lookup xs ys)))
      (Returns ctx (call ctx (.const s k) ts)) := by
  obtain ⟨hle,ps,hr,hps⟩ := h
  apply (hg.applyCell (lookup_ok hx hy b.fn) (map_ok hx hy hps)).lift
  intro w hw
  have hc : holds ctx (binding ts us) (test t.major b.ctor b.fields) := by
    intro a ha
    simp [test] at ha
    cases ha
    obtain ⟨v,hv,hu⟩ := hm
    refine ⟨v,?_,?_⟩
    · simpa [job,binding,show ¬ t.major + 16 < 16 by omega] using hv
    · intro ind
      have he : List.map (fill (binding ts us)) ((List.range b.fields).map Pattern.hole) = us := by
        apply List.ext_getElem
        · simp [hf,hy.len]
        intro i _ hi
        have hle' : i < 16 := Nat.lt_of_lt_of_le hi (by rw [← hy.len, ← hf]; exact hle)
        simp [fill,binding,hle',List.getElem?_eq_getElem hi]
      rw [he]; exact hu ind
  have hh := input_ok (run_ok (fun i => (lookup_ok hx hy i).closed) hc hr hw)
  have he : (List.range t.arity).map (fun i => binding ts us (i+16)) = ts := by
    apply List.ext_getElem
    · simp [ht,hx.len]
    intro i _ hi
    simp [binding, show ¬ i + 16 < 16 by omega, List.getElem?_eq_getElem hi]
  rw [he,List.append_nil] at hh
  exact hh

end Select

theorem selectCode_ok {d : Def} (hg : Correct go) (ha : Many ctx arg ts)
    (base : Ens (execute go s arg d) (Returns ctx (call ctx (.const s k) ts))) :
    Ens (runCode go s arg (.select (Select.detect ctx s k) d)) (Returns ctx (call ctx (.const s k) ts)) := by
  simp only [runCode]
  split <;> try exact base
  rename_i t ht
  split <;> try exact base
  apply (hg.force (Select.get_ok ha t.major)).bind
  intro v hv
  split <;> try exact .bad
  rename_i n fs he
  obtain ⟨w,us,hw,hu,_,hshape⟩ := unpack_ok hv he
  split <;> try exact base
  rename_i b hb
  have hr := Select.detect_ok (List.mem_of_find?_eq_some ht) (List.mem_of_find?_eq_some hb)
  have hc := List.find?_some hb
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  have hlen := List.find?_some ht
  refine Select.select_ok hg ha hu (eq_of_beq hlen) hr ?_ hc.2
  rw [hc.1]
  exact ⟨_,hw,hshape⟩

end

section

variable [labels : Labels]

open Machine Soundness
namespace Scan
open Derive
variable {ctx : Context} {σ : Nat → Spec.Term} {t u v : Spec.Term}
  {i j n : Nat} {f g x : Cell} {p q : Pattern} {r : Plan}

omit [Labels] in
theorem Reduces.trans (h : Reduces ctx t u) (k : Reduces ctx u v) : Reduces ctx t v :=
  fun _ hw => h _ (k _ hw)

omit [Labels] in
theorem reduce_jump {c : Case} (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (h : run ctx.env ctx.maxBytes c p = some (.jump q)) :
    Reduces ctx (fill σ p) (fill σ q) := fun _ hq => run_ok hs hc h hq

omit [Labels] in
theorem small (h : 8 ≤ ctx.maxBytes) (hn : n ≤ 256) : Spec.numBytes n ≤ ctx.maxBytes := by
  simpa only [Spec.numBytes, ite_eq_left (show n < 2^63 by omega)] using h

omit [Labels] in
theorem inc_ok {i : Nat} (h : 8 ≤ ctx.maxBytes) (hi : i+1 ≤ 256)
    (hx : Gives (call ctx (σ j) []) (.nat i)) : Gives (job ctx σ (.inc (.hole j))) (.nat (i+1)) := by
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,fun m hm => ?_⟩
  simp [job,fill,hk m hm, Spec.numeral, small h hi,bind,Option.bind]

theorem index_zero (hs : ∀ i, Closed (σ i)) (hl : 8 ≤ ctx.maxBytes) (hn : n+1 ≤ 256)
    (hv : Gives (call ctx (σ 7) []) (.nat n)) (hc : firstOK ctx p) :
    Rep ctx (.fin 0) (fill σ p) := by
  simp only [firstOK,Id.run] at hc
  split at hc <;> try contradiction
  rename_i a b ha
  split at hc <;> try contradiction
  rename_i x y he
  simp only [pure, Pure.pure, Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hu⟩,hb⟩,hx⟩,hy⟩ := hc
  have hc : holds ctx σ [] := by simp [holds]
  refine .fin (fill_closed hs hp) (fill_closed hs hb)
    (run_ok hs hc ha ⟨0,fun _ _ => rfl⟩) (fill_closed hs hu) ?_
  have h₁ := run_ok hs hc hx (v := .nat 0) ⟨0,fun _ _ => rfl⟩
  have h₂ := run_ok hs hc hy (inc_ok hl hn hv)
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  apply run_ok hs hc he
  apply Gives.step (t := .const ``Nat.mod 0) (ts := [fill σ x,fill σ y])
  refine ⟨max i j,fun k hk => ?_⟩
  simp only [call] at hi hj
  simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi k (by omega),hj k (by omega),
    Spec.numeral,small hl (show 0 ≤ 256 by decide),bind,Option.bind]

def up (k t : Spec.Term) : Spec.Term := .app (.app (.const ``Fin.succ 0) k) t

theorem index_succ (hc : stepOK ctx) (hl : 8 ≤ ctx.maxBytes) (hi : i+1 ≤ 256)
    (hk : Closed t) (hx : Rep ctx (.fin i) u) : Rep ctx (.fin (i+1)) (up t u) := by
  cases hx with | @fin _ _ a b hu hb hg ha hn =>
    let σ := slots a b .stuck .stuck .stuck u .stuck t
    have hs : ∀ j, Closed (σ j) := slots_closed (f := .stuck) (z := .stuck) (xs := .stuck) (t := .stuck) ha hb (by intro _ _; rfl)
      (by intro _ _; rfl) (by intro _ _; rfl) hu (by intro _ _; rfl) t hk
    have hcase : holds ctx σ stepCase := by
      intro c h; simp [stepCase] at h; subst c; exact ⟨_,hg,fun _ => rfl⟩
    simp only [stepOK,Id.run] at hc
    split at hc <;> try contradiction
    rename_i v pf hv
    simp only [pure, Pure.pure, Bool.and_eq_true,decide_eq_true_eq] at hc
    refine .fin (by intro x i; simp [up,Spec.subst,hk _ _,hu _ _]) (fill_closed hs hc.1.2)
      (run_ok hs hcase hv ⟨0,fun _ _ => rfl⟩) (fill_closed hs hc.1.1) ?_
    exact run_ok hs hcase hc.2 (inc_ok hl hi hn)

def Shift (ctx : Context) (f : Cell) (i : Nat) (t : Spec.Term) : Prop :=
  ∀ j v, i+j ≤ 256 → Rep ctx (.fin j) v →
    ∃ a b, Rep ctx f a ∧ Rep ctx (.fin (i+j)) b ∧ Reduces ctx (.app t v) (.app a b)

theorem initialShift (hf : Rep ctx f t) : Shift ctx f 0 t := by
  intro j v _ hv
  rw [Nat.zero_add]
  exact ⟨_,_,hf,hv,fun _ h => h⟩

theorem Shift.next (hf : Shift ctx f i t) (ht : Closed t) (hu : Closed u)
    (hc : stepOK ctx) (hl : 8 ≤ ctx.maxBytes) :
    Shift ctx f (i+1) (.lam (.app t (up u (.var 0)))) := by
  intro j v hj hv
  have hs := index_succ hc hl (show j+1 ≤ 256 by omega) hu hv
  obtain ⟨a,b,ha,hb,hred⟩ := hf _ _ (by omega) hs
  rw [show i+1+j = i+(j+1) by omega]
  refine ⟨a,b,ha,hb,?_⟩
  intro w hw
  apply Gives.step
  apply Gives.step (t := .lam (.app t (up u (.var 0)))) (ts := [v])
  simp only [Spec.step,Spec.subst,up,ht _ _,hu _ _]
  exact hred w hw

theorem Shift.entry (hf : Shift ctx f i t) (ht : Closed t) (hi : i ≤ 256)
    (hv : Rep ctx (.fin 0) v) : Rep ctx (Scan.entry f i) (.app t v) := by
  obtain ⟨a,b,ha,hb,hred⟩ := hf _ _ hi hv
  exact .demand (by intro x i; simp [Spec.subst,ht x i,hv.closed x i])
    (delay_many (.app (.bvar 0) (.bvar 1)) (.cons ha (.cons hb .nil))) hred

variable {go : Eval ctx} {eq z op add : Cell}

theorem guard_ok (hg : Correct go) (he : Rep ctx eq t) (hx : Rep ctx x u) (hz : Rep ctx z v) :
    Ens (guardEntry go eq x z) (Guarded ctx (.app (.app t u) v)) := by
  have h : Rep ctx (bit eq x z) (.proj ``Decidable 0 (.app (.app t u) v)) :=
    delay_many _ (.cons he (.cons hx (.cons hz .nil)))
  apply (hg.force h).bind
  intro a ha
  split
  · obtain ⟨_,hw,hr⟩ := ha (by intro h; cases h)
    cases hw; rename_i h; cases h
    exact .pure (by intro w h; cases h; exact hr)
  · obtain ⟨_,hw,hr⟩ := ha (by intro h; cases h)
    cases hw; rename_i h; cases h
    exact .pure (by intro w h; cases h; exact hr)
  · exact .pure (by intro w h; cases h)

omit [Labels] in
theorem branch {c : Case} {a b d l y : Pattern} {flag : Bool} (hs : ∀ i, Closed (σ i))
    (hc : holds ctx σ c) (hb : Fuse.condOK ctx ``ite false)
    (he : run ctx.env ctx.maxBytes c q = some (.apply ``ite 1 [a,b,d,l,y]))
    (ha : a.bounded 0) (hp : b.bounded 0) (hd : Closed (fill σ d))
    (hl : l.bounded 0) (hy : y.bounded 0)
    (hg : Gives (call ctx (.proj ``Decidable 0 (fill σ d)) []) (.ctor (DecideList.boolName flag) [])) :
    Reduces ctx (fill σ q) (if flag then fill σ l else fill σ y) := by
  let τ := slots (fill σ a) (fill σ b) (fill σ d) (fill σ l) (fill σ y)
  have ht : ∀ i, Closed (τ i) := slots_closed (fill_closed hs ha) (fill_closed hs hp) hd
    (fill_closed hs hl) (fill_closed hs hy) (by intro _ _; rfl) (by intro _ _; rfl)
  have h : holds ctx τ (Fuse.test flag) := by
    intro w hw
    simp [Fuse.test] at hw
    cases hw
    exact ⟨_,hg,by intro _; cases flag <;> rfl⟩
  simp only [Fuse.condOK,Bool.and_eq_true,decide_eq_true_eq] at hb
  intro w hw
  apply run_ok hs hc he
  cases flag
  · exact (run_ok ht h hb.2 (v := w) hw).unapp.unapp.unapp.unapp.unapp
  · exact (run_ok ht h hb.1 (v := w) hw).unapp.unapp.unapp.unapp.unapp

def pref (r : Plan) (σ : Nat → Spec.Term) : Spec.Term :=
  .app (.app (.app (.app (.app (.const r.op r.arity)
    (σ 0)) (σ 1)) (σ 2)) (σ 3)) (σ 8)

def rest (p : Pattern) := Pattern.app (.app p (.hole 10)) (.hole 11)

def advance (σ : Nat → Spec.Term) (n : Nat) : Nat → Spec.Term
  | 4 => σ 7
  | 7 => .lit (.natVal (n-1))
  | 10 => fill σ (shiftFn 10)
  | 11 => fill σ (shiftFn 11)
  | i => σ i

omit [Labels] in
theorem advance_tail (p : Pattern) (σ : Nat → Spec.Term) (n : Nat) :
    fill σ (tail (p.replace rename)) =
      fill (advance σ n) (rest (p.replace rename)) := by
  simp only [tail,rest,fill,fill_replace]
  congr 3
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _+10 => rfl

structure Ready (ctx : Context) (σ : Nat → Spec.Term) (i n : Nat)
    (r : Plan) (eq z op add f g : Cell) : Prop where
  closed : ∀ i, Closed (σ i)
  number : Gives (call ctx (σ 4) []) (.nat n)
  prev : σ 7 = .lit (.natVal (n-1))
  dec : Rep ctx eq (σ 1)
  zero : Rep ctx z (.proj r.defaultClass 0 (σ 2))
  fn : Rep ctx op (pref r σ)
  acc : Rep ctx add (σ 9)
  left : Shift ctx f i (σ 10)
  right : Shift ctx g i (σ 11)

variable {n : Nat}

theorem Ready.advance' (h : Ready ctx σ i (n+1) r eq z op add f g)
    (hc : stepOK ctx) (hl : 8 ≤ ctx.maxBytes) :
    Ready ctx (advance σ n) (i+1) n r eq z op add f g := by
  refine ⟨?_,?_,rfl,h.dec,h.zero,h.fn,h.acc,?_,?_⟩
  · intro j
    unfold advance; split
    · exact h.closed _
    · intro _ _; rfl
    · exact fill_closed h.closed (by decide)
    · exact fill_closed h.closed (by decide)
    · exact h.closed _
  · change Gives (call ctx (σ 7) []) _
    rw [h.prev]; exact .step ⟨0,fun _ _ => rfl⟩
  · exact h.left.next (h.closed 10) (h.closed 7) hc hl
  · exact h.right.next (h.closed 11) (h.closed 7) hc hl

theorem Ready.holds_more (h : Ready ctx σ i (n+1) r eq z op add f g)
    (hl : 8 ≤ ctx.maxBytes) (hn : i+(n+1) ≤ 256) : holds ctx σ more := by
  intro a ha
  have hx : Gives (call ctx (σ 7) []) (.nat n) := by
    rw [h.prev]; exact .step ⟨0,fun _ _ => rfl⟩
  have hs : ∀ ind, shape ind (.nat (n+1)) = some (``Nat.succ,[fill σ (.hole 7)]) := by
    intro ind; simp [shape, Spec.unpack, fill,h.prev]
  simp [more] at ha
  rcases ha with rfl|rfl
  · exact ⟨_,Fuse.succ_ok hx (by simp [Fuse.checked,small hl (show n+1 ≤ 256 by omega)]),hs⟩
  · exact ⟨_,h.number,hs⟩

theorem combine_ok {y w : Cell} {a : Pattern}
    (h : Ready ctx σ i n r eq z op add f g)
    (hx : Rep ctx x (fill σ (atIndex 10 a))) (hy : Rep ctx y (fill σ (atIndex 11 a)))
    (hw : Rep ctx w (fill σ (tail p))) :
    Rep ctx (sum add (contribution op x y) w) (fill σ (combine r a p)) := by
  have he : Rep ctx (contribution op x y)
      (.app (.app (pref r σ) (fill σ (atIndex 10 a))) (fill σ (atIndex 11 a))) :=
    delay_many _ (.cons h.fn (.cons hx (.cons hy .nil)))
  exact delay_many (.app (.app (.proj ``Add 0 (.bvar 0)) (.bvar 1)) (.bvar 2))
    (.cons h.acc (.cons he (.cons hw .nil)))

def Selected (ctx : Context) (σ : Nat → Spec.Term) (q p : Pattern) (r : Plan)
    (i : Nat) (f g : Cell) (v : Option Bool) :=
  ∀ skip, v = some skip → ∃ a,
    Rep ctx (entry f i) (fill σ (atIndex 10 a)) ∧ Rep ctx (entry g i) (fill σ (atIndex 11 a)) ∧
    Reduces ctx (fill σ q) (if skip then fill σ (tail p) else fill σ (combine r a p))

omit [Labels] in
theorem closed_app (ht : Closed t) (hu : Closed u) : Closed (.app t u) := by
  intro x i; simp [Spec.subst,ht x i,hu x i]

theorem protect_ok (h : Rep ctx x t) (hu : Closed u) (he : Reduces ctx u t) :
    Rep ctx (protect x) u := by
  cases h with
  | demand _ h h' => exact .demand hu h (fun _ hw => he _ (h' _ hw))
  | dead h => exact .demand hu (.dead h) he
  | fact h k => exact .demand hu (.fact h k) he
  | label h => exact .demand hu (.label h) he
  | known h k => exact .demand hu (.known h k) he
  | fin a b c d e => exact .demand hu (.fin a b c d e) he
  | ref a b => exact .demand hu (.ref a b) he

theorem entry_ok {a j : Spec.Term} (ha : Rep ctx f a) (hj : Rep ctx (.fin i) j)
    (hu : Closed u) (hr : Reduces ctx u (.app a j)) : Rep ctx (entry f i) u :=
  protect_ok (delay_many (.app (.bvar 0) (.bvar 1)) (.cons ha (.cons hj .nil))) hu hr

theorem left_ok (hg : Correct go) (h : Ready ctx σ i (n+1) r eq z op add f g)
    (hl : 8 ≤ ctx.maxBytes) (hn : i+(n+1) ≤ 256) (he : equations ctx p q r) :
    Ens (guardEntry go eq (entry f i) (protect z))
      (fun a => ∀ b, a = some b → Test ctx eq z f i b) := by
  simp only [equations,Id.run] at he
  split at he <;> try contradiction
  split at he <;> try contradiction
  simp only [pure,Pure.pure,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hind⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := he
  have hp : Gives (call ctx (σ 7) []) (.nat n) := by
    rw [h.prev]; exact .step ⟨0,fun _ _ => rfl⟩
  have hx := h.left.entry (h.closed 10) (by omega) (index_zero h.closed hl (by omega) hp hind)
  have hz := protect_ok h.zero h.zero.closed (fun _ a => a)
  intro s hs
  refine ⟨(guard_ok hg h.dec hx hz s hs).1, ?_⟩
  intro b hb e u v a j t heq hf hj hu hr hzero hv hr'
  have k := (guard_ok hg heq (entry_ok hf hj hu hr) (protect_ok hzero hv hr') s hs).2
  rw [hb] at k
  exact k

def Collected (ctx : Context) (eq z f : Cell) (i n : Nat) (bs : Option (List Bool)) : Prop :=
  ∀ xs, bs = some xs → Mask ctx eq z f i n xs

theorem collect_ok (hg : Correct go) (h : Ready ctx σ i n r eq z op add f g)
    (hl : 8 ≤ ctx.maxBytes) (hn : i+n ≤ 256) (hc : stepOK ctx)
    (hstep : equations ctx (p.replace rename) (rest (p.replace rename)) r)
    (he : equations ctx (p.replace rename) q r) :
    Ens (collect go eq z f i n) (Collected ctx eq z f i n) := by
  induction n generalizing σ i q with
  | zero =>
    rw [collect]
    exact .pure (by intro xs h; cases h; exact .nil)
  | succ n ih =>
    rw [collect]
    apply (left_ok hg h hl hn he).bind
    intro b hb
    cases b with
    | none => exact .pure (by intro xs h; contradiction)
    | some b =>
      apply (ih (h.advance' hc hl) (by omega) hstep).bind
      intro bs hs
      cases bs with
      | none => exact .pure (by intro xs h; contradiction)
      | some bs =>
        exact .pure (by intro xs e; cases e; exact .cons (hb _ rfl) (hs _ rfl))

theorem summarize_at_ok {idx : Nat} {heavy : Bool}
    (hc : Ens (collect go eq z f 0 n) (Collected ctx eq z f 0 n)) :
    Ens (summarizeAt go eq z f n idx heavy) (Collected ctx eq z f 0 n) := by
  intro s hs
  have aux (i : Nat) : Valid (computeRow go eq z f n i s).2 ∧
      Collected ctx eq z f 0 n (computeRow go eq z f n i s).1 := by
    obtain ⟨hv,hr⟩ := hc s hs
    simp only [computeRow]
    generalize collect go eq z f 0 n s = res at *
    rcases res with ⟨_|xs,t⟩
    · exact ⟨hv,hr⟩
    · exact ⟨hv.insert _ (a := .row eq z f n xs) (hr _ rfl),hr⟩
  simp only [summarizeAt]
  split <;> try exact aux _
  split <;> try exact aux _
  rename_i e z' f' n' bs he
  split <;> try exact aux _
  rename_i h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,hf⟩,heq⟩,hz⟩ := h
  have hm : Mask ctx e z' f' 0 n bs := hs _ _ he
  exact ⟨hs,by intro xs h; cases h; exact hm.transfer heq hz hf⟩

theorem summarize_ok
    (hc : Ens (collect go eq z f 0 n) (Collected ctx eq z f 0 n)) :
    Ens (summarize go eq z f n) (Collected ctx eq z f 0 n) :=
  summarize_at_ok hc

theorem guards_ok (hg : Correct go) (h : Ready ctx σ i (n+1) r eq z op add f g)
    (hl : 8 ≤ ctx.maxBytes) (hn : i+(n+1) ≤ 256) (hb : Fuse.condOK ctx ``ite false)
    (he : equations ctx p q r) {flag : Bool} (ht : Test ctx eq z f i flag) :
    Ens (if flag then pure (some true) else guardEntry go eq (entry g i) (protect z)) (Selected ctx σ q p r i f g) := by
  simp only [equations,Id.run] at he
  split at he <;> try contradiction
  rename_i a c ind zero l b h₁
  split at he <;> try contradiction
  rename_i d e w j m h₂
  simp only [pure,Pure.pure,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hc⟩,hl'⟩,hb'⟩,hz⟩,hd⟩,he⟩,hj⟩,hm⟩,hind⟩,rfl⟩,hz'⟩,hlr⟩,hjr⟩,hmr⟩,_⟩ := he
  have hp : Gives (call ctx (σ 7) []) (.nat n) := by
    rw [h.prev]; exact .step ⟨0,fun _ _ => rfl⟩
  have hi := index_zero h.closed hl (by omega) hp hind
  have hx := h.left.entry (h.closed 10) (by omega) hi
  have hy := h.right.entry (h.closed 11) (by omega) hi
  have hv : Rep ctx (protect z) (fill σ zero) :=
    protect_ok h.zero (fill_closed h.closed hz) (reduce_jump h.closed (by simp [holds]) hz')
  have hh := h.holds_more hl hn
  have hleft := fun {flag : Bool} => branch (flag := flag) h.closed hh hb h₁ ha hc
    (closed_app (closed_app h.dec.closed hx.closed) hv.closed) hl' hb'
  have hright := fun {flag : Bool} => branch (flag := flag) h.closed hh hb h₂ hd he
    (closed_app (closed_app h.dec.closed hy.closed) hv.closed) hj hm
  obtain ⟨x,y,hf,hi,hr⟩ := h.left 0 _ (by omega) hi
  have hv₁ := ht h.dec hf hi hx.closed hr h.zero hv.closed (reduce_jump h.closed (by simp [holds]) hz')
  cases flag
  · apply (guard_ok hg h.dec hy hv).mono
    intro _ hv₂ skip hskip
    refine ⟨ind,hx,hy,(hleft (flag := false) (hv₁ _ rfl)).trans ?_⟩
    cases skip
    · exact (hright (flag := false) (hv₂ _ hskip)).trans (reduce_jump h.closed hh hmr)
    · exact (hright (flag := true) (hv₂ _ hskip)).trans (reduce_jump h.closed hh hjr)
  · apply Ens.pure
    intro skip hskip
    cases hskip
    exact ⟨ind,hx,hy,(hleft (flag := true) (hv₁ _ rfl)).trans (reduce_jump h.closed hh hlr)⟩

theorem loop_ok (hg : Correct go) (h : Ready ctx σ i n r eq z op add f g)
    (hl : 8 ≤ ctx.maxBytes) (hn : i+n ≤ 256) (hc : stepOK ctx) (hb : Fuse.condOK ctx ``ite false)
    (hstep : equations ctx (p.replace rename) (rest (p.replace rename)) r)
    (he : equations ctx (p.replace rename) q r) (hq : q.bounded 0) (hp : (p.replace rename).bounded 0) :
    ∀ {bs}, Mask ctx eq z f i n bs →
    Ens (loop go eq z op add f g i bs) (fun x => Rep ctx x (fill σ q)) := by
  induction n generalizing σ i q with
  | zero =>
    intro _ mask; cases mask
    simp only [equations,Id.run] at he
    split at he <;> try contradiction
    split at he <;> try contradiction
    simp only [pure,Pure.pure,Bool.and_eq_true,decide_eq_true_eq] at he
    have hc : holds ctx σ empty := by
      intro a ha; simp [empty] at ha
      rcases ha with rfl|rfl
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
      · exact ⟨_,h.number,fun _ => rfl⟩
    exact .pure (protect_ok h.zero (fill_closed h.closed hq) (reduce_jump h.closed hc he.2))
  | succ n ih =>
    intro _ mask; cases mask; rename_i ht hm
    rw [loop]
    apply (guards_ok hg h hl hn hb he ht).bind
    intro w hw
    cases w with
    | none => exact .pure (.dead (fill_closed h.closed hq))
    | some skip =>
      have hr : (rest (p.replace rename)).bounded 0 := by simp [rest,Pattern.bounded,hp]
      apply (ih (h.advance' hc hl) (by omega) hstep hr hm).bind
      intro u hu
      rw [← advance_tail] at hu
      obtain ⟨a,hx,hy,hr⟩ := hw skip rfl
      cases skip
      · exact .pure (protect_ok (combine_ok h hx hy hu) (fill_closed h.closed hq) hr)
      · exact .pure (protect_ok hu (fill_closed h.closed hq) hr)

def inputs (ty eq z o mul add n f g : Spec.Term) (k : Nat) : Nat → Spec.Term
  | 0 => ty
  | 1 => eq
  | 2 => z
  | 3 => o
  | 4 => n
  | 7 => .lit (.natVal (k-1))
  | 8 => mul
  | 9 => add
  | 10 => f
  | 11 => g
  | _ => .stuck

theorem use_ok {arg : Args} {ts : List Spec.Term} {s : Name} {k : Nat}
    (hg : Correct go) (ha : Many ctx arg ts) (hd : detect ctx s k = some r) :
    Ens (use go (compile (.proj r.defaultClass 0 (.bvar 0))) (compile (applyPrefix r.op r.arity)) arg) (Returns ctx (call ctx (.const s k) ts)) := by
  rw [detect,obind] at hd
  obtain ⟨d,hd,h⟩ := hd
  split at h <;> try contradiction
  simp only [guarded] at h
  obtain ⟨_,h⟩ := h
  rw [obind] at h
  obtain ⟨⟨r',p⟩,_,h⟩ := h
  simp only [guarded,pure,Option.some.injEq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,hp⟩,hc⟩,hb⟩,he,hstep,rfl⟩ := h
  simp only [use]
  split <;> try exact .bad
  cases ha; rename_i ty _ t ha; cases ha; rename_i eq _ e ha
  cases ha; rename_i z _ hz ha; cases ha; rename_i o _ ho ha
  cases ha; rename_i mul _ m ha; cases ha; rename_i add _ a ha
  cases ha; rename_i num _ x ha; cases ha; rename_i f _ hf ha
  cases ha; rename_i g _ hg' ha; cases ha
  apply (hg.force x).bind
  intro v hv
  split <;> try exact .bad
  rename_i n
  obtain ⟨_,h,hn⟩ := hv (by intro eq; cases eq)
  cases h
  split <;> try exact .bad
  rename_i h
  simp at h
  let σ := inputs ty eq z o mul add num f g n
  have hs : ∀ i, Closed (σ i) := by
    have := t.closed; have := e.closed; have := hz.closed; have := ho.closed
    have := m.closed; have := a.closed; have := x.closed; have := hf.closed; have := hg'.closed
    intro i
    unfold σ inputs
    split <;> first | assumption | intro _ _; rfl
  have hm := delay_many (applyPrefix r'.op r'.arity)
    (.cons t (.cons e (.cons hz (.cons ho (.cons m .nil)))))
  simp only [applyPrefix, Spec.read,List.length_replicate] at hm
  have hr : Ready ctx σ 0 n r' _ _ _ _ _ _ :=
    ⟨hs,hn,rfl,e,delay_many (.proj r'.defaultClass 0 (.bvar 0)) (.cons hz .nil),
      hm,a,initialShift hf,initialShift hg'⟩
  have hq : (start s k).bounded 0 := by
    simp [start,List.foldl,Pattern.bounded]
  apply (summarize_ok (collect_ok hg hr h.2 (by omega) hc hstep he)).bind
  intro bs hm
  cases bs <;> try exact .bad
  apply (loop_ok hg hr h.2 (by omega) hc hb hstep he hq hp (hm _ rfl)).bind
  intro y hy
  apply (hg.force hy).lift
  intro w hw
  change Gives (call ctx (.app (.app (.app (.app (.app (.app (.app (.app (.app
    (.const s k) ty) eq) z) o) mul) add) num) f) g) []) w at hw
  exact hw.unapp.unapp.unapp.unapp.unapp.unapp.unapp.unapp.unapp

end Scan

end

section

variable [labels : Labels]

open Machine Soundness
variable {ctx : Context} {xs ys arg : Args} {ts us : List Spec.Term} {go : Eval ctx}
  {a b : Cell} {t u : Spec.Term} {v w : V} {j : Job} {s : Name} {k : Nat}

theorem Correct.readInt (hg : Correct go) (h : Returns ctx j v) :
    Ens (Graph.readInt go v) (Returns ctx j) := by
  simp only [Graph.readInt]
  split <;> try exact .bad
  · exact .pure h
  obtain ⟨_,hr,hg'⟩ := h (by intro eq; cases eq)
  cases hr; rename_i hs; cases hs; rename_i hu hs; cases hs
  apply (hg.force hu).bind
  intro w hw
  cases w <;> try exact .bad
  obtain ⟨_,hn,hv⟩ := hw (by intro eq; cases eq)
  cases hn
  exact .pure (fun _ => ⟨_,.int hu.closed hv,hg'⟩)

theorem Correct.asInt (hg : Correct go) (h : Rep ctx a t) :
    Ens (Graph.asInt go a) (Returns ctx (call ctx t [])) :=
  (hg.force h).bind fun _ hv => hg.readInt hv

theorem arithCode_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (runCode go s arg (.arith (Fuse.deriveCases ctx s)))
      (Returns ctx (call ctx (.const s 0) ts)) := by
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i x h; cases h; rename_i y h; cases h
  apply (hg.asInt x).bind
  intro l hl
  cases l <;> try exact .bad
  obtain ⟨_,h,hx⟩ := hl (by intro eq; cases eq)
  cases h; rename_i u hu
  apply (hg.asInt y).bind
  intro r hr
  cases r <;> try exact .bad
  obtain ⟨_,h,hy⟩ := hr (by intro eq; cases eq)
  cases h; rename_i v hv
  exact .pure (Fuse.arith_ok x.closed y.closed u v hx hy hu hv)

theorem condCode_ok {dep : Bool} {d : Def}
    (hg : Correct go) (ha : Many ctx arg ts) (hd : Fuse.condOK ctx s dep)
    (base : Ens (execute go s arg d) (Returns ctx (call ctx (.const s 1) ts))) :
    Ens (runCode go s arg (.cond dep d)) (Returns ctx (call ctx (.const s 1) ts)) := by
  simp only [runCode]
  split <;> try exact base
  cases ha; rename_i ta _ a ha; cases ha; rename_i tp _ p ha; cases ha; rename_i tc _ c ha
  cases ha; rename_i tl _ l ha; cases ha; rename_i tr _ r ha; cases ha
  apply (hg.force c).bind
  intro v hv
  split <;> try exact .bad
  obtain ⟨_,h,ic,hc⟩ := hv (by intro eq; cases eq)
  cases h; rename_i h; cases h; rename_i bit fs
  split <;> try exact .bad
  rename_i info he
  split <;> try exact .bad
  rename_i hi
  simp at hi
  apply (hg.force bit).bind
  intro w hw
  split <;> try exact .bad
  obtain ⟨_,h,ib,hb⟩ := hw (by intro eq; cases eq)
  cases h; rename_i h; cases h

  rename_i n
  let σ := slots ta tp tc tl tr
  have hs : ∀ i, Closed (σ i) := slots_closed a.closed p.closed c.closed l.closed r.closed
    (by intro _ _; rfl) (by intro _ _; rfl)
  have hext : Many ctx (if dep then [Cell.dead] else []) ((Fuse.condArgs dep).map (fill σ)) := by
    cases dep
    · exact .nil
    · refine .cons (.dead ?_) .nil
      intro x i
      simp only [fill, Spec.subst, hs _ _ _]
  have hcase : ∀ b : Bool, n = (if b then ``Bool.true else ``Bool.false) → holds ctx σ (Fuse.test b) := by
    intro b hn d hd
    simp [Fuse.test] at hd
    cases hd
    refine ⟨.ctor n [], ?_, fun _ => by simp [shape, Spec.unpack, hn]⟩
    change Gives (call ctx (.proj ``Decidable 0 tc) []) (.ctor n [])
    apply Gives.step
    refine ⟨max ic ib,fun m hm => ?_⟩
    simp only [call] at hc hb
    simp [Spec.step, hc m (by omega), Spec.project, he, hi, guard, hb m (by omega), bind, Option.bind]
  simp only [Fuse.condOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  split
  · rename_i h
    apply (hg.applyCell l hext).lift
    intro w hw
    have hh := run_ok hs (hcase true (eq_of_beq h)) hd.1 (v := w) hw
    exact hh.unapp.unapp.unapp.unapp.unapp
  split
  · rename_i h
    apply (hg.applyCell r hext).lift
    intro w hw
    have hh := run_ok hs (hcase false (eq_of_beq h)) hd.2 (v := w) hw
    exact hh.unapp.unapp.unapp.unapp.unapp
  · exact .bad

open Derive

omit [Labels] in
theorem intEq_ok {a b u v : Spec.Term} {l r : Name} {x y : Nat}
    (he : Fuse.eqOK ctx s) (ha : Closed a) (hb : Closed b) (hu : Closed u) (hv : Closed v)
    (h₁ : Gives (call ctx a []) (.ctor l [u])) (h₂ : Gives (call ctx b []) (.ctor r [v]))
    (h₃ : Gives (call ctx u []) (.nat x)) (h₄ : Gives (call ctx v []) (.nat y))
    (hl : l ∈ Fuse.signs) (hr : r ∈ Fuse.signs) :
    DecideListProof.Returns ctx (.app (.app (.const s 0) a) b) (l == r && x == y) := by
  let σ := slots a b u v .stuck
  have hs : ∀ i, Closed (σ i) := slots_closed ha hb hu hv
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
  have hc : holds ctx σ (Fuse.sameField (x == y) :: Fuse.signCase l r) := by
    intro d hd
    simp only [List.mem_cons, Fuse.signCase, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · refine ⟨.ctor (DecideList.boolName (x == y)) [], ?_, fun _ => rfl⟩
      change Gives (call ctx (.const ``Nat.beq 0) [u,v]) _
      obtain ⟨i,hi⟩ := h₃
      obtain ⟨j,hj⟩ := h₄
      apply Gives.step
      refine ⟨max i j,fun n hn => ?_⟩
      simp only [call] at hi hj
      simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi n (by omega),hj n (by omega),
        Spec.bool,DecideList.boolName,bind,Option.bind]
    · exact ⟨_,h₁,fun _ => rfl⟩
    · exact ⟨_,h₂,fun _ => rfl⟩
  simp only [Fuse.eqOK,List.all_eq_true] at he
  exact DecideListProof.result_ok hs hc (he l hl r hr (x == y) (by cases x == y <;> simp))

theorem answer_ok {a b : Spec.Term} {r : Bool}
    (hr : DecideListProof.Returns ctx (.app (.app (.const s 0) a) b) r) :
    Returns ctx (call ctx (.const s 0) [a,b]) (answer r) := by
  obtain ⟨pf,hpf,h⟩ := hr
  let name := DecideList.boolName r
  have hb : Rep ctx (.ref (.decl name 0) [] (packed name.hash 0)) (.const name 0) :=
    .ref (e := .const _ []) (σ := fun _ => .stuck) (by intro _ _ _; rfl) (by simp)
  exact fun _ => ⟨_, .ctor (.cons hb (.cons (.dead hpf) .nil)),h.unapp.unapp⟩

theorem intEqCode_ok (he : Fuse.eqOK ctx s) (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (runCode go s arg .eqInt)
      (Returns ctx (call ctx (.const s 0) ts)) := by
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i x h; cases h; rename_i y h; cases h
  apply (hg.asInt x).bind
  intro l hl
  cases l <;> try exact .bad
  obtain ⟨_,h,hx⟩ := hl (by intro eq; cases eq)
  cases h; rename_i u hu
  apply (hg.asInt y).bind
  intro r hr
  cases r <;> try exact .bad
  obtain ⟨_,h,hy⟩ := hr (by intro eq; cases eq)
  cases h; rename_i v hv
  dsimp only
  split <;> try exact .bad
  rename_i h
  simp at h
  exact .pure (answer_ok (intEq_ok he x.closed y.closed u v hx hy hu hv h.1 h.2))

theorem literal_ok {a : String} {h : UInt64} (hr : Rep ctx (.ref (.str a) xs h) t) :
    t = .lit (.strVal a) := by
  generalize he : C.str a = c at hr
  cases hr with
  | @ref e _ σ _ hs hb =>
    clear hs hb
    induction e with
    | mdata _ _ ih => exact ih he
    | lit l => cases l <;> simp [compile, Spec.read] at *; exact he.symm
    | app => rw [compile] at he; split at he <;> contradiction
    | _ => cases he

theorem text_ok (ha : Many ctx arg ts) (hc : ByteEq.check ctx s) :
    Ens (runCode go s arg .text) (Returns ctx (call ctx (.const s 0) ts)) := by
  simp only [runCode]
  split
  · cases ha; rename_i x h; cases h; rename_i y h; cases h
    cases x; rename_i hx
    cases y; rename_i hy
    obtain ⟨pf,hpf,h⟩ := ByteEqProof.check_ok hc (labels.ok hx hy)
    exact .pure (fun _ => ⟨_, .ctor (.cons (.ref (e := .const _ []) (σ := fun _ => .stuck)
      (by intro _ _ _; rfl) (by simp)) (.cons (.dead hpf) .nil)),h.unapp.unapp⟩)
  split <;> try exact .bad
  cases ha; rename_i x h; cases h; rename_i y h; cases h
  split <;> try exact .bad
  rename_i b he
  rw [literal_ok x, literal_ok y]
  obtain ⟨pf,hpf,h⟩ := ByteEqProof.check_ok hc he
  have hb : Rep ctx (.ref (.decl (DecideList.boolName b) 0) [] (packed (DecideList.boolName b).hash 0))
      (.const (DecideList.boolName b) 0) :=
    .ref (e := .const _ []) (σ := fun _ => .stuck) (by intro _ _ _; rfl) (by simp)
  exact .pure (fun _ => ⟨_, .ctor (.cons hb (.cons (.dead hpf) .nil)),h.unapp.unapp⟩)

namespace Assoc
variable {p q : Pattern}

def inputs (ty val inst x xs e rest key v : Spec.Term) : Nat → Spec.Term
  | 0 => ty
  | 1 => inst
  | 2 => x
  | 3 => val
  | 4 => xs
  | 5 => e
  | 6 => rest
  | 7 => key
  | 8 => v
  | _ => .stuck

def Fresh (p : Pattern) := ∀ a b c d t e r k v,
  fill (inputs a b c d t e r k v) p = fill (inputs a b c d t .stuck .stuck .stuck .stuck) p

omit [Labels] in
theorem fresh (p : Pattern) : Fresh (p.replace rename) := by
  intro a b c d t e r k v
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => rfl

omit [Labels] in
theorem tail (p : Pattern) (a b c d t e r k v : Spec.Term) :
    fill (inputs a b c d t e r k v) (p.replace update) =
    fill (inputs a b c d r e r k v) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => rfl

theorem loop {ty inst key xs : Cell} {a b c d t : Spec.Term}
    (hg : Correct go) (hay : Rep ctx ty a) (hb : Closed b) (hc : Rep ctx inst c) (hd : Rep ctx key d)
    (inv : equations ctx p (p.replace update)) (fp : Fresh p)
    (n : Nat) (hx : Rep ctx xs t) (first : equations ctx q (p.replace update)) (fq : Fresh q) :
    Ens (findKey go ty inst key n xs) (Returns ctx
      (call ctx (fill (inputs a b c d t .stuck .stuck .stuck .stuck) q) [])) := by
  induction n generalizing xs t q with
  | zero => exact .bad
  | succ n ih =>
    simp only [equations, Bool.and_eq_true, decide_eq_true_eq] at first
    rw [findKey]
    apply (hg.force hx).bind
    intro w hw
    split <;> try exact .bad
    · obtain ⟨_,h,hgives⟩ := hw (by intro e; cases e)
      cases h; rename_i h; cases h
      have hs : ∀ i, Closed (inputs a b c d t .stuck .stuck .stuck .stuck i) := by
        intro i; unfold inputs; split <;> first | exact hay.closed | exact hb | exact hc.closed | exact hd.closed | exact hx.closed | intro _ _; rfl
      refine .pure (fun _ => ⟨_, .ctor .nil, run_ok hs ?_ first.1.1 ⟨0,fun _ _ => rfl⟩⟩)
      intro u hu; simp only [List.mem_singleton] at hu; cases hu
      exact ⟨_,hgives,fun _ => rfl⟩
    obtain ⟨_,h,hlist⟩ := hw (by intro e; cases e)
    cases h; rename_i h; cases h; rename_i e _ he h; cases h; rename_i r _ hr h; cases h
    apply (hg.force he).bind
    intro w hw
    split <;> try exact .bad
    obtain ⟨_,h,hpair⟩ := hw (by intro e; cases e)
    cases h; rename_i h; cases h; rename_i k _ hk h; cases h; rename_i v _ hv h; cases h
    let σ := inputs a b c d t e r k v
    have hs : ∀ i, Closed (σ i) := by
      intro i; unfold σ inputs
      split <;> first | exact hay.closed | exact hb | exact hc.closed | exact hd.closed | exact hx.closed |
        exact he.closed | exact hr.closed | exact hk.closed | exact hv.closed | intro _ _; rfl
    have htest (j : Bool)
        (hp : Gives (call ctx (.const ``BEq.beq 1) [a,c,d,k]) (.ctor (DecideList.boolName j) [])) :
        holds ctx σ (test j) := by
      intro z hz
      simp only [test,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨_,hlist,fun _ => rfl⟩
      · exact ⟨_,hpair,fun _ => rfl⟩
      · exact ⟨_,hp,fun _ => rfl⟩
    rw [← fq a b c d t e r k v]
    apply (hg.body (.const ``BEq.beq [.zero]) (.cons hay (.cons hc (.cons hd (.cons hk .nil))))).bind
    intro w hw
    split <;> try exact .bad
    · obtain ⟨_,h,hcmp⟩ := hw (by intro e; cases e)
      cases h; rename_i h; cases h
      exact .pure (fun _ => ⟨_,.ctor (.cons hv .nil),
        run_ok hs (htest true hcmp) first.1.2 ⟨0,fun _ _ => rfl⟩⟩)
    · obtain ⟨_,h,hcmp⟩ := hw (by intro e; cases e)
      cases h; rename_i h; cases h
      apply (ih hr inv fp).lift
      intro z hz
      apply run_ok hs (htest false hcmp) first.2
      rw [job, tail, fp]
      exact hz

end Assoc

theorem lookup_ok (hg : Correct go) (ha : Many ctx arg ts) (hd : Assoc.check ctx) :
    Ens (runCode go ``List.lookup arg .lookup) (Returns ctx (call ctx (.const ``List.lookup 2) ts)) := by
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i ty ha; cases ha; rename_i val ha; cases ha; rename_i inst ha
  cases ha; rename_i x ha; cases ha; rename_i xs ha; cases ha
  unfold Assoc.check at hd
  split at hd <;> try contradiction
  rw [Bool.and_eq_true] at hd
  apply (Assoc.loop hg ty val.closed inst x hd.2 (Assoc.fresh _) 1024 xs hd.1
    (by intro _ _ _ _ _ _ _ _ _; rfl)).lift
  exact fun _ h => h.unapp.unapp.unapp.unapp.unapp

namespace FinElim

def inputs (t u v : Spec.Term) (n : Nat) (a b c d e : Spec.Term) : Nat → Spec.Term
  | 0 => t
  | 1 => u
  | 2 => v
  | 3 => .lit (.natVal n)
  | 4 => a
  | 5 => b
  | 6 => c
  | 7 => d
  | 9 => e
  | _ => .stuck

omit [Labels] in
theorem unapp {σ : Nat → Spec.Term} {b : Bool} {v : Spec.Value}
    (h : Gives (call ctx (fill σ (start s k b)) []) v) :
    Gives (call ctx (.const s k) (σ 4::σ 5::σ 6::σ 7::σ 0::(more b).map (fill σ))) v := by
  have he := jump_ok _ _ _ h
  rw [List.append_nil] at he
  exact he.unapp.unapp.unapp.unapp.unapp

theorem select {t u v a b c d e : Spec.Term} {z f : Cell} {extra : Bool} {n : Nat}
    (hg : Correct go) (ha : Closed a) (hb : Closed b) (hz : Rep ctx z c) (hf : Rep ctx f d)
    (ht : Closed t) (hu : Closed u) (hv : Closed v) (he : Closed e)
    (hm : Many ctx arg (if extra then [e] else []))
    (hchk : check ctx s k extra)
    (h₁ : Gives (call ctx t []) (.ctor ``Fin.mk [u,v]))
    (h₂ : Gives (call ctx u []) (.nat n)) :
    Ens (match n with
      | 0 => applyCell go z arg
      | n+1 => if Spec.numBytes (n+1) ≤ ctx.maxBytes then applyCell go f (.fin n::arg) else pure .bad)
      (Returns ctx (call ctx (.const s k) (a::b::c::d::t::(if extra then [e] else [])))) := by
  simp only [check,Id.run,pure] at hchk
  split at hchk <;> try contradiction
  rename_i x as hsucc
  split at hchk <;> try contradiction
  rename_i pf hmk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨rfl,hx⟩,hp⟩,hzero⟩ := hchk
  let σ := inputs t u v (n-1) a b c d e
  have hs : ∀ i, Closed (σ i) := by
    intro i; unfold σ inputs
    split <;> first | assumption | exact hz.closed | exact hf.closed | intro _ _; rfl
  have heq : (more extra).map (fill σ) = (if extra then [e] else []) := by cases extra <;> rfl
  rw [← heq] at hm ⊢
  cases n with
  | zero =>
    apply (hg.applyCell hz hm).lift
    intro w hw
    refine unapp (σ := σ) (run_ok hs ?_ hzero hw)
    intro q hq
    simp [test] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨_,h₁,fun _ => rfl⟩
    · exact ⟨_,h₂,fun _ => rfl⟩
    · exact ⟨_,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n =>
    dsimp only
    split <;> try exact .bad
    rename_i hlim
    have hfin : Rep ctx (.fin n) (fill σ x) :=
      .fin (fill_closed hs hx) (fill_closed hs hp) (run_ok hs (by simp [holds]) hmk ⟨0,fun _ _ => rfl⟩)
        (by intro _ _; rfl) (.step ⟨0,fun _ _ => rfl⟩)
    apply (hg.applyCell hf (.cons hfin hm)).lift
    intro w hw
    refine unapp (σ := σ) (run_ok hs ?_ hsucc hw)
    intro q hq
    simp [test] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨_,h₁,fun _ => rfl⟩
    · exact ⟨_,h₂,fun _ => rfl⟩
    · have hnum : Gives (call ctx (σ 3) []) (.nat n) := .step ⟨0,fun _ _ => rfl⟩
      exact ⟨.nat (n+1),Fuse.succ_ok hnum (by simp [Fuse.checked,hlim]),fun _ => rfl⟩

end FinElim

theorem fin_ok (hg : Correct go) (ha : Many ctx arg ts)
    (h₀ : FinElim.check ctx s k false) (h₁ : FinElim.check ctx s k true) :
    Ens (runCode go s arg .atFin) (Returns ctx (call ctx (.const s k) ts)) := by
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i a ha; cases ha; rename_i b ha; cases ha; rename_i z ha
  cases ha; rename_i f ha; cases ha; rename_i x ha
  split <;> try exact .bad
  rename_i hlen
  apply (hg.force x).bind
  intro w hw
  split <;> try exact .bad
  obtain ⟨_,h,hx⟩ := hw (by intro eq; cases eq)
  cases h; rename_i h; cases h; rename_i u h; cases h; rename_i v h; cases h
  apply (hg.force u).bind
  intro r hr
  cases r <;> try exact .bad
  obtain ⟨_,h,hu⟩ := hr (by intro eq; cases eq)
  cases h
  dsimp only
  cases ha with
  | nil =>
    exact FinElim.select (extra := false) hg a.closed b.closed z f x.closed u.closed v.closed
      (e := .stuck) (by intro _ _; rfl) .nil h₀ hx hu
  | cons he hr =>
    cases hr
    · exact FinElim.select (extra := true) hg a.closed b.closed z f x.closed u.closed v.closed he.closed
        (.cons he .nil) h₁ hx hu
    · simp at hlen; omega

namespace Get
variable {p q : Pattern}

def Fresh (p : Pattern) := ∀ a b c d t x y z,
  fill (slots a b c d t x y z) p = fill (slots a b c d t) p

omit [Labels] in
theorem fresh (p : Pattern) : Fresh (.app (p.replace rename) (.hole 3)) := by
  intro a b c d t x y z
  simp only [fill,fill_replace]
  apply congrArg (fun y => Spec.Term.app y _)
  apply congrArg (fun f => fill f p)
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl

theorem loop {a b c d t : Spec.Term} {xs : Cell}
    (hg : Correct go) (ha : Closed a) (inv : equations ctx (.app (p.replace rename) (.hole 3))
      ((p.replace rename).replace update))
    (n : Nat) (hx : Rep ctx xs t) (hb : Closed b) (hc : Closed c) (hd : Closed d)
    (hi : Gives (call ctx d []) (.ctor ``Fin.mk [b,c])) (hn : Gives (call ctx b []) (.nat n))
    (first : equations ctx q ((p.replace rename).replace update)) (fq : Fresh q) :
    Ens (seek go n xs) (Returns ctx (call ctx (fill (slots a b c d t) q) [])) := by
  induction n generalizing xs t b c d q with
  | zero =>
    simp only [equations,Id.run,pure] at first
    split at first <;> try contradiction
    split at first <;> try contradiction
    simp only [Bool.and_eq_true,decide_eq_true_eq] at first
    rw [seek]
    apply (hg.force hx).bind
    intro w hw
    split <;> try exact .bad
    obtain ⟨_,h,hlist⟩ := hw (by intro e; cases e)
    cases h; rename_i h; cases h; rename_i x _ he h; cases h; rename_i y _ hr h; cases h
    rw [← fq a b c d t x y .stuck]
    have hs := slots_closed ha hb hc hd hx.closed he.closed hr.closed
    apply (hg.force he).lift
    intro u hu
    refine run_ok hs ?_ first.2 hu
    intro z hz
    simp [test] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨_,hlist,fun _ => rfl⟩
    · exact ⟨_,hi,fun _ => rfl⟩
    · exact ⟨_,hn,fun _ => rfl⟩
  | succ n ih =>
    simp only [equations,Id.run,pure] at first
    split at first <;> try contradiction
    rename_i g idx heq
    split at first <;> try contradiction
    rename_i pf hidx
    simp only [Bool.and_eq_true,decide_eq_true_eq] at first
    obtain ⟨⟨⟨rfl,hclosed⟩,hp⟩,_⟩ := first
    rw [seek]
    apply (hg.force hx).bind
    intro w hw
    split <;> try exact .bad
    obtain ⟨_,h,hlist⟩ := hw (by intro e; cases e)
    cases h; rename_i h; cases h; rename_i x _ he h; cases h; rename_i y _ hr h; cases h
    let l := Spec.Term.lit (.natVal n)
    let σ := slots a b c d t x y l
    have hl : Closed l := fun _ _ => rfl
    have hs : ∀ i, Closed (σ i) := slots_closed ha hb hc hd hx.closed he.closed hr.closed l hl
    have hfin : Gives (call ctx (fill σ idx) []) (.ctor ``Fin.mk [l,fill σ pf]) :=
      run_ok hs (by simp [holds]) hidx ⟨0,fun _ _ => rfl⟩
    apply (ih hr hl (fill_closed hs hp) (fill_closed hs hclosed) hfin
      (.step ⟨0,fun _ _ => rfl⟩) inv (fresh _)).lift
    intro u hu
    rw [← fq a b c d t x y l]
    refine run_ok hs ?_ heq ?_
    · intro z hz
      simp [test] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨_,hlist,fun _ => rfl⟩
      · exact ⟨_,hi,fun _ => rfl⟩
      · exact ⟨_,hn,fun _ => rfl⟩
    · simp only [job,fill,σ,fill_replace] at hu ⊢
      have ht : (fun i => fill (slots a b c d t x y l) (Pattern.replace update (rename i))) =
          (fun i => fill (slots a l (fill σ pf) (fill σ idx) y) (rename i)) := by
        funext i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => rfl
      rw [show (fun i => fill (fun j => fill (slots a b c d t x y l) (update j)) (rename i)) =
          (fun i => fill (slots a l (fill σ pf) (fill σ idx) y) (rename i)) from
        by simpa only [fill_replace] using ht]
      exact hu
end Get

theorem get_ok (hg : Correct go) (ha : Many ctx arg ts) (hd : Get.check ctx) :
    Ens (runCode go ``List.get arg .listGet) (Returns ctx (call ctx (.const ``List.get 1) ts)) := by
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i a ha; cases ha; rename_i xs ha; cases ha; rename_i i ha; cases ha
  apply (hg.force i).bind
  intro w hw
  split <;> try exact .bad
  obtain ⟨_,h,hfin⟩ := hw (by intro eq; cases eq)
  cases h; rename_i h; cases h; rename_i u h; cases h; rename_i v h; cases h
  apply (hg.force u).bind
  intro r hr
  cases r <;> try exact .bad
  obtain ⟨_,h,hu⟩ := hr (by intro eq; cases eq)
  cases h
  dsimp only
  split <;> try exact .bad
  simp only [Get.check] at hd
  split at hd <;> try contradiction
  rw [Bool.and_eq_true] at hd
  apply (Get.loop hg a.closed hd.2 _ xs u.closed v.closed i.closed hfin hu hd.1
    (by intro _ _ _ _ _ _ _ _; rfl)).lift
  exact fun _ h => h.unapp.unapp.unapp

namespace ForallList
open Derive.DecideList Soundness.DecideListProof

theorem longList_ok {l : Spec.Term} {xs : Cell} {n : Nat} (hg : Correct go) (hx : Rep ctx xs l) :
    Ens (longList go n xs) (fun _ => True) := by
  induction n generalizing xs l with
  | zero => exact .pure trivial
  | succ n ih =>
    rw [longList]
    apply (hg.force hx).bind
    intro v hv
    split <;> try exact .pure trivial
    obtain ⟨_,h,hr⟩ := hv (by simp)
    cases h; rename_i h; cases h; rename_i h; cases h; rename_i ht _
    exact ih ht

theorem testElement_ok {f x : Spec.Term} {fn arg : Cell} (hg : Correct go) (hf : Rep ctx fn f)
    (hx : Rep ctx arg x) : Ens (testElement go fn arg) (Scan.Guarded ctx (.app f x)) := by
  simp only [testElement]
  apply (hg.applyCell hf (.cons hx .nil)).bind
  intro v hv
  split <;> try exact .pure (by intro w h; cases h)
  obtain ⟨_,h,hval⟩ := hv (by intro eq; cases eq)
  have hav := Gives.step (t := Spec.Term.app f x) hval
  cases h; rename_i h; cases h; rename_i bit fs
  split <;> try exact .pure (by intro w h; cases h)
  rename_i info he'
  split <;> try exact .pure (by intro w h; cases h)
  rename_i hi
  simp at hi
  apply (hg.force bit).bind
  intro w hw
  have proj : ∀ k, w = .ctor k [] →
      Gives (call ctx (.proj ``Decidable 0 (.app f x)) []) (.ctor k []) := by
    intro k eq; subst w
    obtain ⟨_,h,ib,hbit⟩ := hw (by intro eq; cases eq)
    cases h; rename_i h; cases h
    apply Gives.step
    obtain ⟨ic,hc⟩ := hav
    refine ⟨max ic ib,fun m hm => ?_⟩
    simp only [call] at hc hbit
    simp [Spec.step, hc m (by omega), Spec.project, he', hi, guard, hbit m (by omega), bind, Option.bind]
  split
  · exact .pure (by intro b h; cases h; exact proj _ rfl)
  · exact .pure (by intro b h; cases h; exact proj _ rfl)
  · exact .pure (by intro b h; cases h)

def Uniform (ctx : Context) (f : Spec.Term) (b : Bool) :=
  b → ∀ x, Closed x → Scan.Guarded ctx (.app f x) (some true)

theorem probe_ok {f l : Spec.Term} {fn xs : Cell} (hg : Correct go) (hf : Rep ctx fn f)
    (hx : Rep ctx xs l) : Ens (probe go fn xs) (Uniform ctx f) := by
  simp only [probe]
  apply (longList_ok hg hx).bind
  intro _ _
  split <;> try exact .pure (by intro h; contradiction)
  have h : Ens (testElement go fn .dead)
      (fun r => ∀ x, Closed x → Scan.Guarded ctx (.app f x) r) := by
    intro s hs
    exact ⟨(testElement_ok hg hf (.dead (t := .stuck) (fun _ _ => rfl)) s hs).1,
      fun x h => (testElement_ok hg hf (.dead h) s hs).2⟩
  apply h.bind
  intro _ hp
  split <;> try exact .pure (by intro h; contradiction)
  exact .pure (fun _ => hp)

theorem loop {a b f l : Spec.Term} {fn arg : Cell} {p q : Pattern} {j : Job} {uniform : Bool} (hg : Correct go) (hu : Uniform ctx f uniform)
    (inv : DecideList.step ctx.env ctx.maxBytes p (p.replace update))
    (fp : DecideListProof.Fresh p) (ha : Closed a) (hb : Closed b)
    (hf : Rep ctx fn f) (hx : Rep ctx arg l)
    (first : DecideList.step ctx.env ctx.maxBytes q (p.replace update))
    (fq : DecideListProof.Fresh q) (n : Nat)
    (done : ∀ b', DecideListProof.Returns ctx (fill (slots a b f .stuck l) q) b' →
      Graph.Returns ctx j (answer b')) :
    Ens (allList go fn uniform n arg) (Graph.Returns ctx j) := by
  induction n generalizing arg l q with
  | zero => exact .bad
  | succ n ih =>
    simp only [DecideList.step,Bool.and_eq_true] at first
    obtain ⟨⟨⟨hn,hfals⟩,ht⟩,he⟩ := first
    rw [allList]
    apply (hg.force hx).bind
    intro w hw
    split <;> try exact .bad
    · obtain ⟨_,h,hlist⟩ := hw (by intro eq; cases eq)
      cases h; rename_i h; cases h
      have hs := slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl) hx.closed
        (x := .stuck) (t := .stuck) (fun _ _ => rfl) (fun _ _ => rfl)
      refine .pure (done _ (DecideListProof.result_ok hs ?_ hn))
      intro d hd
      rw [List.mem_singleton] at hd
      subst d
      exact ⟨_,hlist,fun _ => rfl⟩
    obtain ⟨_,h,hlist⟩ := hw (by intro eq; cases eq)
    cases h; rename_i h; cases h; rename_i x _ hh h; cases h; rename_i t _ ht' h; cases h
    have hs := fun pf hpf => slots_closed ha hb hf.closed (z := .stuck) (fun _ _ => rfl)
      hx.closed hh.closed ht'.closed pf hpf
    rename_i head tail
    have tested : Ens (if uniform then pure (some true) else testElement go fn head)
        (Scan.Guarded ctx (.app f x)) := by
      split
      · exact .pure (hu ‹_› _ hh.closed)
      · exact testElement_ok hg hf hh
    apply tested.bind
    intro w hw
    split <;> try exact .bad
    rename_i r
    have proj := hw r rfl
    cases r
    case true =>
      apply ih ht' inv fp
      rintro r ⟨pf,hpf,hrec⟩
      apply done
      rw [← fq a b f l x t pf]
      have hcase : holds ctx (slots a b f .stuck l x t pf) (again (p.replace update) r) := by
        intro d h
        simp [again, test] at h
        rcases h with rfl | rfl | rfl
        · refine ⟨.ctor ``Decidable.intro [.const (boolName r) 0,pf],?_,fun _ => rfl⟩
          rw [job, DecideListProof.tail]; exact hrec
        · exact ⟨_,hlist,fun _ => rfl⟩
        · exact ⟨_,proj,fun _ => rfl⟩
      apply DecideListProof.result_ok (hs pf hpf) hcase
      cases r <;> assumption
    case false =>
      apply Ens.pure
      apply done
      rw [← fq a b f l x t .stuck]
      refine DecideListProof.result_ok (hs .stuck (fun _ _ => rfl)) ?_ hfals
      intro d h
      simp [test] at h
      rcases h with rfl | rfl
      · exact ⟨_,hlist,fun _ => rfl⟩
      · exact ⟨_,proj,fun _ => rfl⟩

theorem check_ok (hg : Correct go) (ha : Many ctx arg ts)
    (hd : DecideList.check ctx.env ctx.maxBytes s k) :
    Ens (runCode go s arg .listAll) (Graph.Returns ctx (call ctx (.const s k) ts)) := by
  rw [DecideList.check, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hd
  obtain ⟨⟨rfl,rfl⟩,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i a ha; cases ha; rename_i b ha; cases ha; rename_i f ha; cases ha; rename_i xs ha; cases ha
  apply (probe_ok hg f xs).bind
  intro _ hu
  refine loop hg hu hd.1.2 (DecideListProof.fresh _) a.closed b.closed f xs hd.1.1
    (by intro _ _ _ _ _ _ _; rfl) _ ?_
  rintro r ⟨pf,hpf,h⟩
  have hb : Rep ctx (.ref (.decl (boolName r) 0) [] (packed (boolName r).hash 0))
      (.const (boolName r) 0) :=
    .ref (e := .const _ []) (σ := fun _ => .stuck) (by intro _ _ _; rfl) (by simp)
  exact fun _ => ⟨_, .ctor (.cons hb (.cons (.dead hpf) .nil)),h.unapp.unapp.unapp.unapp⟩

end ForallList

namespace Pair

variable {l r : Name} {σ : Nat → Spec.Term} {i j : Nat} {p q : Pattern} {c : Case} {b : Bool}

omit [Labels] in
theorem sameInt {a u v : Spec.Term} {x : Nat}
    (h₁ : Gives (call ctx t []) (.ctor l [u])) (h₂ : Gives (call ctx a []) (.ctor l [v]))
    (h₃ : Gives (call ctx u []) (.nat x)) (h₄ : Gives (call ctx v []) (.nat x)) :
    Checked ctx Spec.maxDataChecks [t] [a] true := by
  intro _
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  obtain ⟨k,hk⟩ := h₃
  obtain ⟨m,hm⟩ := h₄
  refine ⟨max (max i j) (max k m), fun n hn => ?_⟩
  simp only [call] at hi hj hk hm
  rw [Spec.maxDataChecks, show 65536 = (65534:Nat)+1+1 from rfl, Spec.sameData,
    hi n (by omega),hj n (by omega)]
  simp only [Spec.compareHead,beq_self_eq_true,Bool.and_self,↓reduceIte,List.length_cons,List.length_nil]
  cases Spec.dataFields ctx.env l 1
  · rfl
  · simp only [List.take_succ_cons,List.take_nil,List.append_nil]
    rw [Spec.sameData, hk n (by omega),hm n (by omega)]
    simp [Spec.compareHead,Spec.sameData]

structure Setup (ctx : Context) : Prop where
  intro : ∃ info, ctx.env.find? ``Decidable.intro = some (.ctorInfo info) ∧ info.induct = ``Decidable
  bool : ∀ b, run ctx.env ctx.maxBytes [] (.const (DecideList.boolName b) 0) =
    some (.ctor (DecideList.boolName b) [])
  eqrec : Spec.hasEqRec ctx.env
  ints : Fuse.eqOK ctx ``Int.instDecidableEq

def Compared (ctx : Context) (σ : Nat → Spec.Term) (i j : Nat) (o : Option Bool) :=
  ∀ b, o = some b →
    holds ctx σ [field i j b] ∧ Checked ctx Spec.maxDataChecks [σ i] [σ j] b

theorem compared {a b : Cell} (hg : Correct go) (h : Setup ctx)
    (hx : Rep ctx a (σ i)) (hy : Rep ctx b (σ j)) :
    Ens (compare go a b) (Compared ctx σ i j) := by
  simp only [compare]
  apply (hg.asInt hx).bind
  intro v hv
  split <;> try exact .pure (by intro _ h; contradiction)
  rename_i l x
  obtain ⟨_,h₁,ha⟩ := hv (by intro eq; cases eq)
  cases h₁; rename_i u hu
  apply (hg.asInt hy).bind
  intro v hv
  split <;> try exact .pure (by intro _ h; contradiction)
  rename_i r y
  obtain ⟨_,h₂,hb⟩ := hv (by intro eq; cases eq)
  cases h₂; rename_i v hvField
  split <;> try exact .pure (by intro _ h; contradiction)
  rename_i he
  simp at he
  apply Ens.pure
  intro b e
  cases e
  constructor
  · obtain ⟨_,_,n,hn⟩ := intEq_ok h.ints hx.closed hy.closed u v ha hb hu hvField he.1 he.2
    have hc : ∀ _ : Nat, Closed Spec.Term.stuck := by intro _ _ _; rfl
    let flag := l == r && x == y
    let name := DecideList.boolName flag
    have hm : Gives (call ctx (.const name 0) []) (.ctor name []) :=
      run_ok hc (by simp [holds]) (h.bool flag) ⟨0,fun _ _ => rfl⟩
    obtain ⟨m,hm⟩ := hm
    obtain ⟨info,hi,hind⟩ := h.intro
    intro w hw; simp at hw; subst w
    refine ⟨.ctor name [],?_,fun _ => rfl⟩
    change Gives (call ctx (.proj ``Decidable 0 (.app (.app (.const ``Int.instDecidableEq 0) (σ i)) (σ j))) []) _
    apply Gives.step
    refine ⟨max n m,fun k hk => ?_⟩
    simp only [call] at hn hm
    simp only [Spec.step, hn k (by omega),Spec.project,hi,hind, beq_self_eq_true, guard,
      ↓reduceIte,bind,Option.bind,pure,List.getElem?_cons_zero]
    exact hm _ (by omega)
  · by_cases eq : l == r && x == y
    · simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      simpa using sameInt ha hb hu hvField
    · exact fun he => False.elim (eq he)

omit [Labels] in
theorem extend (a : Assumption) (ha : holds ctx σ [a]) (hc : holds ctx σ c) :
    holds ctx σ (a :: c) := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · exact ha _ (by simp [h])
  · exact hc _ h

omit [Labels] in
theorem next_ok (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c) (h : Setup ctx)
    (he : next ctx p c i j = some q) (hb : Compared ctx σ i j (some b)) :
    if b then
      holds ctx σ (field i j true :: c) ∧ Scan.Reduces ctx (fill σ p) (fill σ q)
    else DecideListProof.Returns ctx (fill σ p) false := by
  rw [next,guarded,obind] at he
  obtain ⟨hl,_,hr,he⟩ := he
  split at he <;> try contradiction
  simp only [guarded,Bool.and_eq_true,beq_iff_eq,pure,Option.some.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
  obtain ⟨hm,hk⟩ := hb b rfl
  have hc := extend _ hm hc
  cases b
  · exact DecideListProof.result_ok hs hc hl
  refine ⟨hc,?_⟩
  intro w hw
  apply run_ok hs hc hr
  apply Gives.step
  obtain ⟨l,hl⟩ := hk rfl
  obtain ⟨k,hk⟩ := hw
  refine ⟨max k l,fun n hn => ?_⟩
  simp [Spec.step,Spec.constant,Spec.primitive?,h.eqrec,Spec.eqRec,guard,fill,hl n (by omega)]
  exact hk _ (by omega)

omit [Labels] in
theorem transport (hr : Scan.Reduces ctx t u) (h : DecideListProof.Returns ctx u b) :
    DecideListProof.Returns ctx t b := by
  obtain ⟨_,hp,hg⟩ := h
  exact ⟨_,hp,hr _ hg⟩

theorem code_ok {tag : Name} (hg : Correct go) (ha : Many ctx arg ts)
    (hd : detect ctx s k = some tag) :
    Ens (runCode go s arg (.pair tag)) (Returns ctx (call ctx (.const s k) ts)) := by
  rw [detect,guarded,obind] at hd
  obtain ⟨hk,_,_,hd⟩ := hd
  simp at hk
  subst k
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [obind] at hd
  obtain ⟨_,_,hd⟩ := hd
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  rw [obind] at hd
  obtain ⟨_,_,hd⟩ := hd
  split at hd <;> try contradiction
  rw [guarded] at hd
  obtain ⟨_,hd⟩ := hd
  split at hd <;> try contradiction
  simp only [guarded,pure,Option.some.injEq] at hd
  obtain ⟨hv,rfl⟩ := hd
  simp only [valid,Id.run] at hv
  split at hv <;> try contradiction
  rename_i info he
  simp only [pure,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨hi,ht⟩,hf⟩,heq⟩,hint⟩,hcheck⟩ := hv
  have setup : Setup ctx := ⟨⟨info,he,hi⟩,by intro b; cases b <;> assumption,heq,hint⟩
  simp only [Pair.check,Id.run] at hcheck
  split at hcheck <;> try contradiction
  rename_i f hfirst
  split at hcheck <;> try contradiction
  rename_i l hlast
  simp only [runCode]
  split <;> try exact .bad
  cases ha; rename_i x _ a h; cases h; rename_i y _ b h; cases h
  apply (hg.force a).bind
  intro v hv
  split <;> try exact .bad
  obtain ⟨_,hx,ha⟩ := hv (by intro eq; cases eq)
  cases hx; rename_i h; cases h; rename_i x₁ _ u h; cases h; rename_i x₂ _ v h; cases h
  apply (hg.force b).bind
  intro w hw
  split <;> try exact .bad
  rename_i tag p₁ p₂
  obtain ⟨_,hy,hb⟩ := hw (by intro eq; cases eq)
  cases hy; rename_i h; cases h; rename_i y₁ _ p h; cases h; rename_i y₂ _ q h; cases h
  split <;> try exact .bad
  rename_i he
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  let σ := slots x y x₁ x₂ y₁ y₂
  have hs : ∀ i, Closed (σ i) := slots_closed a.closed b.closed u.closed v.closed p.closed q.closed
    (by intro _ _; rfl)
  have hc : holds ctx σ (fields tag) := by
    intro t ht
    simp [fields] at ht
    rcases ht with rfl|rfl
    · exact ⟨_,ha,fun _ => rfl⟩
    · exact ⟨_,hb,fun _ => rfl⟩
  apply (compared (σ := σ) (i := 2) (j := 4) hg setup u p).bind
  intro r hr
  cases r with
  | none => exact .bad
  | some r =>
    cases r
    · exact .pure (answer_ok (next_ok hs hc setup hfirst hr))
    obtain ⟨hc,hr⟩ := next_ok hs hc setup hfirst hr
    apply (compared (σ := σ) (i := 3) (j := 5) hg setup v q).bind
    intro r h
    cases r with
    | none => exact .bad
    | some r =>
      cases r
      · exact .pure (answer_ok (transport hr (next_ok hs hc setup hlast h)))
      obtain ⟨hc,h⟩ := next_ok hs hc setup hlast h
      exact .pure (answer_ok (transport (hr.trans h) (DecideListProof.result_ok hs hc hcheck)))

end Pair

theorem generate_ok (hg : Correct go) (ha : Many ctx arg ts) :
    Ens (runCode go s arg (generate ctx s k)) (Returns ctx (call ctx (.const s k) ts)) := by
  have base : Ens (execute go s arg (resolve ctx s k)) (Returns ctx (call ctx (.const s k) ts)) :=
    (resolve_ok hg ha).lift (fun _ h => .step h)
  unfold generate
  split
  · exact Pair.code_ok hg ha (by assumption)
  split
  · exact Scan.use_ok hg ha (by assumption)
  split
  · exact ForallList.check_ok hg ha (by assumption)
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,hd⟩ := h
    exact get_ok hg ha hd
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact fin_ok hg ha h.1.2 h.2
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl,_⟩,hd⟩ := h
    exact intEqCode_ok hd hg ha
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,hd⟩ := h
    exact lookup_ok hg ha hd
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl,_⟩,hd⟩ := h
    exact text_ok ha hd
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl,_⟩,hd⟩ := h
    exact condCode_ok hg ha hd base
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl,_⟩ := h
    exact arithCode_ok hg ha
  · split
    · exact base
    · exact selectCode_ok hg ha base

end

section

variable [labels : Labels]

open Machine Soundness
variable {ctx : Context} {xs ys arg : Args} {ts us : List Spec.Term} {go : Eval ctx}
  {a b : Cell} {t u : Spec.Term} {v w : V} {j : Job} {s : Name} {k : Nat}

theorem getDef_ok (ctx : Context) (s : Name) (k : Nat) :
    Ens (getDef ctx s k) (fun d => d = generate ctx s k) := by
  intro st hv
  simp only [getDef]
  split
  · rename_i t l d hd he
    split
    · rename_i hm
      simp only [Bool.and_eq_true,beq_iff_eq] at hm
      exact ⟨hv,by rw [hm.1,hm.2]; exact hd⟩
    · exact ⟨hv,rfl⟩
  · exact ⟨hv,rfl⟩

theorem getMethod_ok (ctx : Context) (k : Method) :
    Ens (getMethod ctx k) (fun d => d = k.resolve ctx) := by
  intro st hv
  simp only [getMethod, withPtrEq, decide_eq_true_eq]
  split
  · rename_i k' d hd he
    split
    · subst k'; exact ⟨hv,hd⟩
    · exact ⟨hv,rfl⟩
  · exact ⟨hv,rfl⟩

omit [Labels] in
theorem method_result {σ : Nat → Spec.Term} {f x : Expr} {k : Method} {u v : Spec.Term}
    {name : Name} {w : Spec.Value} (hs : ∀ i, Closed (σ i)) (hk : method? f x = some k)
    (a : Closed u) (b : Closed v)
    (hrun : Derive.run ctx.env ctx.maxBytes [] k.pattern = some (.binary name))
    (hw : Gives (call ctx (.const name 0) [u,v]) w) :
    Gives (call ctx (.app (Spec.read f 0 σ) (Spec.read x 0 σ)) [u,v]) w := by
  unfold method? at hk
  split at hk <;> try contradiction
  rename_i fn _ _ _ l m n parent _ ty inst
  split at hk <;> try contradiction
  cases hk
  let τ := slots (Spec.read l 0 σ) (Spec.read m 0 σ) (Spec.read n 0 σ) .stuck u v
  have hc : ∀ j, Closed (τ j) := slots_closed (read_closed _ _ hs) (read_closed _ _ hs)
    (read_closed _ _ hs) (by intro _ _; rfl) a b (by intro _ _; rfl)
  have he : Gives (job ctx τ (.binary name)) w := by
    obtain ⟨j,hj⟩ := hw
    exact ⟨j, fun i hi => hj (i+1) (by omega)⟩
  have hi := run_ok hc (by intro t ht; cases ht) hrun he
  exact hi.unapp.unapp

theorem method_ok {σ : Nat → Spec.Term} {f x : Expr} {k : Method}
    (hg : Correct go) (ha : Many ctx arg ts) (hs : ∀ i, Closed (σ i))
    (hk : method? f x = some k) :
    Ens (step go (.method k) xs arg)
      (Returns ctx (call ctx (.app (Spec.read f 0 σ) (Spec.read x 0 σ)) ts)) := by
  simp only [step]
  split <;> try exact .bad
  cases ha; rename_i u _ a h; cases h; rename_i v _ b h; cases h
  apply (getMethod_ok ctx k).bind
  intro d hd
  rw [hd, Method.resolve]
  split <;> try exact .bad
  rename_i name d' hh
  split at hh <;> try contradiction
  rename_i hrun; cases hh
  apply (generate_ok (s := name) (k := 0) hg (.cons a (.cons b .nil))).lift
  intro w hw
  exact method_result hs hk a.closed b.closed hrun hw

theorem Correct.step (hg : Correct go) : Correct (Graph.step go) := by
  intro e xs arg σ ts hs hb ha
  induction e generalizing xs arg σ ts <;> simp only [compile, Spec.read] at hb ⊢
  case bvar i =>
    simp only [Graph.step,Nat.not_lt_zero, ↓reduceIte,Nat.sub_zero,getVar_eq]
    cases he : xs[i]? with
    | none => exact hg.applyCell (.dead (hs i)) ha
    | some a => exact hg.applyCell (hb i a (Live.var _) he) ha
  case app f x _ _ =>
    cases hk : method? f x <;> simp only [hk] at hb ⊢
    case some => exact method_ok hg ha hs hk
    cases he : erase f x <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    case true =>
      change Bound ctx ((compile f).free ||| C.fail.free) xs σ at hb
      apply (hg hs hb.left (.cons (.dead (read_closed x _ hs)) ha)).lift
      exact fun _ h => .step h
    change Bound ctx ((compile f).free ||| (compile x).free) xs σ at hb
    apply (hg hs hb.left (.cons (delay_ok hs hb.right) ha)).lift
    exact fun _ h => .step h
  case lam _ _ b _ _ _ =>
    change Bound ctx (shift (compile b).free) xs σ at hb
    cases ha with
    | nil => exact .bad
    | cons h ht =>
      apply (hg (push_ok hs h.closed) (hb.cons h) ht).lift
      intro w hw
      apply Gives.step
      simp only [Spec.step, read_push b σ hs]
      exact hw
  case letE _ _ x b _ _ _ _ =>
    change Bound ctx ((compile x).free ||| shift (compile b).free) xs σ at hb
    have hx := delay_ok hs hb.left
    apply (hg (push_ok hs hx.closed) (hb.right.cons hx) ha).lift
    intro w hw
    apply Gives.step
    simp only [Spec.step, read_push b σ hs]
    exact hw
  case proj s i x _ =>
    simp only [Graph.step]
    apply (hg.force (delay_ok (e := x) hs hb)).bind
    intro v hv
    cases v <;> try exact .bad
    obtain ⟨a,ha',k,hk⟩ := hv (by intro eq; cases eq)
    cases ha'; rename_i fs
    dsimp only
    split <;> try exact .bad
    rename_i c hc
    split <;> try exact .bad
    rename_i hi
    split <;> try exact .bad
    rename_i hf
    obtain ⟨t,ht,hr⟩ := fs.get hf
    apply (hg.applyCell hr ha).lift
    intro w hw
    obtain ⟨l,hl⟩ := hw
    apply Gives.step
    refine ⟨max l k,fun n hn => ?_⟩
    simp only [call] at hk hl
    simp at hi
    simp [Spec.step, hk n (by omega), Spec.project, hc, hi, ht, guard, hl n (by omega), bind, Option.bind]
  case const s u =>
    apply (getDef_ok ctx s u.length).bind
    intro d hd
    subst d
    exact generate_ok hg ha
  case lit l =>
    cases l <;> cases ha <;> try exact .bad
    exact .pure (fun _ => ⟨_, .num, .step ⟨0,fun _ _ => rfl⟩⟩)
  case mdata _ _ ih => exact ih hs hb ha
  all_goals exact .bad

end

open Machine Soundness
variable {r : LBool}

section
variable [labels : Labels]
variable {ctx : Context} {v : V} {w : Spec.Value}

section
open Derive
variable {go : Eval ctx} {σ : Nat → Spec.Term} {xs arg : Args} {e : Expr} {ts : List Spec.Term}
  {a b : C} {h m : UInt64} {t u : Spec.Term}

theorem Correct.operand (hg : Correct go) (hs : ∀ i, Closed (σ i))
    (hb : Bound ctx (compile e).free xs σ) :
    Ens (Graph.operand go (compile e) xs) (Returns ctx (call ctx (Spec.read e 0 σ) [])) := by
  have a := (hg (e := e) hs hb .nil).bind (f := Graph.readInt go) (fun _ hv => hg.readInt hv)
  have b := hg.asInt (delay_ok hs hb)
  simp only [Graph.operand]
  split
  · split
    · exact a
    · exact b
  · exact a
  · exact b

theorem Correct.app_inv (hg : Correct go) (hs : ∀ i, Closed (σ i))
    (hb : Bound ctx (compile e).free xs σ) (he : compile e = .app a b h m) :
    ∃ f t, Spec.read e 0 σ = .app (Spec.read f 0 σ) t ∧ compile f = a ∧
      Bound ctx (compile f).free xs σ ∧ Rep ctx (delay b xs) t ∧
      Ens (Graph.operand go b xs) (Returns ctx (call ctx t [])) := by
  induction e with
  | mdata _ _ ih => exact ih hb he
  | lit l => cases l <;> cases he
  | app f x =>
    simp only [compile] at he hb
    split at he <;> try contradiction
    rename_i hk
    simp only [hk] at hb
    cases he
    refine ⟨f,_,rfl,rfl,hb.left,?_⟩
    split
    · exact ⟨.dead (read_closed _ _ hs),.bad⟩
    · rename_i hn
      simp only [hn] at hb
      exact ⟨delay_ok hs hb.right,hg.operand hs hb.right⟩
  | _ => cases he

omit [Labels] in
theorem generate_arith {s : Name} {cs : Fuse.Cases} (he : generate ctx s 0 = .arith cs) :
    cs = Fuse.deriveCases ctx s := by
  unfold generate at he
  repeat' first | contradiction | split at he
  cases he
  rfl

theorem eager_ok {x y : C} {k : Method} {h' m' : UInt64} (hg : Correct go)
    (hs : ∀ i, Closed (σ i)) (hb : Bound ctx (compile e).free xs σ) (ha : Many ctx arg ts)
    (he : compile e = .app (.app (.method k) x h' m') y h m) :
    Ens (eager go k x y xs arg) (Returns ctx (call ctx (Spec.read e 0 σ) ts)) := by
  cases ha <;> try exact .bad
  obtain ⟨f,v,he,hf,hb,hy,oy⟩ := hg.app_inv hs hb he
  obtain ⟨g,u,he',hh,_,hx,ox⟩ := hg.app_inv hs hb hf
  rw [he,he']
  simp only [eager,List.isEmpty,ite_true]
  apply (getMethod_ok ctx k).bind
  intro d hd
  rw [hd, Method.resolve]
  split <;> try exact .bad
  rename_i name c hc
  split at hc <;> try contradiction
  rename_i hr; cases hc
  split
  · rename_i cs he
    have hc := generate_arith he
    subst cs
    apply ox.bind
    intro l hl
    cases l <;> try exact .bad
    obtain ⟨_,h,ha⟩ := hl (by intro eq; cases eq)
    cases h; rename_i h₁ ha'
    apply oy.bind
    intro r hr'
    cases r <;> try exact .bad
    obtain ⟨_,h,hb⟩ := hr' (by intro eq; cases eq)
    cases h; rename_i h₂ hb'
    apply (Ens.pure (Fuse.arith_ok (s := name) hx.closed hy.closed h₁ h₂ ha hb ha' hb')).lift
    intro w hw
    apply Gives.step
    apply Gives.step
    clear he he' hf
    induction g with
    | mdata _ _ ih => exact ih hh (by assumption)
    | lit l => cases l <;> cases hh
    | app f x =>
      simp only [compile] at hh
      split at hh <;> try contradiction
      rename_i hk; cases hh
      exact method_result hs hk hx.closed hy.closed hr hw
    | _ => cases hh
  · rw [← hh]
    apply (hg hs (by intro _ _ _ h; simp at h) (.cons hx (.cons hy .nil))).lift
    exact fun _ h => .step (.step h)

end

theorem poll_ok {ctx : Context} {k : M ctx V} {s : S ctx} (n : Nat) {j : Job}
    (hv : Valid s) (h : Ens k (Returns ctx j)) :
    Valid (poll n s k).2 ∧ Returns ctx j (poll n s k).1 := by
  unfold poll
  split
  · split
    · exact h _ hv
    · exact ⟨hv,fun hn => False.elim (hn rfl)⟩
  · exact h _ hv

theorem correct (ctx : Context) (n : Nat) : Correct (eval ctx n) := by
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _
    exact .bad
  | succ n ih =>
    intro e xs arg σ ts hs hb ha st hv
    have he := ih.step (e := e) hs hb ha
    generalize h : compile e = c at he ⊢
    simp only [eval]
    split
    · exact eager_ok ih hs hb ha h _ hv
    · exact he _ hv
    · exact he _ hv
    · cases arg <;> exact he _ hv
    · split
      · exact ⟨hv,fun h => False.elim (h rfl)⟩
      · split
        · exact poll_ok _ hv he
        · exact he _ hv

theorem observe_ok (h : Val ctx v w) : Spec.observe (some w) = observe v := by
  cases h with
  | int => simp [Spec.observe,observe]
  | num | quot => rfl
  | ctor ht =>
    cases ht
    · simp only [Spec.observe,observe]
      split <;> simp_all
    · simp [Spec.observe,observe]

end

namespace Grid
section
variable {ρ : Point} {a b d : Data} {x y z : Int} {n i j k : Nat} {xs ys : Array Data}
  {op : Int → Int → Int}

theorem Reads.unmap {f : Data → Data} (h : Reads ρ (.node i (xs.map f)) z) :
    ∃ c, xs[ρ i % xs.size]? = some c ∧ Reads ρ (f c) z := by
  cases h with
  | node h r =>
    simp only [Array.size_map,Array.getElem?_map,Option.map_eq_some_iff] at h
    obtain ⟨_,h,rfl⟩ := h
    exact ⟨_,h,r⟩

theorem Reads.unzip {f : Data → Data → Data} (he : xs.size = ys.size)
    (h : Reads ρ (.node i (xs.zipWith f ys)) z) :
    ∃ c d, xs[ρ i % xs.size]? = some c ∧ ys[ρ i % ys.size]? = some d ∧ Reads ρ (f c d) z := by
  cases h with
  | node h r =>
    simp only [Array.size_zipWith,he,Nat.min_self,Array.getElem?_zipWith_eq_some] at h
    obtain ⟨_,_,h,h',rfl⟩ := h
    exact ⟨_,_,by rw [he]; exact h,h',r⟩

def Inputs (ρ : Point) (op : Int → Int → Int) (a b : Data) (z : Int) :=
  ∃ x y, Reads ρ a x ∧ Reads ρ b y ∧ small x ∧ small y ∧ op x y = z

theorem combine_ok (h : Reads ρ (combine op n a b) z) : Inputs ρ op a b z := by
  induction n generalizing a b with
  | zero => rw [combine] at h; cases h
  | succ n ih =>
    have left {i b} {xs : Array Data} (r : Reads ρ (.node i (xs.map fun x => combine op n x b)) z) :
        Inputs ρ op (.node i xs) b z := by
      obtain ⟨c,hc,hr⟩ := r.unmap
      obtain ⟨x,y,hx,hy,hs⟩ := ih hr
      exact ⟨x,y,.node hc hx,hy,hs⟩
    have right {j a} {ys : Array Data} (r : Reads ρ (.node j (ys.map fun y => combine op n a y)) z) :
        Inputs ρ op a (.node j ys) z := by
      obtain ⟨c,hc,hr⟩ := r.unmap
      obtain ⟨x,y,hx,hy,hs⟩ := ih hr
      exact ⟨x,y,hx,.node hc hy,hs⟩
    cases a <;> cases b <;> simp only [combine] at h <;> try (cases h; done)
    all_goals first | exact left h | exact right h | skip
    case val.val =>
      split at h <;> try (cases h; done)
      rename_i hg
      cases h
      exact ⟨_,_,.val,.val,(Bool.and_eq_true _ _ |>.mp hg).1,(Bool.and_eq_true _ _ |>.mp hg).2,rfl⟩
    case node.node =>
      split at h
      · rename_i he
        cases beq_iff_eq.mp he
        split at h <;> try contradiction
        · rename_i eq
          obtain ⟨a,b,ha,hb,hc⟩ := h.unzip (beq_iff_eq.mp eq)
          obtain ⟨x,y,hx,hy,hs⟩ := ih hc
          exact ⟨x,y,.node ha hx,.node hb hy,hs⟩
      · split at h
        · exact left h
        · exact right h

def update (ρ : Point) (i k : Nat) : Point := fun j => if i = j then k else ρ j

theorem restrict_ok (h : Reads ρ (restrict i k n a) z) : Reads (update ρ i k) a z := by
  induction n generalizing a with
  | zero => rw [restrict] at h; cases h
  | succ n ih =>
    cases a <;> simp only [restrict] at h
    · cases h
    · cases h; exact .val
    · split at h
      · rename_i he; cases beq_iff_eq.mp he
        split at h <;> try contradiction
        rename_i lt
        exact .node (by simp [update,Array.getElem?_eq_getElem (Nat.mod_lt k lt)]) (ih h)
      · rename_i he
        obtain ⟨_,hc,hr⟩ := h.unmap
        exact .node (by simpa [update,show _ ≠ _ from mt beq_iff_eq.mpr he] using hc) (ih hr)

theorem zero_ok (h : zero n a) : Reads ρ a 0 := by
  induction n generalizing a with
  | zero => cases a <;> contradiction
  | succ n ih =>
    cases a <;> simp only [zero] at h
    · contradiction
    · cases beq_iff_eq.mp h; exact .val
    · rename_i i xs
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_eq_false_iff,
        Array.all_eq_true] at h
      have hi := Nat.mod_lt (ρ i) (Array.size_pos_iff.mpr h.1)
      exact .node (Array.getElem?_eq_getElem hi) (ih (h.2 _ hi))

theorem agrees_ok (h : agrees a b) : ∃ z, Reads ρ a z ∧ Reads ρ b z := by
  obtain ⟨x,y,hx,hy,_,_,he⟩ := combine_ok (ρ := ρ) (zero_ok h)
  change x - y = 0 at he
  cases Int.sub_eq_zero.mp he
  exact ⟨_,hx,hy⟩

end

open Derive Fuse
def sign : Int → Name
  | .ofNat _ => ``Int.ofNat
  | .negSucc _ => ``Int.negSucc

def mag : Int → Nat
  | .ofNat n | .negSucc n => n

variable {l m n : Nat} {x y : Int}

theorem checked_small (h : 8 ≤ l) (hk : n < 9223372036854775808) :
    checked l n = some n := by
  have hn : n < 2^63 := hk
  simp [checked,Spec.numBytes,hn,h]

variable [Labels]
omit [Labels] in
theorem add_ok (h : 8 ≤ l) (hx : small x) (hy : small y) :
    ((addCases.select (sign x) (sign y)).eval l (mag x) (mag y)) = enc (Int.add x y) := by
  cases x <;> cases y <;> simp only [small,decide_eq_true_eq,Int.natAbs] at hx hy
  all_goals
    simp (disch := omega) only [checked_small h, Nat.reduceEqDiff, Nat.add_eq, Nat.sub_eq, addCases,lt,rt,pos,neg,sign,mag,Cases.select,Tree.eval,Leaf.eval,F.evalBinary_eq,F.eval,
      Op.apply,Int.add,Int.subNatNat, ↓reduceIte,beq_iff_eq,Bind.bind,Option.bind,Nat.succ_eq_add_one]

  · rfl
  · rename_i m n; cases n+1-m <;> rfl
  · rename_i m n; cases m+1-n <;> rfl
  · rfl

omit [Labels] in
theorem prod_bound {a b : Nat} (ha : a ≤ 1073741824) (hb : b ≤ 1073741824) :
    a * b < 9223372036854775808 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)

omit [Labels] in
theorem mul_ok (h : 8 ≤ l) (hx : small x) (hy : small y) :
    ((mulCases.select (sign x) (sign y)).eval l (mag x) (mag y)) = enc (Int.mul x y) := by
  cases x <;> cases y <;> simp only [small,decide_eq_true_eq,Int.natAbs] at hx hy
  all_goals
    simp (disch := first | omega | (apply prod_bound <;> omega) | fail) only [checked_small h,
      Nat.reduceEqDiff, Nat.mul_eq, mulCases,lt,rt,pos,neg,sign,mag,Cases.select,Tree.eval,
      Leaf.eval,F.evalBinary_eq,F.eval,Op.apply, Int.mul,Int.negOfNat,↓reduceIte,beq_iff_eq,
      Bind.bind, Option.bind, Nat.succ_eq_add_one]
  · rfl
  · rename_i m n; cases m*(n+1) <;> rfl
  · rename_i m n; cases (m+1)*n <;> rfl
  · rfl

variable {ctx : Context} {σ : Nat → Spec.Term} {a b : Spec.Term}
  {f inst : Expr} {op : Bool} {z : Int} {d : Data} {ρ : Point} {go : Eval ctx}

def Integral (ctx : Context) (j : Job) (z : Int) := Returns ctx j (enc z)

theorem Integral.fields {j : Job} (h : Integral ctx j z) :
    ∃ u, Closed u ∧ Gives j (.ctor (sign z) [u]) ∧ Gives (call ctx u []) (.nat (mag z)) := by
  cases z <;> obtain ⟨_,hv,hg⟩ := h (by simp [enc]) <;> cases hv <;> exact ⟨_,by assumption,hg,by assumption⟩

theorem Integral.lift {j k : Job} (h : Integral ctx j z)
    (hf : ∀ w, Gives j w → Gives k w) : Integral ctx k z := by
  intro hn
  obtain ⟨_,v,g⟩ := h hn
  exact ⟨_,v,hf _ g⟩

def OpOK (ctx : Context) (f inst : Expr) (op : Bool) :=
  ∃ k s, method? f inst = some k ∧ Derive.run ctx.env ctx.maxBytes [] k.pattern = some (.binary s) ∧
    deriveCases ctx s = (if op then addCases else mulCases)

theorem operation_ok : Ens (operation ctx f inst) (fun r => ∀ o, r = some o → OpOK ctx f inst o) := by
  unfold operation
  split <;> try exact .pure (by simp)
  rename_i k hk
  apply (getMethod_ok _ _).bind
  intro d hd
  rw [hd, Method.resolve]
  split <;> try exact .pure (by simp)
  rename_i s' cs hc
  split at hc <;> try contradiction
  rename_i s hr
  simp only [Option.some.injEq,Prod.mk.injEq] at hc
  obtain ⟨rfl,hc⟩ := hc
  have he := generate_arith hc
  split
  · rename_i h
    apply Ens.pure; intro _ heq; cases heq
    exact ⟨_,_,hk,hr,he.symm.trans (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)⟩
  split
  · rename_i h
    apply Ens.pure; intro _ heq; cases heq
    exact ⟨_,_,hk,hr,he.symm.trans (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)⟩
  exact .pure (by simp)

theorem OpOK.eval (ho : OpOK ctx f inst op) (h : 8 ≤ ctx.maxBytes)
    (hs : ∀ i, Closed (σ i)) (ha : Closed a) (hb : Closed b)
    (hx : Integral ctx (call ctx a []) x) (hy : Integral ctx (call ctx b []) y)
    (sx : small x) (sy : small y) :
    Integral ctx (call ctx (.app (.app (.app (Spec.read f 0 σ) (Spec.read inst 0 σ)) a) b) [])
      ((if op then Int.add else Int.mul) x y) := by
  obtain ⟨k,s,hk,hr,he⟩ := ho
  obtain ⟨_,hu,h₁,h₃⟩ := hx.fields
  obtain ⟨_,hv,h₂,h₄⟩ := hy.fields
  have hw := Fuse.arith_ok (s := s) ha hb hu hv h₁ h₂ h₃ h₄
  have hw' : Integral ctx (call ctx (.const s 0) [a,b]) ((if op then Int.add else Int.mul) x y) := by
    rw [he] at hw
    cases op
    · simp only [Bool.false_eq_true,↓reduceIte,mul_ok h sx sy] at hw
      exact hw
    · simp only [↓reduceIte,add_ok h sx sy] at hw
      exact hw
  exact hw'.lift fun _ h => .step (.step (method_result hs hk ha hb hr h))

variable {xs ys : Scope} {e : Expr} {cs : Args} {i j : Nat}

def Real (ctx : Context) (xs : Scope) :=
  ∀ a ∈ xs, ∀ c ∈ a.cells, ∃ t, Rep ctx c t

def Below (i : Nat) (xs : Scope) := ∀ a ∈ xs, a.id < i

theorem buildRows_ok {f : Cell → M ctx Data} {p : Cell → Data → Prop}
    (hf : ∀ c ∈ cs, Ens (f c) (p c)) :
    Ens (buildRows f cs) fun ds => ds.length = cs.length ∧
      ∀ (i : Nat) d, ds[i]? = some d → ∃ c, cs[i]? = some c ∧ p c d := by
  induction cs with
  | nil => exact .pure (by simp)
  | cons c cs ih =>
    rw [buildRows]
    apply (hf c (by simp)).bind
    intro d hd
    apply (ih (fun _ h => hf _ (by simp [h]))).bind
    intro ds hs
    apply Ens.pure
    refine ⟨by simp [hs.1],?_⟩
    rintro (_|i) _ he
    · simp at he; subst_vars; exact ⟨_,rfl,hd⟩
    · exact hs.2 i _ he

def Cells (ctx : Context) (cs : Args) (σ : Nat → Spec.Term) :=
  ∀ j c, cs[j]? = some c → Rep ctx c (σ j)

theorem Cells.set {c : Cell} {t : Spec.Term} (h : Cells ctx cs σ) (hr : Rep ctx c t) :
    Cells ctx (cs.set j c) (fun i => if i = j then t else σ i) := by
  intro i x hx
  simp only [List.getElem?_set] at hx
  split at hx
  · subst_vars; simp at hx; rw [← hx.2]; simpa using hr
  · rename_i hne; simpa [Ne.symm hne] using h i _ hx

variable {runLeaf : Args → M ctx Data} {P : (Nat → Spec.Term) → Int → Prop}

def Tabulated (ctx : Context) (runLeaf : Args → M ctx Data) (P : (Nat → Spec.Term) → Int → Prop) :=
  ∀ cs σ, (∀ i, Closed (σ i)) → Cells ctx cs σ →
    Ens (runLeaf cs) fun d => ∀ ρ z, Reads ρ d z → P σ z

theorem rows_ok (hf : Tabulated ctx runLeaf P) (hw : Real ctx xs) (js : List Nat)
    (hs : ∀ i, Closed (σ i)) (hc : Cells ctx cs σ) :
    Ens (tabulate xs runLeaf js cs) fun d =>
      ∀ ρ z σ, (∀ i, Closed (σ i)) → Cells ctx cs σ → Axes ctx ρ xs σ → Reads ρ d z → P σ z := by
  induction js generalizing cs σ with
  | nil =>
    exact fun st hv => ⟨(hf cs σ hs hc st hv).1,fun ρ z τ ht htc _ => (hf cs τ ht htc st hv).2 ρ z⟩
  | cons j js ih =>
    rw [tabulate]
    split <;> try exact .pure (by intro _ _ _ _ _ _ r; cases r)
    rename_i a ha
    apply (buildRows_ok (p := fun c d => ∀ ρ z σ, (∀ i, Closed (σ i)) →
      Cells ctx (cs.set j c) σ → Axes ctx ρ xs σ → Reads ρ d z →
      P σ z) (fun c hm => ?_)).bind
    · intro ds hd
      apply Ens.pure
      intro ρ z τ ht htc ax r
      cases r with
      | node hr r =>
        simp only [List.size_toArray,List.getElem?_toArray,hd.1,Array.length_toList] at hr
        obtain ⟨c,hc',h⟩ := hd.2 _ _ hr
        simp only [Array.getElem?_toList] at hc'
        have hv := ax j _ ha c hc'
        apply h _ _ τ ht _ ax r
        have hh := htc.set (j := j) hv
        rwa [show (fun i => if i = j then τ j else τ i) = τ by funext i; split <;> simp_all only] at hh
    · obtain ⟨t,hr⟩ := hw _ (List.mem_of_getElem? ha) _ (by simpa using hm)
      exact ih (fun i => by split; exact hr.closed; exact hs i) (hc.set hr)

theorem tabulate_ok (hf : Tabulated ctx runLeaf P) (hw : Real ctx xs) (js : List Nat) :
    Ens (tabulate xs runLeaf js (List.replicate xs.length .dead)) fun d =>
      ∀ ρ z σ, (∀ i, Closed (σ i)) → Axes ctx ρ xs σ → Reads ρ d z → P σ z := by
  have hc : ∀ σ, (∀ i, Closed (σ i)) → Cells ctx (List.replicate xs.length .dead) σ := by
    intro σ hs j c hc
    simp [List.getElem?_replicate] at hc
    rw [← hc.2]; exact .dead (hs j)
  have hs : ∀ _ : Nat, Closed .stuck := by intro _ _ _; rfl
  exact (rows_ok hf hw _ hs (hc _ hs)).mono fun _ h ρ z σ hs ax => h ρ z σ hs (hc _ hs) ax

theorem leaf_ok (hg : Correct go) (hw : Real ctx xs) :
    Ens (leaf go xs e) (Body ctx xs e) := by
  apply tabulate_ok (P := fun σ z => Integral ctx (call ctx (Spec.read e 0 σ) []) z) _ hw
  intro cs σ hs hc
  unfold integer
  apply (hg.asInt (delay_ok hs (fun i a _ => hc i a))).bind
  intro v hv
  split
  case h_2 => exact .pure (by intro _ _ hr; cases hr)
  split
  · rename_i h; rw [beq_iff_eq] at h; subst_vars
    apply Ens.pure; intro _ _ r; cases r; exact hv
  split
  · rename_i h; rw [beq_iff_eq] at h; subst_vars
    apply Ens.pure; intro _ _ r; cases r; exact hv
  exact .pure (by intro _ _ hr; cases hr)

def RealCells (ctx : Context) (cs : Args) := ∀ c ∈ cs, ∃ t, Rep ctx c t

def Summable (ctx : Context) (f : Spec.Term) (cs : Args) (job : Job) : Prop :=
  ∀ i j ρ d z, (∀ (k : Nat) c, cs[k]? = some c → ∀ t, Rep ctx c t → ∀ y, Reads (update ρ i (j+k)) d y →
    Integral ctx (call ctx (.app f t) []) y) → Reads ρ (sum i d j cs.length) z → Integral ctx job z

theorem terms_ok (h : 8 ≤ ctx.maxBytes) : Ens (terms ctx e) (fun r => ∀ cs, r = some cs →
    cs ≠ [] ∧ RealCells ctx cs ∧ ∀ σ, (∀ i, Closed (σ i)) →
      Summable ctx (σ 0) cs (call ctx (Spec.read e 0 σ) [])) := by
  have hd (x : Expr) (σ : Nat → Spec.Term) (hs : ∀ i, Closed (σ i)) :
      Rep ctx (delay (compile x) []) (Spec.read x 0 σ) := delay_ok hs (by simp [Bound])
  have hr (x : Expr) : ∃ t, Rep ctx (delay (compile x) []) t :=
    ⟨_,hd x (fun _ => .stuck) (by intro _ _ _; rfl)⟩
  fun_induction terms
  case case1 f inst lhs x ih =>
    apply operation_ok.bind
    intro o ho
    split
    case h_2 => exact .pure (by simp)
    apply ih.bind
    intro r hc
    split
    case h_2 => exact .pure (by simp)
    rename_i cs
    obtain ⟨hne,hreal,ht⟩ := hc cs rfl
    apply Ens.pure; intro _ eq; cases eq
    refine ⟨by simp,?_,?_⟩
    · intro c hm; rcases List.mem_cons.mp hm with rfl|hm
      · exact hr _
      · exact hreal _ hm
    intro σ hs i j ρ d z hb hz
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show cs.length ≠ 0 by simpa using hne)
    rw [List.length_cons,hl,sum] at hz
    obtain ⟨u,v,hu,hv,su,sv,rfl⟩ := combine_ok hz
    change cs.length = l+1 at hl
    rw [← hl] at hu
    have hu' := ht σ hs i (j+1) ρ d u (fun k c hk t ht y hy =>
      hb (k+1) c hk t ht y (by rwa [show j+(k+1) = j+1+k by omega])) hu
    have hv' := hb 0 _ rfl _ (hd x σ hs) v (restrict_ok hv)
    exact (ho _ rfl).eval h hs (read_closed _ _ hs) (read_closed (.app (.bvar 0) x) _ hs) hu' hv' su sv
  case case2 x =>
    apply Ens.pure; intro _ eq; cases eq
    refine ⟨by simp,by simpa [RealCells] using hr x,?_⟩
    intro σ hs i j ρ d z hb hz
    rw [List.length_cons,List.length_nil,sum] at hz
    exact hb 0 _ rfl _ (hd x σ hs) z (restrict_ok hz)
  case case3 => exact .pure (by simp)

variable {s : Name} {v : DefinitionVal} {ts : List Spec.Term} {t : Spec.Term}

def Unfolds (ctx : Context) (s : Name) (v : DefinitionVal) :=
  ctx.env.find? s = some (.defnInfo v) ∧ v.safety == .safe ∧
  v.levelParams.isEmpty ∧ (Spec.primitive? ctx.env ctx.maxBytes s 0).isNone

theorem Unfolds.eval (h : Unfolds ctx s v)
    (hi : Integral ctx (call ctx (Spec.term v.value) ts) z) :
    Integral ctx (call ctx (.const s 0) ts) z := by
  obtain ⟨he,hs,hl,hp⟩ := h
  have hnil := List.isEmpty_iff.mp hl
  have hn := Option.isNone_iff_eq_none.mp hp
  apply hi.lift
  intro w hw
  apply Gives.step
  obtain ⟨k,hk⟩ := hw
  refine ⟨k,fun i hi => ?_⟩
  simp [Spec.step,Spec.constant,hn,he,ConstantInfo.levelParams,ConstantInfo.toConstantVal,hnil,hs,guard,bind,Option.bind]
  exact hk _ hi

theorem beta (hs : ∀ i, Closed (σ i)) (hi : Integral ctx (call ctx (Spec.read e 0 (push σ t)) ts) z) :
    Integral ctx (call ctx (.lam (Spec.read e 1 σ)) (t::ts)) z := by
  apply hi.lift; intro w hw; apply Gives.step
  simp only [Spec.step,read_push e σ hs]
  exact hw

theorem summands_ok (h : 8 ≤ ctx.maxBytes) : Ens (summands ctx s) (fun r => ∀ cs, r = some cs →
    RealCells ctx cs ∧ ∀ t, Closed t → Summable ctx t cs (call ctx (.const s 0) [t])) := by
  unfold summands
  split
  case h_2 => exact .pure (by simp)
  rename_i v hv
  split
  · exact .pure (by simp)
  rename_i hh
  simp only [Bool.not_eq_true] at hh
  rw [Bool.not_eq_false'] at hh
  simp only [Bool.and_eq_true] at hh
  have hd : Unfolds ctx s v := ⟨hv,hh.1.1.1.1,hh.1.1.1.2,hh.1.1.2⟩
  split
  case h_2 => exact .pure (by simp)
  rename_i b _ he
  apply (terms_ok h).mono
  intro r hr cs heq
  obtain ⟨_,hc,hm⟩ := hr _ heq
  refine ⟨hc,?_⟩
  intro t ht i j ρ d z hb hz
  have hs : ∀ _ : Nat, Closed .stuck := by intro _ _ _; rfl
  apply hd.eval
  rw [he,Spec.term,Spec.read]
  exact beta hs (hm _ (push_ok hs ht) i j ρ d z hb hz)

theorem Axes.pushAt {k : Nat} {c : Cell} (ax : Axes ctx ρ xs σ) (hx : Below i xs)
    (hc : cs[k]? = some c) (hr : Rep ctx c t) :
    Axes ctx (update ρ i k) (⟨i,cs.toArray⟩::xs) (push σ t) := by
  intro j a ha x he
  cases j with
  | zero =>
    simp at ha; subst a
    have hk := List.getElem?_eq_some_iff.mp hc
    simp [update,Nat.mod_eq_of_lt hk.1,hc] at he
    subst x; exact hr
  | succ j =>
    simp only [List.getElem?_cons_succ] at ha
    have hlt := hx a (List.mem_of_getElem? ha)
    simp only [update,show i ≠ a.id by omega,↓reduceIte] at he
    exact ax _ a ha x he

theorem sum_ok {u : Name} {ty : Expr} {bi : BinderInfo}
    (hx : Below i xs) (hd : Body ctx (⟨i,cs.toArray⟩::xs) e d)
    (hm : ∀ t, Closed t → Summable ctx t cs (call ctx (.const s 0) [t])) :
    Body ctx xs (.app (.const s []) (.lam u ty e bi)) (sum i d 0 cs.length) := by
  intro ρ z σ hs ax hz
  apply Integral.lift _ (fun _ hw => .step hw)
  apply hm _ (read_closed (.lam u ty e bi) _ hs) i 0 ρ d z _ hz
  intro k c hc t hr y hy
  rw [Nat.zero_add] at hy
  have hb := hd _ y _ (push_ok hs hr.closed) (ax.pushAt hx hc hr) hy
  exact (beta hs hb).lift (fun _ hw => .step hw)

theorem Axes.transfer (ax : Axes ctx ρ xs σ) (he : compatibleScope xs ys) :
    Axes ctx ρ ys σ := by
  intro j
  induction j generalizing xs ys σ with
  | zero =>
    cases xs <;> cases ys <;> simp only [compatibleScope,Bool.and_eq_true] at he <;> try contradiction
    · simp
    rename_i a xs b ys
    intro u hu c hc
    simp at hu; subst u
    simp only [compatible,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at he
    rw [← he.1.1.1,← he.1.1.2] at hc
    have hlt : ρ a.id % a.cells.size < a.cells.size := by
      rw [he.1.1.2] at hc ⊢
      exact (Array.getElem?_eq_some_iff.mp hc).1
    have hr := he.1.2 _ hlt
    rw [hc,Array.getElem?_eq_getElem hlt] at hr
    exact (ax 0 _ rfl _ (Array.getElem?_eq_getElem hlt)).transfer hr
  | succ j ih =>
    cases xs <;> cases ys <;> simp only [compatibleScope,Bool.and_eq_true] at he <;> try contradiction
    · simp
    exact ih (σ := fun i => σ (i+1)) (fun k => ax (k+1)) he.2

theorem memo_ok {m : M ctx Data} (he : ctx.env.find? s = some (.defnInfo v))
    (hm : Ens m (Body ctx xs v.value.getLambdaBody)) :
    Ens (memo s xs m) (Body ctx xs v.value.getLambdaBody) := by
  intro st hv
  obtain ⟨hv',hh⟩ := hm _ hv
  have miss (i : Nat) := hv'.insert i (a := .grid s xs (m st).1) (by
    intro v' he'; rw [he] at he'; cases he'; exact hh)
  simp only [memo]
  split
  · rename_i s' ys d hd
    split
    · rename_i hc
      simp only [Bool.and_eq_true,beq_iff_eq] at hc
      subst_vars
      have h := hv _ _ hd
      refine ⟨hv,?_⟩
      intro ρ z σ hs ax hz
      exact h v (by rwa [← hc.1]) ρ z σ hs (ax.transfer hc.2) hz
    · exact ⟨miss _,hh⟩
  · exact ⟨miss _,hh⟩

inductive Aligned (ctx : Context) (ρ : Point) : Scope → List Spec.Term → Prop where
  | nil : Aligned ctx ρ [] []
  | cons {t : Spec.Term} {a : Axis} {xs : Scope} {ts : List Spec.Term} : Closed t →
      (∀ c, a.cells[ρ a.id % a.cells.size]? = some c → Rep ctx c t) →
      Aligned ctx ρ xs ts → Aligned ctx ρ (a::xs) (t::ts)

theorem apply_ok (hs : ∀ i, Closed (σ i)) (hx : Axes ctx ρ xs σ)
    (hy : Aligned ctx ρ ys ts) (hn : e.getNumHeadLambdas = ys.length)
    (hd : Body ctx (ys.reverse ++ xs) e.getLambdaBody d) (hr : Reads ρ d z) :
    Integral ctx (call ctx (Spec.read e 0 σ) ts) z := by
  induction e generalizing σ xs ys ts with
  | lam _ _ b _ _ ih =>
    cases hy with
    | nil => simp [Expr.getNumHeadLambdas] at hn
    | @cons t a ys ts ht ha h =>
      simp only [Expr.getNumHeadLambdas,List.length_cons,Nat.succ.injEq] at hn
      simp only [Expr.getLambdaBody,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at hd
      exact beta hs (ih (push_ok hs ht) (by
        intro j; cases j with
        | zero => intro a' h'; simp at h'; subst a'; exact ha
        | succ j => exact hx j) h hn hd)
  | mdata _ _ ih => exact ih hs hx hy hn hd
  | _ =>
    simp only [Expr.getNumHeadLambdas,eq_comm (a := 0),List.length_eq_zero_iff] at hn
    subst ys; cases hy
    simp only [List.reverse_nil,List.nil_append,Expr.getLambdaBody] at hd
    exact hd ρ z σ hs hx hr

omit [Labels] in
theorem spine_subset {args : Scope} (h : spine? xs e args = some (s,ys)) (ha : args ⊆ xs) :
    ys ⊆ xs := by
  fun_induction spine? xs e args
  case case1 f i args ih =>
    cases he : xs[i]? <;> simp [he] at h
    exact ih _ h (by intro a hm; rcases List.mem_cons.mp hm with rfl|hm; exact List.mem_of_getElem? he; exact ha hm)
  case case2 => cases h; intro a hm; exact ha (by simpa using hm)
  case case3 => contradiction

theorem spine_eval {args : Scope} (h : spine? xs e args = some (s,ys))
    (hs : ∀ i, Closed (σ i)) (hx : Axes ctx ρ xs σ) (ha : Aligned ctx ρ args ts)
    (hi : ∀ ts, Aligned ctx ρ ys.reverse ts → Integral ctx (call ctx (.const s 0) ts) z) :
    Integral ctx (call ctx (Spec.read e 0 σ) ts) z := by
  fun_induction spine? xs e args generalizing ts
  case case1 f i args ih =>
    cases he : xs[i]? <;> simp [he] at h
    exact (ih _ h (.cons (hs i) (hx i _ he) ha)).lift fun _ hw => .step hw
  case case2 =>
    cases h
    exact hi _ (by simpa)
  case case3 => contradiction

theorem unfold_ok (h : unfold? ctx xs e = some (s,f,ys)) :
    ys ⊆ xs ∧ ∃ v, ctx.env.find? s = some (.defnInfo v) ∧ f = v.value.getLambdaBody ∧
      ∀ d, Body ctx ys f d → Body ctx xs e d := by
  unfold unfold? at h
  cases ho : spine? xs e [] with
  | none => simp [ho] at h
  | some p =>
    obtain ⟨s',zs⟩ := p
    simp only [ho,bind,Option.bind] at h
    cases hv : ctx.env.find? s' with
    | none => simp [hv] at h
    | some info =>
      cases info <;> simp only [hv] at h <;> try contradiction
      rename_i v
      simp only [guard,pure] at h
      repeat' first | split at h | contradiction
      rename_i _ hh _ _ _ hn _ _ _ _
      split at hh <;> try contradiction
      split at hn <;> try contradiction
      rename_i hh hn
      cases h
      simp only [Bool.and_eq_true,beq_iff_eq] at hn
      simp only [Bool.and_eq_true] at hh
      have hu : Unfolds ctx s v := ⟨hv,hh.1.1,hh.1.2,hh.2⟩
      refine ⟨spine_subset ho (by intro a hm; cases hm),v,hv,rfl,?_⟩
      intro d hd ρ z σ hs hx hr
      apply spine_eval ho hs hx .nil
      intro ts ha
      apply hu.eval
      exact apply_ok (xs := []) (by intro _ _ _; rfl) (by simp [Axes]) ha
        (by simpa using hn.2) (by simpa using hd) hr

theorem expand_ok {f : Scope → Expr → M ctx Data} (hg : Correct go) (hw : Real ctx xs)
    (hx : Below i xs) (hf : ∀ ys e, Real ctx ys → Below i ys → Ens (f ys e) (Body ctx ys e)) :
    Ens (expand go xs e f) (Body ctx xs e) := by
  unfold expand
  split
  · rename_i s b ys he
    obtain ⟨hy,v,hv,rfl,ht⟩ := unfold_ok he
    exact (memo_ok hv (hf _ _ (fun a ha => hw _ (hy ha)) (fun a ha => hx _ (hy ha)))).mono ht
  · exact leaf_ok hg hw

omit [Labels] in
theorem Below.cons (hx : Below i xs) : Below (i+1) (⟨i,cs.toArray⟩ :: xs) := by
  intro a ha; rcases List.mem_cons.mp ha with rfl|ha
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (hx _ ha)

theorem Real.cons (hx : Real ctx xs) (hc : RealCells ctx cs) : Real ctx (⟨i,cs.toArray⟩ :: xs) := by
  intro a ha; rcases List.mem_cons.mp ha with rfl|ha
  · intro c hm; exact hc _ (by simpa using hm)
  · exact hx _ ha

theorem Body.binary {a b : Expr} {l r : Data} (h : 8 ≤ ctx.maxBytes)
    (ho : OpOK ctx f inst op) (hl : Body ctx xs a l) (hr : Body ctx xs b r) :
    Body ctx xs (.app (.app (.app f inst) a) b)
      (combine (if op then Int.add else Int.mul) 16 l r) := by
  intro ρ z σ hs ax hz
  obtain ⟨x,y,hx,hy,sx,sy,rfl⟩ := combine_ok hz
  exact ho.eval h hs (read_closed _ _ hs) (read_closed _ _ hs) (hl _ _ _ hs ax hx) (hr _ _ _ hs ax hy) sx sy

omit [Labels] in
theorem positive_ok (hp : positive n d) (hr : Reads ρ d z) : sign z = ``Int.ofNat := by
  induction n generalizing d with
  | zero => cases d <;> contradiction
  | succ n ih =>
    cases hr with
    | val => cases z <;> simp [positive,sign] at hp ⊢
    | node he hr =>
      simp only [positive,Array.all_eq_true] at hp
      obtain ⟨hl,rfl⟩ := Array.getElem?_eq_some_iff.mp he
      exact ih (hp _ hl) hr

theorem finite (h : ready ctx) (k : Nat) : ∃ t, Rep ctx (.fin k) t := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  let σ : Nat → Spec.Term := fun i => if i = 0 then .lit (.natVal k) else .stuck
  have hs : ∀ i, Closed (σ i) := by intro i; unfold σ; split <;> intro _ _ <;> rfl
  have he : Gives (call ctx (fill σ mkFin) []) (.ctor ``Fin.mk [σ 0,σ 1]) :=
    run_ok hs (by simp [holds]) h.1 ⟨0,fun _ _ => rfl⟩
  exact ⟨_,.fin (by intro _ _; rfl) (hs _) he (hs _) (.step ⟨0,fun _ _ => rfl⟩)⟩

omit [Labels] in
theorem true_ok (h : ready ctx) : Gives (call ctx (.const ``Bool.true 0) []) (.ctor ``Bool.true []) := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact run_ok (σ := fun _ => .stuck) (by intro _ _ _; rfl) (by simp [holds]) h.2 ⟨0,fun _ _ => rfl⟩

variable {p : Expr} {q : Pattern} {u : Spec.Term}

def IsIndex (ctx : Context) (t : Spec.Term) (x : Int) := ∃ i, Index ctx t i ∧ x = .ofNat i

def Keep (ctx : Context) (f t : Spec.Term) (x : Int) :=
  (Gives (call ctx f [t]) (.ctor ``Bool.false []) ∧ x = -1) ∨
  (Gives (call ctx f [t]) (.ctor ``Bool.true []) ∧ IsIndex ctx t x)

theorem readFin_ok {a : Cell} (hg : Correct go) (ha : Rep ctx a t) :
    Ens (readFin go a) fun d => ∀ ρ z, Reads ρ d z → IsIndex ctx t z := by
  unfold readFin
  apply (hg.force ha).bind
  intro _ hv
  split
  case h_2 => exact .pure (by intro _ _ hr; cases hr)
  obtain ⟨_,h,hgives⟩ := hv (by simp)
  cases h; rename_i h; cases h; rename_i hx h; cases h; rename_i hp h; cases h
  apply (hg.force hx).bind
  intro _ hw
  split
  case h_2 => exact .pure (by intro _ _ hr; cases hr)
  obtain ⟨_,h,hn⟩ := hw (by simp)
  cases h
  apply Ens.pure; intro _ _ hr; cases hr
  exact ⟨_,⟨_,_,ha.closed,hx.closed,hp.closed,hgives,hn⟩,rfl⟩

theorem readIndex_ok (hg : Correct go) :
    Tabulated ctx (readIndex go (some (compile p)) (compile e))
      (fun σ => Keep ctx (Spec.read p 0 σ) (Spec.read e 0 σ)) := by
  intro cs σ hs hc
  have ha := delay_ok (e := e) hs (fun i a _ => hc i a)
  have hp := delay_ok (ctx := ctx) (e := p) (xs := []) hs (by simp [Bound])
  simp only [readIndex]
  apply (hg.applyCell hp (.cons ha .nil)).bind
  intro _ hv
  split
  case h_2 => exact .pure (by intro _ _ hr; cases hr)
  obtain ⟨_,h,hgives⟩ := hv (by simp)
  cases h; rename_i h; cases h
  split
  · rename_i h; rw [beq_iff_eq] at h; subst_vars
    apply Ens.pure; intro _ _ r; cases r; exact .inl ⟨hgives,rfl⟩
  split
  · exact .pure (by intro _ _ hr; cases hr)
  rename_i h
  simp at h; subst_vars
  exact (readFin_ok hg ha).mono fun _ hh ρ z hr => .inr ⟨hgives,hh ρ z hr⟩

theorem tabIndex_ok (hg : Correct go) (hw : Real ctx xs) :
    Ens (tabIndex go xs none e) fun d => ∀ ρ z σ, (∀ i, Closed (σ i)) →
      Axes ctx ρ xs σ → Reads ρ d z → IsIndex ctx (Spec.read e 0 σ) z := by
  apply tabulate_ok _ hw
  intro cs σ hs hc
  exact readFin_ok hg (delay_ok hs (fun i a _ => hc i a))

def EmptyList (ctx : Context) :=
  run ctx.env ctx.maxBytes [] (.app (.const ``List.nil 1) (.hole 0)) = some (.ctor ``List.nil [])

def FilterStep (ctx : Context) (q : Pattern) :=
  ∃ p, LoopSpec ctx .filter p ∧
    run ctx.env ctx.maxBytes (Loop.nilCase .filter) q = some (Loop.nil .filter) ∧
    run ctx.env ctx.maxBytes (Loop.consCase .filter) q = some (Loop.cons (tailPattern .filter p) .filter) ∧
    run ctx.env ctx.maxBytes (Loop.otherCase .filter) q = some (Loop.other .filter (tailPattern .filter p)) ∧
    (∀ a b f z xs x t y, fill (slots a b f z xs x t y) q = fill (slots a b f z xs) q)

omit [Labels] in
theorem empty_ok (h : EmptyList ctx) (ht : Closed t) :
    Gives (call ctx (.app (.const ``List.nil 1) t) []) (.ctor ``List.nil []) :=
  run_ok (σ := fun _ => t) (fun _ => ht) (by simp [holds]) h ⟨0,fun _ _ => rfl⟩

omit [Labels] in
theorem cons_ok {y : Spec.Term} {p : Pattern} (inv : LoopSpec ctx .filter p) (ht : Closed t)
    (hu : Closed u) (hy : Closed y) :
    Gives (call ctx (.app (.app (.app (.const ``List.cons 1) t) u) y) []) (.ctor ``List.cons [u,y]) := by
  have hs : ∀ i, Closed (slots t u y .stuck .stuck .stuck .stuck .stuck i) :=
    slots_closed ht hu hy (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
  exact run_ok hs (by simp [holds]) inv.literal ⟨0,fun _ _ => rfl⟩

omit [Labels] in
theorem Picked.lift {j k : Job} (h : Picked ctx j z) (hf : ∀ w, Gives j w → Gives k w) :
    Picked ctx k z := by
  match z with
  | .negSucc 0 => exact hf _ h
  | .negSucc (_+1) | .ofNat _ =>
    obtain ⟨_,_,hi,ht,hg,hm⟩ := h
    exact ⟨_,_,hi,ht,hf _ hg,hm⟩

omit [Labels] in
theorem Picked.cons {j : Job} {k : Nat}
    (h : Picked ctx (call ctx u []) y) (hi : Index ctx t k) (hu : Closed u)
    (hg : Gives j (.ctor ``List.cons [t,u])) :
    Picked ctx j (prepend (.ofNat k) y) := by
  match y with
  | .negSucc 0 =>
    rw [show prepend (.ofNat k) (.negSucc 0) = .ofNat k by rfl]
    exact ⟨_,_,hi,hu,hg,h⟩
  | .negSucc (_+1) | .ofNat _ =>
    obtain ⟨_,_,⟨_,_,ha,_⟩,hb,hc,_⟩ := h
    simp [prepend]
    exact ⟨_,_,hi,hu,hg,_,_,ha,hb,hc⟩

def filtered (q : Pattern) (ty f t : Spec.Term) :=
  fill (slots ty .stuck f .stuck t) q

omit [Labels] in
theorem filterStep_ok {ty f a x b : Spec.Term} {z : Int} (ht : Closed ty)
    (hf : Closed f) (ha : Closed a) (hx : Closed x) (hb : Closed b)
    (hkeep : Keep ctx f x z) (hs : FilterStep ctx q)
    (ih : ∀ p, FilterStep ctx p → Picked ctx (call ctx (filtered p ty f b) []) y) :
    Picked ctx (call ctx (filtered q ty f (.app (.app (.app (.const ``List.cons 1) a) x) b)) [])
      (prepend z y) := by
  obtain ⟨p,h,_,hc,ho,hq⟩ := hs
  have hp := ih p ⟨p,h,h.nil,h.cons,h.other rfl,h.fresh⟩
  let l := Spec.Term.app (.app (.app (.const ``List.cons 1) a) x) b
  have hl : Closed l := by intro t i; simp [l,Spec.subst,ha t i,hx t i,hb t i]
  let σ := slots ty .stuck f .stuck l x b
  have hz : ∀ i, Closed (σ i) := slots_closed ht (by intro _ _; rfl) hf (by intro _ _; rfl) hl hx hb
  have hcase (k) (hk : Gives (call ctx f [x]) (.ctor (if k then ``Bool.true else ``Bool.false) [])) :
      holds ctx σ (Loop.predCase k) := by
    intro d hd
    simp [Loop.predCase] at hd
    rcases hd with rfl|rfl
    · exact ⟨_,cons_ok h ha hx hb,fun _ => rfl⟩
    · exact ⟨_,hk,fun _ => rfl⟩
  have he : fill σ (tailPattern .filter p) = filtered p ty f b :=
    tailPattern_eq h ty .stuck f .stuck l x b .stuck
  unfold filtered
  rw [← hq ty .stuck f .stuck l x b .stuck]
  rcases hkeep with ⟨hk,rfl⟩ | ⟨hk,k,hi,rfl⟩
  · rw [show prepend (-1) y = y by simp [prepend]]
    apply Picked.lift hp
    intro w hw
    apply run_ok hz (hcase false hk) ho
    change Gives (call ctx (fill σ (tailPattern .filter p)) []) w
    rwa [he]
  · have hb' : Closed (filtered p ty f b) := fill_closed
      (slots_closed ht (by intro _ _; rfl) hf (by intro _ _; rfl) hb
        (by intro _ _; rfl) (by intro _ _; rfl)) h.closed
    apply Picked.cons hp hi hb'
    apply run_ok hz (hcase true hk) hc
    exact ⟨0,fun _ _ => by simp [job, Loop.cons,fill,he]; rfl⟩

theorem filter_ok (hg : Correct go) (hw : Real ctx xs) (hem : EmptyList ctx) :
    Ens (filter go xs (compile p) n e) fun d =>
      ∀ ρ z σ, (∀ i, Closed (σ i)) → Axes ctx ρ xs σ → Reads ρ d z →
      ∀ ty, Closed ty → ∀ q, FilterStep ctx q →
        Picked ctx (call ctx (filtered q ty (Spec.read p 0 σ) (Spec.read e 0 σ)) []) z := by
  induction n generalizing e with
  | zero => exact .pure (by intro _ _ _ _ _ r; cases r)
  | succ n ih =>
    unfold filter
    split <;> try contradiction
    · rename_i _ a _
      apply Ens.pure
      intro ρ z σ hs ax hr ty ht q hq
      cases hr
      obtain ⟨r,h,hn,_,_,hf⟩ := hq
      have ha := read_closed a _ hs
      let t := Spec.read (.app (.const ``List.nil [.zero]) a) 0 σ
      have hz := slots_closed ht (show Closed .stuck from fun _ _ => rfl) (read_closed p _ hs) (show Closed .stuck from fun _ _ => rfl)
        (show Closed t from read_closed _ _ hs) (show Closed .stuck from fun _ _ => rfl) (show Closed .stuck from fun _ _ => rfl)
      refine run_ok hz ?_ hn ⟨0,fun _ _ => rfl⟩
      intro d hd
      simp [Loop.nilCase,Loop.slice] at hd
      cases hd
      exact ⟨_,empty_ok hem ha,fun _ => rfl⟩
    · rename_i _ a x b heq
      cases heq
      apply (tabulate_ok (readIndex_ok hg) hw _).bind
      intro _ hx
      apply ih.bind
      intro _ hb
      apply Ens.pure
      intro ρ z σ hs ax hr ty ht q hq
      obtain ⟨_,_,hl,hrx,_,_,rfl⟩ := combine_ok hr
      exact filterStep_ok ht (read_closed _ _ hs) (read_closed a _ hs) (read_closed _ _ hs) (read_closed _ _ hs)
        (hx ρ _ σ hs ax hl) hq (hb ρ _ σ hs ax hrx ty ht)
    · exact .pure (by intro _ _ _ _ _ r; cases r)

structure ValidFilter (ctx : Context) : Prop where
  cond : condOK ctx ``ite false
  nil : EmptyList ctx
  start : FilterStep ctx (Loop.start .filter)

omit [Labels] in
theorem filterOK_ok (h : filterOK ctx) : ValidFilter ctx := by
  simp only [filterOK,Id.run,pure] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,p,hp,hn,hc,_,ho,_⟩ := Soundness.detect_ok (ctx := ctx) h.2
  exact ⟨h.1.1,h.1.2,p,hp,hn,hc,ho rfl,by intro _ _ _ _ _ _ _ _; rfl⟩

omit [Labels] in
theorem ValidFilter.singleton (h : ValidFilter ctx) {a b : Spec.Term}
    (ha : Closed a) (hb : Closed b) (hi : Index ctx t i) :
    Picked ctx (call ctx (.app (.app (.app (.const ``List.cons 1) a) t)
      (.app (.const ``List.nil 1) b)) []) (.ofNat i) := by
  obtain ⟨_,inv,_⟩ := h.start
  have hc : Closed (.app (.const ``List.nil 1) b) := by intro x j; simp [Spec.subst,hb x j]
  have ht := hi
  obtain ⟨_,_,ht,_⟩ := ht
  exact ⟨_,_,hi,hc,cons_ok inv ha ht hc,empty_ok h.nil hb⟩

theorem ValidFilter.exists_picked (h : ValidFilter ctx) (ht : ready ctx) (z : Int) :
    ∃ t, Rep ctx (.fact (.picked z)) t := by
  have hs : Closed .stuck := fun _ _ => rfl
  have hn := empty_ok h.nil hs
  have hc : Closed (.app (.const ``List.nil 1) .stuck) := by intro _ _; rfl
  obtain ⟨_,inv,_⟩ := h.start
  have hi (k : Nat) : ∃ t, Index ctx t k := by
    obtain ⟨t,hr⟩ := finite ht k
    cases hr with | fin ht hp h hx hn => exact ⟨_,_,_,ht,hx,hp,h,hn⟩
  match z with
  | .negSucc 0 => exact ⟨_,.fact hc hn⟩
  | .negSucc (m+1) =>
    obtain ⟨t,hx⟩ := hi m
    have hu : Closed (.app (.app (.app (.const ``List.cons 1) .stuck) .stuck)
        (.app (.const ``List.nil 1) .stuck)) := by intro _ _; rfl
    have hh := hx
    obtain ⟨_,_,ha,_⟩ := hh
    exact ⟨_,.fact (by intro x i; simp [Spec.subst,ha x i])
      ⟨_,_,hx,hu,cons_ok inv hs ha hu,_,_,hs,hc,cons_ok inv hs hs hc⟩⟩
  | .ofNat m =>
    obtain ⟨t,hx⟩ := hi m
    have hh := hx
    obtain ⟨_,_,ha,_⟩ := hh
    exact ⟨_,.fact (by intro x i; simp [Spec.subst,ha x i]) (h.singleton hs hs hx)⟩

def Projects (ctx : Context) (t : Spec.Term) (b : Bool) :=
  Gives (call ctx (.proj ``Decidable 0 t) []) (.ctor (DecideList.boolName b) [])

def Compared (ctx : Context) (inst : Cell) (x y : Int) :=
  ∀ a f l r, Closed a → Rep ctx inst f → Rep ctx (.fact (.picked x)) l → Rep ctx (.fact (.picked y)) r →
    Projects ctx (.app (.app (.app (.app (.const ``instDecidableEqList 1) a) f) l) r) (x == y)

theorem verifyPair_ok {c : Cell} (hg : Correct go) (h : ValidFilter ctx) (ht : ready ctx)
    (hi : ∃ f, Rep ctx c f) :
    Ens (verifyPair go c x y) fun b => b → Compared ctx c x y := by
  obtain ⟨f,hf⟩ := hi
  obtain ⟨l,hl⟩ := h.exists_picked ht x
  obtain ⟨r,hr⟩ := h.exists_picked ht y
  have step {a f l r : Spec.Term} (ha : Closed a) (hf : Rep ctx c f)
      (hl : Rep ctx (.fact (.picked x)) l) (hr : Rep ctx (.fact (.picked y)) r) :=
    hg.force (Scan.delay_many equalLists (.cons (.dead ha) (.cons hf (.cons hl (.cons hr .nil)))))
  unfold verifyPair
  have he : Ens (force go (delay (compile equalLists)
      [.dead,c,.fact (.picked x),.fact (.picked y)])) fun v =>
      ∀ a f l r, Closed a → Rep ctx c f → Rep ctx (.fact (.picked x)) l → Rep ctx (.fact (.picked y)) r →
      Returns ctx (call ctx (.proj ``Decidable 0
        (.app (.app (.app (.app (.const ``instDecidableEqList 1) a) f) l) r)) []) v :=
    fun st hv => ⟨(step (a := .stuck) (by intro _ _; rfl) hf hl hr st hv).1,
      fun _ _ _ _ ha hf hl hr => (step ha hf hl hr st hv).2⟩
  apply he.bind
  intro v hv
  split
  case h_2 => exact .pure (by simp)
  apply Ens.pure; intro he a f l r ha hf hl hr
  rw [beq_iff_eq] at he; subst_vars
  obtain ⟨_,hw,hgives⟩ := hv _ _ _ _ ha hf hl hr (by simp)
  cases hw; rename_i h; cases h
  exact hgives

omit [Labels] in
theorem mem_values (hs : shallow n d) (hr : Reads ρ d z) : z ∈ values n d := by
  induction n generalizing d with
  | zero => cases d <;> contradiction
  | succ n ih =>
    cases hr with
    | val => simp [values]
    | node he hr =>
      simp only [shallow,Array.all_eq_true] at hs
      obtain ⟨hl,rfl⟩ := Array.getElem?_eq_some_iff.mp he
      simp only [values,List.mem_flatMap]
      exact ⟨_,by simp,ih (hs _ hl) hr⟩

theorem verifyAll {xs : List Int} {p : Int → Prop} {f : Int → M ctx Bool}
    (h : ∀ x, Ens (f x) (fun b => b → p x)) :
    Ens (xs.allM f) (fun b => b → ∀ x ∈ xs, p x) := by
  induction xs with
  | nil => exact .pure (by simp)
  | cons x xs ih =>
    rw [List.allM]
    apply (h x).bind
    intro b hb
    cases b
    · exact .pure (by simp)
    exact ih.mono fun _ hy ht _ he => (List.mem_cons.mp he).elim
      (fun he => he.symm ▸ hb rfl) (hy ht _)

theorem verifyPairs_ok {c : Cell} {a b : Data} (hg : Correct go) (h : ValidFilter ctx)
    (ht : ready ctx) (hi : ∃ f, Rep ctx c f) :
    Ens (verifyPairs go c a b) fun r => r → ∀ ρ x y, Reads ρ a x → Reads ρ b y → Compared ctx c x y := by
  unfold verifyPairs
  split
  case isFalse => exact .pure (by simp)
  rename_i hs
  rw [Bool.and_eq_true] at hs
  dsimp only
  split
  · exact .pure (by simp)
  exact (verifyAll (fun _ => verifyAll (fun _ => verifyPair_ok hg h ht hi))).mono
    fun _ he hr _ _ _ hx hy => he hr _ (List.mem_eraseDups.mpr (mem_values hs.1 hx)) _
      (List.mem_eraseDups.mpr (mem_values hs.2 hy))

variable {ok : Thunk Bool}

def Condition (ctx : Context) (xs : Scope) (e : Expr) (d : Data) :=
  condOK ctx ``ite false ∧
  ∀ ρ z σ, (∀ i, Closed (σ i)) → Axes ctx ρ xs σ → Reads ρ d z →
    Projects ctx (Spec.read e 0 σ) (z == 1)

theorem condition_ok (hg : Correct go) (hw : Real ctx xs) (ht : ready ctx)
    (hok : ok.get → filterOK ctx) :
    Ens (condition go ok xs e) fun r => ∀ d, r = some d → Condition ctx xs e d := by
  unfold condition
  split
  case h_2 => exact .pure (by simp)
  rename_i _ ty inst _ α pred elems _ a target _ b
  split
  case isFalse => exact .pure (by simp)
  rename_i hf
  have h := filterOK_ok (hok hf)
  apply (filter_ok hg hw h.nil).bind
  intro l hl
  apply (tabIndex_ok hg hw).bind
  intro r hr
  have hi (σ) (hs : ∀ j, Closed (σ j)) := delay_ok (ctx := ctx) (σ := σ) (e := inst)
    (xs := []) hs (by simp [Bound])
  apply (verifyPairs_ok hg h ht ⟨_,hi (fun _ => .stuck) (by intro _ _ _; rfl)⟩).bind
  intro result hv
  cases result
  · exact .pure (by simp)
  apply Ens.pure; intro _ he; cases he
  refine ⟨h.cond,?_⟩
  intro ρ z σ hs ax hz
  obtain ⟨x,y,hx,hy,_,_,rfl⟩ := combine_ok hz
  have hleft := hl ρ x σ hs ax hx _ (read_closed α _ hs) _ h.start
  obtain ⟨k,hk,rfl⟩ := hr ρ y σ hs ax hy
  have hright := h.singleton (read_closed a _ hs) (read_closed b _ hs) hk
  let le := Expr.app (.app (.app (.const ``List.filter [.zero]) α) pred) elems
  let re := Expr.app (.app (.app (.const ``List.cons [.zero]) a) target) (.app (.const ``List.nil [.zero]) b)
  have hc := hv rfl ρ x _ hx hy _ _ _ _ (read_closed ty _ hs) (hi σ hs)
    (.fact (read_closed le _ hs) hleft) (.fact (read_closed re _ hs) hright)
  rw [show ((if x == .ofNat k then (1 : Int) else 0) == 1) = (x == .ofNat k) by
    cases x == .ofNat k <;> decide]
  exact hc

omit [Labels] in
theorem Reads.unique (hx : Reads ρ d x) (hy : Reads ρ d y) : x = y := by
  induction hx with
  | val => cases hy; rfl
  | node h _ ih =>
    cases hy with
    | node h' r => rw [h] at h'; cases h'; exact ih r

omit [Labels] in
theorem choose_ok {q a b : Data} (hr : Reads ρ (choose q a b) z) :
    ∃ x, Reads ρ q x ∧ Reads ρ (if x == 1 then a else b) z := by
  obtain ⟨_,_,hl,hr2,_,_,rfl⟩ := combine_ok hr
  obtain ⟨x,u,hx,hu,_,_,rfl⟩ := combine_ok hl
  obtain ⟨y,v,hy,hv,_,_,rfl⟩ := combine_ok hr2
  cases hx.unique hy
  refine ⟨_,hx,?_⟩
  change Reads ρ _ ((if x == 1 then u else 0) + (if x == 1 then 0 else v))
  split
  · simpa using hu
  · simpa using hv

theorem Body.choose {q a b : Data} {x y ty expr : Expr} {l : Level}
    (hc : Condition ctx xs p q) (ha : Body ctx xs x a) (hb : Body ctx xs y b) :
    Body ctx xs (.app (.app (.app (.app (.app (.const ``ite [l]) ty) expr) p) x) y) (Grid.choose q a b) := by
  intro ρ z σ hs ax hr
  obtain ⟨u,hq,hw⟩ := choose_ok hr
  obtain ⟨hc,hp⟩ := hc
  have hh := hp _ _ _ hs ax hq
  let τ := slots (Spec.read ty 0 σ) (Spec.read expr 0 σ) (Spec.read p 0 σ)
    (Spec.read x 0 σ) (Spec.read y 0 σ)
  have ht : ∀ i, Closed (τ i) := slots_closed (read_closed _ _ hs) (read_closed _ _ hs)
    (read_closed _ _ hs) (read_closed _ _ hs) (read_closed _ _ hs)
    (by intro _ _; rfl) (by intro _ _; rfl)
  have hd : holds ctx τ (Fuse.test (u == 1)) := by
    intro d he; simp [Fuse.test] at he; cases he
    exact ⟨_,hh,fun _ => by simp [shape,Spec.unpack,DecideList.boolName]⟩
  simp only [condOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  cases h : u == 1 <;> simp only [h,Bool.false_eq_true,↓reduceIte] at hw hd
  · exact Integral.lift (hb ρ _ σ hs ax hw) fun _ hh => run_ok ht hd hc.2 hh
  · exact Integral.lift (ha ρ _ σ hs ax hw) fun _ hh => run_ok ht hd hc.1 hh

theorem compute_ok {size : Nat} (hg : Correct go) (h : 8 ≤ ctx.maxBytes)
    (hw : Real ctx xs) (hx : Below i xs) (ht : ready ctx) (hok : ok.get → filterOK ctx) : Ens (compute go ok n i size xs e) (Body ctx xs e) := by
  have bad (xs : Scope) (e : Expr) : Ens (pure .fail : M ctx Data) (Body ctx xs e) :=
    .pure (by intro _ _ _ _ _ hr; cases hr)
  induction n generalizing i size xs e with
  | zero => exact bad _ _
  | succ n ih =>
    unfold compute
    split
    · apply (condition_ok hg hw ht hok).bind
      intro r hr
      split
      case h_2 => exact leaf_ok hg hw
      apply (ih hw hx).bind
      intro _ hl
      apply (ih hw hx).bind
      intro _ hb
      exact .pure (Body.choose (hr _ rfl) hl hb)
    · apply (summands_ok h).bind
      intro r hr
      split
      case h_2 => exact bad _ _
      rename_i cs
      obtain ⟨hc,hm⟩ := hr _ rfl
      dsimp only
      split
      · exact bad _ _
      apply (ih (hw.cons hc) hx.cons).bind
      intro d hd
      exact .pure (sum_ok hx hd hm)
    · apply operation_ok.bind
      intro o ho
      split
      · rename_i op
        apply (ih hw hx).bind
        intro l hl
        apply (ih hw hx).bind
        intro r hr
        have hh := Body.binary h (ho _ rfl) hl hr
        cases op <;> exact .pure hh
      · exact expand_ok hg hw hx (fun _ _ => ih)
    · exact expand_ok hg hw hx (fun _ _ => ih)

theorem eq_ok (h : ready ctx) (he : checkEq ctx (sign z))
    (ha : Closed a) (hb : Closed b)
    (hx : Integral ctx (call ctx a []) z) (hy : Integral ctx (call ctx b []) z) :
    Decided ctx (call ctx (.app (.app (.const ``Int.instDecidableEq 0) a) b) []) := by
  obtain ⟨u,hu,h₁,h₃⟩ := hx.fields
  obtain ⟨v,hv,h₂,h₄⟩ := hy.fields
  let σ := slots a b u v .stuck
  have hs : ∀ i, Closed (σ i) := slots_closed ha hb hu hv
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
  have hc : holds ctx σ (sameField true :: signCase (sign z) (sign z)) := by
    intro d hd
    simp only [List.mem_cons, signCase, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · refine ⟨.ctor ``Bool.true [], ?_, fun _ => rfl⟩
      change Gives (call ctx (.const ``Nat.beq 0) [u,v]) _
      obtain ⟨i,hi⟩ := h₃
      obtain ⟨j,hj⟩ := h₄
      apply Gives.step
      refine ⟨max i j,fun n hn => ?_⟩
      simp only [call] at hi hj
      simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi n (by omega),hj n (by omega),
        Spec.bool,bind,Option.bind]
    · exact ⟨_,h₁,fun _ => rfl⟩
    · exact ⟨_,h₂,fun _ => rfl⟩
  unfold checkEq at he
  obtain ⟨pf,hpf,hg⟩ := DecideListProof.result_ok hs hc he
  exact ⟨_,_,fun _ _ => rfl,hpf,hg,true_ok h⟩

theorem checkDecision_ok {j : Job} {v : V} (hg : Correct go) (hv : Returns ctx j v) :
    Ens (checkDecision go v) (fun b => b → Decided ctx j) := by
  unfold checkDecision
  split
  case h_2 => exact .pure (by simp)
  obtain ⟨_,hw,hr⟩ := hv (by simp)
  cases hw; rename_i h; cases h; rename_i hx h; cases h; rename_i hp h; cases h
  apply (hg.force hx).bind
  intro v hv
  split
  case h_2 => exact .pure (by simp)
  obtain ⟨_,hw,hg⟩ := hv (by simp)
  cases hw; rename_i h; cases h
  exact .pure (fun _ => ⟨_,_,hx.closed,hp.closed,hr,hg⟩)

omit [Labels] in
theorem liftDecision {j k : Job} (hd : Decided ctx j) (hf : ∀ w, Gives j w → Gives k w) :
    Decided ctx k := by
  obtain ⟨_,_,hb,hp,hg,ht⟩ := hd
  exact ⟨_,_,hb,hp,hf _ hg,ht⟩

variable {size : Nat}

theorem test_ok {negOK : Thunk Bool} (hg : Correct go) (h : 8 ≤ ctx.maxBytes)
    (ht : ready ctx) (hp : checkEq ctx ``Int.ofNat) (hn : negOK.get → checkEq ctx ``Int.negSucc)
    (hw : Real ctx xs) (hx : Below i xs) (hs : ∀ i, Closed (σ i)) (ax : Axes ctx ρ xs σ) :
    Ens (test go negOK i size xs n e) (fun b => b → Decided ctx (call ctx (Spec.read e 0 σ) [])) := by
  induction n generalizing e with
  | zero => exact .pure (by simp)
  | succ n ih =>
    unfold test
    split
    · dsimp only
      apply (compute_ok (ok := Thunk.mk fun _ => filterOK ctx) hg h hw hx ht (fun h => h)).bind
      intro a ha
      apply (compute_ok (ok := Thunk.mk fun _ => filterOK ctx) hg h hw hx ht (fun h => h)).bind
      intro b hb
      apply Ens.pure
      intro hv
      simp only [Bool.and_eq_true,Bool.or_eq_true] at hv
      obtain ⟨z,ha',hb'⟩ := agrees_ok (ρ := ρ) hv.1
      refine eq_ok ht ?_ (read_closed _ _ hs) (read_closed _ _ hs)
        (ha ρ z σ hs ax ha') (hb ρ z σ hs ax hb')
      rcases hv.2 with hv|hv
      · rwa [positive_ok hv ha']
      · cases z
        · exact hp
        · exact hn hv
    · rename_i p q a b
      apply ih.bind
      intro x hx'
      cases x
      · exact .pure (by simp)
      apply ih.bind
      intro y hy'
      cases y
      · exact .pure (by simp)
      have hd : Many ctx [.dead,.dead,.fact .decision,.fact .decision]
          [Spec.read p 0 σ,Spec.read q 0 σ,Spec.read a 0 σ,Spec.read b 0 σ] :=
        .cons (.dead (read_closed _ _ hs)) (.cons (.dead (read_closed _ _ hs))
          (.cons (.fact (read_closed _ _ hs) (hx' rfl)) (.cons (.fact (read_closed _ _ hs) (hy' rfl)) .nil)))
      apply (hg.body (.const ``instDecidableAnd []) hd).bind
      intro v hv
      exact (checkDecision_ok hg hv).mono fun _ hb hy =>
        liftDecision (hb hy) (fun _ hw => .step (.step (.step (.step hw))))
    · exact .pure (by simp)

theorem one_ok (hg : Correct go) (hs : ∀ i, Closed (σ i)) (hc : Cells ctx cs σ) :
    Ens (evalDecision go (compile e) cs)
      (fun r => r → Decided ctx (call ctx (Spec.read e 0 σ) [])) := by
  unfold evalDecision
  apply (hg (e := e) (xs := cs) hs (fun j c _ => hc j c) .nil).bind
  intro v hv
  exact checkDecision_ok hg hv

theorem verifyEach {l : Args} {p : Cell → Prop} {f : Cell → M ctx Bool}
    (hf : ∀ c ∈ l, Ens (f c) (fun b => b → p c)) :
    Ens (l.allM f) (fun b => b → ∀ c ∈ l, p c) := by
  induction l with
  | nil => exact .pure (by simp)
  | cons y ys ih =>
    rw [List.allM]
    apply (hf y (by simp)).bind
    intro b hb
    cases b
    · exact .pure (by simp)
    exact (ih (fun c h => hf c (by simp [h]))).mono fun _ hy ht _ he => (List.mem_cons.mp he).elim
      (fun he => he.symm ▸ hb rfl) (hy ht _)

def Decisions (ctx : Context) (xs : Scope) (cs : Args) (e : Expr) :=
  ∀ ρ σ, (∀ i, Closed (σ i)) → Cells ctx cs σ → Axes ctx ρ xs σ →
    Decided ctx (call ctx (Spec.read e 0 σ) [])

theorem one_all (hg : Correct go) (hs : ∀ i, Closed (σ i)) (hc : Cells ctx cs σ) :
    Ens (evalDecision go (compile e) cs) (fun r => r → Decisions ctx xs cs e) :=
  fun s hv => ⟨(one_ok (e := e) hg hs hc s hv).1,fun h _ _ hs hc _ =>
    (one_ok hg hs hc s hv).2 h⟩

theorem enumerate_ok (hg : Correct go) (hw : Real ctx xs) (js : List Nat)
    (hs : ∀ i, Closed (σ i)) (hc : Cells ctx cs σ) :
    Ens (enumerate go xs (compile e) js cs) (fun r => r → Decisions ctx xs cs e) := by
  induction js generalizing cs σ with
  | nil => exact one_all hg hs hc
  | cons j js ih =>
    rw [enumerate]
    have hh : Ens (if js.length == 1 then evalDecision go (compile e) cs else pure false)
        (fun b => b → Decisions ctx xs cs e) := by
      split
      · exact one_all hg hs hc
      · exact .pure (by simp)
    apply hh.bind
    intro b hb
    cases b
    case true => exact .pure hb
    simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      split
      case h_2 => exact .pure (by simp)
      rename_i a ha
      split
      · exact .pure (by simp)
      rename_i h
      apply (verifyEach (p := fun c => Decisions ctx xs (cs.set j c) e) (fun c hm => ?_)).mono
      · intro _ hres hr ρ τ ht htc ax
        let k := ρ a.id % a.cells.size
        have hk : k < a.cells.size := Nat.mod_lt _ (by omega)
        have hv := ax j _ ha _ (Array.getElem?_eq_getElem hk)
        have he := htc.set (j := j) hv
        rw [show (fun i => if i = j then τ j else τ i) = τ by funext i; split <;> simp_all only] at he
        exact hres hr a.cells[k] (by simp) ρ τ ht he ax
      · obtain ⟨t,hr⟩ := hw _ (List.mem_of_getElem? ha) _ (by simpa using hm)
        exact ih (fun i => by split; exact hr.closed; exact hs i) (hc.set hr)

theorem visit_ok (hg : Correct go) (hw : Real ctx xs) (hs : ∀ i, Closed (σ i)) (ax : Axes ctx ρ xs σ) :
    Ens (visit go xs e) (fun r => r → Decided ctx (call ctx (Spec.read e 0 σ) [])) := by
  have hc : Cells ctx (List.replicate xs.length .dead) σ := by
    intro j c hc
    simp [List.getElem?_replicate] at hc
    rw [← hc.2]; exact .dead (hs j)
  exact (enumerate_ok hg hw _ hs hc).mono (fun _ h hr => h hr ρ σ hs hc ax)

theorem all_ok (hg : Correct go) (h : 8 ≤ ctx.maxBytes) (ht : ready ctx)
    (hw : Real ctx xs) (hx : Below i xs) (hs : ∀ i, Closed (σ i)) (ax : Axes ctx ρ xs σ) :
    Ens (all go n i size xs e) (fun b => b → Decided ctx (call ctx (Spec.read e 0 σ) [])) := by
  induction n generalizing e ρ σ xs i size with
  | zero => exact .pure (by simp)
  | succ n ih =>
    unfold all
    split
    · rename_i l p u ty b bi
      apply (hg.force (delay_ok (e := l) (xs := []) hs (by simp [Bound]))).bind
      intro v hv
      split
      case h_2 => exact .pure (by simp)
      rename_i k
      obtain ⟨_,ha,hl⟩ := hv (by simp)
      cases ha
      split
      · exact .pure (by simp)
      rename_i hk
      have hk0 : 0 < k := by simp at hk; omega
      let cs := (List.range k).map Cell.fin
      have hr : RealCells ctx cs := by
        intro c hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        exact finite ht j
      have hh (t j) (hr' : Rep ctx (.fin j) t) (hj : j < k) :=
        ih (e := b) (size := size*k) (hw.cons hr) hx.cons (push_ok hs hr'.closed)
          (ax.pushAt (cs := cs) hx (k := j) (by simp [cs,hj]) hr')
      obtain ⟨x,hx'⟩ := finite ht 0
      have body : Ens (all go n (i+1) (size*k) (⟨i,cs.toArray⟩::xs) b)
          (fun r => r → Fact.Holds ctx (Spec.read (.lam u ty b bi) 0 σ) (.predicate k)) := by
        intro st hv
        refine ⟨(hh x 0 hx' hk0 st hv).1,?_⟩
        intro he t j hj hjk
        apply liftDecision ((hh t j hj.rep hjk st hv).2 he)
        intro _ hw; apply Gives.step
        simp only [Spec.read,Spec.step,read_push b σ hs]
        exact hw
      simp only [cs,← List.map_toArray] at body
      apply body.bind
      intro v hv
      cases v
      · exact .pure (by simp)
      have hd : Many ctx [.known k,.dead,.fact (.predicate k)]
          [Spec.read l 0 σ,Spec.read p 0 σ,Spec.read (.lam u ty b bi) 0 σ] :=
        .cons (.known (read_closed _ _ hs) hl) (.cons (.dead (read_closed _ _ hs))
          (.cons (.fact (read_closed _ _ hs) (hv rfl)) .nil))
      apply (hg.force (Scan.delay_many quantifier hd)).bind
      intro v hv
      exact checkDecision_ok hg hv
    · split
      case isFalse => exact visit_ok hg hw hs ax
      split
      · exact test_ok (negOK := Thunk.mk fun _ => checkEq ctx ``Int.negSucc)
          hg h ht (by assumption) (fun h => h) hw hx hs ax
      · exact .pure (by simp)

theorem runGrid_ok (hg : Correct go) : Ens (runGrid go e) (Returns ctx (call ctx (Spec.term e) [])) := by
  unfold runGrid
  split
  · exact .bad
  rename_i h
  split
  case h_2 => exact .bad
  rename_i p d
  split
  case isFalse => exact .bad
  rename_i ht
  have hs : ∀ _ : Nat, Closed .stuck := by intro _ _ _; rfl
  apply (all_ok (e := d) (ρ := fun _ => 0) hg (Nat.le_of_not_gt h) ht
    (by simp [Real]) (by simp [Below]) hs (by simp [Axes])).bind
  intro v hv
  cases v
  · exact .bad
  have hd : Many ctx [.dead,.fact .decision] [Spec.term p,Spec.term d] :=
    .cons (.dead (read_closed _ _ hs)) (.cons (.fact (read_closed _ _ hs) (hv rfl)) .nil)
  exact (hg.body (.const ``Decidable.decide []) hd).lift fun _ h => .step (.step h)

theorem tryEval_ok (hg : Correct go) : Ens (tryEval go e) (Returns ctx (call ctx (Spec.term e) [])) := by
  unfold tryEval
  split
  · apply (runGrid_ok hg).bind
    intro v hv
    split
    · exact hg.body e .nil
    · exact .pure hv
  · exact hg.body e .nil

end Grid

namespace Batch
open Derive

variable {ctx : Context} {a : Array String} {x y t f q : Expr} {n : Nat}

def assignment (a : Array String) (i : Nat) : Spec.Term :=
  .lit (.strVal (a[i]?.getD ""))

theorem check_ok (h : check a t x) : Spec.read t 0 (assignment a) = Spec.term x := by
  induction t generalizing x with
  | app f y ih₁ ih₂ =>
    cases x <;> try contradiction
    rw [check, Bool.and_eq_true] at h
    rw [Spec.read, ih₁ h.1, ih₂ h.2]; rfl
  | const s us =>
    cases x <;> try contradiction
    simp [check] at h
    simp [Spec.term, Spec.read,h]
  | bvar i =>
    cases x <;> try contradiction
    case lit v => cases v <;> try contradiction
                  simp [check] at h
                  simp [Spec.term,Spec.read,assignment,h]
  | lit v =>
    cases v <;> cases x <;> try contradiction
    case lit v => cases v <;> try contradiction
                  simp [check] at h
                  simp [Spec.term,Spec.read,h]
  | _ => cases x <;> contradiction

theorem distinct_ok (h : distinct a) {i j : Nat} {s t : String}
    (hi : a[i]? = some s) (hj : a[j]? = some t) : ByteEq.compare? s t = some (i == j) := by
  have li := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hi).choose
  have lj := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hj).choose
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h i li) j lj
  simp [hi,hj] at hh
  exact hh

def Accepts (ctx : Context) (t : Expr) (k : Nat) :=
  ∀ a : Array String, k = a.size → distinct a →
    Gives (call ctx (Spec.read t 0 (assignment a)) []) (.ctor ``Bool.true [])

theorem accepts {w : Watch} {steps : Nat}
    (h : (eval ctx 8192 (compile t) ((List.range n).map Cell.label) []
      (initial ctx steps w)).1 = .ctor ``Bool.true []) : Accepts ctx t n := by
  intro a he hd
  letI : Labels := ⟨a, distinct_ok hd⟩
  have hb : Bound ctx (compile t).free ((List.range n).map Cell.label) (assignment a) := by
    intro i c _ hc
    have hi := (List.getElem?_eq_some_iff.mp hc).choose
    simp only [List.length_map,List.length_range] at hi
    rw [List.getElem?_map, List.getElem?_range hi] at hc
    cases hc
    have le : i < a.size := he ▸ hi
    simp only [assignment, Array.getElem?_eq_getElem le, Option.getD_some]
    exact .label (Array.getElem?_eq_getElem le)
  have hr := (correct ctx 8192 (e := t) (fun i _ _ => rfl) hb .nil
    (initial ctx steps w) (.initial ctx steps w)).2
  rw [h] at hr
  obtain ⟨_,hv,heval⟩ := hr (by simp)
  cases hv; rename_i h; cases h; exact heval

theorem closed (x : Expr) : Closed (Spec.term x) :=
  read_closed x _ (fun _ _ _ => rfl)

theorem stuck : Closed .stuck := fun _ _ => rfl

theorem verify_ok {p : Pattern} {ty : Spec.Term}
    (h : verify f t n x) (ok : Accepts ctx t n) (ht : Closed ty)
    (inv : LoopSpec ctx .all p)
    (nil : run ctx.env ctx.maxBytes [] (.app (.const ``List.nil 1) (.hole 0)) =
      some (.ctor ``List.nil []))
    {u : Spec.Term} (hu : Closed u)
    (unfolds : ∀ v, Gives (call ctx (Spec.term x) []) v → Gives (call ctx u []) v)
    {q : Pattern}
    (hn : run ctx.env ctx.maxBytes Loop.all.nilCase q = some Loop.all.nil)
    (hc : run ctx.env ctx.maxBytes Loop.all.consCase q = some (Loop.all.cons (tailPattern .all p)))
    (fresh : ∀ a b f z xs x t y, fill (slots a b f z xs x t y) q = fill (slots a b f z xs) q) :
    Gives (call ctx (fill (slots ty .stuck (Spec.term f) .stuck u) q) []) (.ctor ``Bool.true []) := by
  induction x using verify.induct f generalizing u q with
  | case1 l α x xs ih =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨he,hq⟩,hd⟩,hxs⟩ := h
    have hh := ok _ he hd
    rw [check_ok hq] at hh
    have cs := slots_closed (closed α) (closed x) (closed xs) stuck stuck stuck stuck
    have hcons := unfolds _ (run_ok cs (by simp [holds]) inv.literal ⟨0,fun _ _ => rfl⟩)
    have hs := slots_closed ht stuck (closed f) stuck hu (closed x) (closed xs)
    rw [← fresh ty .stuck (Spec.term f) .stuck u (Spec.term x) (Spec.term xs) .stuck]
    apply run_ok hs _ hc
    · change Gives (call ctx (fill _ (tailPattern .all p)) []) _
      rw [tailPattern_eq inv]
      exact ih hxs (closed xs) (fun _ h => h) inv.nil inv.cons inv.fresh
    · intro a ha
      simp only [Loop.consCase, Loop.predCase, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨_,hcons,fun _ => rfl⟩
      · exact ⟨_,hh.unapp,fun _ => rfl⟩
  | case2 l α =>
    have cs := slots_closed (closed α) stuck stuck stuck stuck stuck stuck
    have hnil := unfolds _ (run_ok cs (by simp [holds]) nil ⟨0,fun _ _ => rfl⟩)
    have hs := slots_closed ht stuck (closed f) stuck hu stuck stuck
    refine run_ok hs ?_ hn ⟨0,fun _ _ => rfl⟩
    intro a ha
    simp only [Loop.nilCase, Loop.slice, Bool.false_eq_true, ↓reduceIte,List.mem_singleton] at ha
    cases ha
    exact ⟨_,hnil,fun _ => rfl⟩
  | case3 => simp_all [verify]

theorem prepare_ok (h : prepare ctx x = some (t,n)) (ok : Accepts ctx t n) :
    Gives (call ctx (Spec.term x) []) (.ctor ``Bool.true []) := by
  unfold prepare at h
  split at h <;> try contradiction
  rename_i prop level ty s pred
  rw [obind] at h
  obtain ⟨ci,hi,h⟩ := h
  cases ci <;> try contradiction
  rename_i d
  dsimp only at h
  rw [guarded] at h
  obtain ⟨he,h⟩ := h
  simp only [Bool.and_eq_true,List.isEmpty_iff,Option.isNone_iff_eq_none] at he
  split at h <;> try contradiction
  simp only [guarded,decide_eq_true_eq,pure,Option.some.injEq,Prod.mk.injEq] at h

  obtain ⟨_,_,hv,hl,hr,hn,rfl,rfl⟩ := h
  obtain ⟨_,p,inv,h0,h1,_⟩ := detect_ok hl
  have unfoldList (v) (hg : Gives (call ctx (Spec.term d.value) []) v) :
      Gives (call ctx (.const s 0) []) v := by
    apply Gives.step
    simpa only [call,Spec.step,Spec.constant,he.2,hi,ConstantInfo.levelParams,ConstantInfo.toConstantVal,
      he.1.1,List.length_nil,he.1.2,beq_self_eq_true,guard,bind,Option.bind,pure,↓reduceIte] using hg
  have ha := verify_ok hv ok (closed ty) inv hn (by intro _ _; rfl) unfoldList h0 h1
    (by intros; rfl)
  let e := mkApp3 (.const ``List.all [level]) ty (.const s []) pred
  exact run_ok (slots_closed (closed e) (closed prop) stuck stuck stuck stuck stuck)
    (by simp [holds]) hr ha

end Batch

theorem beginEval_ok (ctx : Context) (e : Expr) (steps : Nat) (w : Watch) {v : V}
    (h : (beginEval ctx e steps w).1 = v) (hv : v ≠ .bad) :
    ∃ a, Spec.observe (some a) = observe v ∧ Gives (call ctx (Spec.term e) []) a := by
  letI : Labels := ⟨#[],by simp⟩
  subst v
  unfold beginEval at *
  split
  · have he := (Grid.tryEval_ok (e := e) (correct ctx 8192) (initial ctx steps w) (.initial ctx steps w)).2
    obtain ⟨a,ha,hg⟩ := he (by simp_all)
    exact ⟨a,observe_ok ha,hg⟩
  · rename_i t n hr
    simp only [hr] at hv
    dsimp only at hv ⊢
    generalize hs : eval ctx 8192 (compile t) ((List.range n).map Cell.label) [] (initial ctx steps w) = a at hv ⊢
    rcases a with ⟨v,st⟩
    dsimp only at hv ⊢
    split at hv <;> try contradiction
    exact ⟨_,rfl,Batch.prepare_ok hr (Batch.accepts (steps := steps) (w := w) (by rw [hs]))⟩

theorem evalBool_sound {env : Decls} {e : Expr} {steps maxBytes : Nat}
    (h : evalBool env e steps maxBytes = r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n maxBytes = r := by
  unfold evalBool at h
  split at h
  · exact False.elim (hr h.symm)
  rename_i hc
  simp at hc
  dsimp only at h
  let ctx := Context.mk env maxBytes
  obtain ⟨w,hw,k,hk⟩ := beginEval_ok ctx e steps .none rfl (by
    intro eq; apply hr; rw [← h,eq]; rfl)
  refine ⟨k,?_⟩
  simp only [Spec.evalBool,hc,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  have hg : Spec.eval env maxBytes k (Spec.term e) [] = some w := hk k (Nat.le_refl k)
  rw [hg,hw]
  exact h

theorem evalWith_sound {env : Decls} {e : Expr} {steps maxBytes : Nat}
    {check : Nat → BaseIO Bool} {world : ST.Internal.Void IO.RealWorld}
    (h : (evalWith env e steps maxBytes check world).val = some r) (hr : r ≠ .undef) :
    ∃ n, Spec.evalBool env e n maxBytes = r := by
  unfold evalWith at h
  split at h
  · exact False.elim (hr (Option.some.inj h).symm)
  rename_i hc
  simp at hc
  let ctx := Context.mk env maxBytes
  let w := Watch.active check world
  dsimp only at h
  split at h <;> try contradiction
  have hv : observe (beginEval ctx e steps w).1 = r := Option.some.inj h
  obtain ⟨a,ha,k,hk⟩ := beginEval_ok ctx e steps w rfl
    (by intro eq; apply hr; rw [← hv,eq]; rfl)
  refine ⟨k,?_⟩
  simp only [Spec.evalBool,hc,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  have hg : Spec.eval env maxBytes k (Spec.term e) [] = some a := hk k (Nat.le_refl k)
  rw [hg,ha]
  exact hv

end Lean.Kernel.Nbe.Graph
