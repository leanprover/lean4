/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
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

inductive Rep (ctx : Context) : Cell → Spec.Term → Prop where
  | dead {t : Spec.Term} (ht : Closed t) : Rep ctx .dead t
  | demand {a : Cell} {t u : Spec.Term} {h : UInt64}
      (ht : Closed t) (ha : Rep ctx a u) (he : ∀ v, Gives (call ctx u []) v → Gives (call ctx t []) v) :
      Rep ctx (.demand a h) t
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
  | dead ht | known ht | fin ht | demand ht => exact ht
  | ref hs => exact read_closed _ _ hs

theorem Rep.transfer (h : Rep ctx a t) (he : (same a b).val = true) : Rep ctx b t := by
  induction h generalizing b with
  | dead ht => cases b <;> simp [same] at he; exact .dead ht
  | demand ht ha hconv ih =>
    cases b <;> simp [same, withPtrEq] at he <;> try contradiction
    exact .demand ht (ih he) hconv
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

def Slot.Valid (ctx : Context) : Slot → Prop
  | .empty => True
  | .key a v => ∀ t, Rep ctx a t → Returns ctx (call ctx t []) v
  | .sameData x y => ∀ t u, Rep ctx x t → Rep ctx y u → Checked ctx Spec.maxDataChecks [t] [u] true
  | .row eq z f n bs => Scan.Mask ctx eq z f 0 n bs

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

theorem Correct.force (hg : Correct go) (ha : Rep ctx a t) :
    Ens (Graph.force go a) (Returns ctx (call ctx t [])) := by
  induction ha with
  | dead => rw [Graph.force]; exact .bad
  | demand _ _ he ih => rw [Graph.force]; exact ih.lift he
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
    | dead | known | fin | demand => exact .bad
    | ref hs hb => exact hg hs hb (.cons h ht)

end

section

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

theorem definition_ok (hg : Correct go) (ha : Many ctx arg ts) (e : Expr) :
    Ens (execute go s arg (definition e)) (Returns ctx (call ctx (Spec.term e) ts)) := by
  simp only [definition]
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

open Machine Soundness Derive

variable {ctx : Context} {σ : Nat → Spec.Term} {c : Case} {o : Op}
  {x y z n m i : Nat} {s : Name} {p a b : Pattern} {r : Leaf} {f : F}

theorem op_name (h : parseOp s = some o) : s = o.name := by
  unfold parseOp at h
  split at h <;> cases h <;> rfl

theorem op_primitive (ctx : Context) (o : Op) :
    Spec.primitive? ctx.env ctx.maxBytes o.name 0 =
      some (Spec.binary (fun x y => Spec.numeral ctx.maxBytes (o.apply x y))) := by
  cases o <;> rfl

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

theorem F.evalBinary_eq (f : F) (l x y z : Nat) :
    f.evalBinary l x y z = f.eval l x y z := by
  unfold F.evalBinary
  split <;> rfl

theorem leaf_ok (hin : Inputs ctx σ x y z) (hc : holds ctx σ c)
    (hr : leaf ctx c p = some r) :
    Returns ctx (call ctx (fill σ p) []) (r.eval ctx.maxBytes x y z) := by
  rw [leaf, obind] at hr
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
  unfold tree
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

theorem tables_ok {t : Table} {b : Branch} {i n : Nat} {cs : List (Name × Nat)}
    (ht : t ∈ tables ctx s k i n cs) (hb : b ∈ t.rules) : ValidRule ctx s k t b := by
  unfold tables at ht
  split at ht
  · cases ht
  obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp ht
  dsimp only at hj
  split at hj <;> try contradiction
  cases hj
  obtain ⟨⟨c,m⟩,_,he⟩ := List.mem_filterMap.mp hb
  rw [branch?,guarded] at he
  simp only [obind] at he
  obtain ⟨hm,h,hh,he⟩ := he
  split at he <;> try contradiction
  rw [obind] at he
  obtain ⟨is,hi,he⟩ := he
  cases he
  exact ⟨hm,_,hh,hi⟩

theorem detect_ok {t : Table} {b : Branch} (ht : t ∈ detect ctx s k) (hb : b ∈ t.rules) :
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

open Machine Soundness
namespace Scan
open Derive
variable {ctx : Context} {σ : Nat → Spec.Term} {t u v : Spec.Term}
  {i j n : Nat} {f g x : Cell} {p q : Pattern} {r : Plan}

theorem Reduces.trans (h : Reduces ctx t u) (k : Reduces ctx u v) : Reduces ctx t v :=
  fun _ hw => h _ (k _ hw)

theorem reduce_jump {c : Case} (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (h : run ctx.env ctx.maxBytes c p = some (.jump q)) :
    Reduces ctx (fill σ p) (fill σ q) := fun _ hq => run_ok hs hc h hq

theorem small (h : 8 ≤ ctx.maxBytes) (hn : n ≤ 256) : Spec.numBytes n ≤ ctx.maxBytes := by
  simpa only [Spec.numBytes, ite_eq_left (show n < 2^63 by omega)] using h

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

theorem closed_app (ht : Closed t) (hu : Closed u) : Closed (.app t u) := by
  intro x i; simp [Spec.subst,ht x i,hu x i]

theorem protect_ok (h : Rep ctx x t) (hu : Closed u) (he : Reduces ctx u t) :
    Rep ctx (protect x) u := by
  cases h with
  | demand _ h h' => exact .demand hu h (fun _ hw => he _ (h' _ hw))
  | dead h => exact .demand hu (.dead h) he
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

theorem fresh (p : Pattern) : Fresh (p.replace rename) := by
  intro a b c d t e r k v
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => rfl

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
  unfold Get.check at hd
  split at hd <;> try contradiction
  rw [Bool.and_eq_true] at hd
  apply (Get.loop hg a.closed hd.2 _ xs u.closed v.closed i.closed hfin hu hd.1
    (by intro _ _ _ _ _ _ _ _; rfl)).lift
  exact fun _ h => h.unapp.unapp.unapp

namespace ForallList
open Derive.DecideList Soundness.DecideListProof

theorem loop {a b f l : Spec.Term} {fn arg : Cell} {p q : Pattern} {j : Job} (hg : Correct go)
    (inv : DecideList.step ctx.env ctx.maxBytes p (p.replace update))
    (fp : DecideListProof.Fresh p) (ha : Closed a) (hb : Closed b)
    (hf : Rep ctx fn f) (hx : Rep ctx arg l)
    (first : DecideList.step ctx.env ctx.maxBytes q (p.replace update))
    (fq : DecideListProof.Fresh q) (n : Nat)
    (done : ∀ b', DecideListProof.Returns ctx (fill (slots a b f .stuck l) q) b' →
      Graph.Returns ctx j (answer b')) :
    Ens (allList go fn n arg) (Graph.Returns ctx j) := by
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
    apply (hg.applyCell hf (.cons hh .nil)).bind
    intro v hv
    split <;> try exact .bad
    obtain ⟨_,h,hval⟩ := hv (by intro eq; cases eq)
    have hav := Gives.step (t := Spec.Term.app f x) hval
    cases h; rename_i h; cases h; rename_i bit fs
    split <;> try exact .bad
    rename_i info he'
    split <;> try exact .bad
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
    split <;> try exact .bad
    · apply ih ht' inv fp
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
        · exact ⟨_,proj _ rfl,fun _ => rfl⟩
      apply DecideListProof.result_ok (hs pf hpf) hcase
      cases r <;> assumption
    · apply Ens.pure
      apply done
      rw [← fq a b f l x t .stuck]
      refine DecideListProof.result_ok (hs .stuck (fun _ _ => rfl)) ?_ hfals
      intro d h
      simp [test] at h
      rcases h with rfl | rfl
      · exact ⟨_,hlist,fun _ => rfl⟩
      · exact ⟨_,proj _ rfl,fun _ => rfl⟩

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
  refine loop hg hd.1.2 (DecideListProof.fresh _) a.closed b.closed f xs hd.1.1
    (by intro _ _ _ _ _ _ _; rfl) _ ?_
  rintro r ⟨pf,hpf,h⟩
  have hb : Rep ctx (.ref (.decl (boolName r) 0) [] (packed (boolName r).hash 0))
      (.const (boolName r) 0) :=
    .ref (e := .const _ []) (σ := fun _ => .stuck) (by intro _ _ _; rfl) (by simp)
  exact fun _ => ⟨_, .ctor (.cons hb (.cons (.dead hpf) .nil)),h.unapp.unapp.unapp.unapp⟩

end ForallList

namespace Pair

variable {l r : Name} {σ : Nat → Spec.Term} {i j : Nat} {p q : Pattern} {c : Case} {b : Bool}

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

theorem extend (a : Assumption) (ha : holds ctx σ [a]) (hc : holds ctx σ c) :
    holds ctx σ (a :: c) := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · exact ha _ (by simp [h])
  · exact hc _ h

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
variable {ctx : Context} {v : V} {w : Spec.Value} {r : LBool}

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
  have he := (Correct.body (correct ctx 8192) e .nil (initial ctx steps) (.initial ctx steps)).2
  obtain ⟨w,hw,k,hk⟩ := he (by intro eq; apply hr; rw [← h,eq]; rfl)
  refine ⟨k,?_⟩
  simp only [Spec.evalBool,hc,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  have hg : Spec.eval env maxBytes k (Spec.term e) [] = some w := hk k (Nat.le_refl k)
  rw [hg, observe_ok hw]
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
  have he := (Correct.body (correct ctx 8192) e .nil (initial ctx steps w) (.initial ctx steps w)).2
  split at h
  rename_i v st hst
  rw [hst] at he
  dsimp only at he
  split at h <;> try contradiction
  have hv : observe v = r := Option.some.inj h
  obtain ⟨a,ha,k,hk⟩ := he (by intro eq; apply hr; rw [← hv,eq]; rfl)
  refine ⟨k,?_⟩
  simp only [Spec.evalBool,hc,Bool.or_self,Bool.false_eq_true,↓reduceIte]
  have hg : Spec.eval env maxBytes k (Spec.term e) [] = some a := hk k (Nat.le_refl k)
  rw [hg, observe_ok ha]
  exact hv

end Lean.Kernel.Nbe.Graph
