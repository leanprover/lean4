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
import all Lean.Kernel.Nbe.PArray
import all Lean.Kernel.Nbe.PArrayProofs
import all Lean.Kernel.Nbe.ArrayOps
import all Lean.Kernel.Nbe.ArrayOpsProofs
import all Lean.Kernel.Nbe.ByteEq
import all Lean.Kernel.Nbe.Derive
import all Lean.Declaration
import all Lean.Expr
import Init.Data.List.Find
import Init.Data.List.Range
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.TakeDrop
import Init.Data.Option.Lemmas
import Init.ByCases
import Init.Data.Nat.Mod

/-!
A cached value represents the result for every substitution represented by
the key. The proof uses the live-variable mask to transfer the substitution
between matching keys. Machine operations share the table only when
they use the same interpretation of labels.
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

def Signed (ctx : Context) (t : Spec.Term) (s : Name) (n : Nat) :=
  Closed t ∧ ∃ x, Closed x ∧ Gives (call ctx x []) (.nat n) ∧ Gives (call ctx t []) (.ctor s [x])

def Components (ctx : Context) : List Spec.Term → List (Name × Nat) → Prop
  | [], [] => True
  | t::ts, (s,n)::fs => Signed ctx t s n ∧ Components ctx ts fs
  | _, _ => False

def Fact.Holds (ctx : Context) (t : Spec.Term) : Fact → Prop
  | .signed s n => Signed ctx t s n
  | .tuple s fs => ∃ ts, Components ctx ts fs ∧ Gives (call ctx t []) (.ctor s ts)
  | .pair i j => ∃ a b, Index ctx a i ∧ Index ctx b j ∧ Gives (call ctx t []) (.ctor ``Prod.mk [a,b])
  | .more => More ctx t
  | .picked z => Picked ctx (call ctx t []) z
  | .negative => Gives (call ctx t []) (.ctor ``Bool.false [])
  | .reject => ∃ b p, Closed b ∧ Closed p ∧ Gives (call ctx t []) (.ctor ``Decidable.intro [b,p]) ∧
      Gives (call ctx b []) (.ctor ``Bool.false [])
  | .always => ∀ x, Closed x → Decided ctx (call ctx t [x])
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

theorem delay_ok {e : Expr} (hs : ∀ i, Closed (σ i)) (hb : Bound ctx (compile e).free xs σ)
    (fuel depth : Nat := 0) : Rep ctx (delay (compile e) xs fuel depth) (Spec.read e 0 σ) := by
  generalize he : compile e = c at hb ⊢
  cases c with
  | var i =>
    have hv : Spec.read e 0 σ = σ i := by
      clear hb
      induction e with
      | mdata _ _ ih => exact ih he
      | lit l => cases l <;> cases he
      | app | letE => rw [compile] at he; repeat' first | contradiction | split at he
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
      | app | letE => rw [compile] at he; repeat' first | contradiction | split at he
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

inductive Normal (ctx : Context) (t : Spec.Term) : Cell → Prop where
  | dead : Normal ctx t .dead
  | tuple {s fs} : Fact.Holds ctx t (.tuple s fs) → Normal ctx t (.fact (.tuple s fs))

def Arrays.View.Represents (ctx : Context) (v : Arrays.View) (t : Spec.Term) :=
  ∃ xs, v.data.Models xs ∧ ArrayOps.Spine ctx (Rep ctx) xs v.rest t

def Arrays.View.ArrayRep (ctx : Context) (v : Arrays.View) (t : Spec.Term) :=
  ∃ u, Gives (call ctx t []) (.ctor ``Array.mk [u]) ∧ v.Represents ctx u

def Slot.Valid (ctx : Context) : Slot → Prop
  | .view a v => ∀ t, Rep ctx a t → v.ArrayRep ctx t
  | .empty => True
  | .scalar c k o => ∀ t, Rep ctx (.ref c (Walk.decode 16 k) 0) t → ∀ z, o = some z →
      Returns ctx (call ctx t []) (Grid.enc z)
  | .tuple c k v => ∀ t, Rep ctx (.ref c (Walk.decode 16 k) 0) t → Normal ctx t v
  | .numPair s x y v => ∀ a b, Rep ctx (signed x) a → Rep ctx (signed y) b →
      Returns ctx (call ctx (.const s 0) [a,b]) v
  | .node c k v => ∀ t, Rep ctx (.ref c (Walk.decode 16 k) 0) t → Returns ctx (call ctx t []) v
  | .key a v => ∀ t, Rep ctx a t → Returns ctx (call ctx t []) v
  | .sameData x y => ∀ t u, Rep ctx x t → Rep ctx y u → Checked ctx Spec.maxDataChecks [t] [u] true
  | .row eq z f n bs => Scan.Mask ctx eq z f 0 n bs
  | .grid s xs d => ∀ v, ctx.env.find? s = some (.defnInfo v) →
      Grid.Body ctx xs v.value.getLambdaBody d

def Valid (s : S ctx) := ∀ (i : Nat) (a : Slot), s.memo.get? i = some a → Slot.Valid ctx a

theorem Valid.initial (ctx : Context) (n : Nat) (watch := Watch.none) : Valid (Graph.initial ctx n watch) := by
  intro i a h
  have empty (k : Nat) (he : (Bank.empty k Slot.empty).get? i = some a) : a = .empty := by
    unfold Bank.empty at he
    split at he
    · simp [Bank.get?] at he
    · simp only [Bank.get?, Array.getElem?_replicate] at he
      split at he <;> try contradiction
      simp only [Option.bind_some, Array.getElem?_replicate] at he
      split at he <;> cases he
      rfl
  rw [empty _ h]
  exact True.intro


end

-- A batch may use its own assignment of symbolic strings. Its private
-- memo table cannot be reused by an ordinary machine instruction.
def MemoValid (ctx : Machine.Context) (memo : Bank Slot) : Prop :=
  letI : Labels := ⟨#[], by simp⟩
  ∀ i a, memo.get? i = some a → Slot.Valid ctx a

theorem MemoValid.empty (ctx : Machine.Context) : MemoValid ctx ⟨#[]⟩ := by
  intro i a h
  simp [Bank.get?] at h

end Lean.Kernel.Nbe.Graph
