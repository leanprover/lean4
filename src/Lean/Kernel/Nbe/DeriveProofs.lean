/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Init.ByCases
import Init.Data.List.Find
import Init.Data.List.Range
import Init.Data.List.TakeDrop
import all Lean.Declaration
import Init.Data.Option.Lemmas
import Init.Data.List.Nat.TakeDrop
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.SpecProofs
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Derive

/-!
Symbolic execution is valid under any closed substitution of the holes
satisfying the stated case assumptions. Successful executions need only give
the same answer at sufficiently large fuel.
-/

namespace Lean.Kernel.Nbe.Soundness

open Machine

def Closed (t : Spec.Term) := ∀ x d, Spec.subst t x d = t

abbrev Job := Nat → Option Spec.Value

def Gives (j : Job) (b : Spec.Value) := ∃ k, ∀ n ≥ k, j n = some b

abbrev call (ctx : Context) (t : Spec.Term) (args : List Spec.Term) : Job :=
  fun n => Spec.eval ctx.env ctx.maxBytes n t args


open Derive

variable {ctx : Context} {σ : Nat → Spec.Term} {p : Pattern}
  {t : Spec.Term} {ts : List Spec.Term} {v : Spec.Value} {c : Case} {h : Head}

def fill (σ : Nat → Spec.Term) : Pattern → Spec.Term
  | .hole i => σ i
  | .var i => .var i
  | .app f x => .app (fill σ f) (fill σ x)
  | .lam b => .lam (fill σ b)
  | .letE a b => .letE (fill σ a) (fill σ b)
  | .pi dep a b => .pi dep (fill σ a) (fill σ b)
  | .const n k => .const n k
  | .lit v => .lit v
  | .proj s i e => .proj s i (fill σ e)
  | .byteList b i => .byteList b i
  | .stuck => .stuck

theorem fill_quote (σ : Nat → Spec.Term) (t : Spec.Term) :
    fill σ (quoteTerm t) = t := by
  induction t <;> simp_all [quoteTerm, fill]

theorem fill_replace (σ : Nat → Spec.Term) (f : Nat → Pattern) (p : Pattern) :
    fill σ (p.replace f) = fill (fun i => fill σ (f i)) p := by
  induction p <;> simp_all [Pattern.replace, fill]

theorem fill_subst (hs : ∀ i, Closed (σ i)) (x : Pattern) (d : Nat) (p : Pattern) :
    fill σ (Pattern.subst x d p) = Spec.subst (fill σ p) (fill σ x) d := by
  induction p generalizing d <;> simp [Pattern.subst, fill, Spec.subst, *, hs _ _ _]
  split <;> rfl

theorem fill_closed (hs : ∀ i, Closed (σ i)) (hp : p.bounded 0) : Closed (fill σ p) := by
  suffices ∀ d k x, d ≤ k → p.bounded d → Spec.subst (fill σ p) x k = fill σ p from
    fun x k => this 0 k x (Nat.zero_le _) hp
  clear hp
  induction p <;> intro d k x hk hb <;> simp only [Pattern.bounded, Bool.and_eq_true,
    decide_eq_true_eq] at hb <;> simp only [fill, Spec.subst]
  case hole => exact hs _ _ _
  case var i => simp [show i ≠ k by omega]
  case app ih ig => rw [ih _ _ _ hk hb.1, ig _ _ _ hk hb.2]
  case lam ih => rw [ih _ _ _ (Nat.succ_le_succ hk) hb]
  case letE | pi =>
    rename_i ih ig
    rw [ih _ _ _ hk hb.1, ig _ _ _ (Nat.succ_le_succ hk) hb.2]
  case proj ih => rw [ih _ _ _ hk hb]

def job (ctx : Context) (σ : Nat → Spec.Term) : Head → Job
  | .apply name k args => call ctx (.const name k) (args.map (fill σ))
  | .op name args => call ctx (.const name 0) (args.map (fill σ))
  | .test .. => fun _ => none
  | .successor => call ctx (.const ``Nat.succ 0) [σ 7]
  | .binary name => fun n =>
    Spec.constant ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) name 0 [σ 4, σ 5]
  | .num n => fun _ => some (.nat n)
  | .inc x => fun n => do
    let .nat a ← call ctx (fill σ x) [] n | none
    Spec.numeral ctx.maxBytes (a + 1)
  | .jump x => call ctx (fill σ x) []
  | .call i args => call ctx (σ i) (args.map (fill σ))
  | .ctor n fs => fun _ => some (.ctor n (fs.map (fill σ)))

-- Literal strings and byte arrays are exposed only at the corresponding
-- recursors. The symbolic rule selector checks these two side conditions.
def shape (ind : InductiveVal) : Spec.Value → Option (Name × List Spec.Term)
  | .str s => some (``String.ofByteArray,
      [.lit (.byteArrayVal s.toUTF8), .proj ``String 1 (.lit (.strVal s))])
  | .bytes b => some (``ByteArray.mk, [.proj ``ByteArray 0 (.lit (.byteArrayVal b))])
  | v => Spec.unpack ind v

theorem shape_ok {ind : InductiveVal} {n : Name}
    (h : shape ind v = some (n, ts))
    (hs : n != ``String.ofByteArray || (ind.hasEta && ind.name == ``String))
    (hb : n != ``ByteArray.mk || (ind.hasEta && ind.name == ``ByteArray)) :
    Spec.unpack ind v = some (n, ts) := by
  cases v <;> try exact h
  · cases h; simp only [bne_self_eq_false, Bool.false_or] at hs; simp [Spec.unpack, hs]
  · cases h; simp only [bne_self_eq_false, Bool.false_or] at hb; simp [Spec.unpack, hb]

def holds (ctx : Context) (σ : Nat → Spec.Term) (c : Case) :=
  ∀ a ∈ c, ∃ v, Gives (job ctx σ a.head) v ∧
    ∀ ind, shape ind v = some (a.name, a.fields.map (fill σ))

theorem expose_ok (hc : holds ctx σ c) {n : Name} {fs : List Pattern}
    (he : expose c h = some (n, fs)) :
    ∃ v, Gives (job ctx σ h) v ∧ ∀ ind, shape ind v = some (n, fs.map (fill σ)) := by
  unfold expose at he
  split at he
  · cases he; exact ⟨_,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · rw [Option.map_eq_some_iff] at he
    obtain ⟨a,ha,eq⟩ := he
    have e := List.find?_some ha
    simp only [decide_eq_true_eq] at e
    cases eq
    rw [e]
    exact hc a (List.mem_of_find?_eq_some ha)

theorem Gives.step (g : Gives (fun n =>
    Spec.step ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) t ts) v) :
    Gives (call ctx t ts) v := by
  obtain ⟨k, hk⟩ := g
  refine ⟨k+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact hk n (by omega)

theorem guarded {α} {p : Prop} [Decidable p] {f : Unit → Option α} {x : α} :
    (guard p >>= f) = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [guard, h, failure, Option.bind]

theorem obind {α β} {a : Option α} {f : α → Option β} {x : β} :
    (a >>= f) = some x ↔ ∃ y, a = some y ∧ f y = some x :=
  Option.bind_eq_some_iff

theorem Gives.unapp {x : Spec.Term} (h : Gives (call ctx (.app t x) ts) v) :
    Gives (call ctx t (x::ts)) v := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, fun n hn => hi (n+1) (by omega)⟩

theorem jump_ok (p : Pattern) (ps : List Pattern) (ts : List Spec.Term)
    (h : Gives (call ctx (fill σ (ps.foldl .app p)) ts) v) :
    Gives (call ctx (fill σ p) (ps.map (fill σ) ++ ts)) v := by
  induction ps generalizing p with
  | nil => exact h
  | cons a ps ih =>
    have g := ih (.app p a) h
    simp only [fill] at g
    exact g.unapp

theorem Gives.project {s : Name} {i : Nat} {x y : Spec.Term}
    (h : Gives (call ctx (.proj s i x) ts) v)
    (hy : ∀ b, Gives (call ctx x []) b → Gives (call ctx y []) b) :
    Gives (call ctx (.proj s i y) ts) v := by
  obtain ⟨k, hk⟩ := h
  have he := hk (k+1) (Nat.le_succ _)
  simp only [call, Spec.eval, Spec.step] at he
  obtain ⟨b,hb,_⟩ := Option.bind_eq_some_iff.mp he
  have hx : Gives (call ctx x []) b :=
    ⟨k, fun _ le => Spec.eval_mono _ _ le _ _ hb⟩
  obtain ⟨m, hm⟩ := hy b hx
  apply Gives.step
  refine ⟨max k m, fun n hn => ?_⟩
  have e := hk (n+1) (by omega)
  simp only [call, Spec.eval, Spec.step] at e
  simp only [call] at hm
  rw [Spec.eval_mono _ _ (show k ≤ n by omega) _ _ hb] at e
  simp only [Spec.step, hm n (by omega)]
  exact e

def push (σ : Nat → Spec.Term) (x : Spec.Term) : Nat → Spec.Term
  | 0 => x
  | i+1 => σ i

theorem read_closed (e : Expr) (σ : Nat → Spec.Term) (h : ∀ i, Closed (σ i)) :
    Closed (Spec.read e 0 σ) := by
  suffices ∀ d k x, d ≤ k → Spec.subst (Spec.read e d σ) x k = Spec.read e d σ from
    fun x k => this 0 k x (Nat.zero_le _)
  induction e <;> intro d k x hk <;> simp only [Spec.read, Spec.subst]
  case bvar i =>
    split
    · simp [Spec.subst, show i ≠ k by omega]
    · exact h _ _ _
  all_goals simp_all [Nat.succ_le_succ hk]

theorem read_push (e : Expr) (σ : Nat → Spec.Term) (h : ∀ i, Closed (σ i))
    (x : Spec.Term) (d : Nat) :
    Spec.subst (Spec.read e (d+1) σ) x d = Spec.read e d (push σ x) := by
  induction e generalizing d <;> simp only [Spec.read, Spec.subst]
  case bvar i =>
    by_cases h₁ : i < d
    · simp [h₁, show i < d+1 by omega, Spec.subst, show i ≠ d by omega]
    by_cases h₂ : i = d
    · subst i; simp [Spec.subst, push]
    · simp only [ite_eq_right h₁, ite_eq_right (show ¬i < d+1 by omega), h _ x d]
      conv => rhs; rw [show i - d = i - (d+1) + 1 by omega, push]
  all_goals simp_all

def binding (σ : Nat → Spec.Term) (xs : List Pattern) (i : Nat) :=
  fill σ ((xs[i]?).getD .stuck)

theorem binding_cons (σ : Nat → Spec.Term) (x : Pattern) (xs : List Pattern) :
    binding σ (x::xs) = push (binding σ xs) (fill σ x) := by
  funext i
  cases i <;> simp [binding, push]

theorem fill_raw (σ : Nat → Spec.Term) (xs : List Pattern) (d : Nat) (e : Expr) :
    fill σ (raw xs d e) = Spec.read e d (binding σ xs) := by
  induction e generalizing d <;> simp_all [raw, fill, Spec.read]
  split <;> rfl

theorem batch_ok (hs : ∀ i, Closed (σ i)) {xs : List Pattern}
    (hx : ∀ i, Closed (binding σ xs i)) (e : Expr) (args : List Pattern)
    (h : Gives (call ctx (fill σ (batch xs e args).1) ((batch xs e args).2.map (fill σ))) v) :
    Gives (call ctx (Spec.read e 0 (binding σ xs)) (args.map (fill σ))) v := by
  induction args generalizing e xs with
  | nil =>
    cases e <;> simp only [batch, fill_raw] at h <;> exact h
  | cons x ys ih =>
    cases e <;> try (simp only [batch, fill_raw] at h; exact h)
    rename_i _ _ b _
    have step : Gives (call ctx (Spec.read b 0 (binding σ (x::xs))) (ys.map (fill σ))) v →
        Gives (call ctx (.lam (Spec.read b 1 (binding σ xs))) (fill σ x :: ys.map (fill σ))) v := by
      intro g
      apply Gives.step
      simp only [Spec.step, read_push b _ hx, ← binding_cons]
      exact g
    simp only [batch] at h
    split at h
    · simp only [fill_raw] at h; exact step h
    split at h
    · rename_i hclosed
      apply step
      refine ih ?_ b h
      rw [binding_cons]
      intro i
      cases i with
      | zero => rw [Bool.and_eq_true] at hclosed; exact fill_closed hs hclosed.2
      | succ i => exact hx i
    · simp only [fill_raw] at h; exact h

theorem batch_nil (hs : ∀ i, Closed (σ i)) (e : Expr) (args : List Pattern)
    (h : Gives (call ctx (fill σ (batch [] e args).1) ((batch [] e args).2.map (fill σ))) v) :
    Gives (call ctx (Spec.term e) (args.map (fill σ))) v := by
  have g := batch_ok hs (xs := []) (fun i => by simp [binding,fill]; intro _ _; rfl) e args h
  simpa only [Spec.term, show binding σ [] = fun _ => .stuck by funext i; simp [binding,fill]] using g

theorem foldOp_eq {op : Nat → Nat → Option Spec.Value} {ground : Bool} {name : Name} {k : Nat}
    (h : foldOp ctx.maxBytes ground name k = some op) :
    Spec.primitive? ctx.env ctx.maxBytes name k = some (Spec.binary op) := by
  unfold foldOp at h
  split at h <;> try contradiction
  rename_i g
  simp at g
  obtain ⟨_,rfl⟩ := g
  split at h <;> try contradiction
  all_goals cases h; rfl

theorem groundHead_ok {x : Spec.Value} (he : groundHead x = some h)
    (ok : Gives (job ctx σ h) v) : x = v := by
  obtain ⟨i,hi⟩ := ok
  specialize hi i (Nat.le_refl _)
  unfold groundHead at he
  split at he <;> try contradiction
  all_goals cases he; exact Option.some.inj hi

theorem reduce_ok {logic ground : Bool} (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    {n : Nat} {left rest : Budget} {ps : List Pattern}
    (he : reduceWith logic ctx.env ctx.maxBytes c ground n left p ps = some (h,rest))
    (ok : Gives (job ctx σ h) v) :
    Gives (call ctx (fill σ p) (ps.map (fill σ))) v := by
  induction n generalizing p ps left h rest v with
  | zero => simp [reduceWith] at he
  | succ n ih =>
    obtain ⟨left,reads⟩ := left
    cases left with
    | zero => simp [reduceWith] at he
    | succ left =>
      cases p <;> (try simp only [reduceWith] at he) <;> try contradiction
      case hole => cases he; exact ok
      case app => exact .step (ih he ok)
      case lam b =>
        cases ps with
        | nil => contradiction
        | cons x xs =>
          rw [reduceWith, guarded] at he
          apply Gives.step
          have g := ih he.2 ok
          rw [fill_subst hs] at g
          exact g
      case letE =>
        rw [guarded] at he
        apply Gives.step
        have g := ih he.2 ok
        rw [fill_subst hs] at g
        exact g
      case lit l =>
        cases l <;> cases ps <;> simp only [reduceWith] at he <;> try contradiction
        cases he
        exact .step ok
      case proj s i e =>
        split at he
        · cases he
          simpa using jump_ok (σ := σ) (ctx := ctx) (v := v) (.proj s i e) ps [] ok
        rw [obind] at he
        obtain ⟨⟨a,⟨k,rs⟩⟩,hr,he⟩ := he
        cases a <;> try contradiction
        case test =>
          cases he
          obtain ⟨i,hi⟩ := ok
          exact nomatch hi i (Nat.le_refl i)
        case jump t =>
          cases he
          have hg := jump_ok (σ := σ) (ctx := ctx) (v := v) (.proj s i t) ps [] ok
          rw [List.append_nil, fill] at hg
          exact hg.project fun _ h => ih hr h
        rename_i m fs
        simp only [obind] at he
        obtain ⟨ctor,hi,he⟩ := he
        cases ctor <;> try contradiction
        rename_i info
        rw [guarded] at he
        obtain ⟨ht, he⟩ := he
        rw [obind] at he
        obtain ⟨f, hf, he⟩ := he
        obtain ⟨l, hl⟩ := ih (v := .ctor m (fs.map (fill σ))) hr ⟨0,fun _ _ => rfl⟩
        have sel : Gives (call ctx (fill σ f) (ps.map (fill σ))) v := by
          split at he
          · cases he
            simpa using jump_ok (σ := σ) (ctx := ctx) (v := v) f ps [] ok
          · exact ih he ok
        obtain ⟨r, hg⟩ := sel
        apply Gives.step
        refine ⟨max l r, fun n hn => ?_⟩
        simp only [call, List.map_nil] at hl hg
        simp [fill, Spec.step, hl n (by omega), Spec.project, hi, guard, ht, List.getElem?_map,
          hf, hg n (by omega)]
      case const name k =>
        split at he
        · rename_i hf
          simp at hf
          obtain ⟨⟨_,rfl⟩,rfl⟩ := hf
          split at he <;> try contradiction
          rw [obind] at he
          obtain ⟨⟨a,u⟩,ha,he⟩ := he
          cases a <;> try contradiction
          rename_i a
          simp only [guarded, Bool.and_eq_true, decide_eq_true_eq, pure, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨⟨_,hlimit⟩,rfl,rfl⟩ := he
          obtain ⟨i,hi⟩ := ih (v := .nat a) ha ⟨0,fun _ _ => rfl⟩
          obtain ⟨j,hj⟩ := ok
          cases Option.some.inj (hj j (Nat.le_refl j) : some (.nat (a+1) : Spec.Value) = some v)
          refine .step ⟨i,fun m hm => ?_⟩
          simp only [call, List.map_nil] at hi
          simp [fill, Spec.step, Spec.constant, Spec.primitive?, Spec.numeral, hlimit,
            hi m hm, bind, Option.bind]
        split at he
        · rename_i op hop
          split at he <;> try contradiction
          rename_i x y
          rw [obind] at he
          obtain ⟨⟨a,u⟩,ha,he⟩ := he
          cases a <;> try contradiction
          rename_i a
          rw [obind] at he
          obtain ⟨⟨b,t⟩,hb,he⟩ := he
          cases b <;> try contradiction
          rename_i b
          simp only [obind, pure, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨_,_,z,hz,g,hg,rfl,rfl⟩ := he
          cases groundHead_ok hg ok
          obtain ⟨i,hi⟩ := ih (v := .nat a) ha ⟨0,fun _ _ => rfl⟩
          obtain ⟨j,hj⟩ := ih (v := .nat b) hb ⟨0,fun _ _ => rfl⟩
          refine .step ⟨max i j,fun m hm => ?_⟩
          simp only [call, List.map_nil] at hi hj
          simp [fill, Spec.step, Spec.constant, foldOp_eq hop, Spec.binary, bind, Option.bind,
            hi m (by omega), hj m (by omega), hz]
        split at he
        · rename_i h
          simp at h
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
          cases he
          exact ok
        rename_i hn
        clear hn
        split at he
        · rename_i h
          simp at h
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
          cases he
          exact .step ok
        rename_i hn
        clear hn
        split at he
        · cases he
          simpa using jump_ok (σ := σ) (ctx := ctx) (v := v) (.const name k) ps [] ok
        rename_i hn
        clear hn
        split at he
        · cases he; exact ok
        rename_i hn
        clear hn
        split at he
        · rename_i h
          simp at h
          obtain ⟨rfl,rfl⟩ := h
          cases he
          exact .step ok
        rename_i hn
        clear hn
        split at he
        · rename_i hnk
          simp at hnk
          obtain ⟨rfl,rfl⟩ := hnk
          split at he <;> try contradiction
          rename_i x y
          rw [obind] at he
          obtain ⟨⟨a,⟨l,rs⟩⟩,hr,he⟩ := he
          split at he
          case h_2 => cases he; exact ok
          rename_i eq
          cases eq
          cases he
          obtain ⟨i,hi⟩ := ih (v := .nat 1) hr ⟨0,fun _ _ => rfl⟩
          obtain ⟨j,hj⟩ := ok
          apply Gives.step
          refine ⟨max i j, fun k hk => ?_⟩
          have hg := hj k (by omega)
          have hy := hi k (by omega)
          change Spec.binary (fun a b => Spec.numeral ctx.maxBytes (a+b))
            (Spec.eval ctx.env ctx.maxBytes k) [fill σ x, fill σ y] = _
          simp only [call, List.map_nil] at hy
          simp only [Spec.binary, hy, bind, Option.bind]
          exact hg
        split at he
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have hk := h.1
          subst k
          cases he
          exact ok
        rw [guarded] at he
        obtain ⟨hp, he⟩ := he
        simp only [Option.isNone_iff_eq_none] at hp
        rw [obind] at he
        obtain ⟨info, hi, he⟩ := he
        rw [guarded] at he
        obtain ⟨hk,he⟩ := he
        apply Gives.step
        simp only [fill, Spec.step, Spec.constant, hp, hi, bind, Option.bind, guard, hk, ↓reduceIte, pure]
        cases info <;> try contradiction
        case defnInfo d =>
          simp only [guarded] at he
          have g := batch_nil hs d.value ps (ih he.2.2 ok)
          simp only [he.1, ↓reduceIte]
          exact g
        case ctorInfo d =>
          simp only [guarded, beq_iff_eq, pure, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨hl, rfl, rfl⟩ := he
          simp only [List.length_map, hl, beq_self_eq_true, ↓reduceIte, ← List.map_drop]
          exact ok
        case recInfo r =>
          simp only [obind] at he
          obtain ⟨major,hm,ci,hind,he⟩ := he
          cases ci <;> try contradiction
          rename_i ind
          dsimp only at he
          split at he <;> try contradiction
          rename_i u hu
          rw [guarded] at he
          obtain ⟨hg, he⟩ := he
          simp only [obind] at he
          obtain ⟨⟨a,⟨k,rs⟩⟩,hr,he⟩ := he
          split at he
          case h_2 =>
            split at he <;> try contradiction
            all_goals
              cases he
              obtain ⟨i,hi⟩ := ok
              exact nomatch hi i (Nat.le_refl i)
          rename_i m fs ha
          rw [guarded, guarded] at he
          obtain ⟨hstr,hbytes,he⟩ := he
          simp only [obind] at he
          obtain ⟨rule,hrule,_,hf,_,_,he⟩ := he
          have hf' : rule.nfields = fs.length := by
            simp [guard, beq_iff_eq, failure] at hf
            exact hf
          obtain ⟨v,hv,shape⟩ := expose_ok hc ha
          have huv := shape_ok (shape ind) hstr hbytes
          obtain ⟨l, hl⟩ := ih hr hv
          obtain ⟨r', hb⟩ := batch_nil hs rule.rhs
            (ps.take r.getFirstIndexIdx ++ fs ++ ps.drop (r.getMajorIdx + 1)) (ih he ok)
          refine ⟨max l r', fun i hle => ?_⟩
          simp only [call, List.map_nil, List.map_append, List.map_take, List.map_drop] at hl hb
          change Spec.recursor _ _ _ _ = _
          simp only [Spec.recursor, List.getElem?_map, hm, Option.map_some, hind, hu, hg, guard,
            ↓reduceIte, bind, Option.bind, pure, hl i (by omega), huv, Spec.branch, hrule,
            List.length_map, hf', beq_self_eq_true, hb i (by omega)]


theorem run_ok (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ c)
    (he : run ctx.env ctx.maxBytes c p = some h) (ok : Gives (job ctx σ h) v) :
    Gives (call ctx (fill σ p) []) v := by
  rw [run_eq, Option.map_eq_some_iff] at he
  obtain ⟨⟨h,b⟩,he,rfl⟩ := he
  simp only [trace, obind] at he
  obtain ⟨⟨a,⟨k,rs⟩⟩,hr,he⟩ := he
  have hh : (a, Budget.mk k rs) = (h,b) := by
    cases a <;> try exact Option.some.inj he
    all_goals simp only [guarded, pure, Option.some.injEq] at he; exact he.2
  cases hh
  exact reduce_ok hs hc hr ok

def slots (a b f z xs : Spec.Term) (x t y : Spec.Term := .stuck) : Nat → Spec.Term
  | 0 => a
  | 1 => b
  | 2 => f
  | 3 => z
  | 4 => xs
  | 5 => x
  | 6 => t
  | 7 => y
  | _ => .stuck

theorem slots_closed {a b f z xs x t : Spec.Term} (ha : Closed a) (hb : Closed b)
    (hf : Closed f) (hz : Closed z) (hs : Closed xs) (hx : Closed x) (ht : Closed t)
    (y : Spec.Term := .stuck) (hy : Closed y := by intro _ _; rfl) :
    ∀ i, Closed (slots a b f z xs x t y i) := by
  intro i
  unfold slots
  split <;> first | assumption | intro _ _; rfl

def updated (f z x : Spec.Term) : Loop → Spec.Term
  | .foldl => .app (.app f z) x
  | _ => z

def tailPattern (op : Loop) (p : Pattern) := p.replace op.update

structure LoopSpec (ctx : Context) (op : Loop) (body : Pattern) : Prop where
  literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields
  closed : body.bounded 0
  fresh : ∀ a b f z xs x t y,
    fill (slots a b f z xs x t y) body = fill (slots a b f z xs) body
  nil : run ctx.env ctx.maxBytes op.nilCase body = some op.nil
  cons : run ctx.env ctx.maxBytes op.consCase body = some (op.cons (tailPattern op body))
  zero : op.slice → run ctx.env ctx.maxBytes Loop.zeroCase body = some op.zero
  other : op.predicate → run ctx.env ctx.maxBytes op.otherCase body = some (op.other (tailPattern op body))
  skip : op = .filterMap → run ctx.env ctx.maxBytes Loop.skipCase body = some (.jump (tailPattern op body))

theorem tailPattern_eq {op : Loop} (h : LoopSpec ctx op p) (a b f z xs x t y : Spec.Term) :
    fill (slots a b f z xs x t y) (tailPattern op p) =
      fill (slots a b (if op.slice then y else f) (updated f z x op) t) p := by
  rw [tailPattern, fill_replace, ← h.fresh a b (if op.slice then y else f) (updated f z x op) t x t y]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => cases op <;> rfl

theorem detect_ok {name : Name} {arity : Nat} {op : Loop}
    (hd : Loop.detect? ctx.env ctx.maxBytes name arity = some op) :
    Loop.find? name arity = some op ∧
    ∃ body, LoopSpec ctx op body ∧
      run ctx.env ctx.maxBytes op.nilCase op.start = some op.nil ∧
      run ctx.env ctx.maxBytes op.consCase op.start = some (op.cons (tailPattern op body)) ∧
      (op.slice → run ctx.env ctx.maxBytes Loop.zeroCase op.start = some op.zero) ∧
      (op.predicate → run ctx.env ctx.maxBytes op.otherCase op.start = some (op.other (tailPattern op body))) ∧
      (op = .filterMap → run ctx.env ctx.maxBytes Loop.skipCase op.start = some (.jump (tailPattern op body))) := by
  rw [Loop.detect?, obind] at hd
  obtain ⟨op',hf,hd⟩ := hd
  simp only [guarded, pure, Option.some.injEq, Option.isSome_iff_exists] at hd
  obtain ⟨⟨body,hc⟩,rfl⟩ := hd
  rw [Loop.check, obind] at hc
  obtain ⟨step,he,hc⟩ := hc
  rw [obind] at hc
  obtain ⟨t,_,hc⟩ := hc
  simp only [guarded, pure, Option.some.injEq, decide_eq_true_eq] at hc
  obtain ⟨hb,rfl,hn,hn',hs,hk,hk',ho,ho',hz,hz',hl,rfl⟩ := hc
  refine ⟨hf,_,⟨hl,hb,?_,hn',hs,hz',ho',hk'⟩,hn,he,hz,ho,hk⟩
  intro a b f z xs x t' y
  rw [fill_replace, fill_replace]
  simp only [fill]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    split
    · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rfl

def mergeSlots (xs ys n : Spec.Term) (x y xt yt pred : Spec.Term := .stuck) :=
  slots xs ys n x y xt yt pred

def mergeTerm (f : Pattern) (n : Nat) (xs ys : Spec.Term) : Spec.Term :=
  fill (mergeSlots xs ys (.lit (.natVal n))) (Merge.cont f)

structure MergeSpec (ctx : Context) (pairs : Bool) (f : Pattern) : Prop where
  literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields
  closed : f.bounded 0
  fresh : ∀ a b n x y l r k, fill (mergeSlots a b n x y l r k) f = fill (mergeSlots a b n) f
  advance : ∀ a b n x y l r k u v,
    fill (mergeSlots a b n x y l r k) (f.replace Merge.advance) = fill (mergeSlots u v k) f
  step : Merge.step ctx.env ctx.maxBytes pairs (Merge.cont f) f

theorem mergeTerm_closed {pairs : Bool} (spec : MergeSpec ctx pairs p) {xs ys : Spec.Term}
    (n : Nat) (hx : Closed xs) (hy : Closed ys) : Closed (mergeTerm p n xs ys) := by
  apply fill_closed
  · exact slots_closed hx hy (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
  · simp [Merge.cont, Pattern.bounded, spec.closed]

end Lean.Kernel.Nbe.Soundness

namespace Lean.Kernel.Nbe.Soundness
open Machine Derive

def treeSlots (a b m f t : Spec.Term) (n k v l r : Spec.Term := .stuck) : Nat → Spec.Term
  | 0 => a
  | 1 => b
  | 2 => m
  | 3 => f
  | 4 => t
  | 5 => n
  | 6 => k
  | 7 => v
  | 8 => l
  | 9 => r
  | _ => .stuck

theorem tree_closed {a b m f t : Spec.Term} (ha : Closed a) (hb : Closed b) (hm : Closed m)
    (hf : Closed f) (ht : Closed t) : ∀ i, Closed (treeSlots a b m f t .stuck .stuck .stuck .stuck .stuck i) := by
  intro i
  unfold treeSlots
  split <;> first | assumption | intro _ _; rfl

def TreeFresh (p : Pattern) := ∀ a b m f t n k v l r,
  fill (treeSlots a b m f t n k v l r) p = fill (treeSlots a b m f t) p

structure TreeSpec (ctx : Context) (s : TreeRec) (p ih : Pattern) : Prop where
  closed : p.bounded 0
  fresh : TreeFresh p
  table : ih.bounded 0
  pair : run ctx.env ctx.maxBytes [] ih =
    some (.ctor ``PProd.mk [p.replace (TreeRec.use 8),p.replace (TreeRec.use 9)])
  tip : run ctx.env ctx.maxBytes [] (TreeRec.literal s.tip) = some (.ctor s.tip [])
  node : run ctx.env ctx.maxBytes [] s.inner = some (.ctor s.node TreeRec.fields)
  step : TreeRec.step ctx.env ctx.maxBytes s p ih

structure ListRecSpec (ctx : Context) (p : Pattern) : Prop where
  proj : ∃ info, ctx.env.find? ``PProd.mk = some (.ctorInfo info) ∧ info.induct = ``PProd
  closed : p.bounded 0
  fresh : ∀ a b f l x t y, fill (slots a b f .stuck l x t y) p = fill (slots a b f .stuck l) p
  literal : run ctx.env ctx.maxBytes [] Loop.literalCons = some Loop.literalFields
  nil : run ctx.env ctx.maxBytes [] ListRec.nil = some (.ctor ``List.nil [])
  step : ListRec.step ctx.env ctx.maxBytes p (p.replace DecideList.update)

end Lean.Kernel.Nbe.Soundness
