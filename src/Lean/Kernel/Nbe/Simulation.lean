/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.ScalarProofs
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.DeriveProofs
import Init.ByCases
import all Lean.Kernel.Nbe.Basic
import all Lean.Expr  -- unfold mkConst for the expansion of byte array literals
import all Lean.Kernel.Nbe.Number
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.GraphInvariant
import all Lean.Kernel.Nbe.Reduction
import all Lean.Kernel.Nbe.MachineProofs

/-!
Simulation of machine actions by closed terms, and correctness of the primitive operations.

`Related` interprets a closure as a closed term. The substitution lemma `read_push`
justifies extending its local environment. A world assigns each sharing key its
original term, and `Valid` requires a successful substitution run for every cached value.

`simulate` lifts the simulation of individual steps to recursive evaluation by induction on fuel.
We use eventual agreement so that the maximum of two fuel thresholds suffices when
combining two successful computations.
-/

namespace Lean.Kernel.Nbe

open Machine hiding evalBool

namespace Soundness

-- A world records the closed argument allocated at each delay, even after eviction.
structure World where
  ctx : Context
  binding : Nat → Option Spec.Term
instance : CoeFun World (fun _ => Nat → Option Spec.Term) := ⟨World.binding⟩

def Ext (w u : World) := w.ctx = u.ctx ∧ ∀ ⦃k t⦄, w k = some t → u k = some t
def add (w : World) (k : Nat) (t : Spec.Term) : World :=
  ⟨w.ctx, fun i => if i = k then some t else w i⟩

variable {w u z : World} {ctx : Context} {c : Closure} {t : Spec.Term}
  {cs : Args} {ts : List Spec.Term} {v : Value} {b : Spec.Value}

theorem Ext.refl (w : World) : Ext w w := ⟨rfl, fun _ _ h => h⟩
theorem Ext.trans (h : Ext w u) (g : Ext u z) : Ext w z :=
  ⟨h.1.trans g.1, fun _ _ a => g.2 (h.2 a)⟩

theorem Ext.add {k : Nat} (h : w k = none) (t : Spec.Term) : Ext w (add w k t) := by
  refine ⟨rfl, ?_⟩
  intro i x hi
  by_cases e : i = k
  · subst i; simp [h] at hi
  · simp [Soundness.add, e, hi]

theorem read_small_depth {e : Expr} {n : Nat} (h : small n e) (σ : Nat → Spec.Term) (d : Nat) :
    Spec.term e = Spec.read e d σ := by
  induction n generalizing e with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try first | contradiction | rfl
    simp only [small, Bool.and_eq_true] at h
    exact congr (congrArg Spec.Term.app (ih h.1)) (ih h.2)

theorem read_small {e : Expr} {n : Nat} (h : small n e)
    (σ τ : Nat → Spec.Term) : Spec.read e 0 σ = Spec.read e 0 τ :=
  (read_small_depth h σ 0).symm.trans (read_small_depth h τ 0)

def readCall (w : World) : CallTerm → Option Spec.Term
  | .ref i => w i
  | .closed a => some (Spec.term a.expr)
  | .tree a => match a.key with
    | .inl e => some (Spec.term e)
    | .inr k => w k
  | .var i => some (.var i)
  | .const n u => some (.const n u)
  | .nat n => some (.lit (.natVal n))
  | .app f x => return .app (← readCall w f) (← readCall w x)
  | .lam b => return .lam (← readCall w b)

theorem Ext.readCall_eq {p : CallTerm} (g : Ext w u) (h : readCall w p = some t) :
    readCall u p = some t := by
  induction p generalizing t with
  | ref => exact g.2 h
  | tree a =>
    simp only [readCall] at h ⊢
    split at h <;> first | exact h | exact g.2 h
  | app f x ihf ihx =>
    cases hf : readCall w f <;> cases hx : readCall w x <;>
      simp only [readCall, hf, hx, bind, Option.bind] at h <;> try contradiction
    simp only [readCall, ihf hf, ihx hx, bind, Option.bind]
    exact h
  | lam b ih =>
    cases hb : readCall w b <;> simp only [readCall, hb, bind, Option.bind] at h <;> try contradiction
    simp only [readCall, ih hb, bind, Option.bind]
    exact h
  | _ => exact h

def denotation (w : World) : Key → Option Spec.Term
  | .fresh i | .recent i => w i
  | .fixed e _ => some (Spec.term e)
  | .projected p => readCall w p
  | .app f _ x => (denotation w x).map (.app (Spec.term f) ·)

theorem Ext.key {k : Key} (g : Ext w u) (h : denotation w k = some t) :
    denotation u k = some t := by
  induction k generalizing t with
  | fresh | recent => exact g.2 h
  | fixed => exact h
  | projected => exact g.readCall_eq h
  | app f _ x ih =>
    cases hx : denotation w x with
    | none => simp [denotation, hx] at h
    | some a =>
      simp only [denotation, hx] at h
      simpa only [denotation, ih hx] using h

-- Each suspended right operand corresponds to one residual append. Skipping
-- an empty left input may change the term without changing its head value.
inductive Pending (ctx : Context) : List Spec.Term → Spec.Term → Spec.Term → Prop where
  | last {x t} (same : ∀ v, Gives (call ctx x []) v → Gives (call ctx t []) v) :
      Pending ctx [] x t
  | append {a b f y x z t : Spec.Term} {p : Derive.Pattern} {zs}
      (spec : LoopSpec ctx .append p) (ha : Closed a) (hb : Closed b)
      (hf : Closed f) (hy : Closed y) (hz : Closed z)
      (same : ∀ v, Gives (call ctx x []) v → Gives (call ctx y []) v)
      (next : Pending ctx zs (fill (slots a b f z y) p) t) :
      Pending ctx (z::zs) x t

inductive Related (w : World) : Closure → Spec.Term → Prop where
  | expr {e : Expr} {locals : Array Closure} {σ : Nat → Spec.Term}
      (closed : ∀ i, Closed (σ i))
      (bound : ∀ i c, local? locals i = some c → Related w c (σ i)) :
      Related w (.mk e locals) (Spec.read e 0 σ)
  | nat {n} : Related w (.nat n) (.lit (.natVal n.val))
  | known {n : Number} {t : Spec.Term} (hc : Closed t)
      (hg : Gives (call w.ctx t []) (.nat n.val)) : Related w (.known n) t
  | erased {t : Spec.Term} (hc : Closed t) : Related w .erased t
  | bytes {a i} : Related w (.byteList a i) (.byteList a i)
  | selector {f t} {test : Expr → Option Name} (fn : Related w f t)
      (ok : ∀ e n σ, (∀ i, Closed (σ i)) → test e = some n →
        Gives (call w.ctx t [Spec.read e 0 σ]) (.ctor n [])) :
      Related w (.selector f test) t
  | loop {k : Nat} {op : Derive.Loop} {p : Derive.Pattern} {a b f z xs : Spec.Term}
      {fn init arg : Closure}
      (spec : LoopSpec w.ctx op p) (ha : Closed a) (hb : Closed b)
      (hf : Related w fn f) (hz : Related w init z) (hx : Related w arg xs)
      (key : w k = some (fill (slots a b f z xs) p)) :
      Related w (.loop k op fn init arg) (fill (slots a b f z xs) p)
  | nil {t : Spec.Term} (hc : Closed t) (h : Gives (call w.ctx t []) (.ctor ``List.nil [])) :
      Related w .nil t
  | cell {l x t : Spec.Term} {h r : Closure} (hc : Closed l)
      (he : Gives (call w.ctx l []) (.ctor ``List.cons [x,t]))
      (hx : Related w h x) (ht : Related w r t) : Related w (.cell h r) l
  | cursor {x t} {c : Closure} {cs : Args} {ts : List Spec.Term} (hc : Closed t)
      (literal : Derive.run w.ctx.env w.ctx.maxBytes [] Derive.Loop.literalCons = some Derive.Loop.literalFields)
      (pending : Pending w.ctx ts x t) (hx : Related w c x) (len : cs.length = ts.length)
      (each : ∀ (i : Nat) c, cs[i]? = some c → Related w c (ts[i]?.getD .stuck)) :
      Related w (.cursor c cs) t
  | record {name : Name} {t} {cs : Args} {ts : List Spec.Term}
      (hc : Closed t) (he : Gives (call w.ctx t []) (.ctor name ts)) (len : cs.length = ts.length)
      (each : ∀ (i : Nat) c, cs[i]? = some c → Related w c (ts[i]?.getD .stuck)) :
      Related w (.record name cs) t
  | treeIH {k : Nat} {s : Derive.TreeRec} {p ih : Derive.Pattern}
      {a b m f t : Spec.Term} {fn arg : Closure}
      (spec : TreeSpec w.ctx s p ih) (ha : Closed a) (hb : Closed b) (hm : Closed m)
      (hf : Related w fn f) (ht : Related w arg t)
      (key : w k = some (fill (treeSlots a b m f t) p)) :
      Related w (.treeIH k s fn arg) (fill (treeSlots a b m f t) p)
  | listIH {k : Nat} {p : Derive.Pattern} {a b f xs : Spec.Term} {fn arg : Closure}
      (spec : ListRecSpec w.ctx p) (ha : Closed a) (hb : Closed b)
      (hf : Related w fn f) (hx : Related w arg xs)
      (key : w k = some (fill (slots a b f .stuck xs) p)) :
      Related w (.listIH k fn arg) (fill (slots a b f .stuck xs) p)
  | merge {k n : Nat} {pairs : Bool} {p : Derive.Pattern} {xs ys : Spec.Term} {l r : Closure}
      (spec : MergeSpec w.ctx pairs p)
      (left : Related w l xs) (right : Related w r ys)
      (key : w k = some (mergeTerm p n xs ys)) :
      Related w (.merge k pairs n l r) (mergeTerm p n xs ys)
  | shared {k : Nat} {e : Expr} {locals : Array Closure} {t : Spec.Term}
      (key : denotation w (bindingKey k e locals) = some t)
      (nested : ∀ n, denotation w (callKey k e locals n) = some t)
      (body : Related w (.mk e locals) t) : Related w (.thunk k e locals) t

theorem Related.closed (h : Related w c t) : Closed t := by
  induction h with
  | expr hc => exact read_closed _ _ hc
  | erased hc | known hc | nil hc | cell hc | cursor hc | record hc => exact hc
  | treeIH spec ha hb hm _ _ _ ih it => exact fill_closed (tree_closed ha hb hm ih it) spec.closed
  | listIH spec ha hb _ _ _ ih ix =>
    exact fill_closed (slots_closed ha hb ih (fun _ _ => rfl) ix (by intro _ _; rfl) (by intro _ _; rfl)) spec.closed
  | merge spec _ _ _ ih ig => exact mergeTerm_closed spec _ ih ig
  | shared _ _ _ ih | selector _ _ ih => exact ih
  | loop spec ha hb _ _ _ _ ih iz ix =>
    exact fill_closed (slots_closed ha hb ih iz ix (by intro _ _; rfl) (by intro _ _; rfl)) spec.closed
  | _ => intro x d; rfl

theorem Related.ext (h : Related w c t) (g : Ext w u) : Related u c t := by
  induction h with
  | expr hc _ ih => exact .expr hc ih
  | loop spec ha hb _ _ _ key ih iz ix =>
    exact .loop (g.1 ▸ spec) ha hb ih iz ix (g.2 key)
  | erased hc => exact .erased hc
  | known hc h => exact .known hc (g.1 ▸ h)
  | nil hc h => exact .nil hc (g.1 ▸ h)
  | cell hc he _ _ ih ig => exact .cell hc (g.1 ▸ he) ih ig
  | cursor hc lit pend _ len _ ih ie =>
    exact .cursor hc (g.1 ▸ lit) (g.1 ▸ pend) ih len ie
  | record hc he len _ ie => exact .record hc (g.1 ▸ he) len ie
  | treeIH spec ha hb hm _ _ key ih it => exact .treeIH (g.1 ▸ spec) ha hb hm ih it (g.2 key)
  | listIH spec ha hb _ _ key ih ix => exact .listIH (g.1 ▸ spec) ha hb ih ix (g.2 key)
  | merge spec _ _ key ih ig => exact .merge (g.1 ▸ spec) ih ig (g.2 key)
  | selector _ ok ih => exact .selector ih (g.1 ▸ ok)
  | shared key nested _ ih => exact .shared (g.key key) (fun n => g.key (nested n)) ih
  | nat => exact .nat
  | bytes => exact .bytes

theorem baseKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (keyFor id e xs.isEmpty) = some t := by
  unfold keyFor
  split
  · split
    · rename_i h
      cases body
      exact congrArg some (read_small h _ _)
    · exact key
  · exact key

theorem callKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) (n : Nat) : denotation w (callKey id e xs n) = some t := by
  cases n with
  | zero => exact baseKey_eq key body
  | succ n =>
    unfold callKey
    split
    · rename_i f i
      split
      · rename_i hf
        split
        · rename_i k g ys hl
          split <;> try exact key
          cases body with
          | @expr _ _ σ _ bound =>
            cases bound i _ hl with
            | shared _ nested _ =>
              simp only [denotation, nested n, Spec.read, Nat.not_lt_zero, ↓reduceIte,
                Nat.sub_zero, Option.map_some]
              rw [read_small hf σ]
              rfl
        · rename_i g ys hl
          split
          · rename_i hg
            cases body with
            | @expr _ _ σ _ bound =>
              have ht : σ i = Spec.term g := by
                have hr := bound i _ hl
                generalize σ i = t' at hr ⊢
                cases hr
                exact read_small hg _ _
              simp only [denotation, Spec.read, Nat.not_lt_zero, ↓reduceIte,
                Nat.sub_zero, Option.map_some, ht]
              rw [read_small hf σ]
              rfl
          · exact key
        · exact key
      · exact key
    · exact baseKey_eq key body

theorem closeSmall?_eq {xs : Array Closure} {σ : Nat → Spec.Term}
    (bound : ∀ i c, local? xs i = some c → Related w c (σ i)) {n : Nat} {e f : Expr}
    (h : closeSmall? xs n e = some f) : Spec.term f = Spec.read e 0 σ := by
  induction n generalizing e f with
  | zero => contradiction
  | succ n ih =>
    cases e <;> try contradiction
    case app a b =>
      rw [closeSmall?] at h
      cases hb : closeSmall? xs n b <;> rw [hb] at h
      · contradiction
      cases ha : closeSmall? xs n a <;> rw [ha] at h
      · contradiction
      cases h
      exact congr (congrArg Spec.Term.app (ih ha)) (ih hb)
    case bvar i =>
      simp only [closeSmall?] at h
      split at h <;> try contradiction
      all_goals
        rename_i hl
        split at h <;> try contradiction
        rename_i hs
        cases h
        simp only [Spec.read, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        have hr := bound i _ hl
        generalize σ i = t' at hr ⊢
        cases hr
        first
        | exact read_small hs _ _
        | cases ‹Related w (.mk f _) _›; exact read_small hs _ _
    all_goals cases h; rfl

theorem closedCallKey_eq {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (closedCallKey id e xs) = some t := by
  unfold closedCallKey
  repeat' first | exact key | split
  rename_i f hf
  unfold keyFor
  split <;> try exact key
  split <;> try exact key
  cases body with
  | expr _ bound => exact congrArg some (closeSmall?_eq bound hf)

theorem treeArg_eq {x : Expr} {xs : Array Closure} {k : Nat}
    (body : Related w (.mk x xs) t) (hk : w k = some t) :
    readCall w (.tree (treeArg k x)) = some t := by
  by_cases ok : checkTree treeDepth treeBudget x x != 0
  · have hh : (treeArg k x).key = .inl x := ite_eq_left ok
    simp only [readCall, hh]
    cases body
    exact congrArg some (read_small (checkTree_eq ok).1 _ _)
  · have hh : (treeArg k x).key = .inr k := ite_eq_right ok
    simpa only [readCall, hh] using hk

theorem projectCall_eq {recCall : Bool} {xs : Array Closure} {σ : Nat → Spec.Term}
    (bound : ∀ i c, local? xs i = some c → Related w c (σ i))
    {d n r : Nat} {fnPos : Bool} {e : Expr} {p : CallTerm}
    (h : projectCall recCall xs d fnPos n e = some (p, r)) :
    readCall w p = some (Spec.read e d σ) := by
  induction n using Nat.strongRecOn generalizing e xs σ d fnPos p r with
  | ind n ih =>
    rw [projectCall.eq_def] at h
    split at h <;> try contradiction
    · cases h; rfl
    · cases h; rfl
    · rename_i n _ _ b _
      cases hb : projectCall recCall xs (d+1) true n b with
      | none => simp [hb] at h
      | some v =>
        obtain ⟨b', r'⟩ := v
        simp only [hb, bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [readCall, ih _ (Nat.lt_succ_self _) bound hb, Spec.read]
    · rename_i n f x
      split at h
      · rename_i hs
        cases h
        exact congrArg some (read_small_depth (Bool.and_eq_true _ _ |>.mp hs).2 σ d)
      split at h <;> try contradiction
      cases hf : projectCall recCall xs d true n f with
      | none => simp [hf] at h
      | some v =>
        obtain ⟨f', r'⟩ := v
        cases hx : projectCall recCall xs d false (min n r') x with
        | none => simp [hf, hx] at h
        | some v =>
          obtain ⟨x', r''⟩ := v
          simp only [hf, hx, bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [readCall, ih _ (Nat.lt_succ_self _) bound hf,
            ih _ (Nat.lt_succ_of_le (Nat.min_le_left ..)) bound hx, Spec.read]
    · rename_i n i
      simp only [Spec.read]
      split at h
      · rename_i hi
        cases h
        simp [hi, readCall]
      rename_i hi
      rw [ite_eq_right hi]
      split at h <;> try contradiction
      all_goals
        rename_i hc
        have rel := bound (i-d) _ hc
        generalize σ (i-d) = t' at rel ⊢
      · cases rel with
        | expr _ bx => exact ih _ (Nat.lt_succ_self _) bx h
      · cases rel with
        | shared _ keys body =>
          split at h
          · rename_i htree
            cases h
            have hn := (Bool.and_eq_true _ _ |>.mp htree).2
            simp only [Bool.not_eq_true'] at hn
            have hk := keys 0
            simp only [callKey, keyFor, hn, Bool.false_eq_true, ↓reduceDIte, ite_self, denotation] at hk
            exact treeArg_eq body hk
          split at h
          · cases body with
            | expr _ bx => exact ih _ (Nat.lt_succ_self _) bx h
          · rename_i he
            cases h
            have hn := (Bool.or_eq_false_iff.mp (Bool.not_eq_true _ |>.mp he)).2
            simpa [callKey, keyFor, hn, readCall, denotation] using keys 0
      · cases rel
        cases h
        rfl

theorem projectedKey_eq {recCall : Bool} {id : Nat} {e : Expr} {xs : Array Closure}
    (key : w id = some t) (body : Related w (.mk e xs) t) :
    denotation w (projectedKey recCall id e xs) = some t := by
  unfold projectedKey
  split
  · cases body with
    | expr _ bound => exact projectCall_eq bound (by assumption)
  · exact key

theorem Related.key {id : Nat} {e : Expr} {xs : Array Closure} (key : w id = some t)
    (body : Related w (.mk e xs) t) : denotation w (bindingKey id e xs) = some t := by
  unfold bindingKey withBindingKey
  split
  · split
    · exact callKey_eq key body _
    · split
      · exact projectedKey_eq key body
      · exact closedCallKey_eq key body
  · exact projectedKey_eq key body
  · exact baseKey_eq key body

theorem Related.term (w : World) (e : Expr) : Related w (.mk e #[]) (Spec.term e) :=
  .expr (fun _ _ _ => rfl) (by simp [local?_eq])

theorem Related.forDemand (h : Related w c t) (ctx : Context) : Related w (c.forDemand ctx) t := by
  unfold Closure.forDemand
  split <;> try exact h
  split <;> try exact h
  cases h
  exact .shared rfl (fun n => by cases n <;> rfl) (.term _ _)

inductive ArgsRel (w : World) : Args → List Spec.Term → Prop where
  | nil : ArgsRel w [] []
  | cons {c : Closure} {t : Spec.Term} {cs : Args} {ts : List Spec.Term}
      (hd : Related w c t) (tl : ArgsRel w cs ts) : ArgsRel w (c :: cs) (t :: ts)

theorem ArgsRel.ext (h : ArgsRel w cs ts) (g : Ext w u) : ArgsRel u cs ts := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.ext g) ih

theorem ArgsRel.length (h : ArgsRel w cs ts) : cs.length = ts.length := by
  induction h <;> simp_all

theorem ArgsRel.append {cs' ts'} (h : ArgsRel w cs ts) (h' : ArgsRel w cs' ts') :
    ArgsRel w (cs ++ cs') (ts ++ ts') := by
  induction h with
  | nil => exact h'
  | cons hd _ ih => exact .cons hd ih

theorem ArgsRel.take (h : ArgsRel w cs ts) (n) : ArgsRel w (cs.take n) (ts.take n) := by
  induction h generalizing n with
  | nil => cases n <;> exact .nil
  | cons hd _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons hd (ih n)

theorem ArgsRel.drop (h : ArgsRel w cs ts) (n) : ArgsRel w (cs.drop n) (ts.drop n) := by
  induction h generalizing n with
  | nil => cases n <;> exact .nil
  | cons hd tl ih => cases n with
    | zero => exact .cons hd tl
    | succ n => exact ih n

theorem ArgsRel.get (h : ArgsRel w cs ts) {i : Nat} (hi : cs[i]? = some c) :
    ∃ t, ts[i]? = some t ∧ Related w c t := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hd _ ih =>
    cases i with
    | zero => simp at hi; subst c; exact ⟨_, rfl, hd⟩
    | succ i => exact ih hi

theorem ArgsRel.each (h : ArgsRel w cs ts) (i : Nat) (c) (hi : cs[i]? = some c) :
    Related w c (ts[i]?.getD .stuck) := by
  obtain ⟨_,he,hc⟩ := h.get hi
  rw [he]
  exact hc

theorem ArgsRel.ofPointwise (len : cs.length = ts.length)
    (each : ∀ (i : Nat) c, cs[i]? = some c → Related w c (ts[i]?.getD .stuck)) : ArgsRel w cs ts := by
  induction cs generalizing ts with
  | nil => cases ts <;> first | exact .nil | contradiction
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      exact .cons (each 0 c rfl) (ih (Nat.succ.inj len) (fun i => each (i+1)))

inductive ValRel (w : World) : Value → Spec.Value → Prop where
  | nat {n} : ValRel w (.nat n) (.nat n.val)
  | str {s} : ValRel w (.str s) (.str s)
  | bytes {a} : ValRel w (.bytes a) (.bytes a)
  | type {n cs ts} (h : ArgsRel w cs ts) : ValRel w (.type n cs) (.type n ts)
  | quot {c : Closure} {t : Spec.Term} (h : Related w c t) : ValRel w (.quot c) (.quot t)
  | ctor {n : Name} {cs : Args} {ts : List Spec.Term} (h : ArgsRel w cs ts) :
      ValRel w (.ctor n cs) (.ctor n ts)

theorem ValRel.ext (h : ValRel w v b) (g : Ext w u) : ValRel u v b := by
  cases h with
  | nat => exact .nat
  | str => exact .str
  | bytes => exact .bytes
  | quot h => exact .quot (h.ext g)
  | type h => exact .type (h.ext g)
  | ctor h => exact .ctor (h.ext g)

-- A force can allocate more bindings before resuming the continuation. Its result
-- must therefore be usable in every extension of the current world.
inductive Sim (ctx : Context) : World → Action → Job → Prop where
  | reduce {w : World} {op : Reduction} {slow : Unit → Action} {j}
      (preserve : ∀ n check (memo : Memo ctx), Graph.MemoValid ctx memo.values →
        Graph.MemoValid ctx (Graph.invoke ctx op memo n check).memo.values)
      (next : ∀ n check (memo : Memo ctx), Graph.MemoValid ctx memo.values →
        Sim ctx w ((Graph.invoke ctx op memo n check).resume slow) j) :
      Sim ctx w (.reduce op slow) j
  | stuck {w : World} {j} : Sim ctx w .stuck j
  | done {w : World} {v : Value} {b : Spec.Value} {j} (rel : ValRel w v b)
      (ok : Gives j b) : Sim ctx w (.done v) j
  | eval {w : World} {c : Closure} {t : Spec.Term} {cs : Args} {ts : List Spec.Term} {j}
      (rel : Related w c t) (args : ArgsRel w cs ts)
      (ok : ∀ b, Gives (call ctx t ts) b → Gives j b) : Sim ctx w (.eval c cs) j
  | force {w : World} {c : Closure} {t : Spec.Term} {k j} (rel : Related w c t)
      (next : ∀ u v b, Ext w u → ValRel u v b → Gives (call ctx t []) b → Sim ctx u (k v) j) :
      Sim ctx w (.force c k) j
  | delay {w : World} {c : Closure} {k j} (t : Spec.Term)
      (next : ∀ i, w i = none → Sim ctx (add w i t) (k (.shared i c)) j) :
      Sim ctx w (.delay c k) j

variable {a : Action} {j j' : Job}

theorem Sim.map (h : Sim ctx w a j) (f : ∀ b, Gives j b → Gives j' b) : Sim ctx w a j' := by
  induction h with
  | reduce preserve _ ih => exact .reduce preserve fun n check memo hm => ih n check memo hm f
  | stuck => exact .stuck
  | done rel ok => exact .done rel (f _ ok)
  | eval rel args ok => exact .eval rel args (fun b h => f b (ok b h))
  | force rel _ ih => exact .force rel (fun u v b e hv g => ih u v b e hv g f)
  | delay t _ ih => exact .delay t (fun i hi => ih i hi f)

theorem Sim.same (h : Sim ctx w a j) (he : ∃ k, ∀ n ≥ k, j' n = j n) : Sim ctx w a j' := by
  apply h.map
  rintro b ⟨i, hi⟩
  obtain ⟨k, hk⟩ := he
  exact ⟨max i k, fun n hn => (hk n (by omega)).trans (hi n (by omega))⟩

theorem Sim.step (h : Sim ctx w a (fun n =>
    Spec.step ctx.env ctx.maxBytes (Spec.eval ctx.env ctx.maxBytes n) t ts)) :
    Sim ctx w a (call ctx t ts) := by
  apply h.map
  rintro b ⟨k, hk⟩
  refine ⟨k+1, ?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact hk n (by omega)

theorem Sim.call (h : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (.eval c cs) (call ctx t ts) := .eval h args (fun _ g => g)

theorem Sim.applyClosure (h : Related w c t) (args : ArgsRel w cs ts) :
    Sim ctx w (Machine.applyClosure c cs) (Soundness.call ctx t ts) := by
  unfold Machine.applyClosure
  split
  all_goals first | exact .call h args | (cases args; exact .force h (fun _ _ _ _ hv ok => .done hv ok))

theorem Sim.pure (h : ValRel w v b) : Sim ctx w (.done v) (fun _ => some b) :=
  .done h ⟨0, fun _ _ => rfl⟩

theorem Sim.delayExpr {k : Closure → Action} {e : Expr} {xs : Array Closure}
    (h : Related w (.mk e xs) t)
    (next : ∀ u x, Ext w u → Related u x t → Sim ctx u (k x) j) :
    Sim ctx w (.delay (.mk e xs) k) j := by
  refine .delay t fun i hi => next _ _ (Ext.add hi t) ?_
  have he := h.ext (Ext.add hi t)
  have key : add w i t i = some t := by simp [add]
  exact .shared (Related.key key he) (callKey_eq key he) he

theorem Sim.bindArg {k : Closure → Action} (h : Related w c t)
    (next : ∀ u x, Ext w u → Related u x t → Sim ctx u (k x) j) :
    Sim ctx w (Machine.bindArg c k) j := by
  rw [Machine.bindArg]
  split
  · cases c <;> first | contradiction | exact .delayExpr h next
  · exact next _ _ (.refl _) h

-- A hit must denote the result of evaluating the original, unshared argument.
def Valid (ctx : Context) (w : World) (cache : Cache) :=
  ∀ k v, lookup cache k = some v →
    ∃ t b, denotation w k = some t ∧ ValRel w v b ∧ Gives (call ctx t []) b

def Fresh (w : World) (n : Nat) := ∀ i ≥ n, w i = none

variable {cache : Cache} {n : Nat}

theorem Valid.ext (h : Valid ctx w cache) (g : Ext w u) : Valid ctx u cache := by
  intro k v hkv
  obtain ⟨t, b, ht, hv, ok⟩ := h k v hkv
  exact ⟨t, b, g.key ht, hv.ext g, ok⟩

theorem Valid.probe (h : Valid ctx w cache) {key : Key}
    (hv : probeKey (lookup cache) key = some v) :
    ∃ t b, denotation w key = some t ∧ ValRel w v b ∧ Gives (call ctx t []) b := by
  cases key with
  | fresh i =>
    simp only [probeKey] at hv
    split at hv
    · exact h _ _ hv
    · split at hv
      · rename_i r hr
        cases hv
        exact h (.recent i) _ hr
      · exact h _ _ hv
  | _ => exact h _ _ hv

theorem denotation_place (w : World) (k : Key) (p : Hint) (next : Nat) (v : Value) :
    denotation w (place k p next v) = denotation w k := by
  cases k <;> try rfl
  simp only [place]
  split <;> rfl

attribute [local instance 5] instDecidableEqOfLawfulBEq in
theorem Valid.save (h : Valid ctx w cache) (rel : Related w c t) (hv : ValRel w v b)
    (ok : Gives (call ctx t []) b) (next : Nat) :
    Valid ctx w (Machine.save cache (place c.key c.hint next v) v) := by
  by_cases hk : c.key = .fresh 0
  · simpa [Machine.save, hk, place, initialSlots]
  have key : denotation w (place c.key c.hint next v) = some t := by
    rw [denotation_place]
    cases rel <;> first | exact absurd rfl hk | assumption
  have hn : place c.key c.hint next v ≠ .fresh 0 := by
    generalize c.key = k at hk ⊢
    cases k <;> simp only [place] <;> try exact hk
    split <;> simp [hk]
  intro i x hi
  by_cases hs : 0 < cache.size
  · rw [lookup_save _ _ _ _ hn hs] at hi
    split at hi
    · rename_i e; subst i
      cases hi
      exact ⟨_, _, key, hv, ok⟩
    · split at hi
      · contradiction
      · exact h i x hi
  · have he : cache = #[] := by simpa using show cache.size = 0 by omega
    subst cache
    simp [Machine.save, lookup, hn, bind, Option.bind] at hi

theorem simulate
    (step_sim : ∀ {w cache c t cs ts}, w.ctx = ctx → Valid ctx w cache → Related w c t → ArgsRel w cs ts →
      Sim ctx w (step ctx cache c cs) (call ctx t ts))
    (n : Nat) {a : Action} {j : Job} {left : Nat} {cache out : Heap ctx}
    (hw : w.ctx = ctx) (sim : Sim ctx w a j) (valid : Valid ctx w cache.cells) (fresh : Fresh w cache.next)
    (mem : Graph.MemoValid ctx cache.memo.values)
    {checks : Checks} (h : Machine.eval ctx n a cache checks = some (v, left, out)) :
    ∃ u b, Ext w u ∧ Fresh u out.next ∧ Valid ctx u out.cells ∧ Graph.MemoValid ctx out.memo.values ∧ ValRel u v b ∧ Gives j b := by
  induction n using Nat.strongRecOn generalizing w cache a j v left out with
  | ind n ih =>
    cases n with
    | zero => simp [Machine.eval] at h
    | succ n =>
      cases sim with
      | @reduce _ op _ _ preserve next =>
        rw [Machine.eval] at h
        let r := Graph.invoke ctx op cache.memo n (checks n)
        exact ih _ (Nat.lt_succ_of_le (Nat.sub_le n r.cost)) (cache := {cache with memo := r.memo})
          hw (next n (checks n) _ mem) valid fresh (preserve n (checks n) _ mem) h
      | stuck => simp [Machine.eval] at h
      | done rel ok =>
        rw [Machine.eval] at h
        cases h
        exact ⟨_, _, .refl _, fresh, valid, mem, rel, ok⟩
      | eval rel args ok =>
        rw [Machine.eval] at h
        obtain ⟨u, b, g, f, hv, hmemo, r, hb⟩ := ih n (Nat.lt_succ_self _)
          hw (step_sim hw valid rel args) valid fresh mem h
        exact ⟨u, b, g, f, hv, hmemo, r, ok _ hb⟩
      | delay t next =>
        rw [Machine.eval] at h
        have hf := fresh cache.next (Nat.le_refl _)
        have g := Ext.add hf t
        have f : Fresh (add w cache.next t) cache.advance.next := by
          intro i hi
          have lt : cache.next < i := hi
          simp [add, Nat.ne_of_gt lt, fresh i (Nat.le_of_lt lt)]
        obtain ⟨u, b, g', p⟩ := ih n (Nat.lt_succ_self _) (w := add w cache.next t) (cache := cache.advance)
          hw (next _ hf) (valid.ext g) f mem h
        exact ⟨u, b, g.trans g', p⟩
      | @force _ c t k _ rel next =>
        rw [Machine.eval] at h
        dsimp only at h
        have rel := rel.forDemand ctx
        generalize c.forDemand ctx = c at rel h
        cases he : Machine.eval ctx n (.eval c []) cache checks with
        | none => simp [he] at h
        | some res =>
          obtain ⟨x, m, cache'⟩ := res
          have hm := Machine.eval_le ctx he
          simp only [he, dite_eq_left hm] at h
          obtain ⟨u, y, g, f, hv, hmemo, r, hb⟩ := ih n (Nat.lt_succ_self _)
            hw (.call rel .nil) valid fresh mem he
          obtain ⟨z, b, g', p⟩ := ih m (Nat.lt_succ_of_le hm)
            (cache := cache'.write (place c.key c.hint cache'.next x) x) (g.1.symm.trans hw) (next u x y g r hb)
            (hv.save (rel.ext g) r hb cache'.next) f hmemo h
          exact ⟨z, b, g.trans g', p⟩

theorem sim_bool (p : Bool) : Sim ctx w (bool p) (fun _ => Spec.bool p) :=
  .pure (.ctor .nil)

theorem sim_numeral (n : Nat) :
    Sim ctx w (numeral ctx n) (fun _ => Spec.numeral ctx.maxBytes n) := by
  simp only [numeral, Spec.numeral, show Spec.numBytes = numBytes from rfl]
  split
  · exact .pure .nat
  · exact .stuck

theorem sim_result (n : Number) :
    Sim ctx w (result ctx n) (fun _ => Spec.numeral ctx.maxBytes n.val) := by
  simp only [result, Spec.numeral, Number.fits_eq, decide_eq_true_eq,
    show Spec.numBytes = numBytes from rfl]
  split
  · exact .pure .nat
  · exact .stuck

theorem Sim.forceNat {k : Number → Action} (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Gives (Soundness.call ctx t []) (.nat a.val) →
      Sim ctx u (k a) j) :
    Sim ctx w (Machine.forceNat ctx c k) j := by
  unfold Machine.forceNat
  split
  · cases h
    exact next _ _ (.refl _) ⟨1, fun n hn => by cases n <;> first | contradiction | rfl⟩
  · cases h
    split
    · exact next _ _ (.refl _) ⟨1, fun n hn => by cases n <;> first | contradiction | rfl⟩
    · exact .stuck
  · refine .force h ?_
    intro u v b g hv hb
    cases hv <;> first | exact .stuck | exact next _ _ g hb

theorem natLiteral_ok {a b : Spec.Term} {n : Nat}
    (check : checkedNatLiteral ctx) (ha : Closed a) (hb : Closed b) :
    NumericProof.Computes ctx (.app (.app (.app (.const ``OfNat.ofNat 1) a) b)
      (.app (.const ``instOfNatNat 0) (.lit (.natVal n)))) n := by
  let σ : Nat → Spec.Term := fun i => if i == 0 then a else if i == 1 then b else .lit (.natVal n)
  have hc : ∀ i, Closed (σ i) := by
    intro i
    simp only [σ]
    split <;> first | exact ha | split <;> first | exact hb | exact fun _ _ => rfl
  have he := of_decide_eq_true check
  apply run_ok hc (by simp [holds]) he
  exact ⟨1, fun k hk => by cases k <;> first | contradiction | rfl⟩

theorem Sim.operand {k : Number → Action} (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Gives (Soundness.call ctx t []) (.nat a.val) →
      Sim ctx u (k a) j) :
    Sim ctx w (Machine.operand ctx (checkedNatLiteral ctx) c k) j := by
  unfold Machine.operand
  split
  · exact .forceNat h next
  rename_i check
  simp at check
  split <;> try exact .forceNat h next
  all_goals
    cases h
    try cases ‹Related _ (.mk ..) _›
    split <;> try exact .stuck
    have hc := ‹∀ (i : Nat), Closed ((_ : Nat → Spec.Term) i)›
    exact next _ _ (.refl _) (natLiteral_ok check (read_closed _ _ hc) (read_closed _ _ hc))

theorem Sim.operandWith (specialize : Bool) {k : Number → Action} (h : Related w c t)
    (next : ∀ u (a : Number), Ext w u → Gives (Soundness.call ctx t []) (.nat a.val) →
      Sim ctx u (k a) j) :
    Sim ctx w (Machine.operand ctx (specialize && checkedNatLiteral ctx) c k) j := by
  cases specialize
  · exact .forceNat h next
  · exact .operand h next

theorem sim_binary (specialize : Bool) {op : Number → Number → Action} {op' : Nat → Nat → Option Spec.Value}
    (h : ∀ {w}, ∀ a b, Sim ctx w (op a b) (fun _ => op' a.val b.val)) (args : ArgsRel w cs ts) :
    Sim ctx w (binary ctx (specialize && checkedNatLiteral ctx) cs op) (fun n =>
      Spec.binary op' (Spec.eval ctx.env ctx.maxBytes n) ts) := by
  rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact .stuck
  refine .operandWith specialize hx ?_
  rintro u a g ⟨i, hi⟩
  refine .operandWith specialize (hy.ext g) ?_
  rintro z b _ ⟨k, hk⟩
  apply (h a b).same
  refine ⟨max i k, fun n hn => ?_⟩
  simp only [call] at hi hk
  simp [Spec.binary, hi n (by omega), hk n (by omega)]

theorem sim_force_bind {k : Value → Action} {op : Nat → Spec.Value → Option Spec.Value}
    (arg : Related w c t)
    (next : ∀ u v b, Ext w u → ValRel u v b → Sim ctx u (k v) (fun n => op n b)) :
    Sim ctx w (.force c k) (fun n => (call ctx t [] n).bind (op n)) := by
  refine .force arg ?_
  rintro u v b g hv ⟨i, hi⟩
  apply (next u v b g hv).same
  exact ⟨i, fun n hn => by rw [hi n hn]; rfl⟩

theorem compareHead_sim {v' b' cs'} (hx : ValRel w v b) (hy : ValRel w v' b')
    (h : compareHead ctx v v' = some (cs, cs')) :
    ∃ ts ts', Spec.compareHead ctx.env b b' = some (ts, ts') ∧
      ArgsRel w cs ts ∧ ArgsRel w cs' ts' := by
  cases hx <;> cases hy <;> simp only [compareHead, Number.equal_eq] at h <;> try contradiction
  case str.ctor | bytes.ctor =>
    rename_i fields
    split at h <;> try contradiction
    rename_i e; cases h
    exact ⟨_, _, by simp only [Spec.compareHead, ← fields.length, e, ↓reduceIte, Spec.term, Spec.read],
      .cons (.term _ _) .nil, fields.take _⟩
  case ctor.str | ctor.bytes =>
    rename_i fields _
    split at h <;> try contradiction
    rename_i e; cases h
    exact ⟨_, _, by simp only [Spec.compareHead, ← fields.length, e, ↓reduceIte, Spec.term, Spec.read],
      fields.take _, .cons (.term _ _) .nil⟩
  case type.type _ _ _ a _ _ _ b =>
    split at h <;> try contradiction
    rename_i he
    cases h
    exact ⟨_, _, by simp only [Spec.compareHead, he, ↓reduceIte], a, b⟩
  case quot.quot _ _ x _ _ y =>
    cases h
    exact ⟨_, _, rfl, .cons x .nil, .cons y .nil⟩
  all_goals
    split at h <;> try contradiction
    rename_i he
    cases h
    first
    | exact ⟨[], [], by simp only [Spec.compareHead, he, ↓reduceIte], .nil, .nil⟩
    | rename_i _ _ _ a _ _ _ b
      exact ⟨_, _, by simp only [Spec.compareHead, ← a.length, ← b.length, he, ↓reduceIte],
        a.take _, b.take _⟩

theorem sim_checkData {cs' ts' extra more} (n : Nat) (hx : ArgsRel w cs ts)
    (hy : ArgsRel w cs' ts') (f : Related w c t) (args : ArgsRel w extra more) :
    Sim ctx w (checkData ctx (ByteData.check ctx) (.eval c extra) n cs cs') (fun i =>
      if Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i) n ts ts' then
        call ctx t more i else none) := by
  induction n generalizing w cs cs' ts ts' with
  | zero =>
    cases hx <;> cases hy <;> first | exact .stuck | exact .call f args
  | succ n ih =>
    cases hx <;> cases hy <;> first | exact .stuck | exact .call f args | skip
    rename_i x xs _ _ _ _ y ys
    rw [checkData]
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      obtain ⟨hc,he⟩ := h
      unfold ByteData.same at he
      split at he <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
      obtain ⟨⟨rfl,hsize⟩,rfl⟩ := he
      rename_i e₁ e₂
      cases e₁; cases e₂
      cases x; cases y; cases xs; cases ys
      apply (Sim.call (ctx := ctx) f args).same
      obtain ⟨k,hk⟩ := same_bytes hc hsize
      exact ⟨k,fun i hi => ite_eq_left (hk i hi)⟩
    refine .force x ?_
    rintro u a a' g ha ⟨i, hi⟩
    refine .force (y.ext g) ?_
    rintro z b b' g' hb ⟨j, hj⟩
    split <;> try exact .stuck
    rename_i as bs he
    obtain ⟨as', bs', he', pa, pb⟩ := compareHead_sim (ha.ext g') hb he
    have e := g.trans g'
    apply (ih (pa.append (xs.ext e)) (pb.append (ys.ext e)) (f.ext e) (args.ext e)).same
    refine ⟨max i j, fun k hk => ?_⟩
    simp only [call] at hi hj
    rw [Spec.sameData, hi k (by omega), hj k (by omega)]
    simp only [he']

theorem read_isAppOfArity (name : Name) (σ : Nat → Spec.Term) {e : Expr} {k : Nat}
    (h : e.isAppOfArity name k) : (Spec.read e 0 σ).isAppOfArity name k := by
  induction k generalizing e with
  | zero => cases e <;> first | contradiction | exact h
  | succ k ih => cases e <;> first | contradiction | exact ih h

theorem Related.isAppOfArity (h : Related w c t) {name : Name} {k : Nat} (hc : c.isAppOfArity name k) :
    t.isAppOfArity name k := by
  induction h with
  | expr => exact read_isAppOfArity _ _ hc
  | shared _ _ _ ih => exact ih hc
  | _ => contradiction

theorem read_propApp (env : Decls) (σ : Nat → Spec.Term) {e : Expr} {k : Nat}
    (h : propApp env e k) : (Spec.read e 0 σ).isProp env k := by
  induction e generalizing k <;> try contradiction
  case const => exact h
  case app ih _ => exact ih h

theorem Related.isProofType (h : Related w c t) {env : Decls} (hc : c.isProofType env) :
    t.isProp env 0 := by
  induction h with
  | expr => exact read_propApp _ _ hc
  | shared _ _ _ ih => exact ih hc
  | _ => contradiction

theorem sim_eqRec (args : ArgsRel w cs ts) :
    Sim ctx w (eqRec ctx (ByteData.check ctx) cs) (fun n =>
      Spec.eqRec ctx.env (Spec.eval ctx.env ctx.maxBytes n) ts) := by
  rcases args with _ | ⟨ty, _ | ⟨x, _ | ⟨_, tail⟩⟩⟩ <;> try exact .stuck
  rcases tail with _ | ⟨f, _ | ⟨y, _ | ⟨pf, extra⟩⟩⟩ <;> try exact .stuck
  rw [eqRec]
  split
  · rename_i h
    apply (Sim.call (ctx := ctx) f extra).same
    refine ⟨0, fun n _ => ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp h with hp | ht
    · simp [Spec.eqRec, guard, pf.isAppOfArity hp, call]
    · simp [Spec.eqRec, guard, ty.isProofType ht, call]
  split
  · rename_i hq
    have ⟨hp, ht⟩ := Bool.and_eq_true _ _ |>.mp hq
    refine .force y ?_
    rintro u v b g hv ⟨k, hk⟩
    cases hv <;> try exact .stuck
    apply (Sim.call (ctx := ctx) (f.ext g) (extra.ext g)).same
    refine ⟨k, fun n hn => ?_⟩
    simp only [call] at hk
    simp [Spec.eqRec, guard, pf.isAppOfArity hp, ht, Spec.isQuot, hk n hn, call]
  · apply (sim_checkData (ctx := ctx) Spec.maxDataChecks (.cons x .nil) (.cons y .nil) f extra).map
    rintro b ⟨i, hi⟩
    refine ⟨i, fun n hn => ?_⟩
    specialize hi n hn
    simp only at hi
    split at hi <;> try contradiction
    rename_i h
    simp [Spec.eqRec, guard, h]
    exact hi

theorem sim_unfoldBytes (name : Name) (args : ArgsRel w cs ts) :
    Sim ctx w (unfoldBytes ctx name cs) (fun n =>
      Spec.unfoldBytes ctx.env (Spec.eval ctx.env ctx.maxBytes n) name ts) := by
  simp only [unfoldBytes, Id.run, pure, Pure.pure]
  split <;> try exact .stuck
  rename_i d hd
  split <;> try exact .stuck
  rename_i h
  simp [Spec.unfoldBytes, hd, guard, h]
  exact .call (.term w d.value) args

def PrimsAgree (ctx : Context) (p : Option (Args → Action))
    (q : Option (Spec.Eval → List Spec.Term → Option Spec.Value)) : Prop :=
  match p, q with
  | none, none => True
  | some f, some g => ∀ {w cs ts}, ArgsRel w cs ts →
      Sim ctx w (f cs) (fun n => g (Spec.eval ctx.env ctx.maxBytes n) ts)
  | _, _ => False

theorem primitives (ctx : Context) (name : Name) (arity : Nat) (specialize := true) :
    PrimsAgree ctx (primitive? ctx name arity specialize) (Spec.primitive? ctx.env ctx.maxBytes name arity) := by
  unfold Spec.primitive?
  split <;> simp only [primitive?, decode, PrimsAgree]
  all_goals first
    | trivial
    | intro w cs ts args; exact sim_binary specialize (fun _ _ => sim_numeral _) args
    | intro w cs ts args; exact sim_binary specialize (fun _ _ => sim_bool _) args
    | cases h : Spec.hasEqRec ctx.env <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        first | trivial | intro w cs ts args; exact sim_eqRec args
    | skip

  all_goals intro w cs ts args
  · cases args
    · exact .pure .nat
    · exact .stuck
  · rcases args with _ | ⟨h, _ | _⟩ <;> try exact .stuck
    apply sim_force_bind h
    intro u v b _ hv
    cases hv <;> try exact .stuck
    rename_i a
    simpa only [Number.val_succ] using sim_result (ctx := ctx) (w := u) a.succ
  · refine sim_binary specialize ?_ args
    intro u a b
    rw [Number.equal_eq]
    exact sim_bool _
  · refine sim_binary specialize ?_ args
    intro u a b
    rw [Number.ble_eq]
    exact sim_bool _
  · refine sim_binary specialize ?_ args
    intro u a b
    simpa only [Number.val_add] using sim_result (ctx := ctx) (w := u) (a.add b)
  · refine sim_binary specialize ?_ args
    intro u a b
    simpa only [Number.val_sub] using sim_result (ctx := ctx) (w := u) (a.sub b.val)
  · refine sim_binary specialize ?_ args
    intro u a b
    simpa only [Number.val_mul] using sim_result (ctx := ctx) (w := u) (a.mul b)
  · refine sim_binary specialize ?_ args
    intro u a b
    simpa only [Number.val_div] using sim_result (ctx := ctx) (w := u) (a.div b.val)
  · refine sim_binary specialize ?_ args
    intro u a b
    rw [Number.mod_eq]
    exact sim_numeral _
  · refine sim_binary specialize ?_ args
    intro u a b
    simp only [pow, show Spec.numBytes = numBytes from rfl]
    split
    · exact .stuck
    split <;> first | exact .stuck | exact sim_numeral _
  · refine sim_binary specialize ?_ args
    intro u a b
    simp only [shiftLeft, Number.shiftTooBig_eq, show Spec.numBytes = numBytes from rfl]
    split
    · exact .stuck
    split
    · simpa only [Number.val_shiftLeft] using sim_result (ctx := ctx) (w := u) (a.shiftLeft b.val)
    · exact .stuck
  · refine sim_binary specialize ?_ args
    intro u a b
    simpa only [Number.val_shiftRight] using sim_result (ctx := ctx) (w := u)
      (a.shiftRight b.val)
  · rcases args with _ | ⟨h, _ | _⟩ <;> try exact .stuck
    apply sim_force_bind h
    intro u v b g hv
    cases hv <;> first | exact sim_numeral _ | exact sim_unfoldBytes _ (.cons (h.ext g) .nil)
  · rcases args with _ | ⟨hx, _ | ⟨hy, _ | _⟩⟩ <;> try exact .stuck
    apply sim_force_bind hx
    intro u a b g ha
    cases ha <;> try exact sim_unfoldBytes _ (.cons (hx.ext g) (.cons (hy.ext g) .nil))
    apply sim_force_bind (hy.ext g)
    intro z b b' _ hb
    cases hb <;> first | exact .stuck | exact sim_numeral _

structure Locals (w : World) (ρ : Array Closure) (σ : Nat → Spec.Term) : Prop where
  closed : ∀ i, Closed (σ i)
  bound : ∀ i c, local? ρ i = some c → Related w c (σ i)

variable {ρ : Array Closure} {σ : Nat → Spec.Term}

theorem Locals.ext (h : Locals w ρ σ) (g : Ext w u) : Locals u ρ σ :=
  ⟨h.closed, fun i c hi => (h.bound i c hi).ext g⟩

theorem Locals.push (h : Locals w ρ σ) (r : Related w c t) :
    Locals w (ρ.push c) (Soundness.push σ t) := by
  constructor
  · intro i
    cases i with
    | zero => exact r.closed
    | succ i => exact h.closed i
  · intro i x hi
    cases i with
    | zero =>
      simp [local?_eq] at hi
      subst x
      exact r
    | succ i =>
      apply h.bound i
      simp only [local?_eq, Array.size_push, Nat.succ_lt_succ_iff] at hi ⊢
      split at hi
      · rename_i hlt
        rw [Array.getElem?_push_lt (by omega)] at hi
        rw [ite_eq_left hlt, show ρ.size - 1 - i = ρ.size + 1 - 1 - (i+1) by omega]
        rwa [Array.getElem?_eq_getElem (by omega)]
      · contradiction

theorem local_trim {i : Nat} {e : Expr} (h : local? (trim e ρ) i = some c) :
    local? ρ i = some c := by
  unfold trim at h
  dsimp only at h
  split at h
  · simp [local?_eq] at h
  split at h
  · simp only [local?_eq, Array.size_extract, Nat.min_self] at h ⊢
    split at h
    · rw [ite_eq_left (by omega), Array.getElem?_eq_getElem (by omega)]
      rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_extract] at h
      rw [← h]
      congr 2
      omega
    · contradiction
  · exact h

theorem Locals.close (h : Locals w ρ σ) (e : Expr) :
    Related w (Machine.close e ρ) (Spec.read e 0 σ) := by
  unfold Machine.close
  split
  · rename_i i
    cases hi : local? ρ i with
    | some c => simpa [Spec.read] using h.bound i c hi
    | none => exact .expr h.closed h.bound
  · exact .expr h.closed fun i c hi => h.bound i c (local_trim hi)

theorem sim_beta (e : Expr) (locals : Locals w ρ σ) (args : ArgsRel w cs ts) :
    Sim ctx w (beta e ρ cs) (call ctx (Spec.read e 0 σ) ts) := by
  induction e generalizing ρ σ cs ts with
  | lam _ _ body _ _ ih =>
    cases args with
    | nil => exact .stuck
    | cons h tail =>
      apply Sim.step
      simp only [Spec.read, Spec.step, read_push _ _ locals.closed]
      exact ih (locals.push h) tail
  | bvar i =>
    simp only [beta]
    split
    · rename_i c hi
      exact .applyClosure (locals.bound i c hi) args
    · exact .stuck
  | _ => exact .call (.expr locals.closed locals.bound) args

noncomputable def branch (r : RecursorVal) (args : Args) (ctor : Name) (fields : Args) :
    Action := Id.run do
  let some rule := r.rules.find? (·.ctor == ctor) | return .stuck
  if rule.nfields != fields.length then return .stuck
  let extra := args.drop (r.getMajorIdx + 1)
  return bindRule rule.rhs r.getFirstIndexIdx args fields extra

theorem sim_branch (r : RecursorVal) (ctor : Name) (args : ArgsRel w cs ts)
    {fs gs} (fields : ArgsRel w fs gs) :
    Sim ctx w (branch r cs ctor fs) (fun n =>
      Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r ts ctor gs) := by
  cases he : r.rules.find? (·.ctor == ctor) with
  | none => simp only [branch, he]; exact .stuck
  | some rule =>
    by_cases h : rule.nfields = gs.length
    · simp only [branch, Spec.branch, he, fields.length, h, guard, bind, Option.bind,
        beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact sim_beta rule.rhs (σ := fun _ => .stuck)
        ⟨fun _ _ _ => rfl, by simp [local?_eq]⟩ (((args.take _).append fields).append (args.drop _))
    · simp [branch, he, fields.length, h]
      exact .stuck

theorem sim_rule (r : RecursorVal) (ind : InductiveVal) (args : ArgsRel w cs ts)
    (hv : ValRel w v b) :
    Sim ctx w (applyRule r ind cs v) (fun n => (Spec.unpack ind b).bind fun (ctor, fields) =>
      Spec.branch (Spec.eval ctx.env ctx.maxBytes n) r ts ctor fields) := by
  cases hv with
  | ctor h => exact sim_branch _ _ args h
  | quot | type => exact .stuck
  | nat =>
    rename_i m
    cases he : m.val with
    | zero =>
      simp only [applyRule, applyRuleWith, selectRule, selectWith, Number.leFrom_eq, he]
      exact sim_branch _ _ args .nil
    | succ n =>
      have h : Related w (.nat m.pred) (.lit (.natVal n)) := by
        simpa only [Number.val_pred, he, Nat.add_sub_cancel] using
          (Related.nat (w := w) (n := m.pred))
      simp only [applyRule, applyRuleWith, selectRule, selectWith, Number.leFrom_eq, he, Nat.succ_le_succ_iff, Nat.zero_le,
        decide_true, ↓reduceIte]
      exact sim_branch _ _ args (.cons h .nil)
  | str =>
    rename_i s
    simp only [applyRule, applyRuleWith, selectRule, selectWith, Spec.unpack]
    split
    · exact sim_branch _ _ args (.cons (.term _ (.lit (.byteArrayVal s.toUTF8)))
        (.cons (.term _ (.proj ``String 1 (.lit (.strVal s)))) .nil))
    · exact .stuck
  | bytes =>
    rename_i a
    simp only [applyRule, applyRuleWith, selectRule, selectWith, Spec.unpack]
    split
    · exact sim_branch _ _ args
        (.cons (.term _ (.proj ``ByteArray 0 (.lit (.byteArrayVal a)))) .nil)
    · exact .stuck

theorem sim_recursor (r : RecursorVal) (args : ArgsRel w cs ts) :
    Sim ctx w (reduceRec ctx r cs) (fun n =>
      Spec.recursor ctx.env (Spec.eval ctx.env ctx.maxBytes n) r ts) := by
  simp only [reduceRec, Id.run, pure, Pure.pure]
  split <;> try exact .stuck
  rename_i major hm
  obtain ⟨t, ht, rel⟩ := args.get hm
  split <;> try exact .stuck
  rename_i ind hi
  unfold recInduct? at hi
  split at hi <;> try contradiction
  rename_i ind' he
  split at hi <;> try contradiction
  rename_i u hu
  split at hi <;> try contradiction
  rename_i hp
  cases hi
  refine .force rel ?_
  rintro z v b g hv ⟨i, hi⟩
  apply (sim_rule r ind (args.ext g) hv).same
  refine ⟨i, fun n hn => ?_⟩
  simp only [call] at hi
  simp [Spec.recursor, ht, he, hu, hp, guard, hi n hn, bind, Option.bind]


end Soundness
end Lean.Kernel.Nbe
