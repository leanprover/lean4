/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Boolean
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.SpecProofs
import all Lean.Kernel.VM.DeriveProofs

/-!
Static correspondence between source expressions and VM code for natural
number computations. The proof covers arbitrary nesting of the binary
primitives, including eager lets, references to enclosing lets and stuck
values in unused bindings.
-/

namespace Lean.Kernel.VM.Refinement
open Lean hiding Term

-- Projections are stored from the outermost selector inwards.
def pickResult : List Nat → Spec.Term → Spec.Term
  | [], t => t
  | i::is, t => .proj ``PProd i (pickResult is t)

abbrev Slot := InputSlot Spec.Term

namespace Slot
export InputSlot (value method history siblings recursive ignored projected child delayed below
  treeBelow treeDelayed)
end Slot

@[match_pattern] abbrev Slot.loop (id dst src : Nat) (acc : FieldTypes) (ty : ScalarType) : Slot :=
  Slot.history id dst src acc (.one ty)

@[match_pattern] abbrev Slot.callback (args : FieldTypes) (ret : ScalarType) : Slot :=
  Slot.method args (.data ret)

def Cases.frame (Γ : List Slot) (args : FieldTypes) (methods := false) : List Slot :=
  match args with
  | .nil => Γ
  | .cons ty ts => frame (.value ty :: Γ) ts methods
  | .method args out ts => frame ((if methods then .method args out else .ignored) :: Γ) ts methods

def Takes (c : Context) (p : Program) (args : FieldTypes) (ret : ValueRep c) :=
  AppliesTo c p (args.reps c) ret

def CallbackRep (c : Context) (p : Program) (args : FieldTypes) (ret : ScalarType) :=
  Takes c p args (ret.rep c)

/-- A constructor supplied with its parameters can be applied to any certified
field representations. Their types are inferred at the use site. -/
def MakerRep (c : Context) (p : Program) (n : Name) (tag count : Nat) : ValueRep c where
  holds fn t := ∀ args, Cases.count args = count →
    (CallbackRep c p args (.record n tag args)).holds fn t
  expand _ _ _ red fn args len := (CallbackRep c p args (.record n tag args)).expand red (fn args len)

theorem reps_length (c : Context) (args : FieldTypes) :
    (args.reps c).length = Cases.count args := by
  induction args using FieldTypes.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) <;>
    simp_all [FieldTypes.reps,Cases.count]

def ExactCallbackRep (c : Context) (p : Program) (args : FieldTypes) (ret : ScalarType) :=
  ExactTo c p (args.reps c) (Cases.count args) (ret.rep c)

theorem Reduces.receiver {c : Context} {t u : Spec.Term}
    (h : Reduces c t u) (ind : Name) (i : Nat) : Reduces c (.proj ind i t) (.proj ind i u) := by
  intro args value ret
  obtain ⟨_|fuel,run⟩ := ret
  · contradiction
  match eq : Spec.eval c.env c.limit fuel u [] with
  | none => simp [Spec.eval,Spec.step,eq] at run
  | some v =>
    obtain ⟨k,step⟩ := h (args := []) (v := v) ⟨fuel,eq⟩
    let d := max k fuel
    have hu := Spec.eval_mono _ _ (Nat.le_max_right k fuel) _ _ eq
    have ht := Spec.eval_mono _ _ (Nat.le_max_left k fuel) _ _ step
    have full := Spec.eval_mono _ _ (Nat.succ_le_succ (Nat.le_max_right k fuel)) _ _ run
    refine ⟨d+1,?_⟩
    simpa only [d,Spec.eval,Spec.step,hu,ht] using full

-- The nth result in a below table is its nth tail followed by the first projection.
def previousResult : Nat → Spec.Term → Spec.Term
  | 0, t => .proj ``PProd 0 t
  | i+1, t => previousResult i (.proj ``PProd 1 t)

theorem Reduces.previous {c : Context} {t u : Spec.Term} (h : Reduces c t u) (i : Nat) :
    Reduces c (previousResult i t) (previousResult i u) := by
  induction i generalizing t u with
  | zero => exact h.receiver _ _
  | succ i ih => exact ih (h.receiver _ _)

-- Even requests read a result. Odd requests check that the corresponding
-- history entry is a pair, without evaluating either component.
inductive HistoryQuery where
  | read
  | inspect

def HistoryQuery.index (q : HistoryQuery) (i : Nat) :=
  match q with
  | .read => 2 * i
  | .inspect => 2 * i + 1

def HistoryQuery.result (q : HistoryQuery) (out : MethodResult) :=
  match q with
  | .read => out
  | .inspect => .data .nat

def HistoryPair (c : Context) (t : Spec.Term) : Prop :=
  ∃ a b, Soundness.Closed a ∧ Soundness.Closed b ∧ Returns c t [] (.ctor ``PProd.mk [a,b])

open Classical in
noncomputable def checkedPair (c : Context) (t : Spec.Term) : Spec.Term :=
  if HistoryPair c t then .lit (.natVal 0) else .stuck

noncomputable def HistoryQuery.source (c : Context) (q : HistoryQuery) : Nat → Spec.Term → Spec.Term
  | 0, t => match q with
    | .read => .proj ``PProd 0 t
    | .inspect => checkedPair c t
  | i+1, t => source c q i (.proj ``PProd 1 t)

theorem HistoryQuery.read_eq (c : Context) (i : Nat) (t : Spec.Term) :
    HistoryQuery.source c .read i t = previousResult i t := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih => exact ih _

theorem Reduces.historyQuery {c : Context} {t u : Spec.Term} (h : Reduces c t u)
    (q : HistoryQuery) (i : Nat) :
    Reduces c (q.source c i t) (q.source c i u) := by
  induction i generalizing t u with
  | succ i ih => exact ih (h.receiver _ _)
  | zero =>
    cases q with
    | read => exact h.receiver _ _
    | inspect =>
      change Reduces c (checkedPair c t) (checkedPair c u)
      by_cases ok : HistoryPair c u
      · obtain ⟨a,b,ha,hb,ret⟩ := ok
        have ok' : HistoryPair c t := ⟨a,b,ha,hb,h ret⟩
        have ok : HistoryPair c u := ⟨a,b,ha,hb,ret⟩
        simp only [checkedPair,ite_eq_left ok,ite_eq_left ok']
        exact .refl
      · simp only [checkedPair,ite_eq_right ok]
        intro args v ret
        obtain ⟨_|k,e⟩ := ret <;> contradiction

-- A pair eliminator needs the receiver itself. A projection goes one step
-- further and reads the result at this path.
def historyAt : List Bool → Spec.Term → Spec.Term
  | [], t => t
  | b::bs, t => historyAt bs (.proj ``PProd b.toNat t)

theorem Reduces.followHistory {c : Refinement.Context} {t u : Spec.Term} (h : Reduces c t u)
    (bs : List Bool) : Reduces c (historyAt bs t) (historyAt bs u) := by
  induction bs generalizing t u with
  | nil => exact h
  | cons _ _ ih => exact ih (h.receiver _ _)

def treeResult (bs : List Bool) (t : Spec.Term) := Spec.Term.proj ``PProd 0 (historyAt bs t)

-- A final 2 requests the pair itself. 0 and 1 still follow projections.
def treePath (q : HistoryQuery) : List Bool → Value
  | [] => match q with
    | .read => .ctor ``List.nil 0 #[]
    | .inspect => .ctor ``List.cons 1 #[.nat 2,.ctor ``List.nil 0 #[]]
  | b::bs => .ctor ``List.cons 1 #[.nat b.toNat, treePath q bs]

noncomputable def HistoryQuery.tree (c : Context) (q : HistoryQuery) (bs : List Bool) (t : Spec.Term) :=
  q.source c 0 (historyAt bs t)

theorem Reduces.treeQuery {c : Context} {t u : Spec.Term} (h : Reduces c t u)
    (q : HistoryQuery) (bs : List Bool) : Reduces c (q.tree c bs t) (q.tree c bs u) :=
  (h.followHistory bs).historyQuery q 0

def Slot.rep (c : Context) (p : Program) : Slot → ValueRep c
  | .value ty => ty.rep c
  | .delayed out index =>
    { holds := fun v t => ∀ d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p (out.rep c p)) s (apply p d v.1 #[.nat index]) t
      expand := fun _ _ _ red h d s ok => (h d s ok).expand red }
  | .below out offset =>
    { holds := fun v t => ∀ (q : HistoryQuery) i d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p ((q.result out).rep c p)) s
          (apply p d v.1 #[.nat (q.index (offset+i))]) (q.source c i t)
      expand := fun _ _ _ red h q i d s ok => (h q i d s ok).expand (red.historyQuery q i) }
  | .treeBelow out _ _ pre =>
    { holds := fun v t => ∀ (q : HistoryQuery) bs d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p ((q.result out).rep c p)) s
          (apply p d v.1 #[treePath q (pre ++ bs)]) (q.tree c bs t)
      expand := fun _ _ _ red h q bs d s ok => (h q bs d s ok).expand (red.treeQuery q bs) }
  | .treeDelayed out path =>
    { holds := fun v t => ∀ d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p (out.rep c p)) s (apply p d v.1 #[treePath .read path]) t
      expand := fun _ _ _ red h d s ok => (h d s ok).expand red }
  | .child out =>
    { holds := fun v t => ∀ d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p (out.rep c p)) s (apply p d v.1 #[.nat 0]) (.proj ``PProd 0 t)
      expand := fun _ _ _ red h d s ok =>
        (h d s ok).expand (red.receiver _ _) }
  | .siblings left right =>
    { holds := fun v t => ∀ i : Nat, i < 2 → ∀ d (s : Store), Produced p s.constants s.memo →
        Realizes (Remember p ((if i = 0 then left else right).rep c p)) s (apply p d v.1 #[.nat i])
          (.proj ``PProd i (.proj ``PProd 0 t))
      expand := fun _ _ _ red h i hi d s ok =>
        (h i hi d s ok).expand ((red.receiver _ _).receiver _ _) }
  | .projected ind i out =>
    { holds := fun v t => ∀ s, (out.rep c p).holds (v.1,s) (.proj ind i t)
      expand := fun _ _ _ red h s => (out.rep c p).expand (red.receiver ind i) (h s) }
  | .typeHint _ => ScalarType.erased.rep c
  | .knownType t => { holds := fun v _ => Carrier c v.1 t, expand := fun _ _ _ _ h => h }
  | .maker n tag count => MakerRep c p n tag count
  | .method args out _ => ExactTo c p (args.reps c) (Cases.count args) (out.rep c p)
  | .ignored | .recursive .. | .history .. => { holds := fun _ _ => True, expand := fun _ _ _ _ h => h }

def Slot.plain : Slot → Bool
  | .recursive .. | .history .. => false
  | _ => true

namespace InputSlot
export Slot (rep plain)
end InputSlot

def loopArgs (dst src : Nat) (xs : List Code) :=
  (List.range dst).map Code.var ++ .var src :: .erased :: xs

inductive LoopInputs (c : Context) (p : Program) (env : Array Value) :
    FieldTypes → List Code → List Spec.Term → Prop where
  | nil : LoopInputs c p env .nil [] []
  | cons {a ts x xs t us} (closed : Soundness.Closed t) (head : Ready c p env x a t)
      (tail : LoopInputs c p env ts xs us) : LoopInputs c p env (.cons a ts) (x::xs) (t::us)
  | method {args out ts x xs t us} (closed : Soundness.Closed t)
      (head : ∀ d s, Produced p s.constants s.memo →
        Realizes (Remember p (FunctionRep c (args.reps c) (out.rep c))) s (eval p d env x) t)
      (tail : LoopInputs c p env ts xs us) :
      LoopInputs c p env (.method args out ts) (x::xs) (t::us)

-- Direct.call omits self-moves and writes slots in increasing order.
def orderedSources (dst : Nat) : List Nat → Bool
  | [] => true
  | i::is => decide (dst ≤ i) && orderedSources (dst+1) is

def loopMoves (dst : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | i::is =>
    let tail := loopMoves (dst+1) is
    if dst = i then tail else (dst,i) :: tail

/-- The history projection applies the recursive function to updated accumulators.
A jump moves an existing variable directly into the next frame. -/
structure LoopReady (c : Context) (p : Program) (env : Array Value) (id dst src : Nat)
    (acc : FieldTypes) (ty : ScalarType) (fn : Spec.Term) : Prop where
  jump : ∀ (is : List Nat) (us : List Spec.Term), orderedSources (dst+2) is →
    RecordFields c (acc.reps c) (is.map (fun i => env[i]!)) us →
    Ready c p env (.jump id (((dst,src) :: loopMoves (dst+2) is).toArray)) ty (apps fn us)
  call : ∀ (args : Array Code) xs ts, args.toList = loopArgs dst src xs →
    LoopInputs c p env acc xs ts → Ready c p env (.call id args) ty (apps fn ts)
  capture : ∀ args : Array Code, args.toList = loopArgs dst src [] → Cases.count acc ≠ 0 →
    ∀ d s, Produced p s.constants s.memo →
      Realizes (Remember p (CallbackRep c p acc ty)) s (eval p d env (.call id args)) fn

def earlier (t : Spec.Term) : Nat → Spec.Term
  | 0 => t
  | i+1 => .proj ``PProd 1 (earlier t i)

inductive ChildStep : Value → Value → Prop
  | pred (k : Nat) : ChildStep (.nat (k+1)) (.nat k)
  | tail {v x xs : Value} (h : v.consView = .ctor ``List.cons 1 #[x,xs]) : ChildStep v xs

-- The relation records the VM value obtained after i nested case splits.
-- Every such value has a corresponding source history projection.
def ChainReady (c : Context) (p : Program) (env : Array Value) (id dst src : Nat)
    (acc : FieldTypes) (t : Spec.Term) (ty : ScalarType) (indices : Array Nat) : Prop :=
  ∃ R : Nat → Value → Prop,
    (∀ i v w, R i v → ChildStep v w → R (i+1) w) ∧
    (∀ i slot, indices[i]? = some slot → src ≤ slot ∧ ∃ v, R i v ∧ env[slot]? = some v) ∧
    ∀ i v slot, src ≤ slot → R i v → env[slot]? = some v →
      LoopReady c p env id dst slot acc ty (.proj ``PProd 0 (earlier t i))

def CallReady (c : Context) (p : Program) (env : Array Value) (id dst src : Nat)
    (acc : FieldTypes) (ty : ScalarType) (fn : Spec.Term) : Prop :=
  ∀ (args : Array Code) xs ts, args.toList = loopArgs dst src xs →
    LoopInputs c p env acc xs ts → Ready c p env (.call id args) ty (apps fn ts)

def Children.ready (c : Context) (p : Program) (env : Array Value) (id dst src : Nat)
    (acc : FieldTypes) (t : Spec.Term) : Children → Prop
  | .group targets => ∀ g ∈ targets, CallReady c p env g.id dst src g.acc g.ty
      (pickResult g.path (.proj ``PProd 0 t))
  | .chain ty indices => ChainReady c p env id dst src acc t ty indices
  | .one ty => LoopReady c p env id dst src acc ty (.proj ``PProd 0 t)
  | .pair left right =>
    Ready c p env (.jump id #[(dst,src)]) left (.proj ``PProd 0 (.proj ``PProd 0 t)) ∧
    Ready c p env (.jump (id+1) #[(dst,src)]) right (.proj ``PProd 1 (.proj ``PProd 0 t))
  | .two left right other =>
    LoopReady c p env id dst src acc left (.proj ``PProd 0 (.proj ``PProd 0 t)) ∧
    LoopReady c p env id dst other acc right (.proj ``PProd 0 (.proj ``PProd 1 t))

structure Slots (c : Context) (p : Program) (Γ : List Slot) (env : Array Value) (ρ : Locals) : Prop where
  size : env.size = Γ.length
  valid : ∀ (i : Nat) (slot : Slot), Γ[i]? = some slot → ∀ s,
    (slot.rep c p).holds (env[Γ.length - 1 - i]!, s) (ρ.subst i)
  recursive : ∀ i id moves ty, Γ[i]? = some (.recursive id moves ty) →
    ∀ tail : Array Value, Ready c p (env ++ tail) (.jump id moves) ty (.proj ``PProd 0 (ρ.subst i))
  loop : ∀ i id dst src acc (children : Children), Γ[i]? = some (Slot.history id dst src acc children) →
    ∀ tail, children.ready c p (env ++ tail) id dst src acc (ρ.subst i)

structure NatCode (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr)
    (ty : ScalarType) : Prop where
  sound : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p (ty.rep c)) s (eval p d env x) (ρ.read e)

variable {c : Context} {Γ : List Slot} {env : Array Value} {ρ : Locals}
  {p : Program} {ty : ScalarType} {x : Code} {e : Expr}

theorem Slots.noVars (c : Context) (ρ : Locals) : Slots c p [] #[] ρ :=
  ⟨rfl, by intro i ty hi; simp at hi, by intro i id moves ty hi; simp at hi,
    by intro i id dst src acc ty hi; simp at hi⟩

theorem Slots.empty (c : Context) : Slots c p [] #[] .empty := Slots.noVars c _

theorem Slots.pushParameter {v : Value} {s : Store} {t : Spec.Term} {slot : Slot}
    (slots : Slots c p Γ env ρ) (cl : Soundness.Closed t) (plain : slot.plain)
    (arg : (slot.rep c p).holds (v,s) t) : Slots c p (slot :: Γ) (env.push v) (ρ.push t cl) := by
  constructor
  · simp [slots.size]
  · intro i kind get s'
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst kind
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, ← slots.size,
        getElem!_def, Array.getElem?_push_size]
      cases slot with
      | value ty => exact ScalarType.restate (ty := ty) arg _
      | _ => exact arg
    | succ i =>
      change Γ[i]? = some kind at get
      have lt := (List.getElem?_eq_some_iff.mp get).choose
      have pos : Γ.length - 1 - i < env.size := by rw [slots.size]; omega
      rw [List.length_cons, show Γ.length + 1 - 1 - (i+1) = Γ.length - 1 - i by omega]
      have h := slots.valid i kind get s'
      simp only [getElem!_def, Array.getElem?_push_lt pos, Array.getElem?_eq_getElem pos] at h ⊢
      exact h
  · intro i id moves ty get tail
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst slot
      contradiction
    | succ i =>
      have result := slots.recursive i id moves ty get (#[v] ++ tail)
      rw [Array.push_eq_append, Array.append_assoc]
      exact result
  · intro i id dst src acc ty get tail
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      subst slot
      contradiction
    | succ i =>
      have result := slots.loop i id dst src acc ty get (#[v] ++ tail)
      rw [Array.push_eq_append, Array.append_assoc]
      exact result

theorem Slots.pushTerm {v : Value} {s : Store} {t : Spec.Term} (slots : Slots c p Γ env ρ)
    (closed : Soundness.Closed t) (value : (ty.rep c).holds (v, s) t) :
    Slots c p (.value ty :: Γ) (env.push v) (ρ.push t closed) := by
  exact slots.pushParameter (slot := .value ty) closed rfl value

theorem Slots.push {v : Value} {s : Store} (slots : Slots c p Γ env ρ)
    (value : (ty.rep c).holds (v, s) (ρ.read e)) :
    Slots c p (.value ty :: Γ) (env.push v) (ρ.bind e) :=
  slots.pushTerm (ρ.read_closed e) value

theorem NatCode.ready (cert : NatCode c p Γ x e ty) (limit : EnoughBytes c)
    (slots : Slots c p Γ env ρ) : Ready c p env x ty (ρ.read e) := cert.sound limit slots

/-- A demand forces a suspended result. A plain evaluation can still return a thunk. -/
structure DemandCode (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr)
    (ty : ScalarType) : Prop where
  sound : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p (ty.rep c)) s (demand p d env x) (ρ.read e)

theorem NatCode.demand (cert : NatCode c p Γ x e ty) : DemandCode c p Γ x e ty :=
  ⟨fun limit slots _ _ valid => Realizes.demandOfEval valid (cert.ready limit slots)⟩

theorem NatCode.ofSucc (proof : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ →
    ∀ d s, Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s
      (eval p (d+1) env x) (ρ.read e)) : NatCode c p Γ x e ty := by
  constructor
  intro env ρ limit slots d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d => exact proof limit slots d s valid

theorem NatCode.erased : NatCode c p Γ .erased e .erased := by
  apply NatCode.ofSucc
  intro env ρ _ _ d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  exact fun _ => ⟨.inl rfl, valid⟩

theorem NatCode.lit {Γ n e} (bound : Scalar.bounded n)
    (source : ∀ ρ : Locals, Reduces c (ρ.read e) (.lit (.natVal n))) :
    NatCode c p Γ (.lit (.natVal n)) e .nat := by
  apply NatCode.ofSucc
  intro env ρ _ _ d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  exact fun _ => ⟨.inl ⟨_, rfl, bound, source ρ ⟨1, rfl⟩⟩, valid⟩

theorem NatCode.boolean {Γ i b info kenv} (ctx : c.env = kenv) (layout : BoolLayout kenv b info)
    (decl : ZeroArity p i) (op : p.decls[i]!.op = .ctor b.toNat 0)
    (name : p.decls[i]!.name = boolName b) :
    NatCode c p Γ (.call i #[]) (.const (boolName b) []) .bool :=
  ⟨fun _ _ _ _ valid => Realizes.boolean ctx layout valid decl op name⟩

theorem NatCode.zero {Γ i} (index : ZeroArity p i) (entry : Implements p.decls[i]!.op zeroOp) :
    NatCode c p Γ (.call i #[]) (.const ``Nat.zero []) .nat :=
  ⟨fun _ _ _ _ valid => Realizes.zero valid index entry⟩

theorem DemandCode.succ {Γ i x e} (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op succOp) (arg : DemandCode c p Γ x e .nat) :
    NatCode c p Γ (.call i #[x]) (.app (.const ``Nat.succ []) e) .nat := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  exact Realizes.succ limit valid bound entry
    (arg.sound limit slots d)

theorem NatCode.succ {Γ i x e} (bound : i < p.decls.size)
    (entry : Implements p.decls[i]!.op succOp) (arg : NatCode c p Γ x e .nat) :
    NatCode c p Γ (.call i #[x]) (.app (.const ``Nat.succ []) e) .nat :=
  DemandCode.succ bound entry arg.demand

theorem NatCode.retype {Γ x a b} {α β : ScalarType}
    (cast : ∀ (ρ : Locals) v, (α.rep c).holds v (ρ.read a) → (β.rep c).holds v (ρ.read b))
    (src : NatCode c p Γ x a α) : NatCode c p Γ x b β := by
  constructor
  intro env ρ limit slots d s valid live
  obtain ⟨h, prev⟩ := src.sound limit slots d s valid live
  exact ⟨cast ρ _ h, prev⟩

theorem NatCode.var {Γ : List Slot} {i : Nat} {ty} (slot : Γ[i]? = some (.value ty)) :
    NatCode c p Γ (.var (Γ.length - 1 - i)) (.bvar i) ty := by
  apply NatCode.ofSucc
  intro env ρ _ slots d s valid
  apply Realizes.var
  simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  exact ⟨slots.valid _ _ slot _, valid⟩

theorem NatCode.jump {i id moves ty} (slot : Γ[i]? = some (.recursive id moves ty)) :
    NatCode c p Γ (.jump id moves) (.proj ``PProd 0 (.bvar i)) ty := by
  constructor
  intro env ρ _ slots
  have result := slots.recursive _ _ _ _ slot #[]
  simp only [Array.append_empty] at result
  simp only [Locals.read, Spec.read, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  exact result

theorem NatCode.letE {Γ rhs body a b α β name d nd}
    (value : NatCode c p Γ rhs a α) (next : NatCode c p (.value α :: Γ) body b β) :
    NatCode c p Γ (.letE rhs body) (.letE name d a b nd) β := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  apply Realizes.letE (value.sound limit slots d _ valid)
  intro v s' hv
  exact next.sound limit (slots.push hv.1) d s' hv.2

theorem DemandCode.binary {Γ n ty f i x y a b}
    (op : NatPrimitive n ty) (prim : scalar? n = some (.binary f))
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : DemandCode c p Γ x a .nat) (rhs : DemandCode c p Γ y b .nat) :
    NatCode c p Γ (.call i #[x, y]) (.app (.app (.const n []) a) b) ty := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  exact Realizes.binary limit op prim bound entry valid
    (lhs.sound limit slots d)
    (rhs.sound limit slots d)

theorem NatCode.binary {Γ n ty f i x y a b}
    (op : NatPrimitive n ty) (prim : scalar? n = some (.binary f))
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : NatCode c p Γ x a .nat) (rhs : NatCode c p Γ y b .nat) :
    NatCode c p Γ (.call i #[x, y]) (.app (.app (.const n []) a) b) ty :=
  DemandCode.binary op prim bound entry lhs.demand rhs.demand

theorem DemandCode.checkedUnary {Γ x a e pat f i}
    (source : InstanceOf e a a pat) (checked : validateUnary c pat f)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.unary f))
    (arg : DemandCode c p Γ x a .bool) : NatCode c p Γ (.call i #[x]) e .bool := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  obtain ⟨σ, closed, hx, _, he⟩ := source ρ
  rw [he]
  refine Realizes.checkedUnary checked closed valid bound entry ?_
  rw [hx]
  exact arg.sound limit slots d

theorem NatCode.checkedUnary {Γ x a e pat f i}
    (source : InstanceOf e a a pat) (checked : validateUnary c pat f)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.unary f))
    (arg : NatCode c p Γ x a .bool) : NatCode c p Γ (.call i #[x]) e .bool :=
  DemandCode.checkedUnary source checked bound entry arg.demand

theorem DemandCode.checkedBinary {Γ x y a b e pat f i}
    (source : InstanceOf e a b pat) (checked : validateBinary c pat f)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : DemandCode c p Γ x a .bool) (rhs : DemandCode c p Γ y b .bool) :
    NatCode c p Γ (.call i #[x,y]) e .bool := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  obtain ⟨σ, closed, hx, hy, he⟩ := source ρ
  rw [he]
  refine Realizes.checkedBinary checked closed valid bound entry ?_ ?_
  · rw [hx]
    exact lhs.sound limit slots d
  · rw [hy]
    exact rhs.sound limit slots d

theorem NatCode.checkedBinary {Γ x y a b e pat f i}
    (source : InstanceOf e a b pat) (checked : validateBinary c pat f)
    (bound : i < p.decls.size) (entry : Implements p.decls[i]!.op (.binary f))
    (lhs : NatCode c p Γ x a .bool) (rhs : NatCode c p Γ y b .bool) :
    NatCode c p Γ (.call i #[x,y]) e .bool :=
  DemandCode.checkedBinary source checked bound entry lhs.demand rhs.demand

theorem DemandCode.short {Γ x a b e pat stop out i} {alts : Array Code}
    (source : InstanceOf e a b pat) (checked : checkShort c pat stop out)
    (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (link : CtorLink c p i (boolName out) 0 out.toNat 0 [] [])
    (arm : alts[stop.toNat]! = .call i #[])
    (lhs : DemandCode c p Γ x a .bool) (rhs : NatCode c p Γ alts[(!stop).toNat]! b .bool) :
    NatCode c p Γ (.cases ``Bool x #[``Bool.false, ``Bool.true] alts) e .bool := by
  apply NatCode.ofSucc
  intro env ρ limit slots d s valid
  obtain ⟨σ, closed, hx, hy, he⟩ := source ρ
  rw [he]
  refine Realizes.short checked closed fields ?_ ?_ ?_
  · rw [hx]
    exact lhs.sound limit slots d _ valid
  · rw [arm]
    exact fun _ h => Realizes.nullaryCtor link h
  · rw [hy]
    exact rhs.sound limit slots d

theorem NatCode.short {Γ x a b e pat stop out i} {alts : Array Code}
    (source : InstanceOf e a b pat) (checked : checkShort c pat stop out)
    (fields : ∀ reason, p.fields? ``Bool (.stuck reason) = none)
    (link : CtorLink c p i (boolName out) 0 out.toNat 0 [] [])
    (arm : alts[stop.toNat]! = .call i #[])
    (lhs : NatCode c p Γ x a .bool) (rhs : NatCode c p Γ alts[(!stop).toNat]! b .bool) :
    NatCode c p Γ (.cases ``Bool x #[``Bool.false, ``Bool.true] alts) e .bool :=
  DemandCode.short source checked fields link arm lhs.demand rhs

theorem NatCode.call {Γ i args e ty} (proof : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ →
    ∀ d s, Produced p s.constants s.memo → Realizes (Remember p (ty.rep c)) s
      (eval p (d+1) env (.call i args)) (ρ.read e)) :
    NatCode c p Γ (.call i args) e ty := .ofSucc proof

theorem NatCode.cached {Γ orig e body i ty}
    (entry : Nullary p i body)
    (head : ∀ ρ : Locals, ∃ σ : Locals, Reduces c (ρ.read e) (σ.read orig))
    (source : NatCode c p [] body orig ty) : NatCode c p Γ (.call i #[]) e ty := by
  constructor
  intro env ρ limit slots d s valid
  obtain ⟨σ, red⟩ := head ρ
  apply Realizes.expand _ red
  exact Realizes.nullary valid entry (source.sound (ρ := σ) limit (Slots.noVars c _))
    ty.independent

theorem NatCode.closed {c p Γ orig e body i ty}
    (entry : Nullary p i body) (same : ∀ ρ : Locals, ρ.read e = Spec.term orig)
    (source : NatCode c p [] body orig ty) : NatCode c p Γ (.call i #[]) e ty :=
  .cached entry (fun ρ => ⟨.empty, by rw [same ρ]; exact .refl⟩) source

theorem NatCode.literalAt {n : Nat} (src : NatCode c p Γ (.lit (.natVal n)) e ty)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (s : Store) :
    (ty.rep c).holds (.nat n, s) (ρ.read e) := by
  let init : Store := { left := 2, state := p.state }
  have result := src.sound limit slots 1 init .initial
  rw [eval.eq_def] at result
  exact ScalarType.restate (result (by change 1 ≠ 0; decide)).1 s

theorem NatCode.literalValue {n : Nat} (src : NatCode c p [] (.lit (.natVal n)) e ty)
    (limit : EnoughBytes c) (ρ : Locals) (s : Store) :
    (ty.rep c).holds (.nat n, s) (ρ.read e) :=
  src.literalAt limit (Slots.noVars c _) s

theorem NatCode.weakenLit (src : NatCode c p [] x e ty) {n : Nat}
    (eq : x = .lit (.natVal n)) : NatCode c p Γ x e ty := by
  subst x
  apply NatCode.ofSucc
  intro env ρ limit _ d s valid
  rw [eval.eq_def]
  apply Realizes.tick
  exact fun _ => ⟨src.literalValue limit ρ _, valid⟩

theorem ScalarType.observes {x : Value × Store} {t u : Spec.Term}
    (h : (ty.rep c).holds x u) (head : Observes c t u) : (ty.rep c).holds x t := by
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | nil | cons | method | data | more => trivial
  | choice _ _ l r => exact h.imp l r
  | erased | bottom => exact h
  | carrier => exact Carrier.lift h head
  | family => exact FamilyValue.lift h head
  | chunk | methods => exact h.imp_left fun ⟨vs,r,eq,sp⟩ =>
    ⟨vs,r,eq,fun s => (sp s).lift fun _ h => (head (Returns.of_gives h)).gives⟩
  | list => exact h.imp_left fun ⟨vs, eq, sp⟩ =>
    ⟨vs, eq, fun s => (sp s).lift fun _ h => (head (Returns.of_gives h)).gives⟩
  | bytes => exact h.imp_left fun ⟨b,eq,sz,v,ret,shape⟩ => ⟨b,eq,sz,v,head ret,shape⟩
  | utf8 => exact h.imp_left fun ⟨x,eq,sz,v,ret,data⟩ => ⟨x,eq,sz,v,head ret,data⟩
  | string => exact h.imp_left fun ⟨x,eq,sz,ret⟩ => ⟨x,eq,sz,head ret⟩
  | enum => exact h.imp_left fun ⟨n,info,eq,lookup,eqn,ret⟩ => ⟨n,info,eq,lookup,eqn,head ret⟩
  | option => exact h.imp_left fun ⟨n,k,vs,eq,us,ret,fs⟩ => ⟨n,k,vs,eq,us,head ret,fs⟩
  | quot | quotFn => exact h.imp_left fun ⟨x,eq,u,ret,rest⟩ => ⟨x,eq,u,head ret,rest⟩
  | record | emptyList => exact h.imp_left fun ⟨vs, eq, us, ret, fs⟩ => ⟨vs, eq, us, head ret, fs⟩
  | int => exact h.imp_left fun ⟨i, eq, bound, a, ca, ret, arg⟩ => ⟨i, eq, bound, a, ca, head ret, arg⟩
  | natCase => exact h.imp_left fun ⟨n,eq,bound,ret,tag⟩ => ⟨n,eq,bound,head ret,tag⟩
  | nat => exact h.imp_left fun ⟨n, eq, bound, hn⟩ => ⟨n, eq, bound, head hn⟩
  | bool => exact h.imp_left fun ⟨b, eq, hb⟩ => ⟨b, eq, head hb⟩
  | array =>
    exact h.imp_left fun ⟨xs, eq, bound, ts, ret, rest⟩ => ⟨xs, eq, bound, ts, head ret, rest⟩
  | wrap =>
    exact h.imp_left fun ⟨v, rest, ret, arg⟩ => ⟨v, rest, head ret, arg⟩

theorem NatCode.expand {a b : Expr} (head : ∀ ρ : Locals, Observes c (ρ.read a) (ρ.read b))
    (src : NatCode c p Γ x b ty) : NatCode c p Γ x a ty :=
  .retype (fun ρ _ h => ScalarType.observes h (head ρ)) src

theorem BoolRep.answer {v : Value} {s : Store} {t : Spec.Term}
    (h : (BoolRep c).holds (v, s) t) (p : Program) (d : Nat) :
    (Forced p (d+1) (Answer c)).holds (v, s) t := by
  intro out ho
  obtain ⟨he, _⟩ := ho
  subst out
  rw [force.eq_def]
  rcases h with ⟨b, hv, ht⟩ | ⟨reason, hv⟩
  · change v = .bool b at hv
    subst v
    cases b <;> exact ht
  · change v = .stuck reason at hv
    subst v
    exact True.intro

theorem run_nat_sound {fuel : Nat} {profile : Bool} {depth : Nat} (limit : EnoughBytes c)
    (cert : NatCode c p [] p.main e .bool)
    (closed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (defined : (run p fuel profile depth).answer ≠ .undef) :
    ∃ n, Spec.evalBool c.env e n c.limit = (run p fuel profile depth).answer := by
  apply run_sound closed _ defined
  intro live
  exact BoolRep.answer (cert.sound limit (.empty c) _ _ .initial live).1 _ _

namespace BRec

def body (i : Nat) (arms : Array Code) :=
  Code.cases ``Nat (.var i) #[``Nat.zero, ``Nat.succ] arms

theorem observes {xs : Array Value} {t u : Spec.Term} (h : Ready c p xs x ty u)
    (ret : Observes c t u) : Ready c p xs x ty t := by
  intro d s valid live
  obtain ⟨result, after⟩ := h d s valid live
  exact ⟨ScalarType.observes result ret, after⟩

theorem casesNatAt {arms : Array Code} {i : Nat} {x : Value} {t : Spec.Term}
    (fields : FieldRules p) (get : env[i]! = x)
    (major : (∃ i, x = .nat i) ∨ ∃ e, x = .stuck e)
    (zero : x = .nat 0 → Ready c p env arms[0]! ty t)
    (succ : ∀ i, x = .nat (i+1) →
      Ready c p (env.push (.nat i)) arms[1]! ty t) :
    Ready c p env (body i arms) ty t := by
  intro d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval.eq_def]
    simp only [body, exposeSlot_demand]
    apply Realizes.tick
    intro live
    cases d with
    | zero =>
      simp only [demand_step, bind_eq, exhausted, fields.stuck] at live
      exact False.elim (live rfl)
    | succ d =>
      simp only [demand_step, pure_bind, get] at live ⊢
      rcases major with ⟨_|i,rfl⟩ | ⟨e,rfl⟩
      · simp only [pure_bind, fields.zero, List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.zero = some 0 by simp [List.idxOf?_cons]] at live ⊢
        exact zero rfl (d+1) (debit s) valid live
      · simp only [pure_bind, fields.succ, List.idxOf?_toArray,
          show [``Nat.zero, ``Nat.succ].idxOf? ``Nat.succ = some 1 by simp [List.idxOf?_cons]] at live ⊢
        exact succ i rfl (d+1) (debit s) valid live
      · simp only [pure_bind, fields.stuck]
        exact ⟨ty.stuck _ _ _ _, valid⟩

def copyRep (c : Context) (v : Value) : ValueRep c where
  holds result _ := result.1 = v
  expand _ _ _ _ h := h

def value (env : Array Value) : Code → Value
  | .var i => env[i]!
  | _ => .erased

def simple : Code → Bool
  | .erased | .var _ => true
  | _ => false

theorem forwardPrefix {s : Store} {tail : List Code} {vs : Array Value} {args : List Code}
    {post : Array Value → Store → Prop} (c : Context) (ok : ∀ a ∈ args, simple a)
    (valid : Produced p s.constants s.memo)
    (last : ∀ u : Store, Produced p u.constants u.memo →
      Arguments p env post u (vs ++ (args.map (value env)).toArray) tail) :
    Arguments p env post s vs (args ++ tail) := by
  induction args generalizing vs s with
  | nil => simpa using last s valid
  | cons a args ih =>
    refine Arguments.cons (R := Remember p (copyRep c (value env a))) (term := .stuck) ?_ ?_
    · intro u k eq
      have valid' : Produced p u.constants u.memo := by
        change Produced p u.toMemory.constants u.toMemory.memo
        rwa [eq]
      cases k with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ k =>
        have head := ok a (by simp)
        unfold simple at head
        split at head <;> try contradiction
        all_goals rw [eval.eq_def]; apply Realizes.tick; exact fun _ => ⟨rfl, valid'⟩
    · rintro x u ⟨hx,valid⟩
      change x = value env a at hx
      subst x
      apply ih (fun b h => ok b (List.mem_cons_of_mem _ h)) valid
      intro w prev
      specialize last w prev
      rw [List.map_cons, List.toArray_cons, ← Array.append_assoc] at last
      exact last

theorem forward {s : Store} {vs : Array Value} {args : List Code}
    {post : Array Value → Store → Prop} (c : Context) (ok : ∀ a ∈ args, simple a)
    (valid : Produced p s.constants s.memo)
    (last : ∀ u : Store, Produced p u.constants u.memo →
      post (vs ++ (args.map (value env)).toArray) u) :
    Arguments p env post s vs args := by
  rw [← List.append_nil args]
  exact forwardPrefix c ok valid (fun u h => .nil (last u h))

end BRec

end Lean.Kernel.VM.Refinement
