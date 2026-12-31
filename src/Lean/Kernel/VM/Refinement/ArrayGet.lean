/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Refinement.BRecAccumulatorRules
import all Lean.Kernel.VM.Refinement.BRecListAccRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
Validate the reduction of `Array.getInternal` to `List.get`. For each list cell,
check that zero returns its head and a successor continues on the tail with a
`Fin` containing the predecessor. The recursive call can use a different proof.
-/

namespace Lean.Kernel.VM.Refinement.ArrayGet
open Lean Derive
open Soundness (Closed Gives slots slots_closed fill fill_closed fill_replace run_ok holds)
open ArrayOps (Spine)

def args : List Pattern := [.hole 0, .hole 4, .hole 1, .hole 2]
def list := ArrayOps.head ``Array.toList
def index : Pattern :=
  .app (.app (.app (.const ``Fin.mk 0) (.app (.app (.const ``List.length 1) (.hole 0)) list))
    (.hole 1)) (.hole 2)

def get (xs i : Pattern) : Pattern := .app (.app (.app (.const ``List.get 1) (.hole 0)) xs) i
open BRec Accumulator

def inputs : List Pattern := [.hole 0,.hole 4,.hole 3]

-- Slot 1 is the recursive history, 2 the index, 3 the Fin and 4 its proof.
def step (f : Pattern) : Pattern :=
  .app (.app (.app f (.app (.app (.app (.const ``List.cons 1) (.hole 0))
    (.hole 5)) (.hole 6))) (.hole 1)) (.hole 3)

def test (next : Bool) : Case :=
  [⟨.call 3 [],``Fin.mk,[.hole 2,.hole 4]⟩,
    ⟨.call 2 [], if next then ``Nat.succ else ``Nat.zero, if next then [.hole 7] else []⟩]

def fixed : Nat → Pattern
  | 0 => .hole 0
  | _ => .stuck

def equations (c : Context) (f : Pattern) : Bool := Id.run do
  let some (.jump (.app (.proj ``PProd 0 (.hole 1)) t)) :=
    Derive.run c.env c.limit (test true) (step f) | return false
  let some (.ctor ``Fin.mk [.hole 7,pf]) := Derive.run c.env c.limit [] t | return false
  return t.bounded 0 && pf.bounded 0 &&
    decide (Derive.run c.env c.limit (test false) (step f) = some (.call 5 []))

def listCheck (raw : Context) : Bool :=
  let c : Context := ⟨raw.env,raw.limit,none⟩
  match c.env.find? ``List.get with
  | some (.defnInfo d) =>
    d.levelParams.length == 1 && d.safety == .safe && fits 1536 [d.value] &&
    match batch [] d.value inputs with
    | (.app (.app (.app (.app (.app (.const ``List.brecOn 2) (.hole 0)) m)
        (.hole 4)) f) (.hole 3),[]) =>
      m.bounded 0 && f.bounded 0 && decide (f.replace fixed = f) &&
        equations c f && (Accumulator.check c 1 BRec.list).isSome
    | _ => false
  | _ => false

def check (c : Context) (name : Name) : Bool :=
  match c.env.find? name with
  | some (.defnInfo d) =>
    d.levelParams.length == 1 && d.safety == .safe &&
      decide (batch [] d.value args = (get list index, [])) &&
      decide (Derive.run c.env c.limit [] index = some (.ctor ``Fin.mk [.hole 1, .hole 2])) &&
      ArrayOps.toList c.model && listCheck c
  | _ => false


variable {c : Context} {a b h i t : Spec.Term}
  {α : Type} {R : α → Spec.Term → Prop} {xs : List α} {x : α} {rest : Option α}
  {n : Nat}

def fn (f : Pattern) (a : Spec.Term) := fill (slots a a a a a) f

theorem fixedAt {f : Pattern} (ok : f.replace fixed = f)
    (a h b z t x y k : Spec.Term) : fill (slots a h b z t x y k) f = fn f a := by
  unfold fn
  rw [← ok, fill_replace, fill_replace]
  congr 1
  funext j
  match j with
  | 0 | _+1 => rfl

theorem loop {f go : Pattern} {m : Spec.Term}
    (law : Laws c go 1 BRec.list) (ok : equations c f) (valid : f.bounded 0)
    (fixed : f.replace fixed = f) (cm : Closed m) (ha : Closed a) (initial : Bool)
    (sp : Spine c.model R xs rest t) (ht : Closed t)
    (atIndex : xs[n]? = some x) (hb : Closed b) (hh : Closed h) (ci : Closed i)
    (hi : Returns c i [] (.ctor ``Fin.mk [b,h])) (hn : Returns c b [] (.nat n)) :
    ∃ u, R x u ∧ Closed u ∧ ArrayOps.Reduces c.model
      (.app (recur go initial m (fn f a) t BRec.list a) i) u := by
  have cf : Closed (fn f a) := fill_closed (ArrayOps.slots_default ha ha ha ha) valid
  simp only [equations,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i idx heq
  split at ok <;> try contradiction
  rename_i pf hidx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hclosed,hp⟩,zero⟩ := ok
  induction n generalizing xs t b h i initial
  all_goals
    cases sp <;> try contradiction
    rename_i v w hv cv cw tail head
    have move := law.cons (us := [i]) initial cm cf ht (by simpa using ci)
      rfl ha cv cw (.of_gives head)
    let hist := history go m (fn f a) w a
    have ch : Closed hist := law.start.history_closed cm cf cw a ha
  case zero.cons =>
    simp at atIndex; subst x
    refine ⟨v,hv,cv,fun out hout => (move (.of_gives ?_)).gives⟩
    rw (occs := .pos [1]) [← fixedAt fixed a hist b i h v w .stuck]
    refine run_ok (ctx := c.model) (slots_closed ha ch hb ci hh cv cw) ?_ zero hout
    intro z hz
    simp [test] at hz
    rcases hz with rfl|rfl
    · exact ⟨_,hi.gives,fun _ => rfl⟩
    · exact ⟨_,hn.gives,fun _ => rfl⟩
  case succ.cons n ih _ _ =>
    let l := Spec.Term.lit (.natVal n)
    let σ := slots a hist b i h v w l
    have hl : Closed l := fun _ _ => rfl
    have hs : ∀ i, Closed (σ i) := slots_closed ha ch hb ci hh cv cw l hl
    have hfin : Returns c (fill σ idx) [] (.ctor ``Fin.mk [l,fill σ pf]) :=
      .of_gives (run_ok hs (by simp [holds]) hidx ⟨0,fun _ _ => rfl⟩)
    obtain ⟨u,hu,cu,red⟩ := ih false tail cw atIndex hl (fill_closed hs hp)
      (fill_closed hs hclosed) hfin ⟨1,rfl⟩
    refine ⟨u,hu,cu,fun out hout => (move (.of_gives ?_)).gives⟩
    rw (occs := .pos [1]) [← fixedAt fixed a hist b i h v w l]
    refine run_ok (ctx := c.model) hs ?_ heq (red out hout)
    intro z hz
    simp [test] at hz
    rcases hz with rfl|rfl
    · exact ⟨_,hi.gives,fun _ => rfl⟩
    · exact ⟨_,hn.gives,fun _ => rfl⟩

theorem spine_get (ok : listCheck c) (sp : Spine c.model R xs rest t)
    (atIndex : xs[n]? = some x) (ha : Closed a) (ht : Closed t) (ci : Closed i)
    (hb : Closed b) (hh : Closed h) (hi : Returns c i [] (.ctor ``Fin.mk [b,h]))
    (hn : Returns c b [] (.nat n)) :
    ∃ u, R x u ∧ Closed u ∧ ArrayOps.Reduces c.model (apps (.const ``List.get 1) [a,t,i]) u := by
  unfold listCheck at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨arity,safe⟩,_⟩,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i m f he
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨bd,valid⟩,fixed⟩,eqs⟩,⟨go,law⟩,_⟩ := ok
  have cl := ArrayOps.slots_default ha hb ci ht
  have rules : Laws c go 1 BRec.list :=
    ⟨⟨law.start.base,law.start.step,law.start.fresh,law.start.bounded⟩,
      ⟨law.step.base,law.step.step,law.step.fresh,law.step.bounded⟩⟩
  obtain ⟨u,hu,cu,red⟩ := loop rules eqs valid fixed (fill_closed cl bd) ha true
    sp ht atIndex hb hh ci hi hn
  refine ⟨u,hu,cu,fun out hout => ?_⟩
  apply Returns.gives
  apply (Returns.apps_iff _).mpr
  apply Reduces.delta (show Spec.primitive? c.env c.limit ``List.get 1 = none by rfl) hd arity (by
    cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  rw [List.append_nil]
  refine Returns.of_gives (Soundness.batch_nil cl d.value inputs ?_)
  rw [he]
  have ret := red out hout
  rw [← fixedAt fixed a a b i t .stuck .stuck .stuck] at ret
  exact ret

variable {P : ValueRep c} {s : Store} {vs : Array Value}

-- Symbolic reduction determines the head constructor. The element relation
-- must depend only on this observation. This excludes function spaces.
def AtHead (P : ValueRep c) : Prop :=
  ∀ ⦃v t u⦄, ArrayOps.Reduces c.model t u → P.holds v u → P.holds v t

theorem AtHead.nat : AtHead (NatRep c) := by
  intro v t u red h
  exact h.imp_left fun ⟨n, e, bd, ret⟩ => ⟨n, e, bd, .of_gives (red _ ret.gives)⟩

theorem AtHead.bool : AtHead (BoolRep c) := by
  intro v t u red h
  exact h.imp_left fun ⟨b, e, ret⟩ => ⟨b, e, .of_gives (red _ ret.gives)⟩

theorem AtHead.array : AtHead (ArrayRep P) := by
  intro v t u red h
  obtain ⟨ts, ret, fields⟩ := h
  exact ⟨ts, .of_gives (red _ ret.gives), fields⟩

theorem getInternal (ok : check c ``Array.getInternal) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (ch : Closed h)
    (base : (ArrayRep P).holds (.array vs, s) t)
    (idx : Returns c b [] (.nat n)) (bound : n < vs.size) :
    P.holds (vs[n], s) (apps (.const ``Array.getInternal 1) [a,t,b,h]) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i defn lookup
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨arity, safe⟩, body⟩, fin⟩, projection⟩, checked⟩ := ok
  let σ := slots a b h a t
  have closed : ∀ i, Closed (σ i) := slots_closed ca cb ch ca ct (fun _ _ => rfl) (fun _ _ => rfl)
  have sp := ArrayEdit.project projection ca ct base
  have hn : vs.toList[n]? = some vs[n] := by simp [bound]
  have hi : Returns c (fill σ index) [] (.ctor ``Fin.mk [b,h]) :=
    .of_gives (run_ok closed (by simp [holds]) fin ⟨0,fun _ _ => rfl⟩)
  have cv : Closed (ArrayEdit.view a t) := fill_closed closed (p := list) rfl
  obtain ⟨u, rel, _, red⟩ := spine_get checked sp hn ca cv
    (fill_closed closed (p := index) rfl) cb ch hi idx
  refine stable ?_ rel
  intro v hv
  apply Returns.gives
  apply (Returns.apps_iff [a,t,b,h]).mpr
  apply Reduces.delta (n := ``Array.getInternal) rfl lookup arity (by
    cases e : defn.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  refine Returns.of_gives (Soundness.batch_nil closed defn.value args ?_)
  rw [body]
  exact red v hv

def read (v i : Value) : Value :=
  match v, i with
  | .array xs, .nat n => if h : n < xs.size then xs[n] else .stuck ``Array.getInternal
  | _, _ => .stuck ``Array.getInternal

theorem builtin : builtin? ``Array.getInternal = some (.read 4 1 read) := rfl

theorem read_eq (bound : n < vs.size) : read (.array vs) (.nat n) = vs[n] := by
  simp [read, bound]

theorem runGet {f : Prim} (link : builtin? ``Array.getInternal = some f)
    (ok : check c ``Array.getInternal) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (ch : Closed h)
    (base : (ArrayRep P).holds (.array vs, s) t)
    (idx : Returns c b [] (.nat n)) (bound : n < vs.size) :
    P.holds (f.run #[.erased, .array vs, .nat n, .erased], s)
      (apps (.const ``Array.getInternal 1) [a,t,b,h]) := by
  rw [builtin] at link
  cases link
  change P.holds (read (.array vs) (.nat n), s) _
  rw [read_eq bound]
  exact getInternal ok stable ca ct cb ch base idx bound


def result (read : Value → Value → Value) (v w : Value) : EvalM Value := do
  if let .stuck .. := v then return v
  if let .stuck .. := w then return w
  let r := read v w
  unless r matches .stuck .. do modify fun s => { s with reads := s.reads + 1 }
  return r

theorem result_eq (read : Value → Value → Value) (v w : Value) (s : Store) :
    result read v w s = (binaryResult read v w,
      if binaryResult read v w matches .stuck .. then s else {s with reads := s.reads + 1}) := by
  unfold result binaryResult
  generalize read v w = r
  have count : (do
      unless r matches .stuck .. do modify fun s => { s with reads := s.reads + 1 }
      return r : EvalM Value) s =
      (r, if r matches .stuck .. then s else {s with reads := s.reads + 1}) := by
    cases r <;> rfl
  cases v <;> try rfl
  all_goals cases w <;> first | rfl | exact count

theorem result_spent (read : Value → Value → Value) (v w : Value) : NoRefuel (result read v w) := by
  intro s h
  rw [result_eq]
  split <;> exact h

theorem AtHead.scalar (ty : ScalarType) : AtHead (ty.rep c) := by
  intro v t u red h
  exact ScalarType.observes h fun _ ret => .of_gives (red _ ret.gives)

theorem read_scalar (ok : check c ``Array.getInternal) {ty : ScalarType} {v w : Value}
    {s₁ s₂ : Store} (ca : Closed a) (ct : Closed t) (cb : Closed b) (ch : Closed h)
    (base : (StoredArrayRep (ty.rep c)).holds (v, s₁) t) (idx : (NatRep c).holds (w, s₂) b) :
    (ty.rep c).holds (binaryResult read v w, s) (apps (.const ``Array.getInternal 1) [a,t,b,h]) := by
  obtain ⟨vs, eq, _, base⟩ | ⟨why, eq⟩ := base
  case inr =>
    change v = .stuck why at eq
    subst v
    exact ty.stuck _ _ _ _
  change v = .array vs at eq
  subst v
  rcases idx with ⟨n, e, _, hn⟩ | ⟨r,e⟩
  · change w = .nat n at e
    subst w
    change (ty.rep c).holds (read (.array vs) (.nat n), s) _
    by_cases hn' : n < vs.size
    · rw [read_eq hn']
      exact ScalarType.restate
        (getInternal ok (.scalar ty) ca ct cb ch (s := s₁) base hn hn') _
    · simp [read, hn']
      exact ty.stuck _ _ _ _
  · change w = .stuck r at e
    subst w
    exact ty.stuck _ _ _ _


/-- The saturated read executes directly in `eval`. Its two evaluated operands
are the array and the index. The offset depends on the source operation. -/
theorem evalRead {p : Program} {id d off : Nat} {env : Array Value} {args : Array Code}
    {read : Value → Value → Value} {P Q R : ValueRep c} {out : Spec.Term}
    (valid : Produced p s.constants s.memo) (bound : id < p.decls.size)
    (entry : Implements p.decls[id]!.op (.read 4 off read))
    (size : args.size = 4)
    (base : ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p P) s (demand p d env args[off]!) t)
    (idx : ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p Q) s (demand p d env args[off+1]!) b)
    (step : ∀ ⦃v w s₁ s₂ s⦄, P.holds (v,s₁) t → Q.holds (w,s₂) b →
      R.holds (binaryResult read v w,s) out) :
    Realizes (Remember p R) s (eval p (d+1) env (.call id args)) out := by
  obtain ⟨key, cert, entry⟩ := entry
  rw [eval.eq_def]
  apply Realizes.tick
  intro live
  have nonempty : args.isEmpty = false := by simp [Array.isEmpty, size]
  simp only [entry_eq p _ id bound, entry, nonempty, size,
    Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and,
    BEq.rfl, ite_true, get_bind_eq, exposePair_demand] at live ⊢
  have next (s₀ : Store) (valid : Produced p s₀.constants s₀.memo) :
      Realizes (Remember p R) s₀ (do
        let v ← demand p d env args[off]!
        let w ← demand p d env args[off+1]!
        result read v w) out := by
    refine Realizes.bind (base _ valid) ?_ ?_
    · exact fun v => NoRefuel.bind (NoRefuel.demand _ _ _ _) (result_spent read v)
    intro v s₁ hv
    refine Realizes.bind (idx _ hv.2) (result_spent read v) ?_
    intro w s₂ hw _
    rw [result_eq]
    refine ⟨step hv.1 hw.1, ?_⟩
    split <;> exact hw.2
  split at live
  · rename_i h
    rw [ite_eq_left h]
    exact next {debit s with calls := s.calls.modify id (· + 1)} valid live
  · rename_i h
    rw [ite_eq_right h]
    exact next (debit s) valid live

theorem evalGet {p : Program} {id d : Nat} {env : Array Value} {x y : Code}
    {ty : ScalarType} (ok : check c ``Array.getInternal)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (ch : Closed h)
    (valid : Produced p s.constants s.memo) (bound : id < p.decls.size)
    (entry : Implements p.decls[id]!.op (.read 4 1 read))
    (base : ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p (StoredArrayRep (ty.rep c))) s (demand p d env x) t)
    (idx : ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p (NatRep c)) s (demand p d env y) b) :
    Realizes (Remember p (ty.rep c)) s
      (eval p (d+1) env (.call id #[.erased,x,y,.erased]))
      (apps (.const ``Array.getInternal 1) [a,t,b,h]) := by
  exact evalRead (P := StoredArrayRep (ty.rep c)) (Q := NatRep c) valid bound entry rfl
    base idx (fun _ _ _ _ _ hv hw => read_scalar ok ca ct cb ch hv hw)

end Lean.Kernel.VM.Refinement.ArrayGet
