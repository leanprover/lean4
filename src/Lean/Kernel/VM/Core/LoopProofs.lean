/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Maker
import all Lean.Kernel.VM.Refinement.MemoRun
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Core.Layout
import all Lean.Kernel.VM.Core.Dispatch
import all Lean.Kernel.VM.Core.Recursive
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-!
A recursive call changes the major premise and discards the fields of the
current constructor. Induction on the major value justifies delaying each recursive call independently.
-/

namespace Lean.Kernel.VM.Core.Loop
open Lean Refinement

variable {env : Decls} {e : Expr} {Γ : List Slot} {r : Eliminator env e}
  {p : Program} {src : ScalarType} {out : MethodResult} {z : Row}
  {body x y : Code} {id : Nat} {xs : Array Value} {ρ : Locals}

def args (Γ : List Slot) (src : ScalarType) (z : Row) :=
  Cases.frame (.value src :: Γ) z.fields true

def moves (Γ : List Slot) (src : ScalarType) (z : Row) (j : Nat) :=
  #[(Γ.length,(args Γ src z).length-1-j)]

def code (r : Eliminator env e) (Γ : List Slot) (arms : Array Code) :=
  Code.cases r.recursor.getMajorInduct (.var Γ.length) r.names arms

structure Link (p : Program) (id : Nat) (Γ : List Slot) (body : Code) : Prop where
  bound : id < p.decls.size
  op : p.decls[id]!.op = .body body
  arity : p.decls[id]!.arity = Γ.length+1

-- A packed list gets smaller when its offset advances even though it
-- retains the array that stores the original prefix.
noncomputable def weight : Value → Nat
  | .chunk xs i tail => sizeOf xs - i + sizeOf tail + 1
  | x => sizeOf x

theorem leSize (v : Value) : weight v ≤ sizeOf v := by
  cases v <;> simp [weight] <;> omega

theorem indexSize (xs : Array Value) (i : Nat) (hi : i < xs.size) :
    sizeOf xs[i] + i < sizeOf xs := by
  cases xs with
  | mk l =>
    suffices ∀ (i : Nat) (hi : i < l.length), sizeOf l[i] + i < sizeOf l by
      simpa using Nat.lt_trans (this i hi) (by simp : sizeOf l < sizeOf (Array.mk l))
    clear hi i
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rintro (_|i) h
      · simp; omega
      · have := ih i (by simpa using h)
        simp only [List.getElem_cons_succ,List.cons.sizeOf_spec]
        omega

theorem packed {xs : Array Value} {i : Nat} {tail a : Value} (hi : i < xs.size)
    (mem : a ∈ #[xs[i], if i + 1 == xs.size then tail else .chunk xs (i+1) tail]) :
    weight a < weight (.chunk xs i tail) := by
  have large := indexSize xs i hi
  simp at mem
  rcases mem with rfl | rfl
  · have := leSize xs[i]
    conv => rhs; rw [weight]
    omega
  · split
    · have := leSize tail
      conv => rhs; rw [weight]
      omega
    · simp only [weight]
      omega

def Admits (ind : Name) (ty : ScalarType) : Prop :=
  ind = ``Nat ∨ ind = ``List ∨
    ∀ {c : Refinement.Context} {v s t}, (ty.rep c).holds (v,s) t →
      (∃ n k vs, v = .ctor n k vs) ∨ ∃ why, v = .stuck why

def admits (ind : Name) (ty : ScalarType) : Option (PLift (Admits ind ty)) := do
  if h : ind = ``Nat ∨ ind = ``List then
    return ⟨h.elim Or.inl (Or.inr ∘ Or.inl)⟩
  match (dependent := true) ty with
  | .family .. => return ⟨.inr (.inr (by
      intro c v s t h
      change FamilyValue _ _ _ _ _ at h
      cases h <;> simp))⟩
  | .tree .. => return ⟨.inr (.inr (by
      intro c v s t h
      change TreeValue _ _ _ _ _ _ at h
      cases h <;> simp))⟩
  | _ => none

theorem smaller {ind names v a s t} {fields : Array Value} (view : HasFields p)
    (legal : Admits ind src) (major : (src.rep (contextAt env p)).holds (v,s) t)
    (shape : Shape p ind names v z fields) (mem : a ∈ fields) : weight a < weight v := by
  cases shape with
  | direct h =>
    subst v
    exact Nat.lt_trans (Nat.lt_of_le_of_lt (leSize _) (Array.sizeOf_lt_of_mem mem)) (by simp [weight]; omega)
  | @nat n h get _ =>
    subst v
    rcases legal with rfl | rfl | boxed
    · cases n with
      | zero =>
        rw [view] at get
        have empty : fields = #[] := congrArg Prod.snd (Option.some.inj get.symm)
        simp [empty] at mem
      | succ i =>
        rw [view] at get
        have one : fields = #[.nat i] := congrArg Prod.snd (Option.some.inj get.symm)
        rw [one] at mem
        simp at mem
        subst a
        simp [weight]
    · rw [view] at get; contradiction
    · rcases boxed major with ⟨_,_,_,h⟩ | ⟨_,h⟩ <;> contradiction
  | integer h get _ | array h get _ | str h get _ | bytes h get _ =>
    subst v
    rcases legal with rfl | rfl | boxed
    · rw [view] at get; contradiction
    · rw [view] at get; contradiction
    · rcases boxed major with ⟨_,_,_,h⟩ | ⟨_,h⟩ <;> contradiction
  | @chunk xs start tail h get _ =>
    subst v
    rcases legal with rfl | rfl | boxed
    · rw [view] at get; contradiction
    · rw [view] at get
      simp [Lean.Kernel.VM.fields,Value.consView] at get
      split at get
      · rename_i heq
        split at heq
        · rename_i hi
          cases heq
          have eq := congrArg Prod.snd (Option.some.inj get)
          dsimp only at eq
          rw [← eq] at mem
          apply packed hi
          simpa using mem
        · contradiction
      · contradiction
    · rcases boxed major with ⟨_,_,_,h⟩ | ⟨_,h⟩ <;> contradiction

theorem update (xs fields : Array Value) (v w : Value) :
    ((xs.push v ++ fields).set! xs.size w).shrink (xs.size+1) = xs.push w := by
  apply Array.toList_inj.mp
  simp only [Array.toList_shrink, Array.toList_set!, Array.toList_append,
    Array.toList_push, List.append_assoc, List.cons_append, List.nil_append]
  rw [List.set_append_right _ _ (by simp)]
  rw [← Array.length_toList (xs := xs), List.take_length_add_append]
  simp

def ReadyAt (env : Decls) (p : Program) (Γ : List Slot) (src : ScalarType)
    (body : Code) (e : Expr) (out : MethodResult) (v : Value) : Prop :=
  ∀ {xs ρ t}, EnoughBytes (contextAt env p) → Slots (contextAt env p) p Γ xs ρ →
    ∀ (cl : Soundness.Closed t) (d : Nat) (s : Store), (src.rep (contextAt env p)).holds (v,s) t →
      Produced p s.constants s.memo →
      Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
        (eval p d (xs.push v) body) ((ρ.push t cl).read e)

-- A child jump can occur while another closure, or the dummy operand
-- used to force this one, is present after the fields.
def CallsAt (env : Decls) (p : Program) (Γ : List Slot) (src : ScalarType)
    (z : Row) (e : Expr) (out : MethodResult) (id : Nat) (vs : Array Value) (σ : Locals) : Prop :=
  ∀ i, i < Cases.count z.fields → (args Γ src z)[i]? = some (.value src) →
    ∀ (extra : Array Value) (d : Nat) (s : Store), Produced p s.constants s.memo →
      Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
        (eval p d (vs ++ extra) (.jump id (moves Γ src z i)))
        ((replace (Cases.count z.fields) i σ).read e)

theorem childJumps {v : Value} {t : Spec.Term} {σ : Locals} {fields : Array Value}
    (link : Link p id Γ body) (ih : ∀ a, weight a < weight v → ReadyAt env p Γ src body e out a)
    (limit : EnoughBytes (contextAt env p)) (slots : Slots (contextAt env p) p Γ xs ρ)
    (cl : Soundness.Closed t)
    (frame : Slots (contextAt env p) p (args Γ src z) (xs.push v ++ fields) σ)
    (shift : Cases.drop (Cases.count z.fields) σ = ρ.push t cl)
    (less : ∀ a ∈ fields, weight a < weight v) :
    CallsAt env p Γ src z e out id (xs.push v ++ fields) σ := by
  intro i hi item extra depth s valid
  cases depth with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    have len (ts : FieldTypes) (Δ : List Slot) :
        (Cases.frame Δ ts true).length = Δ.length + Cases.count ts := by
      induction ts using FieldTypes.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True)
          generalizing Δ with
      | nil => rfl
      | cons _ _ _ it | saturated _ _ _ _ _ it | method _ _ _ _ _ it =>
        rw [Cases.frame,it,List.length_cons,Cases.count]; omega
      | _ => trivial
    let j := (args Γ src z).length - 1 - i
    have size : (args Γ src z).length = xs.size+1+Cases.count z.fields := by
      simp only [args,len,List.length_cons,slots.size]
    have big : j < (xs.push v ++ fields).size := by rw [frame.size]; unfold j; omega
    let a := (xs.push v ++ fields)[j]!
    have atField : a ∈ fields := by
      unfold a
      rw [getElem!_pos,Array.getElem_append_right (by rw [Array.size_push]; unfold j; omega)]
      · exact Array.getElem_mem ..
      · exact big
    refine jumpAt (ys := xs.push a) link.bound link.op link.arity ?_ ?_
    · have eq : (xs.push v ++ fields ++ extra)[j]! = a := by
        unfold a
        rw [getElem!_pos,Array.getElem_append_left big,getElem!_pos] <;> first | exact big | rw [Array.size_append]; omega
      unfold j at eq
      simp only [moves,moveSlots, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
        pure_bind, Id.run_pure, eq, ← slots.size]
      rw [Array.append_assoc]
      exact update xs (fields ++ extra) v a
    unfold replace
    rw [shift]
    exact ih a (less a atField) limit slots (σ.closed i) d _ (frame.valid i _ item _)
      (by rwa [countCall_constants,countCall_memo])

def input (delay : Bool) (out : MethodResult) := if delay then Slot.delayed out 0 else out.slot

def inputs (delay : Nat → Bool) (out : MethodResult) (indices : List Nat) (Γ : List Slot) :=
  indices.foldl (fun Δ i => input (delay i) out :: Δ) Γ

-- The minor already expects a thunk. When the result is shared, evaluate
-- the child once and capture its value at the next free slot.
def child (delay share : Bool) (j : Nat) (call : Code) : Code :=
  if delay then
    if share then .letE call (.lam 1 (.var j)) else .lam 1 call
  else call

def bindCalls (Γ : List Slot) (src : ScalarType) (z : Row) (id : Nat) (delay : Nat → Bool)
    (share : List Nat) (y : Code) : Nat → List Nat → Code
  | _, [] => y
  | j, i :: rest =>
    let call := Code.jump id (moves Γ src z i)
    .letE (child (delay i) (share.contains i) j call) (bindCalls Γ src z id delay share y (j+1) rest)

theorem capture {c : Refinement.Context} {j d : Nat} {s : Store} {t : Spec.Term}
    (size : xs.size = j)
    (call : ∀ k, Realizes (Remember p (out.slot.rep c p)) (debit s) (eval p k xs x) t) :
    Realizes (Remember p ((Slot.delayed out 0).rep c p)) s
      (eval p d xs (.letE x (.lam 1 (.var j)))) t := by
  subst j
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    refine Realizes.bind (call d) (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro v s' h
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      rw [eval.eq_def]
      apply Realizes.tick
      refine fun _ => ⟨?_,h.2⟩
      intro k u prev
      refine Realizes.applySaturated (xs := #[.nat 0]) (by simp) ?_
      intro m
      have get : ((xs.push v) ++ #[Value.nat 0])[xs.size]! = v := by
        rw [getElem!_pos _ _ (by simp; omega), Array.getElem_append_left (by simp)]
        simp
      simp only [Bool.false_eq_true, ite_false]
      rw [← show out.slot.rep c p = out.rep c p by cases out <;> rfl]
      apply Realizes.var
      rw [get]
      exact ⟨out.slot.independent c p h.1 _,prev⟩

theorem runCalls {d : Nat} {s : Store} {vs extra : Array Value} {σ τ : Locals} {Δ : List Slot}
    {indices : List Nat} {b : Expr} {delay : Nat → Bool} {share : List Nat}
    (limit : EnoughBytes (contextAt env p)) (calls : CallsAt env p Γ src z e out id vs σ)
    (frame : Slots (contextAt env p) p Δ (vs ++ extra) τ)
    (bound : ∀ i ∈ indices, i < Cases.count z.fields)
    (items : ∀ i ∈ indices, (args Γ src z)[i]? = some (.value src))
    (rhs : Parameter (contextAt env p) p (inputs delay out indices Δ) y b out.slot)
    (valid : Produced p s.constants s.memo) :
    Realizes (Remember p (out.slot.rep (contextAt env p) p)) s
      (eval p d (vs ++ extra) (bindCalls Γ src z id delay share y Δ.length indices))
      ((indices.foldl (bindChild e (Cases.count z.fields) σ) τ).read b) := by
  induction indices generalizing Δ d s extra τ with
  | nil => exact rhs.sound limit frame d s valid
  | cons i rest ih =>
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      let call := Code.jump id (moves Γ src z i)
      let γ := replace (Cases.count z.fields) i σ
      have ready := calls i (bound _ List.mem_cons_self) (items _ List.mem_cons_self)
      have use : Realizes (Remember p ((input (delay i) out).rep (contextAt env p) p)) (debit s)
          (eval p d (vs ++ extra) (child (delay i) (share.contains i) Δ.length call)) (γ.read e) := by
        cases delay i with
        | false => exact ready _ _ _ valid
        | true =>
          cases share.contains i
          case true => exact capture frame.size (fun j => ready _ j _ valid)
          cases d with
          | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
          | succ d =>
            rw [eval.eq_def]
            apply Realizes.tick
            refine fun _ => ⟨?_,valid⟩
            intro k u prev
            refine Realizes.applySaturated (xs := #[.nat 0]) (by simp) ?_
            intro j
            simp only [Bool.false_eq_true, ite_false]
            rw [Array.append_assoc,← show out.slot.rep (contextAt env p) p = out.rep (contextAt env p) p by
              cases out <;> rfl]
            exact ready _ _ _ prev
      change Realizes _ s (eval _ _ _ (.letE _ _)) _
      rw [eval_letE]
      apply Realizes.tick
      refine Realizes.bind use (fun _ => NoRefuel.eval _ _ _ _) ?_
      intro u s' h
      have plain : (input (delay i) out).plain := by cases delay i <;> cases out <;> rfl
      have next := frame.pushParameter (γ.read_closed e) plain h.1
      rw [Array.push_eq_append,Array.append_assoc] at next
      rw [Array.push_eq_append,Array.append_assoc]
      exact ih next (fun _ m => bound _ (List.mem_cons_of_mem _ m))
        (fun _ m => items _ (List.mem_cons_of_mem _ m)) rhs h.2

def Accepts (p : Program) (r : Eliminator env e) (Γ : List Slot) (src : ScalarType)
    (z : Row) (id : Nat) (x : Code) (out : MethodResult) : Prop :=
  ∀ {vs ρ d fields σ v us}, EnoughBytes (contextAt env p) →
    Slots (contextAt env p) p (args Γ src z) (vs ++ fields) σ →
    Returns (context env) (ρ.read r.major) [] v →
    Spec.unpack r.inductiveVal v = some (z.name,us) →
    Cases.drop (Cases.count z.fields) σ = ρ →
    (List.range (Cases.count z.fields)).reverse.map σ.subst = us →
    CallsAt env p Γ src z e out id (vs ++ fields) σ →
    ∀ s, Produced p s.constants s.memo →
      Realizes (Remember p (out.slot.rep (contextAt env p) p)) s (eval p d (vs ++ fields) x) (ρ.read e)

theorem base (h : Branch p r (.value src :: Γ) z x out) :
    Accepts p r Γ src z id x out := by
  intro vs ρ d fields σ v us limit frame ret view shift values _
  exact h d vs ρ limit frame ret view shift values

theorem advance {delay : Nat → Bool} {share : List Nat} (step : Step r z)
    (items : ∀ i ∈ step.indices, (args Γ src z)[i]? = some (.value src))
    (rhs : Parameter (contextAt env p) p (inputs delay out step.indices (args Γ src z))
      y step.body out.slot) :
    Accepts p r Γ src z id (bindCalls Γ src z id delay share y (args Γ src z).length step.indices) out := by
  intro vs ρ d fields σ v us limit frame ret view shift values calls s valid
  refine Realizes.expand ?_ (step.source ρ σ ret view shift values)
  simpa only [Array.append_empty] using
    runCalls (d := d) (extra := #[]) limit calls (by simpa using frame) step.bound items rhs valid

def IsValue (c : Refinement.Context) (x : Value) : ValueRep c where
  holds v _ := v.1 = x
  expand _ _ _ _ h := h

theorem read {v : Value} {t : Spec.Term} {s : Store} {d : Nat} {i : Nat}
    (len : xs.size = i) (valid : Produced p s.constants s.memo)
    (h : (src.rep (contextAt env p)).holds (v,s) t) :
    Realizes (Remember p (IsValue (contextAt env p) v)) s
      (demand p d (xs.push v) (.var i)) t := by
  subst i
  cases d with
  | zero => rw [demand.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    have idx : (xs.push v)[xs.size]! = v := by simp
    rw [demand.eq_def]
    simp only [idx]
    have := ScalarType.notThunk h
    cases v <;> first | exact fun _ => ⟨rfl,valid⟩ | exact False.elim (this _ rfl)

-- Only recursive jumps enter the memoized body. The initial evaluation
-- has no earlier child result to reuse.
def entry (memo : Bool) (id : Nat) (body : Code) :=
  if memo then Code.memo id body else body

theorem readyEntry {memo : Bool} {v : Value}
    (link : Link p id Γ (entry memo id body)) (run : ReadyAt env p Γ src body e out v) :
    ReadyAt env p Γ src (entry memo id body) e out v := by
  cases memo with
  | false => exact run
  | true =>
    intro xs ρ t limit slots cl d s major valid
    cases d with
    | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
    | succ d =>
      apply Realizes.memo valid ⟨link.bound,link.op⟩ _ (out.slot.independent _ _)
      exact fun _ u ok => run limit slots cl _ u (ScalarType.restate major u) ok

theorem loop {memo : Bool} {rows : List Row} {arms : Array Code} (view : HasFields p)
    (slot : r.major = .bvar 0) (layout : Covers r src rows)
    (legal : Admits r.recursor.getMajorInduct src)
    (link : Link p id Γ (entry memo id (code r Γ arms)))
    (table : ∀ z ∈ rows, Accepts p r Γ src z id arms[z.tag]! out)
    (v : Value) : ReadyAt env p Γ src (code r Γ arms) e out v := by
  induction v using WellFounded.induction (WellFoundedRelation.measure weight).wellFounded with
  | h v ih =>
    intro xs ρ t limit slots cl d s major valid
    cases d with
    | zero =>
      rw [eval.eq_def]
      exact fun h => False.elim (h rfl)
    | succ d =>
      refine dispatchVia (out := out) view s (read slots.size valid (ScalarType.restate major (debit s))) ?_
      intro w u eq valid'
      change w = v at eq
      subst w
      rcases layout p view _ _ _ major with ⟨z,fields,us,w,mem,shape,lookup,ret,unpack,cells⟩ | stuck
      · obtain ⟨σ,next,shift,vals⟩ := Cases.pushWith (methods := true) (fun _ => rfl) u
          (slots.pushTerm cl major) cells
        rw [Array.toArray_toList] at next
        have calls := childJumps link (fun a h => readyEntry link (ih a h)) limit slots cl next shift
          (fun _ => smaller view legal major shape)
        refine .inl ⟨z,fields,shape,lookup,table z mem limit next ?_ unpack shift vals calls u valid'⟩
        rw [slot]
        exact ret
      · exact .inr stuck

theorem sound {memo : Bool} {source : Expr} {root : Root env source} {major : Code} {arms : Array Code}
    {rows : List Row} (view : HasFields p)
    (number : NatCode (contextAt env p) p Γ major root.major src)
    (layout : Covers root.recursor src rows) (plain : out.slot.plain)
    (legal : Admits root.recursor.recursor.getMajorInduct src)
    (link : Link p id Γ (entry memo id (code root.recursor Γ arms)))
    (table : ∀ z ∈ rows, Accepts p root.recursor Γ src z id arms[z.tag]! out) :
    Parameter (contextAt env p) p Γ (.letE major (code root.recursor Γ arms)) source out.slot := by
  refine ⟨plain,?_⟩
  intro xs ρ limit slots d s valid
  cases d with
  | zero =>
    rw [eval.eq_def]
    exact fun h => False.elim (h rfl)
  | succ d =>
    rw [eval_letE,← root.source ρ]
    apply Realizes.tick
    refine Realizes.bind (number.sound limit slots d _ valid) (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro v u h
    exact loop view root.slot layout legal link table v limit slots (ρ.read_closed _) d u h.1 h.2

end Lean.Kernel.VM.Core.Loop
