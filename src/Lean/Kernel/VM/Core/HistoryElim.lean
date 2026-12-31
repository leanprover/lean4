/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.HistoryPair
import all Lean.Kernel.VM.Core.TreeSelect
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.DeriveProofs

/-! Eliminating a history pair checks that the pair exists. Both fields share the
same closure. A field either requests a result or advances the path. -/

namespace Lean.Kernel.VM.Core.History
open Lean Refinement
open Soundness (Closed)

variable {c : Refinement.Context} {p : Program} {Γ : List Slot} {xs : Array Value}
  {out result : MethodResult} {ρ : Locals} {t a b : Spec.Term} {j offset d : Nat} {s : Store}
  {x : Code} {e y : Expr}

theorem copy {R : ValueRep c} {slot : Slot} {idx : Nat}
    (valid : Produced p s.constants s.memo) (slots : Slots c p Γ xs ρ)
    (plain : slot.plain) (closed : Closed a) (arg : ∀ s, (slot.rep c p).holds (xs[idx]!,s) a)
    (body : ∀ {vs} (d : Nat) (u : Store), Produced p u.constants u.memo →
      Slots c p (slot :: Γ) vs (ρ.push a closed) → Realizes R u (eval p d vs x) t) :
    Realizes R s (eval p d xs (.letE (.var idx) x)) t := by
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    rw [eval_letE]
    apply Realizes.tick
    have read : Realizes (Remember p (slot.rep c p)) (debit s)
        (eval p d xs (.var idx)) a := by
      cases d with
      | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
      | succ d => exact Realizes.var ⟨arg _,valid⟩
    refine Realizes.bind read (fun _ => NoRefuel.eval _ _ _ _) ?_
    intro v u h
    exact body d u h.2 (slots.pushParameter (s := u) closed plain h.1)

theorem inspected (ret : Returns c (checkedPair c t) [] (.nat j)) : HistoryPair c t := by
  by_cases h : HistoryPair c t
  · exact h
  simp only [checkedPair,ite_eq_right h] at ret
  obtain ⟨_|k,e⟩ := ret <;> contradiction

structure Plan (env : Decls) (Γ : List Slot) (j : Nat) (major : Expr) where
  slot : Slot
  idx : Γ[j]? = some slot
  test : Code
  fst : Slot
  snd : Slot
  first : fst.plain
  second : snd.plain
  inspect : ∀ (p : Program) {xs ρ}, EnoughBytes (contextAt env p) →
    Slots (contextAt env p) p Γ xs ρ → ∀ k s, Produced p s.constants s.memo →
      Realizes (Remember p (ScalarType.nat.rep (contextAt env p))) s
        (eval p k xs test) (checkedPair (contextAt env p) (ρ.read major))
  fields : ∀ (p : Program) (ρ : Locals) {v : Value × Store},
    (slot.rep (contextAt env p) p).holds v (ρ.subst j) →
    (fst.rep (contextAt env p) p).holds v (.proj ``PProd 0 (ρ.read major)) ∧
    (snd.rep (contextAt env p) p).holds v (.proj ``PProd 1 (ρ.read major))

def split (idx : Nat) (test x : Code) :=
  Code.natLet test (.letE (.var idx) (.letE (.var idx) x))

-- Descending through a tail changes only the request index. Both inspection
-- and execution still use the original closure.
theorem advance {v : Value × Store} {path : List Bool}
    (tail : path.all id) (arg : ((Slot.below out offset).rep c p).holds v t) :
    ((Slot.below out (offset + path.length)).rep c p).holds v (historyAt path t) := by
  induction path generalizing offset t with
  | nil => exact arg
  | cons b path ih =>
    simp only [List.all_cons, Bool.and_eq_true, id_eq] at tail
    rcases tail with ⟨rfl,tail⟩
    rw [List.length_cons,show offset + (path.length + 1) = offset + 1 + path.length by omega]
    apply ih tail
    intro q i k s valid
    rw [show offset + 1 + i = offset + (i+1) by omega]
    exact arg q (i+1) k s valid

theorem advanceTree {v : Value × Store} {path pre : List Bool}
    {shape root : BelowShape}
    (arg : ((Slot.treeBelow out shape root pre).rep c p).holds v t) :
    ((Slot.treeBelow out shape root (pre ++ path)).rep c p).holds v (historyAt path t) := by
  intro q bs k u ok
  rw [List.append_assoc]
  have ret := arg q (path ++ bs) k u ok
  have eq : q.tree c (path ++ bs) t = q.tree c bs (historyAt path t) := by
    clear ret arg
    induction path generalizing t with
    | nil => rfl
    | cons _ _ ih => exact ih
  rwa [eq] at ret

def prepare (env : Decls) (Γ : List Slot) (j : Nat) (path : List Bool) (major : Expr)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read major) (historyAt path (ρ.subst j))) :
    Option (Plan env Γ j major) := do
  let pos := Γ.length-1-j
  match idx : Γ[j]? with
  | some (.below out start) =>
    if tail : path.all id then
      let offset := start + path.length
      have view (p : Program) (ρ : Locals) {v : Value × Store}
          (held : ((Slot.below out start).rep (contextAt env p) p).holds v (ρ.subst j)) :
          ((Slot.below out offset).rep (contextAt env p) p).holds v (ρ.read major) :=
        ((Slot.below out offset).rep (contextAt env p) p).expand (red ρ) (advance tail held)
      return ⟨_,idx,request pos (HistoryQuery.inspect.index offset),
        .delayed out (HistoryQuery.read.index offset),.below out (offset+1),rfl,rfl,by
          intro p
          exact requestSound (out := .data .nat) (fun ρ => checkedPair (contextAt env p) (ρ.read major))
            idx rfl (fun _ _ ρ held => view p ρ held .inspect 0),by
          intro p ρ v held
          refine ⟨view p ρ held .read 0,?_⟩
          intro q i k u ok
          rw [show offset+1+i = offset+(i+1) by omega]
          exact view p ρ held q (i+1) k u ok⟩
    else none
  | some (.treeBelow out shape root pre) =>
    let base := pre ++ path
    let here := shape.follow root path
    let field side := Slot.treeBelow out (here.follow root [side]) root (base ++ [side])
    let fst := if here.firstIsResult then Slot.treeDelayed out base else field false
    have view (p : Program) (ρ : Locals) {v : Value × Store}
        (held : ((Slot.treeBelow out shape root pre).rep (contextAt env p) p).holds v (ρ.subst j)) :
        ((Slot.treeBelow out shape root base).rep (contextAt env p) p).holds v (ρ.read major) :=
      ((Slot.treeBelow out shape root base).rep (contextAt env p) p).expand (red ρ) (advanceTree held)
    return ⟨_,idx,treeRequest pos base .inspect,fst,field true,by unfold fst; split <;> rfl,rfl,by
        intro p
        refine treeRequestSound (out := .data .nat)
          (fun ρ => checkedPair (contextAt env p) (ρ.read major)) idx rfl ?_
        intro _ _ ρ held
        have h := view p ρ held .inspect []
        rw [List.append_nil] at h
        exact h,by
        intro p ρ v held
        have arg := view p ρ held
        refine ⟨?_,?_⟩
        · unfold fst
          split
          · have h := arg .read []
            rw [List.append_nil] at h
            exact h
          · intro q bs
            rw [List.append_assoc]
            exact arg q (false::bs)
        · intro q bs
          rw [List.append_assoc]
          exact arg q (true::bs)⟩
  | _ => none

theorem splitSound {env : Decls} {ctor : ConstructorVal} {major : Expr}
    (plan : Plan env Γ j major)
    (lookup : env.find? ``PProd.mk = some (.ctorInfo ctor)) (parent : ctor.induct = ``PProd)
    (red : ∀ (ρ : Locals) (a b : Spec.Term) (ha : Closed a) (hb : Closed b),
      Returns (context env) (ρ.read major) [] (.ctor ``PProd.mk [a,b]) →
      Reduces (context env) (ρ.read e) ((((ρ.push .stuck (fun _ _ => rfl)).push a ha).push b hb).read y))
    (body : Parameter (contextAt env p) p (plan.snd :: plan.fst :: .ignored :: Γ) x y result.slot) :
    Parameter (contextAt env p) p Γ (split (Γ.length-1-j) plan.test x) e result.slot := by
  let c := contextAt env p
  refine ⟨body.plain,?_⟩
  intro xs ρ limit slots depth s valid
  cases depth with
  | zero => rw [split,eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ depth =>
    rw [split,eval.eq_def]
    apply Realizes.tick
    let pos := Γ.length-1-j
    have h : Realizes (Remember p (ScalarType.nat.rep c)) (debit s)
        (demand p depth xs plan.test) (checkedPair c (ρ.read major)) := by
      exact Realizes.demandOfEval valid (plan.inspect p limit slots)
    refine Realizes.bind h ?_ ?_
    · intro v
      repeat' first | exact NoRefuel.pure _ | exact NoRefuel.eval _ _ _ _ | dsimp only | split
    intro v u rel live
    obtain ⟨arg,ok⟩ := rel
    rcases arg with ⟨n,eq,_,ret⟩ | ⟨why,eq⟩
    · change v = .nat n at eq
      subst v
      obtain ⟨a,b,ha,hb,pair⟩ := inspected ret
      have left := Chain.unproj (s := ``PProd) (i := 0) (u := a) pair lookup parent rfl
      have right := Chain.unproj (s := ``PProd) (i := 1) (u := b) pair lookup parent rfl
      have base := slots.pushParameter (v := .nat n) (slot := .ignored) (s := u)
        (t := .stuck) (fun _ _ => rfl) rfl trivial
      have fst : ∀ s, (plan.fst.rep c p).holds ((xs.push (.nat n))[pos]!,s) a := by
        have lt : pos < xs.size := by
          have := (List.getElem?_eq_some_iff.mp plan.idx).choose
          rw [slots.size]
          unfold pos
          omega
        rw [getElem!_def,Array.getElem?_push_lt lt]
        intro s
        have ret := (plan.fields p ρ (slots.valid _ _ plan.idx s)).1
        rw [getElem!_def,Array.getElem?_eq_getElem lt] at ret
        exact (plan.fst.rep c p).expand left ret
      have res : Realizes (Remember p (result.slot.rep c p)) u
          (eval p depth (xs.push (.nat n)) (.letE (.var pos) (.letE (.var pos) x))) (ρ.read e) := by
        refine copy ok base plan.first ha fst ?_
        intro vs d u prev frame
        have tail : ∀ s, (plan.snd.rep c p).holds (vs[pos]!,s) b := by
          have atTail : (plan.fst :: .ignored :: Γ)[j+2]? = some plan.slot := plan.idx
          intro s
          have get := frame.valid _ _ atTail s
          rw [show (plan.fst :: .ignored :: Γ).length - 1 - (j+2) =
            pos by simp [pos]; omega] at get
          exact (plan.snd.rep c p).expand right (plan.fields p ρ get).2
        refine copy prev frame plan.second hb tail ?_
        intro vs d u prev frame
        exact (body.sound limit frame d u prev).expand (red ρ a b ha hb pair)
      exact res live
    · change v = .stuck why at eq
      subst v
      have h := Callback.blocked result c p u why (ρ.read e)
      rw [show result.slot.rep c p = result.rep c p by cases result <;> rfl]
      exact ⟨h,ok⟩

variable {env : Decls} {ds : DeclBuffer env}

def arm (next : Lower env) (e major minor : Expr)
    (rule : ∀ (ρ : Locals) (a b : Spec.Term), Closed a →
      Returns (context env) (ρ.read major) [] (.ctor ``PProd.mk [a,b]) →
      Reduces (context env) (ρ.read e) (apps (ρ.read minor) [a,b])) :
    Option (Output env Γ e ds) := do
  let ⟨⟨j,path⟩,red⟩ ← belowReceiver env Γ major
  let plan ← prepare env Γ j path major red
  let ⟨.ctorInfo ctor,lookup⟩ ← evidence (env.find? ``PProd.mk) | none
  if ok : ctor.induct = ``PProd then
    let f ← Cases.weaken minor 3
    let step ← beta f.expr [.bvar 1,.bvar 0]
    let r ← next (plan.snd :: plan.fst :: .ignored :: Γ) step.expr ds
    return ⟨r.decls,split (Γ.length-1-j) plan.test r.code,r.result,r.grows,fun p view keep => by
      refine splitSound plan lookup ok ?_ (r.sound p view keep)
      intro ρ a b ha hb ret
      let σ := ((ρ.push .stuck (fun _ _ => rfl)).push a ha).push b hb
      have head : σ.read f.expr = ρ.read minor := f.valid σ
      have valid := step.valid (c := context env) σ
      rw [head] at valid
      exact (rule ρ a b ha ret).trans valid⟩
  else none

def finish (next : Lower env) {fn : Expr} (r : Output env Γ fn ds) (args : List Expr)
    (source : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (args.map ρ.read)) :
    Option (Output env Γ e ds) :=
  match args with
  | [] => some (r.expand fun ρ => by rw [source]; exact .refl)
  | a::as => applyAfter next r (a::as) source

def eliminate (next : Lower env) : Lower env := fun Γ e ds => do
  match site e [] with
  | ⟨.const ``PProd.rec [u,v,w], α::β::m::f::major::rest,src⟩ =>
    let ⟨rule⟩ ← Chain.pairRule? (context env)
    let root := mkApp5 (.const ``PProd.rec [u,v,w]) α β m f major
    let r ← arm (Γ := Γ) (ds := ds) next root major f fun ρ _ _ ha ret =>
      rule (α := ρ.read α) (β := ρ.read β) (motive := ρ.read m) (ρ.read_closed f) ha ret
    return ← finish next r rest fun ρ => src ρ
  | ⟨.const ``PProd.casesOn [u,v,w], α::β::m::major::f::rest,src⟩ =>
    let ⟨rule⟩ ← Chain.pairCasesRule? (context env)
    let root := mkApp5 (.const ``PProd.casesOn [u,v,w]) α β m major f
    let r ← arm (Γ := Γ) (ds := ds) next root major f fun ρ _ _ ha ret =>
      rule (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed m) (ρ.read_closed major) (ρ.read_closed f) ha ret
    return ← finish next r rest fun ρ => src ρ
  | _ => none

end Lean.Kernel.VM.Core.History
