/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
Validate the `GetElem` dictionary before using the underlying array read.
For vectors check both projections, including the cast of the `Fin` index.
-/

namespace Lean.Kernel.VM.Refinement.ArrayAccess
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def getter (ind : Name) (field : Nat) : Pattern :=
  .lam (.lam (.lam (.lam (.lam (.proj ind field (.var 0))))))

def first (c : Context) (ctor ind : Name) : Bool :=
  match c.env.find? ctor with
  | some (.ctorInfo info) => info.induct == ind
  | _ => false

def checkGetter (c : Context) (name ctor ind : Name) (field : Nat) : Bool :=
  match c.env.find? name with
  | some (.defnInfo d) =>
    d.levelParams.length == 3 && d.safety == .safe &&
      decide (quoteTerm (Spec.term d.value) = getter ind field) && first c ctor ind
  | _ => false

def getterCheck (c : Context) : Bool :=
  checkGetter c ``GetElem.getElem ``GetElem.mk ``GetElem 0

def arrayField : Pattern :=
  .lam (.lam (.lam (.app (.app (.app (.app (.const ``Array.getInternal 1) (.hole 0))
    (.var 2)) (.var 1)) (.var 0))))

def array (c : Context) (inst : Name) : Bool :=
  getterCheck c && ArrayGet.check c ``Array.getInternal &&
    decide (Derive.run c.env c.limit [] (.app (.const inst 1) (.hole 0)) =
      some (.ctor ``GetElem.mk [arrayField]))

def args : List Pattern := [.hole 0,.hole 1,.hole 2,.hole 3]

def access (c : Context) : Pattern → Bool
  | .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem 3) _) _) _) _)
      (.app (.const ``Array.instGetElemNatLtSize 1) (.hole 0))) xs) i) h =>
    xs.bounded 0 && i.bounded 0 && h.bounded 0 &&
      decide (Derive.run c.env c.limit [] xs = some (.jump (.proj ``Vector 0 (.hole 2)))) &&
      decide (Derive.run c.env c.limit [] i = some (.jump (.proj ``Fin 0 (.hole 3))))
  | _ => false

def vector (c : Context) (name : Name) : Bool :=
  match c.env.find? name with
  | some (.defnInfo d) =>
    let out := batch [] d.value args
    d.levelParams.length == 1 && d.safety == .safe && out.2.isEmpty && access c out.1 &&
      first c ``Vector.mk ``Vector && first c ``Fin.mk ``Fin &&
      array c ``Array.instGetElemNatLtSize
  | _ => false

def vectorField : Pattern :=
  .lam (.lam (.lam (.app (.app (.app (.app (.const ``Vector.get 1) (.hole 0)) (.hole 1)) (.var 2))
    (.app (.app (.app (.const ``Fin.mk 0) (.hole 1)) (.var 1)) (.var 0)))))

def vectorAccess (c : Context) (inst : Name) : Bool :=
  vector c ``Vector.get &&
    decide (Derive.run c.env c.limit [] (.app (.app (.const inst 1) (.hole 0)) (.hole 1)) =
      some (.ctor ``GetElem.mk [vectorField])) &&
    decide (Derive.run c.env c.limit [] (.app (.app (.app (.const ``Fin.mk 0) (.hole 1)) (.hole 2)) (.hole 3)) =
      some (.ctor ``Fin.mk [.hole 2, .hole 3]))


variable {c : Context} {P : ValueRep c} {s : Store} {vs : Array Value}
  {a b k i t h u f coll idx elem valid : Spec.Term} {n : Nat}
  {ctor ind : Name}

def applyElem (coll idx elem valid inst t i h : Spec.Term) : Spec.Term :=
  apps (.const ``GetElem.getElem 3) [coll,idx,elem,valid,inst,t,i,h]

theorem project {es : List Spec.Term}
    (ok : first c ctor ind) (head : Returns c t [] (.ctor ctor (u::es))) :
    Reduces c (.proj ind 0 t) u := by
  unfold first at ok
  split at ok <;> try contradiction
  rename_i info lookup
  exact Reduces.proj head lookup (beq_iff_eq.mp ok) rfl

theorem dispatchAt {inst : Spec.Term} {name : Name} {field : Nat} {fs : List Spec.Term}
    (ok : checkGetter c name ctor ind field)
    (prim : Spec.primitive? c.env c.limit name 3 = none)
    (instanceHead : Returns c inst [] (.ctor ctor fs)) (read : fs[field]? = some f) :
    Reduces c (apps (.const name 3) [coll,idx,elem,valid,inst]) f := by
  unfold checkGetter at ok
  split at ok <;> try contradiction
  rename_i d lookup
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨arity,safe⟩,body⟩,layout⟩ := ok
  have eq := congrArg (fill (fun _ => .stuck)) body
  rw [Soundness.fill_quote] at eq
  have decl : Reduces c (.const name 3)
      (.lam (.lam (.lam (.lam (.lam (.proj ind field (.var 0))))))) := by
    change Reduces c _ (fill (fun _ => .stuck) (getter ind field))
    rw [← eq]
    exact Reduces.delta prim lookup arity (by
      cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  have reduced : Reduces c (apps (.const name 3) [coll,idx,elem,valid,inst])
      (.proj ind field inst) :=
    (((((((((decl.app coll).trans Reduces.raw).app idx).trans Reduces.raw).app elem).trans
      Reduces.raw).app valid).trans Reduces.raw).app inst).trans Reduces.raw
  unfold first at layout
  split at layout <;> try contradiction
  rename_i info find
  exact reduced.trans (Reduces.proj instanceHead find (beq_iff_eq.mp layout) read)

theorem dispatch {inst : Spec.Term} (ok : getterCheck c)
    (instanceHead : Returns c inst [] (.ctor ``GetElem.mk [f])) :
    Reduces c (applyElem coll idx elem valid inst t i h) (apps f [t,i,h]) :=
  (dispatchAt (coll := coll) (idx := idx) (elem := elem) (valid := valid)
    (name := ``GetElem.getElem) ok rfl instanceHead (f := f) rfl).applyMany [t,i,h]

def arrayInst (a : Spec.Term) : Spec.Term := .app (.const ``Array.instGetElemNatLtSize 1) a

theorem arrayDispatch (ok : array c ``Array.instGetElemNatLtSize)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) :
    Reduces c (applyElem coll idx elem valid (arrayInst a) t i h)
      (apps (.const ``Array.getInternal 1) [a,t,i,h]) := by
  simp only [array, Bool.and_eq_true, decide_eq_true_eq] at ok
  let σ : Nat → Spec.Term := fun _ => a
  have head : Returns c (arrayInst a) [] (.ctor ``GetElem.mk [fill σ arrayField]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) (σ := σ) (fun _ => ca) (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩)
  apply (dispatch ok.1.1 head).trans
  have beta : Reduces c (apps (fill σ arrayField) [t,i,h])
      (Spec.subst (Spec.subst (Spec.subst
        (apps (.const ``Array.getInternal 1) [a,.var 2,.var 1,.var 0]) t 2) i 1) h) :=
    (((Reduces.raw.app i).trans Reduces.raw).app h).trans Reduces.raw
  simpa [apps, Spec.subst, ca _ _, ct _ _, ci _ _] using beta

theorem getElem (ok : array c ``Array.instGetElemNatLtSize) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (ch : Closed h)
    (base : (ArrayRep P).holds (.array vs, s) t) (index : Returns c i [] (.nat n))
    (bound : n < vs.size) :
    P.holds (vs[n], s) (applyElem coll idx elem valid (arrayInst a) t i h) := by
  apply P.expand (arrayDispatch ok ca ct ci)
  simp only [array, Bool.and_eq_true] at ok
  exact ArrayGet.getInternal ok.1.2 stable ca ct ci ch base index bound


variable {v j : Spec.Term} {qs gs : List Spec.Term}

theorem vectorBody {p : Pattern}
    (ok : access c p) (arr : array c ``Array.instGetElemNatLtSize)
    (vec : first c ``Vector.mk ``Vector) (fin : first c ``Fin.mk ``Fin)
    (stable : AtHead P) (ca : Closed a) (ck : Closed k) (ct : Closed t) (ci : Closed i)
    (base : Returns c t [] (.ctor ``Vector.mk (v::qs)))
    (fields : (ArrayRep P).holds (.array vs,s) v)
    (index : Returns c i [] (.ctor ``Fin.mk (j::gs)))
    (value : Returns c j [] (.nat n)) (bound : n < vs.size) :
    P.holds (vs[n], s) (fill (slots a k t i a) p) := by
  let σ := slots a k t i a
  have closed : ∀ i, Closed (σ i) := slots_closed ca ck ct ci ca (fun _ _ => rfl) (fun _ _ => rfl)
  rw [access.eq_def] at ok
  split at ok <;> try contradiction
  rename_i coll idx elem valid xs b h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨cx,cb⟩,ch⟩,rx⟩,rb⟩ := ok
  have vx : (ArrayRep P).holds (.array vs,s) (fill σ xs) := by
    refine AtHead.array ?_ fields
    intro w hw
    exact run_ok closed (by simp [holds]) rx ((project vec base (.of_gives hw)).gives)
  have vi : Returns c (fill σ b) [] (.nat n) :=
    .of_gives (run_ok closed (by simp [holds]) rb ((project fin index value).gives))
  exact getElem arr stable ca (fill_closed closed cx) (fill_closed closed cb)
    (fill_closed closed ch) vx vi bound (coll := fill σ coll) (idx := fill σ idx)
    (elem := fill σ elem) (valid := fill σ valid)

theorem vectorGet (ok : vector c ``Vector.get) (stable : AtHead P)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (ci : Closed i)
    (base : Returns c t [] (.ctor ``Vector.mk (v::qs)))
    (fields : (ArrayRep P).holds (.array vs,s) v)
    (index : Returns c i [] (.ctor ``Fin.mk (j::gs)))
    (value : Returns c j [] (.nat n)) (bound : n < vs.size) :
    P.holds (vs[n], s) (apps (.const ``Vector.get 1) [a,k,t,i]) := by
  unfold vector at ok
  split at ok <;> try contradiction
  rename_i d lookup
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨arity,safe⟩,sat⟩,body⟩,vec⟩,fin⟩,arr⟩ := ok
  let σ := slots a k t i a
  have closed : ∀ j, Closed (σ j) := slots_closed ca ck ct ci ca (fun _ _ => rfl) (fun _ _ => rfl)
  refine stable ?_ (vectorBody body arr vec fin stable ca ck ct ci base fields index value bound)
  intro w hw
  apply Returns.gives
  apply (Returns.apps_iff [a,k,t,i]).mpr
  apply Reduces.delta (n := ``Vector.get) rfl lookup arity (by
    cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  refine Returns.of_gives (Soundness.batch_nil closed d.value args ?_)
  rw [sat]
  exact hw

theorem runVectorGet {f : Prim} (link : builtin? ``Vector.get = some f)
    (ok : vector c ``Vector.get) (stable : AtHead P)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (ci : Closed i)
    (base : Returns c t [] (.ctor ``Vector.mk (v::qs)))
    (fields : (ArrayRep P).holds (.array vs,s) v)
    (index : Returns c i [] (.ctor ``Fin.mk (j::gs)))
    (value : Returns c j [] (.nat n)) (bound : n < vs.size) :
    P.holds (f.run #[.erased,.erased,.array vs,.nat n], s)
      (apps (.const ``Vector.get 1) [a,k,t,i]) := by
  have eq : f.run #[.erased,.erased,.array vs,.nat n] =
      (if h : n < vs.size then vs[n] else .stuck ``Vector.get) := by
    have eq : (builtin? ``Vector.get).map (fun op => op.run #[.erased,.erased,.array vs,.nat n]) =
        some (if h : n < vs.size then vs[n] else .stuck ``Vector.get) := rfl
    rw [link] at eq
    exact Option.some.inj eq
  simp only [eq, bound, dite_true]
  exact vectorGet ok stable ca ck ct ci base fields index value bound


def vectorInst (a k : Spec.Term) : Spec.Term :=
  .app (.app (.const ``Vector.instGetElemNatLt 1) a) k

def finIndex (k i h : Spec.Term) : Spec.Term :=
  apps (.const ``Fin.mk 0) [k,i,h]

theorem vectorDispatch (ok : vectorAccess c ``Vector.instGetElemNatLt)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (ci : Closed i) (ch : Closed h) :
    Reduces c (applyElem coll idx elem valid (vectorInst a k) t i h)
      (apps (.const ``Vector.get 1) [a,k,t,finIndex k i h]) := by
  simp only [vectorAccess, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ok,inst⟩,_⟩ := ok
  have getter := ok
  unfold vector at getter
  split at getter <;> try contradiction
  simp only [array, Bool.and_eq_true] at getter
  let σ := slots a k i h a
  have closed : ∀ j, Closed (σ j) := slots_closed ca ck ci ch ca (fun _ _ => rfl) (fun _ _ => rfl)
  have head : Returns c (vectorInst a k) [] (.ctor ``GetElem.mk [fill σ vectorField]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) closed (by simp [holds]) inst ⟨0,fun _ _ => rfl⟩)
  have beta : Reduces c (apps (fill σ vectorField) [t,i,h])
      (Spec.subst (Spec.subst (Spec.subst
        (apps (.const ``Vector.get 1) [a,k,.var 2,finIndex k (.var 1) (.var 0)]) t 2) i 1) h) :=
    (((Reduces.raw.app i).trans Reduces.raw).app h).trans Reduces.raw
  apply (dispatch getter.2.1.1 head).trans
  simpa [apps, finIndex, Spec.subst, ca _ _, ck _ _, ct _ _, ci _ _] using beta

theorem vectorElem (ok : vectorAccess c ``Vector.instGetElemNatLt) (stable : AtHead P)
    (ca : Closed a) (ck : Closed k) (ct : Closed t) (ci : Closed i) (ch : Closed h)
    (base : Returns c t [] (.ctor ``Vector.mk (v::qs)))
    (fields : (ArrayRep P).holds (.array vs,s) v)
    (value : Returns c i [] (.nat n)) (bound : n < vs.size) :
    P.holds (vs[n], s) (applyElem coll idx elem valid (vectorInst a k) t i h) := by
  apply P.expand (vectorDispatch ok ca ck ct ci ch)
  simp only [vectorAccess, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ok,_⟩,mk⟩ := ok
  let σ := slots a k i h a
  have closed : ∀ j, Closed (σ j) := slots_closed ca ck ci ch ca (fun _ _ => rfl) (fun _ _ => rfl)
  have fin : Returns c (finIndex k i h) [] (.ctor ``Fin.mk [i,h]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) closed (by simp [holds]) mk ⟨0,fun _ _ => rfl⟩)
  have closedFin : Closed (finIndex k i h) := by
    intro x j
    simp [finIndex, apps, Spec.subst, ck _ _, ci _ _, ch _ _]
  exact vectorGet ok stable ca ck ct closedFin base fields fin value bound

def bangField (op : Name) : Pattern :=
  .lam (.lam (.lam (.app (.app (.app (.app (.const op 1) (.hole 0))
    (.var 2)) (.var 1)) (.var 0))))

def bang (c : Context) (inst : Name) (op : Name := ``Array.get!Internal) : Bool :=
  checkGetter c ``GetElem?.getElem! ``GetElem?.mk ``GetElem? 2 &&
  match Derive.run c.env c.limit [] (.app (.const inst 1) (.hole 0)) with
  | some (.ctor ``GetElem?.mk [_,_,f]) => decide (f = bangField op)
  | _ => false

theorem dispatchBangAt {z : Spec.Term} {inst op : Name}
    (ok : bang c inst op) (ca : Closed a) (ct : Closed t) (cz : Closed z) :
    Reduces c (apps (.const ``GetElem?.getElem! 3) [coll,idx,elem,valid,
      .app (.const inst 1) a,z,t,i])
      (apps (.const op 1) [a,z,t,i]) := by
  simp only [bang, Bool.and_eq_true] at ok
  obtain ⟨check,validField⟩ := ok
  split at validField <;> try contradiction
  rename_i g k f eq
  cases of_decide_eq_true validField
  let σ : Nat → Spec.Term := fun _ => a
  have head : Returns c (.app (.const inst 1) a) []
      (.ctor ``GetElem?.mk [fill σ g,fill σ k,fill σ (bangField op)]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) (σ := σ) (fun _ => ca) (by simp [holds]) eq
      ⟨0,fun _ _ => rfl⟩)
  apply ((dispatchAt (coll := coll) (idx := idx) (elem := elem) (valid := valid)
    check rfl head (f := fill σ (bangField op)) rfl).applyMany [z,t,i]).trans
  have beta : Reduces c (apps (fill σ (bangField op)) [z,t,i])
      (Spec.subst (Spec.subst (Spec.subst
        (apps (.const op 1) [a,.var 2,.var 1,.var 0]) z 2) t 1) i) :=
    (((Reduces.raw.app t).trans Reduces.raw).app i).trans Reduces.raw
  simpa [apps, Spec.subst, ca _ _, ct _ _, cz _ _] using beta

theorem dispatchBang {z : Spec.Term}
    (ok : bang c ``Array.instGetElem?NatLtSize) (ca : Closed a) (ct : Closed t) (cz : Closed z) :
    Reduces c (apps (.const ``GetElem?.getElem! 3) [coll,idx,elem,valid,
      .app (.const ``Array.instGetElem?NatLtSize 1) a,z,t,i])
      (apps (.const ``Array.get!Internal 1) [a,z,t,i]) :=
  dispatchBangAt ok ca ct cz

end Lean.Kernel.VM.Refinement.ArrayAccess
