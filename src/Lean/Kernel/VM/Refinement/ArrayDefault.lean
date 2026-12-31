/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
Validate both branches of the bounds check in `Array.getD`. Only the
out-of-bounds case needs a representation for the default value.
-/

namespace Lean.Kernel.VM.Refinement.ArrayDefault
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def size := ArrayOps.head ``Array.size
def lt : Pattern :=
  .app (.app (.app (.app (.const ``LT.lt 1) (.const ``Nat 0)) (.const ``instLTNat 0)) (.hole 1)) size

def select (yes no : Pattern) : Pattern :=
  .app (.app (.app (.app (.app (.const ``dite 1) (.hole 0)) lt)
    (.app (.app (.const ``Nat.decLt 0) (.hole 1)) size)) yes) no

def yes : Pattern := .lam (.app (.app (ArrayOps.head ``Array.getInternal) (.hole 1)) (.var 0))
def no : Pattern := .lam (.hole 2)

def test (fits : Bool) : Case :=
  [⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) (.hole 1),size],
    if fits then ``Bool.true else ``Bool.false, []⟩]

def checkCase (c : Context) (fits : Bool) : Bool :=
  match Derive.run c.env c.limit (test fits) (select (.hole 5) (.hole 6)) with
  | some (.call i [pf]) => i == (if fits then 5 else 6) && pf.bounded 0
  | _ => false

def matchesDef (c : Context) (name : Name) (args : List Pattern) (body : Pattern)
    (arity : Nat := 1) : Bool :=
  match c.env.find? name with
  | some (.defnInfo d) =>
    d.levelParams.length == arity && d.safety == .safe &&
      decide (batch [] d.value args = (body, []))
  | _ => false

def args : List Pattern := [.hole 0,.hole 4,.hole 1,.hole 2]

def check (c : Context) (name : Name) : Bool :=
  matchesDef c name args (select yes no) && checkCase c true && checkCase c false &&
  ArrayEdit.checkSize c && ArrayGet.check c ``Array.getInternal

def bangArgs : List Pattern := [.hole 0,.hole 3,.hole 4,.hole 1]
def fallback : Pattern := .app (.app (.const ``Inhabited.default 1) (.hole 0)) (.hole 3)
def bang : Pattern := .app (.app (ArrayOps.head ``Array.getD) (.hole 1)) fallback

def checkBang (c : Context) (name : Name) : Bool :=
  matchesDef c name bangArgs bang && check c ``Array.getD && ArrayAccess.first c ``Inhabited.mk ``Inhabited &&
    decide (Derive.run c.env c.limit [] fallback = some (.jump (.proj ``Inhabited 0 (.hole 3))))


variable {c : Context} {P : ValueRep c} {s : Store} {vs : Array Value}
  {a t i z inst : Spec.Term} {n : Nat} {x : Value}

theorem matchesDef.sound {name : Name} {k : Nat} {ps : List Pattern} {body : Pattern}
    {σ : Nat → Spec.Term} (ok : matchesDef c name ps body k)
    (prim : Spec.primitive? c.env c.limit name k = none)
    (cl : ∀ i, Closed (σ i)) :
    ArrayOps.Reduces c.model (apps (.const name k) (ps.map (fill σ))) (fill σ body) := by
  unfold matchesDef at ok
  split at ok <;> try contradiction
  rename_i d lookup
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨arity,safe⟩,eq⟩ := ok
  intro v hv
  apply Returns.gives
  apply (Returns.apps_iff _).mpr
  apply Reduces.delta prim lookup arity (by
    cases e : d.safety <;> rw [e] at safe <;> first | contradiction | rfl)
  rw [List.append_nil]
  refine Returns.of_gives (Soundness.batch_nil cl d.value ps ?_)
  rw [eq]
  exact hv

def branch (a t i z : Spec.Term) : Nat → Spec.Term :=
  let σ := slots a i z a t
  slots a i z a t (fill σ yes) (fill σ no)

theorem closed (ca : Closed a) (ct : Closed t) (ci : Closed i) (cz : Closed z) :
    ∀ j, Closed (branch a t i z j) := by
  let σ := slots a i z a t
  have cl : ∀ j, Closed (σ j) := slots_closed ca ci cz ca ct (fun _ _ => rfl) (fun _ _ => rfl)
  exact slots_closed ca ci cz ca ct (fill_closed cl (p := yes) rfl) (fill_closed cl (p := no) rfl)

theorem bounds (ca : Closed a) (ct : Closed t) (ok : ArrayEdit.checkSize c)
    (base : (ArrayRep P).holds (.array vs, s) t)
    (index : Returns c i [] (.nat n)) (small : Spec.numBytes vs.size ≤ c.limit)
    (succ : Spec.numBytes (n+1) ≤ c.limit) :
    holds c.model (branch a t i z) (test (decide (n < vs.size))) := by
  obtain ⟨f, link⟩ : ∃ f, builtin? ``Array.size = some f := ⟨_,rfl⟩
  obtain ⟨len,eq,sizeRet⟩ := ArrayEdit.runSize link ok ca ct base small
  have hv : f.run #[.erased,.array vs] = .nat vs.size := by
    have h : (builtin? ``Array.size).map (fun op => op.run #[.erased,.array vs]) =
        some (.nat vs.size) := rfl
    rw [link] at h
    exact Option.some.inj h
  rw [hv] at eq
  cases eq
  have next : Returns c (.app (.const ``Nat.succ 0) i) [] (.nat (n+1)) := by
    obtain ⟨k,hk⟩ := index
    apply Returns.app
    refine ⟨k+1, ?_⟩
    simp [Spec.eval, Spec.step, Spec.constant, Spec.primitive?, hk, Spec.numeral, succ]
  have yes : Returns c (bin ``Nat.ble (.app (.const ``Nat.succ 0) i)
      (apps (.const ``Array.size 1) [a,t])) [] (boolHead (decide (n < vs.size))) :=
    Returns.binary (op := fun x y => Spec.bool (x ≤ y)) rfl next sizeRet rfl
  intro u hu
  simp only [test, List.mem_singleton] at hu
  subst u
  exact ⟨_,yes.gives.unapp.unapp,fun _ => rfl⟩

theorem selectCase {fits : Bool} (ok : checkCase c fits)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (cz : Closed z)
    (valid : holds c.model (branch a t i z) (test fits)) :
    ∃ pf, Closed pf ∧ ArrayOps.Reduces c.model (fill (branch a t i z) (select yes no))
      (.app (branch a t i z (if fits then 5 else 6)) pf) := by
  unfold checkCase at ok
  split at ok <;> try contradiction
  rename_i j pf step
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rfl,bd⟩ := ok
  have cl := closed ca ct ci cz
  refine ⟨_, fill_closed cl bd, fun v h => ?_⟩
  exact run_ok (p := select (.hole 5) (.hole 6)) cl valid step h.unapp


theorem getD (ok : check c ``Array.getD) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (cz : Closed z)
    (base : (ArrayRep P).holds (.array vs, s) t) (index : Returns c i [] (.nat n))
    (small : Spec.numBytes vs.size ≤ c.limit) (succ : Spec.numBytes (n+1) ≤ c.limit)
    (other : vs.size ≤ n → P.holds (x,s) z) :
    P.holds (vs.getD n x, s) (apps (.const ``Array.getD 1) [a,t,i,z]) := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨decl,yesCase⟩,noCase⟩,sizeOk⟩,get⟩ := ok
  have cl := closed ca ct ci cz
  apply stable (matchesDef.sound decl rfl cl)
  have cond := bounds (z := z) ca ct sizeOk base index small succ
  by_cases bound : n < vs.size
  · rw [decide_eq_true bound] at cond
    obtain ⟨pf,cpf,red⟩ := selectCase yesCase ca ct ci cz cond
    apply stable red
    have beta : Reduces c (.app (branch a t i z 5) pf)
        (Spec.subst (apps (.const ``Array.getInternal 1) [a,t,i,.var 0]) pf) := Reduces.raw
    apply P.expand beta
    simpa [apps, Spec.subst, ca _ _, ct _ _, ci _ _, Array.getD, bound] using
      ArrayGet.getInternal get stable ca ct ci cpf base index bound
  · rw [decide_eq_false bound] at cond
    obtain ⟨pf,_,red⟩ := selectCase noCase ca ct ci cz cond
    apply stable red
    have beta : Reduces c (.app (branch a t i z 6) pf) (Spec.subst z pf) := Reduces.raw
    apply P.expand beta
    simpa [Array.getD, bound, cz _ _] using other (Nat.le_of_not_gt bound)

theorem runGetD {f : Prim} (link : builtin? ``Array.getD = some f)
    (ok : check c ``Array.getD) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (cz : Closed z)
    (base : (ArrayRep P).holds (.array vs, s) t) (index : Returns c i [] (.nat n))
    (small : Spec.numBytes vs.size ≤ c.limit) (succ : Spec.numBytes (n+1) ≤ c.limit)
    (other : vs.size ≤ n → P.holds (x,s) z) :
    P.holds (f.run #[.erased,.array vs,.nat n,x],s)
      (apps (.const ``Array.getD 1) [a,t,i,z]) := by
  have eq : (builtin? ``Array.getD).map (fun op => op.run #[.erased,.array vs,.nat n,x]) =
      some (vs.getD n x) := rfl
  rw [link] at eq
  rw [show f.run #[.erased,.array vs,.nat n,x] = vs.getD n x from Option.some.inj eq]
  exact getD ok stable ca ct ci cz base index small succ other


def defaultValue (a inst : Spec.Term) : Spec.Term :=
  apps (.const ``Inhabited.default 1) [a,inst]

theorem getBang (ok : checkBang c ``Array.get!Internal) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (cd : Closed inst)
    (base : (ArrayRep P).holds (.array vs, s) t) (index : Returns c i [] (.nat n))
    (small : Spec.numBytes vs.size ≤ c.limit) (succ : Spec.numBytes (n+1) ≤ c.limit)
    (other : vs.size ≤ n → ∃ u, Returns c inst [] (.ctor ``Inhabited.mk [u]) ∧ P.holds (x,s) u) :
    P.holds (vs.getD n x, s) (apps (.const ``Array.get!Internal 1) [a,inst,t,i]) := by
  simp only [checkBang, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨decl,checked⟩,layout⟩,proj⟩ := ok
  let σ := slots a i a inst t
  have cl : ∀ j, Closed (σ j) := slots_closed ca ci ca cd ct (fun _ _ => rfl) (fun _ _ => rfl)
  apply stable (matchesDef.sound decl rfl cl)
  have cf : Closed (defaultValue a inst) := fill_closed cl (p := fallback) rfl
  apply getD checked stable ca ct ci cf base index small succ
  intro oob
  obtain ⟨u,ctor,rel⟩ := other oob
  apply stable _ rel
  intro w hw
  exact run_ok (p := fallback) cl (by simp [holds]) proj
    ((ArrayAccess.project layout ctor (.of_gives hw)).gives)

def defaultOf : Value → Value
  | .ctor ``Inhabited.mk _ fs => fs[0]!
  | _ => .stuck ``Array.get!Internal

theorem runGetBang {f : Prim} {d : Value} (link : builtin? ``Array.get!Internal = some f)
    (ok : checkBang c ``Array.get!Internal) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (ci : Closed i) (cd : Closed inst)
    (base : (ArrayRep P).holds (.array vs, s) t) (index : Returns c i [] (.nat n))
    (small : Spec.numBytes vs.size ≤ c.limit) (succ : Spec.numBytes (n+1) ≤ c.limit)
    (other : (∃ x u, d = .ctor ``Inhabited.mk 0 #[x] ∧
      Returns c inst [] (.ctor ``Inhabited.mk [u]) ∧ P.holds (x,s) u) ∨ ∃ reason, d = .stuck reason)
    (stuck : ∀ reason t, P.holds (.stuck reason,s) t) :
    P.holds (f.run #[.erased,d,.array vs,.nat n],s)
      (apps (.const ``Array.get!Internal 1) [a,inst,t,i]) := by
  have eq : (builtin? ``Array.get!Internal).map (fun op => op.run #[.erased,d,.array vs,.nat n]) =
      some (if hn : n < vs.size then vs[n] else defaultOf d) := rfl
  rw [link] at eq
  have r := Option.some.inj eq
  dsimp only at r
  rw [r]
  by_cases bound : n < vs.size
  · have item := getBang (x := .erased) ok stable ca ct ci cd base index small succ
      (fun he => False.elim (Nat.not_le_of_lt bound he))
    simpa [Array.getD, bound] using item
  · rcases other with ⟨x,u,rfl,head,rel⟩ | ⟨reason,rfl⟩
    · have item := getBang ok stable ca ct ci cd base index small succ
        (fun _ => ⟨u,head,rel⟩)
      simpa [Array.getD, bound, defaultOf] using item
    · rw [dite_eq_right bound]
      exact stuck _ _

end Lean.Kernel.VM.Refinement.ArrayDefault

namespace Lean.Kernel.VM.Refinement
open Lean
open Soundness (Closed)

inductive Lookup (c : Context) (ty : ScalarType) (f : Value → Value) (z t : Spec.Term) : Prop where
  | hit (result : ∀ v s, (ty.rep c).holds (f v,s) t)
  | miss (select : ∀ v, f v = v)
      (result : ∀ v s, (ty.rep c).holds (v,s) z → (ty.rep c).holds (v,s) t)

def LookupRule (c : Context) (src ty : ScalarType) (name : Name) : Prop :=
  ∀ ⦃a t b z : Spec.Term⦄, EnoughBytes c → Closed a → Closed t → Closed b → Closed z →
  ∀ ⦃v i : Value⦄ ⦃s u : Store⦄ ⦃f : Prim⦄, (src.rep c).holds (v,s) t →
    (NatRep c).holds (i,u) b → builtin? name = some f →
    Lookup c ty (fun x => f.run #[.erased,v,i,x]) z (apps (.const name 1) [a,t,b,z])

end Lean.Kernel.VM.Refinement
