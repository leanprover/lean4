/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCycle
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayRead
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Symbolic

/-!
Validate `Array.extract` by checking its initial length and the equations
of its loop. At index `i` the loop has added `xs.extract start i` to its input accumulator.
-/

namespace Lean.Kernel.VM.Refinement.Slice
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed fill_replace run_ok holds)
open ArrayGet (AtHead)

-- The holes contain the element type, current index, remaining count,
-- accumulator, source array, and (at index 7) the predecessor of the count.
def entry : Pattern := .app (ArrayOps.head ``Array.extract.loop) (.hole 2)
def apply (p : Pattern) : Pattern := .app (.app p (.hole 1)) (.hole 3)

def rename : Nat → Pattern
  | 0 => .hole 0
  | 4 => .hole 4
  | 7 => .hole 2
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 4 => .hole 4
  | 2 => .hole 7
  | _ => .stuck

def step := ArrayDefault.test true ++ Loop.succCase

def equations (c : Context) (p f : Pattern) : Bool :=
  let run := Derive.run c.env c.limit
  match run step (apply p) with
  | some (.jump (.app (.app g next) out)) =>
    decide (g = f) && next.bounded 0 && out.bounded 0 && checkPush c (.hole 1) out &&
    decide (run [] next = some (.inc (.hole 1))) &&
    decide (run (ArrayDefault.test true ++ Loop.zeroCase) (apply p) = some (.call 3 [])) &&
    decide (run (ArrayDefault.test false ++ Loop.zeroCase) (apply p) = some (.call 3 []))
  | _ => false

def checkLoop (c : Context) (entry : Pattern := entry) : Bool :=
  match Derive.run c.env c.limit step (apply entry) with
  | some (.jump (.app (.app f _) _)) =>
    let body := f.replace rename
    let recur := body.replace update
    equations c entry recur && equations c body recur
  | _ => false

def minimum (i j : Pattern) : Pattern :=
  .app (.app (.app (.app (.const ``Min.min 1) (.const ``Nat 0)) (.const ``instMinNat 0)) i) j

def test (left : Bool) : Case :=
  [⟨.op ``Nat.ble [.hole 1,.hole 2],if left then ``Bool.true else ``Bool.false,[]⟩]

def checkMin (c : Context) : Bool :=
  let run := Derive.run c.env c.limit
  let p := minimum (.hole 1) (.hole 2)
  decide (run (test true) p = some (.call 1 [])) &&
  decide (run (test false) p = some (.call 2 []))

def empty (x : Pattern) : Pattern :=
  .app (.app (.const ``Array.emptyWithCapacity 1) (.hole 0)) x

def checkEmpty (c : Context) (p : Pattern) : Bool :=
  decide (Derive.run c.env c.limit [] p = some (.ctor ``Array.mk [ArrayOps.nil])) &&
  decide (Derive.run c.env c.limit [] ArrayOps.nil = some (.ctor ``List.nil []))

def count : Pattern := .app (.app (.const ``Nat.sub 0)
  (minimum (.hole 2) (ArrayOps.head ``Array.size))) (.hole 1)

def body : Pattern :=
  .letE count (.app (.app (.app (ArrayOps.head ``Array.extract.loop) (.var 0)) (.hole 1)) (empty (.var 0)))

def check (c : Context) (name : Name) : Bool :=
  ArrayDefault.matchesDef c name [.hole 0,.hole 4,.hole 1,.hole 2] body &&
    checkMin c && checkEmpty c (empty (.hole 4)) && checkLoop c && ArrayEdit.checkSize c &&
    ArrayGet.check c ``Array.getInternal && ArrayEdit.check c ``Array.push .push


variable {c : Context} {P : ValueRep c} {s : Store} {xs : Array Value}
  {a t b z j : Spec.Term} {i k n start : Nat} {p q : Pattern}

theorem minimum_ok (ok : checkMin c) (cb : Closed b) (cz : Closed z)
    (hi : Returns c b [] (.nat i)) (hk : Returns c z [] (.nat k)) :
    Returns c (apps (.const ``Min.min 1) [.const ``Nat 0,.const ``instMinNat 0,b,z])
      [] (.nat (min i k)) := by
  let σ := slots b b z b b
  have cl : ∀ i, Closed (σ i) := ArrayOps.slots_default cb cz cb cb
  have he : Returns c (bin ``Nat.ble b z) [] (boolHead (decide (i ≤ k))) :=
    Returns.binary (op := fun x y => Spec.bool (x ≤ y)) rfl hi hk rfl
  have hc : holds c.model σ (test (decide (i ≤ k))) := by
    intro w hw
    simp only [test, List.mem_singleton] at hw
    subst w
    exact ⟨_,he.gives.unapp.unapp,fun _ => rfl⟩
  simp only [checkMin, Bool.and_eq_true, decide_eq_true_eq] at ok
  by_cases h : i ≤ k
  · rw [decide_eq_true h] at hc
    rw [Nat.min_eq_left h]
    exact .of_gives (run_ok cl hc ok.1 hi.gives)
  · rw [decide_eq_false h] at hc
    rw [Nat.min_eq_right (by omega)]
    exact .of_gives (run_ok cl hc ok.2 hk.gives)

def length (a t b z : Spec.Term) : Spec.Term :=
  bin ``Nat.sub (apps (.const ``Min.min 1)
    [.const ``Nat 0,.const ``instMinNat 0,z,apps (.const ``Array.size 1) [a,t]]) b

theorem length_ok (ok : checkMin c) (size : ArrayEdit.checkSize c)
    (ca : Closed a) (ct : Closed t) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (small : xs.size ≤ maxItems)
    (limit : EnoughBytes c) (hi : Returns c b [] (.nat i)) (hk : Returns c z [] (.nat k)) :
    Returns c (length a t b z) [] (.nat (min k xs.size - i)) := by
  obtain ⟨f,link⟩ : ∃ f, builtin? ``Array.size = some f := ⟨_,rfl⟩
  obtain ⟨n, res, val⟩ := ArrayEdit.runSize link size ca ct base (ArrayEdit.bytes limit small)
  have eq : f.run #[.erased, .array xs] = .nat xs.size := ArrayEdit.linked link rfl
  cases Value.nat.inj (res.symm.trans eq)
  have cs : Closed (apps (.const ``Array.size 1) [a,t]) := by
    intro u d
    simp [apps, Spec.subst, ca _ _, ct _ _]
  have h := minimum_ok ok cz cs hk val
  exact Returns.binary (op := fun x y => Spec.numeral c.limit (x-y)) rfl h hi
    (numeral_ok limit (ArrayEdit.fits (by omega)))

def init (a j : Spec.Term) : Spec.Term := apps (.const ``Array.emptyWithCapacity 1) [a,j]

theorem empty_ok {σ : Nat → Spec.Term} (ok : checkEmpty c p) (cl : ∀ i, Closed (σ i)) :
    (ArrayRep P).holds (.array #[],s) (fill σ p) := by
  simp only [checkEmpty, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨[fill σ ArrayOps.nil], .of_gives
    (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) ok.1 ⟨0,fun _ _ => rfl⟩),
    #[],_,rfl,rfl,fill_closed cl (p := ArrayOps.nil) rfl, .nil
    (run_ok cl (by simp [holds]) ok.2 ⟨0,fun _ _ => rfl⟩)⟩

def Fresh (p : Pattern) := ∀ a b j z t y,
  fill (slots a b j z t .stuck .stuck y) p = fill (slots a b j z t) p

theorem fresh (p : Pattern) : Fresh (apply (p.replace rename)) := by
  intro a b j z t y
  simp only [apply,fill,fill_replace]
  suffices h : fill (fun i => fill (slots a b j z t .stuck .stuck y) (rename i)) p =
      fill (fun i => fill (slots a b j z t) (rename i)) p by rw [h]; rfl
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem next_eq (p : Pattern) (a b j z t y b' z' : Spec.Term) :
    fill (slots a b j z t .stuck .stuck y) ((p.replace rename).replace update) =
      fill (slots a b' y z' t) (p.replace rename) := by
  simp only [fill_replace]
  congr 1
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl



theorem equations_ok (eq : equations c q p) :
    ∃ next out, Derive.run c.env c.limit step (apply q) =
      some (.jump (.app (.app p next) out)) ∧ next.bounded 0 ∧ out.bounded 0 ∧
      checkPush c (.hole 1) out ∧
      Derive.run c.env c.limit [] next = some (.inc (.hole 1)) ∧
      ∀ b, Derive.run c.env c.limit (ArrayDefault.test b ++ Loop.zeroCase) (apply q) =
        some (.call 3 []) := by
  unfold equations at eq
  dsimp only at eq
  split at eq <;> try contradiction
  rename_i g next out h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at eq
  obtain ⟨⟨⟨⟨⟨⟨rfl,hnext⟩,ho⟩,push⟩,hi⟩,hy⟩,hn⟩ := eq
  exact ⟨_,_,h,hnext,ho,push,hi,by rintro (_|_) <;> assumption⟩

theorem tested {y : Spec.Term}
    (size : ArrayEdit.checkSize c) (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t) (index : Returns c b [] (.nat i))
    (small : Spec.numBytes xs.size ≤ c.limit) (succ : Spec.numBytes (i+1) ≤ c.limit) :
    holds c.model (slots a b j z t .stuck .stuck y) (ArrayDefault.test (decide (i < xs.size))) := by
  have check := ArrayDefault.bounds (z := z) ca ct size base index small succ
  intro w hw
  simp only [ArrayDefault.test, List.mem_singleton] at hw
  subst w
  exact check _ (List.mem_singleton_self _)

theorem next_index {σ : Nat → Spec.Term}
    (ok : Derive.run c.env c.limit [] p = some (.inc (.hole 1)))
    (cl : ∀ i, Closed (σ i)) (hi : Returns c (σ 1) [] (.nat i))
    (succ : Spec.numBytes (i+1) ≤ c.limit) : Returns c (fill σ p) [] (.nat (i+1)) := by
  obtain ⟨k,hk⟩ := hi.eventually
  refine .of_gives (run_ok cl (by simp [holds]) ok ⟨k,fun n hn => ?_⟩)
  simp [Soundness.job, Soundness.call, fill, hk n hn, Spec.numeral, succ]

theorem loop {initial : Array Value} (inv : equations c (p.replace rename) ((p.replace rename).replace update))
    (size : ArrayEdit.checkSize c) (get : ArrayGet.check c ``Array.getInternal)
    (add : ArrayEdit.check c ``Array.push .push) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (base : (ArrayRep P).holds (.array xs,s) t)
    (small : xs.size ≤ maxItems) (limit : EnoughBytes c)
    (cb : Closed b) (cj : Closed j) (cz : Closed z)
    (acc : (ArrayRep P).holds (.array (initial ++ xs.extract start i),s) z)
    (index : Returns c b [] (.nat i)) (count : Returns c j [] (.nat n))
    (succ : Spec.numBytes (i+1) ≤ c.limit) (lo : start ≤ i) (hi : n ≤ xs.size - i)
    (eq : equations c q ((p.replace rename).replace update)) (freshQ : Fresh (apply q)) :
    (ArrayRep P).holds (.array (initial ++ xs.extract start (i+n)),s) (fill (slots a b j z t) (apply q)) := by
  induction n generalizing i b j z q with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,stop⟩ := equations_ok eq
    have cl := slots_closed (x := .stuck) (t := .stuck) ca cb cj cz ct (fun _ _ => rfl) (fun _ _ => rfl)
    apply AtHead.array _ acc
    intro w hw
    refine run_ok (ctx := c.model) cl ?_ (stop (decide (i < xs.size))) hw
    intro v hv
    rcases List.mem_append.mp hv with hv|hv
    · exact tested size ca ct base index (ArrayEdit.bytes limit small) succ v hv
    · simp [Loop.zeroCase] at hv
      rcases hv with rfl|rfl
      · exact ⟨_,count.gives,fun _ => rfl⟩
      · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨next,out,he,hn,ho,push,inc,_⟩ := equations_ok eq
    let l := Spec.Term.lit (.natVal n)
    let σ := slots a b j z t .stuck .stuck l
    have hl : Closed l := fun _ _ => rfl
    have cl : ∀ i, Closed (σ i) := slots_closed ca cb cj cz ct (fun _ _ => rfl) (fun _ _ => rfl) l hl
    have lt : i < xs.size := by omega
    have fits : holds c.model σ step := by
      intro w hw
      rcases List.mem_append.mp hw with hv|hv
      · have cond := tested (j := j) (z := z) (y := l) size ca ct base index (ArrayEdit.bytes limit small) succ
        rw [decide_eq_true lt] at cond
        exact cond w hv
      · simp [Loop.succCase] at hv
        rcases hv with rfl|rfl
        · exact ⟨_,count.gives,fun _ => rfl⟩
        · refine ⟨.nat (n+1),⟨2,fun j hj => ?_⟩,fun _ => rfl⟩
          obtain _ | _ | j := j <;> try omega
          change Spec.numeral c.limit (n+1) = some (.nat (n+1))
          exact numeral_ok limit (ArrayEdit.fits (by omega))
    have index' := next_index inc cl index succ
    have acc' : (ArrayRep P).holds (.array (initial ++ xs.extract start (i+1)),s) (fill σ out) := by
      rw [Array.extract_succ_right (by omega) lt, Array.append_push]
      exact checkedPush push get add stable cl cb base acc index lt
    have tail := ih (fill_closed cl hn) hl (fill_closed cl ho)
      acc' index' ⟨1,rfl⟩ (ArrayDefault.succBytes limit (ArrayEdit.fits (by omega)))
      (by omega) (by omega) inv (fresh _)
    rw [← freshQ a b j z t l, show i + (n+1) = i+1+n by omega]
    refine AtHead.array ?_ tail
    intro v hv
    apply run_ok cl fits he
    change Soundness.Gives (Soundness.call c.model (.app (.app (fill σ
      ((p.replace rename).replace update)) (fill σ next)) (fill σ out)) []) v
    rw [next_eq p a b j z t l (fill σ next) (fill σ out)]
    exact hv



theorem extract (ok : check c ``Array.extract) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (small : xs.size ≤ maxItems)
    (limit : EnoughBytes c) (bound : Scalar.bounded i)
    (hi : Returns c b [] (.nat i)) (hk : Returns c z [] (.nat k)) :
    (ArrayRep P).holds (.array (xs.extract i k),s)
      (apps (.const ``Array.extract 1) [a,t,b,z]) := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨decl,hmin⟩,empty⟩,checked⟩,size⟩,get⟩,add⟩ := ok
  let σ := slots a b z a t
  have cl : ∀ i, Closed (σ i) := slots_closed ca cb cz ca ct (fun _ _ => rfl) (fun _ _ => rfl)
  have lengthOk := length_ok hmin size ca ct cz base small limit hi hk
  have cj : Closed (length a t b z) := fill_closed cl (p := count) rfl
  have ci : Closed (init a (length a t b z)) := by
    intro x d
    simp [init, apps, Spec.subst, ca _ _, cj _ _]
  have acc : (ArrayRep P).holds (.array (xs.extract i i),s) (init a (length a t b z)) := by
    rw [Array.extract_eq_empty_of_le (Nat.min_le_left ..)]
    exact empty_ok empty (ArrayOps.slots_default ca ca ca cj)
  unfold checkLoop at checked
  split at checked <;> try contradiction
  rename_i f next out he
  rw [Bool.and_eq_true] at checked
  have loopOk := loop (initial := #[]) checked.2 size get add stable ca ct base small limit cb cj ci
    (by simpa using acc) hi
    lengthOk (ArrayDefault.succBytes limit bound) (Nat.le_refl _) (by omega)
    checked.1 (by intro _ _ _ _ _ _; rfl)
  rw [Array.empty_append, show xs.extract i (i + (min k xs.size - i)) = xs.extract i k from
    Array.extract_eq_extract_right.mpr (by omega)] at loopOk
  apply AtHead.array (ArrayDefault.matchesDef.sound decl rfl cl)
  refine AtHead.array ?_ loopOk
  intro v hv
  apply Soundness.Gives.step
  change Soundness.Gives (Soundness.call c.model (Spec.subst
    (apps (.const ``Array.extract.loop 1) [a,t,.var 0,b,init a (.var 0)]) (length a t b z)) []) v
  simp only [apps, init, List.foldl_cons, List.foldl_nil, Spec.subst, ca _ _, ct _ _, cb _ _, BEq.rfl, ite_true]
  exact hv

theorem runExtract {f : Prim} (link : builtin? ``Array.extract = some f)
    (ok : check c ``Array.extract) (stable : AtHead P)
    (ca : Closed a) (ct : Closed t) (cb : Closed b) (cz : Closed z)
    (base : (ArrayRep P).holds (.array xs,s) t) (small : xs.size ≤ maxItems)
    (limit : EnoughBytes c) (bound : Scalar.bounded i)
    (hi : Returns c b [] (.nat i)) (hk : Returns c z [] (.nat k)) :
    (ArrayRep P).holds (f.run #[.erased,.array xs,.nat i,.nat k],s)
      (apps (.const ``Array.extract 1) [a,t,b,z]) := by
  have eq : f.run #[.erased,.array xs,.nat i,.nat k] = .array (xs.extract i k) := ArrayEdit.linked link rfl
  rw [eq]
  exact extract ok stable ca ct cb cz base small limit bound hi hk


end Lean.Kernel.VM.Refinement.Slice
