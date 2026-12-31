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
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.ArrayExtract
import all Lean.Kernel.VM.Refinement.ArrayAccess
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
`Array.appendCore` uses the extract loop with a nonempty accumulator.
-/

namespace Lean.Kernel.VM.Refinement.Append
open Lean Derive
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)
open ArrayGet (AtHead)

def entry : Pattern := .app (ArrayOps.head ``Array.appendCore.loop) (.hole 2)

def zero : Pattern :=
  .app (.app (.app (.const ``OfNat.ofNat 1) (.const ``Nat 0)) (.lit (.natVal 0)))
    (.app (.const ``instOfNatNat 0) (.lit (.natVal 0)))

def body : Pattern :=
  .app (.app (.app (ArrayOps.head ``Array.appendCore.loop) (ArrayOps.head ``Array.size)) zero) (.hole 3)

def checkCore (c : Context) : Bool :=
  ArrayDefault.matchesDef c ``Array.appendCore [.hole 0,.hole 3,.hole 4] body &&
    decide (Derive.run c.env c.limit [] zero = some (.num 0)) &&
    Slice.checkLoop c entry && ArrayEdit.checkSize c &&
    ArrayGet.check c ``Array.getInternal && ArrayEdit.check c ``Array.push .push

variable {c : Context} {P : ValueRep c} {s : Store} {xs ys : Array Value}
  {a t z : Spec.Term}

theorem size (ok : ArrayEdit.checkSize c) (limit : EnoughBytes c)
    (ca : Closed a) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t) (small : xs.size ≤ maxItems) :
    Returns c (apps (.const ``Array.size 1) [a,t]) [] (.nat xs.size) := by
  obtain ⟨f,link⟩ : ∃ f, builtin? ``Array.size = some f := ⟨_,rfl⟩
  obtain ⟨n, res, val⟩ := ArrayEdit.runSize link ok ca ct base (ArrayEdit.bytes limit small)
  have eq : f.run #[.erased, .array xs] = .nat xs.size := ArrayEdit.linked link rfl
  cases Value.nat.inj (res.symm.trans eq)
  exact val

theorem appendCore (ok : checkCore c) (stable : AtHead P)
    (ca : Closed a) (cz : Closed z) (ct : Closed t)
    (init : (ArrayRep P).holds (.array ys,s) z)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (small : xs.size ≤ maxItems) (limit : EnoughBytes c) :
    (ArrayRep P).holds (.array (ys ++ xs),s) (apps (.const ``Array.appendCore 1) [a,z,t]) := by
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨decl,hz⟩,checked⟩,len⟩,get⟩,add⟩ := ok
  let σ := slots a a a z t
  have cl : ∀ i, Closed (σ i) := ArrayOps.slots_default ca ca cz ct
  have begin : Returns c (fill σ zero) [] (.nat 0) :=
    .of_gives (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) hz ⟨0,fun _ _ => rfl⟩)
  have sz := size len limit ca ct base small
  have cs : Closed (apps (.const ``Array.size 1) [a,t]) := by
    intro u d
    simp [apps, Spec.subst, ca _ _, ct _ _]
  unfold Slice.checkLoop at checked
  split at checked <;> try contradiction
  rename_i f next out he
  rw [Bool.and_eq_true] at checked
  have loop := Slice.loop (initial := ys) (start := 0) checked.2 len get add stable ca ct base
    small limit (fill_closed cl (p := zero) rfl) cs cz (by simpa using init) begin sz
    (ArrayDefault.succBytes limit (ArrayEdit.fits (by decide)))
    (Nat.le_refl _) (by simp) checked.1 (by intro _ _ _ _ _ _; rfl)
  rw [Nat.zero_add, Array.extract_size] at loop
  exact AtHead.array (ArrayDefault.matchesDef.sound decl rfl cl) loop


-- The fold starts with an explicit range check, then reduces its trip count
-- (`size - 0`) before entering the same loop as extract.
def aligned : Assumption :=
  let n := ArrayOps.head ``Array.size
  ⟨.op ``Nat.ble [n,n],``Bool.true,[]⟩

def first (b : Bool) : Assumption :=
  ⟨.op ``Nat.ble [.app (.const ``Nat.succ 0) zero,ArrayOps.head ``Array.size],
    if b then ``Bool.true else ``Bool.false,[]⟩

def count : Head := .op ``Nat.sub [ArrayOps.head ``Array.size,zero]
def empty : Case := aligned :: first false :: ⟨count,``Nat.zero,[]⟩ :: Loop.zeroCase
def nonempty : Case := aligned :: first true :: ⟨count,``Nat.succ,[.hole 7]⟩ :: Loop.succCase

def append : Pattern := .app (.app (.app (.const ``Array.append 1) (.hole 0)) (.hole 3)) (.hole 4)

def hAppend : Pattern :=
  let inst := Pattern.app (.app (.const ``instHAppendOfAppend 1) (.hole 0)) (.hole 5)
  .app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend 3) (.hole 1)) (.hole 2)) (.hole 7)) inst)
    (.hole 3)) (.hole 4)

def inst (n : Name) : Pattern := .app (.const n 1) (.hole 0)
def method : Pattern := .app (.app (.proj ``Append 0 (.hole 5)) (.hole 3)) (.hole 4)

def checkMethod (c : Context) (dict target : Name) : Bool :=
  let run := Derive.run c.env c.limit
  decide (run [] (inst dict) = some (.ctor ``Append.mk [inst target])) &&
  ArrayAccess.first c ``Append.mk ``Append && decide (run [] hAppend = some (.jump method))

def check (c : Context) (p : Pattern) : Bool :=
  let run := Derive.run c.env c.limit
  ArrayEdit.checkSize c && ArrayGet.check c ``Array.getInternal && ArrayEdit.check c ``Array.push .push &&
    decide (run [] zero = some (.num 0)) &&
    decide (run empty p = some (.call 3 [])) &&
    match run nonempty p with
    | some (.jump (.app (.app f next) out)) =>
      let loop := f.replace Slice.rename
      decide (f = loop.replace Slice.update) && next.bounded 0 && out.bounded 0 &&
        decide (run [] next = some (.inc zero)) && Slice.checkPush c zero out &&
        Slice.equations c loop (loop.replace Slice.update)
    | _ => false

def initial (a z t : Spec.Term) (n : Nat) :=
  slots a a (.lit (.natVal n)) z t .stuck .stuck (.lit (.natVal (n-1)))

theorem closed {n : Nat} (ca : Closed a) (cz : Closed z) (ct : Closed t) :
    ∀ i, Closed (initial a z t n i) :=
  slots_closed ca ca (fun _ _ => rfl) cz ct (fun _ _ => rfl) (fun _ _ => rfl) _ (fun _ _ => rfl)

theorem assumptions (len : ArrayEdit.checkSize c)
    (hz : Derive.run c.env c.limit [] zero = some (.num 0))
    (ca : Closed a) (cz : Closed z) (ct : Closed t)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (small : xs.size ≤ maxItems) (limit : EnoughBytes c) :
    holds c.model (initial a z t xs.size) (if xs.size = 0 then empty else nonempty) := by
  let σ := initial a z t xs.size
  have cl : ∀ i, Closed (σ i) := closed ca cz ct
  have begin : Returns c (fill σ zero) [] (.nat 0) :=
    .of_gives (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) hz ⟨0,fun _ _ => rfl⟩)
  have size := size len limit ca ct base small
  have check : Returns c (bin ``Nat.ble (apps (.const ``Array.size 1) [a,t])
      (apps (.const ``Array.size 1) [a,t])) [] (boolHead true) :=
    Returns.binary (op := fun x y => Spec.bool (x ≤ y)) rfl size size (by simp [Spec.bool]; rfl)
  have length : Returns c (bin ``Nat.sub (apps (.const ``Array.size 1) [a,t]) (fill σ zero))
      [] (.nat xs.size) := Returns.binary (op := fun x y => Spec.numeral c.limit (x-y))
        rfl size begin (numeral_ok limit (ArrayEdit.fits small))
  have fits := ArrayDefault.bounds (z := z) ca ct len base begin (ArrayEdit.bytes limit small)
    (ArrayDefault.succBytes limit (ArrayEdit.fits (by decide)))
  have fst : holds c.model σ [first (decide (0 < xs.size))] := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    exact fits _ (List.mem_singleton_self _)
  have clt : Soundness.Gives (Soundness.call c.model (.lit (.natVal xs.size)) []) (.nat xs.size) :=
    ⟨1,by rintro (_|n) h; · omega
          rfl⟩
  split
  · rename_i h
    rw [decide_eq_false (show ¬ 0 < xs.size by omega)] at fst
    intro w hw
    simp [empty,Loop.zeroCase] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,check.gives.unapp.unapp,fun _ => rfl⟩
    · exact fst _ (List.mem_singleton_self _)
    · exact ⟨_,length.gives.unapp.unapp,fun _ => by rw [h]; rfl⟩
    · exact ⟨_,clt,fun _ => by rw [h]; rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  · rename_i h
    rw [decide_eq_true (show 0 < xs.size by omega)] at fst
    intro w hw
    simp [nonempty,Loop.succCase] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,check.gives.unapp.unapp,fun _ => rfl⟩
    · exact fst _ (List.mem_singleton_self _)
    · exact ⟨_,length.gives.unapp.unapp,fun _ => by cases he : xs.size <;> first | contradiction | rfl⟩
    · exact ⟨_,clt,fun _ => by cases he : xs.size <;> first | contradiction | rfl⟩
    · refine ⟨.nat xs.size, ⟨2,fun j hj => ?_⟩,fun _ => by
        cases he : xs.size <;> first | contradiction | rfl⟩
      obtain _ | _ | j := j <;> try omega
      change Spec.numeral c.limit (xs.size-1+1) = some (.nat xs.size)
      rw [show xs.size-1+1 = xs.size by omega]
      exact numeral_ok limit (ArrayEdit.fits small)



theorem append_ok {p : Pattern} (ok : check c p) (stable : AtHead P)
    (ca : Closed a) (cz : Closed z) (ct : Closed t)
    (init : (ArrayRep P).holds (.array ys,s) z)
    (base : (ArrayRep P).holds (.array xs,s) t)
    (small : xs.size ≤ maxItems) (limit : EnoughBytes c) :
    (ArrayRep P).holds (.array (ys ++ xs),s) (fill (initial a z t xs.size) p) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨len,get⟩,add⟩,hz⟩,stop⟩,step⟩ := ok
  let σ := initial a z t xs.size
  have cl : ∀ i, Closed (σ i) := closed ca cz ct
  have flags := assumptions len hz ca cz ct base small limit
  by_cases h : xs.size = 0
  · rw [ite_eq_left h] at flags
    have same : ys ++ xs = ys := by simp [Array.eq_empty_of_size_eq_zero h]
    rw [same]
    exact AtHead.array (fun _ hw => run_ok cl flags stop hw) init
  rw [ite_eq_right h] at flags
  split at step <;> try contradiction
  rename_i f next out head
  simp only [Bool.and_eq_true, decide_eq_true_eq] at step
  obtain ⟨⟨⟨⟨⟨eq,hn⟩,ho⟩,inc⟩,push⟩,inv⟩ := step
  have begin : Returns c (fill σ zero) [] (.nat 0) :=
    .of_gives (run_ok (ctx := c.model) (c := []) cl (by simp [holds]) hz ⟨0,fun _ _ => rfl⟩)
  have first : Returns c (fill σ next) [] (.nat 1) := by
    obtain ⟨k,hk⟩ := begin.eventually
    refine .of_gives (run_ok cl (by simp [holds]) inc ⟨k,fun n hn => ?_⟩)
    simp [Soundness.job, Soundness.call, hk n hn, Spec.numeral]
    exact ArrayEdit.bytes limit (show 1 ≤ maxItems by decide)
  have lt : 0 < xs.size := by omega
  have acc : (ArrayRep P).holds (.array (ys ++ xs.extract 0 1),s) (fill σ out) := by
    rw [Array.extract_succ_right (by omega) lt, Array.append_push]
    have same : ys ++ xs.extract 0 0 = ys := by simp
    rw [same]
    exact Slice.checkedPush push get add stable cl (fill_closed cl (p := zero) rfl) base init begin lt
  let tail := Spec.Term.lit (.natVal (xs.size-1))
  have loop := Slice.loop (n := xs.size-1) inv len get add stable ca ct base small limit
    (fill_closed cl hn) (j := tail) (fun _ _ => rfl) (fill_closed cl ho)
    acc first ⟨1,rfl⟩ (ArrayDefault.succBytes limit (ArrayEdit.fits (by decide)))
    (Nat.zero_le _) (Nat.le_refl _) inv (Slice.fresh _)
  rw [show 1 + (xs.size - 1) = xs.size by omega, Array.extract_size] at loop
  apply AtHead.array _ loop
  intro v hv
  apply run_ok cl flags head
  change Soundness.Gives (Soundness.call c.model (.app (.app (fill σ f)
    (fill σ next)) (fill σ out)) []) v
  have jump : fill σ f = fill (slots a (fill σ next) tail (fill σ out) t) (f.replace Slice.rename) :=
    (congrArg (fill σ) eq).trans (Slice.next_eq f a a (.lit (.natVal xs.size)) z t tail
      (fill σ next) (fill σ out))
  rw [jump]
  exact hv


theorem dispatch {u l r b : Spec.Term}
    {dict target : Name} (ok : checkMethod c dict target) (ca : Closed a) (cz : Closed z) (ct : Closed t)
    (cu : Closed u) (cl : Closed l) (cr : Closed r) (cb : Closed b) :
    ArrayOps.Reduces c.model (apps (.const ``HAppend.hAppend 3) [l,r,u,
      apps (.const ``instHAppendOfAppend 1) [b,.app (.const dict 1) a],z,t])
      (apps (.const target 1) [a,z,t]) := by
  simp only [checkMethod, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨instOk,first⟩,methodOk⟩ := ok
  let τ : Nat → Spec.Term := fun _ => a
  have decl : Returns c (fill τ (inst dict)) [] (.ctor ``Append.mk [fill τ (inst target)]) :=
    .of_gives (run_ok (ctx := c.model) (c := []) (σ := τ) (fun _ => ca)
      (by simp [holds]) instOk ⟨0,fun _ _ => rfl⟩)
  let σ := slots b l r z t (fill τ (inst dict)) .stuck u
  have closed : ∀ i, Closed (σ i) := slots_closed cb cl cr cz ct
    (fill_closed (σ := τ) (fun _ => ca) (p := inst dict) rfl) (fun _ _ => rfl) u cu
  have proj := (ArrayAccess.project first decl).applyMany [z,t]
  intro v hv
  apply run_ok (ctx := c.model) closed (by simp [holds]) methodOk
  exact (proj (Returns.of_gives hv)).gives

end Lean.Kernel.VM.Refinement.Append
