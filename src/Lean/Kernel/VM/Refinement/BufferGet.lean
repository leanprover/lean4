/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.Unsigned
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

import all Lean.Kernel.VM.Refinement.BufferCode

import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.ArrayAppend
import all Lean.Kernel.VM.Refinement.Decision

import all Lean.Kernel.VM.Refinement.BufferSize
import all Lean.Kernel.VM.Refinement.ListGet
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.Number

/-! Byte access on literal values and on the backing list of a constructed buffer. -/

namespace Lean.Kernel.VM.Refinement.Bytes
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok holds)
open ArrayOps (Spine)

variable {c : Context} {s : Store} {b : ByteArray} {t u i : Spec.Term}
  {n : Nat} {xs : List UInt8} {p q : Pattern}

def layers := width.layers
def go (xs : Pattern) := Pattern.app (.app (.const ``ByteArray.getAsNat!.go 0) xs) (.hole 2)
def src := go (.app (.app (.const ``Array.toList 1) u8) (.app (.const ``ByteArray.data 0) (.hole 4)))
def entry := go (.hole 4)

def equations (c : Context) (p q : Pattern) : Bool :=
  let run := Derive.run c.env c.limit
  decide (run [Loop.nilInput] p = some (.num 0)) &&
  decide (run (Loop.consInput :: Loop.zeroCase) p =
    some (.jump (Wrapper.projected layers (.hole 5)))) &&
  decide (run (Loop.consInput :: Loop.succCase) p = some (.jump q))

def checkLoop (c : Context) : Bool :=
  match Derive.run c.env c.limit (Loop.consInput :: Loop.succCase) entry with
  | some (.jump p) =>
    let body := p.replace ListGet.rename
    equations c entry (body.replace ListGet.update) && equations c body (body.replace ListGet.update)
  | _ => false

def checkRead (c : Context) : Bool :=
  match c.env.find? ``ByteArray.getAsNat! with
  | some (.defnInfo d) =>
    d.safety == .safe && d.levelParams.isEmpty &&
      decide (batch [] d.value [.hole 4,.hole 2] = (src,[])) &&
      checkData c && ArrayOps.toList c.model && layers.all (Wrapper.Layer.valid c) && checkLoop c
  | _ => false

def readList (xs : List UInt8) (n : Nat) := (xs[n]?.getD 0).toNat
def read (b : ByteArray) (n : Nat) := if h : n < b.size then b[n].toNat else 0

theorem read_eq (b : ByteArray) (n : Nat) : readList b.data.toList n = read b n := by
  simp only [readList,read,getElem?_def,Array.length_toList,ByteArray.size_data]
  split <;> first | rfl | simp [*]; rfl

theorem loop {a : Spec.Term} (ca : Closed a)
    (valid : layers.all (Wrapper.Layer.valid c))
    (inv : equations c (p.replace ListGet.rename) ((p.replace ListGet.rename).replace ListGet.update))
    (ct : Closed t) (ci : Closed i)
    (base : Spine c.model (fun x z => (rep c).holds (x,s) z)
      (xs.map fun x => Value.nat x.toNat) none t)
    (hn : Returns c i [] (.nat n)) (small : numBytes n ≤ c.limit)
    (ok : equations c q ((p.replace ListGet.rename).replace ListGet.update))
    (same : ∀ x y k, fill (slots a a i a t x y k) q = fill (slots a a i a t) q) :
    Returns c (fill (slots a a i a t) q) [] (.nat (readList xs n)) := by
  induction xs generalizing n t i q with
  | nil =>
    cases base with
    | nil hg =>
      simp only [equations,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [show readList [] n = 0 by simp [readList]]
      apply Returns.of_gives
      apply run_ok (ctx := c.model) (ArrayOps.slots_default ca ci ca ct) _ ok.1.1 ⟨0,fun _ _ => rfl⟩
      intro k hk
      simp only [List.mem_singleton] at hk
      subst k
      exact ⟨_,hg,fun _ => rfl⟩
  | cons x xs ih =>
    cases base with
    | @cons _ _ _ _ v w hv cv cw hg hr =>
      simp only [equations,Bool.and_eq_true,decide_eq_true_eq] at ok
      cases n with
      | zero =>
        have cl := slots_closed ca ca ci ca ct cv cw
        rw [← same v w .stuck]
        have nat := Wrapper.peelAll (σ := slots a a i a t v w) (x := .hole 5)
          (P := NatRep c) (v := .nat x.toNat) (s := s) valid hv (fun _ h => by contradiction)
        obtain ⟨m,eq,_,h⟩ | ⟨_,eq⟩ := nat
        · change Value.nat x.toNat = .nat m at eq
          cases eq
          apply Returns.of_gives
          apply run_ok (ctx := c.model) cl _ ok.1.2 h.gives
          intro k hk
          simp [Loop.zeroCase] at hk
          rcases hk with rfl|rfl|rfl
          · exact ⟨_,hg,fun _ => rfl⟩
          · exact ⟨_,hn.gives,fun _ => rfl⟩
          · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
        · contradiction
      | succ n =>
        let k := Spec.Term.lit (.natVal n)
        have ck : Closed k := fun _ _ => rfl
        have cl := slots_closed ca ca ci ca ct cv cw k ck
        have hc : holds c.model (slots a a i a t v w k) (Loop.consInput :: Loop.succCase) := by
          intro d hd
          rw [List.mem_cons] at hd
          rcases hd with rfl|hd
          · exact ⟨_,hg,fun _ => rfl⟩
          · exact Spine.succ hn.gives small rfl d hd
        have tail := ih cw ck hr (.of_gives (.step ⟨0,fun _ _ => rfl⟩))
          (Nat.le_trans (Number.numBytes_mono (Nat.le_succ _)) small)
          inv (ListGet.fresh p a w k)
        rw [← same v w k]
        apply Returns.of_gives
        apply run_ok cl hc ok.2
        change Soundness.Gives (Soundness.call c.model (fill _ _) []) _
        rw [ListGet.next]
        exact tail.gives

theorem read_small (b : ByteArray) (n : Nat) : read b n ≤ maxItems := by
  unfold read
  split
  · exact Nat.le_trans (Nat.le_of_lt (UInt8.toNat_lt _)) (by decide)
  · exact Nat.zero_le _

theorem readLiteral (limit : EnoughBytes c) (ret : Returns c t [] (.bytes b))
    (index : Returns c i [] (.nat n)) :
    Returns c (apps (.const ``ByteArray.getAsNat! 0) [t,i]) [] (.nat (read b n)) := by
  obtain ⟨k,hk⟩ := ret.eventually
  obtain ⟨j,hj⟩ := index.eventually
  apply Returns.app
  apply Returns.app
  refine ⟨max k j + 1,?_⟩
  have num := numeral_ok limit (ArrayEdit.fits (read_small b n))
  unfold read at num ⊢
  simp [Spec.eval,Spec.step,Spec.constant,Spec.primitive?,hk _ (Nat.le_max_left k j),
    hj _ (Nat.le_max_right k j),num]

theorem readBuffer (ok : checkRead c) (limit : EnoughBytes c) (ct : Closed t)
    (ci : Closed i) (cu : Closed u)
    (ret : Returns c t [] (.ctor ``ByteArray.mk [u])) (index : Returns c i [] (.nat n))
    (small : numBytes n ≤ c.limit)
    (base : ∀ s, (ArrayRep (rep c)).holds (.array (unpack b),s) u) (store : Store) :
    Returns c (apps (.const ``ByteArray.getAsNat! 0) [t,i]) [] (.nat (read b n)) := by
  unfold checkRead at ok
  split at ok <;> try contradiction
  rename_i d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨safe,arity⟩,eq⟩,check⟩,proj⟩,valid⟩,inv⟩ := ok
  unfold checkLoop at inv
  split at inv <;> try contradiction
  simp only [Bool.and_eq_true] at inv
  have arr := data (s := store) check limit ct ret (.array cu base)
  have cd : Closed (.app (.const ``ByteArray.data 0) t) :=
    fun x k => by simp [Spec.subst,ct x k]
  have sp := ArrayEdit.project proj (a := .const ``UInt8 0) (fun _ _ => rfl) cd arr
  simp only [unpack,Array.toList_map] at sp
  have cl : Closed (ArrayEdit.view (.const ``UInt8 0) (.app (.const ``ByteArray.data 0) t)) :=
    fun x k => by simp [ArrayEdit.view,Spec.subst,ct x k]
  have tail := loop ct valid inv.2 cl ci sp index small inv.1 (fun _ _ _ => rfl)
  rw [read_eq] at tail
  have source : Returns c (Spec.term d.value) [t,i] (.nat (read b n)) := by
    refine .of_gives (Soundness.batch_nil (ArrayOps.slots_default ct ci ct ct) d.value
      [.hole 4,.hole 2] ?_)
    rw [eq]
    exact tail.gives
  obtain ⟨k,hk⟩ := ret.eventually
  obtain ⟨j,hj⟩ := source.eventually
  apply Returns.app
  apply Returns.app
  refine ⟨max k j + 1,?_⟩
  simp [Spec.eval,Spec.step,Spec.constant,Spec.primitive?,Spec.unfoldBytes,
    hk _ (Nat.le_max_left k j),hd,safe,arity,guard,hj _ (Nat.le_max_right k j)]

theorem getAsNat (store : Store) {v : Spec.Value} (ok : checkRead c) (limit : EnoughBytes c)
    (ct : Closed t) (ci : Closed i) (index : Returns c i [] (.nat n))
    (small : numBytes n ≤ c.limit) (ret : Returns c t [] v)
    (shape : Buffer (rep c) b v) :
    Returns c (apps (.const ``ByteArray.getAsNat! 0) [t,i]) [] (.nat (read b n)) := by
  cases shape with
  | literal => exact readLiteral limit ret index
  | array cu base => exact readBuffer ok limit ct ci cu ret index small base store

end Lean.Kernel.VM.Refinement.Bytes

namespace Lean.Kernel.VM.Refinement
open Lean

variable {c : Context} {p : Program} {id : Nat} {Γ : List Slot} {a i : Expr} {x y : Code}

theorem NatCode.bytesGetAsNat (link : GeneralLink p id ``ByteArray.getAsNat! 2)
    (ok : Bytes.checkRead c) (src : NatCode c p Γ x a .bytes) (idx : NatCode c p Γ y i .nat) :
    NatCode c p Γ (.call id #[x,y]) (.app (.app (.const ``ByteArray.getAsNat! []) a) i) .nat := by
  refine strictTwo link src idx ?_
  intro t u limit ct cu v w store f hv hw hf
  rcases hv with ⟨bs,eq,_,view,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes bs at eq
    subst v
    rcases hw with ⟨n,eq,small,hn⟩|⟨why,eq⟩
    · change w = .nat n at eq
      subst w
      have eq : f.run #[.bytes bs,.nat n] =
          (if h : n < bs.size then Value.nat bs[n].toNat else .nat 0) := by
        apply ArrayEdit.linked hf
        rw [show builtin? ``ByteArray.getAsNat! = bytePrim? ``ByteArray.getAsNat! from rfl]
        simp [bytePrim?,prim,Prim.run]
      have read : f.run #[.bytes bs,.nat n] = .nat (Bytes.read bs n) := by
        rw [eq,Bytes.read]
        split <;> rfl
      exact .inl ⟨_,read,ArrayEdit.fits (Bytes.read_small bs n),
        Bytes.getAsNat store ok limit ct cu hn (limit.bound small) ret shape⟩
    · change w = .stuck why at eq
      subst w
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

end Lean.Kernel.VM.Refinement
