/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Spec

/-! Account for each constructor visited when comparing two representations of the same bytes. -/

namespace Lean.Kernel.VM.Refinement.ByteData
open Lean
open Soundness (Closed)
open Carrier (Matches)
variable {c : Context} {s : Store} {n : Nat} {b : ByteArray} {t u : Spec.Term}

def check (c : Context) : Bool :=
  Bytes.checkByte c && decide (Scalar.maxBits * 8 ≤ c.limit) &&
  Spec.literalLayout c.env ``String ``String.ofByteArray 2 &&
  Spec.literalLayout c.env ``ByteArray ``ByteArray.mk 1 &&
  Spec.dataFields c.env ``Array.mk 1 == 1 && Spec.dataFields c.env ``List.cons 2 == 2 &&
  Spec.dataFields c.env ``UInt8.ofBitVec 1 == 1 && Spec.dataFields c.env ``BitVec.ofFin 1 == 1 &&
  Spec.dataFields c.env ``Fin.mk 2 == 1

structure Byte (c : Context) (n : Nat) (t : Spec.Term) where
  bv : Spec.Term
  fin : Spec.Term
  value : Spec.Term
  proof : Spec.Term
  cb : Closed bv
  cf : Closed fin
  cv : Closed value
  cp : Closed proof
  outer : Returns c t [] (.ctor ``UInt8.ofBitVec [bv])
  word : Returns c bv [] (.ctor ``BitVec.ofFin [fin])
  index : Returns c fin [] (.ctor ``Fin.mk [value,proof])
  num : Returns c value [] (.nat n)

theorem read (h : (Bytes.rep c).holds (.nat n,s) t) : Nonempty (Byte c n t) := by
  have live : ¬ ∃ why, Value.nat n = .stuck why := by simp
  obtain ⟨a,as,ha,sa,h⟩ := h.resolve_right live
  obtain ⟨b,bs,hb,sb,h⟩ := h.resolve_right live
  obtain ⟨d,ds,hd,sd,h⟩ := h.resolve_right live
  obtain ⟨v,eq,_,num⟩ := h.resolve_right live
  obtain ⟨ca,rfl⟩ := sa.single (by simp [Wrapper.Layer.single,scalarFields?])
  obtain ⟨cb,rfl⟩ := sb.single (by simp [Wrapper.Layer.single,Wrapper.bv,scalarFields?])
  obtain ⟨cd,q,rfl,cq⟩ := sd.index rfl
  change Value.nat n = .nat v at eq
  cases eq
  exact ⟨a,b,d,q,ca,cb,cd,cq,ha,hb,hd,num⟩

theorem more {k j : Nat} {xs ys} (le : k ≤ j) (h : Matches c k xs ys) :
    Matches c j xs ys := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun i hi => ?_⟩
  have ok := hm i hi
  clear hm
  induction k generalizing j xs ys with
  | zero =>
    cases xs <;> cases ys <;> try contradiction
    cases j <;> rfl
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases xs <;> cases ys <;> try contradiction
      · rfl
      rw [Spec.sameData] at ok ⊢
      split at ok
      · split at ok
        · exact ih (by omega) ok
        · contradiction
      · contradiction

def Cost (c : Context) (t u : Spec.Term) (n : Nat) :=
  ∀ {k xs ys}, Matches c k xs ys → Matches c (k+n) (t::xs) (u::ys)

theorem byte (ok : check c) (a : Byte c n t) (b : Byte c n u) : Cost c t u 4 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  intro k xs ys rest
  apply Carrier.next a.outer b.outer (as := [a.bv]) (bs := [b.bv])
    (by simp [Spec.compareHead,ok.1.1.2])
  apply Carrier.next a.word b.word (as := [a.fin]) (bs := [b.fin])
    (by simp [Spec.compareHead,ok.1.2])
  apply Carrier.next a.index b.index (as := [a.value]) (bs := [b.value])
    (by simp [Spec.compareHead,ok.2])
  exact Carrier.next a.num b.num (as := []) (bs := []) (by simp [Spec.compareHead]) rest

abbrev Spine (c : Context) (s : Store) (xs : List UInt8) :=
  ArrayOps.Spine c.model (fun x u => (Bytes.rep c).holds (x,s) u)
    (xs.map (fun x => .nat x.toNat)) none

theorem spine (ok : check c) {xs : List UInt8}
    (l : Spine c s xs t) (r : Spine c s xs u) : Cost c t u (5*xs.length+1) := by
  induction xs generalizing t u with
  | nil =>
    cases l with | nil a =>
      cases r with | nil b =>
        exact fun rest => Carrier.next (.of_gives a) (.of_gives b)
          (as := []) (bs := []) (by simp [Spec.compareHead]) rest
  | cons x xs ih =>
    cases l with | cons a _ _ lt ls =>
      cases r with | cons b _ _ rt rs =>
        obtain ⟨al⟩ := read a
        obtain ⟨br⟩ := read b
        intro k ts us rest
        have tail := byte ok al br (ih ls rs rest)
        rw [List.length_cons, show k + (5*(xs.length+1)+1) =
            (k + (5*xs.length+1) + 4)+1 by omega]
        exact Carrier.next (.of_gives lt) (.of_gives rt) (as := [_,_]) (bs := [_,_])
          (by simp [Spec.compareHead, (show Spec.dataFields c.env ``List.cons 2 = 2 from by
            simp only [check,Bool.and_eq_true,beq_iff_eq] at ok; exact ok.1.1.1.2)]) tail

theorem cells (src : (ArrayRep (Bytes.rep c)).holds (.array (unpack b),s) t) :
    ∃ a, Returns c t [] (.ctor ``Array.mk [a]) ∧ Closed a ∧ Spine c s b.data.toList a := by
  obtain ⟨ds,ret,xs,a,eq,rfl,cl,sp⟩ := src
  change Value.array (unpack b) = .array xs at eq
  cases eq
  exact ⟨_,ret,cl,by simpa [unpack,Spine] using sp⟩

theorem arrays (ok : check c)
    (l : (ArrayRep (Bytes.rep c)).holds (.array (unpack b),s) t)
    (r : (ArrayRep (Bytes.rep c)).holds (.array (unpack b),s) u) :
    Cost c t u (5*b.size + 2) := by
  obtain ⟨a,lt,_,as⟩ := cells l
  obtain ⟨d,rt,_,ds⟩ := cells r
  intro k ts us rest
  have data := spine ok as ds rest
  have len : b.data.toList.length = b.size := by rw [Array.length_toList]; rfl
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [len] at data
  exact Carrier.next lt rt (as := [a]) (bs := [d]) (by simp [Spec.compareHead,ok.1.1.1.1.2]) data

theorem count {n i : Name} (shape : Spec.literalLayout c.env i n k) :
    Spec.dataFields c.env n k = 1 := by
  simp only [Spec.literalLayout,Id.run,pure] at shape
  split at shape <;> try contradiction
  split at shape <;> try contradiction
  exact eq_of_beq (Bool.and_eq_true_iff.mp shape).2

theorem literal (ok : check c) (b : ByteArray) (s : Store) :
    (ArrayRep (Bytes.rep c)).holds (.array (unpack b),s)
      (.proj ``ByteArray 0 (.lit (.byteArrayVal b))) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Bytes.literalData ok.1.1.1.1.1.1.1.1 ok.1.1.1.1.1.1.1.2 ⟨1,rfl⟩

theorem buffers (ok : check c) (s : Store) {v w : Spec.Value}
    (lt : Returns c t [] v) (rt : Returns c u [] w)
    (l : Buffer (Bytes.rep c) b v) (r : Buffer (Bytes.rep c) b w) :
    Cost c t u (5*b.size+3) := by
  have layout : Spec.literalLayout c.env ``ByteArray ``ByteArray.mk 1 := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1.2
  intro k ts us rest
  cases l <;> cases r
  · exact Carrier.next lt rt (as := []) (bs := []) (by simp [Spec.compareHead])
      (more (Nat.le_add_right _ _) rest)
  · rename_i a _ rhs
    exact Carrier.next lt rt (as := [.proj ``ByteArray 0 (.lit (.byteArrayVal b))]) (bs := [a])
      (by simp [Spec.compareHead,layout]) (arrays ok (literal ok b s) (rhs s) rest)
  · rename_i a _ lhs
    exact Carrier.next lt rt (as := [a]) (bs := [.proj ``ByteArray 0 (.lit (.byteArrayVal b))])
      (by simp [Spec.compareHead,layout]) (arrays ok (lhs s) (literal ok b s) rest)
  · rename_i a _ lhs d _ rhs
    exact Carrier.next lt rt (as := [a]) (bs := [d]) (by simp [Spec.compareHead,count layout])
      (arrays ok (lhs s) (rhs s) rest)

theorem strings (ok : check c) (s : Store) {v w : Spec.Value} {x : String}
    (lt : Returns c t [] v) (rt : Returns c u [] w)
    (l : Encoding (Bytes.rep c) x v) (r : Encoding (Bytes.rep c) x w) :
    Cost c t u (5*x.toUTF8.size+4) := by
  have layout : Spec.literalLayout c.env ``String ``String.ofByteArray 2 := by
    simp only [check,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1.1.2
  intro k ts us rest
  have lit : Returns c (.lit (.byteArrayVal x.toUTF8)) [] (.bytes x.toUTF8) := ⟨1,rfl⟩
  cases l <;> cases r
  · exact Carrier.next lt rt (as := []) (bs := []) (by simp [Spec.compareHead])
      (more (Nat.le_add_right _ _) rest)
  · rename_i a _ _ _ _ ret rhs
    exact Carrier.next lt rt (as := [.lit (.byteArrayVal x.toUTF8)]) (bs := [a])
      (by simp [Spec.compareHead,layout]) (buffers ok s lit ret .literal rhs rest)
  · rename_i a _ _ _ _ ret lhs
    exact Carrier.next lt rt (as := [a]) (bs := [.lit (.byteArrayVal x.toUTF8)])
      (by simp [Spec.compareHead,layout]) (buffers ok s ret lit lhs .literal rest)
  · rename_i a _ _ _ _ ret lhs d _ _ _ _ ret' rhs
    exact Carrier.next lt rt (as := [a]) (bs := [d]) (by simp [Spec.compareHead,count layout])
      (buffers ok s ret ret' lhs rhs rest)

end Lean.Kernel.VM.Refinement.ByteData
