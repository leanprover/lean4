/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.ArrayCode
import all Lean.Kernel.VM.Refinement.ArrayDefault
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.BufferAccess
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferSize
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Derive string byte operations from the backing byte array. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive
open Soundness (Closed slots slots_closed fill run_ok)

variable {c : Context} {p : Program} {s : Store} {id : Nat} {str : String}
  {Γ : List Slot} {a i pf : Expr} {x y : Code} {t u j h : Spec.Term}

namespace Utf8

def pos : ScalarType := .record ``String.Pos.Raw.mk 0 (.cons .nat .nil)

def buf : Pattern := .app (.const ``String.toByteArray 0) (.hole 4)
def idx : Pattern := .app (.const ``String.Pos.Raw.byteIdx 0) (.hole 2)

def valid : Pattern := .lam (.lam
  (.app (.app (.app (.app (.const ``LT.lt 1) (.const ``Nat 0)) (.const ``instLTNat 0))
    (.var 0)) (.app (.const ``ByteArray.size 0) (.var 1))))

def field : Pattern :=
  .app (.app (.app (.app (.app (.app (.app (.app (.const ``GetElem.getElem 3)
    (.const ``ByteArray 0)) (.const ``Nat 0)) (.const ``UInt8 0)) valid)
    (.const ``ByteArray.instGetElemNatUInt8LtSize 0)) buf) idx) (.hole 3)

def checkGet (c : Context) : Bool :=
  Bytes.checkString c ``String.toByteArray && Bytes.checkGet c && Bytes.checkGetter c &&
  ArrayAccess.first c ``String.Pos.Raw.mk ``String.Pos.Raw &&
  decide (Derive.run c.env c.limit [] idx = some (.jump (.proj ``String.Pos.Raw 0 (.hole 2)))) &&
  ArrayDefault.matchesDef c ``String.getUTF8Byte [.hole 4,.hole 2,.hole 3] field 0

def checkSize (c : Context) : Bool :=
  Bytes.checkString c ``String.toByteArray && Bytes.checkSize c &&
  ArrayDefault.matchesDef c ``String.utf8ByteSize [.hole 4] (.app (.const ``ByteArray.size 0) buf) 0

theorem size {v : Spec.Value} (s : Store) (ok : checkSize c) (limit : EnoughBytes c)
    (ct : Closed t) (ret : Returns c t [] v) (data : Encoding (Bytes.rep c) str v)
    (bound : str.toUTF8.size ≤ maxItems) :
    Returns c (.app (.const ``String.utf8ByteSize 0) t) [] (.nat str.utf8ByteSize) := by
  simp only [checkSize,Bool.and_eq_true] at ok
  obtain ⟨_,arr,shape⟩ := Bytes.stringView ok.1.1 ct ret data
  have cb : Closed (.app (.const ``String.toByteArray 0) t) := by
    intro i u
    simp [Spec.subst,ct i u]
  exact .of_gives (ArrayDefault.matchesDef.sound ok.2 rfl (σ := fun _ => t) (fun _ => ct)
    _ (Bytes.size s ok.1.2 limit cb bound arr shape).gives)

theorem read {v : Spec.Value} {n : Nat} (ok : checkGet c) (limit : EnoughBytes c)
    (ct : Closed t) (cu : Closed u) (ch : Closed h)
    (ret : Returns c t [] v) (data : Encoding (Bytes.rep c) str v)
    (pos : Returns c u [] (.ctor ``String.Pos.Raw.mk [j]))
    (index : Returns c j [] (.nat n)) (bound : n < str.utf8ByteSize) :
    (Bytes.rep c).holds (.nat (str.getUTF8Byte ⟨n⟩ bound).toNat,s)
      (apps (.const ``String.getUTF8Byte 0) [t,u,h]) := by
  simp only [checkGet,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨view,get⟩,inst⟩,layout⟩,proj⟩,defn⟩ := ok
  have cl := slots_closed ct ct cu ch ct ct ct
  let σ := slots t t u h t t t
  obtain ⟨_,arr,shape⟩ := Bytes.stringView view ct ret data
  have raw : Returns c (fill σ idx) [] (.nat n) :=
    .of_gives (run_ok (ctx := c.model) cl (by simp [Soundness.holds]) proj
      (ArrayAccess.project layout pos index).gives)
  have cb : Closed (fill σ buf) := Soundness.fill_closed cl (p := buf) rfl
  have ci : Closed (fill σ idx) := Soundness.fill_closed cl (p := idx) rfl
  apply ArrayGet.AtHead.scalar Bytes.byte (ArrayDefault.matchesDef.sound defn rfl cl)
  apply (Bytes.rep c).expand (Bytes.dispatch inst cb ci)
  exact Bytes.get get limit cb ci ch arr shape raw bound

theorem sizeCode (ok : checkSize c) (link : GeneralLink p id ``String.utf8ByteSize 1)
    (base : NatCode c p Γ x a .utf8) :
    NatCode c p Γ (.call id #[x]) (.app (.const ``String.utf8ByteSize []) a) .nat := by
  refine NatCode.strictOne link base ?_
  intro t limit ct v store f hv hf
  rcases hv with ⟨str,eq,sz,_,ret,data⟩|⟨why,eq⟩
  · change v = .str str at eq
    subst v
    exact .inl ⟨_,ArrayEdit.linked hf rfl,ArrayEdit.fits sz,size store ok limit ct ret data sz⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

theorem getCode (ok : checkGet c) (link : GeneralLink p id ``String.getUTF8Byte 3)
    (base : NatCode c p Γ x a .utf8) (index : NatCode c p Γ y i pos) :
    NatCode c p Γ (.call id #[x,y,.erased])
      (.app (.app (.app (.const ``String.getUTF8Byte []) a) i) pf) Bytes.byte := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.scalar (base.ready limit slots) valid .empty ?_
  intro v _ valid strict hv
  refine Arguments.scalar (index.ready limit slots) valid strict ?_
  intro j _ valid strict hj
  refine Arguments.erased c valid strict ?_
  intro store valid strict
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (Bytes.rep c).holds (f.run #[v,j,.erased],store) _
  rcases hv with ⟨str,eq,sz,_,ret,data⟩|⟨why,eq⟩
  · change v = .str str at eq
    subst v
    rcases hj with ⟨⟨xs⟩,eq,ts,raw,fields⟩|⟨why,eq⟩
    · change j = .ctor ``String.Pos.Raw.mk 0 ⟨xs⟩ at eq
      subst j
      change RecordFields _ [NatRep c] xs ts at fields
      cases fields with
      | @cons _ w _ _ _ _ _ item rest =>
        cases rest
        rcases item store with ⟨n,eq,_,hn⟩|⟨why,eq⟩
        · change w = .nat n at eq
          subst w
          have eq : f.run #[.str str,.ctor ``String.Pos.Raw.mk 0 #[.nat n],.erased] =
              (if h : n < str.utf8ByteSize then Value.nat (str.getUTF8Byte ⟨n⟩ h).toNat
               else .stuck ``String.getUTF8Byte) := by
            apply ArrayEdit.linked hf
            rw [show builtin? ``String.getUTF8Byte = stringPrim? ``String.getUTF8Byte from rfl]
            simp [stringPrim?,prim,Prim.run]
          rw [eq]
          split
          · rename_i h
            exact read ok limit (ρ.read_closed a) (ρ.read_closed i) (ρ.read_closed pf) ret data raw hn h
          · exact .inr ⟨_,rfl⟩
        · change w = .stuck why at eq
          subst w
          exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
    · change j = .stuck why at eq
      subst j
      exact .inr ⟨_,ArrayEdit.linked hf rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨_,ArrayEdit.linked hf rfl⟩

def decodeHead (n : Name) : Pattern :=
  .app (.app (.const n 0) (.hole 4)) (.hole 3)

def checkDecode (c : Context) (n : Name) : Bool :=
  decide (Derive.run c.env c.limit [] (decodeHead n) =
    some (.ctor ``String.ofByteArray [.hole 4,.hole 3]))

theorem decode {n : Name} (which : n = ``String.ofByteArray ∨ n = ``String.fromUTF8)
    (ok : checkDecode c n) (link : GeneralLink p id n 2)
    (base : NatCode c p Γ x a .bytes) :
    NatCode c p Γ (.call id #[x,.erased]) (.app (.app (.const n []) a) pf) .utf8 := by
  refine NatCode.strictTwo link base .erased ?_
  intro t u _ ct cu v w store f hv _ hf
  rcases hv with ⟨b,eq,sz,_,ret,shape⟩|⟨why,eq⟩
  · change v = .bytes b at eq
    subst v
    have read : f.run #[.bytes b,w] =
        match String.fromUTF8? b with
        | some s => Value.str s
        | none => .stuck n := by
      rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl
    rw [read,String.fromUTF8?]
    by_cases valid : b.IsValidUTF8
    · rw [dite_eq_left valid]
      refine .inl ⟨String.fromUTF8 b valid,rfl,sz,_,.of_gives ?_,.bytes ct cu ret shape⟩
      exact run_ok (ctx := c.model) (slots_closed ct ct ct cu ct ct ct)
        (by simp [Soundness.holds]) (of_decide_eq_true ok) ⟨0,fun _ _ => rfl⟩
    · rw [dite_eq_right valid]; exact .inr ⟨_,rfl⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨n,by rcases which with rfl|rfl <;> exact ArrayEdit.linked hf rfl⟩

def nilFacts : Case := [⟨.call 0 [],``List.nil,[]⟩]

def checkNil (c : Context) : Bool := Id.run do
  let g := Derive.run c.env c.limit nilFacts
  let some (.ctor ``String.ofByteArray [buf,pf]) := g (.app (.const ``String.ofList 0) (.hole 0)) | return false
  let some (.ctor ``ByteArray.mk [arr]) := g buf | return false
  let some (.ctor ``Array.mk [xs]) := g arr | return false
  return (buf.bounded 0 && pf.bounded 0) && arr.bounded 0 && xs.bounded 0 && decide (g xs = some (.ctor ``List.nil []))

theorem empty (ok : checkNil c) (link : GeneralLink p id ``String.ofList 1)
    (base : NatCode c p Γ x a (.record ``List.nil 0 .nil)) :
    NatCode c p Γ (.call id #[x]) (.app (.const ``String.ofList []) a) .utf8 := by
  refine NatCode.strictOne link base ?_
  intro t _ ct v store f hv hf
  rcases hv with ⟨⟨xs⟩,eq,ts,raw,fields⟩|⟨why,eq⟩
  · change RecordFields c [] xs ts at fields
    cases fields
    change v = .ctor ``List.nil 0 #[] at eq
    subst v
    have cl : ∀ i:Nat, Closed ((fun _ => t) i) := fun _ => ct
    have facts : Soundness.holds c.model (fun _ => t) nilFacts := by
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_,raw.gives,fun _ => rfl⟩
    simp only [checkNil,Id.run,pure] at ok
    split at ok <;> try contradiction
    rename_i buf pf str
    split at ok <;> try contradiction
    rename_i arr bytes
    split at ok <;> try contradiction
    rename_i inner av
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have sret := run_ok cl facts str ⟨0,fun _ _ => rfl⟩
    have bret := run_ok cl facts bytes ⟨0,fun _ _ => rfl⟩
    have aret := run_ok cl facts av ⟨0,fun _ _ => rfl⟩
    have empty := run_ok cl facts ok.2 ⟨0,fun _ _ => rfl⟩
    refine .inl ⟨"",ArrayEdit.linked hf (by
      change some (stringOfList (.ctor ``List.nil 0 #[])) = some (.str "")
      unfold stringOfList
      rw [arrayOfList]
      rfl),by decide,_,.of_gives sret,
      .bytes (Soundness.fill_closed cl ok.1.1.1.1) (Soundness.fill_closed cl ok.1.1.1.2)
        (.of_gives bret) (.array (Soundness.fill_closed cl ok.1.1.2) ?_)⟩
    intro store
    rw [show unpack "".toUTF8 = #[] by
      apply Array.eq_empty_of_size_eq_zero
      rw [Bytes.unpack_size]
      rfl]
    exact ⟨_,.of_gives aret,#[],_,rfl,rfl,Soundness.fill_closed cl ok.1.2,.nil empty⟩
  · change v = .stuck why at eq
    subst v
    exact .inr ⟨``String.ofList,ArrayEdit.linked hf (by
      change some (stringOfList (.stuck why)) = some (.stuck ``String.ofList)
      unfold stringOfList
      rw [arrayOfList]
      rfl)⟩

end Utf8

end Lean.Kernel.VM.Refinement
