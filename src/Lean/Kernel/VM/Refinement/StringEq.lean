/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.ListRules
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Carrier
import Init.Data.String.Basic
import Init.Data.ByteArray.Lemmas
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.TransportBytes
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.StringRules

/-!
The decision procedure for strings compares the first pair of bytes directly
and calls List.beq on the tails. A byte may be constructed by an arbitrary
computation. Both comparisons project the same natural number from it.
-/

namespace Lean.Kernel.VM.Refinement.StringCells
open Lean Derive ByteEq
open Soundness (Closed Gives call run_ok holds fill job)
open Soundness.ByteEqProof (ty)
open DecideList (boolName)

variable {c : Context} {s : Store} {t u : Spec.Term}
  {l r : Pattern} {σ : Nat → Spec.Term}

def elem : Pattern :=
  .app (.app (.app (.app (.const ``BEq.beq 1) (.const ``UInt8 0)) byteInst) (.hole 8)) (.hole 9)

def path (i : Nat) := Pattern.proj ``Fin 0 (.proj ``BitVec 0 (.proj ``UInt8 0 (.hole i)))

def projects (c : Context) (l r : Pattern) : Bool :=
  ArrayAccess.first c ``UInt8.ofBitVec ``UInt8 &&
  ArrayAccess.first c ``BitVec.ofFin ``BitVec &&
  ArrayAccess.first c ``Fin.mk ``Fin &&
  decide (Derive.run c.env c.limit [] l = some (.jump (path 8))) &&
  decide (Derive.run c.env c.limit [] r = some (.jump (path 9)))

def head (i : Nat) (empty : Bool) : Assumption :=
  if empty then ⟨.call (i+6) [],``List.nil,[]⟩
  else ⟨.call (i+6) [],``List.cons,[.hole (i+8),.hole (i+10)]⟩

def nilCase (c : Context) (a b : Bool) : Bool :=
  DecideList.result (a && b) (Derive.run c.env c.limit [head 0 a,head 1 b] bytes)

def both : Case := [head 0 false,head 1 false]

def check (c : Context) : Bool := Id.run do
  let eval := Derive.run c.env c.limit
  -- Check the first comparison against the same projections as the tail.
  let some (.op ``Nat.beq [l,r]) := eval [] elem | return false
  let diff : Assumption := ⟨.op ``Nat.beq [l,r],``Bool.false,[]⟩
  let step := fun b => DecideList.result b (eval (rest b :: equal l r :: both) bytes)
  return projects c l r && ListComparison.compareCheck false c ``List.beq &&
    nilCase c true true && nilCase c true false && nilCase c false true &&
    DecideList.result false (eval (diff :: both) bytes) && step true && step false

def inputs (t u a b xs ys : Spec.Term) : Nat → Spec.Term
  | 6 => t
  | 7 => u
  | 8 => a
  | 9 => b
  | 10 => xs
  | 11 => ys
  | _ => .stuck

theorem closed {a b xs ys}
    (ct : Closed t) (cu : Closed u) (ca : Closed a) (cb : Closed b)
    (cx : Closed xs) (cy : Closed ys) : ∀ i, Closed (inputs t u a b xs ys i) := by
  intro i
  unfold inputs
  split <;> first | assumption | intro _ _; rfl

theorem cmp {x y : Nat} (ok : projects c l r) (cl : ∀ i, Closed (σ i))
    (a : ByteData.Byte c x (σ 8)) (b : ByteData.Byte c y (σ 9)) :
    Gives (job c.model σ (.op ``Nat.beq [l,r])) (.ctor (boolName (x == y)) []) := by
  simp only [projects,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,hl⟩,hr⟩ := ok
  have num (i : Nat) {n : Nat} (v : ByteData.Byte c n (σ i)) :
      Gives (Soundness.call c.model (fill σ (path i)) []) (.nat n) :=
    (ArrayAccess.project h₃ (ArrayAccess.project h₂
      (ArrayAccess.project h₁ v.outer v.word) v.index) v.num).gives
  obtain ⟨i,hi⟩ := run_ok (ctx := c.model) cl (by simp [holds]) hl (num 8 a)
  obtain ⟨k,hk⟩ := run_ok (ctx := c.model) cl (by simp [holds]) hr (num 9 b)
  simp only [job,List.map_cons,List.map_nil]
  apply Gives.step
  refine ⟨max i k,fun n hn => ?_⟩
  simp only [Soundness.call] at hi hk
  simp [Spec.step,Spec.constant,Spec.primitive?,Spec.binary,hi n (by omega),hk n (by omega),
    Spec.bool,boolName,bind,Option.bind]

theorem byteEq (x y : UInt8) : (x.toNat == y.toNat) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [UInt8.toNat_inj]

-- The values and fuel below are witnesses for ListComparison.equal_ok. The string
-- instruction itself operates directly on the UTF-8 bytes.
def byteValues (xs : List UInt8) := packList (xs.map (fun x => .nat x.toNat))

def compareByte : Value → Value → Value
  | .nat x, .nat y => .bool (x == y)
  | _, _ => .stuck ``UInt8

theorem compareBytes (xs ys : List UInt8) :
    ListComparison.equal compareByte (xs.length + 1) (byteValues xs) (byteValues ys) =
      .bool (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [List.cons_beq_cons]
      change (match Value.bool (x.toNat == y.toNat) with
        | .ctor ``Bool.true _ _ => ListComparison.equal compareByte (xs.length+1) (byteValues xs) (byteValues ys)
        | .ctor ``Bool.false _ _ => Value.bool false
        | _ => Value.stuck ``List.beq) = _
      rw [byteEq]
      cases x == y
      · rfl
      · exact ih ys

theorem chunk {xs : List UInt8} (h : ByteData.Spine c s xs t) :
    (ChunkRep (Bytes.rep c)).holds (byteValues xs,s) t := by
  refine .inl ⟨_,none,Chunk.Layout.plain _,?_⟩
  intro u
  induction xs generalizing t with
  | nil => cases h with | nil k => exact .nil k
  | cons x xs ih =>
    cases h with
    | cons l ca cb r tail => exact .cons (ScalarType.restate l u) ca cb r (ih tail)

theorem tail {xs ys : List UInt8}
    (proj : projects c l r) (eval : Derive.run c.env c.limit [] elem = some (.op ``Nat.beq [l,r]))
    (ok : ListComparison.compareCheck false c ``List.beq)
    (ct : Closed t) (cu : Closed u)
    (lt : ByteData.Spine c s xs t) (rt : ByteData.Spine c s ys u) :
    Gives (Soundness.call c.model (.const ``List.beq 1) [ty,Soundness.ByteEqProof.inst,t,u])
      (.ctor (boolName (xs == ys)) []) := by
  have cmp : ListComparison.Compares c Bytes.byte compareByte ty Soundness.ByteEqProof.inst := by
    intro x y a b s ca cb left right
    change (∃ i, compareByte x y = .bool i ∧ _) ∨ ∃ e, compareByte x y = .stuck e
    unfold compareByte
    split
    · obtain ⟨a⟩ := ByteData.read left
      obtain ⟨b⟩ := ByteData.read right
      have st : Closed .stuck := fun _ _ => rfl
      have cl := closed st st ca cb st st
      have out := run_ok (ctx := c.model) cl (by simp [holds]) eval (cmp proj cl a b)
      exact .inl ⟨_,rfl,.of_gives out⟩
    · exact .inr ⟨_,rfl⟩
  have result := ListComparison.equal_ok ok (fun _ _ => rfl) (fun _ _ => rfl)
    cmp ct cu (chunk lt) (chunk rt) (xs.length+1)
  rw [compareBytes] at result
  rcases result with ⟨bit,hb,ret⟩|⟨why,hb⟩
  · have eq : (xs == ys) = bit := by
      change Value.bool (xs == ys) = Value.bool bit at hb
      generalize (xs == ys) = z at hb ⊢
      cases z <;> cases bit <;> simp [Value.bool] at hb ⊢
    rw [eq]
    exact ret.gives.unapp.unapp.unapp.unapp
  · change Value.bool (xs == ys) = Value.stuck why at hb
    generalize (xs == ys) = z at hb
    cases z <;> contradiction

def decision (t u : Spec.Term) : Spec.Term := fill (inputs t u .stuck .stuck .stuck .stuck) bytes

theorem sound {xs ys : List UInt8}
    (ok : check c) (ct : Closed t) (cu : Closed u)
    (lt : ByteData.Spine c s xs t) (rt : ByteData.Spine c s ys u) :
    Soundness.DecideListProof.Returns c.model (decision t u) (xs == ys) := by
  simp only [check,Id.run,pure] at ok
  split at ok <;> try contradiction
  rename_i l r eval
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨proj,loop⟩,hnn⟩,hnc⟩,hcn⟩,diff⟩,yes⟩,no⟩ := ok
  have cl : Closed .stuck := fun _ _ => rfl
  cases xs with
  | nil =>
    cases lt with | nil h =>
    cases ys with
    | nil =>
      cases rt with | nil k =>
      refine Soundness.DecideListProof.result_ok (ctx := c.model) (p := bytes)
        (closed ct cu cl cl cl cl) (c := [head 0 true,head 1 true]) ?_ hnn
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨_,h,fun _ => rfl⟩
      · exact ⟨_,k,fun _ => rfl⟩
    | cons y ys =>
      cases rt with | cons _item cd ce k _tail =>
      rename_i b₁ b₂
      refine Soundness.DecideListProof.result_ok (ctx := c.model) (p := bytes) (σ := inputs t u .stuck b₁ .stuck b₂)
        (closed ct cu cl cd cl ce) (c := [head 0 true,head 1 false]) ?_ hnc
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨_,h,fun _ => rfl⟩
      · exact ⟨_,k,fun _ => rfl⟩
  | cons x xs =>
    cases lt with | cons L ca cb h as =>
    rename_i a₁ a₂
    cases ys with
    | nil =>
      cases rt with | nil k =>
      refine Soundness.DecideListProof.result_ok (ctx := c.model) (p := bytes) (σ := inputs t u a₁ .stuck a₂ .stuck)
        (closed ct cu ca cl cb cl) (c := [head 0 false,head 1 true]) ?_ hcn
      intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact ⟨_,h,fun _ => rfl⟩
      · exact ⟨_,k,fun _ => rfl⟩
    | cons y ys =>
      cases rt with | cons R cd ce k bs =>
      rename_i b₁ b₂
      let σ := inputs t u a₁ b₁ a₂ b₂
      have hs := closed ct cu ca cd cb ce
      obtain ⟨A⟩ := ByteData.read L
      obtain ⟨B⟩ := ByteData.read R
      have test : holds c.model σ
          (⟨.op ``Nat.beq [l,r],boolName (x == y),[]⟩ :: both) := by
        intro z hz
        simp only [both,List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl | rfl
        · have test := cmp (x := x.toNat) (y := y.toNat) proj hs A B
          rw [byteEq] at test
          exact ⟨_,test,fun _ => rfl⟩
        · exact ⟨_,h,fun _ => rfl⟩
        · exact ⟨_,k,fun _ => rfl⟩
      rw [List.cons_beq_cons]
      cases he : (x == y) <;> rw [he] at test
      · exact Soundness.DecideListProof.result_ok (σ := σ) hs test diff
      have tailOK := tail proj eval loop cb ce as bs
      have facts : holds c.model σ (rest (xs == ys) :: equal l r :: both) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨_,tailOK,fun _ => rfl⟩
        · exact test z hz
      rw [Bool.true_and]
      cases e : (xs == ys) <;> rw [e] at facts
      · exact Soundness.DecideListProof.result_ok (σ := σ) hs facts no
      · exact Soundness.DecideListProof.result_ok (σ := σ) hs facts yes

end Lean.Kernel.VM.Refinement.StringCells

namespace Lean.Kernel.VM.Refinement.StringEq
open Lean Derive ByteEq
open Soundness (Closed Gives run_ok holds fill job jump_ok shape)
open DecideList (boolName)
variable {c : Context} {s : Store} {n : Name} {x y : String} {t u : Spec.Term}

def fields (i : Nat) : Case :=
  [⟨.call i [], ``String.ofByteArray,[.hole (i+2),.hole (i+8)]⟩,
   ⟨.call (i+2) [], ``ByteArray.mk,[.hole (i+4)]⟩,
   ⟨.call (i+4) [], ``Array.mk,[.hole (i+6)]⟩]

def route (b : Bool) : Case :=
  ⟨.jump (.proj ``Decidable 0 bytes),boolName b,[]⟩ :: fields 0 ++ fields 1

structure View (c : Context) (s : Store) (x : String) (t : Spec.Term) where
  buf : Spec.Term
  pf : Spec.Term
  arr : Spec.Term
  list : Spec.Term
  cb : Closed buf
  cp : Closed pf
  ca : Closed arr
  cl : Closed list
  str : ∃ v, Returns c t [] v ∧ ∀ i, shape i v = some (``String.ofByteArray,[buf,pf])
  bytes : ∃ v, Returns c buf [] v ∧ ∀ i, shape i v = some (``ByteArray.mk,[arr])
  array : Returns c arr [] (.ctor ``Array.mk [list])
  spine : ByteData.Spine c s x.toUTF8.data.toList list

theorem view (s : Store) {v : Spec.Value}
    (ok : ByteData.check c) (ret : Returns c t [] v) (src : Encoding (Bytes.rep c) x v) :
    Nonempty (View c s x t) := by
  have build {buf pf : Spec.Term} {w : Spec.Value}
      (cb : Closed buf) (cp : Closed pf) (hs : ∀ i, shape i v = some (``String.ofByteArray,[buf,pf]))
      (hb : Returns c buf [] w) (data : Buffer (Bytes.rep c) x.toUTF8 w) :
      Nonempty (View c s x t) := by
    cases data with
    | literal =>
      obtain ⟨_,av,cl,sp⟩ := ByteData.cells (ByteData.literal ok x.toUTF8 s)
      exact ⟨⟨buf,pf,_,_,cb,cp,(fun _ _ => rfl),cl,
        ⟨_,ret,hs⟩,⟨_,hb,fun _ => rfl⟩,av,sp⟩⟩
    | array ca data =>
      obtain ⟨_,av,cl,sp⟩ := ByteData.cells (data s)
      exact ⟨⟨buf,pf,_,_,cb,cp,ca,cl,⟨_,ret,hs⟩,⟨_,hb,fun _ => rfl⟩,av,sp⟩⟩
  cases src with
  | literal =>
    exact build (buf := .lit (.byteArrayVal x.toUTF8)) (pf := .proj ``String 1 (.lit (.strVal x)))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) ⟨1,rfl⟩ .literal
  | bytes ct cp raw buf => exact build ct cp (fun _ => rfl) raw buf

def args (t u : Spec.Term) (left : View c s x t) (right : View c s y u) :
    Nat → Spec.Term
  | 0 => t
  | 1 => u
  | 2 => left.buf
  | 3 => right.buf
  | 4 => left.arr
  | 5 => right.arr
  | 6 => left.list
  | 7 => right.list
  | 8 => left.pf
  | 9 => right.pf
  | _ => .stuck

theorem closed (ct : Closed t) (cu : Closed u)
    (left : View c s x t) (right : View c s y u) :
    ∀ i, Closed (args t u left right i) := by
  intro i
  unfold args
  split
  · exact ct
  · exact cu
  · exact left.cb
  · exact right.cb
  · exact left.ca
  · exact right.ca
  · exact left.cl
  · exact right.cl
  · exact left.cp
  · exact right.cp
  · exact fun _ _ => rfl

variable {ctx : Model}
/-- Validate a sequence of transports. Only proof equalities and the two
lists for which we established equality can be used as endpoints. -/
def transports (ctx : Model) (facts : Case) : Nat → Pattern → Bool
  | 0, p => DecideList.result true (Derive.run ctx.env ctx.maxBytes facts p)
  | n+1, p =>
    match Derive.run ctx.env ctx.maxBytes facts p with
    | some (.apply ``Eq.rec 2 (ty::x::_::v::y::_::as)) =>
      castOK ty x y && transports ctx facts n (as.foldl .app v)
    | _ => false

theorem transport_ok {σ : Nat → Spec.Term} {facts : Case} {n : Nat} {p : Pattern}
    (hs : ∀ i, Closed (σ i)) (hc : holds ctx σ facts)
    (hr : Spec.hasEqRec ctx.env) (hp : Spec.propConst ctx.env ``Eq 3)
    (hd : ∃ k, ∀ i ≥ k, Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i)
      Spec.maxDataChecks [σ 6] [σ 7])
    (hf : transports ctx facts n p) : Soundness.DecideListProof.Returns ctx (fill σ p) true := by
  induction n generalizing p with
  | zero => exact Soundness.DecideListProof.result_ok hs hc hf
  | succ n ih =>
    rw [transports] at hf
    split at hf <;> try contradiction
    rename_i ty x mot v y pf args he
    rw [Bool.and_eq_true] at hf
    obtain ⟨q,hq,h⟩ := ih hf.2
    have hv := jump_ok _ _ _ h
    rw [List.append_nil] at hv
    refine ⟨q,hq,run_ok hs hc he ?_⟩
    simp only [job,List.map_cons]
    apply Gives.step
    have allowed : ∃ k, ∀ i ≥ k, (fill σ ty).isProp ctx.env 0 ||
        Spec.sameData ctx.env (Spec.eval ctx.env ctx.maxBytes i) Spec.maxDataChecks
          [fill σ x] [fill σ y] := by
      have hh := hf.1
      unfold castOK at hh
      split at hh <;> try contradiction
      · simp only [fill]
        exact ⟨hd.choose,fun i hi => by simp [hd.choose_spec i hi]⟩
      · exact ⟨0,fun _ _ => by simp [fill,Spec.Term.isProp,hp]⟩
    obtain ⟨k,hk⟩ := allowed
    obtain ⟨m,hm⟩ := hv
    refine ⟨max k m, fun i hi => ?_⟩
    have hag := hk i (by omega)
    simp only [Spec.step,Spec.constant,Spec.primitive?,hr,↓reduceIte,Spec.eqRec]
    simp only [Soundness.call] at hm
    rcases Bool.or_eq_true_iff.mp hag with hh | hh <;> simp [hh,guard,hm i (by omega)]


def boolean (c : Context) : Bool :=
  [false,true].all fun b =>
    let ctor := boolName b
    decide (Derive.run c.env c.limit [] (.const ctor 0) = some (.ctor ctor []))

def check (c : Context) (name : Name) : Bool :=
  let eval := Derive.run c.env c.limit
  ByteData.check c && StringCells.check c &&
    ArrayAccess.first c ``Decidable.intro ``Decidable &&
    Spec.hasEqRec c.env && Spec.propConst c.env ``Eq 3 &&
    DecideList.result false (eval (route false) (ByteEq.entry name)) &&
    transports c.model (route true) 3 (ByteEq.entry name) && boolean c

theorem projected {b : Bool} (hd : ArrayAccess.first c ``Decidable.intro ``Decidable)
    (hb : boolean c) (ret : Soundness.DecideListProof.Returns c.model t b) :
    Gives (Soundness.call c.model (.proj ``Decidable 0 t) []) (.ctor (boolName b) []) := by
  unfold ArrayAccess.first at hd
  split at hd <;> try contradiction
  rename_i info he
  simp only [boolean,List.all_eq_true,decide_eq_true_eq] at hb
  exact Soundness.ByteEqProof.project ret he (eq_of_beq hd) (hb b (by cases b <;> simp))

theorem equality (s : Store) {v w : Spec.Value}
    (ct : Closed t) (cu : Closed u)
    (lt : Returns c t [] v) (rt : Returns c u [] w)
    (l : Encoding (Bytes.rep c) x v) (r : Encoding (Bytes.rep c) y w)
    (ok : check c n) (bound : x = y → 5 * x.utf8ByteSize < Spec.maxDataChecks) :
    Soundness.DecideListProof.Returns c.model (.app (.app (.const n 0) t) u) (x == y) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨data,cells⟩,hd⟩,hr⟩,hp⟩,no⟩,yes⟩,hb⟩ := ok
  obtain ⟨a⟩ := view s data lt l
  obtain ⟨b⟩ := view s data rt r
  let σ := args t u a b
  have eq : (x.toUTF8.data.toList == y.toUTF8.data.toList) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq]
    exact ⟨fun h => String.toByteArray_inj.mp (ByteArray.ext (Array.ext' h)),by rintro rfl; rfl⟩
  have dec := StringCells.sound cells a.cl b.cl a.spine b.spine
  rw [eq] at dec
  have facts : holds c.model σ (route (x == y)) := by
    intro z hz
    simp [route,fields] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,projected hd hb dec,fun _ => rfl⟩
    · obtain ⟨_,ret,shape⟩ := a.str; exact ⟨_,ret.gives,shape⟩
    · obtain ⟨_,ret,shape⟩ := a.bytes; exact ⟨_,ret.gives,shape⟩
    · exact ⟨_,a.array.gives,fun _ => rfl⟩
    · obtain ⟨_,ret,shape⟩ := b.str; exact ⟨_,ret.gives,shape⟩
    · obtain ⟨_,ret,shape⟩ := b.bytes; exact ⟨_,ret.gives,shape⟩
    · exact ⟨_,b.array.gives,fun _ => rfl⟩
  have cl := closed ct cu a b
  cases test : (x == y) <;> rw [test] at facts
  · exact Soundness.DecideListProof.result_ok cl facts no
  · apply transport_ok cl facts hr hp _ yes
    obtain rfl := beq_iff_eq.mp test
    have rows := ByteData.spine data a.spine b.spine
      (show Carrier.Matches c 0 [] [] from ⟨0,fun _ _ => rfl⟩)
    have len : x.toUTF8.data.toList.length = x.utf8ByteSize := by rw [Array.length_toList]; rfl
    exact ByteData.more (by rw [len]; have := bound rfl; omega) rows

end Lean.Kernel.VM.Refinement.StringEq
