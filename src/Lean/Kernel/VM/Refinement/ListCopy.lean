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
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListSlice
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Number
import all Lean.Kernel.VM.Refinement.ArrayScalar
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ArrayGet
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ArrayAccess
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs

/-! Relate the bounded, tail-recursive prefix copier to list append and take. -/

namespace Lean.Kernel.VM.Refinement
open Lean Derive

theorem finish (acc ys : List Value) :
    Selector.finish acc (packList ys) = packList (acc.reverse ++ ys) := by
  induction acc generalizing ys with
  | nil => rfl
  | cons x acc ih =>
    change Selector.finish acc (packList (x::ys)) = _
    rw [ih]
    simp

theorem copy (xs ys acc : List Value) (n fuel : Nat) :
    (Selector.copy id (packList ys) n fuel (packList xs) acc =
      packList (acc.reverse ++ (xs.take n ++ ys)) ∧ (n ≤ fuel ∨ xs.length < fuel)) ∨
    Selector.copy id (packList ys) n fuel (packList xs) acc = .stuck ``List.map := by
  induction n generalizing fuel xs acc with
  | zero =>
    left
    rw [Selector.copy,finish]
    simp
  | succ n ih =>
    cases fuel with
    | zero => exact .inr (by rw [Selector.copy])
    | succ k =>
      cases xs with
      | nil =>
        left
        rw [show packList [] = .ctor ``List.nil 0 #[] from rfl, Selector.copy, finish]
        simp [Value.consView]
      | cons x xs =>
        rw [show packList (x::xs) = .ctor ``List.cons 1 #[x,packList xs] from rfl, Selector.copy]
        have tail := ih xs (x::acc) k
        simpa [List.take_succ_cons,Value.consView] using tail

theorem append_eq (xs ys : List Value) :
    Selector.append (packList xs) (packList ys) = packList (xs ++ ys) ∨
    Selector.append (packList xs) (packList ys) = .stuck ``List.map := by
  rcases copy xs ys [] 1048577 1048576 with ⟨eq,h⟩|h
  · have size : xs.length ≤ 1048577 := by omega
    exact .inl (by simpa [Selector.append, List.take_of_length_le size] using eq)
  · exact .inr h

theorem take_eq (n : Nat) (xs : List Value) :
    Selector.take n (packList xs) = packList (xs.take n) ∨
    Selector.take n (packList xs) = .stuck ``List.map := by
  rcases copy xs [] [] n 1048576 with ⟨eq,_⟩|h
  · exact .inl (by simpa [Selector.take,show packList [] = .ctor ``List.nil 0 #[] from rfl] using eq)
  · exact .inr h

theorem drop_eq (n : Nat) (xs : List Value) :
    dropList (packList xs) n = packList (xs.drop n) := by
  induction n generalizing xs with
  | zero => rw [dropList,List.drop_zero]
  | succ n ih =>
    cases xs with
    | nil => simp [packList,dropList]
    | cons x xs =>
      rw [show packList (x::xs) = .ctor ``List.cons 1 #[x,packList xs] from rfl,
        dropList, List.drop_succ_cons]
      exact ih xs


variable {c : Context} {s : Store} {ty : ScalarType}
  {a t z : Spec.Term} {v w : Value}

theorem append_sound (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (left : (ListRep (ty.rep c)).holds (v,s) t) (right : (ListRep (ty.rep c)).holds (w,s) z) :
    (ListRep (ty.rep c)).holds (binaryResult Selector.append v w,s)
      (apps (.const ``List.append 1) [a,t,z]) := by
  obtain ⟨xs,he,l⟩|⟨why,he⟩ := left
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = packList xs at he
  subst v
  obtain ⟨ys,he,r⟩|⟨why,he⟩ := right
  case inr =>
    change w = .stuck why at he
    subst w
    exact .inr ⟨why,by cases xs <;> rfl⟩
  change w = packList ys at he
  subst w
  rw [show binaryResult Selector.append (packList xs) (packList ys) =
    Selector.append (packList xs) (packList ys) by cases xs <;> cases ys <;> rfl]
  rcases append_eq xs ys with eq|eq <;> rw [eq]
  · obtain ⟨_,p,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    exact .inl ⟨_,rfl,fun store => Spine.append spec ca ct cz (l store) (r store) (by intro _ h; contradiction)
      nil cons (fun _ _ => rfl)⟩
  · exact .inr ⟨_,rfl⟩

theorem finishLayout {v : Value} {ys : List Value} {r : Option Value}
    (h : Chunk.Layout v ys r) (acc : List Value) :
    Chunk.Layout (Selector.finish acc v) (acc.reverse ++ ys) r := by
  induction acc generalizing v ys with
  | nil => exact h
  | cons x acc ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (.cons rfl h)

-- An unsupported tail prevents reaching the second argument. The prefix
-- already traversed by the VM still agrees with the specification.
theorem appendLayout {xs ys : List Value} {tail rest : Option Value}
    (l : Chunk.Layout v xs tail) (r : Chunk.Layout w ys rest) (fuel : Nat) (acc : List Value) :
    Chunk.Layout (Selector.copy id w (fuel+1) fuel v acc)
      (acc.reverse ++ (xs ++ if tail.isSome then [] else ys)) (tail <|> rest) ∨
    Selector.copy id w (fuel+1) fuel v acc = .stuck ``List.map := by
  induction l generalizing acc fuel with
  | nil =>
    cases fuel with
    | zero => exact .inr rfl
    | succ k => exact .inl (finishLayout r acc)
  | blocked why =>
    cases fuel with
    | zero => exact .inr rfl
    | succ k => exact .inl (finishLayout (.blocked why) acc)
  | @cons x xs v tail r head _ ih =>
    cases fuel with
    | zero => exact .inr rfl
    | succ k =>
      rw [Selector.copy,head]
      simpa using ih k (x::acc)

theorem blockedTail {xs : List Value} {tail : Option Value}
    (l : Chunk.Layout v xs tail) {a : Value} (eq : tail = some a) :
    ∃ reason, a = .stuck reason := by
  induction l with
  | nil => contradiction
  | blocked why => exact ⟨_,(Option.some.inj eq).symm⟩
  | cons _ _ ih => exact ih eq

theorem appendChunk {P : ValueRep c} (accept : ∀ s why t, P.holds (.stuck why,s) t)
    (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (left : (ChunkRep P).holds (v,s) t) (right : (ChunkRep P).holds (w,s) z) :
    (ChunkRep P).holds (binaryResult Selector.append v w,s)
      (apps (.const ``List.append 1) [a,t,z]) := by
  unfold binaryResult
  split
  · exact .inr ⟨_,rfl⟩
  split
  · exact .inr ⟨_,rfl⟩
  obtain ⟨xs,tail,l,ls⟩ := Chunk.exposeFor accept left
  obtain ⟨ys,rest,r,rs⟩ := Chunk.exposeFor accept right
  rcases appendLayout l r 1048576 [] with layout|stuck
  · obtain ⟨_,q,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    refine .inl ⟨_,_,layout,fun store => Spine.append spec ca ct cz (ls store) (rs store)
      ?_ nil cons (fun _ _ => rfl)⟩
    intro x h u
    obtain ⟨why,rfl⟩ := blockedTail l h
    exact accept _ _ _
  · exact .inr ⟨_,stuck⟩

def takeList (n xs : Value) :=
  match n with
  | .nat i => Selector.take i xs
  | _ => .stuck ``List.take

theorem take_sound (ok : Loop.detect? c.env c.limit ``List.take 1 = some .take)
    (limit : EnoughBytes c)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (index : (NatRep c).holds (v,s) t) (src : (ListRep (ty.rep c)).holds (w,s) z) :
    (ListRep (ty.rep c)).holds (binaryResult takeList v w,s)
      (apps (.const ``List.take 1) [a,t,z]) := by
  obtain ⟨n,he,small,hn⟩|⟨why,he⟩ := index
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨xs,he,l⟩|⟨why,he⟩ := src
  case inr =>
    change w = .stuck why at he
    subst w
    exact .inr ⟨_,rfl⟩
  change w = packList xs at he
  subst w
  rw [show binaryResult takeList (.nat n) (packList xs) = Selector.take n (packList xs)
    by cases xs <;> rfl]
  rcases take_eq n xs with eq|eq <;> rw [eq]
  · obtain ⟨_,p,spec,nil,cons,zero,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    have size := limit.bound small
    refine .inl ⟨_,rfl,fun store => ?_⟩
    simpa using! Spine.slice (.inl rfl) spec ca cz ct (l store)
      (by intro _ h; contradiction) hn.gives size nil cons (zero rfl) (fun _ _ _ => rfl)
  · exact .inr ⟨_,rfl⟩

def drop (v w : Value) :=
  match v with
  | .nat n => dropList w n
  | _ => .stuck ``List.drop

theorem drop_sound (ok : Loop.detect? c.env c.limit ``List.drop 1 = some .drop)
    (limit : EnoughBytes c)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (index : (NatRep c).holds (v,s) t) (src : (ListRep (ty.rep c)).holds (w,s) z) :
    (ListRep (ty.rep c)).holds (drop v w,s) (apps (.const ``List.drop 1) [a,t,z]) := by
  obtain ⟨n,he,small,hn⟩|⟨why,he⟩ := index
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨xs,he,l⟩|⟨why,he⟩ := src
  case inr =>
    change w = .stuck why at he
    subst w
    apply Or.inr
    cases n <;> simp only [drop,dropList] <;> exact ⟨_,rfl⟩
  change w = packList xs at he
  subst w
  rw [drop,drop_eq]
  obtain ⟨_,p,spec,nil,cons,zero,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  have size : numBytes n ≤ c.limit :=
    Nat.le_trans (bytes_le n) (Nat.le_trans (Nat.mul_le_mul_right 8 (log2_bound small)) limit)
  refine .inl ⟨_,rfl,fun store => ?_⟩
  simpa using! Spine.slice (.inr rfl) spec ca cz ct (l store)
    (by intro _ h; contradiction) hn.gives size nil cons (zero rfl) (fun _ _ _ => rfl)


-- Taking an exact prefix drops the blocked suffix. Taking one more cell
-- keeps the suffix blocked, even if it is the first cell after a chunk.
theorem takeLayout {xs : List Value} {tail : Option Value}
    (l : Chunk.Layout w xs tail) (n fuel : Nat) (acc : List Value) :
    Chunk.Layout (Selector.copy id (.ctor ``List.nil 0 #[]) n fuel w acc)
      (acc.reverse ++ xs.take n) (if n ≤ xs.length then none else tail) ∨
    Selector.copy id (.ctor ``List.nil 0 #[]) n fuel w acc = .stuck ``List.map := by
  induction n generalizing xs w fuel acc with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, List.take_zero]
    exact .inl (finishLayout .nil acc)
  | succ n ih =>
    cases fuel with
    | zero => exact .inr rfl
    | succ k =>
      cases l with
      | nil =>
        simp only [List.take_nil,ite_self]
        exact .inl (finishLayout .nil acc)
      | blocked why =>
        simp only [List.take_nil, List.length_nil, show ¬ n+1 ≤ 0 by omega, ↓reduceIte]
        exact .inl (finishLayout (.blocked why) acc)
      | @cons x xs v tail r head rest =>
        rw [Selector.copy,head]
        simpa using ih rest k (x::acc)

theorem dropLayout {xs : List Value} {tail : Option Value}
    (l : Chunk.Layout w xs tail) (n : Nat) :
    Chunk.Layout (dropList w n) (xs.drop n) tail ∨ dropList w n = .stuck ``List.drop := by
  induction n generalizing xs w with
  | zero =>
    rw [dropList, List.drop_zero]
    exact .inl l
  | succ n ih =>
    cases l with
    | nil =>
      rw [dropList,List.drop_nil]
      exact .inl .nil
    | blocked why =>
      simp [dropList]
    | cons h rest =>
      rw [Chunk.drop_cons h, List.drop_succ_cons]
      exact ih rest

theorem takeChunk (ok : Loop.detect? c.env c.limit ``List.take 1 = some .take)
    (limit : EnoughBytes c)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (index : (NatRep c).holds (v,s) t) (src : (ChunkRep (ty.rep c)).holds (w,s) z) :
    (ChunkRep (ty.rep c)).holds (binaryResult takeList v w,s)
      (apps (.const ``List.take 1) [a,t,z]) := by
  unfold binaryResult
  split
  · exact .inr ⟨_,rfl⟩
  split
  · exact .inr ⟨_,rfl⟩
  obtain ⟨n,he,small,hn⟩|⟨why,he⟩ := index
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨xs,tail,l,ls⟩ := Chunk.expose src
  rcases takeLayout l n 1048576 [] with layout|stuck
  · obtain ⟨_,p,spec,nil,cons,zero,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    refine .inl ⟨_,_,layout,fun store => ?_⟩
    have blocked : ∀ x, tail = some x → ∀ u, (ty.rep c).holds (x,store) u := by
      intro x h u
      obtain ⟨why,rfl⟩ := blockedTail l h
      exact ty.stuck _ _ _ _
    simpa using! Spine.slice (.inl rfl) spec ca cz ct (ls store) blocked
      hn.gives (limit.bound small) nil cons (zero rfl) (fun _ _ _ => rfl)
  · exact .inr ⟨_,stuck⟩

theorem dropChunk (ok : Loop.detect? c.env c.limit ``List.drop 1 = some .drop)
    (limit : EnoughBytes c)
    (ca : Soundness.Closed a) (ct : Soundness.Closed t) (cz : Soundness.Closed z)
    (index : (NatRep c).holds (v,s) t) (src : (ChunkRep (ty.rep c)).holds (w,s) z) :
    (ChunkRep (ty.rep c)).holds (drop v w,s) (apps (.const ``List.drop 1) [a,t,z]) := by
  obtain ⟨n,he,small,hn⟩|⟨why,he⟩ := index
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨xs,tail,l,ls⟩ := Chunk.expose src
  rcases dropLayout l n with layout|stuck
  · obtain ⟨_,p,spec,nil,cons,zero,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    refine .inl ⟨_,_,layout,fun store => ?_⟩
    have blocked : ∀ x, tail = some x → ∀ u, (ty.rep c).holds (x,store) u := by
      intro x h u
      obtain ⟨why,rfl⟩ := blockedTail l h
      exact ty.stuck _ _ _ _
    simpa using! Spine.slice (.inr rfl) spec ca cz ct (ls store) blocked
      hn.gives (limit.bound small) nil cons (zero rfl) (fun _ _ _ => rfl)
  · exact .inr ⟨_,stuck⟩

variable {c : Context} {p : Program} {id : Nat} {ty : ScalarType}
  {Γ : List Slot} {a t z : Expr} {x y : Code} {u : Level}

theorem NatCode.nilAppend (link : TernaryLink p id Selector.append)
    (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (left : NatCode c p Γ x t (.record ``List.nil 0 .nil)) (right : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.append [u]) a) t) z) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (left.demand.sound limit slots d) (right.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  rcases hv with ⟨vs,hv,us,ret,fields⟩ | ⟨r,dead⟩
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    change v = _ at hv
    subst v
    rw [show binaryResult Selector.append (.ctor ``List.nil 0 #[]) w = w by cases w <;> rfl]
    apply ScalarType.observes hw
    obtain ⟨_,_,_,nil,_,_⟩ := Soundness.detect_ok (ctx := c.model) ok
    intro v h
    apply Returns.of_gives
    apply Soundness.run_ok (ArrayOps.slots_default (ρ.read_closed a) (ρ.read_closed a)
      (ρ.read_closed z) (ρ.read_closed t)) _ nil h.gives
    intro k hk
    have hk : k = Loop.nilInput := List.mem_singleton.mp hk
    subst k
    exact ⟨_,ret.gives,fun _ => rfl⟩
  · change v = .stuck r at dead
    subst v
    exact ty.stuck _ _ _ _

theorem NatCode.listAppend (link : TernaryLink p id Selector.append)
    (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (left : NatCode c p Γ x t (.list ty)) (right : NatCode c p Γ y z (.list ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.append [u]) a) t) z) (.list ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (left.demand.sound limit slots d) (right.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  exact append_sound (ty := ty) ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

theorem NatCode.appendAs {P : ValueRep c} (layout : ty.rep c = ChunkRep P)
    (accept : ∀ s why t, P.holds (.stuck why,s) t) (link : TernaryLink p id Selector.append)
    (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (left : NatCode c p Γ x t ty) (right : NatCode c p Γ y z ty) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.append [u]) a) t) z) ty := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (left.demand.sound limit slots d) (right.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  have hv := ScalarType.restate hv store
  rw [layout] at hv hw ⊢
  exact Lean.Kernel.VM.Refinement.appendChunk accept ok (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    hv hw

theorem NatCode.appendChunk (link : TernaryLink p id Selector.append)
    (ok : Loop.detect? c.env c.limit ``List.append 1 = some .append)
    (left : NatCode c p Γ x t (.chunk ty)) (right : NatCode c p Γ y z (.chunk ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.append [u]) a) t) z) (.chunk ty) :=
  .appendAs rfl (ty.stuck c) link ok left right

theorem NatCode.nilTake (link : TernaryLink p id takeList)
    (ok : Loop.detect? c.env c.limit ``List.take 1 = some .take)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.emptyList ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.take [u]) a) t) z) (.emptyList ty) := by
  apply NatCode.call
  intro env ρ limit bindings d s valid
  refine Realizes.typeBinary valid link (index.demand.sound limit bindings d) (src.demand.sound limit bindings d) ?_
  intro v w prev store hv hw
  obtain ⟨n,he,small,hn⟩ | ⟨why,he⟩ := hv
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨vs,hw,us,ret,fields⟩ | ⟨why,hw⟩ := hw
  case inr =>
    change w = .stuck why at hw
    subst w
    exact .inr ⟨_,rfl⟩
  have eq : vs = #[] ∧ us = [] := by
    cases fields with
    | nil => simp_all
  obtain ⟨rfl,rfl⟩ := eq
  change w = packList [] at hw
  subst w
  obtain ⟨_,p,spec,nil,cons,zero,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  have ts := Spine.slice (R := fun (_ : Unit) _ => True) (.inl rfl) spec (ρ.read_closed a)
    (ρ.read_closed z) (ρ.read_closed t) (.nil ret.gives) (by intro _ h; contradiction)
    hn.gives (limit.bound small) nil cons (zero rfl) (fun _ _ _ => rfl)
  simp only [↓reduceIte,List.take_nil,ite_self] at ts
  cases ts with
  | nil h =>
    refine .inl ⟨#[],?_,[],.of_gives h,.nil⟩
    change Selector.take n (packList []) = _
    cases n <;> rfl

theorem NatCode.listTake (link : TernaryLink p id takeList)
    (ok : Loop.detect? c.env c.limit ``List.take 1 = some .take)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.list ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.take [u]) a) t) z) (.list ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (index.demand.sound limit slots d) (src.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  exact take_sound (ty := ty) ok limit (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

-- No cons step or recursive invariant is needed on a known-empty input.
def nilDropCheck (c : Context) : Bool :=
  decide (Derive.run c.env c.limit Loop.zeroCase Loop.drop.start = some Loop.drop.zero) &&
  decide (Derive.run c.env c.limit Loop.drop.nilCase Loop.drop.start = some Loop.drop.nil)

open Soundness (slots_closed run_ok slots holds) in
theorem NatCode.nilDrop (link : GeneralLink p id ``List.drop 3) (ok : nilDropCheck c)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.emptyList ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.drop [u]) a) t) z) (.emptyList ty) := by
  apply NatCode.call
  intro env ρ limit bindings d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (index.ready limit bindings) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (src.ready limit bindings) valid strict ?_
  intro w store valid strict hw
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change ((ScalarType.emptyList ty).rep c).holds (f.run #[.erased,v,w],store) _
  rw [show f.run #[.erased,v,w] = drop v w from ArrayEdit.linked hf rfl]
  obtain ⟨n,he,small,hn⟩ | ⟨why,he⟩ := hv
  case inr =>
    change v = .stuck why at he
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .nat n at he
  subst v
  obtain ⟨vs,hw,us,ret,fields⟩ | ⟨why,hw⟩ := hw
  case inr =>
    change w = .stuck why at hw
    subst w
    cases n <;> simp only [drop,dropList] <;> exact .inr ⟨_,rfl⟩
  have eq : vs = #[] ∧ us = [] := by
    cases fields with
    | nil => simp_all
  obtain ⟨rfl,rfl⟩ := eq
  change w = packList [] at hw
  subst w
  rw [drop,drop_eq,List.drop_nil]
  refine .inl ⟨#[],rfl,[],.of_gives ?_,.nil⟩
  simp only [nilDropCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ca := ρ.read_closed a
  have ct := ρ.read_closed t
  have cz := ρ.read_closed z
  cases n with
  | zero =>
    refine run_ok (ctx := c.model) (ArrayOps.slots_default ca ct ca cz) ?_ ok.1 ret.gives
    intro w hw
    simp [Loop.zeroCase] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,hn.gives,fun _ => rfl⟩
    · exact ⟨.nat 0,⟨0,fun _ _ => rfl⟩,fun _ => rfl⟩
  | succ n =>
    let k := Spec.Term.lit (.natVal n)
    have cl := slots_closed ca ca ct ca cz ca ca k (fun _ _ => rfl)
    refine run_ok (ctx := c.model) cl ?_ ok.2 ⟨0,fun _ _ => rfl⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_,ret.gives,fun _ => rfl⟩
    · exact Spine.succ (ctx := c.model) (σ := slots (ρ.read a) (ρ.read a) (ρ.read t) (ρ.read a) (ρ.read z) (ρ.read a) (ρ.read a) k) (n := n) hn.gives (limit.bound small) rfl w hw

theorem NatCode.listDrop (link : GeneralLink p id ``List.drop 3)
    (ok : Loop.detect? c.env c.limit ``List.drop 1 = some .drop)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.list ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.drop [u]) a) t) z) (.list ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (index.ready limit slots) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (src.ready limit slots) valid strict ?_
  intro w store valid strict hw
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (ListRep (ty.rep c)).holds (f.run #[.erased,v,w],store) _
  rw [show f.run #[.erased,v,w] = drop v w from ArrayEdit.linked hf rfl]
  exact drop_sound (ty := ty) ok limit (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

theorem NatCode.takeChunk (link : TernaryLink p id takeList)
    (ok : Loop.detect? c.env c.limit ``List.take 1 = some .take)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.chunk ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.take [u]) a) t) z) (.chunk ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  refine Realizes.typeBinary valid link (index.demand.sound limit slots d) (src.demand.sound limit slots d) ?_
  intro v w prev store hv hw
  exact Lean.Kernel.VM.Refinement.takeChunk (ty := ty) ok limit (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

theorem NatCode.dropChunk (link : GeneralLink p id ``List.drop 3)
    (ok : Loop.detect? c.env c.limit ``List.drop 1 = some .drop)
    (index : NatCode c p Γ x t .nat) (src : NatCode c p Γ y z (.chunk ty)) :
    NatCode c p Γ (.call id #[.erased,x,y])
      (.app (.app (.app (.const ``List.drop [u]) a) t) z) (.chunk ty) := by
  apply NatCode.call
  intro env ρ limit slots d s valid
  apply Realizes.strictCall link
  refine Arguments.erased c valid .empty ?_
  intro _ valid strict
  refine Arguments.scalar (index.ready limit slots) valid strict ?_
  intro v _ valid strict hv
  refine Arguments.scalar (src.ready limit slots) valid strict ?_
  intro w store valid strict hw
  refine .nil ⟨rfl,strict,valid,?_⟩
  intro f hf
  change (ChunkRep (ty.rep c)).holds (f.run #[.erased,v,w],store) _
  rw [show f.run #[.erased,v,w] = drop v w from ArrayEdit.linked hf rfl]
  exact Lean.Kernel.VM.Refinement.dropChunk (ty := ty) ok limit (ρ.read_closed a) (ρ.read_closed t) (ρ.read_closed z)
    (ScalarType.restate hv store) hw

namespace Append
open Soundness (Closed slots slots_closed fill fill_closed run_ok holds)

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

theorem dispatch {c : Context} {a t z u l r b : Spec.Term}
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

end Append

theorem NatCode.listHAppend {b l r k : Expr} {u₁ u₂ u₃ u₄ : Level}
    (method : Append.checkMethod c ``List.instAppend ``List.append)
    (src : NatCode c p Γ x (.app (.app (.app (.const ``List.append [u]) a) z) t) ty) :
    NatCode c p Γ x
      (.app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend [u₁,u₂,u₃]) l) r) k)
        (.app (.app (.const ``instHAppendOfAppend [u₄]) b) (.app (.const ``List.instAppend [u]) a)))
        z) t) ty := by
  refine .expand ?_ src
  intro ρ v hv
  exact Returns.of_gives (Append.dispatch method (ρ.read_closed a) (ρ.read_closed z) (ρ.read_closed t)
    (ρ.read_closed k) (ρ.read_closed l) (ρ.read_closed r) (ρ.read_closed b) v hv.gives)

end Lean.Kernel.VM.Refinement
