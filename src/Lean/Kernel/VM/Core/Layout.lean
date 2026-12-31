/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement.ListItem
import all Lean.Kernel.VM.Core.Eliminator
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Family
import all Lean.Kernel.VM.Refinement.TreeValue
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListArray
import all Lean.Kernel.VM.Refinement.ArrayValue
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Declaration
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Spec

/-!
The layout enumerates the constructors reachable from a representation.
The VM dispatches boxed values by tag and scalar values by constructor name.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

-- A layout can omit constructors or list them in a different order.
@[specialize] def checkTags (tag : α → Nat) (seen : Array Bool) : List α → Bool
  | [] => true
  | x :: xs =>
    let i := tag x
    if h : i < seen.size then
      !seen[i] && checkTags tag (seen.set i true) xs
    else false

@[inline] def uniqueTags (size : Nat) (tag : α → Nat) (xs : List α) : Bool :=
  checkTags tag (Array.replicate size false) xs

theorem checkTags_ok {tag : α → Nat} {seen : Array Bool} {xs : List α}
    (ok : checkTags tag seen xs) :
    xs.Pairwise (fun a b => tag a ≠ tag b) ∧ ∀ x ∈ xs, seen[tag x]? = some false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [checkTags] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      obtain ⟨unused,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨pairs,fresh⟩ := ih tail
      have ne : ∀ y ∈ xs, tag x ≠ tag y := by
        intro y hy eq
        have hy' := fresh y hy
        rw [← eq, Array.getElem?_set_self] at hy'
        contradiction
      refine ⟨List.pairwise_cons.mpr ⟨ne,pairs⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · simp [Array.getElem?_eq_getElem h]
        simpa using unused
      · simpa only [Array.getElem?_set_ne h (ne y m)] using fresh y m
    · contradiction

theorem uniqueTags_ok {size : Nat} {tag : α → Nat} {xs : List α} (ok : uniqueTags size tag xs) :
    xs.Pairwise (fun a b => tag a ≠ tag b) :=
  (checkTags_ok ok).1

inductive Shape (p : Program) (ind : Name) (names : Array Name) (v : Value) (z : Row)
    (vs : Array Value) : Prop where
  | direct (eq : v = .ctor z.name z.tag vs)
  | nat {n : Nat} (eq : v = .nat n)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)
  | integer {n : Int} (eq : v = .int n)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)
  | array {xs} (eq : v = .array xs)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)
  | str {xs} (eq : v = .str xs)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)
  | bytes {xs} (eq : v = .bytes xs)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)
  | chunk {xs start tail} (eq : v = .chunk xs start tail)
      (view : p.fields? ind v = some (z.name,vs)) (position : names.idxOf? z.name = some z.tag)

theorem Shape.cons {p : Program} {v head tail : Value} {fields : FieldTypes}
    (view : HasFields p) (h : v.consView = .ctor ``List.cons 1 #[head,tail]) :
    Shape p ``List #[``List.nil,``List.cons] v ⟨``List.cons,1,fields⟩ #[head,tail] := by
  cases v <;> try exact .direct h
  refine .chunk rfl ?_ (by simp [List.idxOf?_toArray,List.idxOf?_cons])
  rw [view]
  simp [Lean.Kernel.VM.fields,h]

variable {env : Decls} {e : Expr} {r : Eliminator env e}

def Covers (r : Eliminator env e) (src : ScalarType) (rows : List Row) : Prop :=
  ∀ (p : Program), HasFields p → ∀ v s t, (src.rep (contextAt env p)).holds (v,s) t →
    (∃ (z : Row) (vs : Array Value) (us : List Spec.Term) (w : Spec.Value),
      z ∈ rows ∧ Shape p r.recursor.getMajorInduct r.names v z vs ∧ r.names[z.tag]? = some z.name ∧
      Returns (context env) t [] w ∧ Spec.unpack r.inductiveVal w = some (z.name,us) ∧
      RecordFields (contextAt env p) (z.fields.reps (contextAt env p)) vs.toList us) ∨ ∃ why, v = .stuck why

theorem coversArray {ty : ScalarType} (ind : r.recursor.getMajorInduct = ``Array)
    (names : r.names = #[``Array.mk]) :
    Covers r (.array ty) [⟨``Array.mk,0,.cons (.list ty) .nil⟩] := by
  intro p view v s t h
  rcases h with ⟨xs,eq,_,arr⟩ | why
  · change v = .array xs at eq
    subst v
    obtain ⟨ts,ret,ys,item,eq,rfl,closed,spine⟩ := arr
    cases eq
    refine .inl ⟨⟨``Array.mk,0,.cons (.list ty) .nil⟩,#[listOfArray xs],[item],_,
      List.mem_cons_self,.array rfl (by rw [ind]; exact (FieldRules.ofFields view).array xs)
        (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,rfl,.cons closed ?_ .nil⟩
    exact fun _ => .inl ⟨_,packArray _,spineIndependent ty.independent spine⟩
  · exact .inr why

theorem coversString (ind : r.recursor.getMajorInduct = ``String)
    (names : r.names = #[``String.ofByteArray]) (eta : r.inductiveVal.hasEta)
    (name : r.inductiveVal.name = ``String) :
    Covers r .utf8 [⟨``String.ofByteArray,0,.cons .bytes (.cons .erased .nil)⟩] := by
  intro p view v s t h
  rcases h with ⟨x,eq,sz,head,ret,data⟩ | why
  · change v = .str x at eq
    subst v
    have exposed : ∃ us, Spec.unpack r.inductiveVal head = some (``String.ofByteArray, us) ∧
        RecordFields (contextAt env p)
          ((FieldTypes.cons .bytes (.cons .erased .nil)).reps (contextAt env p))
          [.bytes x.toUTF8,.erased] us := by
      cases data with
      | literal =>
        refine ⟨[.lit (.byteArrayVal x.toUTF8), .proj ``String 1 (.lit (.strVal x))],
          by simp [Spec.unpack,eta,name], ?_⟩
        exact .cons (fun _ _ => rfl) (fun _ => .inl ⟨_,rfl,sz,_,⟨1,rfl⟩,.literal⟩)
          (.cons (fun _ _ => rfl) (fun _ => .inl rfl) .nil)
      | bytes ct cp src buf =>
        exact ⟨_,rfl,.cons ct (fun _ => .inl ⟨_,rfl,sz,_,src,buf⟩)
          (.cons cp (fun _ => .inl rfl) .nil)⟩
    obtain ⟨us,get,items⟩ := exposed
    exact .inl ⟨⟨``String.ofByteArray,0,.cons .bytes (.cons .erased .nil)⟩,
      #[.bytes x.toUTF8,.erased],us,_,List.mem_cons_self,
      .str rfl (by rw [ind]; exact (FieldRules.ofFields view).string x)
        (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,get,items⟩
  · exact .inr why

theorem coversBytes (ind : r.recursor.getMajorInduct = ``ByteArray)
    (names : r.names = #[``ByteArray.mk]) (eta : r.inductiveVal.hasEta)
    (name : r.inductiveVal.name = ``ByteArray) (ok : Bytes.checkByte (context env)) :
    Covers r .bytes [⟨``ByteArray.mk,0,.cons (.array Bytes.byte) .nil⟩] := by
  intro p view v s t h
  rcases h with ⟨b,eq,sz,head,ret,data⟩ | why
  · change v = .bytes b at eq
    subst v
    have size : (unpack b).size ≤ maxItems := by rw [Bytes.unpack_size]; exact sz
    have exposed : ∃ us, Spec.unpack r.inductiveVal head = some (``ByteArray.mk, us) ∧
        RecordFields (contextAt env p)
          ((FieldTypes.cons (.array Bytes.byte) .nil).reps (contextAt env p))
          [.array (unpack b)] us := by
      cases data with
      | literal =>
        have limit : EnoughBytes (contextAt env p) := by change Scalar.maxBits * 8 ≤ 134217728; decide
        refine ⟨[.proj ``ByteArray 0 (.lit (.byteArrayVal b))], by simp [Spec.unpack,eta,name], ?_⟩
        exact .cons (fun _ _ => rfl) (fun _ => .inl ⟨_,rfl,size,Bytes.literalData ok limit ⟨1,rfl⟩⟩) .nil
      | array ct src => exact ⟨_,rfl,.cons ct (fun s => .inl ⟨_,rfl,size,src s⟩) .nil⟩
    obtain ⟨us,get,items⟩ := exposed
    exact .inl ⟨⟨``ByteArray.mk,0,.cons (.array Bytes.byte) .nil⟩,
      #[.array (unpack b)],us,_,List.mem_cons_self,
      .bytes rfl (by rw [ind]; exact (FieldRules.ofFields view).bytes b)
        (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,get,items⟩
  · exact .inr why

theorem coversVector {ty : ScalarType}
    (ind : r.recursor.getMajorInduct = ``Vector) (names : r.names = #[``Vector.mk]) :
    Covers r (.wrap ⟨``Vector,``Vector.mk⟩ (.array ty))
      [⟨``Vector.mk,0,.cons (.array ty) (.cons .erased .nil)⟩] := by
  intro p view v s t h
  rcases h with ⟨u,rest,ret,shape,val⟩ | why
  · obtain ⟨cu,z,rfl,cz⟩ := shape.index rfl
    rcases val with ⟨xs,eq,size,arr⟩ | why
    · change v = .array xs at eq
      subst v
      exact .inl ⟨⟨``Vector.mk,0,.cons (.array ty) (.cons .erased .nil)⟩,
        #[.array xs,.erased],[u,z],_,List.mem_cons_self,.array rfl (by rw [ind,view]; rfl)
          (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
        by rw [names]; rfl,ret,rfl,.cons cu (fun s' =>
          .inl ⟨xs,rfl,size,arrayIndependent ty.independent arr s'⟩)
          (.cons cz (fun _ => .inl rfl) .nil)⟩
    · exact .inr why
  · exact .inr why

theorem coversFin (ind : r.recursor.getMajorInduct = ``Fin)
    (names : r.names = #[``Fin.mk]) :
    Covers r (.wrap Wrapper.fin .nat) [⟨``Fin.mk,0,.cons .nat (.cons .erased .nil)⟩] := by
  intro p view v s t h
  rcases h with ⟨u,rest,ret,shape,val⟩ | why
  · obtain ⟨cu,z,rfl,cz⟩ := shape.index rfl
    rcases val with ⟨a,eq,ok,h⟩ | why
    · change v = .nat a at eq
      subst v
      exact .inl ⟨⟨``Fin.mk,0,.cons .nat (.cons .erased .nil)⟩,#[.nat a,.erased],[u,z],_,
        List.mem_cons_self,.nat rfl (by rw [ind]; exact (FieldRules.ofFields view).fin a)
          (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
        by rw [names]; rfl,ret,rfl,.cons cu (fun _ => .inl ⟨a,rfl,ok,h⟩)
          (.cons cz (fun _ => .inl rfl) .nil)⟩
    · exact .inr why
  · exact .inr why

theorem coversWrapped {l : Wrapper.Layer} {inner : ScalarType}
    (ind : r.recursor.getMajorInduct = l.ind) (names : r.names = #[l.ctor])
    (one : l.single) (ne : l.ind ≠ ``Nat) (nat : Wrapper.natShape inner) :
    Covers r (.wrap l inner) [⟨l.ctor,0,.cons inner .nil⟩] := by
  intro p view v s t h
  rcases h with ⟨u,rest,ret,shape,val⟩ | why
  · obtain ⟨cu,rfl⟩ := shape.single one
    rcases Wrapper.asNat nat val with ⟨a,rfl⟩ | why
    · exact .inl ⟨⟨l.ctor,0,.cons inner .nil⟩,#[.nat a],[u],_,List.mem_cons_self,
        .nat rfl (by
          rw [ind]
          exact (FieldRules.ofFields view).scalar _ _ _ ne (Wrapper.asField one a))
          (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
        by rw [names]; rfl,ret,rfl,.cons cu (ScalarType.restate val) .nil⟩
    · exact .inr why
  · exact .inr why

theorem coversNat (ind : r.recursor.getMajorInduct = ``Nat)
    (names : r.names = #[``Nat.zero,``Nat.succ]) :
    Covers r .nat [⟨``Nat.zero,0,.nil⟩,⟨``Nat.succ,1,.cons .nat .nil⟩] := by
  intro p view v s t h
  rcases h with ⟨_|n,hv,bound,ret⟩ | why
  · exact .inl ⟨⟨``Nat.zero,0,.nil⟩,#[],[],_,List.mem_cons_self,
      .nat hv (by rw [view,ind,show v = .nat 0 from hv]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,rfl,.nil⟩
  · exact .inl ⟨⟨``Nat.succ,1,.cons .nat .nil⟩,#[.nat n],[.lit (.natVal n)],_,
      List.mem_cons_of_mem _ List.mem_cons_self,
      .nat hv (by rw [view,ind,show v = .nat (n+1) from hv]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
      by rw [names]; rfl,ret,rfl,
      .cons (fun _ _ => rfl) (fun _ => .inl ⟨n,rfl,bounded_of_le bound (Nat.le_succ n),1,rfl⟩) .nil⟩
  · exact .inr why

theorem coversInt (ind : r.recursor.getMajorInduct = ``Int)
    (names : r.names = #[``Int.ofNat,``Int.negSucc]) :
    Covers r .int [⟨``Int.ofNat,0,.cons .nat .nil⟩,⟨``Int.negSucc,1,.cons .nat .nil⟩] := by
  intro p view v s t h
  rcases h with ⟨i,eq,bound,a,cl,ret,item⟩ | why
  · change v = .int i at eq
    subst v
    have small : Scalar.bounded (intField i) := bounded_of_le bound (by cases i <;> simp [intField])
    cases i with
    | ofNat n =>
      exact .inl ⟨⟨``Int.ofNat,0,.cons .nat .nil⟩,#[.nat n],[a],_,List.mem_cons_self,
        .integer rfl (by rw [view,ind]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
        by rw [names]; rfl,ret,rfl,.cons cl (fun _ => .inl ⟨n,rfl,small,item⟩) .nil⟩
    | negSucc n =>
      exact .inl ⟨⟨``Int.negSucc,1,.cons .nat .nil⟩,#[.nat n],[a],_,
        List.mem_cons_of_mem _ List.mem_cons_self,
        .integer rfl (by rw [view,ind]; rfl) (by simp [names,List.idxOf?_toArray,List.idxOf?_cons]),
        by rw [names]; rfl,ret,rfl,.cons cl (fun _ => .inl ⟨n,rfl,small,item⟩) .nil⟩
  · exact .inr why

theorem coversList (elem : ScalarType) (names : r.names = #[``List.nil,``List.cons]) :
    Covers r (.list elem) [⟨``List.nil,0,.nil⟩,⟨``List.cons,1,.cons elem (.cons (.list elem) .nil)⟩] := by
  intro p _ v s t rep
  rcases rep with ⟨xs,eq,sp⟩ | why
  · have read := sp s
    cases read with
    | nil hg =>
      exact .inl ⟨⟨``List.nil,0,.nil⟩,#[],[],_,List.mem_cons_self,.direct eq,
        by rw [names]; rfl,.of_gives hg,rfl,.nil⟩
    | @cons x xs _ _ a b hx ca cb hg rest =>
      exact .inl ⟨⟨``List.cons,1,.cons elem (.cons (.list elem) .nil)⟩,#[x,packList xs],[a,b],_,
        List.mem_cons_of_mem _ List.mem_cons_self,.direct eq,by rw [names]; rfl,
        .of_gives hg,rfl,.cons ca (ScalarType.restate hx) (.cons cb (fun _ =>
          .inl ⟨xs,rfl,BRec.restateList (item := .data elem) rest⟩) .nil)⟩
  · exact .inr why

-- The head of a packed list may be a closure. Its domain and result
-- determine the method slot introduced by the cons branch.
theorem coversChunk (elem : MethodResult) (ind : r.recursor.getMajorInduct = ``List)
    (names : r.names = #[``List.nil,``List.cons]) :
    Covers r (BRec.tailType elem) [⟨``List.nil,0,.nil⟩,
      ⟨``List.cons,1,field elem (.cons (BRec.tailType elem) .nil)⟩] := by
  intro p view v s t rep
  let c := contextAt env p
  have ty : (BRec.tailType elem).rep c = ChunkRep (BRec.itemRep c elem) := by cases elem <;> rfl
  have blocked : ∀ s why t, (BRec.itemRep c elem).holds (.stuck why,s) t := by
    intro store why u
    cases elem with
    | data x => exact x.stuck c store why u
    | more args out => exact Widen.methodBlocked why store u
  rw [ty] at rep
  obtain ⟨xs,rest,layout,sp⟩ := Chunk.exposeFor blocked rep
  cases layout with
  | blocked why => exact .inr ⟨why,rfl⟩
  | nil =>
    cases sp s with
    | nil hg =>
      exact .inl ⟨⟨``List.nil,0,.nil⟩,#[],[],_,List.mem_cons_self,.direct rfl,
        by rw [names]; rfl,.of_gives hg,rfl,.nil⟩
  | @cons x xs v tail _ head suffix =>
    cases sp s with
    | @cons _ _ _ _ a b hx ca cb hg rest =>
      let fs := field elem (.cons (BRec.tailType elem) .nil)
      refine .inl ⟨⟨``List.cons,1,fs⟩,#[x,tail],[a,b],_,List.mem_cons_of_mem _ List.mem_cons_self,
        ?_,by rw [names]; rfl,.of_gives hg,rfl,?_⟩
      · rw [ind,names]
        exact .cons view head
      · have row : fs.reps c = [BRec.itemRep c elem,ChunkRep (BRec.itemRep c elem)] := by
          cases elem <;> rfl
        change RecordFields c (fs.reps c) [x,tail] [a,b]
        rw [row]
        exact .cons ca (BRec.restateItem hx)
          (.cons cb (fun _ => .inl ⟨xs,_,suffix,BRec.restateList rest⟩) .nil)

theorem Covers.include {x : ScalarType} {xs ys : List Row} (cover : Covers r x xs)
    (sub : ∀ z ∈ xs, z ∈ ys) : Covers r x ys := by
  intro p view v s t h
  exact (cover p view v s t h).imp_left fun ⟨z,vs,us,w,mem,rest⟩ =>
    ⟨z,vs,us,w,sub z mem,rest⟩

theorem coversRecord {name : Name} {tag : Nat} {fields : FieldTypes}
    (h : r.names[tag]? = some name) :
    Covers r (.record name tag fields) [⟨name,tag,fields⟩] := by
  intro p _ v s t rep
  rcases rep with ⟨vs,eq,us,ret,cells⟩ | why
  · exact .inl ⟨⟨name,tag,fields⟩,vs,us,_,List.mem_cons_self,.direct eq,h,ret,rfl,cells⟩
  · exact .inr why

theorem coversTree {node tip : Name} {fields : FieldTypes}
    (fork : r.names[0]? = some node) (leaf : r.names[1]? = some tip) :
    Covers r (.tree node tip fields)
      [⟨node,0,fields.withChildren (.tree node tip fields)⟩,⟨tip,1,.nil⟩] := by
  intro p view v s t x
  rcases TreeValue.expose x with l | h
  · exact (coversRecord leaf).include (fun _ hz => List.mem_cons_of_mem _ hz) p view v s t l
  · exact (coversRecord fork).include (by simp) p view v s t h

def familyRows (r : Eliminator env e) (ty : ScalarType) (ps : FieldTypes)
    (start : Nat) (rows : FamilyRows) :
    Option {xs : List Row // ∀ {i name row}, rows[i]? = some (name,row) →
      ∃ ts, Family.fields ty ps row = some ts ∧
        Row.mk name (start+i) ts ∈ xs ∧ r.names[start+i]? = some name} :=
  match rows with
  | [] => some ⟨[],by simp⟩
  | (n,cell) :: rest => do
    if ok : r.names[start]? = some n then
      let ⟨ts,atCell⟩ ← evidence (Family.fields ty ps cell)
      let ⟨xs,h⟩ ← familyRows r ty ps (start+1) rest
      return ⟨⟨n,start,ts⟩ :: xs,by
        intro i name row atRow
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at atRow
          obtain ⟨rfl,rfl⟩ := atRow
          exact ⟨ts,atCell,List.mem_cons_self,ok⟩
        | succ j =>
          obtain ⟨fields,f,mem,get⟩ := h (i := j) atRow
          rw [show start+(j+1) = start+1+j by omega]
          exact ⟨_,f,List.mem_cons_of_mem _ mem,get⟩⟩
    else none

def layouts (r : @& Eliminator env e) (src : @& ScalarType) :
    Option {rows // Covers r src rows} :=
  match src with
  | .choice a b => do
    let ⟨xs,l⟩ ← layouts r a
    let ⟨ys,h⟩ ← layouts r b
    return ⟨xs ++ ys,fun p view v s t x =>
      Or.elim x (l.include (fun _ hz => List.mem_append_left _ hz) p view v s t)
        (h.include (fun _ hz => List.mem_append_right _ hz) p view v s t)⟩
  | .record name tag fields =>
    if bound : tag < r.names.size then
      if eq : r.names[tag] = name then
        some ⟨_,coversRecord (by rw [Array.getElem?_eq_getElem bound, eq])⟩
      else none
    else none
  | .tree node tip fields =>
    if h : r.names[0]? = some node ∧ r.names[1]? = some tip then
      some ⟨_,coversTree h.1 h.2⟩
    else none
  | .family rows payload => do
    let ⟨xs,h⟩ ← familyRows r (.family rows payload) payload 0 rows
    return ⟨xs,by
      intro p view v s t rep
      change FamilyValue _ _ _ _ _ at rep
      cases rep with
      | stuck why => exact .inr ⟨why,rfl⟩
      | @ctor tag name row vs us t lookup ret fields =>
        obtain ⟨ts,ok,mem,get⟩ := h lookup
        rw [Nat.zero_add] at mem get
        refine .inl ⟨⟨name,tag,ts⟩,vs.toArray,us,_,mem,.direct rfl,get,ret,rfl,?_⟩
        rw [List.toList_toArray]
        exact (Family.fields_iff s (self := .family rows payload) rfl ok).mp fields⟩
  | .bool =>
    if h : r.names = #[``Bool.false,``Bool.true] then
      some ⟨[⟨``Bool.false,0,.nil⟩,⟨``Bool.true,1,.nil⟩],by
        intro p _ v s t rep
        rcases rep with ⟨_|_,eq,ret⟩ | why
        · exact .inl ⟨⟨``Bool.false,0,.nil⟩,#[],[],_,List.mem_cons_self,
            .direct eq,by rw [h]; rfl,ret,rfl,.nil⟩
        · exact .inl ⟨⟨``Bool.true,1,.nil⟩,#[],[],_,List.mem_cons_of_mem _ List.mem_cons_self,
            .direct eq,by rw [h]; rfl,ret,rfl,.nil⟩
        · exact .inr why⟩
    else none
  | .utf8 =>
    if h : r.recursor.getMajorInduct = ``String ∧ r.names = #[``String.ofByteArray] ∧
        r.inductiveVal.hasEta ∧ r.inductiveVal.name = ``String then
      some ⟨_,coversString h.1 h.2.1 h.2.2.1 h.2.2.2⟩
    else none
  | .bytes =>
    if h : r.recursor.getMajorInduct = ``ByteArray ∧ r.names = #[``ByteArray.mk] ∧
        r.inductiveVal.hasEta ∧ r.inductiveVal.name = ``ByteArray ∧ Bytes.checkByte (context env) then
      some ⟨_,coversBytes h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    else none
  | .array ty =>
    if h : r.recursor.getMajorInduct = ``Array ∧ r.names = #[``Array.mk] then
      some ⟨_,coversArray h.1 h.2⟩
    else none
  | .wrap ⟨``Vector,``Vector.mk⟩ (.array ty) =>
    if h : r.recursor.getMajorInduct = ``Vector ∧ r.names = #[``Vector.mk] then
      some ⟨_,coversVector h.1 h.2⟩
    else none
  | .wrap layer inner =>
    if h : layer = Wrapper.fin ∧ inner = .nat ∧ r.recursor.getMajorInduct = ``Fin ∧
        r.names = #[``Fin.mk] then
      some ⟨[⟨``Fin.mk,0,.cons .nat (.cons .erased .nil)⟩],by
        rw [h.1,h.2.1]; exact coversFin h.2.2.1 h.2.2.2⟩
    else if h : r.recursor.getMajorInduct = layer.ind ∧ r.names = #[layer.ctor] ∧
        layer.single ∧ layer.ind ≠ ``Nat ∧ Wrapper.natShape inner then
      some ⟨_,coversWrapped h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    else none
  | .chunk elem =>
    if h : r.recursor.getMajorInduct = ``List ∧ r.names = #[``List.nil,``List.cons] then
      some ⟨_,coversChunk (.data elem) h.1 h.2⟩
    else none
  | .methods args out =>
    if h : r.recursor.getMajorInduct = ``List ∧ r.names = #[``List.nil,``List.cons] then
      some ⟨_,coversChunk (.more args out) h.1 h.2⟩
    else none
  | .list elem =>
    if h : r.names = #[``List.nil,``List.cons] then some ⟨_,coversList elem h⟩ else none
  | .int =>
    if h : r.recursor.getMajorInduct = ``Int ∧ r.names = #[``Int.ofNat,``Int.negSucc] then
      some ⟨_,coversInt h.1 h.2⟩
    else none
  | .nat =>
    if h : r.recursor.getMajorInduct = ``Nat ∧ r.names = #[``Nat.zero,``Nat.succ] then
      some ⟨_,coversNat h.1 h.2⟩
    else none
  | _ => none

end Lean.Kernel.VM.Core
