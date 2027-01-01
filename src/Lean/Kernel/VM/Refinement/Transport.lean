/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.TransportRule
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Fuel
import all Lean.Kernel.VM.Refinement.Call
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Constructor
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.TransportBytes
import all Lean.Kernel.VM.Refinement.Family
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Refinement.Carrier
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.StrictCall
import all Lean.Kernel.VM.Refinement.General
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.Curry
import all Lean.Kernel.VM.Refinement.Maker
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Compare
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Spec

/-! Validate the endpoint check performed by Eq.rec before using its minor premise. -/

namespace Lean.Kernel.VM.Refinement.Transport
open Lean
variable {c : Context} {t u : Spec.Term}

inductive Flat : Value → Spec.Value → Prop where
  | num (n : Nat) : Flat (.nat n) (.nat n)
  | text (s : String) : Flat (.str s) (.str s)
  | ctor (n : Name) (i : Nat) : Flat (.ctor n i #[]) (.ctor n [])

def Supported : ScalarType → Bool
  | .nat | .string | .bool | .enum _ | .record _ _ .nil => true
  | _ => false

theorem flat {s : Store} {ty : ScalarType} {v : Value} (h : Supported ty)
    (rep : (ty.rep c).holds (v,s) t) :
    (∃ head, Flat v head ∧ Returns c t [] head) ∨ ∃ r, v = .stuck r := by
  cases ty <;> try contradiction
  case nat =>
    rcases rep with ⟨n,eq,_,ret⟩ | stuck
    · change v = .nat n at eq
      exact .inl ⟨_,eq.symm ▸ .num n,ret⟩
    · exact .inr stuck
  case string =>
    rcases rep with ⟨x,eq,_,ret⟩ | stuck
    · change v = .str x at eq
      exact .inl ⟨_,eq.symm ▸ .text x,ret⟩
    · exact .inr stuck
  case bool =>
    rcases rep with ⟨b,eq,ret⟩ | stuck
    · change v = .bool b at eq
      subst v
      cases b <;> exact .inl ⟨_,.ctor _ _,ret⟩
    · exact .inr stuck
  case record n tag fields =>
    cases fields <;> try contradiction
    rcases rep with ⟨⟨vs⟩,eq,ts,ret,cells⟩ | stuck
    · change RecordFields c [] vs ts at cells
      cases cells
      change v = .ctor n tag #[] at eq
      exact .inl ⟨_,eq.symm ▸ .ctor n tag,ret⟩
    · exact .inr stuck
  case enum =>
    rcases rep with ⟨n,info,eq,_,_,ret⟩ | stuck
    · change v = .ctor n info.cidx #[] at eq
      exact .inl ⟨_,eq.symm ▸ .ctor n info.cidx,ret⟩
    · exact .inr stuck

-- Compare the payload only if Spec.sameData skips the proof field.
def comparable (c : Context) : Nat → ScalarType → Bool
  | 0, _ => false
  | k+1, .wrap layer inner =>
    ((layer.indexed && Spec.dataFields c.env layer.ctor 2 == 1) ||
      (layer.single && Spec.dataFields c.env layer.ctor 1 == 1)) && comparable c k inner
  | _+1, ty => Supported ty

theorem matchingFields {layer : Wrapper.Layer} {a b : Spec.Term} {as bs : List Spec.Term}
    (shape : (layer.indexed && Spec.dataFields c.env layer.ctor 2 == 1) ||
      (layer.single && Spec.dataFields c.env layer.ctor 1 == 1))
    (left : Wrapper.Fields layer a as) (right : Wrapper.Fields layer b bs) :
    Spec.compareHead c.env (.ctor layer.ctor (a::as)) (.ctor layer.ctor (b::bs)) =
      some ([a],[b]) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at shape
  rcases shape with ⟨eq,ok⟩ | ⟨one,ok⟩
  · obtain ⟨_,_,rfl,_⟩ := left.index eq
    obtain ⟨_,_,rfl,_⟩ := right.index eq
    simp [Spec.compareHead,ok]
  · simp [Spec.compareHead,(left.single one).2,(right.single one).2,ok]

def numeric : ScalarType → Bool
  | .wrap _ x => numeric x
  | .nat => true
  | _ => false

-- A sum of records can be compared if matching constructor names determine
-- the same field representation on both sides.
def excludes (n : Name) : ScalarType → Bool
  | .record m _ _ => n != m
  | .choice a b => excludes n a && excludes n b
  | _ => false

def distinct (b : ScalarType) : ScalarType → Bool
  | .record n _ _ => excludes n b
  | .choice a a' => distinct b a && distinct b a'
  | _ => false


def kind : ScalarType → Bool
  | .record .. | .family .. | .chunk .. => true
  | _ => false

def layer : ScalarType → Name → Option FieldTypes
  | .record _ _ fs, _ => some fs
  | .chunk _, ``List.nil => some .nil
  | .chunk t, ``List.cons => some (.cons t (.cons (.chunk t) .nil))
  | .family rows ps, n => do
    let (_,row) ← rows.find? (·.1 == n)
    Family.fields (.family rows ps) ps row
  | _, _ => none

def counts (c : Context) (vm : Decls) (n : Name) (k : Nat) :=
  Spec.dataFields vm n k == Spec.dataFields c.env n k &&
    decide (Spec.dataFields c.env n k ≤ k)

def coveredRows (c : Context) (vm : Decls) (rows : FamilyRows) (ps : FieldTypes) :=
  rows.all fun pair =>
    decide (rows.find? (·.1 == pair.1) = some pair) &&
    counts c vm pair.1 pair.2.length &&
    pair.2.all (fun o => o.all (fun i => (ps.get? i).isSome))

-- The VM and the specification may use different environments. Require
-- both to compare the same prefix before skipping trailing proofs.
mutual
def aggregate (c : Context) (vm : Decls) : ScalarType → Bool
  | .int => Spec.dataFields c.env ``Int.ofNat 1 == 1 && Spec.dataFields c.env ``Int.negSucc 1 == 1
  | .record name _ fs =>
    let k := Cases.count fs
    let n := Spec.dataFields c.env name k
    Spec.dataFields vm name k == n && dataPrefix c vm fs n
  | .bytes | .utf8 => ByteData.check c
  | .chunk elem => counts c vm ``List.nil 0 && counts c vm ``List.cons 2 && aggregate c vm elem
  | .quot elem => Spec.dataFields vm ``Quot.mk 1 == 1 && aggregate c vm elem
  | .family rows ps => coveredRows c vm rows ps && dataPrefix c vm ps (Cases.count ps)
  | ty@(.wrap ..) => numeric ty && comparable c 5 ty
  | .choice a b => aggregate c vm a && aggregate c vm b && distinct b a
  | ty => Supported ty
def dataPrefix (c : Context) (vm : Decls) : FieldTypes → Nat → Bool
  | _, 0 => true
  | .cons ty fs, k+1 => aggregate c vm ty && dataPrefix c vm fs k
  | _, _ => false
end

def aggregates (c : Context) (vm : Decls) : FieldTypes → Bool
  | .nil => true
  | .cons ty fs => aggregate c vm ty && aggregates c vm fs
  | _ => false


theorem dataField {vm : Decls} {ps : FieldTypes} {i : Nat} {ty : ScalarType}
    (ok : dataPrefix c vm ps (Cases.count ps)) (get : ps.get? i = some ty) :
    aggregate c vm ty := by
  induction i generalizing ps with
  | zero =>
    cases ps <;> try contradiction
    cases get
    exact (Bool.and_eq_true_iff.mp ok).1
  | succ i ih =>
    cases ps <;> try contradiction
    exact ih (Bool.and_eq_true_iff.mp ok).2 get

theorem prefixOf {vm : Decls} {ps : FieldTypes} {i : Nat}
    (ok : dataPrefix c vm ps (Cases.count ps)) (le : i ≤ Cases.count ps) : dataPrefix c vm ps i := by
  induction i generalizing ps with
  | zero => cases ps <;> rfl
  | succ i ih =>
    cases ps with
    | nil => simp [Cases.count] at le
    | cons t ts =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨a,ih b (Nat.le_of_succ_le_succ le)⟩
    | _ => contradiction

theorem unfoldRow {vm : Decls} {rows : FamilyRows} {ps : FieldTypes}
    (ok : aggregate c vm (.family rows ps)) (row : List (Option Nat))
    (valid : row.all fun o => o.all fun i => (ps.get? i).isSome) :
    ∃ fs, Family.fields (.family rows ps) ps row = some fs ∧
      Cases.count fs = row.length ∧ dataPrefix c vm fs (Cases.count fs) := by
  induction row with
  | nil => exact ⟨.nil,rfl,rfl,rfl⟩
  | cons key row ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    obtain ⟨ts,tail,len,data⟩ := ih valid.2
    cases key with
    | none =>
      refine ⟨.cons (.family rows ps) ts,by simp [Family.fields,tail],congrArg Nat.succ len,?_⟩
      exact Bool.and_eq_true_iff.mpr ⟨ok,data⟩
    | some i =>
      obtain ⟨ty,get⟩ := Option.isSome_iff_exists.mp (show (ps.get? i).isSome from valid.1)
      refine ⟨.cons ty ts,by simp [Family.fields,tail,Family.prepend_get ts get],
        congrArg Nat.succ len,?_⟩
      exact Bool.and_eq_true_iff.mpr ⟨dataField (Bool.and_eq_true_iff.mp ok).2 get,data⟩

def View (c : Context) (vm : Decls) (ty : ScalarType) (v : Value) (t : Spec.Term) :=
  ∃ n fs i a xs, layer ty n = some fs ∧
    Spec.dataFields vm n (Cases.count fs) = Spec.dataFields c.env n (Cases.count fs) ∧
    dataPrefix c vm fs (Spec.dataFields c.env n (Cases.count fs)) ∧ v.consView = .ctor n i a ∧
    Returns c t [] (.ctor n xs) ∧ RecordFields c (fs.reps c) a.toList xs

theorem shiftCells {ty : ScalarType} {s : Store} {xs : List Value} {r : Option Value}
    (cells : ArrayOps.Spine c.model (fun x u => (ty.rep c).holds (x,s) u) xs r t) (u : Store) :
    ArrayOps.Spine c.model (fun x a => (ty.rep c).holds (x,u) a) xs r t := by
  induction cells with
  | more hx red => exact .more (ScalarType.restate hx u) red
  | nil hn => exact .nil hn
  | cons hx hc ht h _ ih => exact .cons (ScalarType.restate hx u) hc ht h ih

theorem extract {vm : Decls} {ty : ScalarType} {s : Store} {v : Value}
    (k : kind ty) (ok : aggregate c vm ty) (rep : (ty.rep c).holds (v,s) t)
    (live : ¬ ∃ why, v = .stuck why) : View c vm ty v t := by
  cases ty <;> try contradiction
  case record n i fs =>
    simp only [aggregate,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨a,eq,xs,ret,cells⟩ := rep.resolve_right live
    change v = .ctor n i a at eq
    exact ⟨n,fs,i,a,xs,rfl,ok.1,ok.2,by rw [eq]; rfl,ret,cells⟩
  case family rows ps =>
    change FamilyValue c rows _ v t at rep
    cases rep with
    | stuck why => exact False.elim (live ⟨_,rfl⟩)
    | @ctor i n row vs xs _ name ret items =>
      have valid := (Bool.and_eq_true_iff.mp ok).1
      obtain ⟨bound,index⟩ := List.getElem?_eq_some_iff.mp name
      have mem : (n,row) ∈ rows := index ▸ List.getElem_mem bound
      simp only [coveredRows,List.all_eq_true,Bool.and_eq_true,counts,beq_iff_eq,decide_eq_true_eq] at valid
      obtain ⟨⟨found,eq,le⟩,tags⟩ := valid (n,row) mem
      obtain ⟨fs,fields,len,data⟩ := unfoldRow ok row (List.all_eq_true.mpr tags)
      refine ⟨n,fs,i,vs.toArray,xs,?_,by rw [len]; exact eq,prefixOf data (by rw [len]; exact le),rfl,ret,?_⟩
      · simp [layer,found,fields]
      · rw [List.toList_toArray]
        exact (Family.fields_iff s (self := .family rows ps) rfl fields).mp items
  case chunk elem =>
    obtain ⟨xs,r,layout,cells⟩ := rep.resolve_right live
    have read := cells s
    change Chunk.Layout v xs r at layout
    have ok' := ok
    simp only [aggregate,Bool.and_eq_true,counts,beq_iff_eq,decide_eq_true_eq] at ok'
    cases layout with
    | nil =>
      cases read with
      | nil h => exact ⟨``List.nil,.nil,0,#[],[],rfl,rfl,rfl,rfl,.of_gives h,.nil⟩
    | blocked why => exact False.elim (live ⟨_,rfl⟩)
    | @cons x xs v tail r head suffix =>
      cases read with
      | @cons _ _ _ _ a b hx ca cb h rest =>
        refine ⟨``List.cons,.cons elem (.cons (.chunk elem) .nil),1,#[x,tail],[a,b],rfl,
          ok'.1.2.1,prefixOf ?_ ok'.1.2.2,head,.of_gives h,?_⟩
        · exact Bool.and_eq_true_iff.mpr ⟨ok'.2,Bool.and_eq_true_iff.mpr ⟨ok,rfl⟩⟩
        · exact .cons ca (ScalarType.restate hx)
            (.cons cb (fun _ => .inl ⟨_,_,suffix,shiftCells rest⟩) .nil)

def takeData : FieldTypes → Nat → FieldTypes
  | .cons ty ts, k+1 => .cons ty (takeData ts k)
  | _, _ => .nil

theorem prefixFields {env : Decls} {fs : FieldTypes}
    {vs ts} {n : Nat} (ok : dataPrefix c env fs n) (data : RecordFields c (fs.reps c) vs ts) :
    n ≤ vs.length ∧ aggregates c env (takeData fs n) ∧
    RecordFields c ((takeData fs n).reps c) (vs.take n) (ts.take n) := by
  induction n generalizing fs vs ts with
  | zero =>
    cases fs <;> exact ⟨Nat.zero_le _,rfl,.nil⟩
  | succ k ih =>
    cases fs with
    | cons ty fs =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases data with
      | cons cl h rest =>
        obtain ⟨le,fields,repr⟩ := ih tail rest
        exact ⟨Nat.succ_le_succ le, Bool.and_eq_true_iff.mpr ⟨head,fields⟩, .cons cl h repr⟩
    | _ => contradiction

theorem aggregates_concat {env : Decls} {fs gs : FieldTypes}
    (a : aggregates c env fs) (b : aggregates c env gs) :
    aggregates c env (fs.concat gs) := by
  induction fs using FieldTypes.rec (motive_1 := fun _ => True) (motive_3 := fun _ => True) <;>
    simp_all [aggregates,FieldTypes.concat]

theorem fieldCount {vs ts fs} (data : RecordFields c (FieldTypes.reps c fs) vs ts) :
    ts.length = Cases.count fs := by
  rw [← data.count]
  generalize fs.reps c = ps at data
  induction data <;> simp_all

theorem flatNext {env : Decls} {v w : Value} {x y : Spec.Value}
    {rest : Pending} {fuel : Nat} (left : Flat v x) (right : Flat w y)
    (same : sameData env fuel ((v,w)::rest)) :
    Spec.compareHead c.env x y = some ([],[]) ∧ ∃ k < fuel, sameData env k rest := by
  rw [sameData.eq_def] at same
  cases left <;> cases right <;>
    simp only [Value.consView, compareHead] at same <;> try contradiction
  case num.num | text.text =>
    rename_i x y
    by_cases h : x = y
    · simp [h] at same
      exact ⟨by simp [h,Spec.compareHead],_,by omega,same.2⟩
    · simp [h] at same
  · rename_i x _ y _
    by_cases h : x = y
    · simp [h,guard,Spec.dataFields] at same
      have empty : pushPairs #[] #[] 0 rest = rest := by
        simpa using Carrier.push (xs := #[]) (ys := #[]) rfl rest
      rw [empty] at same
      exact ⟨by simp [h,Spec.compareHead],fuel-1,by omega,same.2⟩
    · simp [h,guard] at same
      contradiction

theorem active {env : Decls} {v w : Value} {rest : Pending} {fuel : Nat}
    (same : sameData env fuel ((v,w)::rest)) :
    (¬ ∃ r, v = .stuck r) ∧ (¬ ∃ r, w = .stuck r) := by
  rw [sameData.eq_def] at same
  constructor
  · rintro ⟨_,rfl⟩
    contradiction
  · rintro ⟨_,rfl⟩
    dsimp only at same
    generalize v.consView = y at same
    cases y <;> contradiction

theorem excluded {n : Name} {s : Store} {v : Value} {ty : ScalarType}
    (diff : excludes n ty) (rep : (ty.rep c).holds (v,s) t) (live : ¬ ∃ r, v = .stuck r) :
    ∃ m i xs, n ≠ m ∧ v = .ctor m i xs := by
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | choice a b left right =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp diff
    exact Or.elim rep (left hl) (right hr)
  | record m i fs _ =>
    obtain ⟨xs,eq,_⟩ := rep.resolve_right live
    exact ⟨m,i,xs,by simpa [excludes] using diff,eq⟩
  | _ => first | trivial | contradiction

theorem separated {a b : ScalarType} {s : Store} {v w : Value}
    (diff : distinct b a) (l : (a.rep c).holds (v,s) t) (r : (b.rep c).holds (w,s) u)
    (lv : ¬ ∃ why, v = .stuck why) (rw : ¬ ∃ why, w = .stuck why) :
    ∃ n m i j xs ys, n ≠ m ∧ v = .ctor n i xs ∧ w = .ctor m j ys := by
  induction a using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | choice a a' left right =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp diff
    exact Or.elim l (left hl) (right hr)
  | record n i fs _ =>
    obtain ⟨xs,eq,_⟩ := l.resolve_right lv
    obtain ⟨m,j,ys,ne,rv⟩ := excluded (n := n) diff r rw
    exact ⟨n,m,i,j,xs,ys,ne,eq,rv⟩
  | _ => first | trivial | contradiction

def concrete : ScalarType → Bool
  | .choice .. => false
  | _ => true

theorem selectShape {env : Decls} {ty : ScalarType} {s : Store} {v w : Value}
    {rest : Pending} {fuel : Nat} (support : aggregate c env ty)
    (left : (ty.rep c).holds (v,s) t) (right : (ty.rep c).holds (w,s) u)
    (same : sameData env fuel ((v,w)::rest)) :
    ∃ z : ScalarType, concrete z ∧ aggregate c env z ∧
      (z.rep c).holds (v,s) t ∧ (z.rep c).holds (w,s) u := by
  obtain ⟨lv,rw⟩ := active same
  induction ty using ScalarType.rec (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | choice a b ih₁ ih₂ =>
    obtain ⟨ok,diff⟩ := Bool.and_eq_true_iff.mp support
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rcases left with l|l <;> rcases right with r|r
    · exact ih₁ ha l r
    · obtain ⟨_,_,_,_,_,_,ne,rfl,rfl⟩ := separated diff l r lv rw
      rw [sameData.eq_def] at same
      simp [Value.consView,compareHead,ne,guard] at same
      contradiction
    · obtain ⟨_,_,_,_,_,_,ne,rfl,rfl⟩ := separated diff r l rw lv
      rw [sameData.eq_def] at same
      simp [Value.consView,compareHead,Ne.symm ne,guard] at same
      contradiction
    · exact ih₂ hb l r
  | _ => first | trivial | exact ⟨_,rfl,support,left,right⟩

-- The VM charges five comparisons for a scalar. Spend one for the
-- natural number and one for each wrapper, then continue with the other fields.
theorem scalarSteps {env : Decls} {ty : ScalarType} {depth fuel : Nat}
    {v w : Value} {s : Store} {rest : Pending} (number : numeric ty)
    (support : comparable c depth ty)
    (left : (ty.rep c).holds (v,s) t) (right : (ty.rep c).holds (w,s) u)
    (same : sameData env fuel ((v,w)::rest)) :
    ∃ steps, 0 < steps ∧ steps ≤ depth ∧ 5 ≤ fuel ∧ sameData env (fuel - 5) rest ∧
      ∀ k ts us, Carrier.Matches c k ts us → Carrier.Matches c (k + steps) (t::ts) (u::us) := by
  obtain ⟨hl,hr⟩ := active same
  induction depth generalizing ty t u with
  | zero => contradiction
  | succ depth ih =>
    cases ty <;> try contradiction
    case nat =>
      obtain ⟨x,lv,_,lt⟩ := left.resolve_right hl
      obtain ⟨y,rv,_,rt⟩ := right.resolve_right hr
      change v = .nat x at lv
      change w = .nat y at rv
      subst v w
      rw [sameData.eq_def] at same
      by_cases eq : x = y
      · subst y
        simp [Value.consView,compareHead] at same
        refine ⟨1,by omega,by omega,by omega,same.2,?_⟩
        intro k ts us tail
        exact Carrier.next lt rt (as := []) (bs := []) (by simp [Spec.compareHead]) tail
      · simp [Value.consView,compareHead,eq] at same
    case wrap layer inner =>
      obtain ⟨shape,innerOk⟩ := Bool.and_eq_true_iff.mp support
      change (Wrapper.Wrapped layer (inner.rep c)).holds (v,s) t at left
      change (Wrapper.Wrapped layer (inner.rep c)).holds (w,s) u at right
      obtain ⟨a,_,lt,fs,l⟩ := left.resolve_right hl
      obtain ⟨b,_,rt,gs,r⟩ := right.resolve_right hr
      obtain ⟨steps,_,le,charge,rem,next⟩ := ih (ty := inner) number innerOk l r
      refine ⟨steps+1,by omega,by omega,charge,rem,?_⟩
      intro k ts us tail
      exact Carrier.next lt rt (matchingFields shape fs gs) (next k ts us tail)

-- The VM charges two comparisons for an Int, one for its constructor and
-- one for the natural number stored in that constructor.
theorem intSteps {env : Decls} {v w : Value} {s : Store}
    {fuel : Nat} {rest : Pending} (shape : aggregate c env .int)
    (left : (IntRep c).holds (v,s) t) (right : (IntRep c).holds (w,s) u)
    (same : sameData env fuel ((v,w)::rest)) :
    2 ≤ fuel ∧ sameData env (fuel - 2) rest ∧
      ∀ k ts us, Carrier.Matches c k ts us → Carrier.Matches c (k+2) (t::ts) (u::us) := by
  obtain ⟨hl,hr⟩ := active same
  obtain ⟨l,vl,_,a,_,lt,la⟩ := left.resolve_right hl
  obtain ⟨r,vr,_,b,_,rt,rb⟩ := right.resolve_right hr
  change v = .int l at vl
  change w = .int r at vr
  subst v w
  rw [sameData.eq_def] at same
  by_cases eq : l = r
  · subst r
    simp [Value.consView,compareHead] at same
    refine ⟨same.1,same.2,?_⟩
    intro k ts us tail
    have count : Spec.dataFields c.env (intCtor l) 1 = 1 := by
      simp only [aggregate,Bool.and_eq_true,beq_iff_eq] at shape
      cases l
      · exact shape.1
      · exact shape.2
    refine Carrier.next (as := [a]) (bs := [b]) lt rt ?_ ?_
    · simp [Spec.compareHead,count]
    · exact Carrier.next la rb (as := []) (bs := []) (by simp [Spec.compareHead]) tail
  · simp [Value.consView,compareHead,eq] at same

set_option maxHeartbeats 800000 in
theorem recordData {env : Decls} {fs : FieldTypes} {bound fuel : Nat}
    {xs ys ts us} (s : Store) (le : fuel ≤ bound) (support : aggregates c env fs)
    (left : RecordFields c (fs.reps c) xs ts) (right : RecordFields c (fs.reps c) ys us)
    (same : sameData env fuel (xs.zip ys)) : Carrier.Matches c bound ts us := by
  induction bound using Nat.caseStrongRecOn generalizing fs fuel xs ys ts us with
  | zero =>
    cases fs with
    | nil => cases left; cases right; exact ⟨0,fun _ _ => rfl⟩
    | cons ty fs =>
      cases left
      cases right
      rw [List.zip_cons_cons,sameData.eq_def] at same
      split at same <;> try contradiction
      split at same <;> try contradiction
      split at same <;> try contradiction
      omega
    | _ => contradiction
  | ind bound ih =>
    cases fs with
    | nil => cases left; cases right; exact ⟨0,fun _ _ => rfl⟩
    | cons ty fs =>
      obtain ⟨shape,tail⟩ := Bool.and_eq_true_iff.mp support
      cases left with
      | @cons _ x xs t ts _ _ l ls =>
        cases right with
        | @cons _ y ys u us _ _ r rs =>
          rw [List.zip_cons_cons] at same
          obtain ⟨hl,hr⟩ := active same
          obtain ⟨ty,concrete,shape,left,right⟩ := selectShape shape (l s) (r s) same
          by_cases basic : Supported ty
          · obtain ⟨_,lv,lt⟩ := (flat basic left).resolve_right hl
            obtain ⟨_,rv,rt⟩ := (flat basic right).resolve_right hr
            obtain ⟨heads,k,small,rest⟩ := flatNext (c := c) lv rv same
            exact Carrier.next lt rt heads (ih bound (by omega) (by omega) tail ls rs rest)
          by_cases structured : kind ty
          · obtain ⟨name,fields,i,a,as,slot,lv,data,va,lt,la⟩ := extract structured shape left hl
            obtain ⟨m,gs,j,b,bs,other,_,_,vb,rt,rb⟩ := extract structured shape right hr
            rw [sameData.eq_def] at same
            simp only [va,vb] at same
            by_cases eq : name = m
            case neg => simp [compareHead,eq,guard] at same; contradiction
            subst m
            rw [slot] at other
            cases other
            have len : a.size = Cases.count fields := by simpa using la.count
            have sz : a.size = b.size := by rw [len]; simpa using rb.count.symm
            let n := Spec.dataFields c.env name (Cases.count fields)
            have vmCount : Spec.dataFields env name a.size = n := by rwa [len]
            obtain ⟨le,prefixOk,al⟩ := prefixFields data la
            have bl := (prefixFields data rb).2.2
            have small : n ≤ a.size := by simpa using le
            simp [compareHead,sz.symm,guard,vmCount,Carrier.pushPrefix sz small] at same
            have head : Spec.compareHead c.env (.ctor name as) (.ctor name bs) =
                some (as.take n,bs.take n) := by
              simp [Spec.compareHead,fieldCount la,fieldCount rb,n]
            refine Carrier.next lt rt head ?_
            apply ih bound (by omega) (fuel := fuel-1) (by omega) (aggregates_concat prefixOk tail)
            · rw [FieldTypes.reps_concat]; exact al.append ls
            · rw [FieldTypes.reps_concat]; exact bl.append rs
            · rw [List.zip_append (by simp [sz])]
              exact same.2
          cases ty <;> try contradiction
          case utf8 =>
            obtain ⟨a,ha,_,v,lt,bufA⟩ := left.resolve_right hl
            obtain ⟨b,hb,_,w,rt,bufB⟩ := right.resolve_right hr
            change x = .str a at ha
            change y = .str b at hb
            subst x y
            rw [sameData.eq_def] at same
            by_cases eq : a = b
            case neg => simp [Value.consView,compareHead,eq] at same
            subst b
            simp [Value.consView,compareHead] at same
            let cost := 5*a.utf8ByteSize+4
            have rest := ih (bound+1-cost) (by unfold cost; omega) (by unfold cost; omega)
              tail ls rs same.2
            have done : Carrier.Matches c (bound+1-cost+cost) (t::ts) (u::us) :=
              ByteData.strings shape s lt rt bufA bufB rest
            rwa [Nat.sub_add_cancel (by unfold cost; omega : cost ≤ bound+1)] at done
          case bytes =>
            obtain ⟨a,ha,_,v,lt,bufA⟩ := left.resolve_right hl
            obtain ⟨b,hb,_,w,rt,bufB⟩ := right.resolve_right hr
            change x = .bytes a at ha
            change y = .bytes b at hb
            subst x y
            rw [sameData.eq_def] at same
            by_cases eq : a = b
            case neg => simp [Value.consView,compareHead,eq] at same
            subst b
            simp [Value.consView,compareHead] at same
            let cost := 5*a.size+3
            have rest := ih (bound+1-cost) (by unfold cost; omega) (by unfold cost; omega)
              tail ls rs same.2
            have done : Carrier.Matches c (bound+1-cost+cost) (t::ts) (u::us) :=
              ByteData.buffers shape s lt rt bufA bufB rest
            rwa [Nat.sub_add_cancel (by unfold cost; omega : cost ≤ bound+1)] at done
          case int =>
            obtain ⟨charge,rem,next⟩ := intSteps shape left right same
            have rest := ih (bound-1) (by omega) (by omega) tail ls rs rem
            simpa only [show bound-1+2 = bound+1 by omega] using next _ _ _ rest
          case quot elem =>
            obtain ⟨count1,elemOk⟩ := Bool.and_eq_true_iff.mp shape
            have vmOne : Spec.dataFields env ``Quot.mk 1 = 1 := beq_iff_eq.mp count1
            obtain ⟨vx,hx,tx,lt,clx,repX⟩ := left.resolve_right hl
            obtain ⟨vy,hy,ty',rt,cly,repY⟩ := right.resolve_right hr
            change x = .ctor ``Quot.mk 0 #[vx] at hx
            change y = .ctor ``Quot.mk 0 #[vy] at hy
            subst x y
            rw [sameData.eq_def] at same
            have push1 : pushPairs #[vx] #[vy] 1 (List.zip xs ys) = (vx,vy) :: List.zip xs ys :=
              Carrier.pushPrefix (xs := #[vx]) (ys := #[vy]) rfl (Nat.le_refl 1) (List.zip xs ys)
            simp [Value.consView,compareHead,guard,vmOne,push1] at same
            exact Carrier.next lt rt (as := [tx]) (bs := [ty']) rfl
              (ih bound (by omega) (fuel := fuel-1) (by omega) (fs := .cons elem fs)
                (Bool.and_eq_true_iff.mpr ⟨elemOk,tail⟩) (.cons clx repX ls) (.cons cly repY rs) same.2)
          case wrap layer inner =>
            obtain ⟨number,small⟩ := Bool.and_eq_true_iff.mp shape
            obtain ⟨steps,pos,sz,charge,rem,next⟩ :=
              scalarSteps (depth := 5) number small left right same
            have rest := ih (bound+1-steps) (by omega) (by omega) tail ls rs rem
            simpa only [Nat.sub_add_cancel (by omega : steps ≤ bound + 1)] using next _ _ _ rest
    | _ => contradiction

def CanCompare (c : Context) (vm : Decls) (ty : ScalarType) : Bool :=
  ty == .carrier || comparable c 8 ty || aggregate c vm ty

theorem comparedData {env : Decls} {v w : Value} {s₁ s₂ : Store}
    {ty : ScalarType} {depth : Nat} (support : comparable c depth ty)
    (left : (ty.rep c).holds (v,s₁) t) (right : (ty.rep c).holds (w,s₂) u)
    (same : sameData env Spec.maxDataChecks [(v,w)]) :
    ∃ i, ∀ m ≥ i, ∀ k ≥ depth, Spec.sameData c.env (Spec.eval c.env c.limit m) k [t] [u] := by
  obtain ⟨hl,hr⟩ := active same
  induction depth generalizing ty t u with
  | zero => contradiction
  | succ depth ih =>
    by_cases flatTy : Supported ty
    · obtain ⟨_,lv,lt⟩ := (flat flatTy left).resolve_right hl
      obtain ⟨_,rv,rt⟩ := (flat flatTy right).resolve_right hr
      obtain ⟨i,hi⟩ := lt.eventually
      obtain ⟨j,hj⟩ := rt.eventually
      refine ⟨max i j,fun m big k cmp => ?_⟩
      cases k with
      | zero => omega
      | succ k =>
        rw [Spec.sameData,hi m (by omega),hj m (by omega)]
        simp [(flatNext (c := c) lv rv same).1,Spec.sameData]
    cases ty <;> try contradiction
    case wrap layer inner =>
      obtain ⟨shape,innerOk⟩ := Bool.and_eq_true_iff.mp support
      change (Wrapper.Wrapped layer (inner.rep c)).holds (v,s₁) t at left
      change (Wrapper.Wrapped layer (inner.rep c)).holds (w,s₂) u at right
      obtain ⟨a,_,lt,fs,l⟩ := left.resolve_right hl
      obtain ⟨b,_,rt,gs,r⟩ := right.resolve_right hr
      obtain ⟨i,hi⟩ := lt.eventually
      obtain ⟨j,hj⟩ := rt.eventually
      obtain ⟨n,hn⟩ := ih innerOk l r
      refine ⟨max (max i j) n,fun m big k cmp => ?_⟩
      cases k with
      | zero => omega
      | succ k =>
        rw [Spec.sameData,hi m (by omega),hj m (by omega)]
        simp only [matchingFields (c := c) shape fs gs,List.append_nil]
        exact hn m (by omega) k (by omega)

theorem transportReduces {env : Decls} {v w : Value} {s₁ s₂ : Store}
    {ty : ScalarType} {α motive minor pf : Spec.Term}
    (eq : Spec.hasEqRec c.env) (support : CanCompare c env ty)
    (ct : Soundness.Closed t) (cu : Soundness.Closed u)
    (left : (ty.rep c).holds (v,s₁) t) (right : (ty.rep c).holds (w,s₂) u)
    (same : sameData env Spec.maxDataChecks [(v,w)]) :
    Reduces c (apps (.const ``Eq.rec 2) [α,t,motive,minor,u,pf]) minor := by
  have data : ∃ i, ∀ m ≥ i, Spec.sameData c.env (Spec.eval c.env c.limit m)
      Spec.maxDataChecks [t] [u] := by
    simp only [CanCompare,Bool.or_eq_true,beq_iff_eq] at support
    rcases support with (rfl | support) | support
    · exact Carrier.compared left right same
    · obtain ⟨i,hi⟩ := comparedData support left right same
      exact ⟨i,fun m h => hi m h _ (by decide)⟩
    · exact recordData (fs := .cons ty .nil) (xs := [v]) (ys := [w]) s₁
        (Nat.le_refl _) (by simp [aggregates,support])
        (.cons ct (ty.independent left) .nil) (.cons cu (ty.independent right) .nil) same
  intro args z ret
  obtain ⟨i,hi⟩ := data
  obtain ⟨j,hj⟩ := ret.eventually
  let m := max i j
  apply (Returns.apps_iff _).mpr
  refine ⟨m + 1,?_⟩
  have prim : Spec.primitive? c.env c.limit ``Eq.rec 2 = some (Spec.eqRec c.env) := by
    simp [Spec.primitive?,eq]
  simp [Spec.eval,Spec.step,Spec.constant,prim,Spec.eqRec,guard,
    hi m (Nat.le_max_left _ _),hj m (Nat.le_max_right _ _)]

structure Usable (P : ValueRep c) : Prop where
  independent : Independent P
  blocked : ∀ s why t, P.holds (.stuck why,s) t
  ready : ∀ {v s t}, P.holds (v,s) t → ∀ i, v ≠ .thunk i

-- Only alternatives with the same outer constructor can pass the endpoint check.
def Aligned (c : Context) (vm : Decls) (target other : ScalarType) : Prop :=
  ∀ {s₁ s₂ : Store} {v w : Value} {t u : Spec.Term},
    (target.rep c).holds (v,s₁) t → (other.rep c).holds (w,s₂) u →
    sameData vm Spec.maxDataChecks [(v,w)] → (target.rep c).holds (w,s₂) u

theorem disjoint {vm : Decls} {n m tag i fs gs} (ne : n ≠ m) :
    Aligned c vm (.record n tag fs) (.record m i gs) := by
  intro s₁ s₂ v w t u left right same
  obtain ⟨hl,hr⟩ := active same
  obtain ⟨a,va,_⟩ := left.resolve_right hl
  obtain ⟨b,vb,_⟩ := right.resolve_right hr
  change v = .ctor n tag a at va
  change w = .ctor m i b at vb
  subst v w
  rw [sameData.eq_def] at same
  simp [Value.consView,compareHead,ne,guard] at same
  contradiction

theorem ok {env : Decls} {ty other : ScalarType} {P : ValueRep c}
    {v w m : Value} {s₁ s₂ s₃ s : Store} {α motive minor pf : Spec.Term}
    (accept : Usable P) (eq : Spec.hasEqRec c.env) (support : CanCompare c env ty)
    (aligned : Aligned c env ty other)
    (ct : Soundness.Closed t) (cu : Soundness.Closed u)
    (left : (ty.rep c).holds (v,s₁) t) (right : (other.rep c).holds (w,s₂) u)
    (body : P.holds (m,s₃) minor) :
    P.holds (transport env #[.erased,v,.erased,m,w,.erased],s)
      (apps (.const ``Eq.rec 2) [α,t,motive,minor,u,pf]) := by
  change P.holds ((if sameData env Spec.maxDataChecks [(v,w)] then m else .stuck ``Eq.rec),s) _
  split
  · rename_i same
    exact P.expand (transportReduces eq support ct cu left (aligned left right same) same) (accept.independent body _)
  · exact accept.blocked _ _ _

variable {p : Program}

def Valid (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr) (P : ValueRep c) :=
  ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ d s, Produced p s.constants s.memo →
    Realizes (Remember p P) s (eval p d env x) (ρ.read e)

def Step (c : Context) (p : Program) (Γ : List Slot) (x : Code) (e : Expr) (m : Code) (r : Expr) :=
  ∀ {P : ValueRep c}, Usable P → Valid c p Γ m r P → Valid c p Γ x e P

theorem ordinaryCall {s : Store} {env : Array Value} {args : Array Code} {i d : Nat}
    {P : ValueRep c} {t : Spec.Term}
    (bound : i < p.decls.size) (slow : Ignored.ordinary args.size p.decls[i]!.op)
    (active : p.decls[i]!.arity ≠ 0 ∨ args.size ≠ 0)
    (kind : args.size ≠ p.decls[i]!.arity ∨ ∃ op, Implements p.decls[i]!.op op)
    (values : Arguments p env (fun vs u => Realizes P u (call p d i vs) t)
      (debit s) #[] args.toList) :
    Realizes P s (eval p (d+1) env (.call i args)) t := by
  intro live
  rw [Ignored.fallbackOf bound active slow kind] at live ⊢
  by_cases zero : s.left = 0
  · rw [bind_eq,tick_zero s zero] at live; exact False.elim (live zero)
  simp only [bind_eq,tick_pos s zero,ite_true] at live ⊢
  exact Realizes.evalArgs (args := args) (d := d) values ((NoRefuel.call _ _ _ _).start live) live

-- After checking the first group of arguments we can evaluate the call in
-- any later store. This covers both primitive calls and ordinary bodies.
structure Saturated (c : Context) (p : Program) (Γ : List Slot) (i : Nat)
    (inputs : List Code) (e : Expr) (P : ValueRep c) : Prop where
  ordinary : ∀ arity, Ignored.ordinary arity p.decls[i]!.op
  run : ∀ {env ρ}, EnoughBytes c → Slots c p Γ env ρ → ∀ {post : Array Value → Store → Prop} {s : Store},
    Produced p s.constants s.memo →
    (∀ vs u, Produced p u.constants u.memo → vs.size = p.decls[i]!.arity →
      (∀ k w, Produced p w.constants w.memo → Realizes (Remember p P) w (call p k i vs) (ρ.read e)) →
      post vs u) →
    Arguments p env post s #[] inputs

theorem Saturated.primitive {s : Store} {Γ : List Slot} {ρ : Locals} {env : Array Value}
    {args : Array Code} {f : Expr} {i d : Nat} {P : ValueRep c}
    (fn : Saturated c p Γ i args.toList f P)
    (bound : i < p.decls.size) (nz : p.decls[i]!.arity ≠ 0)
    (entry : ∃ op, Implements p.decls[i]!.op op)
    (limit : EnoughBytes c) (slots : Slots c p Γ env ρ) (valid : Produced p s.constants s.memo) :
    Realizes (Remember p P) s (eval p d env (.call i args)) (ρ.read f) := by
  cases d
  · rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  rename_i d
  apply ordinaryCall bound (fn.ordinary _) (.inl nz) (.inr entry)
  apply fn.run (s := debit s) limit slots valid
  exact fun _ _ curr _ call => call d _ curr

-- The primitive checks the two endpoints before its result is applied.
-- Extra arguments can be evaluated between the minor premise and the check.
structure Call (c : Context) (p : Program) (Γ : List Slot) (i : Nat)
    (xs : List Code) (e : Expr) (m : Code) (r : Expr) : Prop where
  bound : i < p.decls.size
  active : p.decls[i]!.arity ≠ 0
  entry : ∃ op, Implements p.decls[i]!.op op
  run : ∀ {P : ValueRep c}, Usable P → Valid c p Γ m r P → Saturated c p Γ i xs e P

theorem Call.step {Γ : List Slot} {i : Nat} {xs : Array Code} {e m r}
    (call : Call c p Γ i xs.toList e m r) :
    Step c p Γ (.call i xs) e m r := by
  intro P accept body frame ρ limit bindings d s valid
  exact (call.run accept body).primitive call.bound call.active call.entry limit bindings valid

theorem code {Γ : List Slot} {i : Nat} {ty other : ScalarType} {x y m : Code}
    {α a motive b r pf : Expr} {us : List Level} {env : Decls}
    (k : us.length = 2) (eq : Spec.hasEqRec c.env) (support : CanCompare c env ty)
    (aligned : Aligned c env ty other)
    (bound : i < p.decls.size) (size : p.decls[i]!.arity = 6)
    (link : Implements p.decls[i]!.op (.general 6 26 (transport env)))
    (left : NatCode c p Γ x a ty) (right : NatCode c p Γ y b other) :
    Call c p Γ i [.erased,x,.erased,m,y,.erased]
      (.app (.app (.app (.app (.app (.app (.const ``Eq.rec us) α) a) motive) r) b) pf) m r := by
  refine ⟨bound,by omega,⟨_,link⟩,?_⟩
  intro P accept body
  constructor
  · intro k
    obtain ⟨_,_,entry⟩ := link
    rw [entry]
    rfl
  · intro frame ρ limit bindings post s valid emit
    refine Arguments.erased c valid .empty ?_
    intro _ valid strict
    refine Arguments.scalar (left.ready limit bindings) valid strict ?_
    intro v _ valid strict hv
    refine Arguments.erased c valid strict ?_
    intro _ valid strict
    refine Arguments.cons (R := Remember p P) (term := ρ.read r) ?_ ?_
    · intro s' d eq
      apply body limit bindings
      change Produced p s'.toMemory.constants s'.toMemory.memo
      rwa [eq]
    intro z _ hz
    refine Arguments.scalar (right.ready limit bindings) hz.2 (strict.push (accept.ready hz.1)) ?_
    intro w _ valid strict hw
    refine Arguments.erased c valid strict ?_
    intro s valid strict
    apply Arguments.nil
    refine emit _ _ valid ?_ ?_
    · exact size.symm
    intro depth s' hist
    refine Realizes.callSaturated bound ?_ ?_ ?_
    · exact size
    · simp
    intro j
    simp only [Locals.read,Spec.read,k]
    exact Realizes.invokeMasked bound link strict.atMask
      (fun _ _ h => ⟨ok accept eq support aligned (ρ.read_closed a) (ρ.read_closed b) hv hw hz.1,h⟩)
      (fun _ _ h => ⟨accept.blocked _ _ _,h⟩) hist

def Exact (c : Context) (n : Nat) : ValueRep c where
  holds v _ := v.1 = .nat n
  expand _ _ _ _ h := h

end Lean.Kernel.VM.Refinement.Transport
