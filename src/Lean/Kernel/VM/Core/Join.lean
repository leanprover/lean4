/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import Std.Data.DHashMap.Basic
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Family
import all Lean.Kernel.VM.Refinement.TreeValue
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-!
Maintain one layout per reachable constructor tag. Repeated tags join
their fields recursively. The VM never converts the stored values.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

scoped instance : Hashable ScalarType := ⟨ScalarType.layoutHash⟩

def Widen (x y : ScalarType) : Prop :=
  ∀ c v t, (x.rep c).holds v t → (y.rep c).holds v t

namespace Widen

variable {x y z : ScalarType} {a b : FieldTypes}

theorem refl : Widen x x := fun _ _ _ h => h

theorem trans (f : Widen x y) (g : Widen y z) : Widen x z :=
  fun c v t h => g c v t (f c v t h)

theorem code {c : Refinement.Context} {p : Program} {Γ : List Slot} {e : Expr} {d : Code}
    (f : Widen x y) (src : NatCode c p Γ d e x) : NatCode c p Γ d e y :=
  NatCode.retype (fun _ v => f c v _) src

theorem cells {c : Model} {vs : List Value} {r : Option Value} {t : Spec.Term}
    {P Q : Value → Spec.Term → Prop} (w : ∀ v u, P v u → Q v u)
    (xs : ArrayOps.Spine c P vs r t) :
    ArrayOps.Spine c Q vs r t := by
  induction xs with
  | more item red => exact .more (w _ _ item) red
  | nil stop => exact .nil stop
  | cons item ca cb ret _ ih => exact .cons (w _ _ item) ca cb ret ih

theorem emptyAs : Widen (.emptyList x) (.list y) := by
  intro c v t h
  rcases h with ⟨vs,hv,us,ret,fields⟩ | why
  · have eq : vs = #[] ∧ us = [] := by
      cases fields with
      | nil => simp_all
    obtain ⟨rfl,rfl⟩ := eq
    exact .inl ⟨[],hv,fun _ => .nil ret.gives⟩
  · exact .inr why

theorem empty : Widen (.emptyList x) (.list x) := emptyAs

theorem list (w : Widen x y) : Widen (.list x) (.list y) :=
  fun _ _ _ h => h.imp_left fun ⟨vs,eq,xs⟩ => ⟨vs,eq,fun s => cells (fun _ _ => w _ _ _) (xs s)⟩

theorem chunk (w : Widen x y) : Widen (.chunk x) (.chunk y) :=
  fun _ _ _ h => h.imp_left fun ⟨vs,r,eq,xs⟩ => ⟨vs,r,eq,fun s => cells (fun _ _ => w _ _ _) (xs s)⟩

theorem packed (w : Widen x y) : Widen (.list x) (.chunk y) :=
  fun _ _ _ h => h.imp_left fun ⟨vs,eq,xs⟩ =>
    ⟨vs,none,eq.symm ▸ Chunk.Layout.plain vs,fun s => cells (fun _ _ => w _ _ _) (xs s)⟩

theorem quot (w : Widen x y) : Widen (.quot x) (.quot y) :=
  fun _ _ _ h => h.imp_left fun ⟨v,eq,u,ret,cl,item⟩ =>
    ⟨v,eq,u,ret,cl,fun s => w _ _ _ (item s)⟩

theorem array (w : Widen x y) : Widen (.array x) (.array y) := by
  intro c v t h
  exact h.imp_left fun ⟨xs,eq,bound,ts,ret,vs,u,e,s,cl,sp⟩ =>
    ⟨xs,eq,bound,ts,ret,vs,u,e,s,cl,cells (fun _ _ => w _ _ _) sp⟩

theorem methodBlocked {c : Refinement.Context} {args : FieldTypes} {out : MethodResult}
    (why : Name) (s : Store) (t : Spec.Term) :
    (FunctionRep c (args.reps c) (out.rep c)).holds (.stuck why,s) t := by
  refine ⟨fun _ h => by contradiction,fun p _ => ?_⟩
  rw [reps_length]
  exact Callback.blocked (.more args out) _ _ _ _ _

theorem emptyMethods {args : FieldTypes} {out : MethodResult} :
    Widen (.chunk .bottom) (.methods args out) := by
  intro c v t list
  refine list.imp_left fun ⟨vs,r,layout,cells⟩ => ⟨vs,r,layout,fun s => ?_⟩
  have item {w : Value} {u : Spec.Term} (x : (ScalarType.bottom.rep c).holds (w,s) u) :
      (FunctionRep c (args.reps c) (out.rep c)).holds (w,s) u := by
    obtain ⟨reason,eq⟩ := x
    change w = .stuck reason at eq
    subst w
    exact methodBlocked _ _ _
  exact Widen.cells (fun _ _ => item) (cells s)

theorem emptyQuotFn {args : FieldTypes} {out : MethodResult} :
    Widen (.quot .bottom) (.quotFn args out) := by
  intro c v t q
  refine q.imp_left fun ⟨w,eq,u,ret,cl,item⟩ => ⟨w,eq,u,ret,cl,fun s => ?_⟩
  obtain ⟨reason,hw⟩ := item s
  change w = .stuck reason at hw
  subst w
  exact methodBlocked _ _ _

theorem consMethod {args : FieldTypes} {out : MethodResult} {tail : ScalarType}
    (rest : Widen tail (.methods args out)) :
    Widen (.record ``List.cons 1 (.method args out (.cons tail .nil))) (.methods args out) := by
  rintro c ⟨v,s⟩ t (⟨⟨vs⟩,eq,us,ret,fields⟩ | why)
  · change v = _ at eq
    subst v
    change RecordFields _ [_ , _] vs us at fields
    cases fields with
    | @cons _ x xs a as _ ca head more =>
      cases more with
      | @cons _ y ys b bs _ cb last fin =>
        cases fin
        rcases rest c _ _ (last s) with ⟨ws,r,layout,cells⟩|⟨why,blocked⟩
        · exact .inl ⟨x::ws,r,.cons rfl layout,fun u => .cons (head u) ca cb ret.gives (cells u)⟩
        · change y = .stuck why at blocked
          subst y
          exact .inl ⟨[x],_,.cons rfl (.blocked why),fun u =>
            .cons (head u) ca cb ret.gives (.more (methodBlocked _ _ _) (fun _ x => x))⟩
  · exact .inr why

theorem bottom : Widen .bottom x := by
  rintro c ⟨v,s⟩ t ⟨why,h⟩
  change v = .stuck why at h
  subst v
  exact x.stuck c s why t

def Fields (a b : FieldTypes) : Prop :=
  ∀ c xs ts, RecordFields c (a.reps c) xs ts → RecordFields c (b.reps c) xs ts

theorem cons (w : Widen x y) (tail : Fields a b) : Fields (.cons x a) (.cons y b) := by
  intro c vs ts h
  change RecordFields _ (_ :: _) _ _ at h
  cases h with
  | cons cl item rest => exact .cons cl (fun s => w _ _ _ (item s)) (tail _ _ _ rest)

def Into (x y : MethodResult) :=
  ∀ c p v t, (x.slot.rep c p).holds v t → (y.slot.rep c p).holds v t

theorem blocked (out : MethodResult) : Into (.data .bottom) out := by
  intro c p v t h
  obtain ⟨w,s⟩ := v
  obtain ⟨why,eq⟩ := h
  change w = .stuck why at eq
  subst w
  have rep := Callback.blocked out c p s why t
  cases out <;> exact rep

theorem Into.more {x y : MethodResult} {args : FieldTypes} (h : Into x y) :
    Into (.more args x) (.more args y) := by
  intro c p v t fn
  have lift : ∀ v t, (x.rep c p).holds v t → (y.rep c p).holds v t := by
    cases x <;> cases y <;> exact h c p
  refine ⟨⟨fn.1.1,fun vs us fields s ok d live => ?_⟩,fn.2⟩
  have r := fn.1.2 vs us fields s ok d live
  exact ⟨lift _ _ r.1,r.2⟩

theorem method {args args' : FieldTypes} {x y : MethodResult}
    (w : Into (.more args x) (.more args' y)) (tail : Fields a b) :
    Fields (.method args x a) (.method args' y b) := by
  intro c vs ts h
  change RecordFields _ (_ :: _) _ _ at h
  cases h with
  | cons cl item rest =>
    refine .cons cl (fun s => ⟨(item s).1,fun p hp => ?_⟩) (tail _ _ _ rest)
    have fn := (item s).2 p hp
    rw [reps_length] at fn ⊢
    exact w c p _ _ fn

-- A recursive method can receive all operands at once, even when a
-- higher-order argument expects a sequence of partial applications.
def regroup (src dst : MethodResult) : Option (PLift (Into src dst)) := do
  if eq : src = dst then return ⟨by subst dst; exact fun _ _ _ _ h => h⟩
  match (dependent := true) src, dst with
  | .more args x, .more first y =>
    guard (Cases.count first < Cases.count args)
    let ⟨⟨ys,z⟩,call⟩ ← invokeTypes (.more args x) (Cases.count first)
    if ok : ys = first ∧ Cases.count first ≤ Cases.count args then
      let ⟨tail⟩ ← regroup z y
      return ⟨by
        obtain ⟨rfl,le⟩ := ok
        intro c p v t fn
        exact tail.more (args := ys) c p v t
          ⟨⟨fn.1.1,fun _ _ fields _ valid _ => call fn fields valid⟩,fn.2.weaken le⟩⟩
    else none
  | _, _ => none
termination_by structural dst

theorem record {n : Name} {tag : Nat} (w : Fields a b) :
    Widen (.record n tag a) (.record n tag b) := by
  intro c v t h
  exact h.imp_left fun ⟨vs,eq,ts,ret,items⟩ => ⟨vs,eq,ts,ret,w c _ _ items⟩

def Join (x y : ScalarType) := {ty : ScalarType // Widen x ty ∧ Widen y ty}

def JoinFields (x y : FieldTypes) := {ty : FieldTypes // Fields x ty ∧ Fields y ty}

def contains (tag : Nat) : ScalarType → Bool
  | .record _ k _ => tag == k
  | .choice l r => contains tag l || contains tag r
  | _ => false

-- Joining two records can encounter the same pair of field layouts
-- repeatedly. Retain the common layout and its two widening proofs.
structure MergeKey where
  left : ScalarType
  right : ScalarType
  deriving DecidableEq

instance : Hashable MergeKey := ⟨fun k => mixHash k.left.layoutHash k.right.layoutHash⟩

-- A failed attempt to use an empty list's element hint must preserve
-- the successful joins of its shared sublayouts.
abbrev MergeM := OptionT (StateM (Std.DHashMap MergeKey fun k => Join k.left k.right))

def remember (x y : ScalarType) (k : Unit → MergeM (Join x y)) : MergeM (Join x y) := do
  -- Only branching payloads can duplicate a recursive merge. A row
  -- list has a single suffix to visit.
  match x, y with
  | .record _ i _, .record _ j _ => if i != j then return ← k ()
  | .tree .., .record .. | .family .., .record .. => pure ()
  | .choice (.choice ..) (.choice ..), _ => pure ()
  | _, _ => return ← k ()
  let key : MergeKey := ⟨x,y⟩
  if let some out := (← get).get? key then return out
  let out ← k ()
  modify (·.insert key out)
  return out

def add (n : Name) (tag : Nat) (fs : FieldTypes) (merge : ∀ x, MergeM (Join x (.record n tag fs))) :
    (x : ScalarType) → MergeM (Join x (.record n tag fs))
  | .record m j gs => merge (.record m j gs)
  | .choice a b => do
    if contains tag a then
      let ⟨x,l,r⟩ ← add n tag fs merge a
      return ⟨.choice x b,fun c v t h => h.imp_left (l c v t),fun c v t h => .inl (r c v t h)⟩
    let ⟨x,l,r⟩ ← add n tag fs merge b
    return ⟨.choice a x,fun c v t h => h.imp_right (l c v t),fun c v t h => .inr (r c v t h)⟩
  | _ => failure

structure Pick (x : ScalarType) where
  head : ScalarType
  rest : ScalarType
  widen : Widen x (.choice head rest)

-- Remove a row from a sum while keeping all other rows in order.
def takeTag (tag : Nat) : (x : ScalarType) → Option (Pick x)
  | .choice (.record n k fs) b => do
    let a := ScalarType.record n k fs
    if k == tag then return ⟨a,b,refl⟩
    if let .record _ i _ := b then
      if i == tag then return ⟨b,a,fun _ _ _ h => Or.symm h⟩
      else none
    let ⟨head,rest,w⟩ ← takeTag tag b
    return ⟨head,.choice a rest,fun c v t h =>
      h.elim (fun l => .inr (.inl l)) (fun r => (w c v t r).imp_right Or.inr)⟩
  | _ => none

-- Incompatible hints need no common layout if one input is known nil.
def acceptNil (x : ScalarType) : (y : ScalarType) → Option (PLift (Widen (.emptyList x) y))
  | .list _ => some ⟨emptyAs⟩
  | .chunk _ => some ⟨emptyAs.trans refl.packed⟩
  | .methods .. => some ⟨emptyAs.trans (refl.packed.trans emptyMethods)⟩
  | _ => none

abbrev Merge := (x y : ScalarType) → Decidable (x = y) → MergeM (Join x y)

def mergeResult (next : Merge) (x y : MethodResult) :
    MergeM {z : MethodResult // Into x z ∧ Into y z} := do
  match (dependent := true) x, y with
  | .data a, .data b =>
    let ⟨ty,l,r⟩ ← next a b inferInstance
    return ⟨.data ty,fun c _ => l c,fun c _ => r c⟩
  | .data .bottom,y => return ⟨y,blocked y,fun _ _ _ _ h => h⟩
  | x,.data .bottom => return ⟨x,fun _ _ _ _ h => h,blocked x⟩
  | .more a src, .more b dst =>
    if eq : a = b then
      let ⟨out,l,r⟩ ← mergeResult next src dst
      return ⟨.more a out,l.more,by subst b; exact r.more⟩
    else failure
  | _, _ => failure
termination_by structural x

def mergeFields (next : Merge) (xs ys : FieldTypes)
    (check : Decidable (xs = ys) := inferInstance) : MergeM (JoinFields xs ys) := do
  match check with
  | .isTrue eq => return ⟨xs,fun _ _ _ h => h,by subst ys; exact fun _ _ _ h => h⟩
  | .isFalse ne => do
  match (dependent := true) xs, ys with
  | .cons x .nil, .cons y .nil =>
    let ⟨ty,l,r⟩ ← next x y (.isFalse (by intro ht; apply ne; rw [ht]))
    return ⟨.cons ty .nil,cons l (fun _ _ _ h => h),cons r (fun _ _ _ h => h)⟩
  | .cons x xx, .cons y yy =>
    if h : x = y then
      let ⟨ts,a,b⟩ ← mergeFields next xx yy (.isFalse (by intro ht; apply ne; rw [h,ht]))
      return ⟨.cons x ts,cons refl a,by subst y; exact cons refl b⟩
    else
      let ⟨ty,l,r⟩ ← next x y (.isFalse h)
      let ⟨ts,a,b⟩ ← mergeFields next xx yy
      return ⟨.cons ty ts,cons l a,cons r b⟩
  | .method args x xx, .method other y yy =>
    if eq : args = other then
      let ⟨ty,l,r⟩ ← mergeResult next x y
      let ⟨ts,a,b⟩ ← mergeFields next xx yy
      return ⟨.method args ty ts,method l.more a,by subst other; exact method r.more b⟩
    else
      let ⟨ts,a,b⟩ ← mergeFields next xx yy
      if let some ⟨r⟩ := regroup (.more other y) (.more args x) then
        return ⟨.method args x ts,method (fun _ _ _ _ h => h) a,method r b⟩
      let some ⟨l⟩ := regroup (.more args x) (.more other y) | failure
      return ⟨.method other y ts,method l a,method (fun _ _ _ _ h => h) b⟩
  | _, _ => failure
termination_by structural xs

-- If two layouts differ after a shared row or field, pass this fact
-- to the next step. Comparing every remaining suffix would be quadratic.
def merge (fuel : Nat) (x y : ScalarType)
    (check : Decidable (x = y) := inferInstance) : MergeM (Join x y) := do
  let k+1 := fuel | failure
  match check with
  | .isTrue eq => return ⟨x,refl,by subst y; exact refl⟩
  | .isFalse ne => remember x y fun _ => do
  if empty : x = .bottom then return ⟨y,by subst x; exact bottom,refl⟩
  match h : x with
  | .emptyList a =>
    if empty : y = .bottom then return ⟨x,refl,by subst y; exact bottom⟩
    match he : y with
    | .emptyList _ => return ⟨x,refl,by subst x y; exact fun _ _ _ h => h⟩
    | _ => pure ()
    -- An empty argument supplies no record fields. Preserve exact tags
    -- and empty stack fields of the other list.
    if y matches .chunk (.record ..) | .list (.record ..) then
      let some ok := acceptNil a y | failure
      return ⟨y,by subst x; exact ok.down,refl⟩
    if let some ⟨ty,l,r⟩ ← optional (merge k (.list a) y) then
      return ⟨ty,by subst x; exact Widen.empty.trans l,r⟩
    let some ok := acceptNil a y | failure
    return ⟨y,by subst x; exact ok.down,refl⟩
  | _ => pure ()
  match h : y with
  | .emptyList b =>
    if x matches .chunk (.record ..) | .list (.record ..) then
      let some ok := acceptNil b x | failure
      return ⟨x,refl,by subst y; exact ok.down⟩
    if let some ⟨ty,l,r⟩ ← optional (merge k x (.list b)) then
      return ⟨ty,l,by subst y; exact Widen.empty.trans r⟩
    let some ok := acceptNil b x | failure
    return ⟨x,refl,by subst y; exact ok.down⟩
  | _ => pure ()
  match (dependent := true) y with
  | .bottom => return ⟨x,refl,bottom⟩
  | .methods args out =>
    match (dependent := true) x with
    | .list .bottom => return ⟨_,refl.packed.trans emptyMethods,refl⟩
    | .chunk .bottom => return ⟨_,emptyMethods,refl⟩
    | _ => failure
  | .quotFn args out =>
    match (dependent := true) x with
    | .quot .bottom => return ⟨_,emptyQuotFn,refl⟩
    | _ => failure
  | .list b =>
    match (dependent := true) x with
    | .methods args out =>
      if hb : b = .bottom then return ⟨_,refl,by subst b; exact refl.packed.trans emptyMethods⟩ else failure
    | .list a =>
      let ⟨ty,l,r⟩ ← merge k a b (.isFalse (by intro ht; apply ne; rw [ht]))
      return ⟨.list ty,l.list,r.list⟩
    | .chunk a =>
      let ⟨ty,l,r⟩ ← merge k a b
      return ⟨.chunk ty,l.chunk,r.packed⟩
    | _ => failure
  | .chunk b =>
    match (dependent := true) x with
    | .methods args out =>
      if hb : b = .bottom then return ⟨_,refl,by subst b; exact emptyMethods⟩ else failure
    | .list a =>
      let ⟨ty,l,r⟩ ← merge k a b
      return ⟨.chunk ty,l.packed,r.chunk⟩
    | .chunk a =>
      let ⟨ty,l,r⟩ ← merge k a b (.isFalse (by intro ht; apply ne; rw [ht]))
      return ⟨.chunk ty,l.chunk,r.chunk⟩
    | _ => failure
  | .quot b =>
    match (dependent := true) x with
    | .quotFn args out =>
      if hb : b = .bottom then return ⟨_,refl,by subst b; exact emptyQuotFn⟩ else failure
    | .quot a =>
      let ⟨ty,l,r⟩ ← merge k a b (.isFalse (by intro ht; apply ne; rw [ht]))
      return ⟨.quot ty,l.quot,r.quot⟩
    | _ => failure
  | .array b =>
    match (dependent := true) x with
    | .array a =>
      let ⟨ty,l,r⟩ ← merge k a b (.isFalse (by intro ht; apply ne; rw [ht]))
      return ⟨.array ty,l.array,r.array⟩
    | _ => failure
  | .choice a b =>
    -- Align shared tags before descending. Reinserting each row
    -- independently copies a quadratic number of prefixes.
    match same : x with
    | .choice (.record n tag fs) xs =>
      if eq : a = .record n tag fs then
        let ⟨v,p,q⟩ ← merge k xs b (.isFalse (by intro ht; apply ne; rw [same,eq,ht]))
        return ⟨.choice a v,by rw [same,eq]; exact fun c z t h => h.imp_right (p c z t),
          fun c z t h => h.imp_right (q c z t)⟩
      if let some ⟨head,rest,w⟩ := takeTag tag (.choice a b) then
        let ⟨u,l,r⟩ ← merge k (.record n tag fs) head
        let ⟨v,p,q⟩ ← merge k xs rest
        return ⟨.choice u v,by rw [same]; exact fun c z t h => h.imp (l c z t) (p c z t),
          fun c z t h => (w c z t h).imp (r c z t) (q c z t)⟩
    | _ => pure ()
    -- Prepending a new constructor to a list need only check the tags.
    -- Re-inserting every alternative in the tail rebuilds all its prefixes.
    if let .record _ tag _ := x then
      unless contains tag a || contains tag b do
        return ⟨.choice x (.choice a b),fun _ _ _ a => .inl a,fun _ _ _ b => .inr b⟩
    let ⟨ty,l,r⟩ ← merge k x a
    let ⟨out,s,t⟩ ← merge k ty b
    return ⟨out,l.trans s,fun c v u h => Or.elim h ((r.trans s) c v u) (t c v u)⟩
  | .record n tag fs =>
    match (dependent := true) x with
    | .tree node tip fields =>
      if leaf : tag = 1 ∧ n = tip ∧ fs = .nil then
        return ⟨.tree node tip fields,refl,by
          obtain ⟨rfl,rfl,rfl⟩ := leaf
          exact fun _ _ _ h => TreeValue.ofTip h⟩
      if fork : tag = 0 ∧ n = node then
        let child := ScalarType.tree node tip fields
        let ⟨out,_,w⟩ ← mergeFields (@merge k) (fields.withChildren child) fs
        if eq : out = fields.withChildren child then
          return ⟨child,refl,by
            obtain ⟨rfl,rfl⟩ := fork
            subst out
            exact fun c v t h => TreeValue.ofNode (record w c v t h)⟩
      failure
    | .family rows payload =>
      match atRow : rows[tag]? with
      | some (m,row) =>
        if same : m = n then
          let self := ScalarType.family rows payload
          match ok : Family.fields self payload row with
          | some ts =>
            let ⟨out,_,w⟩ ← mergeFields (@merge k) ts fs
            if eq : out = ts then
              return ⟨self,refl,by
                subst out m
                rintro c ⟨v,s⟩ t h
                exact Family.roll (self := self) rfl atRow ok (record w c _ _ h)⟩
            else failure
          | none => failure
        else failure
      | none => failure
    | .record m j gs => do
      if h : tag = j then
        if eq : n = m then
          let ⟨rs,l,r⟩ ← mergeFields (@merge k) gs fs (.isFalse (by intro ht; apply ne; rw [h,eq,ht]))
          return ⟨.record n tag rs,by subst m j; exact record l,record r⟩
        else failure
      else return ⟨.choice (.record m j gs) (.record n tag fs),
        fun _ _ _ a => .inl a,fun _ _ _ b => .inr b⟩
    | .choice a b => add n tag fs (fun z => merge k z (.record n tag fs)) (.choice a b)
    | _ => failure
  | .family rows payload =>
    match (dependent := true) x with
    | .record n tag fs =>
      let ⟨ty,r,l⟩ ← merge k (.family rows payload) (.record n tag fs)
      return ⟨ty,l,r⟩
    | .choice a b =>
      let ⟨ty,r,l⟩ ← merge k (.family rows payload) (.choice a b)
      return ⟨ty,l,r⟩
    | _ => failure
  | .tree node tip fields =>
    match (dependent := true) x with
    | .record n tag fs =>
      let ⟨ty,r,l⟩ ← merge k (.tree node tip fields) (.record n tag fs)
      return ⟨ty,l,r⟩
    | .choice a b =>
      let ⟨ty,r,l⟩ ← merge k (.tree node tip fields) (.choice a b)
      return ⟨ty,l,r⟩
    | _ => failure
  | _ => failure
termination_by structural fuel

def tag : Value → Option ScalarType
  | .nat _ => some .nat
  | .int _ => some .int
  | .str _ => some .utf8
  | .bytes _ => some .bytes
  | .ctor ``Bool.true _ _ | .ctor ``Bool.false _ _ => some .bool
  | _ => none

-- Only include leaves whose representation is identified by its runtime
-- tag. In particular a wrapped natural number must not pass as Nat.
def Tagged (x : ScalarType) : Prop :=
  ∀ c v t, (x.rep c).holds v t → ∀ y, tag v.1 = some y → (y.rep c).holds v t

theorem atomic {x : ScalarType} (shape : ∀ c v t, (x.rep c).holds v t →
    tag v.1 = some x ∨ tag v.1 = none) : Tagged x := by
  intro c v t hv y hy
  rcases shape c v t hv with h|h
  · have eq := Option.some.inj (h.symm.trans hy)
    exact eq ▸ hv
  · rw [hy] at h; contradiction

def scalarTag : (x : ScalarType) → Option (PLift (Tagged x))
  | .nat | .int | .utf8 | .bytes => some ⟨atomic fun _ _ _ h => by
      rcases h with ⟨_,eq,_⟩|⟨_,eq⟩ <;> simp [eq,tag]⟩
  | .bool => some ⟨atomic fun _ _ _ h => by
      rcases h with ⟨b,eq,_⟩|⟨_,eq⟩
      · cases b <;> simp [eq,Value.bool,tag]
      · simp [eq,tag]⟩
  | _ => none

structure ScalarChoice (x y : ScalarType) where
  tagged : Tagged y
  inject : Option (PLift (Widen x y))

-- Type-valued matches put one scalar at the head of each choice.
-- Reject other layouts before recursing, so shared subtrees are never expanded twice.
def scalarChoice (x : ScalarType) : (y : ScalarType) → Option (ScalarChoice x y)
  | .choice a b => do
    let ⟨l⟩ ← scalarTag a
    let ⟨r,w⟩ ← scalarChoice x b
    return ⟨fun c v t h => h.elim (l c v t) (r c v t),
      if eq : x = a then some ⟨by subst a; exact fun _ _ _ h => .inl h⟩
      else w.map fun step => ⟨fun c v t h => .inr (step.down c v t h)⟩⟩
  | y => do
    let ⟨ok⟩ ← scalarTag y
    return ⟨ok,if eq : x = y then some ⟨by subst y; exact refl⟩ else none⟩

-- A recursive layout can occur on either side of a join. Expanding one
-- layer of it does not decrease the size of the second argument.
def common (x y : ScalarType) : Option (Join x y) :=
  match (merge 100000 x y).run.run' {} with
  | none => do
    if x matches .choice .. then
      let ⟨_,some ⟨w⟩⟩ ← scalarChoice y x | none
      return ⟨x,refl,w⟩
    if y matches .choice .. then
      let ⟨_,some ⟨w⟩⟩ ← scalarChoice x y | none
      return ⟨y,w,refl⟩
    none
  | ok => ok

def combine (x y : MethodResult) := (mergeResult (@merge 100000) x y).run.run' {}
def commonFields (xs ys : FieldTypes) := (mergeFields (@merge 100000) xs ys).run.run' {}

end Widen
end Lean.Kernel.VM.Core
