/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Refinement.ListRules
import all Lean.Kernel.VM.Core.Comparator
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.ArrayEdit
import all Lean.Kernel.VM.Refinement.Buffer
import all Lean.Kernel.VM.Refinement.BufferCode
import all Lean.Kernel.VM.Refinement.BufferData
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Ordering
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.ArrayOpsProofs
import Init.Data.ByteArray.Lex
import Init.Data.String.Compare

/-! Check both the list recursion and its element comparator before emitting one comparison. -/

namespace Lean.Kernel.VM.Core.ListRule.Lex
open Lean Derive Refinement ListComparison
open Soundness (Closed slots slots_closed fill fill_replace run_ok)
open ArrayOps (Spine)

def scan : Nat → Value → Value → Value
  | 0, _, _ => .stuck ``List.compareLex
  | n+1, x, y =>
    match x.consView, y.consView with
    | .ctor ``List.nil _ _, .ctor ``List.nil _ _ => .ordering .eq
    | .ctor ``List.nil _ _, .ctor ``List.cons _ _ => .ordering .lt
    | .ctor ``List.cons _ _, .ctor ``List.nil _ _ => .ordering .gt
    | .ctor ``List.cons _ xs, .ctor ``List.cons _ ys =>
      match xs[0]!, ys[0]! with
      | .nat a, .nat b =>
        match compare a b with
        | .eq => scan n xs[1]! ys[1]!
        | ord => .ordering ord
      | _, _ => .stuck ``List.compareLex
    | _, _ => .stuck ``List.compareLex

def tag : Ordering → Name
  | .lt => ``Ordering.lt
  | .eq => ``Ordering.eq
  | .gt => ``Ordering.gt

def both (o : Ordering) : Case :=
  [Equal.leftCons, Equal.rightCons, ⟨.call 1 [.hole 4,.hole 5],tag o,[]⟩]

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.compareLex 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def step (c : Refinement.Context) (p tail : Pattern) : Bool :=
  let check := Derive.run c.env c.limit
  decide (check [Equal.leftNil,Equal.rightNil] p = some (.ctor ``Ordering.eq [])) &&
  decide (check [Equal.leftNil,Equal.rightCons] p = some (.ctor ``Ordering.lt [])) &&
  decide (check [Equal.leftCons,Equal.rightNil] p = some (.ctor ``Ordering.gt [])) &&
  decide (check (both .lt) p = some (.ctor ``Ordering.lt [])) &&
  decide (check (both .gt) p = some (.ctor ``Ordering.gt [])) &&
  decide (check (both .eq) p = some (.jump tail))

def check (c : Refinement.Context) : Bool :=
  match Derive.run c.env c.limit (both .eq) start with
  | some (.jump t) =>
    let body := t.replace Equal.rename
    let tail := body.replace Equal.update
    step c start tail && step c body tail
  | _ => false

def Holds (c : Refinement.Context) (v : Value) (t : Spec.Term) : Prop :=
  (∃ o, v = .ordering o ∧ Returns c t [] (.ctor (tag o) [])) ∨ ∃ reason, v = .stuck reason

variable {c : Refinement.Context} {a b l r : Spec.Term} {ty : ScalarType} {s : Store}
  {v w : Value} {p q : Pattern} {ls : List Wrapper.Layer} {env : Decls}

def Orders (c : Refinement.Context) (ty : ScalarType) (f : Spec.Term) : Prop :=
  ∀ ⦃x y : Nat⦄ ⦃l r s⦄, Closed l → Closed r →
    (ty.rep c).holds (.nat x,s) l → (ty.rep c).holds (.nat y,s) r →
    Returns c (.app (.app f l) r) [] (.ctor (tag (compare x y)) [])

theorem unsigned {cmp : Expr}
    (layers : ty.rep c = Wrapper.stack ls (NatRep c))
    (ok : Unsigned.Ordering.Rule c ls (.app (.app (operator 0 cmp) (.hole 0)) (.hole 1)))
    (ρ : Locals) (limit : EnoughBytes c) : Orders c ty (ρ.read cmp) := by
  intro x y l r s cl cr hx hy
  rw [layers] at hx hy
  have closed : ∀ i, Closed (Unsigned.Ordering.arguments ρ l r i) := by
    intro i
    unfold Unsigned.Ordering.arguments
    split
    · exact cl
    split
    · exact cr
    exact ρ.closed _
  have h := Unsigned.Ordering.sound ok limit closed hx hy
  simp only [fill, Unsigned.Ordering.operatorAt] at h
  change (EnumRep c ``Ordering).holds (.ordering (compare x y), s) (.app (.app (ρ.read cmp) l) r) at h
  obtain ⟨n,_,eq,_,_,ret⟩ | ⟨why,eq⟩ := h
  · have same : n = tag (compare x y) := by
      change Value.ordering (compare x y) = _ at eq
      cases o : compare x y <;> simp [o, Value.ordering,tag] at eq ⊢ <;> exact eq.1.symm
    rwa [same] at ret
  · change Value.ordering (compare x y) = _ at eq
    cases o : compare x y <;> rw [o] at eq <;> cases eq

def Stable (q : Pattern) := ∀ a b l r x y t u,
    fill (slots a b l r x y t u) q = fill (slots a b l r .stuck) q

theorem fillNext (p : Pattern) (a b l r x y t u : Spec.Term) :
    fill (slots a b l r x y t u) (p.replace Equal.update) =
      fill (slots a b t u .stuck) p := by
  rw [fill_replace]
  congr 1
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

theorem same {xs ys : List Value} {h k : Option Value}
    (ca : Closed a) (cb : Closed b) (test : Orders c ty b)
    (inv : step c p (p.replace Equal.update)) (fixed : Stable p)
    (cl : Closed l) (cr : Closed r)
    (left : Chunk.Layout v xs h) (right : Chunk.Layout w ys k)
    (ls : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) xs h l)
    (rs : Spine c.model (fun x z => (ty.rep c).holds (x,s) z) ys k r)
    (first : step c q (p.replace Equal.update)) (fresh : Stable q)
    (fuel : Nat) :
    Holds c (scan fuel v w) (fill (slots a b l r .stuck) q) := by
  have cs : Closed .stuck := fun _ _ => rfl
  induction fuel generalizing l r v w xs ys h k q with
  | zero => exact .inr ⟨_,rfl⟩
  | succ n ih =>
    simp only [step, Bool.and_eq_true, decide_eq_true_eq] at first
    obtain ⟨⟨⟨⟨⟨nn,nc⟩,cn⟩,lt⟩,gt⟩,eq⟩ := first
    cases left with
    | blocked why => exact .inr ⟨_,rfl⟩
    | nil =>
      cases ls with
      | nil gl =>
        cases right with
        | blocked why => exact .inr ⟨_,rfl⟩
        | nil =>
          cases rs with
          | nil gr =>
            refine .inl ⟨.eq,rfl,.of_gives
              (run_ok (slots_closed ca cb cl cr cs cs cs) ?_ nn ⟨0,fun _ _ => rfl⟩)⟩
            intro i hi
            simp at hi
            rcases hi with rfl|rfl
            · exact ⟨_,gl,fun _ => rfl⟩
            · exact ⟨_,gr,fun _ => rfl⟩
        | cons hw _ =>
          cases rs with
          | @cons _ _ _ _ y u _ cy cu gr _ =>
            rw [← fresh a b l r .stuck y .stuck u, scan, hw]
            refine .inl ⟨.lt,rfl,.of_gives
              (run_ok (slots_closed ca cb cl cr cs cy cs u cu) ?_ nc ⟨0,fun _ _ => rfl⟩)⟩
            intro i hi
            simp at hi
            rcases hi with rfl|rfl
            · exact ⟨_,gl,fun _ => rfl⟩
            · exact ⟨_,gr,fun _ => rfl⟩
    | @cons x _ _ tail _ hv rem =>
      cases ls with
      | @cons _ _ _ _ m t hx cm ct gl tl =>
        rw [scan,hv]
        cases right with
        | blocked why => exact .inr ⟨_,rfl⟩
        | nil =>
          cases rs with
          | nil gr =>
            rw [← fresh a b l r m .stuck t .stuck]
            refine .inl ⟨.gt,rfl,.of_gives
              (run_ok (slots_closed ca cb cl cr cm cs ct) ?_ cn ⟨0,fun _ _ => rfl⟩)⟩
            intro i hi
            simp at hi
            rcases hi with rfl|rfl
            · exact ⟨_,gl,fun _ => rfl⟩
            · exact ⟨_,gr,fun _ => rfl⟩
        | @cons y _ _ rest _ hw suffix =>
          cases rs with
          | @cons _ _ _ _ z u hy cz cu gr tr =>
            rw [← fresh a b l r m z t u,hw]
            simp only [show #[x,tail][0]! = x from rfl,show #[y,rest][0]! = y from rfl]
            cases x <;> try exact .inr ⟨_,rfl⟩
            cases y <;> try exact .inr ⟨_,rfl⟩
            rename_i x y
            dsimp only
            have ret := test cm cz hx hy
            have known : Soundness.holds c.model (slots a b l r m z t u) (both (compare x y)) := by
              intro i hi
              simp [both] at hi
              rcases hi with rfl|rfl|rfl
              · exact ⟨_,gl,fun _ => rfl⟩
              · exact ⟨_,gr,fun _ => rfl⟩
              · exact ⟨_,ret.unapp.unapp.gives,fun _ => rfl⟩
            have use := slots_closed ca cb cl cr cm cz ct u cu
            cases ord : compare x y with
            | lt =>
              rw [ord] at known
              exact .inl ⟨.lt,rfl,.of_gives (run_ok use known lt ⟨0,fun _ _ => rfl⟩)⟩
            | gt =>
              rw [ord] at known
              exact .inl ⟨.gt,rfl,.of_gives (run_ok use known gt ⟨0,fun _ _ => rfl⟩)⟩
            | eq =>
              rw [ord] at known
              refine (ih ct cu rem suffix tl tr inv fixed).imp_left ?_
              rintro ⟨value,hv,out⟩
              refine ⟨value,hv,.of_gives (run_ok use known eq ?_)⟩
              rw [Soundness.job,fillNext]
              exact out.gives

theorem correct (ok : check c)
    (ca : Closed a) (cb : Closed b) (test : Orders c ty b)
    (cl : Closed l) (cr : Closed r)
    (left : (ChunkRep (ty.rep c)).holds (v,s) l)
    (right : (ChunkRep (ty.rep c)).holds (w,s) r) (fuel : Nat) :
    Holds c (scan fuel v w) (applied ``List.compareLex a b l r) := by
  obtain ⟨xs,h,left,ls⟩ := Chunk.expose left
  obtain ⟨ys,k,right,rs⟩ := Chunk.expose right
  unfold check at ok
  split at ok <;> try contradiction
  rename_i p _
  simp only [Bool.and_eq_true] at ok
  refine same ca cb test ok.2 ?_ cl cr left right (ls s) (rs s) ok.1
    (fun _ _ _ _ _ _ _ _ => rfl) fuel
  intro a b l r x y t u
  rw [fill_replace,fill_replace]
  congr 1
  funext i
  unfold Equal.rename
  split <;> rfl

def ordering := ScalarType.choice (.record ``Ordering.lt 0 .nil)
  (.choice (.record ``Ordering.eq 1 .nil) (.record ``Ordering.gt 2 .nil))

theorem result (h : Holds c v l) : (ordering.rep c).holds (v,s) l := by
  rcases h with ⟨o,rfl,ret⟩|⟨why,rfl⟩
  · cases o with
    | lt => exact .inl (.inl ⟨#[],rfl,[],ret,.nil⟩)
    | eq => exact .inr (.inl (.inl ⟨#[],rfl,[],ret,.nil⟩))
    | gt => exact .inr (.inr (.inl ⟨#[],rfl,[],ret,.nil⟩))
  · exact .inl (.inr ⟨_,rfl⟩)

def comparator (env : Decls) (t : ScalarType) (op : Expr) :
    Option (PLift (∀ (p : Program) (ρ : Locals), EnoughBytes (contextAt env p) →
      Orders (contextAt env p) t (ρ.read op))) := do
  let ⟨layers,projection⟩ ← ListRule.layers t
  let rule ← Unsigned.Ordering.rule (context env) layers (.app (.app (operator 0 op) (.hole 0)) (.hole 1))
  return ⟨fun p ρ limit => unsigned (projection (contextAt env p))
    ⟨rule.a,rule.b,rule.x,rule.y,rule.less,rule.equal,rule.lt,rule.eq,rule.gt⟩ ρ limit⟩

def packaged (xs : List UInt8) :=
  packList (xs.map (fun x => Value.nat x.toNat))

theorem scanBytes (xs ys : List UInt8) :
    scan (xs.length + 1) (packaged xs) (packaged ys) = .ordering (compare xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have cmp : compare x.toNat y.toNat = compare x y := by
        apply Std.compare_eq_of_lt_iff
        · rw [Std.compare_eq_lt]
          rfl
        · rw [Std.compare_eq_gt]
          rfl
      rw [List.compare_cons_cons]
      change (match compare x.toNat y.toNat with
        | .eq => scan (xs.length + 1) (packaged xs) (packaged ys)
        | ord => Value.ordering ord) = _
      rw [cmp,ih]
      cases compare x y <;> rfl

theorem scanData (x y : ByteArray) :
    scan (x.data.toList.length + 1) (packaged x.data.toList) (packaged y.data.toList) =
      .ordering (compare x y) := by
  rw [scanBytes,← ByteArray.compare_data_data,Array.compare_eq_compare_toList]

abbrev view (u x : Spec.Term) :=
  ArrayEdit.view u (.app (.const ``ByteArray.data 0) x)

theorem projected {x : ByteArray} {z : Spec.Value}
    (bytes : Bytes.checkData c) (proj : ArrayOps.toList c.model) (limit : EnoughBytes c)
    (ca : Closed a) (cl : Closed l) (ret : Returns c l [] z) (shape : Buffer (Bytes.rep c) x z) :
    (ChunkRep (Bytes.rep c)).holds (packaged x.data.toList,s) (view a l) := by
  refine .inl ⟨_,none,Chunk.Layout.plain _,fun s => ?_⟩
  have ct : Closed (.app (.const ``ByteArray.data 0) l) := fun y d => by
    simp [Spec.subst,cl y d]
  simpa only [unpack,Array.toList_map] using
    ArrayEdit.project proj ca ct (Bytes.data (s := s) bytes limit cl ret shape)

def byteOrder : Binary
  | .bytes x, .bytes y => .ordering (compare x y)
  | _, _ => .stuck ``List.compareLex

theorem byteOrder_ok {u t : Spec.Term}
    (bytes : Bytes.checkData c) (proj : ArrayOps.toList c.model) (limit : EnoughBytes c)
    (ok : check c) (ca : Closed a) (cb : Closed b) (test : Orders c Bytes.byte b)
    (cu : Closed u) (ct : Closed t) (cl : Closed l) (cr : Closed r)
    (left : (BytesRep (Bytes.rep c)).holds (v,s) l)
    (right : (BytesRep (Bytes.rep c)).holds (w,s) r) :
    Holds c (byteOrder v w) (applied ``List.compareLex a b (view u l) (view t r)) := by
  rcases left with ⟨x,hx,_,_,rx,sx⟩|⟨why,hx⟩
  · change v = .bytes x at hx
    subst v
    rcases right with ⟨y,hy,_,_,ry,sy⟩|⟨why,hy⟩
    · change w = .bytes y at hy
      subst w
      rw [byteOrder,← scanData]
      apply correct ok ca cb test _ _ (projected (s := s) bytes proj limit cu cl rx sx)
        (projected bytes proj limit ct cr ry sy)
      · intro y d
        simp [view,ArrayEdit.view,Spec.subst,cu y d,cl y d]
      · intro y d
        simp [view,ArrayEdit.view,Spec.subst,ct y d,cr y d]
    · change w = .stuck why at hy
      subst w
      exact .inr ⟨_,rfl⟩
  · change v = .stuck why at hx
    subst v
    exact .inr ⟨_,rfl⟩

def asBytes : Value → Value
  | .str x => .bytes x.toUTF8
  | _ => .stuck ``List.compareLex

theorem asBytes_ok {n : Name} (ok : Bytes.checkString c n) (cl : Closed l)
    (h : (Utf8Rep (Bytes.rep c)).holds (v,s) l) :
    (BytesRep (Bytes.rep c)).holds (asBytes v,s) (.app (.const n 0) l) := by
  rcases h with ⟨x,hx,sz,_,ret,data⟩|⟨why,hx⟩
  · change v = .str x at hx
    subst v
    exact Bytes.string ok cl ret data sz
  · change v = .stuck why at hx
    subst v
    exact .inr ⟨_,rfl⟩

def stringOrder : Binary
  | .str x, .str y => .ordering (compare x y)
  | _, _ => .stuck ``List.compareLex

theorem stringOrder_eq (v w : Value) :
    stringOrder v w = byteOrder (asBytes v) (asBytes w) := by
  cases v <;> first | rfl | cases w <;> rfl

def lower (next : Lower env) : Lower env := fun Γ e ds => do
  match (dependent := true) e with
  -- Compare byte arrays directly when both operands are the lists of their bytes.
  | .app (.app (.app (.app (.const ``List.compareLex [_]) α) op)
      (.app (.app (.const ``Array.toList [_]) u) (.app (.const ``ByteArray.data []) l)))
      (.app (.app (.const ``Array.toList [_]) t) (.app (.const ``ByteArray.data []) r)) =>
    guard (Derive.fits 256 [op])
    let ⟨cmp⟩ ← comparator env Bytes.byte op
    if ok : check (context env) ∧ Bytes.checkData (context env) ∧ ArrayOps.toList (context env).model then
      return ← (do
        -- String order is the lexicographic order of the UTF-8 bytes.
        match (dependent := true) l, r with
        | .app (.const n []) a, .app (.const m []) b =>
          let stringView := fun k => k == ``String.toByteArray || k == ``String.toUTF8
          guard (stringView n && stringView m)
          if proj : Bytes.checkString (context env) n ∧ Bytes.checkString (context env) m then
            let x ← next Γ a ds
            let y ← next Γ b x.decls
            if h : x.data? = some .utf8 ∧ y.data? = some .utf8 then
              return .strictPair (A := .utf8) (B := .utf8) (R := ordering) ``List.compareLex stringOrder x y
                (x.data h.1) (y.data h.2) fun p ρ limit v w _ av bv => by
                  rw [stringOrder_eq]
                  exact result (byteOrder_ok (c := contextAt env p) ok.2.1 ok.2.2 limit ok.1
                    (ρ.read_closed α) (ρ.read_closed op) (cmp p ρ limit)
                    (ρ.read_closed u) (ρ.read_closed t)
                    (ρ.read_closed (.app (.const n []) a)) (ρ.read_closed (.app (.const m []) b))
                    (asBytes_ok (c := contextAt env p) proj.1 (ρ.read_closed a) av)
                    (asBytes_ok (c := contextAt env p) proj.2 (ρ.read_closed b) bv))
            else none
          else none
        | _, _ => none) <|> (do
        let x ← next Γ l ds
        let y ← next Γ r x.decls
        if h : x.data? = some .bytes ∧ y.data? = some .bytes then
          return .strictPair (A := .bytes) (B := .bytes) (R := ordering) ``List.compareLex byteOrder x y
            (x.data h.1) (y.data h.2) fun p ρ limit _ _ _ a b =>
              result (byteOrder_ok (c := contextAt env p) ok.2.1 ok.2.2 limit ok.1
                (ρ.read_closed α) (ρ.read_closed op) (cmp p ρ limit)
                (ρ.read_closed u) (ρ.read_closed t) (ρ.read_closed l) (ρ.read_closed r) a b)
        else none)
    else none
  | .app (.app (.app (.app (.const ``List.compareLex [_]) α) op) xs) ys =>
    guard (Derive.fits 256 [op])
    let x ← next Γ xs ds
    let y ← next Γ ys x.decls
    let ⟨t,hx⟩ ← x.list?
    let ⟨u,hy⟩ ← y.list?
    if eq : t = u then
      let ⟨cmp⟩ ← comparator env t op
      if ok : check (context env) then
        return .strictPair (B := .chunk t) (R := ordering) ``List.compareLex (scan (maxItems+1)) x y hx
          (eq.symm ▸ hy) fun p ρ limit _ _ _ l r =>
            result (correct (c := contextAt env p) ok (ρ.read_closed α) (ρ.read_closed op)
              (cmp p ρ limit) (ρ.read_closed xs) (ρ.read_closed ys) l r _)
      else none
    else none
  | _ => none

end Lean.Kernel.VM.Core.ListRule.Lex
