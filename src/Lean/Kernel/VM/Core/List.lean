/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.ListPrimitive
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.ListCopy
import all Lean.Kernel.VM.Refinement.Ternary
import all Lean.Kernel.VM.Refinement.Reverse
import all Lean.Kernel.VM.Refinement.Search
import all Lean.Kernel.VM.Refinement.Sum
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.FieldRules
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.ListSum
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.ArrayOps
import all Lean.Kernel.VM.Derive

/-! Compile list primitives on constructor lists and packed literals. -/

namespace Lean.Kernel.VM.Core
open Lean Derive Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {e : Expr}

def Output.list? (x : Output env Γ e ds) :
    Option { ty // ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      NatCode (contextAt env p) p Γ x.code e (.chunk ty) } :=
  match h : x.data? with
  | some (.chunk ty) => some ⟨ty, x.data h⟩
  | some (.list ty) => some ⟨ty, fun p view hp => (x.data h p view hp).asChunk⟩
  | _ => none

abbrev CheckLoop (env : Decls) (n : Name) (k : Nat) (op : Derive.Loop) :=
  Thunk (Decidable (Loop.detect? (context env).env (context env).limit n k = some op))

structure ListChecks (env : Decls) where
  sum : Thunk (Decidable (Sum.check (context env) = true)) := Thunk.mk fun _ => inferInstance
  find : Thunk (Decidable (SearchRule.FindRule.check (context env) = true)) := Thunk.mk fun _ => inferInstance
  reverse : Thunk (Decidable (Reverse.check (context env) = true)) := Thunk.mk fun _ => inferInstance
  append : CheckLoop env ``List.append 1 .append := Thunk.mk fun _ => inferInstance
  take : CheckLoop env ``List.take 1 .take := Thunk.mk fun _ => inferInstance
  drop : CheckLoop env ``List.drop 1 .drop := Thunk.mk fun _ => inferInstance
  length : CheckLoop env ``List.length 1 .length := Thunk.mk fun _ => inferInstance
  map : CheckLoop env ``List.map 2 .map := Thunk.mk fun _ => inferInstance
  any : CheckLoop env ``List.any 1 .any := Thunk.mk fun _ => inferInstance
  all : CheckLoop env ``List.all 1 .all := Thunk.mk fun _ => inferInstance
  filter : CheckLoop env ``List.filter 1 .filter := Thunk.mk fun _ => inferInstance
  filterMap : CheckLoop env ``List.filterMap 2 .filterMap := Thunk.mk fun _ => inferInstance
  foldl : CheckLoop env ``List.foldl 2 .foldl := Thunk.mk fun _ => inferInstance
  flatten : CheckLoop env ``List.flatten 1 .flatten := Thunk.mk fun _ => inferInstance
  replicate : Thunk (Decidable (ArrayOps.check (context env).model .replicate = true)) :=
    Thunk.mk fun _ => inferInstance
  method : Thunk (Decidable
      (Append.checkMethod (context env) ``List.instAppend ``List.append = true)) :=
    Thunk.mk fun _ => inferInstance

def appendLists
    (ok : Loop.detect? (context env).env (context env).limit ``List.append 1 = some .append)
    (next : Lower env) (u : Level) (α t z : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.app (.const ``List.append [u]) α) t) z) ds) := do
  let x ← next Γ t ds
  let y ← next Γ z x.decls
  let inputs := #[Code.erased,x.code,y.code]
  let grows := x.grows.trans y.grows
  match left : x.result, right : y.result with
  | .data (.emptyList elem), .data ty =>
    return .call ``List.append (.ternary 6 fun _ => Selector.append) rfl inputs ty
      y.decls grows fun p view keep link =>
        .nilIdentity ⟨link.bound,implements link⟩ (fun w => by cases w <;> rfl)
          (by obtain ⟨_,_,_,nil,_,_⟩ := Soundness.detect_ok (ctx := (contextAt env p).model) ok; exact nil)
          (x.raw left p view (y.grows.trans keep)) (y.raw right p view keep)
  | _,_ => pure ()
  match hx : x.data?, hy : y.data? with
  | some l, some r =>
    let ⟨result,a,b⟩ ← Widen.common l r
    match (dependent := true) result with
    | .list ty =>
      return .call ``List.append (.ternary 6 fun _ => Selector.append) rfl inputs (.list ty)
        y.decls grows fun p view keep link =>
          .listAppend ⟨link.bound,implements link⟩ ok
            (a.code (x.data hx p view (y.grows.trans keep))) (b.code (y.data hy p view keep))
    | .chunk ty =>
      return .call ``List.append (.ternary 6 fun _ => Selector.append) rfl inputs (.chunk ty)
        y.decls grows fun p view keep link =>
          .appendChunk ⟨link.bound,implements link⟩ ok
            (a.code (x.data hx p view (y.grows.trans keep))) (b.code (y.data hy p view keep))
    | .methods args out =>
      return .call ``List.append (.ternary 6 fun _ => Selector.append) rfl inputs (.methods args out)
        y.decls grows fun p view keep link =>
          .appendAs rfl (fun s why t => Widen.methodBlocked why s t) ⟨link.bound,implements link⟩ ok
            (a.code (x.data hx p view (y.grows.trans keep))) (b.code (y.data hy p view keep))
    | _ => none
  | _,_ => none

def packedType (ty : ScalarType) : Option {elem // Widen ty (.chunk elem)} :=
  match ty with
  | .list elem => some ⟨elem,Widen.refl.packed⟩
  | .emptyList elem => some ⟨elem,Widen.empty.trans Widen.refl.packed⟩
  | .chunk elem => some ⟨elem,Widen.refl⟩
  | _ => none

def lowerReverse (checks : ListChecks env) (next fallback : Lower env) (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) :=
  match e with
  | .app (.app (.app (.const ``List.reverseAux [u]) α) t) z => do
    let x ← next Γ t ds
    if !(x.data? matches some (.emptyList _) | some (.list _) | some (.chunk _)) then
      return ← x.bindFirst fallback (.app (.const ``List.reverseAux [u]) α) z
    let y ← next Γ z x.decls
    let general := fun _ : Unit => do
      let out ← y.bindLast fallback (.app (.app (.const ``List.reverseAux [u]) α) t)
      return {out with grows := x.grows.trans out.grows}
    match left : x.result, right : y.result with
    | .data (.emptyList _), .data ty =>
      if ok : Reverse.nilCheck (context env) then
        return .call ``List.reverseAux (.ternary 6 fun _ => reverse) rfl #[.erased,x.code,y.code]
          ty y.decls (x.grows.trans y.grows) fun p view keep link =>
            .nilIdentity ⟨link.bound,implements link⟩ (fun w => by cases w <;> rfl)
              (of_decide_eq_true ok)
              (x.raw left p view (y.grows.trans keep)) (y.raw right p view keep)
    | _,_ => pure ()
    if let .isTrue ok := checks.reverse.get then
      match left : x.data?, right : y.data? with
      | some a, some b =>
        let some ⟨ty,l,r⟩ := Widen.common a b | general ()
        let some ⟨elem,packed⟩ := packedType ty | general ()
        return .call ``List.reverseAux (.ternary 6 fun _ => reverse) rfl #[.erased,x.code,y.code]
          (.chunk elem) y.decls (x.grows.trans y.grows) fun p view keep link =>
            .listReverse ⟨link.bound,implements link⟩ ok
              ((l.trans packed).code (x.data left p view (y.grows.trans keep)))
              ((r.trans packed).code (y.data right p view keep))
      | _,_ => general ()
    else general ()
  | _ => fallback Γ _ ds

structure Copies (env : Decls) (src : Expr) where
  count : Expr
  elem : Expr
  uniform : ∀ p : Program, Sum.Uniform (contextAt env p) src count elem

def copies? (checks : ListChecks env) : (src : Expr) → Option (Copies env src)
  | .app (.app (.app (.const ``List.replicate [_]) _) n) x => do
    let .isTrue ok := checks.replicate.get | none
    return ⟨n,x,fun _ => .replicate ok⟩
  | .app (.app (.app (.app (.const ``List.map [_,_]) _) _) f) xs => do
    let r ← copies? checks xs
    let .isTrue ok := checks.map.get | none
    return ⟨r.count,.app f r.elem,fun p => (r.uniform p).map ok⟩
  | _ => none

def repeatedSum (checks : ListChecks env) (next : Lower env)
    (ok : Sum.check (context env)) (u v : Level) (t : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (Sum.expr t u v) ds) := do
  let r ← copies? checks t
  let count ← next Γ r.count ds
  -- The successor arm sees the predecessor and the saved count.
  let shift ← Cases.weaken r.elem 2
  let value ← next (.ignored :: .value .nat :: Γ) shift.expr count.decls
  if h : count.data? = some .nat ∧ value.data? = some .nat then
    let mul := Scalar.binary fun x y => Scalar.num (x*y)
    let link := value.decls.intern (.builtin ``Nat.mul) (nativeDecl ``Nat.mul mul) rfl
    return .scalar link.table (Sum.guarded Γ.length link.id count.code value.code) .nat
      (count.grows.trans (value.grows.trans link.grows)) fun p fields keep => by
        obtain ⟨bound,index⟩ := link.atIndex keep
        have before := link.grows.trans keep
        obtain ⟨origin,_,eq⟩ := native_eq (n := ``Nat.mul) (op := mul) rfl
        exact Sum.product ok (r.uniform p) (.ofFields fields) bound ⟨``Nat.mul,origin,by rw [index]; exact eq⟩
          (count.data h.1 p fields (value.grows.trans before)) shift (value.data h.2 p fields before)
  else none

-- An empty input needs only the zero and nil equations. Keep the
-- compiled list if the full recursion check fails.
def lowerDrop (checks : ListChecks env) (next fallback : Lower env) : Lower env :=
    fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``List.drop [u]) α) n) xs => do
    let y ← next Γ xs ds
    let general := fun _ : Unit => y.bindLast fallback (.app (.app (.const ``List.drop [u]) α) n)
    match impl : builtin? ``List.drop with
    | none => general ()
    | some prim =>
      match h : y.result with
      | .data (.emptyList ty) =>
        if ok : nilDropCheck (context env) then
          let x ← next Γ n y.decls
          if nat : x.data? = some .nat then
            return .call ``List.drop prim impl #[.erased,x.code,y.code]
              (.emptyList ty) x.decls (y.grows.trans x.grows) fun p view keep link =>
                .nilDrop (link.general (by nofun) (by decide) rfl) ok
                  (x.data nat p view keep) (y.raw h p view (x.grows.trans keep))
          else failure
      | _ => pure ()
      let .isTrue ok := checks.drop.get | general ()
      let x ← next Γ n y.decls
      if nat : x.data? = some .nat then
        match kind : y.data? with
        | some (.list ty) =>
          return .call ``List.drop prim impl #[.erased,x.code,y.code]
            (.list ty) x.decls (y.grows.trans x.grows) fun p view keep link =>
              .listDrop (link.general (by nofun) (by decide) rfl) ok
                (x.data nat p view keep) (y.data kind p view (x.grows.trans keep))
        | some (.chunk ty) =>
          return .call ``List.drop prim impl #[.erased,x.code,y.code]
            (.chunk ty) x.decls (y.grows.trans x.grows) fun p view keep link =>
              .dropChunk (link.general (by nofun) (by decide) rfl) ok
                (x.data nat p view keep) (y.data kind p view (x.grows.trans keep))
        | _ => none
      else none
  | e => fallback Γ e ds

-- A failed rule check must leave the application to ordinary compilation.
-- Commit to the emitter before compiling operands so a failure cannot
-- retry the same subtree at every enclosing call.
def selectList (checks : ListChecks env) (next : Lower env) (e : Expr) : Option (Emitter env e) :=
  match e with
  | .app (.app (.app (.const ``List.append [u]) α) t) z => do
    let .isTrue ok := checks.append.get | none
    return fun _ ds => appendLists ok next u α t z ds
  | .app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend [_,_,_]) _) _) _)
      (.app (.app (.const ``instHAppendOfAppend [_]) _) (.app (.const ``List.instAppend [u]) α)))
      t) z => do
    let .isTrue ok := checks.method.get | none
    let .isTrue law := checks.append.get | none
    return fun Γ ds => do
      let x ← appendLists (Γ := Γ) law next u α t z ds
      match hx : x.result with
      | .data ty =>
        return .scalar x.decls x.code ty x.grows fun p view keep =>
          .listHAppend ok (x.raw hx p view keep)
      | .more .. => none
  | .app (.app (.app (.const ``List.take [_]) _) n) xs => do
    let .isTrue ok := checks.take.get | none
    return fun Γ ds => do
      let x ← next Γ n ds
      let y ← next Γ xs x.decls
      if nat : x.data? = some .nat then
        match h : y.result with
        | .data (.emptyList ty) =>
          return .call ``List.take (.ternary 6 fun _ => takeList) rfl #[.erased,x.code,y.code]
            (.emptyList ty) y.decls (x.grows.trans y.grows) fun p view keep link =>
              .nilTake ⟨link.bound,implements link⟩ ok
                (x.data nat p view (y.grows.trans keep)) (y.raw h p view keep)
        | _ => pure ()
        match kind : y.data? with
        | some (.list ty) =>
          return .call ``List.take (.ternary 6 fun _ => takeList) rfl #[.erased,x.code,y.code]
            (.list ty) y.decls (x.grows.trans y.grows) fun p view keep link =>
              .listTake ⟨link.bound,implements link⟩ ok
                (x.data nat p view (y.grows.trans keep)) (y.data kind p view keep)
        | some (.chunk ty) =>
          return .call ``List.take (.ternary 6 fun _ => takeList) rfl #[.erased,x.code,y.code]
            (.chunk ty) y.decls (x.grows.trans y.grows) fun p view keep link =>
              .takeChunk ⟨link.bound,implements link⟩ ok
                (x.data nat p view (y.grows.trans keep)) (y.data kind p view keep)
        | _ => none
      else none
  | .app (.app (.app (.app (.const ``List.sum [u]) (.const ``Nat []))
      (.const ``instAddNat [])) (.app (.app (.const ``Zero.ofOfNat0 [v]) (.const ``Nat []))
        (.app (.const ``instOfNatNat []) (.lit (.natVal 0))))) t => do
    let .isTrue ok := checks.sum.get | none
    return fun Γ ds => do
      if let some prod := repeatedSum (Γ := Γ) checks next ok u v t ds then return prod
      let x ← next Γ t ds
      let ⟨.nat,src⟩ ← x.list? | none
      let decl : Decl := ⟨``List.sum,1,1,0,.prim ListSum.prim .anonymous .sum,false⟩
      return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) .nat
        (x.grows.trans (.push decl)) fun p view keep => by
          obtain ⟨lt,atIndex⟩ := keep.last
          exact Sum.code (u := u) (w := v) ok lt ⟨_,_,by rw [atIndex]⟩
            (src p view ((Extends.push decl).trans keep))
  | .app (.app (.const ``List.length [_]) _) t => do
    let .isTrue ok := checks.length.get | none
    return fun Γ ds => do
      let x ← next Γ t ds
      let ⟨_, src⟩ ← x.list?
      match h : builtin? ``List.length with
      | some op =>
        return .call ``List.length op h #[.erased,x.code] .nat x.decls x.grows fun p view hp link =>
          .listLength (link.general (by nofun) (by decide) rfl) ok (src p view hp)
      | none => none
  | .app (.app (.app (.const ``List.replicate [_]) _) n) t => do
    let .isTrue ok := checks.replicate.get | none
    return fun Γ ds => do
      let x ← next Γ n ds
      let y ← next Γ t x.decls
      if count : x.data? = some .nat then
        match kind : y.data?, h : builtin? ``List.replicate with
        | some ty, some op =>
          return .call ``List.replicate op h #[.erased,x.code,y.code] (.list ty) y.decls
            (x.grows.trans y.grows) fun p view hp link =>
              .listReplicate (link.general (by nofun) (by decide) rfl) ok
                (x.data count p view (y.grows.trans hp)) (y.data kind p view hp)
        | _, _ => none
      else none
  | _ => none

def listView : (ty : ScalarType) →
    Option {elem : ScalarType // ∀ {c x s l}, (ty.rep c).holds (x,s) l →
      (ChunkRep (elem.rep c)).holds (x,s) l}
  | .list elem => some ⟨elem,fun h => h.imp_left fun ⟨vs,eq,sp⟩ =>
      ⟨vs,none,eq.symm ▸ Chunk.Layout.plain vs,sp⟩⟩
  | .chunk elem => some ⟨elem,fun h => h⟩
  | .bottom => some ⟨.bottom,fun h => .inr h⟩
  | _ => none

end Lean.Kernel.VM.Core
