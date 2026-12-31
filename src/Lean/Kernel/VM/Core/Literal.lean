/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.Prefix
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Literal
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.ChunkCode
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.ListValue
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays

/-! Compile the elements of a list or array literal into one instruction. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {source : Expr}

namespace Table

def fields : Nat → FieldTypes
  | 0 => .nil
  | k+1 => .cons .nat (fields k)

structure Layout (env : Decls) where
  nums : Numerals env
  name : Name
  info : ConstructorVal
  lookup : env.find? name = some (.ctorInfo info)
  arity : info.levelParams.length = 0
  params : info.numParams = 0
  prim : Spec.primitive? env 134217728 name 0 = none

def Layout.ty (l : Layout env) : ScalarType :=
  .record l.name l.info.cidx (fields l.info.numFields)

-- Read fields from right to left. The constructor lookup is shared by all rows.
def row (l : @& Layout env) (e : @& Expr) :
    Option {v : Value // ∀ p : Program, Packed.Cell (contextAt env p) l.ty v e} :=
  go l.info.numFields e [] (by simp) (fun _ _ => ⟨[],rfl,rfl,.nil⟩)
where
  go (k : Nat) (t : @& Expr) (vs : List Value)
      (count : k + vs.length = l.info.numFields)
      (ok : ∀ (p : Program) (ρ : Locals), ∃ us, ρ.read e = apps (ρ.read t) us ∧
        us.length = vs.length ∧
        RecordFields (contextAt env p) ((fields vs.length).reps (contextAt env p)) vs us) :
      Option {v : Value // ∀ p : Program, Packed.Cell (contextAt env p) l.ty v e} :=
    match k,t with
    | 0, .const n [] =>
      if h : n = l.name then
        some ⟨.ctor l.name l.info.cidx vs.toArray,fun p ρ _ => by
          obtain ⟨us,site,size,stored⟩ := ok p ρ
          rw [Nat.zero_add] at count
          refine .inl ⟨_,rfl,us,?_,?_⟩
          · rw [site,h]
            exact Returns.ctor (params := []) (fields := us) l.prim l.lookup l.arity
              l.params.symm (size.trans count)
          · rw [List.toList_toArray,← count]
            exact stored⟩
      else none
    | k+1, .app f a => do
      let ⟨n,h,ret⟩ ← Prefix.number l.nums a
      go k f (.nat n :: vs)
        (by simp only [List.length_cons]; omega) fun p ρ => by
          obtain ⟨us,site,size,stored⟩ := ok p ρ
          refine ⟨ρ.read a :: us,site,by simp [size],?_⟩
          exact .cons (ρ.read_closed a) (fun _ => .inl ⟨n,rfl,h,ret ρ⟩) stored
    | _,_ => none

def collect (l : @& Layout env) (e : @& Expr) (xs : Array Value)
    (before : ∀ p : Program, ∀ more, Packed.Elements (Packed.Cell (contextAt env p)) l.ty more e →
      Packed.Elements (Packed.Cell (contextAt env p)) l.ty (xs.toList ++ more) source) :
    Option {vs : Array Value // ∀ p : Program,
      Packed.Elements (Packed.Cell (contextAt env p)) l.ty vs.toList source} :=
  match e with
  | .app (.const ``List.nil [_]) _ =>
    some ⟨xs,fun p => by simpa using before p [] .nil⟩
  | .app (.app (.app (.const ``List.cons [_]) _) a) tail => do
    let ⟨v,hv⟩ ← row l a
    collect l tail (xs.push v) fun p _ rest => by
      rw [Array.toList_push,List.append_assoc,List.singleton_append]
      exact before p _ (.cons (hv p) rest)
  | _ => none

structure Values (env : Decls) (e : Expr) where
  ty : ScalarType
  data : Array Value
  valid : ∀ p : Program, Packed.Elements (Packed.Cell (contextAt env p)) ty data.toList e

def values (std : Option (PLift (Numerals env))) (e : @& Expr) : Option (Values env e) := do
  let .app (.app (.app (.const ``List.cons [_]) _) a) _ := e | none
  let .app (.app _ b) c := a | none
  let some ⟨std⟩ := std | none
  guard ((Prefix.number std b).isSome && (Prefix.number std c).isSome)
  let .const n [] := a.getAppFn | none
  match lookup : env.find? n with
  | some (.ctorInfo info) =>
    if h : info.levelParams.length = 0 ∧ info.numParams = 0 ∧
        (Spec.primitive? env 134217728 n 0).isNone then
      guard (info.numFields ≤ 32 && ctorMask env info a info.numFields == (1 <<< info.numFields) - 1)
      let l : Layout env := ⟨std,n,info,lookup,h.1,h.2.1,Option.isNone_iff_eq_none.mp h.2.2⟩
      let ⟨xs,valid⟩ ← collect (source := e) l e #[] (fun _ _ rest => rest)
      return ⟨l.ty,xs,valid⟩
    else none
  | _ => none

def load (ds : DeclBuffer env) (ty : ScalarType) (v : Value)
    (ok : ∀ p : Program, Packed.Cell (contextAt env p) ty v source) : Output env Γ source ds :=
  let decl : Decl := ⟨.anonymous,0,0,0,.prim (.general 0 0 fun _ => v),false⟩
  .scalar (ds.push decl) (.call ds.size #[]) ty (.push decl) fun p _ keep => by
    obtain ⟨lt,atIndex⟩ := keep.last
    exact Packed.load (f := fun _ => v) ⟨lt,by rw [atIndex]⟩ ⟨_,_,by rw [atIndex]⟩ rfl (ok p)

end Table


structure Cells (env : Decls) (Γ : List Slot) (ds : DeclBuffer env) (source : Expr) where
  decls : DeclBuffer env
  codes : Array Code
  ty : ScalarType
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Packed.Elements (Packed.Compiled (contextAt env p) p Γ) ty codes.toList source

-- Consecutive constructor terms can reuse the previous element's dispatch.
def element (next : Lower env) (ty : ScalarType) : Lower env := fun Γ e ds => do
  if e.approxDepth < 6 then return ← next Γ e ds
  let .record n _ fields := ty | next Γ e ds
  -- Keep small closed records on the path that shares their fields together.
  if e.approxDepth < 16 && !e.hasLooseBVars && (fields matches .cons _ (.cons _ _)) then
    return ← next Γ e ds
  if !e.isAppOf n then return ← next Γ e ds
  let ⟨.const head us,args,shape⟩ := site e [] | next Γ e ds
  match h : env.find? head with
  | some (.ctorInfo _) => constructor (Γ := Γ) (k := us.length) next h args shape ds
  | _ => next Γ e ds

-- Carry an implication for the unvisited suffix so no stack is needed for the spine.
-- Only a layout mismatch can use the general constructor rule. If lowering
-- an operand fails, each enclosing constructor must propagate that failure.
def collect {α : Type} (finish : Cells env Γ ds source → Option α)
    (fallback : Unit → Option α) (next : Lower env) (ty : ScalarType) (e : @& Expr)
    (table : DeclBuffer env) (codes : Array Code) (grows : Extends ds table)
    (before : ∀ p : Program, HasFields p → Extends table (linked p) → ∀ dst, Widen ty dst → ∀ more,
      Packed.Elements (Packed.Compiled (contextAt env p) p Γ) dst more e →
      Packed.Elements (Packed.Compiled (contextAt env p) p Γ) dst (codes.toList ++ more) source) :
    Option α :=
  match e with
  | .app (.const ``List.nil [_]) _ =>
    finish ⟨table, codes, ty, grows, fun p view h => by simpa using before p view h ty .refl [] .nil⟩
  | .app (.app (.app (.const ``List.cons [_]) _) a) tail => do
    let x ← item (element next ty) Γ a table
    match kind : x.data? with
    | some elem =>
      let some ⟨out,l,r⟩ := Widen.common ty elem | fallback ()
      collect finish fallback next out tail x.decls (codes.push x.code) (grows.trans x.grows) fun p view h dst w more rest => by
        rw [Array.toList_push, List.append_assoc, List.singleton_append]
        exact before p view (x.grows.trans h) dst (l.trans w) _ (.cons ((r.trans w).code (x.data kind p view h)) rest)
    | none => fallback ()
  | _ => fallback ()

def cells (next : Lower env) (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) :
    Option (Cells env Γ ds e) :=
  match e with
  | .app (.const ``List.nil [_]) a =>
    let (layouts,ty) := elementType env Γ a ds.layouts
    some ⟨{ds with layouts}, #[], ty, .refl, fun _ _ _ => .nil⟩
  | .app (.app (.app (.const ``List.cons [_]) _) a) tail => do
    let x ← next Γ a ds
    match kind : x.data? with
    | some ty =>
      collect some (fun _ => none) next ty tail x.decls #[x.code] x.grows fun p view h _ w _ rest =>
        .cons (w.code (x.data kind p view h)) rest
    | none => none
  | _ => none

-- Closures in one list share the same calling convention.
def collectMethods (fallback : Unit → Option (Output env Γ source ds))
    (next : Lower env) (args : FieldTypes) (out : MethodResult)
    (ok : Packed.checkList (context env)) (e : @& Expr)
    (table : DeclBuffer env) (codes : Array Code) (grows : Extends ds table)
    (before : ∀ p : Program, HasFields p → Extends table (linked p) → ∀ more,
      Packed.Elements (Packed.Operand (contextAt env p) p Γ) (.method args out) more e →
      Packed.Elements (Packed.Operand (contextAt env p) p Γ) (.method args out) (codes.toList ++ more) source) :
    Option (Output env Γ source ds) :=
  match e with
  | .app (.const ``List.nil [_]) _ =>
    some (.scalar table (.list codes) (.methods args out) grows fun p view h =>
      Packed.methods rfl ok (by simpa using before p view h [] .nil))
  | .app (.app (.app (.const ``List.cons [_]) _) a) tail => do
    let x ← item next Γ a table
    if kind : x.result = .more args out then
      collectMethods fallback next args out ok tail x.decls (codes.push x.code) (grows.trans x.grows) fun p view h more rest => by
        rw [Array.toList_push, List.append_assoc, List.singleton_append]
        have head := x.sound p view h
        rw [kind] at head
        exact before p view (x.grows.trans h) _ (.cons head rest)
    else fallback ()
  | _ => fallback ()

-- Long literals use let-bound tails. Avoid compiling the prefix twice in this case.
def endsInNil : (@& Expr) → Bool
  | .app (.const ``List.nil [_]) _ => true
  | .app (.app (.app (.const ``List.cons [_]) _) _) tail => endsInNil tail
  | _ => false

def push (v w : Value) :=
  if let .stuck _ := w then w else Value.ctor ``List.cons 1 #[v,w]

abbrev PackedListCheck (env : Decls) :=
  Thunk (Decidable (Packed.checkList (context env) = true))

def cons (check : PackedListCheck env) (next fallback : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.const ``List.cons [u]) α) a) xs => do
    if let .isTrue ok := check.get then
      let x ← item next Γ a ds
      if x.data?.isNone then return ← fallback Γ _ ds
      let y ← next Γ xs x.decls
      let general := fun _ : Unit => do
        let z ← y.bindLast fallback (.app (.app (.const ``List.cons [u]) α) a)
        return { z with grows := x.grows.trans z.grows }
      match first : x.data?, rest : y.data? with
      | some l, some (.list r) =>
        let some ⟨ty,wl,wr⟩ := Widen.common l r | general ()
        return .strictPair (A := ty) (B := .list ty) (R := .list ty) ``List.cons push x y
          (fun p h keep => wl.code (x.data first p h keep))
          (fun p h keep => wr.list.code (y.data rest p h keep)) fun p ρ _ v w s head tail => by
            rcases tail with ⟨vs,eq,rest⟩|⟨why,eq⟩
            · change w = packList vs at eq
              subst w
              exact .inl ⟨v::vs,by cases vs <;> rfl,Packed.cons (c := contextAt env p) (a := α) ok
                (ScalarType.restate head) rest⟩
            · change w = .stuck why at eq
              subst w
              exact .inr ⟨_,rfl⟩
      | some l, some (.chunk r) =>
        let some ⟨ty,wl,wr⟩ := Widen.common l r | general ()
        let f := fun v w => Value.ctor ``List.cons 1 #[v,w]
        return .strictPair (A := ty) (B := .chunk ty) (R := .chunk ty) ``List.cons f x y
          (fun p h keep => wl.code (x.data first p h keep))
          (fun p h keep => wr.chunk.code (y.data rest p h keep)) fun p ρ _ v w s head tail => by
            obtain ⟨vs,r,layout,cells⟩ := Chunk.expose (ty := ty) tail
            refine .inl ⟨v::vs,r,.cons rfl layout,fun u => ?_⟩
            simp only [Packed.checkList,Bool.and_eq_true,decide_eq_true_eq] at ok
            refine .cons (ScalarType.restate head u) (ρ.read_closed a) (ρ.read_closed xs) ?_ (cells u)
            exact Kernel.VM.Soundness.run_ok (ctx := (contextAt env p).model) (c := [])
              (Packed.closed ρ α a xs) (by simp [Kernel.VM.Soundness.holds]) ok.2 ⟨0,fun _ _ => rfl⟩
      | _,_ => general ()
    else fallback Γ _ ds
  | _ => fallback Γ _ ds

def listLiteral (next fallback : Lower env) (ok : Packed.checkList (context env)) : Lower env :=
    fun Γ e ds =>
  match e with
  | .app (.const ``List.nil [_]) a =>
    let (layouts,ty) := cachedLiteral env Γ a ds.layouts
    let ds := { ds with layouts }
    match ty.getD (.data .bottom) with
    | .more args out =>
      some (.scalar ds (.list #[]) (.methods args out) .refl fun _ _ _ => Packed.methods rfl ok .nil)
    | .data ty => some (.scalar ds (.list #[]) (.emptyList ty) .refl fun _ _ _ => Packed.knownNil ok)
  | .app (.app (.app (.const ``List.cons [_]) _) a) tail => do
    let x ← item next Γ a ds
    match kind : x.result with
    | .data elem =>
      collect (Γ := Γ)
        (fun y => some (.scalar y.decls (.list y.codes) (.list y.ty) y.grows fun p view h =>
          Packed.list ok (y.valid p view h))) (fun _ => fallback Γ _ ds)
        next elem tail x.decls #[x.code] x.grows fun p view h _ w _ rest =>
          .cons (w.code (x.raw kind p view h)) rest
    | .more args out =>
      collectMethods (fun _ => fallback Γ _ ds) next args out ok tail x.decls #[x.code] x.grows fun p view h _ rest => by
        have head := x.sound p view h
        rw [kind] at head
        exact .cons head rest
  | _ => fallback Γ _ ds

def lowerLiteral (std : Option (PLift (Numerals env))) (check : PackedListCheck env)
    (next fallback : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.const n [_]) _) t => do
    guard (n == ``List.toArray || n == ``Array.mk)
    if let some vs := Table.values std t then
      if let .isTrue ok := check.get then
        if h : vs.data.size ≤ maxItems ∧ Packed.checkArray (context env) n then
          return Table.load ds (.array vs.ty) (.array vs.data) fun p _ =>
            Packed.array h.2 ((vs.valid p).values ok) h.1
    let x ← cells (shareField next) Γ t ds
    let .isTrue valid := check.get | none
    if ok : x.codes.size ≤ maxItems ∧ Packed.checkArray (context env) n then
      return .scalar x.decls (.array x.codes) (.array x.ty) x.grows fun p view h =>
        Packed.build ok.2 valid (x.valid p view h) ok.1
    else none
  | e => do
    if let some vs := Table.values std e then
      if let .isTrue ok := check.get then
        return Table.load ds (.list vs.ty) (packList vs.data.toList) fun p _ _ =>
          .inl ⟨vs.data.toList,rfl,(vs.valid p).values ok⟩
    if !endsInNil e then return ← cons check next fallback Γ _ ds
    if let .isTrue ok := check.get then listLiteral (shareField next) fallback ok Γ e ds
    else fallback Γ _ ds

end Lean.Kernel.VM.Core
