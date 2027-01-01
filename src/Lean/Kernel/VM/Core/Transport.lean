/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Std.Data.HashSet.Lemmas
import all Std.Data.HashMap.Basic
import Std.Data.DHashMap.Basic
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Compare
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Carrier
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Transport
import all Lean.Kernel.VM.Refinement.TransportRule
import all Lean.Kernel.VM.Spec

/-! Transport a compiled value only after comparing the endpoints. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement
open Refinement.Transport

variable {env : Decls} {Γ : List Slot}

-- Endpoint layouts depend on the source declarations, not the emitted program.
theorem sameScalar (env : Decls) (p : Program) (k : Nat) (ty : ScalarType) :
    comparable (contextAt env p) k ty = comparable (context env) k ty := by
  induction k generalizing ty with
  | zero => rfl
  | succ k ih =>
    cases ty <;> try rfl
    rw [comparable,comparable,ih]

mutual
theorem sameAggregate (env : Decls) (p : Program) (ty : ScalarType) :
    aggregate (contextAt env p) env ty = aggregate (context env) env ty := by
  cases ty <;> try rfl
  case record n tag fs =>
    rw [aggregate,aggregate]
    dsimp only
    rw [samePrefix env p fs]
  case family rows ps =>
    rw [aggregate,aggregate,samePrefix env p ps]
    rfl
  case wrap layer inner =>
    rw [aggregate,aggregate,sameScalar]
  case chunk elem =>
    rw [aggregate,aggregate,sameAggregate env p elem]
    rfl
  case quot elem =>
    rw [aggregate,aggregate,sameAggregate env p elem]
  case choice a b =>
    rw [aggregate,aggregate,sameAggregate env p a,sameAggregate env p b]
termination_by structural ty
theorem samePrefix (env : Decls) (p : Program) (ts : FieldTypes) (k : Nat) :
    dataPrefix (contextAt env p) env ts k = dataPrefix (context env) env ts k := by
  cases k with
  | zero => cases ts <;> rfl
  | succ k =>
    cases ts <;> try rfl
    case cons ty rest =>
      rw [dataPrefix,dataPrefix,sameAggregate env p ty,samePrefix env p rest]
termination_by structural ts
end

theorem canCompare (p : Program) {ty : ScalarType} (ok : CanCompare (context env) env ty) :
    CanCompare (contextAt env p) env ty := by
  rw [CanCompare,sameScalar,sameAggregate]
  exact ok

theorem usable (c : Refinement.Context) (p : Program) (out : MethodResult) :
    Usable (out.slot.rep c p) := by
  cases out with
  | data ty => exact ⟨ty.independent,ty.stuck _,ScalarType.notThunk⟩
  | more args out => exact ⟨fun _ _ _ h _ => h,Callback.blocked (.more args out) c p,fun h => h.1.1⟩

def typed {e ds} (x : Output env Γ e ds) : Option {ty // x.data? = some ty} :=
  match x.data? with
  | some ty => some ⟨ty,rfl⟩
  | none => none

-- Layouts for the same inductive can enumerate its constructors in
-- different orders. Always check the full layout after this lookup.
def firstTag : ScalarType → UInt64
  | .choice left _ => firstTag left
  | .record n .. => n.hash
  | _ => 0

-- Distinct nested products can share the same first constructor.
abbrev FieldsCache (env : Decls) :=
  Std.DHashMap ScalarType fun ty => PLift (aggregate (context env) env ty)

-- Check each constructor name once. The pairwise disjointness argument
-- is erased, including the traversal that defines distinct.
structure CheckedRows (env : Decls) (ty : ScalarType)
    (start : Std.HashSet Name) where
  names : Std.HashSet Name
  cache : FieldsCache env
  ok : aggregate (context env) env ty
  more : ∀ {n}, n ∈ start → n ∈ names
  fresh : ∀ {n}, n ∈ start → excludes n ty
  disjoint : ∀ {y}, (∀ {n}, n ∈ names → excludes n y) → distinct y ty

def field (env : Decls) (ty : ScalarType) (cache : FieldsCache env)
    (rows : Unit → Option (CheckedRows env ty {})) :
    Option {_m : FieldsCache env // aggregate (context env) env ty} := do
  if let some ⟨ok⟩ := cache.get? ty then return ⟨cache,ok⟩
  if ty matches .choice .. | .record .. then
    let x ← rows ()
    return ⟨x.cache.insert ty ⟨x.ok⟩,x.ok⟩
  if ok : aggregate (context env) env ty then
    return ⟨cache.insert ty ⟨ok⟩,ok⟩
  else none

mutual
def fieldsOk (env : Decls) (fs : FieldTypes) (k : Nat)
    (cache : FieldsCache env) :
    Option {_m : FieldsCache env // dataPrefix (context env) env fs k} := do
  match (dependent := true) fs,k with
  | _,0 => return ⟨cache,by simp [dataPrefix]⟩
  | .cons t ts,n+1 =>
    let ⟨cache,head⟩ ← field env t cache fun _ => checkRows env t {} cache
    let ⟨cache,tail⟩ ← fieldsOk env ts n cache
    return ⟨cache,by simp [dataPrefix,head,tail]⟩
  | _,_ => none

def checkRows (env : Decls) (ty : ScalarType) (start : Std.HashSet Name)
    (cache : FieldsCache env) :
    Option (CheckedRows env ty start) := do
  match (dependent := true) ty with
  | .record n tag fs =>
    if h : n ∉ start then
      let k := Spec.dataFields env n (Cases.count fs)
      let ⟨cache,ok⟩ ← fieldsOk env fs k cache
      return ⟨start.insert n,cache,by simpa [aggregate,context] using ok,by intro a m; simp [m],by
        intro a m
        simp only [excludes,bne_iff_ne]
        exact fun e => h (e ▸ m),by
        intro y all
        exact all (n := n) (by simp)⟩
    else none
  | .choice a b =>
    let x ← checkRows env a start cache
    let y ← checkRows env b x.names x.cache
    return ⟨y.names,y.cache,by
      simp only [aggregate,Bool.and_eq_true]
      exact ⟨⟨x.ok,y.ok⟩,x.disjoint y.fresh⟩,fun m => y.more (x.more m),by
      intro n m
      exact Bool.and_eq_true_iff.mpr ⟨x.fresh m,y.fresh (x.more m)⟩,by
      intro z all
      exact Bool.and_eq_true_iff.mpr ⟨x.disjoint fun m => all (y.more m),y.disjoint all⟩⟩
  | _ => none

end

def supported (env : Decls) (ty : ScalarType) :
    Option (PLift (CanCompare (context env) env ty)) := do
  if ty matches .choice .. | .record .. then
    let x ← checkRows env ty {} {}
    return ⟨by simp [CanCompare,x.ok]⟩
  else if ok : CanCompare (context env) env ty then return ⟨ok⟩
  else none

-- A concrete record can carry a list in constructor form. Widen it to
-- the packed layout used by structural comparison if necessary.
def endpoints (env : Decls) (Γ : List Slot) (α : Expr) (x y : ScalarType)
    (layouts : Layouts env := {}) :
    Option {ty : ScalarType // Widen x ty ∧ Widen y ty ∧ CanCompare (context env) env ty} := do
  -- Inserting the constructor into the existing layout avoids rebuilding
  -- each prefix of the sum when compiling the eliminator's transports.
  let joined : Option (Widen.Join x y) :=
    if (x matches .record ..) && (y matches .choice ..) then do
      let ⟨ty,r,l⟩ ← Widen.common y x
      return ⟨ty,l,r⟩
    else Widen.common x y
  let ⟨ty,l,r⟩ ← joined
  if ty matches .choice .. then
    if let some ⟨cached,h⟩ := layouts.compared[ty.layoutHash]? then
      if same : ty = cached then return ⟨ty,l,r,by rw [same]; exact h⟩
  if let some ⟨ok⟩ := supported env ty then return ⟨ty,l,r,ok⟩
  let .data target ← signatureOf? env Γ α (packLists := true) | none
  let ⟨out,inc,_⟩ ← Widen.common ty target
  if let some ⟨ok⟩ := supported env out then return ⟨out,l.trans inc,r.trans inc,ok⟩
  else none

structure Comparison (env : Decls) (x y : ScalarType) where
  target : ScalarType
  other : ScalarType
  left : Widen x target
  right : Widen y other
  ok : CanCompare (context env) env target
  align : ∀ c, Aligned c env target other

def matching (n : Name) : ScalarType → Option ScalarType
  | .choice l r => matching n l <|> matching n r
  | t@(.record m ..) => if m == n then some t else none
  | _ => none

-- Comparing a constructor against a sum needs a data check only for its
-- own row. Every other constructor fails the tag test before reading fields.
def onMatch (env : Decls) (n : Name) (i : Nat) (fs : FieldTypes)
    (row : ScalarType) (cast : Widen row (.record n i fs)) (y : ScalarType) :
    Option (PLift (∀ c, Aligned c env (.record n i fs) y)) := do
  match (dependent := true) y with
  | .choice a b =>
    let ⟨l⟩ ← onMatch env n i fs row cast a
    let ⟨r⟩ ← onMatch env n i fs row cast b
    return ⟨fun c {_ _ _ _ _ _} v w same => Or.elim w (fun h => l c v h same) (fun h => r c v h same)⟩
  | .record m j gs =>
    if ne : n ≠ m then return ⟨fun _ => disjoint ne⟩
    if eq : .record m j gs = row then
      return ⟨by rw [eq]; exact fun c {_ _ _ _ _ _} _ h _ => cast c _ _ h⟩
    else none
  | _ => none

def alignConstructor (env : Decls) (x y : ScalarType) :
    Option (Comparison env x y) := do
  let .record n .. := x | none
  guard (y matches .choice ..)
  let row ← matching n y
  let ⟨.record m tag fs,l,r⟩ ← Widen.common x row | none
  let ⟨aligned⟩ ← onMatch env m tag fs row r y
  let ⟨ok⟩ ← supported env (.record m tag fs)
  return ⟨.record m tag fs,y,l,.refl,ok,aligned⟩

def comparison (env : Decls) (Γ : List Slot) (α : Expr) (x y : ScalarType)
    (layouts : Layouts env) : Option (Comparison env x y) := do
  if let some ok := alignConstructor env x y then return ok
  let ⟨ty,l,r,ok⟩ ← endpoints env Γ α x y layouts
  return ⟨ty,ty,l,r,ok,fun _ {_ _ _ _ _ _} _ h _ => h⟩

def transportValue (next : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.app (.app (.const ``Eq.rec [l,k]) α) a) motive) m) b) pf => do
    if eq : Spec.hasEqRec env then
      if let some ok := proofTransport env α pf then
        let z ← next Γ m ds
        return z.expand fun ρ => eqRecMinor (α := ρ.read α) (a := ρ.read a) (motive := ρ.read motive)
          (b := ρ.read b) (pf := ρ.read pf) eq (ok.down ρ)
      -- In a constructor eliminator the impossible branches transport across
      -- distinct tags. Their minor premises can have different arities.
      if let some i := a.rawNatLit? then
        if let some j := b.rawNatLit? then guard (i == j)
      let endpoint := if α.isSort then Types.emit next 32 else next
      let x ← endpoint Γ a ds
      let y ← endpoint Γ b x.decls
      let ⟨tx,xData⟩ ← typed x
      let ⟨ty,yData⟩ ← typed y
      let ⟨target,_,left,right,ok,aligned⟩ ← comparison env Γ α tx ty y.decls.layouts
      -- Every arm of a dependent case split can compare the same sum.
      let layouts := if target matches .choice .. then
          { y.decls.layouts with compared := y.decls.layouts.compared.insert target.layoutHash ⟨target,ok⟩ }
        else y.decls.layouts
      let z ← next Γ m {y.decls with layouts}
      let decl : Decl := ⟨``Eq.rec,6,26,0,
        .prim (.general 6 26 (transport env)) .anonymous (.transport ⟨env,rfl⟩),false⟩
      let args : Array Code := #[.erased,x.code,.erased,z.code,y.code,.erased]
      return ⟨z.decls.push decl,.call z.decls.size args,z.result,
        x.grows.trans (y.grows.trans (z.grows.trans (.push decl))),by
          intro p view keep
          obtain ⟨lt,atIndex⟩ := keep.last
          have hz := (Extends.push decl).trans keep
          have hy := z.grows.trans hz
          have body := z.sound p view hz
          have call := Transport.code (us := [l,k]) (motive := motive) (α := α)
            (pf := pf) (r := m) (m := z.code) rfl eq (canCompare p ok)
            (aligned _) lt (by rw [atIndex])
            ⟨_,_,by rw [atIndex]⟩
            (left.code (x.data xData p view (y.grows.trans hy)))
            (right.code (y.data yData p view hy))
          exact ⟨body.plain,Transport.Call.step (xs := args) call (usable _ _ _) body.sound⟩⟩
    else none
  | e => do
    let ⟨.const ``Eq.rec [l,k],α :: a :: motive :: m :: b :: pf :: args,site⟩ := site e [] | none
    guard (!args.isEmpty)
    -- Pass extra operands to the minor before compiling it. A history operand
    -- need not be representable as an ordinary function argument.
    if eq : Spec.hasEqRec env then
      let expr := mkApp6 (.const ``Eq.rec [l,k]) α a motive (args.foldl Expr.app m) b pf
      let x ← next Γ expr ds
      return x.expand fun ρ => by
        have source : ρ.read e = apps (apps (.const ``Eq.rec 2)
            [ρ.read α,ρ.read a,ρ.read motive,ρ.read m,ρ.read b,ρ.read pf]) (args.map ρ.read) := site ρ
        have target : ρ.read expr = apps (.const ``Eq.rec 2)
            [ρ.read α,ρ.read a,ρ.read motive,apps (ρ.read m) (args.map ρ.read),ρ.read b,ρ.read pf] :=
          congrArg (fun t => apps (.const ``Eq.rec 2)
            [ρ.read α,ρ.read a,ρ.read motive,t,ρ.read b,ρ.read pf]) (readApps ρ m args)
        rw [source,target]
        exact Transport.applyMinor eq
    else none

end Lean.Kernel.VM.Core
