/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Basic
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Word
import all Lean.Kernel.VM.Refinement.WordRules
import all Lean.Kernel.VM.Refinement.WordRange
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.RangeCode
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.RangeRules
import all Lean.Kernel.VM.Refinement.ForallFin
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.DecisionResult
import all Lean.Kernel.VM.Refinement.Link

/-! Compile bounded predicates to VM loops. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot}

structure Predicate (env : Decls) (Γ : List Slot) (e : Expr)
    (args : FieldTypes) (out : ScalarType) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  code : Code
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Callback (contextAt env p) p Γ code e args out

def inferPredicate (next : Lower env) (e : Expr) (args : FieldTypes)
    (ds : DeclBuffer env) : Option ((out : ScalarType) × Predicate env Γ e args out ds) := do
  let n := Cases.count args
  match eq : Callback.strip n e with
  | none =>
    let f ← next Γ e ds
    let .more _ (.data out) := f.result | none
    if ty : f.result = .more args (.data out) then
      return ⟨out, f.decls,f.code,f.grows,fun p view keep => by
        have h := f.sound p view keep
        rw [ty] at h
        constructor
        intro env ρ limit slots d s valid live
        have v := h.sound limit slots d s valid live
        exact ⟨v.1.1,v.2⟩⟩
    else none
  | some body =>
    let x ← next (Cases.frame Γ args) body ds
    if h : n ≠ 0 then
      match result : x.data? with
      | some ty => return ⟨ty, x.decls,.lam n x.code,x.grows,fun p view keep =>
          Callback.lambda rfl h eq (x.data result p view keep)⟩
      | none => none
    else none

def predicate (next : Lower env) (e : Expr) (args : FieldTypes)
    (out : ScalarType) (ds : DeclBuffer env) : Option (Predicate env Γ e args out ds) := do
  let ⟨ty, f⟩ ← inferPredicate (Γ := Γ) next e args ds
  if h : ty = out then return h ▸ f else none

theorem liftLoop {b : Bool} (p : Program) (ok : ForallFin.Loop (context env) b) :
    ForallFin.Loop (contextAt env p) b := by
  obtain ⟨gl,gs,r⟩ := ok.equations
  exact ⟨⟨gl,gs,⟨r.start, r.split, r.loop, r.closedLoop, r.closedSplit, r.fixedLoop,
    r.fixedSplit, r.combine, r.lit, r.inc, r.halfRule, r.restRule, r.addRule⟩⟩,ok.start,ok.depth⟩

theorem liftValid (p : Program) (ok : ForallFin.Valid (context env)) :
    ForallFin.Valid (contextAt env p) :=
  ⟨liftLoop p ok.toLoop,ok.decide,ok.decision,ok.fin,ok.boolEq,ok.entry⟩

structure RangeChecks (env : Decls) where
  fin : Thunk (Option (PLift (ForallFin.Valid (context env)))) :=
    Thunk.mk fun _ => ForallFin.check (context env)
  word : Thunk (Option (PLift (∃ g, ForallWord.Rules (context env) g ∧ Word.checkNat (context env)))) :=
    Thunk.mk fun _ => do
      let ⟨g,h⟩ ← ForallWord.check (context env)
      if ok : Word.checkNat (context env) then return ⟨⟨g,h,ok⟩⟩ else none
  allLT : Thunk (Option (PLift (ForallFin.Loop (context env) false))) :=
    Thunk.mk fun _ => ForallFin.checkLoop (context env) false
  anyLT : Thunk (Option (PLift (ForallFin.Loop (context env) true))) :=
    Thunk.mk fun _ => ForallFin.checkLoop (context env) true

def RangeChecks.loop (lib : RangeChecks env) :
    (halt : Bool) → Option (PLift (ForallFin.Loop (context env) halt))
  | false => lib.allLT.get
  | true => lib.anyLT.get

def natRange (lib : RangeChecks env) (next : Lower env) (halt : Bool) (a fn : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const (Ranges.source halt) []) a) fn) ds) := do
  let len ← next Γ a ds
  let f ← predicate (Γ := Γ) next fn ForallFin.natArgs .bool len.decls
  let ok ← lib.loop halt
  if hl : len.data? = some .nat then
    let d : Decl := ⟨Ranges.source halt, 2, 0, 0,
      .body (.all (ForallFin.natMode halt) (.var 0) (.var 1)), false⟩
    return .scalar (f.decls.push d) (.call f.decls.size #[len.code,f.code]) .bool
      ((len.grows.trans f.grows).trans (.push d)) fun p view keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        have tail := (Extends.push d).trans keep
        exact .allLT (liftLoop p ok.down) lt (by rw [atIndex]) (by rw [atIndex])
          (len.data hl p view (f.grows.trans tail)) (f.valid p view tail)
  else none

def quantified (next : Lower env) (name : Name) (mode : RangeMode)
    (args : FieldTypes) (a prop inst : Expr) (ds : DeclBuffer env)
    (ok : ∀ p : Program, ForallRule (contextAt env p) p name mode args) :
    Option (Output env Γ (.app (.app (.app (.const name []) a) prop) inst) ds) := do
  let len ← next Γ a ds
  let len := if name == ``BitVec.instDecidableForallBitVec then len.guardNat? env.maxExponent? else len
  let f ← predicate (Γ := Γ) next inst args Integer.decision len.decls
  if hl : len.data? = some .nat then
    let d : Decl := ⟨name,3,0,0,.body (.all mode (.var 0) (.var 2)),false⟩
    return .scalar (f.decls.push d) (.call f.decls.size #[len.code,.erased,f.code])
      Integer.decision ((len.grows.trans f.grows).trans (.push d)) fun p view keep => by
        obtain ⟨lt,atIndex⟩ := keep.last
        have tail := (Extends.push d).trans keep
        exact .forallDecision (ok p) lt (by rw [atIndex]) (by rw [atIndex])
          (len.data hl p view (f.grows.trans tail)) (f.valid p view tail)
  else none

theorem liftWord (p : Program) {g} (r : ForallWord.Rules (context env) g) :
    ForallWord.Rules (contextAt env p) g :=
  ⟨⟨r.first.empty,r.first.next⟩,⟨r.rest.empty,r.rest.next⟩,r.fixed,r.base,r.cons,r.and,
    r.decide,r.decision⟩

def lowerRange (lib : Thunk (RangeChecks env)) (next : Lower env) : Lower env := fun _ e ds =>
  match e with
  | .app (.app (.const ``Nat.allLTTR []) a) f => natRange lib.get next false a f ds
  | .app (.app (.const ``Nat.anyLTTR []) a) f => natRange lib.get next true a f ds
  | .app (.app (.app (.const ``Nat.decidableForallFin []) a) prop) inst => do
    let ok ← lib.get.fin.get
    quantified next ``Nat.decidableForallFin .fin ForallFin.finArgs a prop inst ds
      fun p {_ _ _ _ _} limit => (liftValid p ok.down).all limit
  | .app (.app (.app (.const ``BitVec.instDecidableForallBitVec []) a) prop) inst => do
    let ⟨ok⟩ ← lib.get.word.get
    quantified next ``BitVec.instDecidableForallBitVec .bitvec ForallWord.args a prop inst ds
      fun p {_ _ _ _ _} limit => by
        obtain ⟨g,r,h⟩ := ok
        exact (liftWord p r).all h limit
  | _ => none

end Lean.Kernel.VM.Core
