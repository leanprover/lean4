/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.NatLet
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Run

import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Spec

/-!
Combine pure arithmetic on one or two arguments into one binary operation.
Build constant subexpressions once. Each operation uses the same bounded
primitive as the ordinary instruction.
-/

namespace Lean.Kernel.VM.Core.Fuse
open Lean Refinement

inductive Body where
  | constant (v : Value)
  | left
  | right
  | openFn (cost : Nat) (fn : Binary)

def Body.compile : Body → Binary
  | .constant x => fun _ _ => x
  | .left => fun x _ => x
  | .right => fun _ y => y
  | .openFn _ f => f

def Body.cost : Body → Nat
  | .openFn n _ => n
  | _ => 0

-- Keep the argument projections in the function body. Passing them
-- through a higher-order combinator adds two indirect calls per operation.
def combine (f : Binary) : Body → Body → Body
  | .left, .left => .openFn 1 fun a _ => f a a
  | .left, .right => .openFn 1 f
  | .left, .constant y => .openFn 1 fun a _ => f a y
  | .left, .openFn n y => .openFn (n+1) fun a b => f a (y a b)
  | .right, .left => .openFn 1 fun a b => f b a
  | .right, .right => .openFn 1 fun _ b => f b b
  | .right, .constant y => .openFn 1 fun _ b => f b y
  | .right, .openFn n y => .openFn (n+1) fun a b => f b (y a b)
  | .constant x, .left => .openFn 1 fun a _ => f x a
  | .constant x, .right => .openFn 1 fun _ b => f x b
  | .constant x, .constant y => .constant (f x y)
  | .constant x, .openFn n y => .openFn (n+1) fun a b => f x (y a b)
  | .openFn m x, .left => .openFn (m+1) fun a b => f (x a b) a
  | .openFn m x, .right => .openFn (m+1) fun a b => f (x a b) b
  | .openFn m x, .constant y => .openFn (m+1) fun a b => f (x a b) y
  | .openFn m x, .openFn n y => .openFn (m+n+1) fun a b => f (x a b) (y a b)

structure Form (env : Decls) (e : Expr) (slot : Nat) where
  body : Body
  sound : ∀ (p : Program) (ρ : Locals) (s : Store) (x y : Value), EnoughBytes (contextAt env p) →
    (NatRep (contextAt env p)).holds (x,s) (ρ.subst slot) →
    (NatRep (contextAt env p)).holds (y,s) (ρ.subst 0) →
    (NatRep (contextAt env p)).holds (body.compile x y,s) (ρ.read e)

variable {env : Decls} {e a b : Expr} {slot : Nat}

def Form.expand (x : Form env a slot)
    (red : ∀ ρ : Locals, Reduces (context env) (ρ.read e) (ρ.read a)) : Form env e slot :=
  ⟨x.body,fun p ρ s u v limit l r =>
    (NatRep (contextAt env p)).expand (red ρ) (x.sound p ρ s u v limit l r)⟩

@[inline] def Body.after (g : Value → Value) : Body → Body
  | .constant x => .constant (g x)
  | .left => .openFn 1 fun x _ => g x
  | .right => .openFn 1 fun _ y => g y
  | .openFn n f => .openFn (n+1) fun x y => g (f x y)

-- For a fixed large divisor, compare against twice the divisor before
-- allocating a difference. A normalized numerator keeps its original box.
def reduce (d twice : Nat) (v : Value) : Value :=
  match v with
  | .nat x =>
    if x < d then v else
    if x < twice then .nat (x - d) else .nat (x % d)
  | _ => .stuck `expectedNat

theorem reduce_ok {f : Binary} (h : scalar? ``Nat.mod = some (.binary f)) (d : Nat) (v : Value) :
    reduce d (d+d) v = f v (.nat d) := by
  have impl : scalar? ``Nat.mod = some (.binary fun u w => match u,w with
      | .nat x, .nat y => .nat (x % y)
      | _,_ => .stuck `expectedNat) := rfl
  rw [impl] at h
  cases h
  cases v <;> try rfl
  rename_i x
  simp only [reduce]
  split
  · rw [Nat.mod_eq_of_lt (by assumption)]
  split
  · rw [Nat.mod_eq_sub_mod (show d ≤ x by omega), Nat.mod_eq_of_lt (show x-d < d by omega)]
  rfl

def prepare (key : Name) (f : Binary) (l r : Body) : Body :=
  match key, r with
  | ``Nat.mod, .constant (.nat d) =>
    if 2^63 ≤ d && d.log2 + 1 < Scalar.maxBits then l.after (reduce d (d+d))
    else combine f l r
  | _, _ => combine f l r

theorem prepare_ok {key : Name} {f : Binary} (h : scalar? key = some (.binary f))
    (l r : Body) (a b : Value) : (prepare key f l r).compile a b = f (l.compile a b) (r.compile a b) := by
  have usual : (combine f l r).compile a b = f (l.compile a b) (r.compile a b) := by
    cases l <;> cases r <;> rfl
  unfold prepare
  split
  · rename_i d
    split
    · have step := reduce_ok h d (l.compile a b)
      cases l <;> exact step
    · exact usual
  · exact usual

def Form.pair {key : Name} {f : Binary} (op : NatPrimitive key .nat)
    (impl : scalar? key = some (.binary f)) (l : Form env a slot) (r : Form env b slot) :
    Form env (.app (.app (.const key []) a) b) slot :=
  ⟨prepare key f l.body r.body,fun p ρ s x y limit hl hr => by
    have h := Fusion.applyOp op impl limit (l.sound p ρ s x y limit hl hr) (r.sound p ρ s x y limit hl hr)
    rw [prepare_ok impl]
    exact h⟩

abbrev Ops := (n : Name) → Option { ty // NatPrimitive n ty }

def atomic (e : Expr) : Bool :=
  match e with
  | .bvar _ | .lit _ | .const .. => true
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit _)) _ => true
  | _ => false

def build (ops : Ops) (std : Numerals env) (fs : Fields env) (slot : Nat) :
    Nat → (e : Expr) → StateT Nat Option (Form env e slot)
  | 0, _ => failure
  | k+1, e => do
    let left+1 ← get | failure
    set left
    let next := build ops std fs slot k
    match (dependent := true) e with
    | .bvar 0 => return ⟨.right,fun _ _ _ _ _ _ _ r => r⟩
    | .bvar i =>
      if h : i = slot then return ⟨.left,fun _ _ _ _ _ _ l _ => h.symm ▸ l⟩
      else failure
    | .lit (.natVal n) =>
      if fit : Scalar.bounded n then
        return ⟨.constant (.nat n),fun _ _ _ _ _ _ _ _ => .inl ⟨n,rfl,fit,1,rfl⟩⟩
      else failure
    | .app (.app (.app (.const ``OfNat.ofNat [.zero]) t) (.lit (.natVal n)))
        (.app (.const ``instOfNatNat []) (.lit (.natVal m))) =>
      if h : Scalar.bounded n ∧ n = m then
        return ⟨.constant (.nat n),fun p ρ _ _ _ _ _ _ => by
          rw [← h.2]
          exact .inl ⟨n,rfl,h.1,Numerals.readOf (c := contextAt env p) std ρ n t ⟨1,rfl⟩⟩⟩
      else failure
    | .app (.app (.const key []) a) b =>
      if let some ⟨.nat, op⟩ := ops key then
        match impl : scalar? key with
        | some (.binary _) => return .pair op impl (← next a) (← next b)
        | _ => failure
      -- Only substitute atomic arguments. Duplicating a computation here
      -- could undo the sharing obtained from eager evaluation.
      guard (atomic a && atomic b)
      let some ⟨d,h⟩ := definition? env key 0 | failure
      let some z := instantiate d.value [a,b] | failure
      return (← next z.expr).expand fun ρ =>
        (h.unfold.applyMany [ρ.read a,ρ.read b]).trans (z.valid ρ)
    | .const n [] =>
      let some ⟨d,h⟩ := definition? env n 0 | failure
      guard (d.type.isConstOf ``Nat)
      let some z := instantiate d.value [] | failure
      return (← next z.expr).expand fun ρ => h.unfold.trans (z.valid ρ)
    | e =>
      let ⟨.const n us,args,source⟩ := site e [] | failure
      let some ⟨d,h⟩ := definition? env n us.length | failure
      let some (_,z) := projectMethod env fs h args | failure
      return (← next z.expr).expand fun ρ => by
        have src : ρ.read e = apps (.const n us.length) (args.map ρ.read) := source ρ
        rw [src]
        exact z.valid ρ

def natLet (next : Lower env)
    (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) : Option (Output env Γ e ds) := do
  match (dependent := true) e with
  | .app (.app f a) (.lam _ (.const ``Nat []) body _) =>
    guard (f.isConst || (f.isApp && f.appFn!.isConst))
    guard (Derive.fits 24 [f])
    let rules ← NatLet.rules (context env) f
    let x ← next Γ a ds
    let ⟨.nat,hx⟩ ← evidence x.data? | none
    let y ← next (.value .nat :: Γ) body x.decls
    let ⟨ty,hy⟩ ← evidence y.data?
    return .scalar y.decls (.natLet x.code y.code) ty (x.grows.trans y.grows) fun p fields hp => by
      exact .natLet ⟨rules.down.z,rules.down.s⟩ (x.data hx p fields (y.grows.trans hp)) (y.data hy p fields hp)
  | _ => none

def named {name d} (ops : Ops) (std : Option (PLift (Numerals env)))
    (h : SafeDefinition (context env) name 0 d) (next : Lower env)
    (Γ : List Slot) (args : List Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (args.foldl .app (.const name [])) ds) := do
  match (dependent := true) args with
  | [l,r] =>
    match eq : d.value with
    | .lam _ (.const ``Nat []) (.lam _ (.const ``Nat []) body _) _ =>
      let z ← (build ops (← std).down ds.projections 1 32 body).run' 64
      guard (z.body.cost ≥ 2)
      let x ← next Γ l ds
      let y ← next Γ r x.decls
      if ok : x.data? = some .nat ∧ y.data? = some .nat then
        return .strictPair (A := .nat) (B := .nat) (R := .nat) name z.body.compile x y
          (x.data ok.1) (y.data ok.2) fun p ρ limit u v s hu hv => by
            let σ := (Locals.empty.push (ρ.read l) (ρ.read_closed l)).push (ρ.read r) (ρ.read_closed r)
            have delta := h.unfold.applyMany [ρ.read l,ρ.read r]
            rw [eq] at delta
            have step : Beta Locals.empty d.value [ρ.read l,ρ.read r] (σ.read body) := by
              rw [eq]
              exact .cons (ρ.read_closed l) (.cons (ρ.read_closed r) .nil)
            rw [eq] at step
            exact (NatRep (contextAt env p)).expand (delta.trans (Reduces.betaMany step))
              (z.sound p σ s u v limit hu hv)
      else none
    | _ => none
  | [a] =>
    match eq : d.value with
    | .lam _ (.const ``Nat []) body _ =>
      let z ← (build ops (← std).down ds.projections 1 32 body).run' 64
      guard (z.body.cost ≥ 2)
      let x ← next Γ a ds
      if ok : x.data? = some .nat then
        let f := z.body.compile (.stuck .anonymous)
        let decl : Decl := ⟨name,1,1,0,.prim (.unary f),false⟩
        return .scalar (x.decls.push decl) (.call x.decls.size #[x.code]) .nat
          (x.grows.trans (.push decl)) fun p fields hp => by
            obtain ⟨lt,atIndex⟩ := hp.last
            have lhs := x.data ok p fields ((Extends.push decl).trans hp)
            apply NatCode.ofSucc
            intro vs ρ limit bindings k s valid
            refine Realizes.unaryPrim (f := f) valid lt ⟨_,_,by rw [atIndex]⟩
              (fun _ q => Realizes.demandOfEval (ty := .nat) q (lhs.ready limit bindings)) ?_
            intro v st hv
            unfold unaryResult
            split
            · exact ScalarType.stuck .nat _ _ _ _
            · let σ := Locals.empty.push (ρ.read a) (ρ.read_closed a)
              have delta := h.unfold.applyMany [ρ.read a]
              have step : Beta Locals.empty d.value [ρ.read a] (σ.read body) := by
                rw [eq]
                exact .cons (ρ.read_closed a) .nil
              exact (NatRep (contextAt env p)).expand (delta.trans (Reduces.betaMany step))
                (z.sound p σ st (.stuck .anonymous) v limit (.inr ⟨_,rfl⟩) hv)
      else none
    | _ => none
  | _ => none

end Lean.Kernel.VM.Core.Fuse
