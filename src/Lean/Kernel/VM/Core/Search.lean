/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.ListGet
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Key
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.SearchRules
import all Lean.Kernel.VM.Refinement.Search
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Compile lookups and filters on lists of pairs. Check that the comparison
uses equality of natural keys before hoisting a key out of the loop. -/

namespace Lean.Kernel.VM.Core.Search
open Lean Refinement SearchRule

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

def comparator (env : Decls) (cmp : Name) : Option Keys := do
  let some (.defnInfo d) := env.find? cmp | none
  let e := d.value.getLambdaBody
  let e := if e.isAppOf ``dite then e.getAppArgs[2]?.getD e else e
  let .app (.app _ x) y := e | some {}
  let name := fun a => match a with
    | Expr.app (.const n []) (.bvar _) => some n
    | _ => none
  return ⟨name x,name y⟩

@[inline] def readers (ds : DeclBuffer env) (k : Keys) (b a : ScalarType) :
    Option (Key.Cached env ds.imports.keys k.read b × Key.Cached env ds.imports.keys k.needle a ×
      Layouts env) := do
  let (item,layouts) ← Key.cached ds.imports.keys ds.layouts b k.read
  if eq : b = a ∧ k.read = k.needle then
    return (item, ⟨item.val, by rw [← eq.1, ← eq.2]; exact item.property⟩, layouts)
  else
    let (needle,layouts) ← Key.cached ds.imports.keys layouts a k.needle
    return (item, needle, layouts)

def lower (next : Lower env) : Lower env := fun Γ e ds => do
  match (dependent := true) e with
  | .app (.app (.app (.app (.const ``List.brecOn [v,u]) α) motive) src) (.app f key) =>
    guard (α.isAppOfArity ``Prod 2 && Derive.fits 256 [f])
    let .app _ (.const cmp []) := f | none
    let keys ← comparator env cmp
    let proof ← SearchRule.check (context env) .payload keys (start .payload f false)
    let x ← next Γ key ds
    let ⟨a,left⟩ ← evidence x.data?
    let y ← next Γ src x.decls
    let ⟨.record ``Prod.mk 0 (.cons b (.cons c .nil)),right⟩ ← y.list? | none
    let (⟨itemKey,entry⟩,⟨select,query⟩,layouts) ← readers y.decls keys b a
    return .strictPairWith layouts (A := a) (B := .chunk (source .payload b c)) (R := optionalResult c)
      ``List.brecOn (fun needle v => seek .payload itemKey (select needle) .erased maxItems v)
      x y (x.data left) right fun cache p ρ lim needle _ s hv hw => by
        have rules : Rules (contextAt env p) .payload keys (start .payload f false) := by
          exact ⟨proof.hist,proof.inc,proof.flip,proof.first,proof.rest,proof.bounded,fun h => nomatch h⟩
        have result := correct (ρ := ρ) (α := b) (β := c) (cap := select needle) (acc := .erased) rules lim
          (ρ.read_closed α) (ρ.read_closed motive) (ρ.read_closed key) (ρ.read_closed key)
          (ρ.read_closed src) (entry cache p) (query cache p lim (ρ.read_closed key) hv)
          (fun h => nomatch h) hw maxItems
        simp only [start,withIndex,Bool.false_eq_true,ite_false,Soundness.fill,step_eq] at result
        exact optionalLayout (ty := c) _ _ _ result
  | _ => none

namespace KeyFilter
open Derive
open Soundness (Closed fill run_ok)

-- Use the same holes as the search rule. Hole 5 is the pair.
-- The captured variables of f start at hole 14.
def pattern (f : Expr) :=
  Pattern.app ((operator 0 f).replace fun i => .hole (i+8)) (.hole 5)

def fst (a b : Pattern) := Pattern.app (.app (.app (.const ``Prod.fst 2) a) b) (.hole 5)

def test (k : Keys) (i : Nat) (a b : Pattern) :=
  let field := fst a b
  let here := match k.read with
    | none => field
    | some n => .app (.const n 0) field
  Head.op ``Nat.beq [here,projected k.needle (i+14)]

-- The symbolic reducer can return the Boolean constructor or the
-- comparison itself when there is no negation.
def Check (env : Decls) (k : Keys) (i : Nat) (f : Expr)
    (a b : Pattern) (neg flag : Bool) :=
  let op := test k i a b
  let h := Derive.run env (context env).limit [⟨op,boolName flag,[]⟩] (pattern f)
  h = some (.ctor (boolName (flag != neg)) []) ∨ (neg = false ∧ h = some op)

instance (env : Decls) (k : Keys) (i : Nat) (f : Expr) (a b : Pattern) (neg flag : Bool) :
    Decidable (Check env k i f a b neg flag) := by unfold Check; infer_instance

def run (neg : Bool) (read : Value → Value) (needle entry : Value) :=
  match Find.pairKey read entry, needle with
  | .nat u,.nat v => Value.bool ((u == v) != neg)
  | _,_ => .stuck `key

variable {k : Keys} {i : Nat} {f : Expr} {neg : Bool} {a b : Pattern}
    {α β : ScalarType} {read : Value → Value} {p : Program}

def FstRule (env : Decls) :=
  ∀ (p : Program) {r s t u v : Spec.Term}, Closed r → Closed s → Closed t →
    Returns (contextAt env p) t [] (.ctor ``Prod.mk [u,v]) →
    Reduces (contextAt env p) (apps (.const ``Prod.fst 2) [r,s,t]) u

-- The operands of a symbolic primitive are unevaluated. Check the
-- projection separately before reading the first field of a pair.
def verifyFst (env : Decls) : Option (PLift (FstRule env)) := do
  let ⟨d,info⟩ ← definition? env ``Prod.fst 2
  match he : d.value, h : env.find? ``Prod.mk with
  | .lam _ _ (.lam _ _ (.lam _ _ (.proj ``Prod 0 (.bvar 0)) _) _) _, some (.ctorInfo ctor) =>
    if ind : ctor.induct = ``Prod then
      return ⟨by
        intro p r s t u v cr cs ct ret
        have defn : SafeDefinition (contextAt env p) ``Prod.fst 2 d :=
          ⟨info.primitive,info.lookup,info.arity,info.safe⟩
        refine (defn.unfold.applyMany [r,s,t]).trans ?_
        apply Reduces.trans _ (Reduces.proj (info := ctor) ret h ind (i := 0) rfl)
        refine Reduces.betaMany (ρ := Locals.empty) (e := d.value) ?_
        rw [he]
        exact .cons cr (.cons cs (.cons ct .nil))⟩
    else none
  | _, _ => none

theorem callback {s : Store} {needle : Value} (ρ : Locals)
    (fstRule : FstRule env) (ca : a.bounded 0) (cb : b.bounded 0)
    (checks : ∀ flag, Check env k i f a b neg flag)
    (lim : EnoughBytes (contextAt env p)) (proj : Projection (contextAt env p) k.read α read)
    (cap : (NatRep (contextAt env p)).holds (needle,s) (SearchRule.project k.needle (ρ.subst i))) :
    TraversalRule.Callback ((source .payload α β).rep (contextAt env p)) (BoolRep (contextAt env p))
      s (run neg read needle) (ρ.read f) := by
  intro x t ht data st
  change (RecordRep _ ``Prod.mk 0 [α.rep _,β.rep _]).holds (x,s) t at data
  rcases data with ⟨⟨vs⟩,eq,us,ret,fields⟩|⟨why,eq⟩
  · change x = .ctor ``Prod.mk 0 _ at eq
    subst x
    change RecordFields _ _ vs _ at fields
    cases fields with | @cons _ xv _ u _ _ cu left rest =>
    cases rest with | @cons _ yv _ v _ _ cv right rest =>
    cases rest with | nil =>
    let σ := inputs ρ t t t t t t t t
    have cl : ∀ j, Closed (σ j) := inputs_closed ρ ht ht ht ht ht ht ht t ht
    have fa := Soundness.fill_closed cl ca
    have fb := Soundness.fill_closed cl cb
    have cf : Closed (fill σ (fst a b)) := Soundness.fill_closed cl (by simp [fst,Pattern.bounded,ca,cb])
    have red : Reduces (contextAt env p) (fill σ (fst a b)) u := fstRule p fa fb ht ret
    have lhs := proj lim cf ((α.rep _).expand red (left s))
    rcases lhs with ⟨m,hm,_,key⟩|⟨why,hm⟩
    · rcases cap with ⟨n,hn,_,query⟩|⟨why,hn⟩
      · change read xv = .nat m at hm
        change needle = .nat n at hn
        refine .inl ⟨(m == n) != neg,?_,?_⟩
        · change run neg read needle (.ctor ``Prod.mk 0 #[xv,yv]) = _
          simp [run,Find.pairKey,hm,hn]
        have eq : fill σ (pattern f) = .app (ρ.read f) t := by
          unfold pattern
          rw [fill,step_eq]
          rfl
        rw [← eq]
        apply Returns.of_gives
        have result : Soundness.Gives (Soundness.job (contextAt env p).model σ (test k i a b))
            (boolHead (m == n)) := by
          have cmp := Returns.binary (op := fun u v => Spec.bool (u == v)) (n := ``Nat.beq) rfl key query rfl
          cases h : k.read <;> simp only [test,h,Soundness.job,List.map_cons,List.map_nil,
            fill_projected,fill] <;> rw [h] at cmp <;> exact cmp.unapp.unapp.gives
        have facts : Soundness.holds (contextAt env p).model σ [⟨test k i a b,boolName (m == n),[]⟩] := by
          intro z hz
          obtain rfl := List.mem_singleton.mp hz
          exact ⟨_,result,fun _ => rfl⟩
        rcases checks (m == n) with done|⟨rfl,direct⟩
        · exact run_ok cl facts done ⟨0,fun _ _ => rfl⟩
        · simpa using run_ok cl facts direct result
      · change needle = .stuck why at hn
        exact .inr ⟨`key,by simp [run,Find.pairKey,hn]⟩
    · change read xv = .stuck why at hm
      exact .inr ⟨`key,by simp [run,Find.pairKey,hm]⟩
  · change x = .stuck why at eq
    subst x
    exact .inr ⟨`key,rfl⟩

-- The comparator may compare numerical projections of the keys. Use it
-- only after checking both results on an arbitrary pair and captured key.
def operands (env : Decls) (f : Expr) : Option (Keys × Nat × Bool) := do
  let .lam _ _ (.app (.app (.const ``Decidable.decide _) _) inst) _ := f | none
  let neg := inst.isAppOfArity ``instDecidableNot 2
  let test := if neg then inst.appArg! else inst
  let .app (.app cmp _) (.bvar (i+1)) := test | none
  let .const name [] := cmp | none
  let keys ← comparator env name
  return (keys,i,neg)

def select (checks : ListChecks env) (next fallback : Lower env)
    (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) :
    Option (Unit → Option (Output env Γ e ds)) := do
  match (dependent := true) e with
  | .app (.app (.app (.const ``List.filter [level]) ty) f) src =>
    guard (ty.isAppOfArity ``Prod 2 && Derive.fits 256 [f])
    let (keys,i,neg) ← operands env f
    let t ← match Derive.run env (context env).limit [] (pattern f) with
      | some (.test ``Nat.beq [lhs,_]) | some (.op ``Nat.beq [lhs,_]) => some lhs
      | _ => none
    let field ← match keys.read,t with
      | none,_ => some t
      | some _,.app _ x => some x
      | _,_ => none
    let .app (.app (.app (.const ``Prod.fst 2) u) v) (.hole 5) := field | none
    if ok : u.bounded 0 ∧ v.bounded 0 ∧ Check env keys i f u v neg false ∧
        Check env keys i f u v neg true then
      let rule ← verifyFst env
      let .isTrue det := checks.filter.get | none
      let x ← next Γ (.bvar i) ds
      let ⟨a,left⟩ ← evidence x.data?
      return fun _ => do
        let y ← next Γ src x.decls
        let general := fun _ : Unit => do
          let out ← y.bindLast fallback (.app (.app (.const ``List.filter [level]) ty) f)
          return {out with grows := x.grows.trans out.grows}
        let some ⟨.record ``Prod.mk 0 (.cons b (.cons c .nil)),right⟩ := y.list? | general ()
        let some (⟨itemKey,entry⟩,⟨select,query⟩,layouts) := readers y.decls keys b a | general ()
        return .strictPairWith layouts (A := a) (B := .chunk (source .payload b c))
          (R := .chunk (source .payload b c))
          ``List.filter (fun key v => Traversal.collect (Traversal.keep (run neg itemKey)) (select key) maxItems v [])
          x y (x.data left) right fun cache p ρ lim needle _ s hv hw => by
            have h := query cache p lim (ρ.read_closed _) hv
            exact TraversalRule.filter (c := contextAt env p) (ty := source .payload b c)
              (fn := run neg itemKey) det (ρ.read_closed ty) (ρ.read_closed f) (ρ.read_closed src)
              (callback ρ (k := keys) (i := i) rule.down ok.1 ok.2.1
                (fun flag => by cases flag; exact ok.2.2.1; exact ok.2.2.2)
                lim (entry cache p) h) hw _
    else none
  | _ => none

end KeyFilter

end Lean.Kernel.VM.Core.Search
