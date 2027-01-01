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
import all Lean.Kernel.VM.Refinement.Cases
import all Lean.Kernel.VM.Refinement.Closed
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.Search
import all Lean.Kernel.VM.Refinement.Closure
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! Compile first-match list searches (`List.find?` and `List.brecOn` pair lookups) and key filters.
Check that the comparison reduces to `Nat.beq` on extracted keys before hoisting out of the loop. -/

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
    let proof ← SearchRule.check (context env) keys (start f)
    let x ← next Γ key ds
    let ⟨a,left⟩ ← evidence x.data?
    let y ← next Γ src x.decls
    let ⟨.record ``Prod.mk 0 (.cons b (.cons c .nil)),right⟩ ← y.list? | none
    let (⟨itemKey,entry⟩,⟨select,query⟩,layouts) ← readers y.decls keys b a
    return .strictPairWith layouts (A := a) (B := .chunk (pairType b c)) (R := optionalResult c)
      ``List.brecOn (fun needle v => Find.scanPairs itemKey (select needle) maxItems v)
      x y (x.data left) right fun cache p ρ lim needle _ s hv hw => by
        have rules : Rules (contextAt env p) keys (start f) :=
          ⟨proof.hist,proof.flip,proof.first,proof.rest⟩
        have result := correct (ρ := ρ) (α := b) (β := c) (cap := select needle) rules lim
          (ρ.read_closed α) (ρ.read_closed motive) (ρ.read_closed key) (ρ.read_closed key)
          (ρ.read_closed src) (entry cache p) (query cache p lim (ρ.read_closed key) hv) hw maxItems
        simp only [start,Soundness.fill,step_eq] at result
        exact optionalLayout (ty := c) _ _ _ result
  | _ => none

-- Lower loose bvars by 1 when variable 0 is unused, verified via Cases.weaken.
def unbind (e : Expr) :
    Option {x : Expr // ∀ (ρ : Locals) u (cl : Soundness.Closed u),
      (ρ.push u cl).read e = ρ.read x} := do
  guard (!e.hasLooseBVar 0)
  let cand := e.lowerLooseBVars 1 1
  let lifted ← Cases.weaken cand 1
  if same : Closed.same lifted.expr e then
    return ⟨cand, fun ρ u cl => by
      have agree : (ρ.push u cl).read lifted.expr = (ρ.push u cl).read e :=
        Closed.same_agree same 0 (ρ.push u cl).subst
      have wk : (ρ.push u cl).read lifted.expr = (Cases.drop 1 (ρ.push u cl)).read cand :=
        lifted.valid (ρ.push u cl)
      have drop1 : (Cases.drop 1 (ρ.push u cl)).subst = ρ.subst := rfl
      exact agree.symm.trans (wk.trans (congrArg (Spec.read cand 0) drop1))⟩
  else none

-- Fallback for raw `.proj` or universe-polymorphic projection wrappers on records.
def directField (env : Decls) (elem : ScalarType) (e : Expr) :
    Option {f : Value → Value // ∀ (p : Program) (ρ : Locals) (s : Store) x u (cl : Soundness.Closed u),
      (elem.rep (contextAt env p)).holds (x,s) u →
      (NatRep (contextAt env p)).holds (f x,s) ((ρ.push u cl).read e)} :=
  match elem with
  | .record cn tag ts => do
    let ⟨(n,i),red⟩ ← show Option {f : Name × Nat // ∀ (p : Program) (ρ : Locals),
        Reduces (contextAt env p) (ρ.read e) (.proj f.1 f.2 (ρ.read (.bvar 0)))} from
      match e with
      | .proj n i (.bvar 0) => some ⟨(n,i),fun _ _ => .refl⟩
      | .app (.const name us) (.bvar 0) => do
        let ⟨d,h⟩ ← definition? env name us.length
        match eq : d.value with
        | .lam nm ty (.proj n i (.bvar 0)) bi =>
          return ⟨(n,i), fun p ρ => by
            have step := h.unfold.applyMany [ρ.read (.bvar 0)]
            rw [eq] at step
            exact step.trans (Reduces.beta (ρ := .empty) (name := nm) (d := ty)
              (b := .proj n i (.bvar 0)) (bi := bi) (ρ.read_closed (.bvar 0)))⟩
        | _ => none
      | _ => none
    match look : env.find? cn with
    | some (.ctorInfo info) =>
      if ok : info.induct = n ∧ ts.get? i = some .nat then
        return ⟨Find.projectField n i, by
          intro p ρ s x u cl hx
          apply (NatRep _).expand (red p (ρ.push u cl))
          rcases hx with ⟨vs,eq,_,h,fields⟩ | ⟨why,eq⟩
          · change x = .ctor cn tag vs at eq
            obtain ⟨w,termVal,value,term,rep⟩ := fields.get (FieldTypes.reps_get ok.2)
            rw [Array.getElem?_toList] at value
            rw [eq,Find.projectField,value,Option.getD_some]
            exact (NatRep _).expand (Reduces.proj h look ok.1 term) (rep _)
          · change x = .stuck why at eq
            subst x
            exact .inr ⟨why,rfl⟩⟩
      else none
    | _ => none
  | _ => none

def itemReader (imports : SavedKeys) (layouts : Layouts env) (elem : ScalarType) (e : Expr) :
    Option ({f : Value → Value // KeysOk env imports → ∀ (p : Program) (ρ : Locals) (s : Store)
        x u (cl : Soundness.Closed u), EnoughBytes (contextAt env p) →
        (elem.rep (contextAt env p)).holds (x,s) u →
        (NatRep (contextAt env p)).holds (f x,s) ((ρ.push u cl).read e)} × Layouts env) :=
  match e with
  | .bvar 0 => do
    let (⟨f,ok⟩,layouts) ← Key.cached imports layouts elem none
    return (⟨f, fun keys p _ _ _ _ cl lim hx => ok keys p lim cl hx⟩, layouts)
  | .app (.const name []) (.bvar 0) =>
    (do
      let (⟨f,ok⟩,layouts) ← Key.cached imports layouts elem (some name)
      return (⟨f, fun keys p _ _ _ _ cl lim hx => ok keys p lim cl hx⟩, layouts)) <|>
    (do
      let ⟨f,ok⟩ ← directField env elem (.app (.const name []) (.bvar 0))
      return (⟨f, fun _ p ρ s x u cl _ hx => ok p ρ s x u cl hx⟩, layouts))
  | other => do
    let ⟨f,ok⟩ ← directField env elem other
    return (⟨f, fun _ p ρ s x u cl _ hx => ok p ρ s x u cl hx⟩, layouts)

theorem comparison {c : Refinement.Context} {op a b : Expr}
    (h : Derive.run c.env c.limit [] (.app (.app (operator 0 op) (.hole 0)) (.hole 1)) =
      some (.op ``Nat.beq [.hole 0,.hole 1])) (ρ : Locals) :
    Observes c (ρ.read (.app (.app op a) b)) (bin ``Nat.beq (ρ.read a) (ρ.read b)) :=
  validateOperation (fun σ => ⟨_,holeValues_closed σ a b,rfl,rfl,by
    simp only [Locals.read,Spec.read,Soundness.fill,operator_fill]
    rfl⟩) h ρ

def lowerFind (checks : ListChecks env) (next : Lower env) : Lower env := fun Γ e ds => do
  match (dependent := true) e with
  | .app (.app (.app (.const ``List.find? [_]) α) (.lam nm dom (.app (.app op lhs) rhs) bi)) src =>
    guard (Derive.fits 256 [op])
    let .isTrue det := checks.find.get | none
    let pat := Derive.Pattern.app (.app (operator 0 op) (.hole 0)) (.hole 1)
    if eq : Derive.run (context env).env (context env).limit [] pat =
        some (.op ``Nat.beq [.hole 0,.hole 1]) then
      let ⟨(elemSide, needleExpr, flipped), hside, hneedle⟩ ←
        show Option { t : Expr × Expr × Bool //
            t.1 = (if t.2.2 then rhs else lhs) ∧
            ∀ (ρ : Locals) u (cl : Soundness.Closed u),
              (ρ.push u cl).read (if t.2.2 then lhs else rhs) = ρ.read t.2.1 } from
          match unbind rhs, unbind lhs with
          | some ⟨r, hr⟩, _ => do
            guard (lhs.hasLooseBVar 0)
            return ⟨(lhs, r, false), rfl, hr⟩
          | none, some ⟨l, hl⟩ => do
            guard (rhs.hasLooseBVar 0)
            return ⟨(rhs, l, true), rfl, hl⟩
          | none, none => none
      guard (elemSide matches .bvar 0 | .proj _ _ (.bvar 0) | .app (.const ..) (.bvar 0))
      let x ← next.expect .nat Γ needleExpr ds
      if hnat : x.data? = some .nat then
        let y ← next Γ src x.decls
        let ⟨elem, right⟩ ← y.list?
        let (⟨itemKey, readOk⟩, layouts) ← itemReader y.decls.imports.keys y.decls.layouts elem elemSide
        return .strictPairWith layouts (A := .nat) (B := .chunk elem) (R := optionalResult elem)
          ``List.find? (fun cap v => Find.scan itemKey cap 1048576 v)
          x y (x.data hnat) right (origin := .find itemKey)
          fun cache p ρ lim cap v s hcap hv => by
            apply optionalLayout (ty := elem)
            refine FindRule.correct (c := contextAt env p) (ty := elem) det
              (ρ.read_closed α) (ρ.read_closed (.lam nm dom (.app (.app op lhs) rhs) bi))
              (ρ.read_closed src) ?_ hv 1048576
            intro item u cu hitem s'
            apply (BoolRep _).expand (Reduces.beta cu)
            refine ScalarType.observes (ty := .bool) ?_ (comparison (c := contextAt env p) eq (ρ.push u cu))
            have hk := readOk cache p ρ s' item u cu lim (ScalarType.restate hitem s')
            have hc := ScalarType.restate (ty := .nat) hcap s'
            dsimp only at hside hneedle
            rw [hside] at hk
            rw [← hneedle ρ u cu] at hc
            rcases hk with ⟨m,hm,_,retM⟩ | ⟨why,hm⟩
            · rcases hc with ⟨n,hn,_,retN⟩ | ⟨why,hn⟩
              · change itemKey item = .nat m at hm
                change cap = .nat n at hn
                cases flipped with
                | false =>
                  exact .inl ⟨m == n, by simp [FindRule.test, FindRule.equal, hm, hn],
                    Returns.binary (op := fun a b => Spec.bool (a == b)) rfl retM retN rfl⟩
                | true =>
                  have comm : (m == n) = (n == m) := by simp [Bool.beq_eq_decide_eq, eq_comm]
                  exact .inl ⟨n == m, by simp [FindRule.test, FindRule.equal, hm, hn, comm],
                    Returns.binary (op := fun a b => Spec.bool (a == b)) rfl retN retM rfl⟩
              · change cap = .stuck why at hn
                exact .inr ⟨`expectedNat, by simp [FindRule.test, FindRule.equal, hn]⟩
            · change itemKey item = .stuck why at hm
              exact .inr ⟨`expectedNat, by simp [FindRule.test, FindRule.equal, hm]⟩
      else none
    else none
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
    TraversalRule.Callback ((pairType α β).rep (contextAt env p)) (BoolRep (contextAt env p))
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
        return .strictPairWith layouts (A := a) (B := .chunk (pairType b c))
          (R := .chunk (pairType b c))
          ``List.filter (fun key v => Traversal.collect (Traversal.keep (run neg itemKey)) (select key) maxItems v [])
          x y (x.data left) right fun cache p ρ lim needle _ s hv hw => by
            have h := query cache p lim (ρ.read_closed _) hv
            exact TraversalRule.filter (c := contextAt env p) (ty := pairType b c)
              (fn := run neg itemKey) det (ρ.read_closed ty) (ρ.read_closed f) (ρ.read_closed src)
              (callback ρ (k := keys) (i := i) rule.down ok.1 ok.2.1
                (fun flag => by cases flag; exact ok.2.2.1; exact ok.2.2.2)
                lim (entry cache p) h) hw _
    else none
  | _ => none

end KeyFilter

end Lean.Kernel.VM.Core.Search
