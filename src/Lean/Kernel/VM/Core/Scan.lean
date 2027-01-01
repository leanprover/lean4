/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Fuse
import all Lean.Kernel.VM.Core.KnownCase
import all Lean.Kernel.VM.Core.Pair
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.Branch
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.EmptyLoop
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.ChunkRead
import all Lean.Kernel.VM.Refinement.Primitive
import all Lean.Kernel.VM.Refinement.Binary
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.ArrayOpsProofs
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.Traversal
import all Lean.Kernel.VM.ListOps
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Derive
import all Lean.Kernel.VM.DeriveProofs

/-! Specialize list traversals whose callback uses one captured natural number.
The callback is a binary operation on the capture and the current element. -/

namespace Lean.Kernel.VM.Core.Fuse.Scan
open Lean Refinement Derive

variable {env : Decls} {e body a b : Expr} {i : Nat} {ty : ScalarType}

structure Step (env : Decls) (i : Nat) (body : Expr) (ty : ScalarType) where
  run : Binary
  valid : ∀ (p : Program) (ρ : Locals) (s : Store) (x y : Value), EnoughBytes (contextAt env p) →
    (NatRep (contextAt env p)).holds (x,s) (ρ.subst (i+1)) →
    (NatRep (contextAt env p)).holds (y,s) (ρ.subst 0) →
    (ty.rep (contextAt env p)).holds (run x y,s) (ρ.read body)

theorem Step.callback (f : Step env i body ty) {p : Program} {s : Store} {v : Value}
    (ρ : Locals) (lim : EnoughBytes (contextAt env p))
    (cap : (NatRep (contextAt env p)).holds (v,s) (ρ.subst i)) (n dom bi) :
    TraversalRule.Callback (NatRep (contextAt env p)) (ty.rep (contextAt env p)) s
      (f.run v) (ρ.read (.lam n dom body bi)) := by
  intro x u hu hx st
  refine ScalarType.restate (s := s) ?_ st
  exact (ty.rep _).expand (Reduces.beta hu) (f.valid p (ρ.push u hu) s v x lim cap hx)

def decideNat (r : Natural.Relation) (u v : Value) :=
  match u, v with
  | .nat x,.nat y => Value.bool (r.answer x y)
  | _,_ => .stuck `expectedNat

def decision (r : Natural.Relation) (std : Decisions env) (prop : Expr)
    (l : Form env a (i+1)) (h : Form env b (i+1)) :
    Step env i (.app (.app (.const ``Decidable.decide []) prop)
      (.app (.app (.const r.key []) a) b)) .bool :=
  ⟨fun x y => decideNat r (l.body.compile x y) (h.body.compile x y),by
    intro p ρ s u v lim hu hv
    obtain ⟨x,eq,bx,hx⟩|⟨why,eq⟩ := l.sound p ρ s u v lim hu hv
    case inr =>
      change l.body.compile u v = .stuck why at eq
      rw [eq]
      exact .inr ⟨_,rfl⟩
    change l.body.compile u v = .nat x at eq
    rw [eq]
    obtain ⟨y,ey,_,hy⟩|⟨why,ey⟩ := h.sound p ρ s u v lim hu hv
    case inr =>
      change h.body.compile u v = .stuck why at ey
      rw [ey]
      exact .inr ⟨_,rfl⟩
    change h.body.compile u v = .nat y at ey
    rw [ey]
    refine .inl ⟨r.answer x y,rfl,?_⟩
    have result := r.ret lim bx hx hy
    cases r with
    | eq => exact (Decision.eq.read std ρ prop) result
    | aliasEq => exact (Decision.aliasEq.read std ρ prop) result
    | lt => exact (Decision.lt.read std ρ prop) result
    | le => exact (Decision.le.read std ρ prop) result⟩

abbrev Build (env : Decls) (i : Nat) :=
  (e : Expr) → Option (Form env e (i+1))

def test (std : Decisions env) (form : Build env i) (prop : Expr) :
    (d : Expr) → Option (Step env i (.app (.app (.const ``Decidable.decide []) prop) d) .bool)
  | .app (.app (.const name []) l) r => do
    let rel ← Natural.relation? name
    if eq : name = rel.key then
      return eq.symm ▸ decision rel std prop (← form l) (← form r)
    else none
  | _ => none

def option (form : Build env i) : (e : Expr) → Option (Step env i e (.option .nat))
  | .app (.const ``Option.none [_]) α => do
    match h : env.find? ``Option.none with
    | some (.ctorInfo info) =>
      if ok : info.levelParams.length = 1 ∧ info.numParams = 1 ∧ info.numFields = 0 then
        return ⟨fun _ _ => .ctor ``Option.none 0 #[],fun p ρ _ _ _ _ _ _ =>
          .inl ⟨_,_,_,rfl,[],Returns.ctor (c := contextAt env p) (n := ``Option.none)
            (k := 1) (fields := []) (params := [ρ.read α]) rfl h ok.1 ok.2.1.symm ok.2.2.symm,.none⟩⟩
      else none
    | _ => none
  | .app (.app (.const ``Option.some [_]) α) a => do
    match h : env.find? ``Option.some with
    | some (.ctorInfo info) =>
      if ok : info.levelParams.length = 1 ∧ info.numParams = 1 ∧ info.numFields = 1 then
        let z ← form a
        return ⟨fun x y => .ctor ``Option.some 1 #[z.body.compile x y],fun p ρ s u v lim hu hv =>
          .inl ⟨_,_,_,rfl,[ρ.read a],Returns.ctor (c := contextAt env p) (n := ``Option.some)
            (k := 1) (fields := [ρ.read a]) (params := [ρ.read α]) rfl h ok.1 ok.2.1.symm ok.2.2.symm,
            .some (ρ.read_closed a) (fun _ => z.sound p ρ s u v lim hu hv)⟩⟩
      else none
    | _ => none
  | _ => none

def select (t l r : Binary) : Binary := fun x y =>
  match t x y with
  | .ctor ``Bool.true .. => l x y
  | .ctor ``Bool.false .. => r x y
  | _ => .stuck ``Bool

def choose (cond : Step env i body .bool) (yes : Step env i a ty) (no : Step env i b ty)
    (ok : ∀ p : Program, Branch.Select (contextAt env p) e body b a) : Step env i e ty :=
  ⟨select cond.run yes.run no.run,by
    intro p ρ s x y lim hx hy
    unfold select
    rcases cond.valid p ρ s x y lim hx hy with ⟨flag,eq,h⟩|⟨why,eq⟩
    · change cond.run x y = .bool flag at eq
      rw [eq]
      have lift := ok p ρ flag h
      cases flag with
      | false => exact ScalarType.observes (no.valid p ρ s x y lim hx hy) lift
      | true => exact ScalarType.observes (yes.valid p ρ s x y lim hx hy) lift
    · change cond.run x y = .stuck why at eq
      rw [eq]
      exact ty.stuck _ _ _ _⟩

def selectOption (checks : BranchChecks env) (std : Decisions env) (form : Build env i) :
    (e : Expr) → Option (Step env i e (.option .nat))
  | .app (.app (.app (.app (.app (.const ``ite [_]) ty) prop) d) yes) no => do
    let ⟨ok⟩ ← checks.iteRule.get
    return choose (← test std form prop d) (← option form yes) (← option form no)
      fun p => Branch.select (c := contextAt env p) ok fun ρ =>
        ⟨_,subst_closed ρ d ty prop yes no,rfl,rfl,rfl,fun _ h =>
          (Branch.decideInv (c := contextAt env p) (prop := ρ.read prop) (inst := ρ.read d)
            std.proj h).gives⟩
  | _ => none

def capture (Γ : List Slot) (ds : DeclBuffer env) (i : Nat) :
    Option {x : Output env Γ (.bvar i) ds // x.decls = ds ∧ x.data? = some .nat} :=
  match h : Γ[i]? with
  | some (.value .nat) => some ⟨.var i (.data .nat) h,rfl,rfl⟩
  | some (.value (.natCase _)) => some ⟨KnownCase.read h,rfl,rfl⟩
  | _ => none

def call (Γ : List Slot) (ds : DeclBuffer env) (name : Name)
    (src : Expr) (input : Output env Γ src ds) (i : Nat) (out : ScalarType)
    (fallback : Unit → Option (Output env Γ e ds)) (fn : Binary)
    (ok : ∀ (p : Program) (ρ : Locals), EnoughBytes (contextAt env p) → ∀ {v w s},
      (NatRep (contextAt env p)).holds (v,s) (ρ.subst i) →
      (ChunkRep (NatRep (contextAt env p))).holds (w,s) (ρ.read src) →
      (out.rep (contextAt env p)).holds (fn v w,s) (ρ.read e)) :
    Option (Output env Γ e ds) := do
  let some ⟨cap,eq,left⟩ := capture Γ ds i | fallback ()
  let x : Output env Γ src cap.decls := eq.symm ▸ input
  let some ⟨.nat,right⟩ := x.list? | fallback ()
  return .strictPair (A := .nat) (B := .chunk .nat) (R := out) name fn cap x (cap.data left) right ok

def pred (std : Decisions env) (form : Build env i) :
    (e : Expr) → Option (Step env i e .bool)
  | .app (.app (.const ``Decidable.decide []) prop) d => test std form prop d
  | _ => none

def pairCase : Derive.Case :=
  [⟨.call 0 [],``Prod.mk,[.hole 1,.hole 2]⟩]

def pairType (a b : ScalarType) :=
  ScalarType.record ``Prod.mk 0 (.cons a (.cons b .nil))

-- The two fields are supplied by the matcher. Holes 6 and above
-- refer to the open environment of the callback.
def binding (ρ : Locals) (t a b : Spec.Term) : Nat → Spec.Term
  | 0 => t
  | 1 => a
  | 2 => b
  | i => ρ.subst (i-6)

theorem fillBinding (ρ : Locals) (t a b : Spec.Term) (e : Expr) (d : Nat) :
    Soundness.fill (binding ρ t a b) (operator d e) = Spec.read e d ρ.subst := by
  induction e generalizing d <;> simp_all only [Spec.read, operator, Soundness.fill]
  split
  · rfl
  · simp [Soundness.fill,binding]

def update (f : Binary) (cap : Value) : Value → Value
  | .ctor n k #[x,y] => .ctor n k #[x, f y cap]
  | _ => .stuck `expectedPair

theorem update_sound {c : Refinement.Context} {fn : Expr} {cap : Value} {s : Store}
    {f : Binary} {key : Name} {g : Pattern} {tyA tyB : ScalarType}
    (rule : Derive.run c.env c.limit pairCase (.app (operator 0 fn) (.hole 0)) = some
      (.ctor ``Prod.mk [.hole 1,.app (.app g (.hole 2)) (.hole (i+6))]))
    (bounded : g.bounded 0) (checked : Unsigned.operation c key g)
    (op : NatPrimitive key tyB) (impl : scalar? key = some (.binary f))
    (lim : EnoughBytes c) (ρ : Locals) (hc : (NatRep c).holds (cap,s) (ρ.subst i)) :
    TraversalRule.Callback ((pairType tyA .nat).rep c) ((pairType tyA tyB).rep c)
      s (update f cap) (ρ.read fn) := by
  intro v t ht hv s'
  rcases hv with ⟨⟨vs⟩,eq,us,ret,fields⟩|⟨why,eq⟩
  case inr =>
    change v = .stuck why at eq
    subst v
    exact .inr ⟨_,rfl⟩
  change v = .ctor ``Prod.mk 0 ⟨vs⟩ at eq
  subst v
  change RecordFields c [_,_] vs us at fields
  cases fields with
  | @cons _ x _ a _ _ ca ha rest =>
    cases rest with
    | @cons _ y _ b _ _ cb hb rest =>
      cases rest
      let σ := binding ρ t a b
      have cl : ∀ i, Soundness.Closed (σ i) := by
        intro j
        unfold σ binding
        split <;> first | assumption | exact ρ.closed _
      have holds : Soundness.holds c.model σ pairCase := by
        intro z hz
        obtain rfl : z = _ := List.mem_singleton.mp hz
        exact ⟨_,ret.eventually,fun _ => rfl⟩
      have val : Returns c (Soundness.fill σ (.app (operator 0 fn) (.hole 0))) []
          (.ctor ``Prod.mk [a, Soundness.fill σ (.app (.app g (.hole 2)) (.hole (i+6)))]) :=
        .of_gives (Soundness.run_ok cl holds rule ⟨0,fun _ _ => rfl⟩)
      change Returns c (.app (Soundness.fill σ (operator 0 fn)) t) [] _ at val
      rw [fillBinding] at val
      refine .inl ⟨#[x,f y cap],rfl,_,val,.cons ca ha (.cons ?_ (fun u => ?_) .nil)⟩
      · exact Soundness.fill_closed cl (by simp [Pattern.bounded,bounded])
      · have val := Fusion.applyOp (x := y) (y := cap) op impl lim (hb s) hc
        have capEq : σ (i+6) = ρ.subst i := by simp [σ,binding]
        rw [← capEq] at val
        exact ScalarType.restate (ScalarType.observes val
          (Unsigned.operation_ok (a := .hole 2) (b := .hole (i+6)) checked cl rfl rfl)) u

-- Recognize (a,n) ↦ (a,op n k) through generated pair matchers, with
-- the operator, the untouched field and the captured slot checked separately.
def mapPairs (ops : Ops) (lists : ListChecks env)
    (Γ : List Slot) (ds : DeclBuffer env) (u v : Level) (α β fn src : Expr)
    (input : Output env Γ src ds) :
    Option (Output env Γ (.app (.app (.app (.app (.const ``List.map [u,v]) α) β) fn) src) ds) := do
  guard (Derive.fits 256 [fn])
  let c := context env
  match shape : Derive.run c.env c.limit pairCase (.app (operator 0 fn) (.hole 0)) with
  | some (.ctor ``Prod.mk [.hole 1,.app (.app g (.hole 2)) (.hole (i+6))]) =>
    let some (.binary key) := Derive.run c.env c.limit [] (.app (.app g (.hole 4)) (.hole 5)) | none
    let ⟨ty,op⟩ ← ops key
    let .isTrue checked := (inferInstance : Decidable (g.bounded 0 ∧ Unsigned.operation c key g)) | none
    let .isTrue ok := lists.map.get | none
    match impl : scalar? key with
    | some (.binary f) =>
      let ⟨cap,eq,left⟩ ← capture Γ ds i
      let x : Output env Γ src cap.decls := eq.symm ▸ input
      let ⟨.record ``Prod.mk 0 (.cons a (.cons .nat .nil)),right⟩ ← x.list? | none
      let run := fun y w =>
        Selector.copy (update f y) (.ctor ``List.nil 0 #[]) (maxItems+1) maxItems w []
      return .strictPair (A := .nat) (B := .chunk (pairType a .nat)) (R := .chunk (pairType a ty))
        ``List.map run cap x (cap.data left) right fun p ρ lim _ _ _ l r =>
        TraversalRule.map (c := contextAt env p) (ty := pairType a ty) ok
          (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed fn) (ρ.read_closed src)
          (update_sound (c := contextAt env p) (tyA := a) shape checked.1 checked.2 op impl lim ρ l) r _
    | _ => none
  | _ => none

def map (ops : Ops) (nums : Option (PLift (Numerals env))) (lists : ListChecks env)
    {Γ : List Slot} {ds : DeclBuffer env} (u v : Level) (α β fn xs : Expr) (input : Output env Γ xs ds) :
    Option (Output env Γ (.app (.app (.app (.app (.const ``List.map [u,v]) α) β) fn) xs) ds) := do
  let forms := fun i e => do
    (build ops (← nums).down ds.projections (i+1) 32 e).run' 64
  match (dependent := true) fn with
  | .lam n dom body bi =>
    if body.isApp && body.appArg!.isLambda then
      if let some x := mapPairs ops lists Γ ds u v α β (.lam n dom body bi) xs input then return x
    let i+2 := body.looseBVarRange | none
    let f ← forms i body
    let z : Step env i body .nat := ⟨f.body.compile,f.sound⟩
    if let .isTrue ok := lists.map.get then
      call Γ ds ``List.map xs input i (.chunk .nat) (fun _ => none)
        (fun v w => Selector.copy (z.run v) (.ctor ``List.nil 0 #[]) (maxItems+1) maxItems w [])
        fun p ρ lim _ _ _ l r => TraversalRule.map (c := contextAt env p) (ty := .nat) ok
          (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed (.lam n dom body bi)) (ρ.read_closed xs)
          (z.callback ρ lim l n dom bi) r _
    else none
  | _ => none

def selectTraversal (ops : Ops) (nums : Option (PLift (Numerals env)))
    (std : Option (PLift (Decisions env))) (checks : BranchChecks env)
    (lists : ListChecks env) (next fallback : Lower env)
    (Γ : List Slot) (e : Expr) (ds : DeclBuffer env) :
    Option (Unit → Option (Output env Γ e ds)) := do
  let forms := fun i e => do
    (build ops (← nums).down ds.projections (i+1) 32 e).run' 64
  match (dependent := true) e with
  | .app (.app (.app (.const ``List.any [u]) α) xs) (.lam n dom body bi) =>
    let i+2 := body.looseBVarRange | none
    let z ← pred (← std).down (forms i) body
    if let .isTrue ok := lists.any.get then
      return fun _ => do
        let x ← next Γ xs ds
        call Γ ds ``List.any xs x i .bool
          (fun _ => x.bindFirst fallback (.app (.const ``List.any [u]) α) (.lam n dom body bi))
          (fun v w => Traversal.any z.run v maxItems w)
          fun p ρ lim _ _ _ l r => TraversalRule.any (c := contextAt env p) (fn := z.run) ok
            (ρ.read_closed α) (ρ.read_closed (.lam n dom body bi)) (ρ.read_closed xs)
            (z.callback ρ lim l n dom bi) r _
    else none
  | .app (.app (.app (.const ``List.filter [u]) α) (.lam n dom body bi)) xs =>
    let i+2 := body.looseBVarRange | none
    let z ← pred (← std).down (forms i) body
    if let .isTrue ok := lists.filter.get then
      return fun _ => do
        let x ← next Γ xs ds
        call Γ ds ``List.filter xs x i (.chunk .nat)
          (fun _ => x.bindLast fallback (.app (.app (.const ``List.filter [u]) α) (.lam n dom body bi)))
          (fun v w => Traversal.collect (Traversal.keep z.run) v maxItems w [])
          fun p ρ lim _ _ _ l r => TraversalRule.filter (c := contextAt env p) (ty := .nat) (fn := z.run) ok
            (ρ.read_closed α) (ρ.read_closed (.lam n dom body bi)) (ρ.read_closed xs)
            (z.callback ρ lim l n dom bi) r _
    else none
  | .app (.app (.app (.app (.const ``List.filterMap [u,v]) α) β) (.lam n dom body bi)) xs =>
    let i+2 := body.looseBVarRange | none
    let z ← selectOption checks (← std).down (forms i) body
    if let .isTrue ok := lists.filterMap.get then
      return fun _ => do
        let x ← next Γ xs ds
        call Γ ds ``List.filterMap xs x i (.chunk .nat)
          (fun _ => x.bindLast fallback (.app (.app (.app (.const ``List.filterMap [u,v]) α) β) (.lam n dom body bi)))
          (fun v w => Traversal.collect z.run v maxItems w [])
          fun p ρ lim _ _ _ l r => TraversalRule.filterMap (c := contextAt env p) (ty := .nat) (fn := z.run) ok
            (ρ.read_closed α) (ρ.read_closed β) (ρ.read_closed (.lam n dom body bi)) (ρ.read_closed xs)
            (z.callback ρ lim l n dom bi) r _
    else none
  | _ => none

/-! ## Native `Nat` left folds (`List.foldl` / `List.foldr`) -/

def FoldStep (c : Refinement.Context) (combine : Binary) (f : Spec.Term) : Prop :=
  ∀ ⦃v x z u s⦄, Soundness.Closed z → Soundness.Closed u →
    (NatRep c).holds (v,s) z → (NatRep c).holds (x,s) u →
    (NatRep c).holds (Traversal.combineStep combine v x,s) (.app (.app f z) u)

def foldCall (fn : Expr) : Pattern := .app (.app (raw [] 0 fn) (.hole 4)) (.hole 5)

theorem foldOperation {c : Refinement.Context} {fn : Expr} {n : Name} {combine : Binary}
    (closed : Inline.closedAt 0 fn) (limit : EnoughBytes c)
    (check : Derive.run c.env c.limit [] (foldCall fn) = some (.binary n))
    (op : NatPrimitive n .nat) (impl : scalar? n = some (.binary combine)) (ρ : Locals) :
    FoldStep c combine (ρ.read fn) := by
  intro v x z u s cz cu left right
  rcases left with ⟨m,eq,hm,ha⟩|⟨why,eq⟩
  · change v = .nat m at eq; subst v
    rcases right with ⟨k,eq,hk,hb⟩|⟨why,eq⟩
    · change x = .nat k at eq; subst x
      refine (op.sound limit impl hm hk ha hb s).imp_left fun ⟨i,eq,fit,ret⟩ => ⟨i,eq,fit,?_⟩
      obtain ⟨j,hj⟩ := ret.unapp.unapp.eventually
      let σ := Soundness.slots z z z z z u z
      have result := Soundness.run_ok (ctx := c.model) (Soundness.slots_closed cz cz cz cz cz cu cz)
        (fun _ h => by contradiction) check ⟨j, fun l h => hj (l+1) (by omega)⟩
      simp only [foldCall,Soundness.fill,Soundness.fill_raw] at result
      rw [Inline.readAt closed _ ρ.subst 0] at result
      exact .of_gives result
    · change x = .stuck why at eq; subst x; exact .inr ⟨why,rfl⟩
  · change v = .stuck why at eq; subst v; exact .inr ⟨why,rfl⟩

theorem foldCorrect {c : Refinement.Context} {a b f z t : Spec.Term} {v init : Value}
    {p q : Pattern} {s : Store} {combine : Binary} {xs : List Value} {r : Option Value}
    (spec : Soundness.LoopSpec c.model .foldl p) (step : FoldStep c combine f)
    (ca : Soundness.Closed a) (cb : Soundness.Closed b) (cf : Soundness.Closed f)
    (cz : Soundness.Closed z) (ct : Soundness.Closed t)
    (acc : (NatRep c).holds (init,s) z) (layout : Chunk.Layout v xs r)
    (sp : ArrayOps.Spine c.model (fun x z => (NatRep c).holds (x,s) z) xs r t)
    (nil : Derive.run c.env c.limit [Loop.nilInput] q = some (.call 3 []))
    (cons : Derive.run c.env c.limit [Loop.consInput] q = some (.jump (Soundness.tailPattern .foldl p)))
    (fresh : ∀ x y, Soundness.fill (Soundness.slots a b f z t x y) q =
      Soundness.fill (Soundness.slots a b f z t) q)
    (fuel : Nat) :
    (NatRep c).holds (Traversal.fold combine fuel init v,s)
      (Soundness.fill (Soundness.slots a b f z t) q) := by
  have cs : Soundness.Closed .stuck := fun _ _ => rfl
  let Inv : Pattern × Spec.Term → Value → Spec.Term → Prop := fun st val t' =>
    Soundness.Closed st.2 ∧ (NatRep c).holds (val,s) st.2 ∧
    Derive.run c.env c.limit [Loop.nilInput] st.1 = some (.call 3 []) ∧
    Derive.run c.env c.limit [Loop.consInput] st.1 = some (.jump (Soundness.tailPattern .foldl p)) ∧
    ∀ x y, Soundness.fill (Soundness.slots a b f st.2 t' x y) st.1 =
      Soundness.fill (Soundness.slots a b f st.2 t') st.1
  let Post : Pattern × Spec.Term → Value → Spec.Term → Prop := fun st res t' =>
    (NatRep c).holds (res,s) (Soundness.fill (Soundness.slots a b f st.2 t') st.1)
  refine TraversalRule.foldAux (Inv := Inv) (Post := Post)
    (fun _ why _ => .inr ⟨why,rfl⟩) ?_ ?_ (σ := (q,z)) ct ⟨cz,acc,nil,cons,fresh⟩ layout sp fuel
  · intro st val t' ct' ⟨cz',acc',nil',_,_⟩ g
    refine acc'.imp_left fun ⟨n,eq,fit,ret⟩ => ⟨n,eq,fit, Returns.of_gives
      (Soundness.run_ok (ctx := c.model) (Soundness.slots_closed ca cb cf cz' ct' cs cs) ?_ nil' ret.gives)⟩
    intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,g,fun _ => rfl⟩
  · intro st val x t' u w ct' hu hw ⟨cz',acc',_,cons',fresh'⟩ hv hg
    have updated : Soundness.Closed (.app (.app f st.2) u) := fun y i => by
      simp only [Spec.subst,cf y i,cz' y i,hu y i]
    refine .inr ⟨(p, .app (.app f st.2) u),
      ⟨updated, step cz' hu acc' hv, spec.nil, spec.cons, fun _ _ => spec.fresh ..⟩,
      fun res hres => ?_⟩
    dsimp only [Post] at hres ⊢
    rw [← fresh' u w]
    refine hres.imp_left fun ⟨n,eq,fit,ret⟩ => ⟨n,eq,fit, Returns.of_gives
      (Soundness.run_ok (ctx := c.model) (Soundness.slots_closed ca cb cf cz' ct' hu hw) ?_ cons' ?_)⟩
    · intro i hi; obtain rfl := List.mem_singleton.mp hi; exact ⟨_,hg,fun _ => rfl⟩
    · rw [Soundness.job, Soundness.tailPattern_eq spec]; exact ret.gives

theorem foldCode {c : Refinement.Context} {prog : Program} {Γ : List Slot} {i : Nat}
    {x y : Code} {combine : Binary} {α β fn acc src : Expr} {univ other : Level}
    (ok : Loop.detect? c.env c.limit ``List.foldl 2 = some .foldl)
    (step : ∀ ρ : Locals, EnoughBytes c → FoldStep c combine (ρ.read fn))
    (bound : i < prog.decls.size)
    (impl : Implements prog.decls[i]!.op (.binary (Traversal.fold combine (maxItems+1))))
    (initial : NatCode c prog Γ x acc .nat) (input : NatCode c prog Γ y src (.chunk .nat)) :
    NatCode c prog Γ (.call i #[x,y])
      (.app (.app (.app (.app (.app (.const ``List.foldl [univ,other]) α) β) fn) acc) src) .nat := by
  apply NatCode.ofSucc
  intro _ ρ limit bindings d s valid
  refine Realizes.binaryPrim valid bound impl
    (fun _ h => Realizes.demandOfEval (ty := .nat) h (initial.ready limit bindings))
    (fun _ h => Realizes.demandOfEval (ty := .chunk .nat) h (input.ready limit bindings)) ?_
  intro init v _ s' hi hv
  obtain ⟨xs,r,layout,sp⟩ := Chunk.expose hv
  obtain ⟨_,_,spec,nil,cons,_⟩ := Soundness.detect_ok (ctx := c.model) ok
  have result := foldCorrect spec (step ρ limit) (ρ.read_closed α) (ρ.read_closed β)
    (ρ.read_closed fn) (ρ.read_closed acc) (ρ.read_closed src)
    (ScalarType.restate (ty := .nat) hi s') layout (sp s') nil cons (fun _ _ => rfl) (maxItems+1)
  unfold binaryResult; split
  · exact .inr ⟨_,rfl⟩
  · split
    · exact .inr ⟨_,rfl⟩
    · exact result

def emitFold {Γ : List Slot} {ds : DeclBuffer env}
    (u v : Level) (α β fn : Expr) {acc src : Expr}
    (law : Loop.detect? (context env).env (context env).limit ``List.foldl 2 = some .foldl)
    (lookup : (n : Name) → Option { ty // NatPrimitive n ty })
    (y : Output env Γ src ds) (x : Output env Γ acc y.decls) :
    Option (Output env Γ (.app (.app (.app (.app (.app (.const ``List.foldl [u,v]) α) β) fn) acc) src) ds) := do
  let ⟨ok⟩ ← Inline.smallClosed? fn
  match check : Derive.run (context env).env (context env).limit [] (foldCall fn) with
  | some (.binary n) =>
    let ⟨.nat, op⟩ ← lookup n | none
    let ⟨.nat, input⟩ ← y.list? | none
    if init : x.data? = some .nat then
      match impl : scalar? n with
      | some (.binary combine) =>
        let decl : Decl := ⟨``List.foldl,2,3,0,.prim (.binary (Traversal.fold combine (maxItems+1))),false⟩
        return .scalar (x.decls.push decl) (.call x.decls.size #[x.code,y.code]) .nat
          (y.grows.trans (x.grows.trans (.push decl))) fun p fields hp => by
            obtain ⟨lt,atIndex⟩ := hp.last
            have before := (Extends.push decl).trans hp
            exact foldCode law (fun ρ limit => foldOperation ok limit check op impl ρ) lt
              ⟨_,_,by rw [atIndex]⟩ (x.data init p fields before)
              (input p fields (x.grows.trans before))
      | _ => none
    else none
  | _ => none

def lowerFold (checks : ListChecks env)
    (lookup : (n : Name) → Option { ty // NatPrimitive n ty })
    (next fallback : Lower env) : Lower env := fun Γ e ds =>
  match e with
  | .app (.app (.app (.app (.app (.const n [u,v]) α) β) fn) acc) src => do
    if n == ``List.foldr && !EmptyLoop.direct env src then return ← fallback Γ _ ds
    let y ← next Γ src ds
    if n == ``List.foldr && !(y.result matches .data (.emptyList _)) then
      return ← fallback Γ _ ds
    let x ← next Γ acc y.decls
    if let some z := EmptyLoop.fold n u v α β fn y x then return z
    let run := fun k => y.bindBoth x k (.app (.app (.app (.const n [u,v]) α) β) fn)
    if h : n = ``List.foldl then
      if let .isTrue law := checks.foldl.get then
        let z := x.foldInput α
        if let some out := emitFold u v α β fn law lookup y z then return h.symm ▸ out
        if ds.layouts.allowRetry then
          if let some attempt := Walk.selectFold u v α β fn law next y z then
            if let some out := attempt () then return h.symm ▸ out
            return ← run fallback.withoutRetry
    run fallback
  | e => fallback Γ e ds

end Lean.Kernel.VM.Core.Fuse.Scan
