/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Init.Prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Core.NatMatch
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement.Predecessor
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Initial
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Branch
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Conditional
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-! A conditional evaluates its test and one arm. -/

namespace Lean.Kernel.VM.Core
open Lean Derive Refinement
open Soundness (slots slots_closed Closed)

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

-- Substitute a dependent branch's proof when the branch is loaded.
def prepareArm (e : Expr) : Expansion fun ρ => ρ.read e :=
  match e with
  | .app f x => (beta f [x]).getD ⟨.app f x, fun _ => .refl⟩
  | e => ⟨e,fun _ => .refl⟩

def delayedArm (Γ : List Slot) (e : Expr) (ty : ScalarType) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  let z ← Deferred.delay Γ e ty ds (fun a => some (prepareArm a).expr)
  return .scalar z.decls (.block ds.size 0) ty z.grows fun p fields keep =>
    NatCode.expand (fun ρ => ((prepareArm e).valid ρ).observes) (z.sound p fields keep)

def arm (next : Lower env) (hint : Option ScalarType) : Lower env := fun Γ e ds => do
  match (dependent := true) e with
  | .app (.lam n dom body bi) x =>
    -- Substituting each proof through the remaining branches of a chain
    -- of dependent conditionals would repeatedly traverse the same suffix.
    if x.isAppOf ``Decidable.reflects_decide && body.isAppOf ``dite then
      let code ← next (.value .erased :: Γ) body ds
      let seen : Output env Γ (.letE n dom x body false) ds := .letE .erased code
      return seen.expand fun _ => Inline.share
    if body.data.approxDepth ≥ 12 then
      if let some ty := hint then
        if let some z := delayedArm Γ (.app (.lam n dom body bi) x) ty ds then return z
    let z ← beta (.lam n dom body bi) [x]
    let r ← next Γ z.expr ds
    return r.expand fun ρ => z.valid ρ
  | e => next Γ e ds

def MethodBranch (env : Decls) (Γ : List Slot) (e cond no yes : Expr)
    (ds : DeclBuffer env) :=
  (x : Output env Γ cond ds) → (a : Output env Γ no x.decls) → (b : Output env Γ yes a.decls) →
    x.data? = some .bool → Option (Output env Γ e ds)

def methods {e cond no yes : Expr} (check : Nat → Bool)
    (select : ∀ p k, check k → CallbackCases.Select (contextAt env p) e cond no yes k) :
    MethodBranch env Γ e cond no yes ds :=
    fun x a b h => do
      let ⟨.more args out,l,r⟩ ← Widen.combine a.result b.result | none
      if ok : check (CallbackCases.arity (.more args out)) then
        return ⟨b.decls,.cases ``Bool x.code #[``Bool.false,``Bool.true] #[a.code,b.code],
          .more args out,x.grows.trans (a.grows.trans b.grows),by
            intro p view keep
            exact CallbackCases.choose (args := args) (ret := out) (arms := #[a.code,b.code])
              (fun _ => by rw [view]; rfl) (select p _ ok)
              (Branch.plain (x.data h p view (a.grows.trans (b.grows.trans keep))).demand)
              ((a.joined _ l).sound p view (b.grows.trans keep))
              ((b.joined _ r).sound p view keep)⟩
      else none

def methodBranch (lib : Decisions env) (n : Name) (u : Level)
    (ty prop d yes no : Expr) :
    MethodBranch env Γ (CallbackCases.conditional n u ty prop d yes no)
      (.app (.app (.const ``Decidable.decide []) prop) d)
      (CallbackCases.selected n prop d no) (CallbackCases.selected n prop d yes) ds :=
  methods (CallbackCases.selectsBranch (context env) n)
    (fun _ _ => CallbackCases.decideSelect lib.proj)

-- A small call can hide the construction of a large record.
def largeCall (env : Decls) (e : @& Expr) : Bool := Id.run do
  let .app _ (.bvar _) := e | return false
  let .const n _ := e.getAppFn | return false
  let some (.defnInfo d) := env.find? n | return false
  let body := d.value.getLambdaBody
  unless body.data.approxDepth ≥ 12 && d.value.getNumHeadLambdas == e.getAppNumArgs do
    return false
  let .const ctor _ := body.getAppFn | return false
  let some (.ctorInfo _) := env.find? ctor | return false
  return e.getAppArgs.all Expr.isBVar

-- A composition can hide a deep branch even when its sibling just
-- forwards a variable. Estimate its cost without substituting arguments.
def callDepth (env : Decls) (e : Expr) : Nat := Id.run do
  let .app _ x := e | return 0
  let .const n _ := e.getAppFn | return 0
  let some (.defnInfo d) := env.find? n | return 0
  unless d.value.getNumHeadLambdas == e.getAppNumArgs do return 0
  return d.value.getLambdaBody.approxDepth.toNat + callDepth env x

def composed (env : Decls) (e other : Expr) : Bool :=
  other.data.approxDepth ≤ 1 && e.data.approxDepth < 12 &&
    e.isApp && e.appArg!.isApp && e.appArg!.hasLooseBVars && callDepth env e ≥ 12

def deferArm (composed : Bool) (next : Lower env) (ty : Option ScalarType) : Lower env := fun Γ e ds => do
  if composed || e.data.approxDepth ≥ 12 || (ty.isSome && largeCall env e) then
    if let some out := ty.bind fun t => Deferred.suspend Γ e t ds then return out
  next Γ e ds

-- Project through a conditional before asking the VM to represent either
-- arm. A recursion history has projections but no standalone VM value.
def fieldsAt : List Nat → Expr → Expr
  | [], e => e
  | i::is, e => fieldsAt is (.proj ``PProd i e)

theorem projectAt {c : Refinement.Context} {ρ : Locals} {a b : Expr} (path : List Nat)
    (step : Reduces c (ρ.read a) (ρ.read b)) :
    Reduces c (ρ.read (fieldsAt path a)) (ρ.read (fieldsAt path b)) := by
  induction path generalizing a b with
  | nil => exact step
  | cons i is ih =>
    exact ih (a := .proj ``PProd i a) (b := .proj ``PProd i b) (step.project _ _)

theorem selectAt {c : Refinement.Context} {e cond no yes : Expr}
    (path : List Nat) (source : Branch.Select c e cond no yes) :
    Branch.Select c (fieldsAt path e) cond (fieldsAt path no) (fieldsAt path yes) := by
  match path with
  | [] => exact source
  | i::is =>
    intro ρ b test
    have h := projectAt (ρ := ρ) (a := .proj ``PProd i e)
      (b := .proj ``PProd i (if b then yes else no)) is ((source ρ b test).project _ _)
    cases b <;> exact h.observes

-- Match on the path before passing the compiled arms. Substituting it
-- in the body of `branch` can duplicate both calls to `lowerArm`.
def methodsAt {e cond no yes : Expr} {ds : DeclBuffer env}
    (methods : MethodBranch env Γ e cond no yes ds) (path : List Nat) :
    MethodBranch env Γ (fieldsAt path e) cond (fieldsAt path no) (fieldsAt path yes) ds :=
  match path with
  | [] => methods
  | _::_ => fun _ _ _ _ => none

-- A dependent motive can select different scalar types. Only a runtime
-- tag that identifies the entire representation permits a later projection.
def insertScalar (x xs : ScalarType) : Option (Widen.Join x xs) := do
  guard (Widen.scalarTag x).isSome
  let ⟨_,member⟩ ← Widen.scalarChoice x xs
  if let some ⟨w⟩ := member then return ⟨xs,w,.refl⟩
  return ⟨.choice x xs,fun _ _ _ h => .inl h,fun _ _ _ h => .inr h⟩

def joinScalars (b : ScalarType) : (a : ScalarType) → Option (Widen.Join a b)
  | .choice x xs => do
    guard (Widen.scalarTag x).isSome
    let ⟨ty,l,r⟩ ← joinScalars b xs
    let ⟨out,h,w⟩ ← insertScalar x ty
    return ⟨out,fun c v t a => a.elim (h c v t) ((l.trans w) c v t),r.trans w⟩
  | x => insertScalar x b

def branch (path : List Nat) (next : Lower env) {e : Expr} (type cond no yes : Expr)
    (source : ∀ p, Branch.Select (contextAt env p) e cond no yes)
    (ds : DeclBuffer env) (methods : MethodBranch env Γ e cond no yes ds) :
    Option (Output env Γ (fieldsAt path e) ds) := do
  -- Unfolding the conditional would retry the same unavailable test.
  let some x := next.expect .bool Γ cond ds | return blockedCall Γ (fieldsAt path e) ds .bottom
  if x.result matches .data .bottom then return blockedCall Γ (fieldsAt path e) ds .bottom
  let left := composed env no yes
  let right := composed env yes no
  let (layouts, result) := if path.isEmpty &&
      (left || right || no.data.approxDepth ≥ 12 || yes.data.approxDepth ≥ 12) then
      cachedSignature env Γ type x.decls.layouts (complete := true)
    else (x.decls.layouts, none)
  let x := {x with decls := {x.decls with layouts}}
  let hint := match result with
    | some (.data t) => some t
    | _ => none
  let emit := fun extra => arm (deferArm extra next hint) hint
  let a := lowerArm (emit left) Γ (fieldsAt path no) x.decls
  let b := lowerArm (emit right) Γ (fieldsAt path yes) a.decls
  if h : x.data? = some .bool then
    match ha : a.data?, hb : b.data? with
    | some left, some right =>
      let ⟨ty,l,r⟩ ← Widen.common left right <|> joinScalars right left
      return .scalar b.decls (.cases ``Bool x.code #[``Bool.false, ``Bool.true] #[a.code,b.code]) ty
        ((x.grows.trans a.grows).trans b.grows) fun p fields keep => by
          exact Branch.cases (fun _ => by rw [fields]; rfl) (selectAt path (source p))
            (Branch.plain (x.data h p fields (a.grows.trans (b.grows.trans keep))).demand)
            (l.code (a.data ha p fields (b.grows.trans keep))) (r.code (b.data hb p fields keep))
    | _, _ => methodsAt methods path x a b h
  else none

theorem subst_closed (ρ : Locals) (x ty prop yes no : Expr) :
    ∀ i, Closed (slots (ρ.read x) (ρ.read ty) (ρ.read prop) (ρ.read yes) (ρ.read no)
      .stuck .stuck .stuck i) :=
  slots_closed (ρ.read_closed _) (ρ.read_closed _) (ρ.read_closed _) (ρ.read_closed _)
    (ρ.read_closed _) (fun _ _ => rfl) (fun _ _ => rfl)

def condTest :=
  Pattern.app (.app (.app (.app (.const ``cond 1) (.hole 1))
    (.hole 0)) (.hole 3)) (.hole 4)

def recTest :=
  Pattern.app (.app (.app (.app (.const ``Bool.rec 1) (.hole 1))
    (.hole 4)) (.hole 3)) (.hole 0)

def iteTest :=
  Pattern.app (.app (.app (.app (.app (.const ``ite 1) (.hole 1)) (.hole 2))
    (.hole 0)) (.hole 3)) (.hole 4)

def diteTest :=
  Pattern.app (.app (.app (.app (.app (.const ``dite 1) (.hole 1)) (.hole 2))
    (.hole 0)) (.hole 3)) (.hole 4)

def testArgs :=
  [Pattern.app (.app (.const ``Decidable.reflects_decide 0) (.hole 2)) (.hole 0)]

abbrev CheckedBranch (env : Decls) (pat : Pattern) (input : Head)
    (args : List Pattern := []) :=
  Thunk (Option (PLift (Branch.check (context env) pat input args = true)))

def checkBranch (env : Decls) (pat : Pattern) (input : Head)
    (args : List Pattern := []) : CheckedBranch env pat input args :=
  Thunk.mk fun _ =>
    if h : Branch.check (context env) pat input args then some ⟨h⟩ else none

-- The reduction rules depend on the environment alone.
structure BranchChecks (env : Decls) where
  transports : Thunk (Option (PLift (NatMatch.Transports env))) := Thunk.mk fun _ => NatMatch.transports env
  condRule : CheckedBranch env condTest (.call 0 []) :=
    checkBranch env condTest (.call 0 [])
  recRule : CheckedBranch env recTest (.call 0 []) :=
    checkBranch env recTest (.call 0 [])
  iteRule : CheckedBranch env iteTest (.jump (.proj ``Decidable 0 (.hole 0))) :=
    checkBranch env iteTest (.jump (.proj ``Decidable 0 (.hole 0)))
  diteRule : CheckedBranch env diteTest (.jump (.proj ``Decidable 0 (.hole 0))) testArgs :=
    checkBranch env diteTest (.jump (.proj ``Decidable 0 (.hole 0))) testArgs

theorem diteSelect (lib : Decisions env)
    (ok : Branch.check (context env) diteTest (.jump (.proj ``Decidable 0 (.hole 0))) testArgs)
    (u : Level) (ty prop d yes no : Expr) (p : Program) :
    Branch.Select (contextAt env p) (CallbackCases.conditional ``dite u ty prop d yes no)
      (.app (.app (.const ``Decidable.decide []) prop) d)
      (CallbackCases.selected ``dite prop d no) (CallbackCases.selected ``dite prop d yes) :=
  Branch.select (c := contextAt env p) ok fun ρ =>
    ⟨_,subst_closed ρ d ty prop yes no,rfl,rfl,rfl,fun _ h =>
      (Branch.decideInv (c := contextAt env p) (prop := ρ.read prop) (inst := ρ.read d)
        lib.proj h).gives⟩

def verdict (env : Decls) (b : Bool) (arm : Expr) :
    Option (PLift (∀ (ρ : Locals) (pf : Expr),
      Returns (context env) (.proj ``Decidable 0 (ρ.read (.app arm pf))) [] (boolHead b))) := do
  match (dependent := true) arm with
  | .lam _ _ (.app (.app (.const n []) prop) h) _ =>
    if ok : checkCase (context env)
        (.proj ``Decidable 0 (.app (.app (.const n 0) (.hole 0)) (.hole 1))) [] b then
      return ⟨by
        intro ρ pf
        apply (Reduces.beta (ρ := ρ) (ρ.read_closed pf)).project ``Decidable 0
        let σ := ρ.bind pf
        exact checkCase_sound ok (subst_closed σ prop h h h h) (by intro i v member; contradiction)⟩
    else none
  | _ => none

-- Projecting a decision that returns isTrue or isFalse can expose its original test.
def projectDite (checks : BranchChecks env) (lib : Decisions env)
    (next : Lower env) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ``Decidable 0 e) ds) := do
  match (dependent := true) e with
  | .app (.app (.app (.app (.app (.const ``dite [u]) ty) prop) d) yes) no =>
    let ⟨ok⟩ ← checks.diteRule.get
    let ⟨pos⟩ ← verdict env true yes
    let ⟨neg⟩ ← verdict env false no
    let x ← next Γ (.app (.app (.const ``Decidable.decide []) prop) d) ds
    if h : x.data? = some .bool then
      return .scalar x.decls x.code .bool x.grows fun p view keep => by
        refine NatCode.retype ?_ (x.data h p view keep)
        intro ρ v held
        rcases held with ⟨b,eq,bit⟩ | bad
        · refine .inl ⟨b,eq,?_⟩
          apply (diteSelect lib ok u ty prop d yes no p ρ b bit).project ``Decidable 0
          cases b
          · exact neg ρ (.app (.app (.const ``Decidable.reflects_decide []) prop) d)
          · exact pos ρ (.app (.app (.const ``Decidable.reflects_decide []) prop) d)
        · exact .inr bad
    else none
  | _ => none

def projectTest (checks : BranchChecks env) (lib : Decisions env)
    (next : Lower env) (e : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ``Decidable 0 e) ds) := do
  if e.isAppOf ``dite then return ← projectDite checks lib next e ds
  let ⟨.const n us,args,source⟩ := site e [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  let body := d.value.getLambdaBody
  guard (body.isAppOfArity ``dite 5)
  -- Avoid substituting the operands through long chains of other conditionals.
  guard (body.appArg!.getLambdaBody.getAppNumArgs == 2 &&
    body.appFn!.appArg!.getLambdaBody.getAppNumArgs == 2)
  let z ← instantiate d.value args
  let x ← projectDite (Γ := Γ) checks lib next z.expr ds
  return x.expand fun ρ => by
    have step := (h.unfold.applyMany (args.map ρ.read)).trans (z.valid ρ)
    change Reduces _ (.proj ``Decidable 0 (ρ.read e)) _
    rw [show ρ.read e = apps (.const n us.length) (args.map ρ.read) from source ρ]
    exact step.project ``Decidable 0

theorem matchedMethods {e cond no yes : Expr} {p : Program} {k : Nat}
    (test : NatMatch.Test env cond yes)
    (src : CallbackCases.Select (contextAt env p) e cond no yes k) :
    CallbackCases.Select (contextAt env p) e test.cmp no test.body k := by
  intro ρ σ us size vals b h
  obtain ⟨ret,red⟩ := test.valid ρ b h
  have branch := src ρ σ us size vals b ret
  cases b
  · exact branch
  · exact fun _ value => branch ((red rfl).applyMany us value)

def conditional (checks : BranchChecks env) (std : Option (PLift (Decisions env))) (next : Lower env)
    (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) (path : List Nat := []) :
    Option (Output env Γ (fieldsAt path e) ds) := do
  match (dependent := true) e with
  | .app (.app (.app (.app (.const ``cond [_]) ty) x) yes) no =>
    let ⟨ok⟩ ← checks.condRule.get
    branch path next ty x no yes (fun p => Branch.select (c := contextAt env p) ok fun ρ =>
      ⟨_,subst_closed ρ x ty ty yes no,rfl,rfl,rfl,fun _ h => h.gives⟩) ds
      (methods (CallbackCases.selectsBool (context env) condTest)
        (fun _ _ => CallbackCases.boolSelect (ty := ty) (pat := condTest) (fun _ _ => rfl)))
  | .app (.app (.app (.app (.const ``Bool.rec [_]) ty) no) yes) x =>
    let ⟨ok⟩ ← checks.recRule.get
    branch path next ty x no yes (fun p => Branch.select (c := contextAt env p) ok fun ρ =>
      ⟨_,subst_closed ρ x ty ty yes no,rfl,rfl,rfl,fun _ h => h.gives⟩) ds
      (methods (CallbackCases.selectsBool (context env) recTest)
        (fun _ _ => CallbackCases.boolSelect (ty := ty) (pat := recTest) (fun _ _ => rfl)))
  | .app (.app (.app (.app (.app (.const ``ite [u]) ty) prop) d) yes) no =>
    let lib ← std
    let ⟨ok⟩ ← checks.iteRule.get
    branch path next ty (.app (.app (.const ``Decidable.decide []) prop) d) no yes
      (fun p => Branch.select (c := contextAt env p) ok fun ρ =>
        ⟨_,subst_closed ρ d ty prop yes no,rfl,rfl,rfl,fun _ h =>
          (Branch.decideInv (c := contextAt env p) (prop := ρ.read prop) (inst := ρ.read d)
            lib.down.proj h).gives⟩) ds (methodBranch lib.down ``ite u ty prop d yes no)
  | .app (.app (.app (.app (.app (.const ``dite [u]) ty) prop) d) yes) no =>
    let lib ← std
    let ⟨ok⟩ ← checks.diteRule.get
    let pf := Expr.app (.app (.const ``Decidable.reflects_decide []) prop) d
    let cond := Expr.app (.app (.const ``Decidable.decide []) prop) d
    have source := diteSelect lib.down ok u ty prop d yes no
    match NatMatch.check checks.transports lib.down prop d (.app yes pf) with
    | some test =>
      branch path next ty test.cmp (.app no pf) test.body (fun p => test.select (source p)) ds
        (methods (CallbackCases.selectsBranch (context env) ``dite)
          (fun _ _ ok => matchedMethods test (CallbackCases.decideSelect lib.down.proj ok)))
    | none =>
      branch path next ty cond (.app no pf) (.app yes pf) source ds (methodBranch lib.down ``dite u ty prop d yes no)
  | _ => none

end Lean.Kernel.VM.Core
