/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.Join
import all Lean.Kernel.VM.Core.Beta
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.ProofField
import all Lean.Kernel.VM.Core.Jump
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Maker
import all Lean.Kernel.VM.Refinement.Definition
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Ignored
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Record
import all Lean.Kernel.VM.Refinement.RangeRun
import all Lean.Kernel.VM.Refinement.Word

/-!
Use a lambda's domain to choose its argument representation. Every application
checks that the compiler produced an argument with this representation.
-/

namespace Lean.Kernel.VM.Core
open Lean Refinement

def field (t : MethodResult) (tail : FieldTypes) : FieldTypes :=
  match t with
  | .data ty => .cons ty tail
  | .more args out => .method args out tail

def operand (t : MethodResult) := field t .nil

def signature? : Expr → Option MethodResult
  | .const ``Nat [] => some (.data .nat)
  | .const ``Bool [] => some (.data .bool)
  | .const ``Int [] => some (.data .int)
  | .const ``Unit [] | .const ``PUnit [_] => some (.data (.record ``PUnit.unit 0 .nil))
  | .app (.const ``Fin []) _ => some (.data ForallFin.finTy)
  | .app (.const ``BitVec []) _ => some (.data Word.ty)
  | .mdata _ e => signature? e
  | .forallE _ a b _ => do
    return .more (operand (← signature? a)) (← signature? b)
  | _ => none

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env} {a b : Expr}

theorem jump {c p i slot body}
    (lt : i < p.decls.size) (arity : p.decls[i]!.arity = Γ.length)
    (entry : p.decls[i]!.op = .body body) (x : Parameter c p Γ body b slot) :
    Parameter c p Γ (.jump i #[]) b slot := by
  refine ⟨x.plain, ?_⟩
  intro xs ρ limit slots d s valid
  cases d with
  | zero => rw [eval.eq_def]; exact fun live => False.elim (live rfl)
  | succ d =>
    have same : (moveSlots xs #[]).shrink Γ.length = xs := by
      change xs.shrink Γ.length = xs
      rw [← slots.size]
      exact Array.toList_inj.mp (by simp)
    apply jumpAt lt entry arity same
    exact x.sound limit slots d _ (by rwa [countCall_constants, countCall_memo])

-- The lambda frame already contains its captures followed by its argument.
-- Enter a memoized body without repacking either.
def Output.shareBody (x : Output env Γ b ds) : Output env Γ b ds :=
  let keep : Bool := match x.result, x.code with
    | .more .., .cases .. => Γ.length ≤ 2
    | .data _, .letE (.lam ..) _ => true
    | .data _, .call _ args =>
      args.size >= 4 && args.any (· matches .lam ..) && args.any (· matches .app ..)
    | _, _ => false
  if keep then
    let code := Code.memo x.decls.size x.code
    let d : Decl := ⟨.anonymous,Γ.length,0,0,.body code,false⟩
    ⟨x.decls.push d,.jump x.decls.size #[],x.result,x.grows.trans (.push d),fun p view keep => by
      obtain ⟨lt,atIndex⟩ := keep.last
      apply jump (body := code) lt (by rw [atIndex]) (by rw [atIndex])
      exact (x.sound p view ((Extends.push _).trans keep)).memo ⟨lt,by rw [atIndex]⟩⟩
  else x

def Output.lam {n dom bi} (arg : MethodResult)
    (body : Output env (arg.slot :: Γ) b ds) : Output env Γ (.lam n dom b bi) ds :=
  let body := body.shareBody
  ⟨body.decls,.lam 1 body.code,.more (operand arg) body.result,body.grows,fun p view h => by
    refine Callback.method rfl (by cases arg <;> rfl) (by decide) (by rfl) ?_
    rw [show Cases.frame Γ (operand arg) true = arg.slot :: Γ by cases arg <;> rfl]
    rw [show body.result.rep (contextAt env p) p = body.result.slot.rep (contextAt env p) p by
      cases body.result <;> rfl]
    exact (body.sound p view h).sound⟩

-- An empty frame imposes no conditions on the source substitution.
def Output.closedLam {n dom bi} (arg : MethodResult)
    (body : Output env [arg.slot] b ds) : Output env Γ (.lam n dom b bi) ds :=
  let v := body.shareBody
  ⟨v.decls,.lam 1 v.code true,.more (operand arg) v.result,v.grows,fun p view h => by
    refine ⟨rfl, ?_⟩
    intro vals ρ limit _ d s valid
    have eq : eval p d vals (.lam 1 v.code true) = eval p d #[] (.lam 1 v.code) := by
      cases d <;> rw [eval.eq_def, eval.eq_def] <;> rfl
    rw [eq]
    exact ((Output.lam (Γ := []) (n := n) (dom := dom) (bi := bi) arg body).sound p view h).sound
      limit (Slots.noVars _ ρ) d s valid⟩

theorem component {p : Program} {x : Code} {ty : MethodResult} {ts xs es}
    (arg : Parameter (contextAt env p) p Γ x a ty.slot)
    (tail : Components (contextAt env p) p Γ ts xs es) :
    Components (contextAt env p) p Γ (field ty ts) (x::xs) (a::es) := by
  cases ty with
  | data ty => exact .cons ⟨arg.sound⟩ tail
  | more args ret => exact .method rfl arg tail

structure Items (env : Decls) (Γ : List Slot)
    (args : List Expr) (ds : DeclBuffer env) where
  decls : DeclBuffer env
  types : FieldTypes
  codes : List Code
  grows : Extends ds decls
  valid : ∀ p : Program, HasFields p → Extends decls (linked p) →
    Components (contextAt env p) p Γ types codes args

-- A proof used in a dependent recursive call often also appears in a let.
-- Its consumers must all accept the erased representation.
def item (next : Lower env) : Lower env := fun Γ e ds =>
  next Γ e ds <|> do
    let .const n _ := e.getAppFn | none
    match env.find? n with
    | some (.thmInfo _) => return .erased
    | some (.axiomInfo a) =>
      -- Imported theorems can be visible only through their types.
      guard (isProofType env (a.type.getForallBodyMaxDepth e.getAppNumArgs))
      return .erased
    | _ => none

@[specialize] def itemsWithProofs (next : Expr → Lower env) (Γ : List Slot) :
    Expr → Nat → Option Nat → Nat → (args : List Expr) →
    (ds : DeclBuffer env) → Option (Items env Γ args ds)
  | _, _, _, _, [], ds => some ⟨ds,.nil,[],.refl,fun _ _ _ => .nil⟩
  | type, params, mask, proofs, e::es, ds => do
    let x ← if params > 0 || mask.any fun m => !m.testBit 0 then
        some (if proofs.testBit 0 then (proofField Γ e ds).getD .erased else .erased)
      else item (next type) Γ e ds
    if h : es = [] then
      return ⟨x.decls,field x.result .nil,[x.code],x.grows,fun p view keep => by
        subst es
        exact component (x.sound p view keep) .nil⟩
    let more ← itemsWithProofs next Γ (type.getForallBodyMaxDepth 1) (params-1)
      (mask.map (· >>> 1)) (proofs >>> 1) es x.decls
    return ⟨more.decls,field x.result more.types,x.code :: more.codes,x.grows.trans more.grows,
      fun p view h => component (x.sound p view (more.grows.trans h)) (more.valid p view h)⟩

def items (next : Lower env) (Γ : List Slot) (params : Nat) (mask : Option Nat) :=
  itemsWithProofs (fun _ => next) Γ (.sort .zero) params mask 0

def compatible : Expr → FieldTypes → Bool
  | _, .nil => true
  | .lam _ _ body _, .cons .erased rest => compatible body rest
  | .lam _ dom body _, .cons ty rest =>
    (signature? dom).all (· == .data ty) && compatible body rest
  | .lam _ dom body _, .method a o rest =>
    (signature? dom).all (· == .more a o) && compatible body rest
  | _, _ => false

def lambda (next : Lower env) (fn : Expr) (types : FieldTypes) (ds : DeclBuffer env) :
    Option (Output env Γ fn ds) := do
  let n := Cases.count types
  match equation : Callback.strip n fn with
  | some b =>
    guard (compatible fn types)
    -- A closed callback must not retain its caller's frame in a memo key.
    if !Γ.isEmpty && !fn.hasLooseBVars then
      match types, hfn : fn with
      | .cons elem .nil, .lam name dom body bi =>
        let x ← next [.value elem] body ds
        return hfn.symm ▸ Output.closedLam (n := name) (dom := dom) (bi := bi) (.data elem) x
      | _,_ => pure ()
    if pos : n ≠ 0 then
      let x ← next (Cases.frame Γ types true) b ds
      return ⟨x.decls,.lam n x.code,.more types x.result,x.grows,fun p view h => by
        refine Callback.method rfl rfl pos equation ?_
        rw [show x.result.rep (contextAt env p) p = x.result.slot.rep (contextAt env p) p by
          cases x.result <;> rfl]
        exact (x.sound p view h).sound⟩
    else none
  | none => next Γ fn ds

-- An element can have a more precise representation than its declared type.
-- Expose a named callback's body before choosing its parameter slots.
def named (next : Lower env) (fn : Expr) (types : FieldTypes) (ds : DeclBuffer env) :
    Option (Output env Γ fn ds) := do
  let ⟨.const n us,args,source⟩ := site fn [] | none
  let ⟨d,h⟩ ← definition? env n us.length
  guard (d.value.getNumHeadLambdas ≥ args.length + Cases.count types)
  let z ← instantiate d.value args
  let f ← lambda (Γ := Γ) next z.expr types ds
  return f.expand fun ρ => by
    have src : ρ.read fn = apps (.const n us.length) (args.map ρ.read) := source ρ
    rw [src]
    exact (h.unfold.applyMany _).trans (z.valid ρ)

def immediate (next : Lower env) (fn : Expr) (types : FieldTypes) (ds : DeclBuffer env) :
    Option (Output env Γ fn ds) :=
  if fn.isLambda then lambda next fn types ds
  else named next fn types ds <|> next Γ fn ds

-- A closure may accept a wider set of constructor tags than the actual argument.
def compatibleArgs (actual expected : FieldTypes) : Option (PLift (∀ c p Γ xs es,
    Components c p Γ actual xs es → Components c p Γ expected xs es)) := do
  let ⟨out,_,w⟩ ← Widen.commonFields expected actual
  if ok : out = expected ∧ Cases.count actual = Cases.count expected then
    return ⟨by
      obtain ⟨rfl,size⟩ := ok
      exact fun c _ _ _ _ h => .adapt h size (w c _ _)⟩
  else none

def invoke {e fn : Expr} {args : List Expr} {a b : DeclBuffer env}
    (source : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (args.map ρ.read))
    (f : Output env Γ fn a) (vs : Items env Γ args b) (endDs : DeclBuffer env)
    (grows : Extends ds endDs) (fnOk : Extends f.decls endDs) (argsOk : Extends vs.decls endDs) :
    Option (Output env Γ e ds) := do
  match hf : f.result with
  | .data _ => none
  | .more first out =>
    let ⟨⟨types,ret⟩,call⟩ ← invokeTypes (.more first out) args.length
    let ⟨adapt⟩ ← compatibleArgs vs.types types
    return ⟨endDs,.app f.code vs.codes.toArray,ret,grows,fun p view h => by
      have cb := f.sound p view (fnOk.trans h)
      rw [hf] at cb
      refine Parameter.invoke source cb call ?_
      rw [List.toList_toArray]
      exact adapt _ _ _ _ _ (vs.valid p view (argsOk.trans h))⟩

def unusedMethodArgs (Γ : List Slot) : Expr → Nat
  | .bvar i => match Γ[i]? with
    | some (.method _ _ unused) => unused
    | _ => 0
  | _ => 0

-- A callback can ignore a recursive hypothesis. Preserve its calling
-- convention and pass a stuck value. Forcing it cannot produce a result.
def callbackItems (next : Lower env) (Γ : List Slot) :
    FieldTypes → Nat → (args : List Expr) → (ds : DeclBuffer env) → Option (Items env Γ args ds)
  | _, _, [], ds => some ⟨ds,.nil,[],.refl,fun _ _ _ => .nil⟩
  | expected, unused, e::es, ds => do
    let (x,rest) ← match expected with
      | .nil => none
      | .cons .erased rest => some (Output.erased (Γ := Γ) (e := e) (ds := ds),rest)
      | .cons ty rest => do
        -- A skipped argument's name must not distinguish memo keys.
        let x ← if unused.testBit 0 then some (blockedCallAs Γ e ds ty .anonymous)
          else item next Γ e ds
        pure (x,rest)
      | .method _ _ rest => do pure (← item next Γ e ds,rest)
    let more ← callbackItems next Γ rest (unused >>> 1) es x.decls
    return ⟨more.decls,field x.result more.types,x.code :: more.codes,x.grows.trans more.grows,
      fun p view h => component (x.sound p view (more.grows.trans h)) (more.valid p view h)⟩

def applyAfter (next : Lower env) {e fn : Expr} (f : Output env Γ fn ds) (args : List Expr)
    (source : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (args.map ρ.read)) :
    Option (Output env Γ e ds) := do
  let ⟨(expected,_),_⟩ ← invokeTypes f.result args.length
  let vs ← callbackItems next Γ expected (unusedMethodArgs Γ fn) args f.decls
  if let some call := invoke source f vs vs.decls (f.grows.trans vs.grows) vs.grows .refl then
    return call
  let .collect slot prev narrowed := vs.decls.inputs | none
  let .proj ``PProd 0 (.bvar i) := fn | none
  guard (Γ.length == slot+1+i)
  let ty ← match Γ[i]? with
    | some (.projected ``PProd 0 (.more _ (.data ty))) | some (.below (.more _ (.data ty)) _) => some ty
    | _ => none
  let ⟨wider,_,_⟩ ← Widen.commonFields prev vs.types
  guard (wider != expected)
  -- A failed call is blocked even in the discarded first pass.
  let stop := blockedCall Γ e { vs.decls with inputs := .collect slot wider narrowed } ty
  return ⟨stop.decls,stop.code,stop.result,
    (f.grows.trans vs.grows).trans stop.grows,stop.sound⟩

-- A projected tail has no constructor value. Keep the receiver of
-- its first projection visible through lets and function arguments.
def projectBelow (Γ : List Slot) (env : Decls) (path : List Bool) (e : Expr)
    (fuel : Nat) : Option {r : Nat × List Bool // ∀ ρ : Locals,
      Reduces (context env) (historyAt path (ρ.read e)) (historyAt r.2 (ρ.subst r.1))} := do
  let k+1 := fuel | none
  match he : e with
  | .bvar j =>
    guard ((Γ[j]? matches some (.treeBelow ..)) ||
      (Γ[j]? matches some (.below ..)) && path.all id)
    return ⟨(j,path),fun ρ => by rw [he]; exact .refl⟩
  | .proj ``PProd 0 x =>
    let ⟨r,h⟩ ← projectBelow Γ env (false::path) x k
    return ⟨r,fun ρ => by rw [he]; exact h ρ⟩
  | .proj ``PProd 1 x =>
    let ⟨r,h⟩ ← projectBelow Γ env (true::path) x k
    return ⟨r,fun ρ => by rw [he]; exact h ρ⟩
  | .proj ind i a =>
    let some (x,_) := fieldOf env ind i k a k | none
    let ⟨r,h⟩ ← projectBelow Γ env path x.expr k
    return ⟨r,fun ρ => by rw [he]; exact ((x.valid ρ).followHistory path).trans (h ρ)⟩
  | _ =>
    guard (e.isApp && (e.getAppFn.isConst || e.getAppFn.isLambda))
    let ⟨x,red⟩ ← History.unfoldStep env e
    let ⟨r,h⟩ ← projectBelow Γ env path x k
    return ⟨r,fun ρ => ((red ρ).followHistory path).trans (h ρ)⟩

def mentionsBelow (e : Expr) (i : Nat) : List Slot → Bool
  | [] => false
  | .below .. :: Γ | .treeBelow .. :: Γ => e.hasLooseBVar i || mentionsBelow e (i+1) Γ
  | _ :: Γ => mentionsBelow e (i+1) Γ

def belowReceiver (env : Decls) (Γ : List Slot) (e : Expr) := do
  unless e.isBVar do
    guard (e.hasLooseBVars && (e.isApp || e.isProj) && mentionsBelow e 0 Γ)
  projectBelow Γ env [] e (e.approxDepth.toNat * 2 + 1)

def belowView (env : Decls) (Γ : List Slot) (e : Expr) :
    Option {r : Nat × List Bool // ∀ ρ : Locals,
      Reduces (context env) (treeResult [] (ρ.read e)) (treeResult r.2 (ρ.subst r.1))} := do
  let ⟨r,h⟩ ← belowReceiver env Γ e
  return ⟨r,fun ρ => (h ρ).receiver _ _⟩

-- Keep a history visible when a constructor or conditional carries it
-- to a projection or to the selected arm of a match.
def historyOperand (env : Decls) (Γ : List Slot) (e : Expr) : Bool := Id.run do
  if e.isBVar then return (Γ[e.bvarIdx!]? matches some (.below ..) | some (.treeBelow ..))
  unless e.hasLooseBVars && (e.isApp || e.isProj) && mentionsBelow e 0 Γ do return false
  let k := e.approxDepth.toNat * 2 + 1
  if (projectBelow Γ env [] e k).isSome then return true
  let .const n _ := e.getAppFn | return false
  let fields ← match n with
    | ``ite | ``dite => pure e.getAppArgs[3:]
    | ``cond => pure e.getAppArgs[2:]
    | ``Bool.rec => pure e.getAppArgs[1:3]
    | _ =>
      let some (.ctorInfo info) := env.find? n | return false
      pure e.getAppArgs[info.numParams:]
  return fields.any fun a =>
    if n == ``dite && a.isLambda then (projectBelow (.ignored::Γ) env [] a.bindingBody! k).isSome
    else a.hasLooseBVars && (projectBelow Γ env [] a k).isSome

-- Matcher defaults often receive a proof that does not occur in the body.
def lambdaMask : Expr → Nat → Option Nat
  | _, 0 => some 0
  | .lam _ _ body _, n+1 => do
    let mask ← lambdaMask body n
    return mask * 2 + (if body.hasLooseBVar 0 then 1 else 0)
  | _, _ => none

-- A type parameter determines the representation of later operands.
def typeArgument : Expr → List Expr → Bool
  | .lam _ dom b _, _ :: xs =>
    dom.isSort || (dom.isForall && dom.bindingDomain!.isSort) || typeArgument b xs
  | _, _ => false

def apply (next : Lower env) {e : Expr} (fn : Expr) (args : List Expr)
    (source : ∀ ρ : Locals, ρ.read e = apps (ρ.read fn) (args.map ρ.read)) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  guard (!args.isEmpty)
  match head : fn with
  | .bvar i =>
    match slot : Γ[i]? with
    | some (.maker n tag count) =>
      -- A constructor passed as a function still erases proof fields.
      -- Its parameters were supplied when we created the closure.
      let some (.ctorInfo info) := env.find? n | none
      let mask := maskOf env (info.numParams + count) info.type true
      let vs ← items next Γ 0 (some (mask >>> info.numParams)) args ds
      if size : Cases.count vs.types = count then
        return .scalar vs.decls (.app (.var (Γ.length-1-i)) vs.codes.toArray)
          (.record n tag vs.types) vs.grows fun p view keep => by
            apply Callback.invoke (fn := .bvar i) (ys := args)
              (fun ρ => by simpa only [← head] using source ρ) (Callback.maker slot size)
            simpa using vs.valid p view keep
      else none
    | _ => pure ()
  | _ => pure ()
  if !fn.isLambda then return ← applyAfter next (← next Γ fn ds) args source
  if typeArgument fn args || args.any fun x => (!x.isBVar && historyOperand env Γ x) ||
      x.isBVar && (Γ[x.bvarIdx!]? matches
      some (.projected ..) | some (.below ..) | some (.treeBelow ..) | some (.child ..) |
      some (.siblings ..) | some .ignored) then
    let b ← beta fn args
    let r ← next Γ b.expr ds
    return r.expand fun ρ => by rw [source]; exact b.valid ρ
  -- Extra operands belong to the result closure and use its erasure mask.
  if fn.getNumHeadLambdas < args.length then return ← applyAfter next (← next Γ fn ds) args source
  let vs ← items next Γ 0 (lambdaMask fn args.length) args ds
  let f ← immediate (Γ := Γ) next fn vs.types vs.decls
  invoke source f vs f.decls (vs.grows.trans f.grows) .refl f.grows

-- Bind an operand already compiled by a more specific rule. The continuation
-- only sees the local slot. Substitution recovers the original application.
def Output.bindOperand {e : Expr} (x : Output env Γ a ds) (next : Lower env) (body : Expr)
    (ok : ∀ ρ : Locals, Spec.subst (Spec.read body 1 ρ.subst) (ρ.read a) = ρ.read e) :
    Option (Output env Γ e ds) := do
  let b ← next (x.result.slot :: Γ) body x.decls
  let out := Output.letE (n := .anonymous) (dom := .sort .zero) (nd := false) x b
  return out.expand fun ρ => by
    intro args v h
    obtain ⟨_|fuel,run⟩ := h
    · contradiction
    refine ⟨fuel,?_⟩
    change Spec.eval _ _ fuel (Spec.subst (Spec.read body 1 ρ.subst) (ρ.read a)) args = _ at run
    rw [ok] at run
    exact run

def Output.bindLast (x : Output env Γ a ds) (next : Lower env) (fn : Expr) :
    Option (Output env Γ (.app fn a) ds) := do
  let f ← Inline.lift fn 1
  x.bindOperand next (.app f.expr (.bvar 0)) fun ρ => by
    change Spec.subst (.app (Spec.read f.expr (0+1) ρ.subst) (.var 0)) (ρ.read a) = _
    rw [f.valid]
    change Spec.Term.app (Spec.subst (ρ.read fn) (ρ.read a)) (ρ.read a) = _
    rw [ρ.read_closed fn (ρ.read a) 0]
    rfl

def Output.bindFirst (x : Output env Γ a ds) (next : Lower env) (fn y : Expr) :
    Option (Output env Γ (.app (.app fn a) y) ds) := do
  let f ← Inline.lift fn 1
  let z ← Inline.lift y 1
  x.bindOperand next (.app (.app f.expr (.bvar 0)) z.expr) fun ρ => by
    change Spec.subst (.app (.app (Spec.read f.expr (0+1) ρ.subst) (.var 0))
      (Spec.read z.expr (0+1) ρ.subst)) (ρ.read a) = _
    rw [f.valid,z.valid]
    change Spec.Term.app (.app (Spec.subst (ρ.read fn) (ρ.read a)) (ρ.read a))
      (Spec.subst (ρ.read y) (ρ.read a)) = _
    rw [ρ.read_closed fn (ρ.read a) 0,ρ.read_closed y (ρ.read a) 0]
    rfl

-- The compiler visited the last argument first. Pass both compiled
-- arguments in source order to a lambda whose body uses the ordinary rule.
def Output.bindBoth (y : Output env Γ b ds) (x : Output env Γ a y.decls)
    (next : Lower env) (fn : Expr) : Option (Output env Γ (.app (.app fn a) b) ds) := do
  let f ← Inline.lift fn 2
  let lam := fun t => Expr.lam .anonymous (.sort .zero) t .default
  let head := lam (lam (.app (.app f.expr (.bvar 1)) (.bvar 0)))
  let vs : Items env Γ [a,b] ds :=
    ⟨x.decls,field x.result (field y.result .nil),[x.code,y.code],y.grows.trans x.grows,
      fun p view keep => component (x.sound p view keep)
        (component (y.sound p view (x.grows.trans keep)) .nil)⟩
  let g ← lambda (Γ := Γ) next head vs.types vs.decls
  let out ← invoke (e := .app (.app head a) b) (fun _ => rfl) g vs g.decls
    (vs.grows.trans g.grows) .refl g.grows
  return out.expand fun ρ => by
    intro args v h
    obtain ⟨_|_|_|_|fuel,run⟩ := h <;> try contradiction
    refine ⟨fuel,?_⟩
    change Spec.eval _ _ fuel
      (Spec.subst (Spec.subst (.app (.app (Spec.read f.expr (0+2) ρ.subst) (.var 1)) (.var 0))
        (ρ.read a) 1) (ρ.read b)) args = _ at run
    rw [f.valid] at run
    change Spec.eval _ _ fuel
      (Spec.subst (.app (.app (Spec.subst (ρ.read fn) (ρ.read a) 1) (ρ.read a)) (.var 0))
        (ρ.read b)) args = _ at run
    rw [ρ.read_closed fn (ρ.read a) 1] at run
    change Spec.eval _ _ fuel (.app (.app (Spec.subst (ρ.read fn) (ρ.read b))
      (Spec.subst (ρ.read a) (ρ.read b))) (ρ.read b)) args = _ at run
    rw [ρ.read_closed fn (ρ.read b) 0,ρ.read_closed a (ρ.read b) 0] at run
    exact run

theorem methodCallback {c : Refinement.Context} {prog : Program} {Γ : List Slot}
    {x : Code} {e : Expr} {first args : FieldTypes} {out : MethodResult} {ty : ScalarType}
    (h : Parameter c prog Γ x e (.method first out))
    (inv : Invokes args (.more first out) (.data ty)) :
    Callback c prog Γ x e args ty := by
  constructor
  intro _ ρ limit bindings d st valid live
  obtain ⟨cb,hv⟩ := h.sound limit bindings d st valid live
  exact ⟨⟨cb.1.1,fun _ _ fields _ ok _ => inv cb fields ok⟩,hv⟩

def Output.step? {env : Decls} {Γ : List Slot} {e : Expr} {ds : DeclBuffer env}
    (x : Output env Γ e ds) (types : FieldTypes) :
    Option { ty // ∀ p : Program, HasFields p → Extends x.decls (linked p) →
      Callback (contextAt env p) p Γ x.code e types ty } := do
  match hf : x.result with
  | .data _ => none
  | .more first out =>
    let ⟨⟨actual,.data ty⟩,call⟩ ← invokeTypes (.more first out) (Cases.count types) | none
    let ⟨joined,_,w⟩ ← Widen.commonFields actual types
    if ok : joined = actual then
      return ⟨ty,fun p view h => by
        have cb := x.sound p view h
        rw [hf] at cb; subst joined
        exact methodCallback cb fun fn fields valid => call fn (w _ _ _ fields) valid⟩
    else none

end Lean.Kernel.VM.Core
