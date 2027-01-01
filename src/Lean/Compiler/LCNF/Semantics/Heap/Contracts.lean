/-
Copyright (c) 2027 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henrik Böving
-/
module

prelude
public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Heap.Rep
public import Lean.Compiler.LCNF.Semantics.Heap.Wp
public import Lean.Compiler.LCNF.Semantics.Impure.Wp
public import Lean.Compiler.ExternAttr
public import Lean.Runtime
import all Lean.Compiler.LCNF.Basic

/-!
This module builds the connection between Impure-level and Heap-level post-conditions to allow lifting
the former into the latter. This allows us to express statements of the shape "This Impure code
transformed to that Heap code preserves behaviors promised by the Impure code".
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

def Heap.Val.isPtrTo (a : Addr) : Heap.Val → Bool
  | .ptr b => b == a
  | _ => false

/-- The addresses contained in a heap value. -/
def Heap.Val.addrs : Heap.Val → List Addr
  | .ptr a => [a]
  | _ => []

/-- The owned heap addresses returned in `r`. -/
def Heap.RetVal.addrs : Heap.RetVal → List Addr
  | .single v => v.addrs
  | .multi vs => vs.flatMap Heap.Val.addrs

/-- `Dom σ D` holds iff `D` contains all allocated addresses in `σ` exactly once. -/
def Heap.State.Dom (σ : Heap.State) (D : List Addr) : Prop :=
  D.Nodup ∧ ∀ a, a ∈ D ↔ (σ.heap a).isSome

/-- In `σ` there is a persistent value allocated at `a`. -/
def Heap.State.Persistent (σ : Heap.State) (a : Addr) : Prop := ∃ d, σ.heap a = some ⟨0, d⟩

/-- `b` is reachable from one of the addresses in `H`. -/
def Heap.State.LiveFrom (σ : Heap.State) (H : List Addr) (b : Addr) : Prop :=
  ∃ r ∈ H, σ.Reaches (.ptr r) b

open Classical in
/--
The number of direct pointers to `a` from the non-persistent objects stored at `D` that are reachable
from `H`. Usually:
- `D` will be the domain of the heap
- `H` will be references being held into the heap on the stack
So this counts the reference counts being kept alive by `H`.
-/
noncomputable def Heap.State.liveRefs (σ : Heap.State) (H D : List Addr) (a : Addr) : Nat :=
  (D.map fun b =>
    match σ.heap b with
    | some o => if o.rc = 0 ∨ ¬ σ.LiveFrom H b then 0 else o.data.children.countP (·.isPtrTo a)
    | none => 0).sum

/--
`a` is either persistent or transitively referenced from `R`. That is, the object at `a` is
protected from being freed.
-/
def Heap.State.Prot (σ : Heap.State) (R : List Addr) (a : Addr) : Prop :=
  σ.Persistent a ∨ σ.LiveFrom R a

/--
The function of a closure takes and returns objects, and its result is not derived from its
arguments.
-/
def Heap.ObjData.CloOk (sigs : Sigs) : Heap.ObjData → Prop
  | .clo f _ _ => sigs.ObjConv f ∧ borrowedDerived f = none
  | _ => True

/-- Well-formedness of a heap, given a list `H` of references held outside of the heap. -/
structure HeapOk (sigs : Sigs) (σ : Heap.State) (H : List Addr) : Prop where
  /--
  Every allocated non-persistent object has an overapproximated or precise reference count w.r.t to
  `H`.
  -/
  counts : ∃ D, σ.Dom D ∧ ∀ a o, σ.heap a = some o → 0 < o.rc → σ.liveRefs H D a + H.count a ≤ o.rc
  /--
  The children of objects that are either persistent or being kept alive are valid objects (and in
  particular not scalars) themselves.
  -/
  children
    : ∀ a o v,
      σ.heap a = some o → (σ.LiveFrom H a ∨ o.rc = 0) → v ∈ o.data.children
        → v.isObj ∧ ∀ b, v = .ptr b → (σ.heap b).isSome
  /-- The children of a persistent object are also persistent. -/
  persistent
    : ∀ a o b, σ.heap a = some o → o.rc = 0 → Heap.Val.ptr b ∈ o.data.children → σ.Persistent b
  /-- No pointers in `H` are dangling. -/
  handles : ∀ a ∈ H, (σ.heap a).isSome
  /-- All allocated closures are well-formed. -/
  closures : ∀ a o, σ.heap a = some o → o.data.CloOk sigs

/-- The addresses reachable from the values `R` in `σ₀`, and those that are free in `σ₀`. -/
def Footprint (σ₀ : Heap.State) (R : List Heap.Val) (a : Addr) : Prop :=
  (∃ v ∈ R, σ₀.Reaches v a) ∨ σ₀.heap a = none

/--
Between `σ₀` and `σ` at most the footprint of `R` has changed and `R` is closed under points-to.
-/
structure FootOk (σ₀ σ : Heap.State) (R : List Heap.Val) : Prop where
  /-- Everything that's not in the Footprint of `R` remains unchanged. -/
  unchanged : ∀ a o, σ₀.heap a = some o → ¬ Footprint σ₀ R a → σ.heap a = some o
  /--
  The children of any allocation that is present in the footprint at `σ₀` and valid at `σ`
  must either point into the footprint or into the persistent space. In essence, we can only point
  into freshly allocated memory and not unrelated mutable memory that we couldn't have learned of
  by just looking at `R`.
  -/
  closed
    : ∀ a o b,
      Footprint σ₀ R a → σ.heap a = some o → Heap.Val.ptr b ∈ o.data.children
        → Footprint σ₀ R b ∨ σ.Persistent b

/--
The global values are in a well-formed state, that is:
- the set of globals in `Init` is properly initialized already
- every global `c` in `σ`:
  - is a member of `consts`
  - holds a persistent object (if it holds a pointer to one)
  - matches its expected type from `sigs` strictly
  - its heap value is modeled by at least one element in the set `G c`
    -- TODO: why only one element?
-/
def GlobalsOk
    (σ : Heap.State) (sigs : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop)
    (Init : Name → Prop)
    : Prop :=
  (∀ c, Init c → (σ.globals c).isSome)
    ∧ ∀ c v,
      σ.globals c = some v
        → consts c ∧ (∀ a, v = .ptr a → σ.Persistent a)
          ∧ ∃ rt pv, sigs.ret c = some rt ∧ v.HasTy rt ∧ G c pv ∧ pv.HasTy rt ∧ ValRep σ pv v

/--
The step from `σ` to `σ'` keeps:
- the constants
- the persistent objects
- the data of everything that the references `E` protect
-/
def Preserve (σ σ' : Heap.State) (E : List Addr) : Prop :=
  σ'.globals = σ.globals ∧ (∀ a d, σ.heap a = some ⟨0, d⟩ → σ'.heap a = some ⟨0, d⟩)
    ∧ ∀ a o, σ.heap a = some o → σ.Prot E a → ∃ o', σ'.heap a = some o' ∧ o'.data = o.data

/--
`ArgsOk σ E ps pvs vs` says that for all pairwise elements `p`, `pv`, `v`:
- `v` represents `pv`
- `v` is compatible with the type of `p`
- if `p` is a borrowed object argument `v` must be protected by `E`

Together with the owned references `ownedArgs ps vs` they form the pre-condition for accurately
simulating an Impure-level call at the Heap-level: They must pass on equivalent values and the
reference counting contract must be upheld by keeping borrowed values alive using external
references `E` and handing over the references of all owned arguments.
-/
def ArgsOk (σ : Heap.State) (E : List Addr)
    : List (Param .impure) → List Impure.Val → List Heap.Val → Prop
  | [], [], [] => True
  | p :: ps, pv :: pvs, v :: vs =>
    ValRep σ pv v ∧ v.HasTy p.type
      ∧ (p.borrow = true → p.type.isPossibleRef = true → ∀ a, v = .ptr a → σ.Prot E a)
      ∧ ArgsOk σ E ps pvs vs
  | _, _, _ => False

/--
`ownedArgs ps vs` returns the pointers in `vs` that get passed with an owned calling convention
according to `ps`.
-/
def ownedArgs : List (Param .impure) → List Heap.Val → List Addr
  | p :: ps, v :: vs =>
    (if p.borrow || !p.type.isPossibleRef then [] else v.addrs) ++ ownedArgs ps vs
  | _, _ => []

/-- Filter out ignored arguments from an argument list. -/
noncomputable def relevantArgs : List (Param .impure) → List Heap.Val → List Heap.Val
  | p :: ps, v :: vs =>
    have : Decidable (IsIgnoredTy p.type) := Classical.propDecidable _
    if IsIgnoredTy p.type then relevantArgs ps vs else v :: relevantArgs ps vs
  | _, _ => []

/-- The relevant arguments of a call to `f`. -/
noncomputable def Sigs.relevantArgs (sigs : Sigs) (f : Name) (args : List Heap.Val)
    : List Heap.Val :=
  match sigs.params f with
  | some ps => Sem.relevantArgs ps.toList args
  | none => args

/--
`ResultOk sigs consts G Init f args E Qp σ r σ'` models calling `f` with `args` in a heap state `σ`,
resulting in a new heap state `σ'` and return value(s) `r`. It holds iff:
- The data in the set of references reachable from `E` is unmodified. We use `E` to model borrowed
  parameters so this forbids the memory of borrowed values from getting touched.
- Only the footprint of the relevant `args` has changed
- The globals remain in a consistent state
- `r`:
  - is ABI compatible with the return type of `f`
  - is admitted by the post-condition `Qp` of `f` at the Impure-level
  - only references fresh allocations, persistent values, or values reachable from the arguments,
    if it is itself a pointer
- if `f`
  - is a parameter free function and `r` an object, `r` must be persistent
  - is not a function with a derived return value it maintains the `HeapOk` invariant for all
    external references `E` plus potential returned pointers
  - is a function with a derived return value it:
    - maintains the `HeapOk` invariant for all external references `E`
    - if it returns pointers returns either persistent objects or pointers reachable from one
      of the arguments it derives from.
-/
def ResultOk
    (sigs : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (f : Name) (args : List Heap.Val) (E : List Addr) (Qp : Impure.Val → Prop) (σ : Heap.State)
    (r : Heap.RetVal) (σ' : Heap.State)
    : Prop :=
  Preserve σ σ' E ∧ FootOk σ σ' (sigs.relevantArgs f args) ∧ GlobalsOk σ' sigs consts G Init
    ∧ ∃ sig pr,
      sigs f = some sig ∧ r.HasABI sig ∧ Qp pr ∧ pr.HasTy sig.signature.type
        ∧ (∀ rl, sig.resultLayout = some rl → pr.HasResultLayout rl) ∧ RetValRep σ' pr r
        ∧ (∀ a ∈ r.addrs, Footprint σ (sigs.relevantArgs f args) a ∨ σ'.Persistent a)
        ∧ match borrowedDerived f with
          | none => HeapOk sigs σ' (E ++ r.addrs) ∧ (args = [] → ∀ a ∈ r.addrs, σ'.Persistent a)
          | some idxs =>
            HeapOk sigs σ' E
              ∧ ∀ a ∈ r.addrs,
                σ'.Persistent a ∨ ∃ i ∈ idxs, ∃ b, args[i]? = some (.ptr b) ∧ σ'.Reaches (.ptr b) a

/--
Convert an Impure-level contract environment `Δp` into a Heap-level one. This entails:
- dropping contracts for constants as they are handled otherwise
- contracts for other functions are transferred to new ones as follows:
  When calling the function with a heap `σ`, Heap-level arguments `args` and expecting a Heap-level
  post-condition `Q`, the caller must provide Impure-level arguments `pargs`, a post-condition `Qp`,
  and a frame `E` such that:
  - The globals in the heap maintain the `GlobalsOk` invariant
  - The caller upholds the ABI of `f`
  - `args` properly simulate `pargs`
  - with respect to `E` the RC-based calling convention is upheld properly.
  - The post-condition `Q` admits at least every result admitted by `Qp` under the RC-level
    return convention.
-/
def Heap.ofImpure
    (sigs : Sigs) (consts : Name → Prop) (G : Name → Impure.Val → Prop) (Init : Name → Prop)
    (Δp : Impure.Env)
    : Heap.Env := fun f args t σ Q =>
  ¬ consts f
    ∧ ∃ ps pargs Qp E,
      sigs.params f = some ps ∧ Δp f pargs t Qp
        -- TODO: Necessary?
        ∧ Impure.Val.HasTys ps.toList pargs ∧ ArgsOk σ E ps.toList pargs args
        ∧ HeapOk sigs σ (E ++ ownedArgs ps.toList args) ∧ GlobalsOk σ sigs consts G Init
        ∧ ∀ t' r σ', ResultOk sigs consts G Init f args E (Qp t') σ r σ' → Q t' r σ'

/-- `decl` is a constant, i.e. it has initialization code and no parameters. -/
def Decl.IsConst (decl : Decl .impure) : Prop := decl.params.size = 0 ∧ ∃ c, decl.value = .code c

/--
For every const in `consts`, the contracts in `Δ const` admit the values `G const` in a side-effect
free fashion.
-/
def Impure.Env.AdmitsConsts (Δ : Impure.Env) (consts : Name → Prop) (G : Name → Impure.Val → Prop)
    : Prop :=
  ∀ c t P, consts c → Δ c [] t P → ∀ r, G c r → P [] r

section

open Impure

/-- `n` is the name of the boxed version of a declaration. -/
def IsBoxedName (n : Name) : Prop := ∃ f, n = mkBoxedName f

/-- Checks whether a function described by `sig` requires a boxed version. -/
def RequiresBoxedVersion (env : Environment) (sig : Sig) : Bool :=
  (sig.signature.params.size > 0
      && (sig.signature.type.isScalar
        || sig.signature.params.any (fun p => p.type.isScalar || p.borrow || p.type.isVoid)
        || isExtern env sig.signature.name))
    || sig.signature.params.size > _root_.Lean.closureMaxArgs || sig.resultLayout.isSome

/-- The callees whose closures `explicitBoxing` retargets to their boxed versions. -/
def NeedsBoxed (env : Environment) (sigs : Sigs) (f : Name) : Prop :=
  ¬ IsBoxedName f ∧ ∃ sig, sigs f = some sig ∧ RequiresBoxedVersion env sig = true

mutual

/--
A functional relation for translating regular `Impure.Val`s into ones whose closures refer to the boxed
versions for all names that need them.
-/
inductive Impure.Val.BoxedClos (env : Environment) (sigs : Sigs) : Val → Val → Prop
  | erased : Val.BoxedClos env sigs .erased .erased
  | scalar (v : ScalarVal) : Val.BoxedClos env sigs (.scalar v) (.scalar v)
  | nat (n : Nat) : Val.BoxedClos env sigs (.nat n) (.nat n)
  | int (z : Int) : Val.BoxedClos env sigs (.int z) (.int z)
  | str (s : String) : Val.BoxedClos env sigs (.str s) (.str s)
  | barr (bs : List UInt8) : Val.BoxedClos env sigs (.barr bs) (.barr bs)
  | arr {xs ys} : Vals.BoxedClos env sigs xs ys → Val.BoxedClos env sigs (.arr xs) (.arr ys)
  | ctor (c : Ctor) {objs'}
    : Vals.BoxedClos env sigs c.objs objs'
      → Val.BoxedClos env sigs (.ctor c) (.ctor { c with objs := objs' })
  | clo (f : Name) (arity : Nat) {xs ys}
    : ¬ NeedsBoxed env sigs f → ¬ IsBoxedName f → Vals.BoxedClos env sigs xs ys
      → Val.BoxedClos env sigs (.clo f arity xs) (.clo f arity ys)
  | boxedClo (f : Name) (arity : Nat) {xs ys}
    : NeedsBoxed env sigs f → Vals.BoxedClos env sigs xs ys
      → Val.BoxedClos env sigs (.clo f arity xs) (.clo (mkBoxedName f) arity ys)
  | token (c : Ctor) {objs'}
    : Vals.BoxedClos env sigs c.objs objs'
      → Val.BoxedClos env sigs (.token c) (.token { c with objs := objs' })

inductive Impure.Vals.BoxedClos (env : Environment) (sigs : Sigs) : List Val → List Val → Prop
  | nil : Vals.BoxedClos env sigs [] []
  | cons {x y xs ys}
    : Val.BoxedClos env sigs x y → Vals.BoxedClos env sigs xs ys
      → Vals.BoxedClos env sigs (x :: xs) (y :: ys)

end

mutual

theorem Impure.Val.BoxedClos.det
    (h1 : Impure.Val.BoxedClos env sigs v v') (h2 : Impure.Val.BoxedClos env sigs v v'')
    : v' = v'' :=
  match h1, h2 with
  | .erased, .erased
  | .scalar .., .scalar ..
  | .nat .., .nat ..
  | .int .., .int ..
  | .str .., .str ..
  | .barr .., .barr .. =>
    rfl
  | .arr .., .arr .. => by
    simp only [Val.arr.injEq]
    apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .ctor .., .ctor .. => by
    simp only [Val.ctor.injEq, Ctor.mk.injEq, and_self, and_true, true_and]
    apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .token .., .token .. => by
    simp only [Val.token.injEq, Ctor.mk.injEq, and_self, and_true, true_and]
    apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .clo .., .clo .. => by
    simp only [Val.clo.injEq, true_and]
    apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .boxedClo .., .boxedClo .. => by
    simp only [Val.clo.injEq, true_and]
    apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .clo .., .boxedClo .. => by
    simp only [Val.clo.injEq, true_and]
    constructor
    · contradiction
    · apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)
  | .boxedClo .., .clo .. => by
    simp only [Val.clo.injEq, true_and]
    constructor
    · contradiction
    · apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)

theorem Impure.Vals.BoxedClos.det
    (h1 : Impure.Vals.BoxedClos env sigs v v') (h2 : Impure.Vals.BoxedClos env sigs v v'')
    : v' = v'' :=
  match h1, h2 with
  | .nil, .nil => rfl
  | .cons .., .cons .. => by
    simp only [List.cons.injEq]
    constructor
    · apply Impure.Val.BoxedClos.det (by assumption) (by assumption)
    · apply Impure.Vals.BoxedClos.det (by assumption) (by assumption)

end

/-- Recover the unboxed version of `f` if it is the boxed version of a function that needs one. -/
noncomputable def unboxedName (env : Environment) (sigs : Sigs) (f : Name) : Name :=
  have := Classical.propDecidable (∃ g, NeedsBoxed env sigs g ∧ f = mkBoxedName g)
  if h : ∃ g, NeedsBoxed env sigs g ∧ f = mkBoxedName g then h.choose else f

/--
Transport the loose contracts from the beginning of the Impure-level to the more strict variant where
closures of functions that do not already have object calling convention must use the `_boxed`
variant instead. That is:
- Arguments refer to `_boxed` closures when necessary
- All non-boxed functions maintain their contract up to closure conversion
- Return values refer to `_boxed` closures when necessary
- `_boxed` functions inherit the contract of their non-boxed counterpart
-/
def Impure.Env.boxCloTransport (env : Environment) (sigs : Sigs) (Δ : Env)
    : Env := fun f args₂ t P =>
  ∃ args₁ P₁,
    Vals.BoxedClos env sigs args₁ args₂ ∧ Δ (unboxedName env sigs f) args₁ t P₁
      ∧ ∀ t' r₁,
        P₁ t' r₁ → (∀ rt, sigs.ret (unboxedName env sigs f) = some rt → r₁.HasTy rt)
          → (∀ rl, sigs.resultLayout (unboxedName env sigs f) = some rl → r₁.HasResultLayout rl)
          → ∀ r₂, Val.BoxedClos env sigs r₁ r₂ → P t' r₂

/--
The contracts in `Δ` only promise values that have a form after closure conversion
(`Val.BoxedClos env sigs`), whenever the arguments themselves have a form after closure conversion.
-/
def Impure.Env.NoBoxedVals (env : Environment) (sigs : Sigs) (Δ : Env) : Prop :=
  ∀ f args₁ args₂ t P,
    Vals.BoxedClos env sigs args₁ args₂ → Δ f args₁ t P
      → Δ f args₁ t (fun t' r => P t' r ∧ ∃ r₂, Val.BoxedClos env sigs r r₂)

/-- The contracts `Δ` but every `d ∈ ds` has its own semantics as a contract. -/
def Impure.Env.withDecls (sigs : Sigs) (Δ : Env) (ds : List (Decl .impure)) : Env := fun f =>
  match ds.find? (·.name == f) with
  | some d => Decl.wp sigs Δ d
  | none => Δ f

end

end Lean.Compiler.LCNF.Sem
