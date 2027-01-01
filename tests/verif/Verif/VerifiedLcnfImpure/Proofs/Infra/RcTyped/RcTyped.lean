module

public import Lean.Compiler.LCNF.Semantics.Builtins
public import Lean.Compiler.LCNF.Semantics.Generic.Sigs
public import Lean.Compiler.LCNF.Semantics.Generic.Runtime
public import Lean.Compiler.LCNF.Types
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
An ownership typing of reference-counted impure LCNF, in the shape that `explicitRc` produces:
explicit `inc`/`dec`, `reset`/`reuse` as single instructions, and `sset`/`uset` on fresh
constructor objects. `isShared`, `oset`, `setTag`, and `del` are not covered.

A context assigns each variable in scope a `Mode`:

* `obj n excl back`: the variable holds `n` references. `excl` records that the count of its object
  is exactly one, which is known right after an allocation. With `back = some ps` the value is also
  kept alive by each of its possible parents `ps`, which must be in scope, so it may be read even
  without references. `back = some []` means that it is kept alive from outside of the function,
  like a borrowed parameter. A variable with neither references nor backing is out of scope.
* `persistent`: the value of a constant.
* `token`: the result of a `reset`.
* `nonref`: a value that is never a pointer, by its type (`tagged`, `void`, scalars, `erased`) or
  because it is the discriminant of a `cases` in the alternative of a constructor without fields.

References can only be consumed by instructions, never dropped: by `dec`, by owned argument
positions, by `reset`, and by `return`. A `jmp` must leave exactly the context that the join point
expects. Exclusivity is forgotten at calls, and a variable in the context of an enclosing join point
must not be updated in place, since the join point sees its value from where it is defined.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open ImpureType

/-- A function whose calling convention uses only owned objects, for partial applications. -/
def Sigs.BoxedConv (sigs : Sigs) (f : Name) : Prop :=
  borrowedDerived f = none
    ∧ ∀ ps, sigs.params f = some ps → 0 < ps.size → sigs.ObjConv f
    ∧ ∀ p ∈ ps.toList, p.borrow = false

inductive Mode where
  | nonref
  | obj (n : Nat) (excl : Bool) (back : Option (List FVarId))
  | persistent
  | token

structure VarInfo where
  mode : Mode
  ty : Expr
  /-- The shape the value is known to have, from a `ctor` allocation or from a `cases`. -/
  ctor? : Option CtorInfo := none

abbrev RcCtx := FVarId → Option VarInfo

/--
The mode of `n ≥ 0` references with backing `back`, or `none` if the variable is out of scope.
-/
def Mode.obj? (n : Nat) (back : Option (List FVarId)) : Option Mode :=
  if n = 0 ∧ back = none then none else some (.obj n false back)

namespace VarInfo

/-- The value is known to be a pointer. -/
def IsPtr (i : VarInfo) : Prop := i.ty = ImpureType.object ∨ ∃ c, i.ctor? = some c ∧ c.isRef

/-- The variable may serve as the parent of a derived value. -/
def IsRef (i : VarInfo) : Prop :=
  match i.mode with
  | .obj .. | .persistent => True
  | _ => False

/-- The variable may be read. -/
def IsLive (i : VarInfo) : Prop :=
  match i.mode with
  | .token => False
  | _ => True

/--
The variable holds a `lean_object *` that may be stored in an object. Variables of type `erased`,
which hold `lean_box(0)`, are not included.
-/
def IsObj (i : VarInfo) : Prop :=
  i.ty.isPossibleRef ∨ i.ty = ImpureType.tagged ∨ i.ty = ImpureType.void

/--
A `cases` on the variable never enters the alternative of `info`: a value that is never a pointer
does not have the shape of a constructor with fields, and a value has no shape other than its known
one. Nothing is required of the code of such an alternative.
-/
def Excludes (i : VarInfo) (info : CtorInfo) : Prop :=
  (i.mode = .nonref ∧ info.isRef)
    ∨ ∃ c, i.ctor? = some c ∧ (c.size, c.usize, c.ssize) ≠ (info.size, info.usize, info.ssize)

end VarInfo

namespace RcCtx

def set (Γ : RcCtx) (x : FVarId) (i : Option VarInfo) : RcCtx := fun y => if y = x then i else Γ y

/-- Bind `x`. A variable of a type that is never a pointer gets the mode `.nonref`. -/
def bind (Γ : RcCtx) (x : FVarId) (ty : Expr) (mode : Mode) (ctor? : Option CtorInfo := none)
    : RcCtx :=
  Γ.set x (some { mode := if ty.isPossibleRef then mode else .nonref, ty, ctor? })

def Live (Γ : RcCtx) (x : FVarId) : Prop := ∃ i, Γ x = some i ∧ i.IsLive

def ArgLive (Γ : RcCtx) : Arg .impure → Prop
  | .fvar x => Γ.Live x
  | _ => True

def ArgObj (Γ : RcCtx) : Arg .impure → Prop
  | .fvar x => ∃ i, Γ x = some i ∧ i.IsObj
  | _ => True

/-- Consume `k` references of `x`. -/
def consumeN (Γ : RcCtx) (x : FVarId) (k : Nat) : Option RcCtx :=
  match Γ x with
  | some ⟨.nonref, _, _⟩ | some ⟨.persistent, _, _⟩ => some Γ
  | some ⟨.obj n _ back, ty, c⟩ =>
    if k ≤ n then
      some (Γ.set x ((Mode.obj? (n - k) back).map ({ mode := ·, ty, ctor? := c })))
    else
      none
  | _ => none

def consume (Γ : RcCtx) (x : FVarId) : Option RcCtx := Γ.consumeN x 1

def consumeArg (Γ : RcCtx) : Arg .impure → Option RcCtx
  | .fvar x => Γ.consume x
  | _ => some Γ

def consumeArgs (Γ : RcCtx) : List (Arg .impure) → Option RcCtx
  | [] => some Γ
  | a :: as => Γ.consumeArg a >>= (·.consumeArgs as)

/-- Consume the arguments in owned positions. -/
def consumeArgsWith (Γ : RcCtx) : List (Param .impure) → List (Arg .impure) → Option RcCtx
  | p :: ps, a :: as => (if p.borrow then some Γ else Γ.consumeArg a) >>= (·.consumeArgsWith ps as)
  | _, _ => some Γ

/-- The parents of all derived values are in scope, and not of an ignored type. -/
def WF (Γ : RcCtx) : Prop :=
  ∀ x i n e ps,
    Γ x = some i → i.mode = .obj n e (some ps)
      → ∀ p ∈ ps, ∃ j, Γ p = some j ∧ j.IsLive ∧ ¬ IsIgnoredTy j.ty

/-- No references are held. -/
def NoOwned (Γ : RcCtx) : Prop :=
  ∀ x i,
    Γ x = some i
      → match i.mode with
        | .obj n _ _ => n = 0
        | .token => False
        | _ => True

/--
`Γ'` arises from `Γ` by dropping variables that hold no references, and by forgetting knowledge:
exclusivity, the shape, and the backing of variables that hold references. A `nonref` variable of a
possible-reference type holds no pointer (e.g. a discriminant refined to a nullary constructor), so
it may be regarded as `obj` without exclusivity (with any backing) or as `persistent`.
-/
def DropsTo (Γ Γ' : RcCtx) : Prop :=
  ∀ x,
    match Γ x, Γ' x with
    | some i, none =>
      match i.mode with
      | .obj n _ _ => n = 0
      | .token => False
      | _ => True
    | some i, some i' =>
      i'.ty = i.ty ∧ (i'.ctor? = none ∨ i'.ctor? = i.ctor?)
        ∧ match i.mode, i'.mode with
          | .obj n e b, .obj n' e' b' =>
            n' = n ∧ (e' = true → e = true) ∧ (b' = b ∨ (0 < n ∧ b' = none))
          | .nonref, .obj n' e' b' =>
            i.ty.isPossibleRef = true ∧ e' = false ∧ (b' = none → 0 < n')
          | .nonref, .persistent =>
            i.ty.isPossibleRef = true
          | .nonref, .nonref
          | .persistent, .persistent
          | .token, .token =>
            True
          | _, _ => False
    | none, none => True
    | none, some _ => False

/-- The value of `x` is kept alive by each of `ps` or from outside of the function. -/
inductive BackedBy (Γ : RcCtx) (ps : List FVarId) : FVarId → Prop
  | mem {x} : x ∈ ps → BackedBy Γ ps x
  | nonref {x i} : Γ x = some i → i.mode = .nonref → BackedBy Γ ps x
  | persistent {x i} : Γ x = some i → i.mode = .persistent → BackedBy Γ ps x
  | obj {x i n e qs}
    : Γ x = some i → i.mode = .obj n e (some qs) → (∀ q ∈ qs, BackedBy Γ ps q) → BackedBy Γ ps x

/-- Forget all exclusivity, since a call may change reference counts. -/
def unexcl (Γ : RcCtx) : RcCtx := fun x =>
  (Γ x).map fun i =>
    match i.mode with
    | .obj n _ b => { i with mode := .obj n false b }
    | _ => i

/--
In the alternative for `info`, the discriminant `x` has the shape of `info`. A known shape is kept,
since an alternative of a different shape is never entered.
-/
def refine (Γ : RcCtx) (x : FVarId) (info : CtorInfo) : RcCtx :=
  match Γ x with
  | some i =>
    match i.mode with
    | .nonref => Γ
    | m =>
      Γ.set x
        (some { i with mode := if info.isRef then m else .nonref, ctor? := i.ctor?.or (some info) })
  | none => Γ

theorem DropsTo.refl (Γ : RcCtx) : Γ.DropsTo Γ := by
  intro x
  cases h : Γ x with
  | none => trivial
  | some i =>
    refine ⟨rfl, .inr rfl, ?_⟩
    rcases i with ⟨m, ty, c⟩
    cases m <;> simp

end RcCtx

/-- The arguments in borrowed positions stay readable. -/
def BorrowArgsLive (Γ : RcCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as => (p.borrow → Γ.ArgLive a) ∧ BorrowArgsLive Γ ps as
  | _, _ => True

/--
What a join point expects: its parameters, the context, and the parents of borrowed parameters.
-/
structure JInfo where
  params : Array (Param .impure)
  ctx : RcCtx
  backs : FVarId → List FVarId

abbrev RcJCtx := FVarId → Option JInfo

def RcCtx.bindParams (Γ : RcCtx) (backs : FVarId → List FVarId) : List (Param .impure) → RcCtx
  | [] => Γ
  | p :: ps =>
    let mode := if p.borrow then .obj 0 false (some (backs p.fvarId)) else .obj 1 false none
    (Γ.bind p.fvarId p.type mode).bindParams backs ps

/-- The mode `RcCtx.bindParams` gives the parameter `p` if its type can be a reference. -/
def RcCtx.paramMode (backs : FVarId → List FVarId) (p : Param .impure) : Mode :=
  if p.borrow then .obj 0 false (some (backs p.fvarId)) else .obj 1 false none

/-- What `RcCtx.bindParams` records for the parameter `p`. -/
def RcCtx.paramInfo (backs : FVarId → List FVarId) (p : Param .impure) : VarInfo := {
  mode := (if p.type.isPossibleRef then RcCtx.paramMode backs p else .nonref)
  ty := p.type
}

theorem RcCtx.bindParams_not_mem {backs : FVarId → List FVarId} {y : FVarId}
    : ∀ {l : List (Param .impure)} {Γ : RcCtx}, y ∉ l.map (·.fvarId) → Γ.bindParams backs l y = Γ y
  | [], _, _ => rfl
  | p :: l, Γ, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [RcCtx.bindParams, bindParams_not_mem h.2]
    simp [RcCtx.bind, RcCtx.set, h.1]

/-- The arguments in borrowed positions of a join point are kept alive by its parents. -/
def BorrowArgsBacked (Γ : RcCtx) (backs : FVarId → List FVarId)
    : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as =>
    (p.borrow
        → match a with
          | .fvar x => Γ.BackedBy (backs p.fvarId) x
          | _ => True)
      ∧ BorrowArgsBacked Γ backs ps as
  | _, _ => True

/--
An argument may be passed at type `ty`: it has the same representation, and a value of an ignored
type (`lean_box(0)`) is only passed at an ignored type or at `tobject`. That the value has type `ty`
is a claim of `Impure.Code.Wp`.
-/
def ArgFits (Γ : RcCtx) (a : Arg .impure) (ty : Expr) : Prop :=
  match a with
  | .fvar x =>
    ∃ i,
      Γ x = some i ∧ (IsObjTy i.ty ↔ IsObjTy ty)
        ∧ (IsIgnoredTy i.ty → IsIgnoredTy ty ∨ ty = tobject)
  | _ => IsObjTy ty

def ArgsFit (Γ : RcCtx) : List (Param .impure) → List (Arg .impure) → Prop
  | p :: ps, a :: as => ArgFits Γ a p.type ∧ ArgsFit Γ ps as
  | _, _ => True

def VarInfo.IsExcl (i : VarInfo) : Prop := ∃ n b, i.mode = .obj n true b

/-- The value is never a pointer, but of a type whose values may be stored in objects. -/
def VarInfo.NonPtr (i : VarInfo) : Prop := i.mode = .nonref ∧ IsObjTy i.ty ∧ ¬ IsIgnoredTy i.ty

def RcCtx.NonPtr (Γ : RcCtx) (x : FVarId) : Prop := ∃ j, Γ x = some j ∧ j.NonPtr

/-- The argument is never a pointer: `lean_box(0)`, or a variable that is never a pointer. -/
def RcCtx.ArgNonPtr (Γ : RcCtx) : Arg .impure → Prop
  | .fvar x => Γ.NonPtr x
  | _ => True

/-- `let x : ty := v` turns the context `Γ` into `Γ'`. -/
inductive LetTyped (S : Sigs) (Γ : RcCtx) (x : FVarId) (ty : Expr) : LetValue .impure → RcCtx → Prop
  | lit {l}
    : ScalarTy.ofExpr? ty = l.scalarTy?
      → LetTyped S Γ x ty (.lit l) (Γ.bind x ty (.obj 1 true none))
  | erased : IsObjTy ty → LetTyped S Γ x ty .erased (Γ.bind x ty (.obj 1 true none))
  | ctor {info as h Γ₁}
    : IsObjTy ty → (∀ a ∈ as.toList, Γ.ArgObj a) → (info.isRef → info.cidx ≤ maxCtorTag)
      → info.size ≤ maxCtorNumObjs
      → Γ.consumeArgs as.toList = some Γ₁
      → LetTyped S Γ x ty (.ctor info as h) (Γ₁.bind x ty (.obj 1 true none) (some info))
  | oproj {i y h j}
    : IsObjTy ty → Γ y = some j → j.IsRef
      → LetTyped S Γ x ty (.oproj i y h) (Γ.bind x ty (.obj 0 false (some [y])))
  | uproj {i y h j}
    : ScalarTy.ofExpr? ty = some .usize → Γ y = some j → j.IsRef ∨ j.NonPtr
      → LetTyped S Γ x ty (.uproj i y h) (Γ.bind x ty .nonref)
  | sproj {n off y h j}
    : ¬ IsObjTy ty → Γ y = some j → j.IsRef ∨ j.NonPtr
      → LetTyped S Γ x ty (.sproj n off y h) (Γ.bind x ty .nonref)
  | unbox {y h j}
    : ¬ IsObjTy ty → Γ y = some j → j.IsLive → j.IsObj
      → LetTyped S Γ x ty (.unbox y h) (Γ.bind x ty .nonref)
  | box {ty' y h j}
    : IsObjTy ty → ¬ IsObjTy ty' → Γ y = some j → j.IsLive → j.ty = ty'
      → LetTyped S Γ x ty (.box ty' y h) (Γ.bind x ty (.obj 1 true none))
  | const {f h rt}
    : S.ret f = some rt → (IsObjTy rt ↔ IsObjTy ty) → (IsIgnoredTy rt → IsIgnoredTy ty)
      → LetTyped S Γ x ty (.fap f #[] h) (Γ.unexcl.bind x ty .persistent)
  | fap {f as h ps rt Γ₁}
    : as ≠ #[] → borrowedDerived f = none → S.params f = some ps → S.ret f = some rt
      → (IsObjTy rt ↔ IsObjTy ty) → (IsIgnoredTy rt → IsIgnoredTy ty) → ps.size = as.size
      → ArgsFit Γ ps.toList as.toList → Γ.consumeArgsWith ps.toList as.toList = some Γ₁ → Γ₁.WF
      → BorrowArgsLive Γ₁ ps.toList as.toList
      → LetTyped S Γ x ty (.fap f as h) (Γ₁.unexcl.bind x ty (.obj 1 false none))
  | fapDerived {f as h ps rt idxs Γ₁ qs}
    : as ≠ #[] → borrowedDerived f = some idxs → S.params f = some ps → S.ret f = some rt
      → (IsObjTy rt ↔ IsObjTy ty) → (IsIgnoredTy rt → IsIgnoredTy ty) → ps.size = as.size
      → ArgsFit Γ ps.toList as.toList → Γ.consumeArgsWith ps.toList as.toList = some Γ₁ → Γ₁.WF
      → BorrowArgsLive Γ₁ ps.toList as.toList
      → (∀ q ∈ qs, ∃ i ∈ idxs, as[i]? = some (.fvar q) ∧ ∃ j, Γ₁ q = some j ∧ j.IsRef)
      → (∀ i ∈ idxs, ∀ q, as[i]? = some (.fvar q) → q ∈ qs ∨ ∃ j, Γ₁ q = some j ∧ j.mode = .nonref)
      → LetTyped S Γ x ty (.fap f as h) (Γ₁.unexcl.bind x ty (.obj 0 false (some qs)))
  | pap {f as h Γ₁}
    : IsObjTy ty → S.BoxedConv f → (∀ a ∈ as.toList, Γ.ArgObj a) → Γ.consumeArgs as.toList = some Γ₁
      → LetTyped S Γ x ty (.pap f as h) (Γ₁.bind x ty (.obj 1 true none))
  | ap {f as Γ₀ Γ₁}
    : IsObjTy ty → (∃ i, Γ f = some i ∧ i.IsObj) → (∀ a ∈ as.toList, Γ.ArgObj a)
      → Γ.consume f = some Γ₀ → Γ₀.consumeArgs as.toList = some Γ₁ → Γ₁.WF
      → LetTyped S Γ x ty (.fvar f as) (Γ₁.unexcl.bind x ty (.obj 1 false none))
  | reset {n y h i m e b Γ₁}
    : ty.isPossibleRef → Γ y = some i → i.mode = .obj (m + 1) e b → Γ.consume y = some Γ₁
      → LetTyped S Γ x ty (.reset n y h) (Γ₁.bind x ty .token)
  | reuse {y info upd as h i Γ₁}
    : IsObjTy ty → Γ y = some i → i.mode = .token → info.isRef → info.cidx ≤ maxCtorTag
      → info.size ≤ maxCtorNumObjs
      → (∀ a ∈ as.toList, Γ.ArgObj a) → (Γ.set y none).consumeArgs as.toList = some Γ₁
      → LetTyped S Γ x ty (.reuse y info upd as h) (Γ₁.bind x ty (.obj 1 true none))

/--
`let _ := v` fails at runtime: it projects an object field from, resets, or checks the sharing of a
value that is never a pointer, or passes such a value to a parameter of type `object`.
-/
def LetValue.DeadEnd (S : Sigs) (Γ : RcCtx) : LetValue .impure → Prop
  | .oproj _ y _ | .reset _ y _ | .isShared y _ => Γ.NonPtr y
  | .fap f as _ =>
    ∃ ps, ∃ i : Nat, ∃ p : Param .impure, ∃ a,
      S.params f = some ps ∧ ps[i]? = some p ∧ p.type = ImpureType.object ∧ as[i]? = some a
        ∧ Γ.ArgNonPtr a
  | _ => False

theorem LetValue.DeadEnd.mono
    {S : Sigs} {Γ Γ' : RcCtx} {v : LetValue .impure}
    (h : LetValue.DeadEnd S Γ v) (hn : ∀ y, Γ.NonPtr y → Γ'.NonPtr y)
    : LetValue.DeadEnd S Γ' v := by
  cases v <;> simp only [LetValue.DeadEnd] at h ⊢
  all_goals
    first
    | exact hn _ h
    | (
        obtain ⟨ps, i, p, a, h1, h2, h3, h4, h5⟩ := h
        refine ⟨ps, i, p, a, h1, h2, h3, h4, ?_⟩
        cases a <;> simp only [RcCtx.ArgNonPtr] at h5 ⊢
        exact hn _ h5
      )

/-- Code of a function with return type `retTy` and optional result layout `rl?` is RC-correct. -/
inductive RcTyped (S : Sigs) (retTy : Expr) (rl? : Option ResultLayout)
    : RcJCtx → RcCtx → Code .impure → Prop
  | weaken {J Γ Γ' c} : Γ.DropsTo Γ' → Γ'.WF → RcTyped S retTy rl? J Γ' c → RcTyped S retTy rl? J Γ c
  | let_ {J Γ decl k Γ' Γ''}
    : Γ decl.fvarId = none → LetTyped S Γ decl.fvarId decl.type decl.value Γ' → Γ'.DropsTo Γ''
      → Γ''.WF → RcTyped S retTy rl? J Γ'' k
      → RcTyped S retTy rl? J Γ (.let decl k)
  /-- The code after a `let` that fails at runtime is not typed. -/
  | deadEnd {J Γ decl k} : LetValue.DeadEnd S Γ decl.value → RcTyped S retTy rl? J Γ (.let decl k)
  | letValues {J Γ ps f as k h rl fps Γ₁ Γ₂}
    : (∀ p ∈ ps.toList, Γ p.fvarId = none ∧ p.borrow = false)
      → (ps.toList.map (·.fvarId)).Nodup
      → S.resultLayout f = some rl → 0 < rl.numObjs → ps.toList.map (·.type) = rl.types.toList
      → as ≠ #[] → borrowedDerived f = none → S.params f = some fps → fps.size = as.size
      → ArgsFit Γ fps.toList as.toList → Γ.consumeArgsWith fps.toList as.toList = some Γ₁
      → Γ₁.WF → BorrowArgsLive Γ₁ fps.toList as.toList
      → (Γ₁.unexcl.bindParams (fun _ => []) ps.toList).DropsTo Γ₂ → Γ₂.WF
      → RcTyped S retTy rl? J Γ₂ k
      → RcTyped S retTy rl? J Γ (.letValues ps f as k h)
  | deadEndLetValues {J Γ ps f as k h fps} {i : Nat} {p : Param .impure} {a}
    : S.params f = some fps → fps[i]? = some p → p.type = ImpureType.object → as[i]? = some a
      → Γ.ArgNonPtr a → RcTyped S retTy rl? J Γ (.letValues ps f as k h)
  | jp {J Γ decl k} (ji : JInfo)
    : J decl.fvarId = none → ji.params = decl.params → (∀ y, (ji.ctx y).isSome → (Γ y).isSome)
      → (∀ y i i', ji.ctx y = some i → Γ y = some i' → (i.mode = .token ↔ i'.mode = .token))
      → (∀ y i i', ji.ctx y = some i → Γ y = some i' → i.ctor? = none ∨ i.ctor? = i'.ctor?)
      → ji.ctx.WF → (∀ p ∈ decl.params.toList, ji.ctx p.fvarId = none ∧ Γ p.fvarId = none)
      → (∀ p ∈ decl.params.toList,
        p.borrow → ∀ q ∈ ji.backs p.fvarId, ∃ j, ji.ctx q = some j ∧ j.IsRef ∧ ¬j.IsExcl)
      → RcTyped S retTy rl? J (ji.ctx.bindParams ji.backs decl.params.toList) decl.value
      → RcTyped S retTy rl? (fun i => if i = decl.fvarId then some ji else J i) Γ k
      → RcTyped S retTy rl? J Γ (.jp decl k)
  | jmp {J Γ j as ji Γ₁}
    : J j = some ji → ji.params.size = as.size → ArgsFit Γ ji.params.toList as.toList
      → Γ.consumeArgsWith ji.params.toList as.toList = some Γ₁
      → BorrowArgsBacked Γ₁ ji.backs ji.params.toList as.toList → Γ₁.DropsTo ji.ctx
      → RcTyped S retTy rl? J Γ (.jmp j as)
  | cases {J Γ c i}
    : Γ c.discr = some i → i.IsLive → ¬ IsIgnoredTy i.ty
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info → (Γ.refine c.discr info).WF)
      → (∀ info k h,
        Alt.ctorAlt info k h ∈ c.alts.toList → ¬ i.Excludes info
          → RcTyped S retTy rl? J (Γ.refine c.discr info) k)
      → (∀ k, Alt.default k ∈ c.alts.toList → RcTyped S retTy rl? J Γ k)
      → RcTyped S retTy rl? J Γ (.cases c)
  | ret {J Γ x i Γ₁}
    : Γ x = some i → (IsObjTy i.ty ↔ IsObjTy retTy) → Γ.consume x = some Γ₁ → Γ₁.NoOwned
      → RcTyped S retTy rl? J Γ (.return x)
  | returnValues {J Γ as h rl objs t it Γ₁}
    : rl? = some rl → 0 < rl.numObjs → as.toList = objs ++ [.fvar t] → objs.length = rl.numObjs
      → (∀ a ∈ objs, Γ.ArgObj a) → Γ t = some it → it.IsLive
      → ScalarTy.ofExpr? it.ty = some .uint8
      → Γ.consumeArgs objs = some Γ₁ → Γ₁.NoOwned
      → RcTyped S retTy rl? J Γ (.returnValues as h)
  | unreach {J Γ ty} : RcTyped S retTy rl? J Γ (.unreach ty)
  | inc {J Γ x n check persistent k h i m}
    : Γ x = some i
      → (match i.mode with
        | .obj n' _ b => m = .obj (n' + n) false b
        | .persistent => m = .persistent
        | .nonref => i.IsObj ∧ check = true ∧ m = .nonref
        | .token => False)
      → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref) → (check = false → i.IsPtr)
      → i.IsObj → 0 < n → RcTyped S retTy rl? J (Γ.set x (some { i with mode := m })) k
      → RcTyped S retTy rl? J Γ (.inc x n check persistent k h)
  | dec {J Γ x n check persistent objs? k h i Γ₁ Γ₂}
    : Γ x = some i
      → (match i.mode with
        | .token => n = 1 ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ.set x none
        | .nonref => i.IsObj ∧ check = true ∧ objs? = none ∧ Γ₁ = Γ
        | _ => Γ.consumeN x n = some Γ₁)
      → Γ₁.DropsTo Γ₂ → Γ₂.WF → (persistent = true → i.mode = .persistent ∨ i.mode = .nonref)
      → (check = false → i.IsPtr) → (i.mode ≠ .token → i.IsObj)
      → (∀ s, objs? = some s → ∃ c, i.ctor? = some c ∧ c.isRef ∧ c.size = s)
      → RcTyped S retTy rl? J Γ₂ k
      → RcTyped S retTy rl? J Γ (.dec x n check persistent objs? k h)
  | uset {J Γ x i y k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive
      → ScalarTy.ofExpr? iy.ty = some .usize → (∀ j ji, J j = some ji → ji.ctx x = none)
      → RcTyped S retTy rl? J Γ k
      → RcTyped S retTy rl? J Γ (.uset x i y k h)
  | sset {J Γ x n off y ty k h ix iy}
    : Γ x = some ix → ix.mode = .obj 1 true none → Γ y = some iy → iy.IsLive → iy.ty = ty
      → ¬ IsObjTy ty → (∀ j ji, J j = some ji → ji.ctx x = none) → RcTyped S retTy rl? J Γ k
      → RcTyped S retTy rl? J Γ (.sset x n off y ty k h)

/-- The context of a function body: owned parameters hold one reference each. -/
def paramsCtx (ps : Array (Param .impure)) : RcCtx :=
  RcCtx.bindParams (fun _ => none) (fun _ => []) ps.toList

def Decl.RcTyped (S : Sigs) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c =>
    Lean.Compiler.LCNF.Sem.RcTyped S decl.type (S.resultLayout decl.name)
      (fun _ => none) (paramsCtx decl.params) c
  | .extern .. => True

theorem not_isObjTy_of_scalar {ty : Expr} {t : ScalarTy} (h : ScalarTy.ofExpr? ty = some t)
    : ¬ IsObjTy ty := by
  rintro (rfl | rfl | rfl | rfl | rfl) <;> simp [ScalarTy.ofExpr?] at h

theorem scalar_none_of_isObjTy {ty : Expr} (h : IsObjTy ty) : ScalarTy.ofExpr? ty = none := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isScalar_eq_false_of_isObjTy {ty : Expr} (h : IsObjTy ty) : ty.isScalar = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isPossibleRef_of_not_isObjTy {ty : Expr} (h : ¬ IsObjTy ty) : ty.isPossibleRef = false := by
  unfold IsObjTy at h
  unfold Lean.Expr.isPossibleRef
  split <;> simp_all [ImpureType.object, ImpureType.tobject]

theorem isObjTy_of_possibleRef {ty : Expr} (h : ty.isPossibleRef = true) : IsObjTy ty := by
  unfold Lean.Expr.isPossibleRef at h
  split at h <;> simp_all [IsObjTy, ImpureType.object, ImpureType.tobject]

theorem not_ignored_of_possibleRef {ty : Expr} (h : ty.isPossibleRef = true)
    : ¬ IsIgnoredTy ty := by
  rintro (rfl | rfl) <;> simp [Lean.Expr.isPossibleRef, ImpureType.erased, ImpureType.void] at h

theorem isDefiniteRef_object {ty : Expr} (h : ty.isDefiniteRef = true)
    : ty = ImpureType.object := by
  unfold Lean.Expr.isDefiniteRef at h; split at h <;> first | rfl | cases h

end Lean.Compiler.LCNF.Sem
