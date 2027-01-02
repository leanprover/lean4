module

public import Verif.VerifiedLcnfImpure.Proofs.Statements.Assumptions
public import Lean.Compiler.LCNF.Semantics.ToImpureOk
public import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead.Basic
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.AlphaEqv
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
public import Lean.Runtime
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing

/-!
Relational specification of `explicitBoxing`.

Per declaration with code, the pass rewrites the body (`Code.explicitBoxing`) and runs
`elimDeadVars` on the result. Its decisions (whether a variable needs a cast, which cast, which
`let` types to correct, whether a partial application needs the boxed version of its callee)
depend on the types in the local context, the signatures in the impure declaration store and the
`@[extern]` attributes. In the semantics boxing is erased and types only matter for `sproj`, so
the specification describes the shape of each change (`Code.Box`) and the types that the inserted
code expects:

* A cast `let y := w` of an input variable `x` is inserted in front of an instruction that reads
  `x` at a type `T` that is not equivalent for boxing to the type of `x`, and the instruction reads
  `y` instead (`CastVars` records `y ↦ x`). `w` is `box x` if `T` is not a scalar type, `unbox x`
  if it is, or, if `x` is bound to a constant `v` (a literal or a nullary full application) and
  `T` is not a scalar type, a nullary call of an auxiliary declaration that boxes `v` from the type
  of `x` to `T` (`Cast`). Only the instruction in front of which the casts are inserted reads them:
  the continuations, the alternatives of a `cases` and the body of a join point have no casts in
  scope.
* The types of `let`s may change, except the type of an `sproj`. The types of join points, `cases`
  and `unreach` become the result type of the declaration.
* `let x := v` with a closure call `v` stays a `let` if the corrected type of `x` is not a scalar
  type, and becomes `let c : tobject := v; let x := unbox c` for a fresh `c` if it is
  (`unboxResultIfNeeded`).
* `pap f as` becomes `pap (mkBoxedName f) as` if and only if the signature of `f` requires a boxed
  version.

The rewritten body has unique binders, so the inserted variables are fresh, and the output
declaration is `ElimDeadSpec.Decl.elimDeadVars` of it. In front of each output declaration the pass
places the auxiliary declarations it created for it (`BoxConstDecl`), each of which boxes the value
of a `let` of the input from its corrected scalar type to a type that is not scalar; the cast of a
constant names either one of those or the name of an entry of the auxiliary declaration cache at
the start of the pass (`AuxName`), since the cache is shared between all declarations of the
module. At the end, the pass appends the boxed versions (`IsBoxedVersion`) of the declarations
whose signature requires one (`RequiresBoxedVersion`). All of this is `Shape`.

The branch of `visitLet` that turns a scalar constructor into a literal is dead: the type of a
constructor `let` is corrected to `CtorInfo.type`, which is not a scalar type. The casting branch of
`castResultIfNeeded` is dead for the same reason: the type of a full application is corrected to the
result type of the callee, and the second lookup of the callee's signature returns the same entry,
since the callee is not named like a new declaration (`BoxingNamesFree`).

`explicitBoxing_run_refines` (in `Correct.lean`) states the semantic correctness that the relation
is designed for: the output module satisfies the typed contracts of the input module, transported to
the closure convention after the pass (`Impure.Env.boxCloTransport`), under the assumptions on the
contracts that `ModuleAssumptions` collects.

On a cache hit, the pass only knows that the cached key is `==` to the normalized new auxiliary
declaration. Concluding `CachedBoxConst` from that needs the fact that `==` on code (the opaque
`Code.beq`, implemented by the structural `eqImp`) implies structural equality up to `==` on types.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## Constants and auxiliary declarations -/

/-- The signatures from `sigs` and `rls`, definitionally equal to `CompilerM.StateModel.sigs`. -/
abbrev mkSigs (sigs : Std.HashMap Name (Signature .impure))
    (rls : Std.HashMap Name ResultLayout) : Sigs :=
  fun f =>
    match sigs[f]? with
    | some signature => some { signature, resultLayout := rls[f]? }
    | none => none

/-- The callees whose partial applications the pass retargets to their boxed versions. -/
def BoxedRequired (env : Environment) (sigs : Sigs) (f : Name) : Prop :=
  ∃ sig, sigs f = some sig ∧ RequiresBoxedVersion env sig = true

/-- A constant that `mkCast` boxes through an auxiliary declaration. -/
def IsConst : LetValue .impure → Prop
  | .lit _ => True
  | .fap _ args => args = #[]
  | _ => False

/--
`let x₁ : t₁' := v; let x₂ : t₂' := box t₁' x₁; return x₂` for distinct `x₁ x₂`, any binder names,
and types `t₁'` and `t₂'` that are `==` to `t₁` and `t₂`.
-/
def BoxConstCode (v : LetValue .impure) (t₁ t₂ : Expr) : Code .impure → Prop
  | .let ⟨x₁, _, t₁', v'⟩ (.let ⟨x₂, _, t₂', .box ty y⟩ (.return z)) =>
    v' = v ∧ y = x₁ ∧ z = x₂ ∧ x₂ ≠ x₁ ∧ (t₁' == t₁) = true ∧ (t₂' == t₂) = true ∧ ty = t₁'
  | _ => False

/--
`decl` is an auxiliary declaration without parameters that boxes the constant `v`, bound at a type
`==` to `t₁`, to a type `==` to `t₂`.
-/
def BoxConstDecl (v : LetValue .impure) (t₁ t₂ : Expr) (decl : Decl .impure) : Prop :=
  decl.params = #[] ∧ (decl.type == t₂) = true ∧ ∃ c, decl.value = .code c ∧ BoxConstCode v t₁ t₂ c

/-- `a` names an entry of the auxiliary declaration cache that is `BoxConstDecl v t₁ t₂`. -/
def CachedBoxConst
    (cache : List (AuxDeclCacheKey × Name)) (a : Name) (v : LetValue .impure) (t₁ t₂ : Expr)
    : Prop :=
  ∃ d : Decl .impure, (⟨.impure, d⟩, a) ∈ cache ∧ BoxConstDecl v t₁ t₂ d

/--
The names that casts of constants may call: `Aux a v t₁ t₂` says that `a` boxes `v`, bound at a
type `==` to `t₁`, to the type `t₂`.
-/
abbrev AuxName := Name → LetValue .impure → Expr → Expr → Prop

/-! ## The relation on code -/

/-- The constant values of the `let`-bound variables in scope, as bound by the input. -/
abbrev Binds := FVarId → Option (LetValue .impure)

/-- The inserted cast variables in scope, each with the input variable that it casts. -/
abbrev CastVars := FVarId → Option FVarId

def Binds.set (Γ : Binds) (x : FVarId) (v : LetValue .impure) : Binds := fun y =>
  if y = x then some v else Γ y

def CastVars.set (σ : CastVars) (y x : FVarId) : CastVars := fun z => if z = y then some x else σ z

/-- The output reads `y` where the input reads `x`: the same variable, or a cast of it. -/
def VarRel (σ : CastVars) (x y : FVarId) : Prop := y = x ∨ σ y = some x

def ArgRel (σ : CastVars) : Arg .impure → Arg .impure → Prop
  | .fvar x, .fvar y => VarRel σ x y
  | a₁, a₂ => a₂ = a₁

def ArgsRel (σ : CastVars) (as₁ as₂ : Array (Arg .impure)) : Prop :=
  AlphaEqv.ListRel (ArgRel σ) as₁.toList as₂.toList

/-- The types of the variables of the output in scope, as its binders declare them. -/
abbrev TyCtx := FVarId → Option Expr

/-- `typesEqvForBoxing`: no cast is needed between the two types. -/
def TypesEqv (t₁ t₂ : Expr) : Bool := (t₁.isScalar == t₂.isScalar) && (!t₁.isScalar || t₁ == t₂)

/--
`w` casts `x` from its type in `Θ`, which is not equivalent to `T` for boxing, to `T`: `box x` from
the type of `x` if `T` is not a scalar type, `unbox x` if it is, or, if `T` is not a scalar type, a
nullary call of an auxiliary declaration that boxes the constant that `x` is bound to from the type
of `x` to `T`.
-/
inductive Cast (Aux : AuxName) (Γ : Binds) (Θ : TyCtx) (x : FVarId) (T : Expr)
  : LetValue .impure → Prop
  | box (ty : Expr)
    : Θ x = some ty → TypesEqv ty T = false → T.isScalar = false → Cast Aux Γ Θ x T (.box ty x)
  | unbox (tx : Expr)
    : Θ x = some tx → TypesEqv tx T = false → T.isScalar = true → Cast Aux Γ Θ x T (.unbox x)
  | aux (a : Name) (v : LetValue .impure) (t₁ : Expr)
    : Γ x = some v → IsConst v → Θ x = some t₁ → Aux a v t₁ T → TypesEqv t₁ T = false
      → T.isScalar = false
      → Cast Aux Γ Θ x T (.fap a #[])

def TyCtx.set (Θ : TyCtx) (x : FVarId) (t : Expr) : TyCtx := fun y => if y = x then some t else Θ y

theorem TyCtx.set_ne {Θ : TyCtx} {y z : FVarId} (t : Expr) (h : z ≠ y) : Θ.set y t z = Θ z := by
  simp [TyCtx.set, h]

def TyCtx.bindParams (Θ : TyCtx) : List (Param .impure) → TyCtx
  | [] => Θ
  | p :: ps => (Θ.set p.fvarId p.type).bindParams ps

theorem TyCtx.bindParams_of_not_mem (Θ : TyCtx)
    : ∀ (ps : List (Param .impure)) (z : FVarId), z ∉ ps.map (·.fvarId) → Θ.bindParams ps z = Θ z
  | [], _, _ => rfl
  | p :: ps, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [TyCtx.bindParams, TyCtx.bindParams_of_not_mem _ ps z h.2]
    simp [TyCtx.set, h.1]

/-- The parameters of the join points in scope. -/
abbrev JpParams := FVarId → Option (Array (Param .impure))

def JpParams.set (Λ : JpParams) (j : FVarId) (ps : Array (Param .impure)) : JpParams := fun j' =>
  if j' = j then some ps else Λ j'

/--
The output reads `y` where the input reads `x` and the instruction expects a value of type `T`:
`x` itself if its type is equivalent to `T` for boxing, or a cast of `x` to `T`.
-/
def ExpectVar (Θ : TyCtx) (σ : CastVars) (T : Expr) (x y : FVarId) : Prop :=
  (y = x ∧ ∃ tx, Θ x = some tx ∧ TypesEqv tx T = true) ∨ (σ y = some x ∧ Θ y = some T)

def ExpectArg (Θ : TyCtx) (σ : CastVars) (T : Expr) : Arg .impure → Arg .impure → Prop
  | .fvar x, .fvar y => ExpectVar Θ σ T x y
  | .erased, .erased => True
  | _, _ => False

/--
The arguments `as₂` of the output for the arguments `as₁` of the input, where the `i`-th one is
expected to be of type `tf i`.
-/
def ArgsExpect (Θ : TyCtx) (σ : CastVars) (tf : Nat → Expr) (as₁ as₂ : Array (Arg .impure))
    : Prop :=
  as₂.size = as₁.size
    ∧ ∀ (i : Nat) (h₁ : i < as₁.size) (h₂ : i < as₂.size), ExpectArg Θ σ (tf i) as₁[i] as₂[i]

/-- The type that `tryCorrectLetDeclType` corrects the type `currentType` of `let _ := v` to. -/
def correctType (sigs : Std.HashMap Name (Signature .impure)) (currentType : Expr)
    : LetValue .impure → Expr
  | .fap f .. =>
    match sigs[f]? with
    | some sig => sig.type
    | none => currentType
  | .pap .. => ImpureType.object
  | .uproj .. => ImpureType.usize
  | .erased => ImpureType.tagged
  | .lit (.nat n) => if Nat.isPossibleRef n then currentType else ImpureType.tagged
  | .lit (.str ..) | .lit (.byteArray ..) => ImpureType.object
  | .ctor i _ => i.type
  | _ => currentType

/--
The let values of the output: the arguments may read casts to the types that the callee or
constructor expects (the parameter types of the callee of a full application, `tobject` otherwise),
and a partial application of `f` is retargeted to the boxed version of `f` if and only if `B f`.
`box`, `unbox` and `isShared` do not occur in the input.
-/
inductive LetValue.Box
  (B : Name → Prop) (S : Std.HashMap Name (Signature .impure)) (Θ : TyCtx) (σ : CastVars)
  : LetValue .impure → LetValue .impure → Prop
  | lit (l : LitValue) : LetValue.Box B S Θ σ (.lit l) (.lit l)
  | erased : LetValue.Box B S Θ σ .erased .erased
  | sproj (n off : Nat) (x : FVarId) : LetValue.Box B S Θ σ (.sproj n off x) (.sproj n off x)
  | uproj (i : Nat) (x : FVarId) : LetValue.Box B S Θ σ (.uproj i x) (.uproj i x)
  | oproj (i : Nat) (x : FVarId) : LetValue.Box B S Θ σ (.oproj i x) (.oproj i x)
  | reset (n : Nat) (x : FVarId) : LetValue.Box B S Θ σ (.reset n x) (.reset n x)
  | fap (f : Name) (sig : Signature .impure) {as₁ as₂}
    : S[f]? = some sig → ArgsExpect Θ σ (fun i => sig.params[i]!.type) as₁ as₂
      → LetValue.Box B S Θ σ (.fap f as₁) (.fap f as₂)
  | pap (f : Name) {as₁ as₂}
    : ¬ B f → ArgsExpect Θ σ (fun _ => ImpureType.tobject) as₁ as₂
      → LetValue.Box B S Θ σ (.pap f as₁) (.pap f as₂)
  | papBoxed (f : Name) {as₁ as₂}
    : B f → ArgsExpect Θ σ (fun _ => ImpureType.tobject) as₁ as₂
      → LetValue.Box B S Θ σ (.pap f as₁) (.pap (mkBoxedName f) as₂)
  | ctor (i : CtorInfo) {as₁ as₂}
    : ArgsExpect Θ σ (fun _ => ImpureType.tobject) as₁ as₂
      → LetValue.Box B S Θ σ (.ctor i as₁) (.ctor i as₂)
  | reuse (x : FVarId) (i : CtorInfo) (u : Bool) {as₁ as₂}
    : ArgsExpect Θ σ (fun _ => ImpureType.tobject) as₁ as₂
      → LetValue.Box B S Θ σ (.reuse x i u as₁) (.reuse x i u as₂)
  | fvar (f : FVarId) {as₁ as₂}
    : ArgsExpect Θ σ (fun _ => ImpureType.tobject) as₁ as₂
      → LetValue.Box B S Θ σ (.fvar f as₁) (.fvar f as₂)

/-- The type of an `sproj` selects the scalar that it reads, so it does not change. -/
def SprojType : LetValue .impure → Expr → Expr → Prop
  | .sproj .., t, t' => t' = t
  | _, _, _ => True

/-- The variables that the first instruction of `c` reads. These are bound when `c` runs. -/
def Code.HeadReads : Code .impure → FVarId → Prop
  | .let decl _, x => LetValue.fv decl.value x
  | .letValues _ _ as _ _, x => .fvar x ∈ as
  | .cases c, x => x = c.discr
  | .return y, x => x = y
  | .returnValues as _, x => .fvar x ∈ as
  | .jmp _ as, x => .fvar x ∈ as
  | .sset _ _ _ y _ _ _, x
  | .uset _ _ y _ _, x =>
    x = y
  | _, _ => False

/--
The first instruction of `c` reads `x` where it expects a value of type `T`: an argument of a full
application of a callee with signature in `S`, a constructor, `reuse`, partial application or
closure call argument (`tobject`), the discriminant of a `cases` (its `typeName`), the returned
variable (the result type `retTy`), an unboxed return argument (from `rl?`), a jump argument (the
join point parameter in `Λ`), or the value stored by `sset` or `uset`.
-/
def Code.HeadExpects (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
    (rl? : Option ResultLayout) (Λ : JpParams)
    : Code .impure → FVarId → Expr → Prop
  | .let decl _, x, T =>
    match decl.value with
    | .fap f as _ =>
      ∃ (sig : Signature .impure) (i : Nat),
        S[f]? = some sig ∧ as[i]? = some (Arg.fvar x) ∧ T = (sig.params[i]!).type
    | .ctor _ as _ | .reuse _ _ _ as _ | .pap _ as _ | .fvar _ as =>
      Arg.fvar x ∈ as ∧ T = ImpureType.tobject
    | _ => False
  | .letValues _ f as _ _, x, T =>
    ∃ (sig : Signature .impure) (i : Nat),
      S[f]? = some sig ∧ as[i]? = some (Arg.fvar x) ∧ T = (sig.params[i]!).type
  | .cases c, x, T =>
    x = c.discr ∧ T = mkConst c.typeName
  | .return y, x, T =>
    x = y ∧ T = retTy
  | .returnValues as _, x, T =>
    ∃ (rl : ResultLayout) (i : Nat),
      rl? = some rl ∧ as[i]? = some (Arg.fvar x) ∧ T = (rl.types)[i]!
  | .jmp j as, x, T =>
    ∃ (ps : Array (Param .impure)) (i : Nat),
      Λ j = some ps ∧ as[i]? = some (Arg.fvar x) ∧ T = (ps[i]!).type
  | .sset _ _ _ y ty _ _, x, T => x = y ∧ T = ty
  | .uset _ _ y _ _, x, T => x = y ∧ T = ImpureType.usize
  | _, _, _ => False

/-- Every type that the first instruction of `c` expects of a variable is a type of impure LCNF. -/
def Code.HeadKnown
    (S : Std.HashMap Name (Signature .impure)) (retTy : Expr) (rl? : Option ResultLayout)
    (Λ : JpParams) (c : Code .impure)
    : Prop :=
  ∀ x T, Code.HeadExpects S retTy rl? Λ c x T → Sem.KnownImpureTy T

mutual

/-- Every type that an instruction of `c` expects of a variable is a type of impure LCNF. -/
def Code.ExpectsKnown (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
    (rl? : Option ResultLayout)
    : JpParams → Code .impure → Prop
  | Λ, .let d k => Code.HeadKnown S retTy rl? Λ (.let d k) ∧ Code.ExpectsKnown S retTy rl? Λ k
  | Λ, .letValues ps f as k h =>
    Code.HeadKnown S retTy rl? Λ (.letValues ps f as k h) ∧ Code.ExpectsKnown S retTy rl? Λ k
  | Λ, .jp ⟨j, _, ps, _, b⟩ k =>
    Code.ExpectsKnown S retTy rl? (Λ.set j ps) b ∧ Code.ExpectsKnown S retTy rl? (Λ.set j ps) k
  | Λ, .cases ⟨tn, rt, d, ⟨alts⟩⟩ =>
    Code.HeadKnown S retTy rl? Λ (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
      ∧ Alts.ExpectsKnown S retTy rl? Λ alts
  | Λ, .sset x i o y ty k h =>
    Code.HeadKnown S retTy rl? Λ (.sset x i o y ty k h) ∧ Code.ExpectsKnown S retTy rl? Λ k
  | Λ, .uset x i y k h =>
    Code.HeadKnown S retTy rl? Λ (.uset x i y k h) ∧ Code.ExpectsKnown S retTy rl? Λ k
  | Λ, .oset _ _ _ k _
  | Λ, .setTag _ _ k _
  | Λ, .inc _ _ _ _ k _
  | Λ, .dec _ _ _ _ _ k _
  | Λ, .del _ k _ =>
    Code.ExpectsKnown S retTy rl? Λ k
  | Λ, .return x =>
    Code.HeadKnown S retTy rl? Λ (.return x)
  | Λ, .returnValues as h =>
    Code.HeadKnown S retTy rl? Λ (.returnValues as h)
  | Λ, .jmp j as =>
    Code.HeadKnown S retTy rl? Λ (.jmp j as)
  | _, .unreach _
  | _, .fun .. =>
    True

def Alts.ExpectsKnown (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
    (rl? : Option ResultLayout) (Λ : JpParams)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ExpectsKnown S retTy rl? Λ k ∧ Alts.ExpectsKnown S retTy rl? Λ alts

end

def Decl.ExpectsKnown (S : Std.HashMap Name (Signature .impure))
    (R : Std.HashMap Name ResultLayout) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ExpectsKnown S decl.type R[decl.name]? (fun _ => none) c
  | .extern .. => True

theorem Code.ExpectsKnown.head {S : Std.HashMap Name (Signature .impure)} {rt : Expr}
    {rl? : Option ResultLayout} {Λ : JpParams}
    : ∀ {c : Code .impure}, Code.ExpectsKnown S rt rl? Λ c → Code.HeadKnown S rt rl? Λ c
  | .let .., h
  | .letValues .., h
  | .cases ⟨_, _, _, ⟨_⟩⟩, h
  | .sset .., h
  | .uset .., h =>
    h.1
  | .return _, h
  | .returnValues .., h
  | .jmp .., h =>
    h
  | .jp ⟨_, _, _, _, _⟩ _, _
  | .oset .., _
  | .setTag .., _
  | .inc .., _
  | .dec .., _
  | .del .., _
  | .unreach _, _
  | .fun .., _ => fun _ _ hh =>
    hh.elim

theorem Alts.ExpectsKnown.cons
    {S : Std.HashMap Name (Signature .impure)} {rt : Expr} {rl? : Option ResultLayout}
    {Λ : JpParams} {a : Alt .impure}
    {as : List (Alt .impure)} (h : Alts.ExpectsKnown S rt rl? Λ (a :: as))
    : Code.ExpectsKnown S rt rl? Λ a.getCode ∧ Alts.ExpectsKnown S rt rl? Λ as := by
  rcases a with _ | _ | _ <;> exact h

theorem Code.ExpectsKnown.cases_alts
    {S : Std.HashMap Name (Signature .impure)} {rt : Expr} {rl? : Option ResultLayout}
    {Λ : JpParams} {cs : Cases .impure}
    (h : Code.ExpectsKnown S rt rl? Λ (.cases cs))
    : Alts.ExpectsKnown S rt rl? Λ cs.alts.toList := by
  rcases cs with ⟨_, _, _, ⟨_⟩⟩; exact h.2

mutual

/--
`Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂`: `c₂` is `c₁` with casts inserted, types changed, and
partial applications retargeted, as described in the module docstring, in a declaration with result
type `retTy`, result layout `rl?` and signatures `S`, where `Θ` holds the types of the variables of
`c₂` in scope. Each cast has the type that the instruction it precedes expects, each read of an
input variable reads it or a cast of it to the expected type, and the type of a `let` is corrected
by `correctType`. The cast variables `σ` are those inserted in front of the first instruction of
`c₁`; the code after it is related without cast variables.
-/
inductive Code.Box
  (B : Name → Prop) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
  (rl? : Option ResultLayout)
  : Binds → CastVars → JpParams → TyCtx → Code .impure → Code .impure → Prop
  | cast
    {Γ σ Λ Θ c₁ c₂}
    (y : FVarId) (binderName : Name) (type : Expr) (x : FVarId) (w : LetValue .impure)
    : Code.HeadExpects S retTy rl? Λ c₁ x type → Cast Aux Γ Θ x type w
      → Code.Box B Aux S retTy rl? Γ (σ.set y x) Λ (Θ.set y type) c₁ c₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ (.let ⟨y, binderName, type, w⟩ c₂)
  | let {Γ σ Λ Θ} (x : FVarId) (binderName : Name) (t t' : Expr) (v v' : LetValue .impure) {k₁ k₂}
    : LetValue.Box B S Θ σ v v' → t' = correctType S t v
      → (∀ f as, v = .fvar f as → t'.isScalar = false)
      → Code.Box B Aux S retTy rl? (Γ.set x v) (fun _ => none) Λ (Θ.set x t') k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.let ⟨x, binderName, t, v⟩ k₁)
        (.let ⟨x, binderName, t', v'⟩ k₂)
  | letCast
    {Γ σ Λ Θ}
    (x : FVarId) (binderName : Name) (t t' : Expr) (f : FVarId) (as : Array (Arg .impure))
    (c : FVarId) (binderName' : Name) (v' : LetValue .impure)
    {k₁ k₂}
    : LetValue.Box B S Θ σ (.fvar f as) v' → t' = correctType S t (.fvar f as) → t'.isScalar = true
      → Code.Box B Aux S retTy rl? (Γ.set x (.fvar f as))
        (fun _ => none)
        Λ ((Θ.set c ImpureType.tobject).set x t') k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.let ⟨x, binderName, t, .fvar f as⟩ k₁)
        (.let ⟨c, binderName', ImpureType.tobject, v'⟩ (.let ⟨x, binderName, t', .unbox c⟩ k₂))
  | letValues
    {Γ σ Λ Θ} (ps : Array (Param .impure)) (f : Name) (sig : Signature .impure)
    {as₁ as₂ : Array (Arg .impure)} {k₁ k₂}
    : S[f]? = some sig → ArgsExpect Θ σ (fun i => sig.params[i]!.type) as₁ as₂
      → Code.Box B Aux S retTy rl? Γ (fun _ => none) Λ (Θ.bindParams ps.toList) k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.letValues ps f as₁ k₁) (.letValues ps f as₂ k₂)
  | jp
    {Γ σ Λ Θ} (j : FVarId) (binderName : Name) (ps : Array (Param .impure)) (t : Expr) {b₁ b₂ k₁ k₂}
    : Code.Box B Aux S retTy rl? Γ (fun _ => none) (Λ.set j ps) (Θ.bindParams ps.toList) b₁ b₂
      → Code.Box B Aux S retTy rl? Γ (fun _ => none) (Λ.set j ps) Θ k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.jp ⟨j, binderName, ps, t, b₁⟩ k₁)
        (.jp ⟨j, binderName, ps, retTy, b₂⟩ k₂)
  | cases {Γ σ Λ Θ} (typeName : Name) (resultType : Expr) (discr discr' : FVarId) {alts₁ alts₂}
    : ExpectVar Θ σ (mkConst typeName) discr discr'
      → Alts.Box B Aux S retTy rl? Γ (fun _ => none) Λ Θ alts₁ alts₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.cases ⟨typeName, resultType, discr, ⟨alts₁⟩⟩)
        (.cases ⟨typeName, retTy, discr', ⟨alts₂⟩⟩)
  | sset {Γ σ Λ Θ} (x : FVarId) (i offset : Nat) (y y' : FVarId) (ty : Expr) {k₁ k₂}
    : ExpectVar Θ σ ty y y' → Code.Box B Aux S retTy rl? Γ (fun _ => none) Λ Θ k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.sset x i offset y ty k₁) (.sset x i offset y' ty k₂)
  | uset {Γ σ Λ Θ} (x : FVarId) (i : Nat) (y y' : FVarId) {k₁ k₂}
    : ExpectVar Θ σ ImpureType.usize y y' → Code.Box B Aux S retTy rl? Γ (fun _ => none) Λ Θ k₁ k₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.uset x i y k₁) (.uset x i y' k₂)
  | return {Γ σ Λ Θ} (x y : FVarId)
    : ExpectVar Θ σ retTy x y → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.return x) (.return y)
  | returnValues {Γ σ Λ Θ} (rl : ResultLayout) {as₁ as₂ : Array (Arg .impure)}
    : rl? = some rl → ArgsExpect Θ σ (fun i => rl.types[i]!) as₁ as₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.returnValues as₁) (.returnValues as₂)
  | jmp {Γ σ Λ Θ} (j : FVarId) (ps : Array (Param .impure)) {as₁ as₂}
    : Λ j = some ps → ArgsExpect Θ σ (fun i => ps[i]!.type) as₁ as₂
      → Code.Box B Aux S retTy rl? Γ σ Λ Θ (.jmp j as₁) (.jmp j as₂)
  | unreach {Γ σ Λ Θ} (t : Expr)
    : Code.Box B Aux S retTy rl? Γ σ Λ Θ (.unreach t) (.unreach retTy)

/-- The alternatives of a `cases` are related pointwise by `Code.Box`. -/
inductive Alts.Box
  (B : Name → Prop) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
  (rl? : Option ResultLayout)
  : Binds → CastVars → JpParams → TyCtx → List (Alt .impure) → List (Alt .impure) → Prop
  | nil {Γ σ Λ Θ} : Alts.Box B Aux S retTy rl? Γ σ Λ Θ [] []
  | ctorAlt {Γ σ Λ Θ} (info : CtorInfo) {k₁ k₂ alts₁ alts₂}
    : Code.Box B Aux S retTy rl? Γ σ Λ Θ k₁ k₂ → Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
      → Alts.Box B Aux S retTy rl? Γ σ Λ Θ (.ctorAlt info k₁ :: alts₁) (.ctorAlt info k₂ :: alts₂)
  | default {Γ σ Λ Θ} {k₁ k₂ alts₁ alts₂}
    : Code.Box B Aux S retTy rl? Γ σ Λ Θ k₁ k₂ → Alts.Box B Aux S retTy rl? Γ σ Λ Θ alts₁ alts₂
      → Alts.Box B Aux S retTy rl? Γ σ Λ Θ (.default k₁ :: alts₁) (.default k₂ :: alts₂)

end

theorem ExpectVar.varRel
    {Θ : TyCtx} {σ : CastVars} {T : Expr} {x y : FVarId} (h : ExpectVar Θ σ T x y)
    : VarRel σ x y :=
  h.imp (fun h => h.1) (fun h => h.1)

theorem ArgsExpect.argsRel
    {Θ : TyCtx} {σ : CastVars} {tf : Nat → Expr} {as₁ as₂ : Array (Arg .impure)}
    (h : ArgsExpect Θ σ tf as₁ as₂)
    : ArgsRel σ as₁ as₂ := by
  rcases as₁ with ⟨l₁⟩
  rcases as₂ with ⟨l₂⟩
  obtain ⟨hsz, h⟩ := h
  simp only [List.size_toArray, List.getElem_toArray] at hsz h
  unfold ArgsRel
  simp only
  induction l₁ generalizing l₂ tf with
  | nil =>
    cases l₂ with
    | nil => exact trivial
    | cons => simp at hsz
  | cons a₁ l₁ ih =>
    cases l₂ with
    | nil => simp at hsz
    | cons a₂ l₂ =>
      refine ⟨
        ?_,
        ih (l₂ := l₂)
          (tf := fun i => tf (i + 1))
          (hsz := by simpa using hsz)
          (h := fun i h₁ h₂ => by simpa using h (i + 1) (by simpa using h₁) (by simpa using h₂))
      ⟩
      have := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      cases a₁ <;> cases a₂ <;> simp_all [ExpectArg, ArgRel] <;> exact this.varRel

theorem correctType_sprojType
    (S : Std.HashMap Name (Signature .impure)) (t : Expr) (v : LetValue .impure)
    : SprojType v t (correctType S t v) := by
  cases v <;> simp [SprojType, correctType]

def TyCtx.ofParams (ps : Array (Param .impure)) : TyCtx :=
  TyCtx.bindParams (fun _ => none) ps.toList

def DeclValue.Box
    (B : Name → Prop) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure)) (retTy : Expr)
    (rl? : Option ResultLayout) (ps : Array (Param .impure))
    : DeclValue .impure → DeclValue .impure → Prop
  | .code c₁, .code c₂ =>
    Code.Box B Aux S retTy rl? (fun _ => none) (fun _ => none) (fun _ => none) (TyCtx.ofParams ps)
      c₁ c₂
  | .extern e₁, .extern e₂ => e₂ = e₁
  | _, _ => False

/--
The relation between an input declaration and its output: the output is `elimDeadVars` of the
input with its body transformed according to `Code.Box`, whose binders are unique, so the inserted
variables are fresh.
-/
def Rel
    (B : Name → Prop) (Aux : AuxName) (S : Std.HashMap Name (Signature .impure))
    (R : Std.HashMap Name ResultLayout) (d₁ d₂ : Decl .impure)
    : Prop :=
  ∃ mid : Decl .impure,
    mid = { d₁ with value := mid.value }
      ∧ DeclValue.Box B Aux S d₁.type R[d₁.name]? d₁.params d₁.value mid.value
      ∧ Decl.UniqueBinders mid ∧ d₂ = ElimDeadSpec.Decl.elimDeadVars mid

theorem Rel.name_params_code
    {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)}
    {R : Std.HashMap Name ResultLayout}
    {d d' : Decl .impure} (h : Rel B Aux S R d d')
    : d'.name = d.name ∧ d'.params = d.params
      ∧ ((∃ c, d'.value = .code c) → ∃ c, d.value = .code c) := by
  obtain ⟨mid, hmid, hb, -, rfl⟩ := h
  refine ⟨by rw [hmid]; rfl, by rw [hmid]; rfl, fun ⟨c, hc⟩ => ?_⟩
  simp only [ElimDeadSpec.Decl.elimDeadVars] at hc
  cases hv : d.value with
  | code c₁ => exact ⟨c₁, rfl⟩
  | extern e =>
    rw [hv] at hb
    cases hm : mid.value with
    | code => rw [hm] at hb; exact hb.elim
    | extern => rw [hm] at hc; simp [DeclValue.mapCode] at hc

/-! ## Boxed versions -/

/--
`return res` if `rt` is not a scalar type, `let r : rt.boxed := box rt res; return r` if it is.
-/
def BoxedTail (rt : Expr) (res : FVarId) : Code .impure → Prop
  | .return x => x = res ∧ rt.isScalar = false
  | .let ⟨r, _, t, .box ty x⟩ (.return y) =>
    x = res ∧ y = r ∧ t = rt.boxed ∧ ty = rt ∧ rt.isScalar = true
  | _ => False

/--
The body of a boxed version with parameters `ps` of a declaration with parameters `qs` and result
type `rt`: unbox the parameters at the positions of the scalar parameters of `qs` to their types,
call `f` with the other parameters and the unboxed ones, binding the result at `rt`, and box the
result if `rt` is a scalar type.
-/
inductive BoxedCode (f : Name) (ps qs : Array (Param .impure)) (rt : Expr)
  : CastVars → Code .impure → Prop
  | unbox {σ} (u : FVarId) (binderName : Name) (type : Expr) (p : FVarId) {c}
    : (∃ (i : Nat) (h₁ : i < ps.size) (h₂ : i < qs.size),
        ps[i].fvarId = p ∧ type = qs[i].type ∧ qs[i].type.isScalar = true)
      → BoxedCode f ps qs rt (σ.set u p) c
      → BoxedCode f ps qs rt σ (.let ⟨u, binderName, type, .unbox p⟩ c)
  | call {σ} (res : FVarId) (binderName : Name) (type : Expr) (args : Array (Arg .impure)) {tail}
    : args.size = ps.size → qs.size = ps.size
      → (∀ (i : Nat) (h : i < ps.size) (h' : i < args.size) (h'' : i < qs.size),
        (args[i] = .fvar ps[i].fvarId ∧ qs[i].type.isScalar = false)
          ∨ (∃ u, args[i] = .fvar u ∧ σ u = some ps[i].fvarId ∧ qs[i].type.isScalar = true))
      → type = rt → BoxedTail rt res tail
      → BoxedCode f ps qs rt σ (.let ⟨res, binderName, type, .fap f args⟩ tail)

structure IsBoxedVersion (d b : Decl .impure) : Prop where
  name : b.name = mkBoxedName d.name
  params : b.params.size = d.params.size
  type : b.type = d.type.boxed
  paramTypes
    : ∀ (i : Nat) (h₁ : i < b.params.size) (h₂ : i < d.params.size),
      b.params[i].type = d.params[i].type.boxed ∧ b.params[i].borrow = false
  body
    : ∃ c, b.value = .code c
      ∧ (BoxedCode d.name b.params d.params d.type (fun _ => none) c
        ∨ ∃ (i : Nat) (h₁ : i < b.params.size) (h₂ : i < d.params.size),
          d.value = .code (.return d.params[i].fvarId) ∧ c = .return b.params[i].fvarId)
  uniqueBinders : Decl.UniqueBinders b

/-! ## The pass -/

/--
The output `decls'` of the pass on `decls`: the output declarations `outs` related to the input
declarations by `Rel`, each preceded by the auxiliary declarations in the corresponding element of
`auxs`, followed by the boxed versions `boxeds` of the declarations whose signature requires one.
An auxiliary declaration boxes the value `v` of a `let` of an input declaration from the type that
`correctType` corrects the type of the `let` to, which is a scalar type, to a type that is not, and
which is a type of impure LCNF if the input expects only such types (`Decl.ExpectsKnown`).
-/
def Shape
    (env : Environment) (B : Name → Prop) (S : Std.HashMap Name (Signature .impure))
    (R : Std.HashMap Name ResultLayout)
    (cache : List (AuxDeclCacheKey × Name)) (decls : Array (Decl .impure))
    (auxs : List (List (Decl .impure))) (outs boxeds : List (Decl .impure))
    (decls' : Array (Decl .impure))
    : Prop :=
  ∃ Aux : AuxName,
    AlphaEqv.ListRel (Rel B Aux S R) decls.toList outs ∧ auxs.length = outs.length
      ∧ (∀ as ∈ auxs, ∀ d ∈ as, ∃ v t₁ t₂,
        IsConst v ∧ BoxConstDecl v t₁ t₂ d ∧ TypesEqv t₁ t₂ = false ∧ t₂.isScalar = false
          ∧ ((∀ d ∈ decls, Decl.ExpectsKnown S R d) → Sem.KnownImpureTy t₂)
          ∧ ∃ src ∈ decls.toList, ∃ c ld,
            src.value = .code c ∧ ld ∈ Code.letDecls c ∧ ld.value = v
              ∧ t₁ = correctType S ld.type v)
      ∧ (∀ a v t₁ t₂,
        Aux a v t₁ t₂
          → (∃ as ∈ auxs, ∃ d ∈ as, d.name = a ∧ BoxConstDecl v t₁ t₂ d)
            ∨ CachedBoxConst cache a v t₁ t₂)
      ∧ let pre := (List.zipWith (fun as d => as ++ [d]) auxs outs).flatten
        AlphaEqv.ListRel IsBoxedVersion
            (pre.filter fun d => RequiresBoxedVersion env ⟨d.toSignature, R[d.name]?⟩)
            boxeds
          ∧ decls'.toList = pre ++ boxeds

/-- The names of the new declarations produced by `explicitBoxing`. -/
def newNames (auxs : List (List (Decl .impure))) (boxeds : List (Decl .impure)) : List Name :=
  (auxs.flatten ++ boxeds).map (·.name)

/--
The new declarations have pairwise distinct names that are not declared by the input, the
constants that the new auxiliary declarations box are not new declarations, and the auxiliary
declarations are named after input declarations. The pass ensures this if the input is free of such
names (`BoxingNamesFree`).
-/
structure NamesFresh
    (decls : Array (Decl .impure)) (auxs : List (List (Decl .impure)))
    (boxeds : List (Decl .impure))
    : Prop where
  nodup : (newNames auxs boxeds).Nodup
  notInput : ∀ n ∈ newNames auxs boxeds, n ∉ decls.toList.map (·.name)
  auxCallees
    : ∀ as ∈ auxs, ∀ d ∈ as, ∀ c,
      (∃ t₁ t₂, BoxConstDecl (.fap c #[]) t₁ t₂ d) → c ∉ newNames auxs boxeds
  auxNames
    : ∀ as ∈ auxs, ∀ d ∈ as, ∃ src ∈ decls.toList, ∃ i,
      d.name = src.name ++ (`_boxed_const).appendIndexAfter i

/-! ## The state after the pass -/

/--
The pass adds an entry to the auxiliary declaration cache for each auxiliary declaration it
creates, mapping the normalized declaration to its name.
-/
def CacheExtended (cache cache' : List (AuxDeclCacheKey × Name)) (auxs : List (List (Decl .impure)))
    : Prop :=
  ∃ new,
    cache' = new ++ cache
      ∧ ∀ e ∈ new, ∃ (d : Decl .impure) (v : LetValue .impure) (t₁ t₂ : Expr),
        e.1 = ⟨.impure, d⟩ ∧ IsConst v ∧ BoxConstDecl v t₁ t₂ d
          ∧ ∃ as ∈ auxs, ∃ a ∈ as, a.name = e.2 ∧ BoxConstDecl v t₁ t₂ a

/--
The impure declaration store after the pass: the new declarations `news` are saved (for a name
that several of them share, one of them), and the entries of all other names are those of the store
`sigs`, `decls` before the pass.
-/
structure Saved
    (sigs : Std.HashMap Name (Signature .impure)) (decls : Std.HashMap Name (Decl .impure))
    (news : List (Decl .impure)) (s' : CompilerM.State)
    : Prop where
  saved
    : ∀ d ∈ news, ∃ d' ∈ news,
      d'.name = d.name ∧ s'.impureSigs[d.name]? = some d'.toSignature
        ∧ s'.impureDecls[d.name]? = some d'
  sigsFrame : ∀ n, (∀ d ∈ news, d.name ≠ n) → s'.impureSigs[n]? = sigs[n]?
  declsFrame : ∀ n, (∀ d ∈ news, d.name ≠ n) → s'.impureDecls[n]? = decls[n]?

end Lean.Compiler.LCNF.ExplicitBoxingSpec

end

/-!
`PassSpec` mentions `explicitBoxing`, whose definition is not exposed (as in the original, the
other definitions of the pass are private), so it is not exposed either.
-/

public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

/--
`explicitBoxing`, run in the impure phase (`getType` looks up variables of the purity of the
phase) on well-formed input of the expected phase without names of the form of the new declarations
and with closed types, does not throw. Its output has the shape `Shape`, the new declarations have
fresh names, and the local context records the parameters of its join points.
Partial applications are retargeted exactly for the callees whose signature requires a boxed
version, the auxiliary declaration cache is extended by the new auxiliary declarations, and the new
declarations are saved in the impure declaration store. It does not change the environment, and the
name generator does not generate the variables of its output. Distinct declarations of the output
have disjoint variables, and the local context records the output if the name generator did not
generate a variable that the local context recorded as a `let` declaration before the pass.
-/
def PassSpec : Prop :=
  ∀ decls,
    Decls.WF decls → VarsDisjoint decls → (∀ decl ∈ decls, Decl.PreBoxing decl)
      → BoxingNamesFree decls → (∀ decl ∈ decls, Decl.TypesClosed decl)
      → (∀ decl ∈ decls, Decl.ExtraTypesClosed decl)
      → ∀ env sigs rls impureDecls cache ngen lctx,
        ⦃fun ctx s =>
          ctx.phase = .impure ∧ s.env = env ∧ s.impureSigs = sigs ∧ s.resultLayouts = rls
            ∧ s.impureDecls = impureDecls
            ∧ s.auxDeclCache = cache ∧ s.ngen = ngen ∧ s.lctx = lctx ∧ (∀ decl ∈ decls, Pre decl s)
            ∧ LCtx.TypesClosed s.lctx ∧ SigsTypesClosed s.impureSigs
            ∧ (∀ (f : Name) (sig : Signature .impure), s.impureSigs[f]? = some sig → sig.name = f)⦄
        explicitBoxing.run decls
        ⦃
          fun r _ s' =>
            ∃ auxs outs boxeds,
              Shape env (BoxedRequired env (mkSigs sigs rls)) sigs rls cache decls auxs outs boxeds r
                ∧ NamesFresh decls auxs boxeds ∧ (∀ d ∈ r, Decl.JpsInLCtx s'.lctx d)
                ∧ CacheExtended cache s'.auxDeclCache auxs
                ∧ Saved sigs impureDecls (auxs.flatten ++ boxeds) s' ∧ s'.env = env
                ∧ s'.resultLayouts = rls
                ∧ (∀ d ∈ r, NGenFresh s'.ngen d) ∧ VarsDisjoint r
                ∧ (LetsFresh ngen lctx → ∀ d ∈ r, Decl.InLCtx s'.lctx d);
          fun _ => False
        ⦄

end Lean.Compiler.LCNF.ExplicitBoxingSpec

end
