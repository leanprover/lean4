module

public import Verif.VerifiedLcnfImpure.Base.LCtx
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.CoverWeak
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
The precondition of `expandResetReuse` (`ExpandInputOk`), including that the local context records
the values of the `let`s of the input (`Decl.LetsInLCtx`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ERSpec

open Sem

/-- The values of the `let`s of the local context. -/
abbrev LetVals := FVarId → Option (LetValue .impure)

/-- The values of the `let`s of `lctx`. -/
def lvOf (lctx : LCtx) : LetVals := fun y => ((lctx.letDecls .impure)[y]?).map (·.value)

/-- A `let` has its value in `L`, and the parameters of a join point have none. -/
def Head.LetsIn (L : LetVals) : Head → Prop
  | .let decl => L decl.fvarId = some decl.value
  | .letValues ps _ _ => ∀ p ∈ ps.toList, L p.fvarId = none
  | .jp _ _ ps _ => ∀ p ∈ ps.toList, L p.fvarId = none
  | _ => True

/-- The `let`s of `c` have their values in `L`, and its join point parameters have none. -/
abbrev Code.LetsIn (L : LetVals) : Code .impure → Prop := Code.AllH (Head.LetsIn L)

abbrev Alts.LetsIn (L : LetVals) : List (Alt .impure) → Prop := Alts.AllH (Head.LetsIn L)

theorem Code.letsIn_let {L : LetVals} {decl : LetDecl .impure} {k : Code .impure}
    : Code.LetsIn L (.let decl k) ↔ L decl.fvarId = some decl.value ∧ Code.LetsIn L k :=
  Iff.rfl

theorem Code.letsIn_jp {L : LetVals} {decl : FunDecl .impure} {k : Code .impure}
    : Code.LetsIn L (.jp decl k)
      ↔ (∀ p ∈ decl.params.toList, L p.fvarId = none) ∧ Code.LetsIn L decl.value
        ∧ Code.LetsIn L k :=
  Code.all_jp ..

/--
The local context records the `let`s of `decl` with their values, and the parameters and join point
parameters of `decl` are not `let`s. The pass reads the values of `let`s from the local context to
detect sets that store a field back into the object it was projected from.
-/
def Decl.LetsInLCtx (lctx : LCtx) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => (∀ p ∈ decl.params.toList, lvOf lctx p.fvarId = none) ∧ Code.LetsIn (lvOf lctx) c
  | .extern .. => True

/-! ## Syntactic facts about the reference counting instructions -/

mutual

/-- The results of the `reset`s of `c`. -/
def Code.resetVars : Code .impure → List FVarId
  | .let decl k => (if decl.value matches .reset .. then [decl.fvarId] else []) ++ Code.resetVars k
  | .letValues _ _ _ k _ => Code.resetVars k
  | .jp ⟨_, _, _, _, b⟩ k => Code.resetVars b ++ Code.resetVars k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.resetVars alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.resetVars k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.resetVars : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.resetVars k ++ Alts.resetVars alts

end

mutual

/-- Every `inc` of `c` has a positive count. -/
def Code.IncsPos : Code .impure → Prop
  | .let _ k
  | .letValues _ _ _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.IncsPos k
  | .inc _ n _ _ k _ => 0 < n ∧ Code.IncsPos k
  | .jp ⟨_, _, _, _, b⟩ k => Code.IncsPos b ∧ Code.IncsPos k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.IncsPos alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.IncsPos : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.IncsPos k ∧ Alts.IncsPos alts

end

mutual

/-- Every `dec` of a variable of `R` in `c` has count one. -/
def Code.DecsOne (R : List FVarId) : Code .impure → Prop
  | .let _ k
  | .letValues _ _ _ k _
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .del _ k _ =>
    Code.DecsOne R k
  | .dec y n _ _ _ k _ => (y ∈ R → n = 1) ∧ Code.DecsOne R k
  | .jp ⟨_, _, _, _, b⟩ k => Code.DecsOne R b ∧ Code.DecsOne R k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.DecsOne R alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.DecsOne (R : List FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.DecsOne R k ∧ Alts.DecsOne R alts

end

def Decl.IncsPos (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.IncsPos c
  | .extern .. => True

/-- Every `dec` of the result of a `reset` has count one. -/
def Decl.ResetDecsOne (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.DecsOne (Code.resetVars c) c
  | .extern .. => True

mutual

/-- The binders of `c` other than the results of `reset`s. -/
def Code.nonResetBinders : Code .impure → List FVarId
  | .let decl k =>
    (if decl.value matches .reset .. then [] else [decl.fvarId]) ++ Code.nonResetBinders k
  | .letValues ps _ _ k _ =>
    ps.toList.map (·.fvarId) ++ Code.nonResetBinders k
  | .jp ⟨j, _, ps, _, b⟩ k =>
    j :: ps.toList.map (·.fvarId) ++ Code.nonResetBinders b ++ Code.nonResetBinders k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.nonResetBinders alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.nonResetBinders k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.nonResetBinders : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.nonResetBinders k ++ Alts.nonResetBinders alts

end

/-- The variables that `v` reads in the Impure-level semantics, other than the token of a `reuse`. -/
def LetValue.rd : LetValue .impure → FVarId → Prop
  | .reuse _ _ _ as _, x => .fvar x ∈ as
  | v, x => LetValue.fv v x

/-- The live tokens after binding `x` to `v`. -/
def nextK (x : FVarId) (v : LetValue .impure) (K : List FVarId) : List FVarId :=
  match v with
  | .reuse t .. => K.filter (· != t)
  | .reset .. => x :: K
  | _ => K

/-- A `reuse` uses a live token. -/
def tokArg (K : List FVarId) : LetValue .impure → Prop
  | .reuse t .. => t ∈ K
  | _ => True

mutual

/-- `j` is the target of a `jmp` in `c` that is not in the body of a join point never jumped to. -/
def Code.LJ : Code .impure → FVarId → Prop
  | .let _ k, x
  | .letValues _ _ _ k _, x
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x =>
    Code.LJ k x
  | .jp ⟨j, _, _, _, b⟩ k, x =>
    (Code.LJ k j ∧ Code.LJ b x) ∨ (x ≠ j ∧ Code.LJ k x)
  | .jmp j _, x =>
    x = j
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x =>
    Alts.LJ alts x
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    False

def Alts.LJ : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x =>
    Code.LJ k x ∨ Alts.LJ alts x

end

theorem Alts.lj_mem
    : ∀ {alts : List (Alt .impure)} {x : FVarId},
      Alts.LJ alts x
        → (∃ info k h, Alt.ctorAlt info k h ∈ alts ∧ Code.LJ k x)
          ∨ (∃ k, Alt.default k ∈ alts ∧ Code.LJ k x)
  | [], _, h => h.elim
  | .ctorAlt _ k _ :: alts, x, hl
  | .default k :: alts, x, hl => by
    rcases hl with hl | hl
    · first | exact .inl ⟨_, k, _, .head _, hl⟩ | exact .inr ⟨k, .head _, hl⟩
    · rcases Alts.lj_mem hl with ⟨i, k', h', hm, hl⟩ | ⟨k', hm, hl⟩
      · exact .inl ⟨i, k', h', .tail _ hm, hl⟩
      · exact .inr ⟨k', .tail _ hm, hl⟩
  | .alt _ _ _ h :: _, _, _ => nomatch h

mutual

/--
The results `R` of `reset`s are read only by `dec` and as the token of `reuse`, every `reuse` uses a
live token of `K`, the targets of `uset`/`sset` are not in `OP`, and there is no `oset` or `setTag`.
-/
def Code.TokOk (R OP : List FVarId) (K : List FVarId) : Code .impure → Prop
  | .let decl k =>
    (∀ x, LetValue.rd decl.value x → x ∉ R) ∧ tokArg K decl.value
      ∧ Code.TokOk R OP (nextK decl.fvarId decl.value K) k
  | .letValues _ _ as k _ => (∀ x, .fvar x ∈ as → x ∉ R) ∧ Code.TokOk R OP K k
  | .jp ⟨j, _, _, _, b⟩ k => (Code.LJ k j → Code.TokOk R OP K b) ∧ Code.TokOk R OP K k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ => d ∉ R ∧ Alts.TokOk R OP K alts
  | .jmp _ as => ∀ x, .fvar x ∈ as → x ∉ R
  | .return x => x ∉ R
  | .returnValues as _ => ∀ x, .fvar x ∈ as → x ∉ R
  | .unreach _ => True
  | .uset x _ y k _ | .sset x _ _ y _ k _ => x ∉ R ∧ y ∉ R ∧ x ∉ OP ∧ Code.TokOk R OP K k
  | .inc _ _ _ _ k _ | .del _ k _ => Code.TokOk R OP K k
  | .dec x _ _ _ _ k _ => Code.TokOk R OP (K.filter (· != x)) k
  | .oset .. | .setTag .. | .fun .. => False

def Alts.TokOk (R OP : List FVarId) (K : List FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.TokOk R OP K k ∧ Alts.TokOk R OP K alts

end

mutual

/-- The variables bound by an `oproj` in `c`. -/
def Code.oprojVars : Code .impure → List FVarId
  | .let decl k => (if decl.value matches .oproj .. then [decl.fvarId] else []) ++ Code.oprojVars k
  | .letValues _ _ _ k _ => Code.oprojVars k
  | .jp ⟨_, _, _, _, b⟩ k => Code.oprojVars b ++ Code.oprojVars k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.oprojVars alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.oprojVars k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.oprojVars : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.oprojVars k ++ Alts.oprojVars alts

/-- The binders of `c` other than the results of `oproj`s. -/
def Code.nonOprojBinders : Code .impure → List FVarId
  | .let decl k =>
    (if decl.value matches .oproj .. then [] else [decl.fvarId]) ++ Code.nonOprojBinders k
  | .letValues ps _ _ k _ =>
    ps.toList.map (·.fvarId) ++ Code.nonOprojBinders k
  | .jp ⟨j, _, ps, _, b⟩ k =>
    j :: ps.toList.map (·.fvarId) ++ Code.nonOprojBinders b ++ Code.nonOprojBinders k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.nonOprojBinders alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.nonOprojBinders k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.nonOprojBinders : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.nonOprojBinders k ++ Alts.nonOprojBinders alts

end

mutual

theorem Code.count_resetVars
    : ∀ (c : Code .impure) (x : FVarId),
      (Code.resetVars c).count x + (Code.nonResetBinders c).count x = (Code.binders c).count x
  | .let decl k, x => by
    have := Code.count_resetVars k x
    simp only [Code.resetVars, Code.nonResetBinders, Code.binders, List.count_append,
      List.count_cons]
    by_cases hx : decl.fvarId = x <;> cases decl.value <;> simp [hx] <;> omega
  | .letValues ps _ _ k _, x => by
    have := Code.count_resetVars k x
    simp only [Code.resetVars, Code.nonResetBinders, Code.binders, List.count_append]
    omega
  | .jp ⟨j, _, ps, _, b⟩ k, x => by
    have := Code.count_resetVars b x
    have := Code.count_resetVars k x
    simp only [Code.resetVars, Code.nonResetBinders, Code.binders, List.count_append,
      List.count_cons, List.cons_append]
    split <;> omega
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => by
    simp only [Code.resetVars, Code.nonResetBinders, Code.binders]
    exact Alts.count_resetVars alts x
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x => by
    simp only [Code.resetVars, Code.nonResetBinders, Code.binders]
    exact Code.count_resetVars k x
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    simp [Code.resetVars, Code.nonResetBinders, Code.binders]

theorem Alts.count_resetVars
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      (Alts.resetVars alts).count x + (Alts.nonResetBinders alts).count x
        = (Alts.binders alts).count x
  | [], _ => by simp [Alts.resetVars, Alts.nonResetBinders, Alts.binders]
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x => by
    have := Code.count_resetVars k x
    have := Alts.count_resetVars alts x
    simp only [Alts.resetVars, Alts.nonResetBinders, Alts.binders, List.count_append]
    omega

end

mutual

theorem Code.count_oprojVars
    : ∀ (c : Code .impure) (x : FVarId),
      (Code.oprojVars c).count x + (Code.nonOprojBinders c).count x = (Code.binders c).count x
  | .let decl k, x => by
    have := Code.count_oprojVars k x
    simp only [Code.oprojVars, Code.nonOprojBinders, Code.binders, List.count_append,
      List.count_cons]
    by_cases hx : decl.fvarId = x <;> cases decl.value <;> simp [hx] <;> omega
  | .letValues ps _ _ k _, x => by
    have := Code.count_oprojVars k x
    simp only [Code.oprojVars, Code.nonOprojBinders, Code.binders, List.count_append]
    omega
  | .jp ⟨j, _, ps, _, b⟩ k, x => by
    have := Code.count_oprojVars b x
    have := Code.count_oprojVars k x
    simp only [Code.oprojVars, Code.nonOprojBinders, Code.binders, List.count_append,
      List.count_cons, List.cons_append]
    split <;> omega
  | .cases ⟨_, _, _, ⟨alts⟩⟩, x => by
    simp only [Code.oprojVars, Code.nonOprojBinders, Code.binders]
    exact Alts.count_oprojVars alts x
  | .oset _ _ _ k _, x
  | .uset _ _ _ k _, x
  | .sset _ _ _ _ _ k _, x
  | .setTag _ _ k _, x
  | .inc _ _ _ _ k _, x
  | .dec _ _ _ _ _ k _, x
  | .del _ k _, x => by
    simp only [Code.oprojVars, Code.nonOprojBinders, Code.binders]
    exact Code.count_oprojVars k x
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ => by
    simp [Code.oprojVars, Code.nonOprojBinders, Code.binders]

theorem Alts.count_oprojVars
    : ∀ (alts : List (Alt .impure)) (x : FVarId),
      (Alts.oprojVars alts).count x + (Alts.nonOprojBinders alts).count x
        = (Alts.binders alts).count x
  | [], _ => by simp [Alts.oprojVars, Alts.nonOprojBinders, Alts.binders]
  | .ctorAlt _ k _ :: alts, x
  | .default k :: alts, x
  | .alt _ _ k _ :: alts, x => by
    have := Code.count_oprojVars k x
    have := Alts.count_oprojVars alts x
    simp only [Alts.oprojVars, Alts.nonOprojBinders, Alts.binders, List.count_append]
    omega

end

/-- The token discipline of `expandResetReuse` (`Code.TokOk`) for the whole body of `decl`. -/
def Decl.TokOk (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.TokOk (Code.resetVars c) (Code.oprojVars c) [] c
  | .extern .. => True

end Lean.Compiler.LCNF.ERSpec

namespace Lean.Compiler.LCNF.Sem

/--
The syntactic preconditions of `expandResetReuse` on `decls` in the state `s`: the types are known,
the results of `reuse` are unannotated, the resets are sized, the `reuse`s are covered by the sets
after them, no set targets a projected variable, every `reuse` reuses an object, the name generator
does not generate the variables of `decls`, the local context records the values of their
`let`s, every `inc` has a positive count, every `dec` of a token has count one, and the tokens and
projections are used as `Code.TokOk` requires.
-/
structure ExpandInputOk (decls : Array (Decl .impure)) (s : CompilerM.State) : Prop where
  impureTypesKnown : ∀ d ∈ decls, Decl.ImpureTypesKnown d
  reuseUnannotated : ∀ d ∈ decls, Decl.ReuseUnannotated d
  resetsSized : ∀ d ∈ decls, Decl.ResetsSized d
  reuseCoveredW : ∀ d ∈ decls, Decl.ReuseCoveredW d
  setsUnprojected : ∀ d ∈ decls, Decl.SetsUnprojected d
  reusesObject : ∀ d ∈ decls, Decl.ReusesObject d
  ngen : ∀ d ∈ decls, NGenFresh s.ngen d
  lets : ∀ d ∈ decls, ERSpec.Decl.LetsInLCtx s.lctx d
  incsPos : ∀ d ∈ decls, ERSpec.Decl.IncsPos d
  resetDecsOne : ∀ d ∈ decls, ERSpec.Decl.ResetDecsOne d
  tokOk : ∀ d ∈ decls, ERSpec.Decl.TokOk d

end Lean.Compiler.LCNF.Sem
