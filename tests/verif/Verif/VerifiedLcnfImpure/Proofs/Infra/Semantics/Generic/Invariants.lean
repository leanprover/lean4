module

public import Lean.Compiler.LCNF.Semantics.Generic.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.All
public import Verif.VerifiedLcnfImpure.Base.Axioms
public import Verif.VerifiedLcnfImpure.Base.LCtx
public import Verif.VerifiedLcnfImpure.Base.CompilerM
public import Lean.Compiler.LCNF.Types

/-!
Syntactic invariants of impure LCNF that the passes establish for one another but that the
end-to-end theorems do not mention (`Semantics/Generic/Invariants.lean` has those that they do): the
phase before the memory management passes (`Decl.PreRC`), the well-formedness of `cases` and of the
binders and types of code and alternatives, jumps (`Code.JumpsTo`) and their closedness in the local
context, and the invariants on the shapes of resets, reuses and `sset`s that `insertResetReuse` and
`explicitRc` rely on.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

/--
The let value is none of those that the memory management passes introduce.
-/
def LetValue.NoMemory : LetValue .impure → Prop
  | .reset .. | .reuse .. | .box .. | .unbox .. | .isShared .. => False
  | _ => True

/-- The instruction is no reference counting instruction and no in-place update of an object. -/
def Head.NoRC : Head → Prop
  | .oset .. | .setTag .. | .inc .. | .dec .. | .del .. | .fun => False
  | _ => True

/--
`c` contains no reference counting instructions. 
-/
abbrev Code.NoRC : Code .impure → Prop := Code.AllH Head.NoRC

/--
The body of `decl` contains no reference counting instructions.
-/
abbrev Decl.NoRC : Decl .impure → Prop := Decl.AllH Head.NoRC

/--
The value of a `let` satisfies `LetValue.NoMemory`.
-/
def Head.LetValuesNoMemory : Head → Prop
  | .let decl => LetValue.NoMemory decl.value
  | _ => True

/--
Every let value of `c` satisfies `LetValue.NoMemory`.
-/
abbrev Code.LetValuesNoMemory : Code .impure → Prop := Code.AllH Head.LetValuesNoMemory

/--
Every let value of the body of `decl` satisfies `LetValue.NoMemory`.
-/
abbrev Decl.LetValuesNoMemory : Decl .impure → Prop := Decl.AllH Head.LetValuesNoMemory

/--
`decl` is in the phase of the pipeline before the memory management passes (`insertResetReuse`,
`explicitBoxing`, `explicitRc`, `expandResetReuse`).
-/
def Decl.PreRC (decl : Decl .impure) : Prop := Decl.NoRC decl ∧ Decl.LetValuesNoMemory decl

/-- `Decl.PreRC` as a condition on the body. -/
theorem Decl.preRC_iff {decl : Decl .impure}
    : Decl.PreRC decl
      ↔ match decl.value with
        | .code c => Code.NoRC c ∧ Code.LetValuesNoMemory c
        | .extern .. => True := by
  unfold Decl.PreRC Decl.NoRC Decl.LetValuesNoMemory Decl.AllH Decl.All
  cases decl.value <;> simp

/-! ## Well-formed `cases` -/

def Alt.ctorIdx? : Alt .impure → Option Nat
  | .ctorAlt info _ _ => some info.cidx
  | _ => none

/-- No two constructor alternatives share a constructor index. -/
def CtorsNodup (alts : List (Alt .impure)) : Prop := (alts.filterMap Alt.ctorIdx?).Nodup

theorem CtorsNodup.sublist {as bs : List (Alt .impure)} (h : as.Sublist bs) (hbs : CtorsNodup bs)
    : CtorsNodup as :=
  List.Nodup.sublist (h.filterMap _) hbs

theorem CtorsNodup.filter {alts : List (Alt .impure)} (p : Alt .impure → Bool) (h : CtorsNodup alts)
    : CtorsNodup (alts.filter p) :=
  h.sublist (List.filter_sublist)

theorem CtorsNodup.eq_of_mem
    {alts : List (Alt .impure)} (hnd : CtorsNodup alts)
    {info₁ info₂ : CtorInfo} {k₁ k₂ : Code .impure} (h₁ : Alt.ctorAlt info₁ k₁ ∈ alts)
    (h₂ : Alt.ctorAlt info₂ k₂ ∈ alts) (h : info₁.cidx = info₂.cidx)
    : info₁ = info₂ ∧ k₁ = k₂ := by
  induction alts with
  | nil => simp at h₁
  | cons a alts ih =>
    have hnd' : CtorsNodup alts := hnd.sublist (List.sublist_cons_self _ _)
    cases a with
    | ctorAlt info k =>
      simp only [CtorsNodup, List.filterMap_cons, Alt.ctorIdx?, List.nodup_cons, List.mem_filterMap]
        at hnd
      have hn : ∀ info' k', Alt.ctorAlt info' k' ∈ alts → info'.cidx ≠ info.cidx :=
        fun info' k' hm he => hnd.1 ⟨_, hm, by simp [he]⟩
      simp only [List.mem_cons, Alt.ctorAlt.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact ⟨rfl, rfl⟩
      · exact absurd h.symm (hn _ _ h₂)
      · exact absurd h (hn _ _ h₁)
      · exact ih hnd' h₁ h₂
    | default k =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h₁ h₂
      exact ih hnd' h₁ h₂
    | alt _ _ _ h => nomatch h

def DefaultsAtMostOne (alts : List (Alt .impure)) : Prop :=
  (alts.filter (· matches .default _)).length ≤ 1

theorem Head.casesWF_cases (tn : Name) (rt : Expr) (d : FVarId) (alts : List (Alt .impure))
    : Head.CasesWF (.cases tn rt d (alts.map Alt.info?))
      ↔ CtorsNodup alts ∧ DefaultsAtMostOne alts := by
  have h₁ : (fun o : Option CtorInfo => o.map (·.cidx)) ∘ Alt.info? = Alt.ctorIdx? := by
    funext a; cases a <;> rfl
  have h₂ : (fun o : Option CtorInfo => o.isNone) ∘ Alt.info? = (· matches .default _) := by
    funext a
    cases a with
    | alt _ _ _ h => nomatch h
    | _ => rfl
  simp only [Head.CasesWF, CtorsNodup, DefaultsAtMostOne, List.filterMap_map, List.filter_map,
    List.length_map, h₁, h₂]
  exact Iff.rfl

/-- Every `cases` in `c` has pairwise distinct constructor indices and at most one default. -/
abbrev Code.CasesWF : Code .impure → Prop := Code.AllH Head.CasesWF

abbrev Alts.CasesWF : List (Alt .impure) → Prop := Alts.AllH Head.CasesWF

/-! ## Free and bound variables -/

/--
The binders of `c` are pairwise distinct and distinct from the free (value and join point)
variables of `c`, so no binder captures a variable. Every subterm of the body of a well-formed
declaration is hygienic.
-/
def Code.Hygienic (c : Code .impure) : Prop :=
  (Code.binders c).Nodup ∧ ∀ x, Code.fv c x ∨ Code.jfv c x → x ∉ Code.binders c

mutual

/-- The `let` declarations of `c`, including those in join point bodies. -/
def Code.letDecls : Code .impure → List (LetDecl .impure)
  | .let decl k => decl :: Code.letDecls k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.letDecls k
  | .jp ⟨_, _, _, _, b⟩ k => Code.letDecls b ++ Code.letDecls k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.letDecls alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.letDecls : List (Alt .impure) → List (LetDecl .impure)
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.letDecls k ++ Alts.letDecls alts

end

mutual

/--
Every binder of `c` is only used as the kind of variable it binds: a `let` variable or join point
parameter is not jumped to in its scope, a join point is not read as a value in its scope, and the
body of a join point does not jump to the join point itself (`Code.jfv` treats such a jump as a jump
to an enclosing join point of the same name, whereas `Impure.Code.Wp` binds the join point in its own
body). Hygienic code satisfies this; it is what renaming code that may bind a variable several times
relies on.
-/
def Code.KindsSep : Code .impure → Prop
  | .let decl k => ¬ Code.jfv k decl.fvarId ∧ Code.KindsSep k
  | .letValues ps _ _ k _ =>
    (∀ y, Code.jfv k y → y ∉ ps.toList.map (·.fvarId)) ∧ Code.KindsSep k
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _ =>
    Code.KindsSep k
  | .jp ⟨j, _, ps, _, body⟩ k =>
    (∀ y, Code.jfv body y → y ≠ j ∧ y ∉ ps.toList.map (·.fvarId)) ∧ ¬ Code.fv k j
      ∧ Code.KindsSep body ∧ Code.KindsSep k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.KindsSep alts
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.KindsSep : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.KindsSep k ∧ Alts.KindsSep alts

end

/--
The type annotations of an instruction that `Code.collectUsed` inspects have no free variables.
-/
def Head.TypesClosed : Head → Prop
  | .let decl => decl.type.hasFVar = false
  | .letValues ps _ _ => ∀ p ∈ ps.toList, p.type.hasFVar = false
  | .jp _ _ ps t => t.hasFVar = false ∧ ∀ p ∈ ps.toList, p.type.hasFVar = false
  | .cases _ rt _ _ => rt.hasFVar = false
  | .unreach t => t.hasFVar = false
  | _ => True

/--
The type annotations of `c` that `Code.collectUsed` inspects have no free variables. Impure types
are closed (`ImpureType`). `collectUsed` relies on this: on a type with free variables that contains
a projection or a `let` it returns the empty set, dropping the variables collected so far.
-/
abbrev Code.TypesClosed : Code .impure → Prop := Code.AllH Head.TypesClosed

abbrev Alts.TypesClosed : List (Alt .impure) → Prop := Alts.AllH Head.TypesClosed

/-! ## Declarations -/

abbrev Decl.TypesClosed : Decl .impure → Prop := Decl.AllH Head.TypesClosed

/-- The types of the local context, including the parameters of its join points, are closed. -/
def LCtx.TypesClosed (lctx : LCtx) : Prop :=
  (∀ (x : FVarId) (d : LetDecl .impure),
      (lctx.letDecls .impure)[x]? = some d → d.type.hasFVar = false)
    ∧ (∀ (x : FVarId) (p : Param .impure),
      (lctx.params .impure)[x]? = some p → p.type.hasFVar = false)
    ∧ (∀ (x : FVarId) (d : FunDecl .impure),
      (lctx.funDecls .impure)[x]? = some d → ∀ p ∈ d.params.toList, p.type.hasFVar = false)

def Decl.KindsSep (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.KindsSep c
  | .extern .. => True

/-! ## Compiler state invariants -/

/-! Preconditions of passes on the pipeline phase of their input and on the state of `CompilerM`. -/

abbrev Alts.NoRC : List (Alt .impure) → Prop := Alts.AllH Head.NoRC

abbrev Alts.LetValuesNoMemory : List (Alt .impure) → Prop := Alts.AllH Head.LetValuesNoMemory

mutual

/-- `c` contains a jump to `j`, possibly in the body of a join point that it declares. -/
def Code.JumpsTo : Code .impure → FVarId → Prop
  | .let _ k, j
  | .oset _ _ _ k _, j
  | .uset _ _ _ k _, j
  | .sset _ _ _ _ _ k _, j
  | .setTag _ _ k _, j
  | .inc _ _ _ _ k _, j
  | .dec _ _ _ _ _ k _, j
  | .del _ k _, j
  | .letValues _ _ _ k _, j =>
    Code.JumpsTo k j
  | .jp ⟨_, _, _, _, b⟩ k, j =>
    Code.JumpsTo b j ∨ Code.JumpsTo k j
  | .cases ⟨_, _, _, ⟨alts⟩⟩, j =>
    Alts.JumpsTo alts j
  | .jmp j' _, j =>
    j = j'
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    False

def Alts.JumpsTo : List (Alt .impure) → FVarId → Prop
  | [], _ => False
  | .ctorAlt _ k _ :: alts, j
  | .default k :: alts, j
  | .alt _ _ k _ :: alts, j =>
    Code.JumpsTo k j ∨ Alts.JumpsTo alts j

end

/--
Every jump of the body of `decl` targets a join point of `lctx`. Passes look up the join points
that code jumps to in the local context.
-/
def JmpsInLCtx (lctx : LCtx) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => ∀ j, Code.JumpsTo c j → j ∈ lctx.funDecls .impure
  | .extern .. => True

/-! ### `explicitBoxing` -/

/-- The type of an `sset` instruction is closed. -/
def Head.SsetTypesClosed : Head → Prop
  | .sset _ _ _ _ ty => ty.hasFVar = false
  | _ => True

/-- The types of the `sset` instructions of `c` are closed. -/
abbrev Code.SsetTypesClosed : Code .impure → Prop := Code.AllH Head.SsetTypesClosed

/--
The types of `decl` that `Decl.TypesClosed` does not cover are closed: the result type, the
parameter types, and the types of `sset` instructions.
-/
def Decl.ExtraTypesClosed (decl : Decl .impure) : Prop :=
  decl.type.hasFVar = false ∧ (∀ p ∈ decl.params.toList, p.type.hasFVar = false)
    ∧ ∀ c, decl.value = .code c → Code.SsetTypesClosed c

/-- The result and parameter types of the signatures in the impure declaration store are closed. -/
def SigsTypesClosed (sigs : Std.HashMap Name (Signature .impure)) : Prop :=
  ∀ (n : Name) (sig : Signature .impure),
    sigs[n]? = some sig → sig.type.hasFVar = false ∧ ∀ p ∈ sig.params.toList, p.type.hasFVar = false

/-! ### `expandResetReuse` -/

mutual

/-- Every `reuse` of the token `t` in `c` fills `n` object fields. -/
def Code.ReusesSized (t : FVarId) (n : Nat) : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reuse y info _ as _ => y = t → as.size = n ∧ info.size = n
        | _ => True)
      ∧ Code.ReusesSized t n k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ReusesSized t n b ∧ Code.ReusesSized t n k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReusesSized t n alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReusesSized t n k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReusesSized (t : FVarId) (n : Nat) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReusesSized t n k ∧ Alts.ReusesSized t n alts

end

mutual

/--
For every `let t := reset n x` in `c`, every `reuse t info _ as` has `as.size = n` and
`info.size = n`. `expandResetReuse` fills the fields of the reused object on the hot path only up
to `as.size` and releases those of the reset object up to `n`.
-/
def Code.ResetsSized : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reset n _ _ => Code.ReusesSized decl.fvarId n k
        | _ => True)
      ∧ Code.ResetsSized k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ResetsSized b ∧ Code.ResetsSized k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ResetsSized alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ResetsSized k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ResetsSized : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ResetsSized k ∧ Alts.ResetsSized alts

end

def Decl.ResetsSized (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ResetsSized c
  | .extern .. => True

mutual

/-- The variables bound by `reuse` in `c`. -/
def Code.reuseVars : Code .impure → List FVarId
  | .let decl k =>
    (match decl.value with
        | .reuse .. => [decl.fvarId]
        | _ => [])
      ++ Code.reuseVars k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.reuseVars b ++ Code.reuseVars k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.reuseVars alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.reuseVars k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.reuseVars : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.reuseVars k ++ Alts.reuseVars alts

end

open ImpureType in
mutual

/-- The variables bound by `reuse` in `c` whose type is not `object`. -/
def Code.reuseVarsNonObj : Code .impure → List FVarId
  | .let decl k =>
    (match decl.value with
        | .reuse .. => if decl.type.isDefiniteRef then [] else [decl.fvarId]
        | _ => [])
      ++ Code.reuseVarsNonObj k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.reuseVarsNonObj b ++ Code.reuseVarsNonObj k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.reuseVarsNonObj alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.reuseVarsNonObj k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => []

def Alts.reuseVarsNonObj : List (Alt .impure) → List FVarId
  | [] => []
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.reuseVarsNonObj k ++ Alts.reuseVarsNonObj alts

end

mutual

/--
No `dec` with a constructor annotation in `c` targets a variable of `rs`, and no `inc` or `dec` with
`check = false` targets a variable of `rs` that is in `ns`. A `cases` on a variable removes it from
`rs` in its constructor alternatives.
-/
def Code.NoReuseAnnot (rs ns : List FVarId) : Code .impure → Prop
  | .let _ k => Code.NoReuseAnnot rs ns k
  | .jp ⟨_, _, _, _, b⟩ k => Code.NoReuseAnnot rs ns b ∧ Code.NoReuseAnnot rs ns k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ => Alts.NoReuseAnnot rs ns d alts
  | .dec y _ check _ objs? k _ =>
    (objs?.isSome → y ∉ rs) ∧ (check = false → y ∈ rs → y ∉ ns) ∧ Code.NoReuseAnnot rs ns k
  | .inc y _ check _ k _ =>
    (check = false → y ∈ rs → y ∉ ns) ∧ Code.NoReuseAnnot rs ns k
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.NoReuseAnnot rs ns k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.NoReuseAnnot (rs ns : List FVarId) (d : FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts =>
    Code.NoReuseAnnot (rs.filter (· ≠ d)) ns k ∧ Alts.NoReuseAnnot rs ns d alts
  | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.NoReuseAnnot rs ns k ∧ Alts.NoReuseAnnot rs ns d alts

end

/--
No `dec` with a constructor annotation targets a variable bound by `reuse`, and no `inc` or `dec`
with `check = false` targets a variable bound by `reuse` whose type is not `object`, except in the
constructor alternatives of a `cases` on the variable. After `expandResetReuse` the result of a
reuse is a join point parameter whose shape the typing knows only from such a `cases`.
-/
def Decl.ReuseUnannotated (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.NoReuseAnnot (Code.reuseVars c) (Code.reuseVarsNonObj c) c
  | .extern .. => True

/-- A `reuse` binds a variable of type `object`. -/
def Head.ReusesObject : Head → Prop
  | .let decl => ∀ w info u as h, decl.value = .reuse w info u as h → decl.type = ImpureType.object
  | _ => True

/-- Every `reuse` in `c` binds a variable of type `object`. -/
abbrev Code.ReusesObject : Code .impure → Prop := Code.AllH Head.ReusesObject

abbrev Alts.ReusesObject : List (Alt .impure) → Prop := Alts.AllH Head.ReusesObject

abbrev Decl.ReusesObject : Decl .impure → Prop := Decl.AllH Head.ReusesObject

/-- `v` is a `reset`. -/
def LetValue.isReset : LetValue .impure → Bool
  | .reset .. => true
  | _ => false

open ImpureType in
/--
The sets on `r` that follow in `c`, possibly after `reset`s, as in `Code.setsAfter`.
`insertResetReuse` may place a `reset` of a variable right after a set that stores it.
-/
def Code.setsAfterR (r : FVarId) : Code .impure → List Nat × List (Nat × Nat)
  | .let decl k => if LetValue.isReset decl.value then Code.setsAfterR r k else ([], [])
  | .oset x i _ k _ | .uset x i _ k _ =>
    if x = r then ((Code.setsAfterR r k).1.cons i, (Code.setsAfterR r k).2) else ([], [])
  | .sset x _ off _ ty k _ =>
    if x = r then (
      (Code.setsAfterR r k).1,
      (Code.setsAfterR r k).2.cons (off, (ScalarTy.ofExpr? ty).elim 0 (·.bytes))
    )
    else
      ([], [])
  | _ => ([], [])

/-- `ObjSetsCover` with the sets of `Code.setsAfterR`. -/
def ObjSetsCoverR (r : FVarId) (info : CtorInfo) (k : Code .impure) : Prop :=
  (Code.setsAfterR r k).1.Nodup ∧ (∀ s < info.usize, info.size + s ∈ (Code.setsAfterR r k).1) ∧
  (Code.setsAfterR r k).2.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1) ∧
  ∀ b < info.ssize, ∃ o ∈ (Code.setsAfterR r k).2, o.1 ≤ b ∧ b < o.1 + o.2

mutual

/--
Every `ctor` in `c` is followed by sets that cover its fields (`ObjSetsCoverR`). Unlike
`Code.CtorsCovered`, `reset`s may come between the sets.
-/
def Code.CtorsCoveredR : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
      | .ctor info _ _ => ObjSetsCoverR decl.fvarId info k
      | _ => True) ∧ Code.CtorsCoveredR k
  | .letValues _ _ _ k _ => Code.CtorsCoveredR k
  | .jp ⟨_, _, _, _, b⟩ k => Code.CtorsCoveredR b ∧ Code.CtorsCoveredR k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.CtorsCoveredR alts
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => Code.CtorsCoveredR k
  | .jmp .. | .return .. | .unreach .. | .fun .. | .returnValues .. => True

def Alts.CtorsCoveredR : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.CtorsCoveredR k ∧ Alts.CtorsCoveredR alts

end

def Decl.CtorsCoveredR (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.CtorsCoveredR c
  | .extern .. => True

mutual

/-- Every `reuse` in `c` is followed by sets that cover its fields (`ObjSetsCoverR`). -/
def Code.ReuseCovered : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
        | .reuse _ info _ _ _ => ObjSetsCoverR decl.fvarId info k
        | _ => True)
      ∧ Code.ReuseCovered k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.ReuseCovered b ∧ Code.ReuseCovered k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ =>
    Alts.ReuseCovered alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ReuseCovered k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ReuseCovered : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ReuseCovered k ∧ Alts.ReuseCovered alts

end

def Decl.ReuseCovered (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.ReuseCovered c
  | .extern .. => True

/-- `v` allocates an object, whose fields the sets after it initialize. -/
def LetValue.isAlloc : LetValue .impure → Bool
  | .ctor .. | .reuse .. => true
  | _ => false

/--
The object whose sets may follow `let x := v`, where `o` is the one whose sets may precede it: `x`
if `v` allocates it, `o` if `v` resets another variable, and none otherwise.
-/
def LetValue.setsTarget (o : Option FVarId) (x : FVarId) : LetValue .impure → Option FVarId
  | .ctor .. | .reuse .. => some x
  | .reset _ y _ => if o = some y then none else o
  | _ => none

mutual

/--
Every `oset`, `sset` and `uset` of `c` directly follows the allocation of its target, possibly after
other sets of it and `reset`s of other variables, where `o` is the object allocated right before
`c`, if any. So the sets after an allocation are all sets of it, up to the next instruction of
another kind.
-/
def Code.SetsFollow (o : Option FVarId) : Code .impure → Prop
  | .let decl k => Code.SetsFollow (LetValue.setsTarget o decl.fvarId decl.value) k
  | .oset x _ _ k _ | .uset x _ _ k _ | .sset x _ _ _ _ k _ => o = some x ∧ Code.SetsFollow o k
  | .jp ⟨_, _, _, _, b⟩ k => Code.SetsFollow none b ∧ Code.SetsFollow none k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.SetsFollow alts
  | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .letValues _ _ _ k _ => Code.SetsFollow none k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.SetsFollow : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.SetsFollow none k ∧ Alts.SetsFollow alts

end

def Decl.SetsFollow (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.SetsFollow none c
  | .extern .. => True

/--
The variable whose `usize` slots or scalar bytes `v` reads (`uproj`, `sproj`) or that `v` resets.
-/
def LetValue.fieldsOf? : LetValue .impure → Option FVarId
  | .uproj _ x _ | .sproj _ _ x _ | .reset _ x _ => some x
  | _ => none

mutual

/--
No `uset x` or `sset x` in `c` targets a variable of `ps` or a variable with a `uproj`, `sproj` or
`reset` of it in scope.
-/
def Code.SetsUnprojected (ps : List FVarId) : Code .impure → Prop
  | .let decl k => Code.SetsUnprojected ((LetValue.fieldsOf? decl.value).toList ++ ps) k
  | .jp ⟨_, _, _, _, b⟩ k => Code.SetsUnprojected ps b ∧ Code.SetsUnprojected ps k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.SetsUnprojected ps alts
  | .uset x _ _ k _ | .sset x _ _ _ _ k _ => x ∉ ps ∧ Code.SetsUnprojected ps k
  | .oset _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.SetsUnprojected ps k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.SetsUnprojected (ps : List FVarId) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.SetsUnprojected ps k ∧ Alts.SetsUnprojected ps alts

end

/--
No `uset x` or `sset x` while a `uproj`, `sproj` or `reset` of `x` is in scope. `expandResetReuse`
drops `uset r[i] := y` and `sset r[i, o] := y` after a reuse of `reset x` when `y` is the same field
of `x`, which needs that field of `x` to be unchanged since the projection and the reset.
-/
def Decl.SetsUnprojected (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.SetsUnprojected [] c
  | .extern .. => True

/-! ## Opaque primitives -/

/--
Properties of `==` on `Expr`, which is the opaque `Expr.eqv` (implemented in C++ by
`lean_expr_eqv`, deciding alpha equivalence of expressions). `Code.alphaEqv` compares types with it,
so reasoning about alpha equivalence needs these facts, which hold for the implementation.
-/
structure ExprEqvSpec : Prop where
  refl : ∀ e : Expr, (e == e) = true
  scalarTy : ∀ e₁ e₂ : Expr, (e₁ == e₂) = true → ScalarTy.ofExpr? e₁ = ScalarTy.ofExpr? e₂

theorem exprEqvSpec : ExprEqvSpec where
  refl := exprBEq_refl
  scalarTy e₁ e₂ h := by
    cases h₁ : ScalarTy.ofExpr? e₁ with
    | some t =>
      obtain ⟨n, rfl⟩ := ScalarTy.ofExpr?_eq_some h₁
      rw [exprBEq_const _ _ _ h, h₁]
    | none =>
      cases h₂ : ScalarTy.ofExpr? e₂ with
      | none => rfl
      | some t =>
        obtain ⟨n, rfl⟩ := ScalarTy.ofExpr?_eq_some h₂
        rw [exprBEq_symm] at h
        rw [exprBEq_const _ _ _ h] at h₁
        rw [h₁] at h₂
        cases h₂

end Lean.Compiler.LCNF.Sem
