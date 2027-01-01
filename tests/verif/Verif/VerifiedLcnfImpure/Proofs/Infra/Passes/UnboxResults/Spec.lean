module

public import Verif.VerifiedLcnfImpure.Passes.UnboxResults
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTypedInput
public import Lean.Compiler.LCNF.Types
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic

/-!
Pure specifications and relational characterization (`Code.UR`) of the `unboxResults` pass.

`Code.UR rls result? calls res σ g g' c c'` relates an input code `c` (from `toImpure`, satisfying
`Code.PreUnbox`) to the transformed code `c'` after both `UnboxResults.transform.go` and
`replaceFVars`, threading the active unboxed-call map `res`, the projection substitution `σ`, and
the name generator from `g` to `g'`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.UnboxResultsSpec

open Sem InternalizeSpec ImpureType

/-! ## Pure variable substitution on impure code -/

/-- Apply a variable substitution `σ` to an impure argument. -/
def substArg (σ : FVarId → FVarId) : Arg .impure → Arg .impure
  | .fvar x => .fvar (σ x)
  | .erased => .erased
  | .type _ h => nomatch h

@[simp]
theorem substArg_id (a : Arg .impure) : substArg id a = a := by
  cases a with
  | fvar _ | erased => rfl
  | type _ h => nomatch h

@[simp]
theorem substArg_fvar (σ : FVarId → FVarId) (x : FVarId) : substArg σ (.fvar x) = .fvar (σ x) := rfl

@[simp]
theorem substArg_erased (σ : FVarId → FVarId) : substArg σ .erased = .erased := rfl

theorem substArg_congr {σ₁ σ₂ : FVarId → FVarId} {a : Arg .impure}
    (h : ∀ x, a = .fvar x → σ₁ x = σ₂ x) : substArg σ₁ a = substArg σ₂ a := by
  cases a with
  | fvar x => simp [h x rfl]
  | erased => rfl
  | type _ hh => nomatch hh

@[simp]
theorem map_substArg_id (args : Array (Arg .impure)) : args.map (substArg id) = args := by
  apply Array.ext
  · simp
  · intro i h₁ h₂; simp

theorem map_substArg_congr {σ₁ σ₂ : FVarId → FVarId} {args : Array (Arg .impure)}
    (h : ∀ x, .fvar x ∈ args → σ₁ x = σ₂ x)
    : args.map (substArg σ₁) = args.map (substArg σ₂) := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [Array.getElem_map]
    exact substArg_congr fun x hx => h x (hx ▸ Array.getElem_mem (by simpa using h₁))

theorem mem_map_substArg_iff {σ : FVarId → FVarId} {args : Array (Arg .impure)} {y : FVarId}
    : .fvar y ∈ args.map (substArg σ) ↔ ∃ x, .fvar x ∈ args ∧ σ x = y := by
  simp only [Array.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a with
    | fvar x => exact ⟨x, ha, by simpa using he⟩
    | erased => simp at he
    | type _ h => nomatch h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨.fvar x, hx, rfl⟩

/-- Apply a variable substitution `σ` to an impure `LetValue`. -/
def substLetValue (σ : FVarId → FVarId) : LetValue .impure → LetValue .impure
  | .lit l => .lit l
  | .erased => .erased
  | .oproj i x h => .oproj i (σ x) h
  | .uproj i x h => .uproj i (σ x) h
  | .sproj n off x h => .sproj n off (σ x) h
  | .ctor info args h => .ctor info (args.map (substArg σ)) h
  | .fap f args h => .fap f (args.map (substArg σ)) h
  | .pap f args h => .pap f (args.map (substArg σ)) h
  | .fvar f args => .fvar (σ f) (args.map (substArg σ))
  | .reset n x h => .reset n (σ x) h
  | .reuse x info u args h => .reuse (σ x) info u (args.map (substArg σ)) h
  | .box ty x h => .box ty (σ x) h
  | .unbox x h => .unbox (σ x) h
  | .isShared x h => .isShared (σ x) h
  | .proj _ _ _ h | .const _ _ _ h => nomatch h

@[simp]
theorem substLetValue_id (v : LetValue .impure) : substLetValue id v = v := by
  cases v with
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh
  | _ => simp [substLetValue]

theorem substLetValue_congr {σ₁ σ₂ : FVarId → FVarId} {v : LetValue .impure}
    (h : ∀ x, LetValue.fv v x → σ₁ x = σ₂ x)
    : substLetValue σ₁ v = substLetValue σ₂ v := by
  cases v with
  | lit _ | erased => rfl
  | oproj _ x _ | uproj _ x _ | sproj _ _ x _ | reset _ x _ | box _ x _ | unbox x _ | isShared x _ =>
    simp only [substLetValue, h x rfl]
  | ctor _ args _ | fap _ args _ | pap _ args _ =>
    simp only [substLetValue]
    congr 1
    exact map_substArg_congr fun x hx => h x hx
  | fvar f args =>
    simp only [substLetValue, h f (.inl rfl)]
    congr 1
    exact map_substArg_congr fun x hx => h x (.inr hx)
  | reuse x _ _ args _ =>
    simp only [substLetValue, h x (.inl rfl)]
    congr 1
    exact map_substArg_congr fun x hx => h x (.inr hx)
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh

theorem fv_substLetValue_iff {σ : FVarId → FVarId} {v : LetValue .impure} {y : FVarId}
    : LetValue.fv (substLetValue σ v) y ↔ ∃ x, LetValue.fv v x ∧ σ x = y := by
  cases v with
  | lit _ | erased => simp [substLetValue, LetValue.fv]
  | oproj _ x _ | uproj _ x _ | sproj _ _ x _ | reset _ x _ | box _ x _ | unbox x _ | isShared x _ =>
    simp [substLetValue, LetValue.fv, eq_comm]
  | ctor _ args _ | fap _ args _ | pap _ args _ =>
    simp [substLetValue, LetValue.fv, mem_map_substArg_iff]
  | fvar f args | reuse f _ _ args _ =>
    simp only [substLetValue, LetValue.fv, mem_map_substArg_iff]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨f, .inl rfl, rfl⟩
      · exact ⟨x, .inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨x, hx, rfl⟩
  | proj _ _ _ hh | const _ _ _ hh => nomatch hh

mutual

/-- Apply a variable substitution `σ` to all variable uses in impure code, keeping binders and types. -/
def substCode (σ : FVarId → FVarId) : Code .impure → Code .impure
  | .let decl k => .let { decl with value := substLetValue σ decl.value } (substCode σ k)
  | .letValues ps f args k h => .letValues ps f (args.map (substArg σ)) (substCode σ k) h
  | .returnValues args h => .returnValues (args.map (substArg σ)) h
  | .jp ⟨j, bn, ps, ty, b⟩ k => .jp ⟨j, bn, ps, ty, substCode σ b⟩ (substCode σ k)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩ => .cases ⟨tn, rt, σ d, ⟨substAlts σ alts⟩⟩
  | .jmp j args => .jmp (σ j) (args.map (substArg σ))
  | .return x => .return (σ x)
  | .unreach ty => .unreach ty
  | .uset x i y k h => .uset (σ x) i (σ y) (substCode σ k) h
  | .sset x i o y ty k h => .sset (σ x) i o (σ y) ty (substCode σ k) h
  | .oset x i y k h => .oset (σ x) i (substArg σ y) (substCode σ k) h
  | .setTag x i k h => .setTag (σ x) i (substCode σ k) h
  | .inc x n c p k h => .inc (σ x) n c p (substCode σ k) h
  | .dec x n c p o k h => .dec (σ x) n c p o (substCode σ k) h
  | .del x k h => .del (σ x) (substCode σ k) h
  | .fun _ _ h => nomatch h

def substAlts (σ : FVarId → FVarId) : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | .ctorAlt info k h :: alts => .ctorAlt info (substCode σ k) h :: substAlts σ alts
  | .default k :: alts => .default (substCode σ k) :: substAlts σ alts
  | .alt _ _ _ h :: _ => nomatch h

end

mutual

@[simp]
theorem substCode_id : ∀ c : Code .impure, substCode id c = c
  | .let _ k => by simp [substCode, substCode_id k]
  | .letValues _ _ _ k _ => by simp [substCode, substCode_id k]
  | .returnValues _ _ => by simp [substCode]
  | .jp ⟨_, _, _, _, b⟩ k => by simp [substCode, substCode_id b, substCode_id k]
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => by simp [substCode, substAlts_id alts]
  | .jmp _ _ => by simp [substCode]
  | .return _ => rfl
  | .unreach _ => rfl
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => by simp [substCode, substCode_id k]
  | .fun _ _ h => nomatch h

@[simp]
theorem substAlts_id : ∀ alts : List (Alt .impure), substAlts id alts = alts
  | [] => rfl
  | .ctorAlt _ k _ :: alts => by simp [substAlts, substCode_id k, substAlts_id alts]
  | .default k :: alts => by simp [substAlts, substCode_id k, substAlts_id alts]
  | .alt _ _ _ h :: _ => nomatch h

end

/-- Map an `FVarSubst .impure` (whose entries are `.fvar _`) to a total `FVarId → FVarId`. -/
def substVar (s : FVarSubst .impure) (x : FVarId) : FVarId :=
  match s[x]? with
  | some (.fvar y) => y
  | _ => x

/-- Every entry in `s` is an `Arg.fvar _`. -/
def SubstIsFVar (s : FVarSubst .impure) : Prop :=
  ∀ (x : FVarId) (a : Arg .impure), s[x]? = some a → ∃ y, a = .fvar y

theorem substVar_empty : substVar ({} : FVarSubst .impure) = id := by
  funext x
  simp [substVar]

/-! ## Pre-unbox code shape -/

def LetValue.PreUnbox : LetValue .impure → Prop
  | .lit _ | .erased | .ctor .. | .oproj .. | .uproj .. | .sproj .. | .fap .. | .pap .. | .fvar .. => True
  | _ => False

mutual

/--
Code in the fragment produced by `toImpure`: no `letValues`, `returnValues`, `oset`, `setTag`,
`inc`, `dec`, `del`, `fun`, and no `reset`, `reuse`, `box`, `unbox`, `isShared` let values.
-/
def Code.PreUnbox : Code .impure → Prop
  | .let decl k => LetValue.PreUnbox decl.value ∧ Code.PreUnbox k
  | .jp ⟨_, _, _, _, b⟩ k => Code.PreUnbox b ∧ Code.PreUnbox k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.PreUnbox alts
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => Code.PreUnbox k
  | .jmp .. | .return .. | .unreach .. => True
  | _ => False

def Alts.PreUnbox : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts => Code.PreUnbox k ∧ Alts.PreUnbox alts
  | .alt _ _ _ h :: _ => nomatch h

end

theorem letValue_preUnbox_of_impureTyped {S : Sigs} {K : TCtx} {v : LetValue .impure} {ty : Expr}
    (h : LetValue.ImpureTyped S K v ty) : LetValue.PreUnbox v := by
  cases h <;> trivial

mutual

theorem code_preUnbox_of_impureTyped {S : Sigs} {retTy : Expr}
    : ∀ {JK : JCtx} {K : TCtx} {E : FVarId → Prop} {c : Code .impure},
      Code.ImpureTyped S retTy JK K E c → Code.PreUnbox c
  | _, _, _, .let _ _, .let _ _ h3 h4 => ⟨letValue_preUnbox_of_impureTyped h3, code_preUnbox_of_impureTyped h4⟩
  | _, _, _, .jp ⟨_, _, _, _, _⟩ _, .jp _ _ _ _ h5 h6 => ⟨code_preUnbox_of_impureTyped h5, code_preUnbox_of_impureTyped h6⟩
  | _, _, _, .cases ⟨_, _, _, ⟨_⟩⟩, .cases _ _ _ _ _ _ h7 => alts_preUnbox_of_impureTyped h7
  | _, _, _, .sset _ _ _ _ _ k _, .sset _ _ _ _ _ _ _ _ h9 => code_preUnbox_of_impureTyped (c := k) h9
  | _, _, _, .uset _ _ _ k _, .uset _ _ _ _ _ _ h7 => code_preUnbox_of_impureTyped (c := k) h7
  | _, _, _, .jmp .., .jmp .. | _, _, _, .return .., .return .. | _, _, _, .unreach .., .unreach .. => trivial

theorem alts_preUnbox_of_impureTyped {S : Sigs} {retTy : Expr}
    : ∀ {JK : JCtx} {K : TCtx} {tn : Name} {d : FVarId} {alts : List (Alt .impure)},
      Alts.ImpureTyped S retTy JK K tn d alts → Alts.PreUnbox alts
  | _, _, _, _, _, .empty => trivial
  | _, _, _, _, _, .ctorAlt _ h2 h3 _ => ⟨code_preUnbox_of_impureTyped h2, alts_preUnbox_of_impureTyped h3⟩
  | _, _, _, _, _, .default h1 h2 => ⟨code_preUnbox_of_impureTyped h1, alts_preUnbox_of_impureTyped h2⟩

end

/-! ## Candidate properties -/

mutual

/-- Every use of a variable in `calls` inside `c` is an eligible `oproj`, `cases`, or `return`. -/
def Code.CallsUseOk (result? : Option ResultLayout) (calls : UnboxResults.Candidates)
    : Code .impure → Prop
  | .let decl k =>
    (match decl.value with
      | .oproj i x _ => ∀ rl, calls[x]? = some rl → i < rl.numObjs
      | v => ∀ x, LetValue.fv v x → calls[x]? = none)
    ∧ Code.CallsUseOk result? calls k
  | .cases ⟨_, _, d, ⟨alts⟩⟩ =>
    (∀ rl, calls[d]? = some rl →
      ∀ info k h, Alt.ctorAlt info k h ∈ alts → rl.ctors[info.cidx]? = some info.name)
    ∧ Alts.CallsUseOk result? calls alts
  | .return x => ∀ rl, calls[x]? = some rl → result? = some rl
  | .jmp _ args => ∀ x, .fvar x ∈ args → calls[x]? = none
  | .uset x _ y k _ | .sset x _ _ y _ k _ =>
    calls[x]? = none ∧ calls[y]? = none ∧ Code.CallsUseOk result? calls k
  | .jp ⟨_, _, _, _, b⟩ k =>
    Code.CallsUseOk result? calls b ∧ Code.CallsUseOk result? calls k
  | .unreach _ => True
  | _ => False

def Alts.CallsUseOk (result? : Option ResultLayout) (calls : UnboxResults.Candidates)
    : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts =>
    Code.CallsUseOk result? calls k ∧ Alts.CallsUseOk result? calls alts
  | .alt _ _ _ h :: _ => nomatch h

end

mutual

/-- `x` is bound by an eligible `.fap` let-declaration with layout `rl` in `c`. -/
def Code.HasFapBind (rls : Std.HashMap Name ResultLayout) (x : FVarId) (rl : ResultLayout)
    : Code .impure → Prop
  | .let decl k =>
    (decl.fvarId = x ∧ ∃ f args h,
      decl.value = .fap f args h ∧ args ≠ #[] ∧ decl.type.isObj = true ∧ rls[f]? = some rl)
    ∨ Code.HasFapBind rls x rl k
  | .jp ⟨_, _, _, _, b⟩ k => Code.HasFapBind rls x rl b ∨ Code.HasFapBind rls x rl k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.HasFapBind rls x rl alts
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => Code.HasFapBind rls x rl k
  | _ => False

def Alts.HasFapBind (rls : Std.HashMap Name ResultLayout) (x : FVarId) (rl : ResultLayout)
    : List (Alt .impure) → Prop
  | [] => False
  | .ctorAlt _ k _ :: alts | .default k :: alts =>
    Code.HasFapBind rls x rl k ∨ Alts.HasFapBind rls x rl alts
  | .alt _ _ _ h :: _ => nomatch h

end

mutual

theorem Code.HasFapBind.mem_binders {rls : Std.HashMap Name ResultLayout} {x : FVarId} {rl : ResultLayout}
    : ∀ {c : Code .impure}, Code.HasFapBind rls x rl c → x ∈ Code.binders c
  | .let _ _, .inl ⟨hx, _⟩ => hx ▸ List.mem_cons_self
  | .let _ _, .inr h => List.mem_cons_of_mem _ (Code.HasFapBind.mem_binders h)
  | .jp ⟨_, _, _, _, _⟩ _, .inl h =>
    List.mem_append_left _ (List.mem_append_right _ (Code.HasFapBind.mem_binders h))
  | .jp ⟨_, _, _, _, _⟩ _, .inr h =>
    List.mem_append_right _ (Code.HasFapBind.mem_binders h)
  | .cases ⟨_, _, _, ⟨_⟩⟩, h => Alts.HasFapBind.mem_binders h
  | .uset _ _ _ k _, h | .sset _ _ _ _ _ k _, h => Code.HasFapBind.mem_binders (c := k) h

theorem Alts.HasFapBind.mem_binders {rls : Std.HashMap Name ResultLayout} {x : FVarId} {rl : ResultLayout}
    : ∀ {alts : List (Alt .impure)}, Alts.HasFapBind rls x rl alts → x ∈ Alts.binders alts
  | .ctorAlt _ _ _ :: _, .inl h | .default _ :: _, .inl h =>
    List.mem_append_left _ (Code.HasFapBind.mem_binders h)
  | .ctorAlt _ _ _ :: _, .inr h | .default _ :: _, .inr h =>
    List.mem_append_right _ (Alts.HasFapBind.mem_binders h)
  | .alt _ _ _ hh :: _, _ => nomatch hh

end

/-- Postcondition of `UnboxResults.candidates`. -/
structure CandidatesOk
    (rls : Std.HashMap Name ResultLayout) (result? : Option ResultLayout)
    (calls : UnboxResults.Candidates) (c : Code .impure) : Prop where
  uses : Code.CallsUseOk result? calls c
  defs : ∀ x rl, calls[x]? = some rl → Code.HasFapBind rls x rl c

/-! ## The combined relational specification `Code.UR` -/

/-- Maps an unboxed call binder to its result layout and fresh output parameters. -/
abbrev ResMap := FVarId → Option (ResultLayout × Array (Param .impure))

/-- Rewrite constructor alternatives of an unboxed `cases` to have `size := 0`. -/
def zeroCtorSizes : List (Alt .impure) → List (Alt .impure)
  | [] => []
  | .ctorAlt info k h :: alts => .ctorAlt { info with size := 0 } k h :: zeroCtorSizes alts
  | .default k :: alts => .default k :: zeroCtorSizes alts
  | .alt _ _ _ h :: _ => nomatch h

mutual

/--
`Code.UR rls result? calls res σ g g' c c'` holds when `c'` is the result of running
`UnboxResults.transform` (both `go` and `replaceFVars`) on `c` with active unboxed results `res`,
active projection substitution `σ`, and name generator advancing from `g` to `g'`.
-/
inductive Code.UR
    (rls : Std.HashMap Name ResultLayout) (result? : Option ResultLayout)
    (calls : UnboxResults.Candidates)
    : ResMap → (FVarId → FVarId) → NameGenerator → NameGenerator → Code .impure → Code .impure → Prop where
  | ctorRet {res σ g g' decl i args k layout tag h}
    (hv : decl.value = .ctor i args h)
    (hres : result? = some layout)
    (hret : k = .return decl.fvarId)
    (hctor : layout.ctors[i.cidx]? = some i.name)
    (htag_ty : tag.type = ImpureType.uint8)
    (htag_val : tag.value = .lit (.uint8 i.cidx.toUInt8))
    (hfresh : Fresh g g' [tag.fvarId])
    (hno : ∀ x, .fvar x ∈ args → res x = none)
    : Code.UR rls result? calls res σ g g' (.let decl k)
        (.let tag (.returnValues ((args.map (substArg σ)).push (.fvar tag.fvarId))))
  | fapUnbox {res σ g g₁ g' decl f args k layout ps k' h}
    (hv : decl.value = .fap f args h)
    (hcall : calls[decl.fvarId]? = some layout)
    (hrl : rls[f]? = some layout)
    (hne : args ≠ #[])
    (hobj : decl.type.isObj = true)
    (hps_ty : ps.toList.map (·.type) = layout.types.toList)
    (hps_bor : ∀ p ∈ ps.toList, p.borrow = false)
    (hfresh : Fresh g g₁ (ps.toList.map (·.fvarId)))
    (hno : ∀ x, .fvar x ∈ args → res x = none)
    (hk : Code.UR rls result? calls
      (fun z => if z = decl.fvarId then some (layout, ps) else res z) σ g₁ g' k k')
    : Code.UR rls result? calls res σ g g' (.let decl k)
        (.letValues ps f (args.map (substArg σ)) k')
  | oprojDrop {res σ g g' decl i x k layout ps k' h}
    (hv : decl.value = .oproj i x h)
    (hres : res x = some (layout, ps))
    (hi : i < layout.numObjs)
    (hsize : ps.size = layout.numObjs + 1)
    (hk : Code.UR rls result? calls res
      (fun z => if z = decl.fvarId then ps[i]!.fvarId else σ z) g g' k k')
    : Code.UR rls result? calls res σ g g' (.let decl k) k'
  | letKeep {res σ g g' decl k k'}
    (hnot_call : calls[decl.fvarId]? = none)
    (hno : ∀ x, LetValue.fv decl.value x → res x = none)
    (hk : Code.UR rls result? calls res σ g g' k k')
    : Code.UR rls result? calls res σ g g' (.let decl k)
        (.let { decl with value := substLetValue σ decl.value } k')
  | retUnbox {res σ g x layout ps}
    (hres : res x = some (layout, ps))
    (hret : result? = some layout)
    : Code.UR rls result? calls res σ g g (.return x) (.returnValues (ps.map Param.toArg))
  | retKeep {res σ g x}
    (hno : res x = none)
    : Code.UR rls result? calls res σ g g (.return x) (.return (σ x))
  | casesUnbox {res σ g g' tn rt d alts alts' layout ps}
    (hres : res d = some (layout, ps))
    (hctors : ∀ info k h, Alt.ctorAlt info k h ∈ alts → layout.ctors[info.cidx]? = some info.name)
    (halts : Alts.UR rls result? calls res σ g g' alts alts')
    : Code.UR rls result? calls res σ g g' (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
        (.cases ⟨``UInt8, rt, ps.back!.fvarId, ⟨zeroCtorSizes alts'⟩⟩)
  | casesKeep {res σ g g' tn rt d alts alts'}
    (hno : res d = none)
    (halts : Alts.UR rls result? calls res σ g g' alts alts')
    : Code.UR rls result? calls res σ g g' (.cases ⟨tn, rt, d, ⟨alts⟩⟩)
        (.cases ⟨tn, rt, σ d, ⟨alts'⟩⟩)
  | jp {res σ g g₁ g' j bn ps ty b b' k k'}
    (hb : Code.UR rls result? calls res σ g g₁ b b')
    (hk : Code.UR rls result? calls res σ g₁ g' k k')
    : Code.UR rls result? calls res σ g g' (.jp ⟨j, bn, ps, ty, b⟩ k)
        (.jp ⟨j, bn, ps, ty, b'⟩ k')
  | uset {res σ g g' x i y k k' h}
    (hx : res x = none) (hy : res y = none)
    (hk : Code.UR rls result? calls res σ g g' k k')
    : Code.UR rls result? calls res σ g g' (.uset x i y k h) (.uset (σ x) i (σ y) k' h)
  | sset {res σ g g' x i o y ty k k' h}
    (hx : res x = none) (hy : res y = none)
    (hk : Code.UR rls result? calls res σ g g' k k')
    : Code.UR rls result? calls res σ g g' (.sset x i o y ty k h) (.sset (σ x) i o (σ y) ty k' h)
  | jmp {res σ g j args}
    (hno : ∀ x, .fvar x ∈ args → res x = none)
    : Code.UR rls result? calls res σ g g (.jmp j args) (.jmp j (args.map (substArg σ)))
  | unreach {res σ g ty}
    : Code.UR rls result? calls res σ g g (.unreach ty) (.unreach ty)

inductive Alts.UR
    (rls : Std.HashMap Name ResultLayout) (result? : Option ResultLayout)
    (calls : UnboxResults.Candidates)
    : ResMap → (FVarId → FVarId) → NameGenerator → NameGenerator
      → List (Alt .impure) → List (Alt .impure) → Prop where
  | nil {res σ g} : Alts.UR rls result? calls res σ g g [] []
  | ctor {res σ g g₁ g' info k k' h as as'}
    (hk : Code.UR rls result? calls res σ g g₁ k k')
    (has : Alts.UR rls result? calls res σ g₁ g' as as')
    : Alts.UR rls result? calls res σ g g' (.ctorAlt info k h :: as) (.ctorAlt info k' h :: as')
  | default {res σ g g₁ g' k k' as as'}
    (hk : Code.UR rls result? calls res σ g g₁ k k')
    (has : Alts.UR rls result? calls res σ g₁ g' as as')
    : Alts.UR rls result? calls res σ g g' (.default k :: as) (.default k' :: as')

end

theorem Code.UR.ngle
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {c c' : Code .impure}
    (h : Code.UR rls result? calls res σ g g' c c') : NGLe g g' := by
  induction h using Code.UR.rec (motive_2 := fun _ _ g g' _ _ _ => NGLe g g') with
  | ctorRet _ _ _ _ _ _ hf => exact hf.ngle
  | fapUnbox _ _ _ _ _ _ _ hf _ _ ih => exact hf.ngle.trans ih
  | jp _ _ ihb ihk => exact ihb.trans ihk
  | ctor _ _ ihk iha | default _ _ ihk iha => exact ihk.trans iha
  | retUnbox | retKeep | jmp | unreach | nil => exact NGLe.refl _
  | _ => assumption

theorem Alts.UR.ngle
    {rls : Std.HashMap Name ResultLayout} {result? : Option ResultLayout}
    {calls : UnboxResults.Candidates} {res : ResMap} {σ : FVarId → FVarId}
    {g g' : NameGenerator} {as as' : List (Alt .impure)}
    (h : Alts.UR rls result? calls res σ g g' as as') : NGLe g g' := by
  induction h using Alts.UR.rec (motive_1 := fun _ _ g g' _ _ _ => NGLe g g') with
  | ctorRet _ _ _ _ _ _ hf => exact hf.ngle
  | fapUnbox _ _ _ _ _ _ _ hf _ _ ih => exact hf.ngle.trans ih
  | jp _ _ ihb ihk => exact ihb.trans ihk
  | ctor _ _ ihk iha | default _ _ ihk iha => exact ihk.trans iha
  | retUnbox | retKeep | jmp | unreach | nil => exact NGLe.refl _
  | _ => assumption

mutual

theorem Code.UR.refl (rls : Std.HashMap Name ResultLayout) (g : NameGenerator)
    : ∀ {c : Code .impure}, Code.PreUnbox c → Code.UR rls none {} (fun _ => none) id g g c c
  | .let decl k, ⟨_, hk⟩ => by
    have := Code.UR.letKeep (rls := rls) (result? := none) (calls := {})
      (res := fun _ => none) (σ := id) (g := g) (g' := g) (decl := decl)
      (by simp) (fun _ _ => rfl) (Code.UR.refl rls g hk)
    simpa [substLetValue_id] using this
  | .jp ⟨j, bn, ps, ty, b⟩ k, ⟨hb, hk⟩ =>
    .jp (Code.UR.refl rls g hb) (Code.UR.refl rls g hk)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, halts =>
    .casesKeep rfl (Alts.UR.refl rls g halts)
  | .uset x i y k h, hk => .uset rfl rfl (Code.UR.refl rls g hk)
  | .sset x i o y ty k h, hk => .sset rfl rfl (Code.UR.refl rls g hk)
  | .jmp j args, _ => by
    have := Code.UR.jmp (rls := rls) (result? := none) (calls := {})
      (res := fun _ => none) (σ := id) (g := g) (j := j) (args := args) (fun _ _ => rfl)
    simpa [map_substArg_id] using this
  | .return x, _ => .retKeep rfl
  | .unreach ty, _ => .unreach

theorem Alts.UR.refl (rls : Std.HashMap Name ResultLayout) (g : NameGenerator)
    : ∀ {alts : List (Alt .impure)}, Alts.PreUnbox alts → Alts.UR rls none {} (fun _ => none) id g g alts alts
  | [], _ => .nil
  | .ctorAlt _ _ _ :: _, ⟨hk, ha⟩ => .ctor (Code.UR.refl rls g hk) (Alts.UR.refl rls g ha)
  | .default _ :: _, ⟨hk, ha⟩ => .default (Code.UR.refl rls g hk) (Alts.UR.refl rls g ha)
  | .alt _ _ _ h :: _, _ => nomatch h

end

/-- Declaration-level relation for `unboxResults`. -/
structure Decl.UR
    (rls : Std.HashMap Name ResultLayout) (g g' : NameGenerator)
    (d d' : Decl .impure) : Prop where
  sig : d'.toSignature = d.toSignature
  ngle : NGLe g g'
  code : ∀ c, d.value = .code c →
    ∃ c' calls g₁ g₂, d'.value = .code c' ∧ NGLe g g₁ ∧ NGLe g₂ g'
      ∧ (Code.UR rls rls[d.name]? calls (fun _ => none) id g₁ g₂ c c'
        ∨ Code.UR rls none {} (fun _ => none) id g₁ g₂ c c')
  extern : ∀ e, d.value = .extern e → d'.value = .extern e

theorem Decl.UR.mono_ng
    {rls : Std.HashMap Name ResultLayout} {g g' G G' : NameGenerator}
    {d d' : Decl .impure} (h : Decl.UR rls g g' d d')
    (h₁ : NGLe G g) (h₂ : NGLe g' G') : Decl.UR rls G G' d d' where
  sig := h.sig
  ngle := h₁.trans (h.ngle.trans h₂)
  code c hc := by
    obtain ⟨c', calls, g₁, g₂, hv, hle₁, hle₂, hur⟩ := h.code c hc
    exact ⟨c', calls, g₁, g₂, hv, h₁.trans hle₁, hle₂.trans h₂, hur⟩
  extern := h.extern

theorem Decl.UR.name_eq
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') : d'.name = d.name :=
  congrArg Signature.name h.sig

theorem Decl.UR.type_eq
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') : d'.type = d.type :=
  congrArg Signature.type h.sig

theorem Decl.UR.params_eq
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d') : d'.params = d.params :=
  congrArg Signature.params h.sig

theorem Decl.UR.code_right
    {rls : Std.HashMap Name ResultLayout} {g g' : NameGenerator} {d d' : Decl .impure}
    (h : Decl.UR rls g g' d d')
    {c' : Code .impure} (hv : d'.value = .code c')
    : ∃ c calls g₁ g₂, d.value = .code c ∧ NGLe g g₁ ∧ NGLe g₂ g'
      ∧ (Code.UR rls rls[d.name]? calls (fun _ => none) id g₁ g₂ c c'
        ∨ Code.UR rls none {} (fun _ => none) id g₁ g₂ c c') := by
  rcases hd : d.value with c | e
  · obtain ⟨c'', calls, g₁, g₂, hv', h₁, h₂, hur⟩ := h.code c hd
    rw [hv] at hv'; cases hv'
    exact ⟨c, calls, g₁, g₂, rfl, h₁, h₂, hur⟩
  · have := h.extern e hd
    rw [hv] at this; cases this

end Lean.Compiler.LCNF.UnboxResultsSpec
