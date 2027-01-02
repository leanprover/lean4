module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Stream
import Std.Data.HashMap.Lemmas
import all Lean.Compiler.LCNF.Basic
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Helpers
import all Verif.VerifiedLcnfImpure.Base.CompilerM
import all Verif.VerifiedLcnfImpure.Base.LCtx
import all Lean.Compiler.LCNF.Types

/-!
`mkBoxedVersion` creates a boxed version (`IsBoxedVersion`) and saves it, and `addBoxedVersions`
appends the boxed versions of the declarations whose signature requires one. Both only change the
entries of the local context of the variables they generate and record the boxed versions
(`BoxedLCtx`, `BoxedsLCtx`).
-/

set_option experimental.vcgen true

open Std.WP Lean.Order

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof

open Sem InternalizeSpec ImpureType

variable {epost : Exception → Prop} {qs ps : Array (Param .impure)} {s₀ s s' : CompilerM.State}

/-- The state components that creating fresh variables leaves unchanged. -/
def SameStore (s s' : CompilerM.State) : Prop :=
  StoreEq s s' ∧ s'.lctx.funDecls .impure = s.lctx.funDecls .impure

theorem SameStore.refl (s : CompilerM.State) : SameStore s s := ⟨StoreEq.refl s, rfl⟩

theorem SameStore.trans {s₁ s₂ s₃ : CompilerM.State} (h₁ : SameStore s₁ s₂) (h₂ : SameStore s₂ s₃)
    : SameStore s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/--
From `s₀` to `s'`, the pass created the parameters `qs`, and it only changed their entries of the
local context.
-/
def ParamsStep (s₀ s' : CompilerM.State) (qs : List (Param .impure)) : Prop :=
  SameStore s₀ s' ∧ (∀ q ∈ qs, (s'.lctx.params .impure)[q.fvarId]? = some q)
    ∧ s'.lctx.letDecls .impure = s₀.lctx.letDecls .impure
    ∧ ∀ x,
      ¬ GenRange s₀.ngen s'.ngen x → (s'.lctx.params .impure)[x]? = (s₀.lctx.params .impure)[x]?

/-- `qs` are the parameters of a boxed version of a declaration with parameters `ps`. -/
abbrev BoxedParams (qs ps : Array (Param .impure)) : Prop :=
  qs.toList.map (fun q => (q.type, q.borrow)) = ps.toList.map (fun p => (p.type.boxed, false))

/-- The parameters of the boxed version of a declaration with parameters `ps`. -/
theorem mkBoxedParams_spec₀
    (ps : Array (Param .impure)) (s₀ : CompilerM.State)
    {post : Array (Param .impure) → CompilerM.Assn}
    : ⦃fun c s =>
      s = s₀
        ∧ ∀ qs s',
          BoxedParams qs ps → Fresh s₀.ngen s'.ngen (qs.toList.map (·.fvarId))
            → ParamsStep s₀ s' qs.toList
            → post qs c s'⦄
      ps.mapM (fun p => mkParam p.binderName p.type.boxed false)
      ⦃post; epost⦄ := by
  rw [Array.mapM_eq_foldlM]
  vcgen invariants
    · fun pref _ (acc : Array (Param .impure)) c s =>
        acc.toList.map (fun q => (q.type, q.borrow)) = pref.map (fun p => (p.type.boxed, false))
          ∧ Fresh s₀.ngen s.ngen (acc.toList.map (·.fvarId)) ∧ ParamsStep s₀ s acc.toList
          ∧ ∀ qs s',
            BoxedParams qs ps → Fresh s₀.ngen s'.ngen (qs.toList.map (·.fvarId))
              → ParamsStep s₀ s' qs.toList
              → post qs c s'
  case vc1 => rfl
  case vc2 => exact Fresh.refl _
  case vc3 => exact ⟨SameStore.refl _, nofun, rfl, fun _ _ => rfl⟩
  case vc4 | vc9 => rename_i hpost _ _ h₁ h₂ h₃; exact hpost _ _ h₁ h₂ h₃
  case vc5 => rename_i h₁ h₂ h₃ hpost; exact hpost _ _ h₁ h₂ h₃
  case vc6 => rename_i h _ _ _; simp (config := { zetaDelta := true }) [h]
  case vc7 => rename_i h _ _; simpa using Fresh.snoc_curr h (NGLe.refl _)
  case vc8 =>
    rename_i hf h _
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    refine ⟨h₁, fun q hq => ?_, h₃, fun x hx => ?_⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
      simp only [LCtx.params_addParam]
      rcases hq with hq | rfl
      · rw [Std.HashMap.getElem?_insert_of_ne]
        · exact h₂ q hq
        · intro he
          have hm : q.fvarId ∈ _ := List.mem_map_of_mem (f := (·.fvarId)) hq
          rw [← he] at hm
          exact Fresh.curr_not_mem hf (NGLe.refl _) hm
      · simp
    · simp only [LCtx.params_addParam]
      rw [Std.HashMap.getElem?_insert_of_ne]
      · exact h₄ x fun hg => hx (hg.le (NGLe.next _).2)
      · intro he
        subst he
        exact hx (GenRange.trans (Fresh.ngle hf) (NGLe.next _) (Or.inr (GenRange.curr _)))

theorem mkBoxedParams_spec
    (ps : Array (Param .impure)) {post : Array (Param .impure) → CompilerM.Assn}
    : ⦃fun c s =>
      ∀ qs s',
        BoxedParams qs ps → Fresh s.ngen s'.ngen (qs.toList.map (·.fvarId))
          → ParamsStep s s' qs.toList
          → post qs c s'⦄
      ps.mapM (fun p => mkParam p.binderName p.type.boxed false)
      ⦃post; epost⦄ :=
  ⟨fun c s h => (mkBoxedParams_spec₀ ps s).le_wp c s ⟨rfl, h⟩⟩

/-- The `i`-th parameter of `qs` unboxes to the scalar type of the `i`-th parameter of `ps`. -/
def UnboxOf (qs ps : Array (Param .impure)) (p : FVarId) (t : Expr) : Prop :=
  ∃ (i : Nat) (h₁ : i < qs.size) (h₂ : i < ps.size),
    qs[i].fvarId = p ∧ t = ps[i].type ∧ ps[i].type.isScalar = true

/--
`cs` are declarations `let u : t := unbox p` of parameters `p` of `qs` with the types `t` of the
corresponding parameters of `ps`, and `us` are the pairs `(u, p)`.
-/
inductive UnboxDecls (qs ps : Array (Param .impure))
  : List (CodeDecl .impure) → List (FVarId × FVarId) → Prop
  | nil : UnboxDecls qs ps [] []
  | cons {cs us} (u : FVarId) (n : Name) (t : Expr) (p : FVarId)
    : UnboxOf qs ps p t → UnboxDecls qs ps cs us
      → UnboxDecls qs ps (.let ⟨u, n, t, .unbox p⟩ :: cs) ((u, p) :: us)

theorem UnboxDecls.snoc
    : ∀ {cs us},
      UnboxDecls qs ps cs us
        → ∀ (u : FVarId) (n : Name) (t : Expr) (p : FVarId),
          UnboxOf qs ps p t → UnboxDecls qs ps (cs ++ [.let ⟨u, n, t, .unbox p⟩]) (us ++ [(u, p)])
  | _, _, .nil, u, n, t, p, hp => .cons u n t p hp .nil
  | _, _, .cons u' n' t' p' hp' h, u, n, t, p, hp => .cons u' n' t' p' hp' (h.snoc u n t p hp)

theorem UnboxDecls.attach {f : Name} {rt : Expr}
    : ∀ {cs us},
      UnboxDecls qs ps cs us
        → ∀ {σ : CastVars} {k : Code .impure},
          BoxedCode f qs ps rt (CastVars.setAll σ us) k
            → BoxedCode f qs ps rt σ (cs.foldr attachCodeDecl k)
  | _, _, .nil, _, _, h => h
  | _, _, .cons u n t p hp h, _, _, hk => .unbox u n t p hp (h.attach hk)

theorem UnboxDecls.binders
    : ∀ {cs us},
      UnboxDecls qs ps cs us
        → ∀ k : Code .impure,
          Code.binders (cs.foldr attachCodeDecl k) = us.map Prod.fst ++ Code.binders k
  | _, _, .nil, _ => rfl
  | _, _, .cons _ _ _ _ _ h, k => by simp [List.foldr, attachCodeDecl, Code.binders, h.binders k]

/--
The argument `a` for the parameter `q` of the callee: the parameter `p` of the boxed version
itself if `q` is not scalar, a variable bound to `unbox p` (recorded in `σ`) if it is.
-/
def ArgOf (σ : CastVars) (p : FVarId) (q : Param .impure) (a : Arg .impure) : Prop :=
  (a = .fvar p ∧ q.type.isScalar = false)
    ∨ (∃ u, a = .fvar u ∧ σ u = some p ∧ q.type.isScalar = true)

theorem ArgOf.mono
    {σ σ' : CastVars} (h : ∀ y x, σ y = some x → σ' y = some x)
    {p : FVarId} {q : Param .impure} {a : Arg .impure} (ha : ArgOf σ p q a)
    : ArgOf σ' p q a := by
  rcases ha with h' | ⟨u, rfl, hu, hs⟩
  · exact Or.inl h'
  · exact Or.inr ⟨u, rfl, h u p hu, hs⟩

/--
The local context after `mkBoxedVersion` created `b` from `s₀` to `s'`: the pass generated the
variables of `b`, only changed their entries, and the local context records `b` if the name
generator did not generate a `let` variable of the local context before.
-/
structure BoxedLCtx (s₀ s' : CompilerM.State) (b : Decl .impure) : Prop where
  gen : ∀ x ∈ Decl.vars b, GenRange s₀.ngen s'.ngen x
  frame
    : ∀ x,
      ¬ GenRange s₀.ngen s'.ngen x
        → (s'.lctx.letDecls .impure)[x]? = (s₀.lctx.letDecls .impure)[x]?
          ∧ (s'.lctx.params .impure)[x]? = (s₀.lctx.params .impure)[x]?
  inLCtx : LetsFresh s₀.ngen s₀.lctx → Decl.InLCtx s'.lctx b

/--
From `s₀` to `s`, the pass created the parameters `qs` and the `let` declarations `cs` of a boxed
version, and it only changed the entries of the variables it generated.
-/
structure BodyStep
    (s₀ s : CompilerM.State) (qs : Array (Param .impure)) (cs : List (CodeDecl .impure))
    : Prop where
  params
    : ∀ q ∈ qs.toList,
      (s.lctx.params .impure)[q.fvarId]? = some q
        ∧ (s.lctx.letDecls .impure)[q.fvarId]? = (s₀.lctx.letDecls .impure)[q.fvarId]?
  lets : LetsRec s₀.ngen s cs
  frame
    : ∀ x,
      ¬ GenRange s₀.ngen s.ngen x
        → (s.lctx.letDecls .impure)[x]? = (s₀.lctx.letDecls .impure)[x]?
          ∧ (s.lctx.params .impure)[x]? = (s₀.lctx.params .impure)[x]?

theorem ParamsStep.bodyStep (h : ParamsStep s₀ s qs.toList) : BodyStep s₀ s qs [] := ⟨
  fun q hq => ⟨h.2.1 q hq, by rw [h.2.2.1]⟩,
  LetsRec.nil _ _,
  fun x hx => ⟨by rw [h.2.2.1], h.2.2.2 x hx⟩
⟩

theorem BodyStep.addLet
    {cs : List (CodeDecl .impure)} (h : BodyStep s₀ s qs cs)
    (hle : NGLe s₀.ngen s.ngen) (hq : ∀ q ∈ qs.toList, q.fvarId ≠ ⟨s.ngen.curr⟩)
    (d : LetDecl .impure) (hd : d.fvarId = ⟨s.ngen.curr⟩) (hl : s'.lctx = s.lctx.addLetDecl d)
    (hng : s'.ngen = s.ngen.next) (hc : s'.auxDeclCache = s.auxDeclCache)
    : BodyStep s₀ s' qs (cs ++ [.let d]) where
  params q hq' := by
    rw [hl]
    simp only [LCtx.params_addLetDecl, LCtx.letDecls_addLetDecl]
    rw [Std.HashMap.getElem?_insert_of_ne _ _ (by rw [hd]; exact (hq q hq').symm)]
    exact h.params q hq'
  lets := by
    have hfr : LFrame (fun _ => False) s s' := lframe_addLetDecl d hd hng hl hc
    refine LetsRec.snoc (h.lets.lframe hfr (fun _ h => h.elim)) ?_ ?_
    · rw [hl]; simp
    · rw [hd, hng]; exact GenRange.trans hle (NGLe.next _) (Or.inr (GenRange.curr _))
  frame x hx := by
    have hne : d.fvarId ≠ x := by
      rw [hd]
      rintro rfl
      exact hx (hng ▸ GenRange.trans hle (NGLe.next _) (Or.inr (GenRange.curr _)))
    rw [hl]
    simp only [LCtx.params_addLetDecl, LCtx.letDecls_addLetDecl]
    rw [Std.HashMap.getElem?_insert_of_ne _ _ hne]
    exact h.frame x fun hg => hx (hng ▸ hg.le (NGLe.next _).2)

theorem BodyStep.addLet₂
    {cs : List (CodeDecl .impure)} (h : BodyStep s₀ s qs cs)
    (hle : NGLe s₀.ngen s.ngen) (hq₁ : ∀ q ∈ qs.toList, q.fvarId ≠ ⟨s.ngen.curr⟩)
    (hq₂ : ∀ q ∈ qs.toList, q.fvarId ≠ ⟨s.ngen.next.curr⟩)
    (d₁ d₂ : LetDecl .impure) (hd₁ : d₁.fvarId = ⟨s.ngen.curr⟩)
    (hd₂ : d₂.fvarId = ⟨s.ngen.next.curr⟩) (hl : s'.lctx = (s.lctx.addLetDecl d₁).addLetDecl d₂)
    (hng : s'.ngen = s.ngen.next.next) (hc : s'.auxDeclCache = s.auxDeclCache)
    : BodyStep s₀ s' qs (cs ++ [.let d₁] ++ [.let d₂]) :=
  (h.addLet (s' := { s with lctx := s.lctx.addLetDecl d₁, ngen := s.ngen.next }) hle hq₁ d₁ hd₁ rfl
    rfl rfl).addLet (hle.trans (NGLe.next _)) hq₂ d₂ hd₂ hl hng hc

theorem Fresh.params_ne_curr
    {g g' g'' : NameGenerator} {qs : List (Param .impure)} {us : List FVarId}
    (h : Fresh g g' (qs.map (·.fvarId) ++ us)) (hle : NGLe g' g'')
    : ∀ q ∈ qs, q.fvarId ≠ ⟨g''.curr⟩ := fun _ hq he =>
  Fresh.curr_not_mem h hle (he ▸ List.mem_append_left _ (List.mem_map_of_mem (f := (·.fvarId)) hq))

theorem BodyStep.boxedLCtx
    {cs : Array (CodeDecl .impure)} (h : BodyStep s₀ s' qs cs.toList)
    {b : Decl .impure} (hgen : ∀ x ∈ Decl.vars b, GenRange s₀.ngen s'.ngen x) (hp : b.params = qs)
    {z : FVarId} (hv : b.value = .code (attachCodeDecls cs (.return z)))
    : BoxedLCtx s₀ s' b := by
  refine ⟨hgen, h.frame, fun hlf => ⟨fun q hq => ?_, ?_⟩⟩
  · rw [hp] at hq
    refine ⟨(h.params q hq).1, ?_⟩
    rw [(h.params q hq).2]
    obtain ⟨i, hi, -, he⟩ :=
      hgen q.fvarId (by
        simp only [Decl.vars, Decl.paramIds, List.mem_append, List.mem_map]
        exact Or.inl ⟨q, hp ▸ hq, rfl⟩)
    rw [he]
    exact hlf _ ⟨i, hi, rfl⟩
  · refine (Decl.all_of_code hv).2 ?_
    rw [attachCodeDecls_eq_foldr]
    exact h.lets.attach trivial

/-- The facts about the result of `mkBoxedVersion d` started in `s₀`. -/
abbrev BoxedPost
    (d : Decl .impure) (s₀ : CompilerM.State) (post : Decl .impure → CompilerM.Assn)
    (c : CompilerM.Context)
    : Prop :=
  ∀ b s',
    IsBoxedVersion d b → NGLe s₀.ngen s'.ngen → s'.env = s₀.env
      → s'.impureSigs = s₀.impureSigs.insert b.name b.toSignature
      → s'.resultLayouts = s₀.resultLayouts
      → s'.impureDecls = s₀.impureDecls.insert b.name b → s'.auxDeclCache = s₀.auxDeclCache
      → s'.lctx.funDecls .impure = s₀.lctx.funDecls .impure → NGFresh s'.ngen (Decl.vars b)
      → BoxedLCtx s₀ s' b
      → post b c s'

theorem size_eq_of_map_eq
    {α β γ} {xs : Array α} {ys : Array β} {f : α → γ} {g : β → γ}
    (h : xs.toList.map f = ys.toList.map g)
    : xs.size = ys.size := by
  have := congrArg List.length h
  simpa using this

theorem boxedParams_types (h : BoxedParams qs ps)
    : qs.toList.map (·.type) = ps.toList.map (·.type.boxed) := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def] using this

theorem boxedParams_getElem (h : BoxedParams qs ps) (i : Nat) (h₁ : i < qs.size) (h₂ : i < ps.size)
    : qs[i].type = ps[i].type.boxed ∧ qs[i].borrow = false := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem h₁,
      Array.getElem?_eq_getElem h₂, Option.map_some, Option.some.injEq, Prod.mk.injEq]
    at this
  exact this

theorem Array.getElem_of_eq
    {α} (xs : Array α) {i j : Nat} (h : i = j) (hi : i < xs.size) (hj : j < xs.size)
    : xs[i] = xs[j] := by
  subst h; rfl

private def mkBoxedFallback (original : Decl .impure) (newParams : Array (Param .impure))
    : CompilerM (Decl .impure) := do
  let mut body := #[]
  let mut args := Array.emptyWithCapacity original.params.size
  for oldParam in original.params, newParam in newParams do
    if !oldParam.type.isScalar then
      args := args.push <| .fvar newParam.fvarId
    else
      let decl ← mkLetDecl (oldParam.binderName.str "boxed") oldParam.type (.unbox newParam.fvarId)
      body := body.push <| .let decl
      args := args.push <| .fvar decl.fvarId
  let appDecl ← mkLetDecl `res original.type (.fap original.name args)
  body := body.push <| .let appDecl
  let value ←
    if !original.type.isScalar then
      pure <| attachCodeDecls body (.return appDecl.fvarId)
    else
      let decl ← mkLetDecl `r original.type.boxed (.box original.type appDecl.fvarId)
      body := body.push <| .let decl
      pure <| attachCodeDecls body (.return decl.fvarId)
  let decl := {
    name := mkBoxedName original.name
    levelParams := []
    type := original.type.boxed
    params := newParams
    value := .code value
    inlineAttr? := none
  }
  decl.saveImpure
  return decl

private theorem mkBoxedVersion_eq (original : Decl .impure) :
    mkBoxedVersion original = (do
      let newParams ← original.params.mapM fun p => mkParam p.binderName p.type.boxed false
      if let .code (.return x) := original.value then
        unless original.type.isScalar || original.type.isVoid || original.type.isErased
            || isExtern (← getEnv) original.name do
          for p in original.params, q in newParams do
            if p.fvarId == x && p.type == original.type then
              let decl := {
                name := mkBoxedName original.name
                levelParams := []
                type := original.type.boxed
                params := newParams
                value := .code (.return q.fvarId)
                inlineAttr? := none
              }
              decl.saveImpure
              return decl
      mkBoxedFallback original newParams) := rfl

private theorem mkBoxedFallback_spec
    (d : Decl .impure) (newParams : Array (Param .impure)) (s₀ : CompilerM.State)
    {post : Decl .impure → CompilerM.Assn}
    : ⦃fun c s =>
      BoxedParams newParams d.params
        ∧ Fresh s₀.ngen s.ngen (newParams.toList.map (·.fvarId))
        ∧ ParamsStep s₀ s newParams.toList
        ∧ BoxedPost d s₀ post c⦄
      mkBoxedFallback d newParams
      ⦃post; epost⦄ := by
  unfold mkBoxedFallback
  vcgen invariants
    · fun pref _ (st : Array (CodeDecl .impure) × Array (Arg .impure) × Subarray (Param .impure)) c
          s =>
        st.2.2.array = newParams ∧ st.2.2.start = pref.length ∧ st.2.2.stop = newParams.size
          ∧ st.2.1.size = pref.length
          ∧ ∃ us,
            UnboxDecls newParams d.params st.1.toList us
              ∧ (∀ i (h₁ : i < newParams.size) (h₂ : i < st.2.1.size) (h₃ : i < d.params.size),
                ArgOf (CastVars.setAll (fun _ => none) us) newParams[i].fvarId d.params[i]
                  st.2.1[i])
              ∧ Fresh s₀.ngen s.ngen (newParams.toList.map (·.fvarId) ++ us.map Prod.fst)
              ∧ SameStore s₀ s ∧ BodyStep s₀ s newParams st.1.toList ∧ BoxedPost d s₀ post c
  all_goals
    try
      have hpairs := ‹BoxedParams _ d.params›
      have htys := boxedParams_types hpairs
      have hsize := size_eq_of_map_eq htys
  case vc1 => exact (Array.toStream_subarray _).1
  case vc2 => exact (Array.toStream_subarray _).2.1
  case vc3 => exact (Array.toStream_subarray _).2.2
  case vc4 => rfl
  case vc5 =>
    have hbp := ‹BoxedPost d s₀ post _›
    rename_i hf hss _
    exact ⟨
      [],
      .nil,
      fun i _ h _ => by simp (config := { zetaDelta := true }) at h,
      by simpa using hf,
      hss.1,
      hss.bodyStep,
      hbp
    ⟩
  case vc6 =>
    have hsz := ‹Array.size (α := Arg .impure) _ = d.params.toList.length›
    obtain ⟨us, hu, hv, hf, hss, hbs, hpost⟩ := ‹∃ us, UnboxDecls newParams _ _ us ∧ _›
    refine hpost _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    rotate_left
    · exact (Fresh.ngle hf).trans (NGLe.next _)
    · exact hss.1.1
    · rw [hss.1.2.1]
    · exact hss.1.2.2.2.2
    · rw [hss.1.2.2.1]
    · exact hss.1.2.2.2.1
    · exact hss.2
    · simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds,
        attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
        List.foldr_nil, attachCodeDecl]
      rw [hu.binders]
      have := Fresh.ngfresh (Fresh.snoc_curr hf (NGLe.refl _))
      simpa [Code.binders] using this
    · refine BodyStep.boxedLCtx (cs := _) (z := _) ?_ ?_ rfl rfl
      · rw [Array.toList_push]
        exact hbs.addLet (Fresh.ngle hf) (Fresh.params_ne_curr hf (NGLe.refl _)) _ rfl rfl rfl rfl
      · simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds,
          attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
          List.foldr_nil, attachCodeDecl]
        rw [hu.binders]
        have := fun x (hx : x ∈ _) => Fresh.genRange (Fresh.snoc_curr hf (NGLe.refl _)) hx
        simpa [Code.binders] using this
    refine ⟨rfl, hsize, rfl, boxedParams_getElem hpairs, ⟨_, rfl, .inl ?_⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [attachCodeDecls_eq_foldr, Array.toList_push,
        List.foldr_append, List.foldr_cons, List.foldr_nil, attachCodeDecl]
      exact hu.attach (.call _ _ _ _ (by simp at hsz; omega) hsize.symm
        (fun i h₁ h₂ h₃ => hv i h₁ h₂ h₃)
        rfl ⟨rfl, by simpa using ‹(!d.type.isScalar) = true›⟩)
    · simp (config := { zetaDelta := true }) only [Decl.UniqueBinders, Decl.paramIds,
        attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
        List.foldr_nil, attachCodeDecl]
      rw [hu.binders]
      have := (Fresh.snoc_curr hf (NGLe.refl _)).2.2.1
      simpa [Code.binders] using this
  case vc7 =>
    have hsz := ‹Array.size (α := Arg .impure) _ = d.params.toList.length›
    obtain ⟨us, hu, hv, hf, hss, hbs, hpost⟩ := ‹∃ us, UnboxDecls newParams _ _ us ∧ _›
    refine hpost _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    rotate_left
    · exact (Fresh.ngle hf).trans ((NGLe.next _).trans (NGLe.next _))
    · exact hss.1.1
    · rw [hss.1.2.1]
    · exact hss.1.2.2.2.2
    · rw [hss.1.2.2.1]
    · exact hss.1.2.2.2.1
    · exact hss.2
    · simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds,
        attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
        List.foldr_nil, attachCodeDecl]
      rw [hu.binders]
      have := Fresh.ngfresh (Fresh.snoc_curr (Fresh.snoc_curr hf (NGLe.refl _)) (NGLe.refl _))
      simpa [Code.binders] using this
    · refine BodyStep.boxedLCtx (cs := _) (z := _) ?_ ?_ rfl rfl
      · rw [Array.toList_push, Array.toList_push]
        exact hbs.addLet₂ (Fresh.ngle hf) (Fresh.params_ne_curr hf (NGLe.refl _))
          (Fresh.params_ne_curr hf (NGLe.next _)) _ _ rfl rfl rfl rfl rfl
      · simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds,
          attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
          List.foldr_nil, attachCodeDecl]
        rw [hu.binders]
        have := fun x (hx : x ∈ _) =>
          Fresh.genRange (Fresh.snoc_curr (Fresh.snoc_curr hf (NGLe.refl _)) (NGLe.refl _)) hx
        simpa [Code.binders] using this
    refine ⟨rfl, hsize, rfl, boxedParams_getElem hpairs, ⟨_, rfl, .inl ?_⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [attachCodeDecls_eq_foldr, Array.toList_push,
        List.foldr_append, List.foldr_cons, List.foldr_nil, attachCodeDecl]
      exact hu.attach (.call _ _ _ _ (by simp at hsz; omega) hsize.symm
        (fun i h₁ h₂ h₃ => hv i h₁ h₂ h₃)
        rfl ⟨rfl, rfl, rfl, rfl, by simpa using ‹¬ (!d.type.isScalar) = true›⟩)
    · simp (config := { zetaDelta := true }) only [Decl.UniqueBinders, Decl.paramIds,
        attachCodeDecls_eq_foldr, Array.toList_push, List.foldr_append, List.foldr_cons,
        List.foldr_nil, attachCodeDecl]
      rw [hu.binders]
      have := (Fresh.snoc_curr (Fresh.snoc_curr hf (NGLe.refl _)) (NGLe.refl _)).2.2.1
      simpa [Code.binders] using this
  case vc8 | vc9 | vc10 | vc11 | vc12 =>
    rename_i hpref _ _ _ _ _ _ hstart hstop _ _ hnext
    have := Subarray.next?_none _ hnext
    have hlen := congrArg List.length hpref
    simp at hlen
    omega
  case vc13 | vc14 | vc15 | vc16 | vc18 | vc19 | vc20 | vc21 =>
    rename_i hpref _ _ _ _ _ harr hstart hstop hsz hex np s' hnext hif
    obtain ⟨hlt, rfl, harr', hstart', hstop'⟩ := Subarray.next?_some _ hnext
    first
    | exact harr'.trans harr
    | (rw [hstart', hstart]; simp)
    | exact hstop'.trans hstop
    | (simp (config := { zetaDelta := true }) [hsz])
  case vc17 =>
    rename_i cur _ hpref _ a sb _ s harr hstart hstop hsz hex np s' hnext hif
    obtain ⟨hlt, rfl, harr', hstart', hstop'⟩ := Subarray.next?_some _ hnext
    obtain ⟨us, hu, hv, hf, hss, hbs, hbp⟩ := hex
    refine ⟨us, hu, fun i h₁ h₂ h₃ => ?_, hf, hss, hbs, hbp⟩
    simp (config := { zetaDelta := true }) only [Array.size_push] at h₂
    simp (config := { zetaDelta := true }) only [Array.getElem_push]
    split
    · exact hv i h₁ ‹_› h₃
    · subst harr
      have hi : i = Subarray.start sb := by omega
      subst hi
      have hc : d.params[Subarray.start sb] = cur := by
        have h' : d.params.toList[Subarray.start sb]? = some cur := by rw [hpref, hstart]; simp
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem h₃] at h'
        exact Option.some.inj h'
      left
      refine ⟨?_, by rw [hc]; simpa using hif⟩
      rw [Array.getElem_of_eq _ (hstart.trans hsz.symm) hlt (by omega)]
  case vc22 =>
    rename_i cur _ hpref _ a sb _ s harr hstart hstop hsz hex np s' hnext hif
    obtain ⟨hlt, rfl, harr', hstart', hstop'⟩ := Subarray.next?_some _ hnext
    obtain ⟨us, hu, hv, hf, hss, hbs, hbp⟩ := hex
    have hnot : (⟨s.ngen.curr⟩ : FVarId) ∉ us.map Prod.fst := fun h =>
      Fresh.curr_not_mem hf (NGLe.refl _) (List.mem_append_right _ h)
    have hσ : CastVars.setAll (fun _ => none) us ⟨s.ngen.curr⟩ = none :=
      CastVars.setAll_of_not_mem _ _ _ hnot
    have hlen : Subarray.start sb < d.params.size := by
      have := congrArg List.length hpref; simp at this; omega
    have hc : d.params[Subarray.start sb] = cur := by
      have h' : d.params.toList[Subarray.start sb]? = some cur := by rw [hpref, hstart]; simp
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlen] at h'
      exact Option.some.inj h'
    refine ⟨
      us ++ [(⟨s.ngen.curr⟩, ((Subarray.array sb)[Subarray.start sb]'hlt).fvarId)],
      ?_,
      fun i h₁ h₂ h₃ => ?_,
      ?_,
      hss,
      ?_,
      hbp
    ⟩
    rotate_right
    · simp (config := { zetaDelta := true }) only [Array.toList_push]
      exact hbs.addLet (Fresh.ngle hf) (Fresh.params_ne_curr hf (NGLe.refl _)) _ rfl rfl rfl rfl
    · simp (config := { zetaDelta := true }) only [Array.toList_push]
      refine hu.snoc _ _ _ _ ?_
      subst harr
      exact ⟨_, hlt, hlen, rfl, by rw [hc], by rw [hc]; simpa using hif⟩
    · rw [CastVars.setAll_append]
      simp (config := { zetaDelta := true }) only [Array.size_push] at h₂
      simp (config := { zetaDelta := true }) only [Array.getElem_push]
      split
      · exact ArgOf.mono (CastVars.set_le hσ) (hv i h₁ ‹_› h₃)
      · subst harr
        have hi : i = Subarray.start sb := by omega
        subst hi
        refine Or.inr ⟨_, rfl, ?_, by rw [hc]; simpa using hif⟩
        simp only [CastVars.set, ite_true]
    · simpa using Fresh.snoc_curr hf (NGLe.refl _)

theorem mkBoxedVersion_spec₀
    (d : Decl .impure) (s₀ : CompilerM.State) {post : Decl .impure → CompilerM.Assn}
    : ⦃fun c s => s = s₀ ∧ BoxedPost d s₀ post c⦄ mkBoxedVersion d ⦃post; epost⦄ := by
  rw [mkBoxedVersion_eq]
  vcgen [mkBoxedParams_spec, getEnv, mkBoxedFallback_spec (s₀ := s₀) (post := post)] invariants
    · fun pref _ (sb : Subarray (Param .impure)) c s =>
        sb.array = newParams ∧ sb.start = pref.length ∧ sb.stop = newParams.size
          ∧ Fresh s₀.ngen s.ngen (newParams.toList.map (·.fvarId))
          ∧ ParamsStep s₀ s newParams.toList ∧ BoxedPost d s₀ post c
  all_goals
    try
      have hpairs := ‹BoxedParams _ d.params›
      have htys := boxedParams_types hpairs
      have hsize := size_eq_of_map_eq htys
  all_goals first
    | exact (Array.toStream_subarray _).1
    | exact (Array.toStream_subarray _).2.1
    | exact (Array.toStream_subarray _).2.2
    | (subst ‹_ = s₀›; assumption)
    | assumption
    | exact ‹BoxedPost d s₀ post _› _ _ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    | (
        have hnext := ‹Std.Stream.next? _ = none›
        have hpref := ‹ForIn.toList d.params = _ ++ _ :: _›
        have hstart := ‹Subarray.start _ = _›
        have hstop := ‹Subarray.stop _ = _›
        have := Subarray.next?_none _ hnext
        have hlen := congrArg List.length hpref
        simp at hlen
        omega
      )
    | (
        have hnext := ‹Std.Stream.next? _ = some (_, _)›
        have harr := ‹Subarray.array _ = newParams›
        have hstart := ‹Subarray.start _ = _›
        have hstop := ‹Subarray.stop _ = newParams.size›
        obtain ⟨_, rfl, harr', hstart', hstop'⟩ := Subarray.next?_some _ hnext
        first
        | exact harr'.trans harr
        | (rw [hstart', hstart]; simp)
        | exact hstop'.trans hstop
      )
    | (
        rename_i pref cur suff hpref sb _ s harr hstart hstop hf hss hpost q s' hnext hif
        obtain ⟨hlt, rfl, -, -, -⟩ := Subarray.next?_some _ hnext
        have hval := ‹d.value = .code (.return _)›
        have hlen : Subarray.start sb < d.params.size := by
          have := congrArg List.length hpref; simp at this; omega
        have hc : d.params[Subarray.start sb] = cur := by
          have h' : d.params.toList[Subarray.start sb]? = some cur := by
            simp at hpref; rw [hpref, hstart]; simp
          rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlen] at h'
          exact Option.some.inj h'
        simp only [Bool.and_eq_true, beq_iff_eq] at hif
        refine hpost _ _ ?_ (Fresh.ngle hf) hss.1.1.1 (by rw [hss.1.1.2.1]) hss.1.1.2.2.2.2
          (by rw [hss.1.1.2.2.1]) hss.1.1.2.2.2.1 hss.1.2
          (by
            simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds, Code.binders,
              List.append_nil]
            exact Fresh.ngfresh hf) ?_
        · refine ⟨rfl, hsize, rfl, boxedParams_getElem hpairs,
            ⟨_, rfl, .inr ⟨Subarray.start sb, by simpa (config := { zetaDelta := true }) [harr] using hlt,
              hlen, ?_, ?_⟩⟩, ?_⟩
          · rw [hval, hc, hif.1]
          · simp (config := { zetaDelta := true }) only [harr]
          · simp (config := { zetaDelta := true }) only [Decl.UniqueBinders, Decl.paramIds,
              Code.binders, List.append_nil]
            exact hf.2.2.1
        · refine BodyStep.boxedLCtx (cs := #[]) (z := ((Subarray.array sb)[Subarray.start sb]'hlt).fvarId) ?_ ?_ rfl ?_
          · exact ⟨hss.bodyStep.params, hss.bodyStep.lets, hss.bodyStep.frame⟩
          · simp (config := { zetaDelta := true }) only [Decl.vars, Decl.paramIds, Code.binders,
              List.append_nil]
            exact fun x hx => Fresh.genRange hf hx
          · simp (config := { zetaDelta := true }) [attachCodeDecls_eq_foldr]
      )

@[spec]
theorem mkBoxedVersion_spec (d : Decl .impure) {post : Decl .impure → CompilerM.Assn}
    : ⦃fun c s => BoxedPost d s post c⦄ mkBoxedVersion d ⦃post; epost⦄ :=
  ⟨fun c s h => (mkBoxedVersion_spec₀ d s).le_wp c s ⟨rfl, h⟩⟩

/--
The local context after `addBoxedVersions` created `boxeds` from `s₀` to `s'`: distinct boxed
versions have disjoint variables, which the pass generated, the pass only changed their entries,
and the local context records the boxed versions if the name generator did not generate a `let`
variable of the local context before.
-/
structure BoxedsLCtx (s₀ s' : CompilerM.State) (boxeds : List (Decl .impure)) : Prop where
  disj : (boxeds.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys
  gen : ∀ b ∈ boxeds, ∀ x ∈ Decl.vars b, GenRange s₀.ngen s'.ngen x
  frame
    : ∀ x,
      ¬ GenRange s₀.ngen s'.ngen x
        → (s'.lctx.letDecls .impure)[x]? = (s₀.lctx.letDecls .impure)[x]?
          ∧ (s'.lctx.params .impure)[x]? = (s₀.lctx.params .impure)[x]?
  inLCtx : LetsFresh s₀.ngen s₀.lctx → ∀ b ∈ boxeds, Decl.InLCtx s'.lctx b

theorem BoxedsLCtx.nil (s : CompilerM.State) : BoxedsLCtx s s [] :=
  ⟨List.Pairwise.nil, nofun, fun _ _ => ⟨rfl, rfl⟩, fun _ => nofun⟩

theorem BoxedsLCtx.snoc
    {bs : List (Decl .impure)} {b : Decl .impure} (h : BoxedsLCtx s₀ s bs)
    (hle : NGLe s₀.ngen s.ngen) (hle' : NGLe s.ngen s'.ngen)
    (hvf : ∀ b ∈ bs, NGFresh s.ngen (Decl.vars b))
    (hfd : s'.lctx.funDecls .impure = s.lctx.funDecls .impure) (hb : BoxedLCtx s s' b)
    : BoxedsLCtx s₀ s' (bs ++ [b]) where
  disj := by
    rw [List.map_append, List.map_singleton]
    refine List.pairwise_append.2 ⟨h.disj, List.pairwise_singleton _ _, ?_⟩
    intro xs hxs ys hys x hx hy
    rw [List.mem_singleton] at hys
    subst hys
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hxs
    exact (hvf b₀ hb₀).not_gen hx (hb.gen x hy)
  gen b' hb' x hx := by
    rcases List.mem_append.1 hb' with hb' | hb'
    · exact (h.gen b' hb' x hx).le hle'.2
    · rw [List.mem_singleton] at hb'
      subst hb'
      exact GenRange.trans hle hle' (Or.inr (hb.gen x hx))
  frame x hx := by
    have h₁ := h.frame x fun hg => hx (hg.le hle'.2)
    have h₂ := hb.frame x fun hg => hx (GenRange.trans hle hle' (Or.inr hg))
    exact ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩
  inLCtx hlf b' hb' := by
    rcases List.mem_append.1 hb' with hb' | hb'
    · refine Decl.InLCtx.congr (h.inLCtx hlf b' hb') fun x hx => ?_
      have hf := hb.frame x ((hvf b' hb').not_gen hx)
      exact ⟨hf.1, by rw [hfd], hf.2⟩
    · rw [List.mem_singleton] at hb'
      subst hb'
      exact hb.inLCtx (LetsFresh.step hlf hle fun x hx => (h.frame x hx).1)

/-- The facts about the result of `addBoxedVersions decls` started in `s₀`. -/
def AddBoxedPost
    (decls : Array (Decl .impure)) (s₀ : CompilerM.State)
    (post : Array (Decl .impure) → CompilerM.Assn) (c : CompilerM.Context)
    : Prop :=
  ∀ boxeds s',
    AlphaEqv.ListRel IsBoxedVersion
        (decls.toList.filter fun d => RequiresBoxedVersion s₀.env ⟨d.toSignature, s₀.resultLayouts[d.name]?⟩) boxeds
      → NGLe s₀.ngen s'.ngen → s'.env = s₀.env → s'.impureSigs = saveSigs s₀.impureSigs boxeds
      → s'.resultLayouts = s₀.resultLayouts
      → s'.impureDecls = saveDecls s₀.impureDecls boxeds → s'.auxDeclCache = s₀.auxDeclCache
      → s'.lctx.funDecls .impure = s₀.lctx.funDecls .impure
      → (∀ b ∈ boxeds, NGFresh s'.ngen (Decl.vars b)) → BoxedsLCtx s₀ s' boxeds
      → post (decls ++ boxeds.toArray) c s'

theorem addBoxedVersions_spec₀
    (decls : Array (Decl .impure)) (s₀ : CompilerM.State)
    {post : Array (Decl .impure) → CompilerM.Assn}
    : ⦃fun c s => s = s₀ ∧ AddBoxedPost decls s₀ post c⦄ addBoxedVersions decls ⦃post; epost⦄ := by
  unfold addBoxedVersions Array.filterMapM
  vcgen invariants
    · fun pref _ (acc : Array (Decl .impure)) c s =>
        AlphaEqv.ListRel IsBoxedVersion
            (pref.filter fun d => RequiresBoxedVersion s₀.env ⟨d.toSignature, s₀.resultLayouts[d.name]?⟩) acc.toList
          ∧ NGLe s₀.ngen s.ngen ∧ s.env = s₀.env ∧ s.impureSigs = saveSigs s₀.impureSigs acc.toList
          ∧ s.resultLayouts = s₀.resultLayouts
          ∧ s.impureDecls = saveDecls s₀.impureDecls acc.toList ∧ s.auxDeclCache = s₀.auxDeclCache
          ∧ s.lctx.funDecls .impure = s₀.lctx.funDecls .impure
          ∧ (∀ b ∈ acc.toList, NGFresh s.ngen (Decl.vars b)) ∧ BoxedsLCtx s₀ s acc.toList
          ∧ AddBoxedPost decls s₀ post c
  case vc1 => trivial
  case vc2 => exact NGLe.refl _
  case vc3 | vc4 => rfl
  case vc5 => rename_i h; cases h
  case vc6 => exact BoxedsLCtx.nil _
  case vc7 =>
    rename_i hrel hng henv hsig hrl hdecl hcache hfd hvf hbl hpost
    simpa using hpost _ _ hrel hng henv hsig hrl hdecl hcache hfd hvf hbl
  case vc8 | vc9 | vc10 | vc11 | vc12 | vc13 | vc14 | vc15 =>
    rename_i hpref acc _ s hrel hng henv hsig hrl hdecl hcache hfd hvf hbl _ hreq s' hb hng' henv'
      hsig' hrl' hdecl' hcache' hfd' hvf' hbl'
    first
    | (
        rw [henv, hrl] at hreq
        rw [List.filter_append, Array.toList_push]
        simp only [List.filter_cons, hreq, List.filter_nil, ite_true]
        exact AlphaEqv.ListRel.append_singleton hrel hb
      )
    | exact hng.trans hng'
    | exact henv'.trans henv
    | (rw [hsig', hsig]; simp [saveSigs])
    | exact hrl'.trans hrl
    | (rw [hdecl', hdecl]; simp [saveDecls])
    | exact hcache'.trans hcache
    | exact hfd'.trans hfd
  case vc16 =>
    rename_i hpref acc _ s hrel hng henv hsig hrl hdecl hcache hfd hvf hbl _ hreq s' hb hng' henv'
      hsig' hrl' hdecl' hcache' hfd' hvf' hbl' d hd
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact (hvf d hd).mono hng'
    · exact hvf'
  case vc17 =>
    rename_i hpref acc _ s hrel hng henv hsig hrl hdecl hcache hfd hvf hbl _ hreq s' hb hng' henv'
      hsig' hrl' hdecl' hcache' hfd' hvf' hbl'
    rw [Array.toList_push]
    exact hbl.snoc hng hng' hvf hfd' hbl'
  case vc18 =>
    rename_i hpref acc _ s hrel hng henv hsig hrl hdecl hcache hfd hvf hbl _ hreq
    rw [henv, hrl] at hreq
    rw [List.filter_append]
    simpa [hreq] using hrel
  case vc26 =>
    rename_i hvf _ _ _ d hd
    exact hvf d hd
  all_goals assumption

end Lean.Compiler.LCNF.ExplicitBoxingSpec.PassProof
