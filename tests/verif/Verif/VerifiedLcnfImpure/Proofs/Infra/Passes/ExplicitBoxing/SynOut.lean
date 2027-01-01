module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Pass
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.RcPreCode
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.WF
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BoxingInput
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CoverWeak
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Verif.VerifiedLcnfImpure.Proofs.Infra.RcTyped.RcPre
import all Lean.Compiler.LCNF.Semantics.Generic.Invariants
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
Syntactic facts about the input of `explicitRc` that `expandResetReuse` needs, from the facts about
the input of `explicitBoxing`: no set on a projected or reset variable (`Decl.SetsUnprojected`, from
the exclusivity of `ImpureTypedInv`), and every reuse of a reset token fills as many fields as the
reset releases (`Decl.ResetsSized`, from `Decl.ReuseSizes`). The types of reuse results stay
`object` (`Decl.ReusesObject`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem ImpureType

/-! ## The output declarations -/

variable
  {v : LetValue .impure} {env : Environment} {B : Name → Prop}
  {S : Std.HashMap Name (Signature .impure)} {R : Std.HashMap Name ResultLayout}
  {cache : List (AuxDeclCacheKey × Name)}
  {decls decls' : Array (Decl .impure)} {auxs : List (List (Decl .impure))}
  {outs boxeds : List (Decl .impure)} {c c' : Code .impure} {s s' : ElimDeadSpec.Used}

/-- Code of `let`s that neither project, reset nor reuse, ending in a `return`. -/
def Code.Simple : Code .impure → Prop
  | .let decl k =>
    LetValue.fieldsOf? decl.value = none ∧ (∀ n y h, decl.value ≠ .reset n y h)
      ∧ (∀ w info u as h, decl.value ≠ .reuse w info u as h) ∧ (∀ i y h, decl.value ≠ .oproj i y h)
      ∧ Code.Simple k
  | .return _ => True
  | _ => False

theorem boxedTail_simple {rt : Expr} {res : FVarId}
    : ∀ {c : Code .impure}, BoxedTail rt res c → Code.Simple c
  | .return _, _ => trivial
  | .let ⟨_, _, _, .box _ _ _⟩ (.return _), _ =>
    ⟨rfl, (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
      trivial⟩

theorem boxedCode_simple {f : Name} {ps qs : Array (Param .impure)} {rt : Expr}
    : ∀ {σ : CastVars} {c : Code .impure}, BoxedCode f ps qs rt σ c → Code.Simple c
  | _, _, .unbox _ _ _ _ _ hk =>
    ⟨rfl, (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
      boxedCode_simple hk⟩
  | _, _, .call _ _ _ _ _ _ _ _ ht =>
    ⟨rfl, (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h),
      boxedTail_simple ht⟩

theorem boxConstCode_simple {t₁ t₂ : Expr} (hv : IsConst v)
    : ∀ {c : Code .impure}, BoxConstCode v t₁ t₂ c → Code.Simple c
  | .let ⟨_, _, _, v'⟩ (.let ⟨_, _, _, .box _ _ _⟩ (.return _)), h => by
    obtain ⟨rfl, -⟩ := h
    have hf
        : LetValue.fieldsOf? v' = none ∧ (∀ n y h, v' ≠ .reset n y h)
          ∧ (∀ w info u as h, v' ≠ .reuse w info u as h) ∧ ∀ i y h, v' ≠ .oproj i y h := by
      cases v' <;> simp_all [IsConst, LetValue.fieldsOf?]
    exact ⟨
      hf.1,
      hf.2.1,
      hf.2.2.1,
      hf.2.2.2,
      rfl,
      (fun _ _ _ h => nomatch h),
      (fun _ _ _ _ _ h => nomatch h),
      (fun _ _ _ h => nomatch h),
      trivial
    ⟩
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .lit _⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .erased⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .proj ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .const ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .fvar ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .fap ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .pap ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .ctor ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .oproj ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .uproj ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .sproj ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .reset ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .reuse ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .unbox ..⟩ _), h
  | .let ⟨_, _, _, _⟩ (.let ⟨_, _, _, .isShared ..⟩ _), h =>
    h.elim

/--
A property of all output declarations of the pass: of the auxiliary declarations, of the boxed
versions, and of the declarations related to input declarations with the property `Q`.
-/
theorem Shape.forall
    {P Q : Decl .impure → Prop}
    (hs : Shape env B S R cache decls auxs outs boxeds decls')
    (haux : ∀ d c, d.value = .code c → Code.Simple c → P d)
    (hbox : ∀ d c, d.value = .code c → Code.Simple c → P d)
    (hout : ∀ Aux d d', Rel B Aux S R d d' → Q d → P d') (hq : ∀ d ∈ decls, Q d)
    : ∀ d ∈ decls', P d := by
  obtain ⟨Aux, hrel, hlen, hauxs, -, hboxv, hdecls'⟩ := hs
  intro d hd
  have hd'' : d ∈ decls'.toList := by simpa using hd
  rw [hdecls'] at hd''
  rcases List.mem_append.1 hd'' with hpre | hb
  · rcases (perm_pre hlen).mem_iff.1 hpre |> List.mem_append.1 with hda | hout'
    · obtain ⟨as, has, hda⟩ := List.mem_flatten.1 hda
      obtain ⟨v, t₁, t₂, hc, ⟨-, -, c, hv, hcode⟩, -⟩ := hauxs as has d hda
      exact haux d c hv (boxConstCode_simple hc hcode)
    · obtain ⟨d₁, hd₁, hr⟩ := hrel.exists_of_mem_right hout'
      exact hout Aux d₁ d hr (hq d₁ (by simpa using hd₁))
  · obtain ⟨d₀, -, hbv⟩ := hboxv.exists_of_mem_right hb
    obtain ⟨c, hv, hcode | ⟨_, _, _, _, rfl⟩⟩ := hbv.body
    · exact hbox d c hv (boxedCode_simple hcode)
    · exact hbox d _ hv trivial

/-- A property of the output of `Rel` from properties of the boxed body and of `elimDeadVars`. -/
theorem Rel.prop
    {Aux : AuxName} {d d' : Decl .impure} (h : Rel B Aux S R d d')
    {Pc Qc : Code .impure → Prop}
    (hbox : ∀ {Γ σ Λ Θ c₁ c₂}, Code.Box B Aux S d.type R[d.name]? Γ σ Λ Θ c₁ c₂ → Qc c₁ → Pc c₂)
    (hed : ∀ c s, Pc c → Pc (ElimDeadSpec.Code.elimDead c s).1)
    : (∀ c, d.value = .code c → Qc c) → ∀ c, d'.value = .code c → Pc c := by
  obtain ⟨mid, hmid, hb, -, rfl⟩ := h
  intro hq c hc
  simp only [ElimDeadSpec.Decl.elimDeadVars] at hc
  cases hv : d.value with
  | extern e =>
    rw [hv] at hb
    cases hm : mid.value with
    | code => rw [hm] at hb; exact hb.elim
    | extern => rw [hm] at hc; simp [DeclValue.mapCode] at hc
  | code c₁ =>
    rw [hv] at hb
    cases hm : mid.value with
    | extern => rw [hm] at hb; exact hb.elim
    | code c₂ =>
      rw [hm] at hb hc
      simp only [DeclValue.mapCode, DeclValue.code.injEq] at hc
      subst hc
      exact hed _ _ (hbox hb (hq c₁ hv))

/-! ## Sets of projected variables -/

theorem Code.Simple.setsUnprojected
    : ∀ {c : Code .impure} {ps : List FVarId}, Code.Simple c → Code.SetsUnprojected ps c
  | .let decl k, ps, h => by
    simp only [Code.SetsUnprojected, h.1, Option.toList, List.nil_append]
    exact Code.Simple.setsUnprojected h.2.2.2.2
  | .return _, _, _ => trivial

theorem Code.ED.setsUnprojected (h : ElimDeadSpec.Code.ED c s c' s')
    : ∀ {ps}, Code.SetsUnprojected ps c → Code.SetsUnprojected ps c' := by
  induction h using
      ElimDeadSpec.Code.ED.rec
        (motive_2 := fun alts _ alts' _ _ =>
          ∀ {ps}, Alts.SetsUnprojected ps alts → Alts.SetsUnprojected ps alts')
    <;> grind [Code.SetsUnprojected, Alts.SetsUnprojected, Code.SetsUnprojected.mono]

theorem Cast.fieldsOf
    {Aux : AuxName} {Γ : Binds} {Θ : TyCtx} {x : FVarId} {U : Expr} {w : LetValue .impure}
    (hc : Cast Aux Γ Θ x U w)
    : LetValue.fieldsOf? w = none := by
  cases hc <;> rfl

theorem LetValue.Box.fieldsOf
    {Θ : TyCtx} {σ : CastVars} {v' : LetValue .impure} (hv : LetValue.Box B S Θ σ v v')
    : LetValue.fieldsOf? v' = LetValue.fieldsOf? v := by
  cases hv <;> rfl

section
variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout}

theorem Code.Box.setsUnprojected
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : ∀ {ps}, Code.SetsUnprojected ps c₁ → Code.SetsUnprojected ps c₂ := by
  induction h using
      Code.Box.rec
        (motive_2 := fun _ _ _ _ alts₁ alts₂ _ =>
          ∀ {ps}, Alts.SetsUnprojected ps alts₁ → Alts.SetsUnprojected ps alts₂)
    <;> grind [Code.SetsUnprojected, Alts.SetsUnprojected, Cast.fieldsOf, LetValue.Box.fieldsOf,
      LetValue.fieldsOf?]

end

/-! ### The input -/

section
variable {st : ImpureStage} {S : Sigs} {R : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}

variable {v : LetValue .impure} {y : FVarId}

theorem LetValue.ImpureTypedInv.fieldsOf_isSome
    {K : KCtx} {ty : Expr} (h : LetValue.ImpureTypedInv st S K ty v)
    (hy : LetValue.fieldsOf? v = some y)
    : (K y).isSome := by
  cases v <;> simp only [LetValue.fieldsOf?, Option.some.injEq, reduceCtorEq] at hy <;> subst hy
  · obtain ⟨⟨i, hi, -⟩, -⟩ := h.2; simp [hi]
  · obtain ⟨⟨i, hi, -⟩, -⟩ := h.2; simp [hi]
  · rcases h.2 with ⟨i, hi, -⟩ | ⟨i, hi, -⟩ <;> simp [hi]

theorem nextExclImpure_fieldsOf {E : FVarId → Prop} {x : FVarId} (hy : LetValue.fieldsOf? v = some y)
    : ¬ LetValue.nextExclImpure E x v y := by
  rintro (⟨-, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ | ⟨n, z, h, rfl, -, hne⟩)
  · cases hy
  · cases hy
  · simp only [LetValue.fieldsOf?, Option.some.injEq] at hy; exact hne hy.symm

theorem nextExclImpure_of_not {E : FVarId → Prop} {x : FVarId} (hx : y ≠ x) (hE : ¬ E y)
    : ¬ LetValue.nextExclImpure E x v y := by
  grind [LetValue.nextExclImpure]

mutual

theorem Code.setsUnprojected_of_impureTypedInv
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {c : Code .impure} {ps : List FVarId},
      Code.ImpureTypedInv st S R rt rl? JK K E c → (∀ y ∈ ps, (K y).isSome ∧ ¬ E y)
        → Code.SetsUnprojected ps c
  | _, K, E, .let decl k, ps, h, hps => by
    simp only [Code.SetsUnprojected]
    refine Code.setsUnprojected_of_impureTypedInv h.2.2.2.2.2.2 fun y hy => ?_
    rcases List.mem_append.1 hy with hy | hy
    · have hy' : LetValue.fieldsOf? decl.value = some y := by
        cases hf : LetValue.fieldsOf? decl.value <;> simp_all
      exact ⟨
        Sem.KCtx.bind_isSome (LetValue.ImpureTypedInv.fieldsOf_isSome h.2.2.1 hy'),
        nextExclImpure_fieldsOf hy'
      ⟩
    · have hne : y ≠ decl.fvarId := fun he => by
        have := (hps y hy).1; rw [he, h.1] at this; cases this
      exact ⟨Sem.KCtx.bind_isSome (hps y hy).1, nextExclImpure_of_not hne (hps y hy).2⟩
  | _, _, _, .letValues _ _ _ k _, _, h, hps => by
    simp only [Code.SetsUnprojected]
    exact Code.setsUnprojected_of_impureTypedInv h.2.2.2.2.2.2 fun y hy =>
      ⟨Sem.KCtx.bindParams_isSome (hps y hy).1, id⟩
  | _, _, _, .jp ⟨_, _, _, _, b⟩ k, _, h, hps => ⟨
    Code.setsUnprojected_of_impureTypedInv h.2.2.2.1 fun y hy =>
      ⟨Sem.KCtx.bindParams_isSome (hps y hy).1, id⟩,
    Code.setsUnprojected_of_impureTypedInv h.2.2.2.2 fun y hy => ⟨(hps y hy).1, id⟩
  ⟩
  | _, _, _, .cases ⟨_, _, _, ⟨alts⟩⟩, _, h, hps => by
    obtain ⟨-, i, -, -, -, -, -, ha⟩ := h
    exact Alts.setsUnprojected_of_impureTypedInv ha fun y hy => ⟨(hps y hy).1, id⟩
  | _, _, _, .uset x _ _ k _, _, h, hps =>
    ⟨fun hx => (hps x hx).2 h.1, Code.setsUnprojected_of_impureTypedInv h.2.2.2.2.2.2 hps⟩
  | _, _, _, .sset x _ _ _ _ k _, _, h, hps =>
    ⟨fun hx => (hps x hx).2 h.1, Code.setsUnprojected_of_impureTypedInv h.2.2.2.2.2.2.2.2 hps⟩
  | _, _, _, .oset .., _, h, _
  | _, _, _, .inc .., _, h, _
  | _, _, _, .dec .., _, h, _
  | _, _, _, .setTag .., _, h, _
  | _, _, _, .del .., _, h, _
  | _, _, _, .fun .., _, h, _ =>
    h.elim
  | _, _, _, .jmp .., _, _, _
  | _, _, _, .return .., _, _, _
  | _, _, _, .returnValues .., _, _, _
  | _, _, _, .unreach .., _, _, _ =>
    trivial

theorem Alts.setsUnprojected_of_impureTypedInv
    : ∀ {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {d : FVarId} {rf : Bool}
        {alts : List (Alt .impure)} {ps : List FVarId},
      Alts.ImpureTypedInv st S R rt rl? JK K E d rf alts → (∀ y ∈ ps, (K y).isSome ∧ ¬ E y)
        → Alts.SetsUnprojected ps alts
  | _, _, _, _, _, [], _, _, _ => trivial
  | _, _, _, _, rf, .ctorAlt _ k _ :: alts, _, h, hps => by
    refine ⟨
      Code.setsUnprojected_of_impureTypedInv h.1 fun y hy => ⟨?_, (hps y hy).2⟩,
      Alts.setsUnprojected_of_impureTypedInv h.2 hps
    ⟩
    cases rf
    · exact (hps y hy).1
    · exact Sem.KCtx.refine_isSome (hps y hy).1
  | _, _, _, _, _, .default k :: alts, _, h, hps =>
    ⟨Code.setsUnprojected_of_impureTypedInv h.1 hps, Alts.setsUnprojected_of_impureTypedInv h.2 hps⟩
  | _, _, _, _, _, .alt .. :: _, _, h, _ => h.elim

end

theorem Decl.setsUnprojected_of_impureTypedInv {decl : Decl .impure} (h : Decl.ImpureTypedInv st S decl)
    : Decl.SetsUnprojected decl := by
  unfold Decl.ImpureTypedInv at h
  unfold Decl.SetsUnprojected
  split at h
  · rename_i c hv; rw [hv]; exact Code.setsUnprojected_of_impureTypedInv h.2 fun _ h => nomatch h
  · rename_i e hv; rw [hv]; trivial

end

/-- No set of the output of `explicitBoxing` targets a projected or reset variable. -/
theorem Shape.setsUnprojected
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    {st : ImpureStage} {T : Sigs} (hty : ∀ d ∈ decls, Decl.ImpureTypedInv st T d)
    : ∀ d ∈ decls', Decl.SetsUnprojected d := by
  refine hshape.forall (Q := Decl.SetsUnprojected) ?_ ?_
    (fun Aux d d' hr hq => ?_)
    (fun d hd => Decl.setsUnprojected_of_impureTypedInv (hty d hd))
  · intro d c hv hc; unfold Decl.SetsUnprojected; rw [hv]; exact hc.setsUnprojected
  · intro d c hv hc; unfold Decl.SetsUnprojected; rw [hv]; exact hc.setsUnprojected
  · have :=
      hr.prop (Pc := Code.SetsUnprojected []) (Qc := Code.SetsUnprojected [])
        (fun hb hq => hb.setsUnprojected hq)
        (fun c s hc => Code.ED.setsUnprojected (ElimDeadSpec.Code.ed_elimDead c s) hc)
        (fun c hv => by unfold Decl.SetsUnprojected at hq; rw [hv] at hq; exact hq)
    unfold Decl.SetsUnprojected
    split
    · exact this _ ‹_›
    · trivial

/-! ## Sizes of reuses -/

theorem Code.Simple.reusesSized {t : FVarId} {n : Nat}
    : ∀ {c : Code .impure}, Code.Simple c → Code.ReusesSized t n c
  | .let decl k, h => by
    refine ⟨?_, Code.Simple.reusesSized h.2.2.2.2⟩
    split
    · rename_i hv; exact absurd hv (h.2.2.1 _ _ _ _ _)
    · trivial
  | .return _, _ => trivial

theorem Code.Simple.resetsSized : ∀ {c : Code .impure}, Code.Simple c → Code.ResetsSized c
  | .let decl k, h => by
    refine ⟨?_, Code.Simple.resetsSized h.2.2.2.2⟩
    split
    · rename_i hv; exact absurd hv (h.2.1 _ _ _)
    · trivial
  | .return _, _ => trivial

theorem LetValue.addToken_mono
    {T : FVarId → Nat → Prop} {x t : FVarId} {n : Nat} (v : LetValue .impure) (h : T t n)
    : LetValue.addToken T x v t n := by
  cases v <;> first | exact h | exact .inr h

mutual

theorem Code.reusesSized_of_reuseSizes
    : ∀ {T : FVarId → Nat → Prop} {c : Code .impure},
      Code.ReuseSizes T c → ∀ t n, T t n → Code.ReusesSized t n c
  | _, .let decl k, h, t, n, hT => by
    refine ⟨?_, Code.reusesSized_of_reuseSizes h.2 t n (LetValue.addToken_mono _ hT)⟩
    split
    · rename_i hv; rintro rfl; exact h.1 _ _ _ _ _ hv n hT
    · trivial
  | _, .jp ⟨_, _, _, _, b⟩ k, h, t, n, hT =>
    ⟨Code.reusesSized_of_reuseSizes h.1 t n hT, Code.reusesSized_of_reuseSizes h.2 t n hT⟩
  | _, .cases ⟨_, _, _, ⟨alts⟩⟩, h, t, n, hT =>
    Alts.reusesSized_of_reuseSizes h t n hT
  | _, .oset _ _ _ k _, h, t, n, hT
  | _, .uset _ _ _ k _, h, t, n, hT
  | _, .sset _ _ _ _ _ k _, h, t, n, hT
  | _, .setTag _ _ k _, h, t, n, hT
  | _, .inc _ _ _ _ k _, h, t, n, hT
  | _, .dec _ _ _ _ _ k _, h, t, n, hT
  | _, .del _ k _, h, t, n, hT
  | _, .letValues _ _ _ k _, h, t, n, hT =>
    Code.reusesSized_of_reuseSizes (c := k) h t n hT
  | _, .jmp .., _, _, _, _
  | _, .return .., _, _, _, _
  | _, .returnValues .., _, _, _, _
  | _, .unreach .., _, _, _, _
  | _, .fun .., _, _, _, _ =>
    trivial

theorem Alts.reusesSized_of_reuseSizes
    : ∀ {T : FVarId → Nat → Prop} {alts : List (Alt .impure)},
      Alts.ReuseSizes T alts → ∀ t n, T t n → Alts.ReusesSized t n alts
  | _, [], _, _, _, _ => trivial
  | _, .ctorAlt .. :: _, h, t, n, hT
  | _, .default _ :: _, h, t, n, hT
  | _, .alt .. :: _, h, t, n, hT =>
    ⟨Code.reusesSized_of_reuseSizes h.1 t n hT, Alts.reusesSized_of_reuseSizes h.2 t n hT⟩

end

mutual

theorem Code.resetsSized_of_reuseSizes
    : ∀ {T : FVarId → Nat → Prop} {c : Code .impure}, Code.ReuseSizes T c → Code.ResetsSized c
  | _, .let decl k, h => by
    refine ⟨?_, Code.resetsSized_of_reuseSizes h.2⟩
    split
    · rename_i n y hh hv
      exact Code.reusesSized_of_reuseSizes h.2 decl.fvarId n (by rw [hv]; exact .inl ⟨rfl, rfl⟩)
    · trivial
  | _, .jp ⟨_, _, _, _, b⟩ k, h =>
    ⟨Code.resetsSized_of_reuseSizes h.1, Code.resetsSized_of_reuseSizes h.2⟩
  | _, .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsSized_of_reuseSizes h
  | _, .oset _ _ _ k _, h
  | _, .uset _ _ _ k _, h
  | _, .sset _ _ _ _ _ k _, h
  | _, .setTag _ _ k _, h
  | _, .inc _ _ _ _ k _, h
  | _, .dec _ _ _ _ _ k _, h
  | _, .del _ k _, h
  | _, .letValues _ _ _ k _, h =>
    Code.resetsSized_of_reuseSizes (c := k) h
  | _, .jmp .., _
  | _, .return .., _
  | _, .returnValues .., _
  | _, .unreach .., _
  | _, .fun .., _ =>
    trivial

theorem Alts.resetsSized_of_reuseSizes
    : ∀ {T : FVarId → Nat → Prop} {alts : List (Alt .impure)},
      Alts.ReuseSizes T alts → Alts.ResetsSized alts
  | _, [], _ => trivial
  | _, .ctorAlt .. :: _, h
  | _, .default _ :: _, h
  | _, .alt .. :: _, h =>
    ⟨Code.resetsSized_of_reuseSizes h.1, Alts.resetsSized_of_reuseSizes h.2⟩

end

theorem Decl.resetsSized_of_reuseSizes {decl : Decl .impure} (h : Decl.ReuseSizes decl)
    : Decl.ResetsSized decl := by
  unfold Decl.ReuseSizes at h
  unfold Decl.ResetsSized
  split at h
  · rename_i c hv; rw [hv]; exact Code.resetsSized_of_reuseSizes h
  · rename_i e hv; rw [hv]; trivial

theorem Code.ED.reusesSized {t : FVarId} {n : Nat} (h : ElimDeadSpec.Code.ED c s c' s')
    : Code.ReusesSized t n c → Code.ReusesSized t n c' := by
  induction h using
    ElimDeadSpec.Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ =>
        Alts.ReusesSized t n alts → Alts.ReusesSized t n alts') with
  | letKeep _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => grind [Code.ReusesSized, Alts.ReusesSized]

theorem Code.ED.resetsSized (h : ElimDeadSpec.Code.ED c s c' s')
    : Code.ResetsSized c → Code.ResetsSized c' := by
  induction h using
    ElimDeadSpec.Code.ED.rec
      (motive_2 := fun alts _ alts' _ _ => Alts.ResetsSized alts → Alts.ResetsSized alts') with
  | letKeep hk _ ih =>
    refine fun h => ⟨?_, ih h.2⟩
    have h1 := h.1
    split at h1 <;> simp_all [Code.ED.reusesSized hk]
  | _ => grind [Code.ResetsSized, Alts.ResetsSized]

theorem LetValue.Box.reuse_size
    {Θ : TyCtx} {σ : CastVars} {v' : LetValue .impure} (hv : LetValue.Box B S Θ σ v v')
    {w : FVarId} {info : CtorInfo} {u : Bool} {as : Array (Arg .impure)}
    {h : Purity.impure = .impure} (he : v' = .reuse w info u as h)
    : ∃ as₁, v = .reuse w info u as₁ h ∧ as.size = as₁.size := by
  cases hv <;> cases he
  rename_i ha
  exact ⟨_, rfl, ha.1⟩

section
variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout}

theorem Code.Box.reusesSized
    {t : FVarId} {n : Nat} {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx}
    {c₁ c₂ : Code .impure} (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.ReusesSized t n c₁ → Code.ReusesSized t n c₂ := by
  induction h using
    Code.Box.rec
      (motive_2 := fun _ _ _ _ alts₁ alts₂ _ =>
        Alts.ReusesSized t n alts₁ → Alts.ReusesSized t n alts₂)
  case cast hc _ ih =>
    refine fun h => ⟨?_, ih h⟩
    split
    · rename_i hv; exact absurd hv (hc.facts.2.2.2.2.2 _ _ _ _ _)
    · trivial
  case «let» hv _ _ _ ih =>
    refine fun h => ⟨?_, ih h.2⟩
    split
    · rename_i hv'
      obtain ⟨as₁, he, hsz⟩ := hv.reuse_size hv'
      have h1 := h.1
      simp only [he] at h1
      intro ht
      rw [hsz]
      exact h1 ht
    · trivial
  case letCast hv _ _ _ ih =>
    refine fun h => ⟨?_, ?_, ih h.2⟩
    · split
      · rename_i hv'; obtain ⟨_, he, -⟩ := hv.reuse_size hv'; cases he
      · trivial
    · trivial
  all_goals grind [Code.ReusesSized, Alts.ReusesSized]

theorem Code.Box.resetsSized
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.ResetsSized c₁ → Code.ResetsSized c₂ := by
  induction h using
    Code.Box.rec
      (motive_2 := fun _ _ _ _ alts₁ alts₂ _ => Alts.ResetsSized alts₁ → Alts.ResetsSized alts₂)
  case cast hc _ ih =>
    refine fun h => ⟨?_, ih h⟩
    split
    · rename_i hv; exact absurd hv (hc.facts.2.2.2.2.1 _ _ _)
    · trivial
  case «let» hv _ _ hk ih =>
    refine fun h => ⟨?_, ih h.2⟩
    split
    · rename_i hv'
      have h1 := h.1
      simp only [hv.reset_inv hv'] at h1
      exact hk.reusesSized h1
    · trivial
  case letCast hv _ _ _ ih =>
    refine fun h => ⟨?_, ?_, ih h.2⟩
    · split
      · rename_i hv'; cases hv.reset_inv hv'
      · trivial
    · trivial
  all_goals grind [Code.ResetsSized, Alts.ResetsSized]

end

/--
Every reuse of a reset token in the output of `explicitBoxing` fills as many fields as the reset
releases.
-/
theorem Shape.resetsSized
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    (hrs : ∀ d ∈ decls, Decl.ReuseSizes d)
    : ∀ d ∈ decls', Decl.ResetsSized d := by
  refine hshape.forall (Q := Decl.ResetsSized) ?_ ?_
    (fun Aux d d' hr hq => ?_)
    (fun d hd => Decl.resetsSized_of_reuseSizes (hrs d hd))
  · intro d c hv hc; unfold Decl.ResetsSized; rw [hv]; exact hc.resetsSized
  · intro d c hv hc; unfold Decl.ResetsSized; rw [hv]; exact hc.resetsSized
  · have :=
      hr.prop (Pc := Code.ResetsSized) (Qc := Code.ResetsSized)
        (fun hb hq => hb.resetsSized hq)
        (fun c s hc => Code.ED.resetsSized (ElimDeadSpec.Code.ed_elimDead c s) hc)
        (fun c hv => by unfold Decl.ResetsSized at hq; rw [hv] at hq; exact hq)
    unfold Decl.ResetsSized
    split
    · exact this _ ‹_›
    · trivial

/-! ## Types of reuse results -/

theorem Code.Simple.reusesObject : ∀ {c : Code .impure}, Code.Simple c → Code.ReusesObject c
  | .let decl k, h => by
    exact ⟨fun _ _ _ _ _ hv => absurd hv (h.2.2.1 _ _ _ _ _), Code.Simple.reusesObject h.2.2.2.2⟩
  | .return _, _ => trivial

section
variable {B : Name → Prop} {Aux : AuxName} {S : Std.HashMap Name (Signature .impure)} {retTy : Expr}
  {rl? : Option ResultLayout}

theorem Code.Box.reusesObject
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.ReusesObject c₁ → Code.ReusesObject c₂ := by
  refine h.allH_let
    (fun i hi => by cases i <;> first | trivial | exact (hi _ rfl).elim)
    (fun _ _ _ _ _ hc _ _ _ _ _ hv => absurd hv (hc.facts.2.2.2.2.2 _ _ _ _ _))
    (fun _ _ t _ _ hv _ h _ _ _ _ _ hv' => ?_)
    (fun _ _ _ _ _ _ _ _ hv _ => ⟨fun _ _ _ _ _ hv' => ?_, fun _ _ _ _ _ hv' => nomatch hv'⟩)
  · obtain ⟨as₁, rfl, -⟩ := hv.reuse_size hv'
    simpa [correctType] using h _ _ _ _ _ rfl
  · obtain ⟨_, he, -⟩ := hv.reuse_size hv'
    cases he

end

/-- Every reuse in the output of `explicitBoxing` binds a variable of type `object`. -/
theorem Shape.reusesObject
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    (hro : ∀ d ∈ decls, Decl.ReusesObject d)
    : ∀ d ∈ decls', Decl.ReusesObject d := by
  refine hshape.forall (Q := Decl.ReusesObject) ?_ ?_ (fun Aux d d' hr hq => ?_) hro
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.reusesObject
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.reusesObject
  · exact Decl.all_iff.2 (hr.prop (Pc := Code.ReusesObject) (Qc := Code.ReusesObject)
      (fun hb hq => hb.reusesObject hq)
      (fun c s hc => (ElimDeadSpec.Code.ed_elimDead c s).allH hc)
      (fun c hv => hq.code hv))

end Lean.Compiler.LCNF.ExplicitBoxingSpec
