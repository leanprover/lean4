module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.SynOut
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Passes.ExplicitBoxing.Spec
import all Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.Invariants
import all Lean.Compiler.LCNF.Basic

/-!
`explicitBoxing` keeps the bounds on the indices of projections and sets (`Decl.IndicesInBounds`)
and on the sizes of resets (`Decl.ResetsInBounds`): it changes neither, and the code it creates
has no projections, sets or resets.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

variable
  {env : Environment} {B : Name → Prop} {S : Std.HashMap Name (Signature .impure)}
  {R : Std.HashMap Name ResultLayout} {cache : List (AuxDeclCacheKey × Name)}
  {decls decls' : Array (Decl .impure)} {auxs : List (List (Decl .impure))}
  {outs boxeds : List (Decl .impure)}

theorem Code.Simple.allH {H : Head → Prop}
    (hlet : ∀ decl : LetDecl .impure, LetValue.fieldsOf? decl.value = none
      → (∀ n y h, decl.value ≠ .reset n y h) → (∀ i y h, decl.value ≠ .oproj i y h) → H (.let decl))
    (hret : ∀ x, H (.return x))
    : ∀ {c : Code .impure}, Code.Simple c → Code.AllH H c
  | .let decl _, h => ⟨hlet decl h.1 h.2.1 h.2.2.2.1, Code.Simple.allH hlet hret h.2.2.2.2⟩
  | .return _, _ => hret _

theorem Code.Simple.indicesInBounds {c : Code .impure} (h : Code.Simple c) : Code.IndicesInBounds c :=
  h.allH (fun decl hf _ ho => by
      cases hv : decl.value <;> simp_all [Head.IndicesInBounds, LetValue.fieldsOf?])
    fun _ => trivial

theorem Code.Simple.resetsInBounds {c : Code .impure} (h : Code.Simple c) : Code.ResetsInBounds c :=
  h.allH (fun decl _ hr _ => by cases hv : decl.value <;> simp_all [Head.ResetsInBounds])
    fun _ => trivial

section
variable {Aux : AuxName} {retTy : Expr} {rl? : Option ResultLayout}

theorem Code.Box.indicesInBounds
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.IndicesInBounds c₁ → Code.IndicesInBounds c₂ := by
  refine h.all (fun h => ?_) fun _ _ => trivial
  cases h with
  | cast _ _ _ _ _ _ hc => cases hc <;> exact fun _ => trivial
  | «let» _ _ _ _ _ _ hv => cases hv <;> exact id
  | letCast _ _ _ _ _ _ _ _ _ hv => cases hv; exact fun _ => trivial
  | _ => exact fun h => h

theorem Code.Box.resetsInBounds
    {Γ : Binds} {σ : CastVars} {Λ : JpParams} {Θ : TyCtx} {c₁ c₂ : Code .impure}
    (h : Code.Box B Aux S retTy rl? Γ σ Λ Θ c₁ c₂)
    : Code.ResetsInBounds c₁ → Code.ResetsInBounds c₂ := by
  refine h.all (fun h => ?_) fun _ _ => trivial
  cases h with
  | cast _ _ _ _ _ _ hc => cases hc <;> exact fun _ => trivial
  | «let» _ _ _ _ _ _ hv => cases hv <;> exact id
  | letCast _ _ _ _ _ _ _ _ _ hv => cases hv; exact fun _ => trivial
  | _ => exact fun _ => trivial

end

/-- The output of `explicitBoxing` keeps the bounds on the indices of projections and sets. -/
theorem Shape.indicesInBounds
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    (hib : ∀ d ∈ decls, Decl.IndicesInBounds d)
    : ∀ d ∈ decls', Decl.IndicesInBounds d := by
  refine hshape.forall (Q := Decl.IndicesInBounds) ?_ ?_ (fun Aux d d' hr hq => ?_) hib
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.indicesInBounds
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.indicesInBounds
  · exact Decl.all_iff.2 (hr.prop (Pc := Code.IndicesInBounds) (Qc := Code.IndicesInBounds)
      (fun hb hq => hb.indicesInBounds hq)
      (fun c s hc => (ElimDeadSpec.Code.ed_elimDead c s).allH hc)
      (fun c hv => hq.code hv))

/-- The output of `explicitBoxing` keeps the bounds on the sizes of resets. -/
theorem Shape.resetsInBounds
    (hshape : Shape env B S R cache decls auxs outs boxeds decls')
    (hrb : ∀ d ∈ decls, Decl.ResetsInBounds d)
    : ∀ d ∈ decls', Decl.ResetsInBounds d := by
  refine hshape.forall (Q := Decl.ResetsInBounds) ?_ ?_ (fun Aux d d' hr hq => ?_) hrb
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.resetsInBounds
  · intro d c hv hc
    exact Decl.all_iff.2 fun c' hc' => by cases hv.symm.trans hc'; exact hc.resetsInBounds
  · exact Decl.all_iff.2 (hr.prop (Pc := Code.ResetsInBounds) (Qc := Code.ResetsInBounds)
      (fun hb hq => hb.resetsInBounds hq)
      (fun c s hc => (ElimDeadSpec.Code.ed_elimDead c s).allH hc)
      (fun c hv => hq.code hv))

end Lean.Compiler.LCNF.ExplicitBoxingSpec
