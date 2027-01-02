module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Cover
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.ImpureTyped
import all Lean.Compiler.LCNF.Basic

/-!
Typed code satisfies `Code.SetsFollow` (`Decl.setsFollow_of_typed`), and facts about the targets
of `reset`s (`Code.ResetsIn`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

mutual

/-- The targets of the `reset`s of `c` are in `P`. -/
def Code.ResetsIn (P : FVarId → Prop) : Code .impure → Prop
  | .let decl k => (∀ n y h, decl.value = .reset n y h → P y) ∧ Code.ResetsIn P k
  | .jp ⟨_, _, _, _, b⟩ k => Code.ResetsIn P b ∧ Code.ResetsIn P k
  | .cases ⟨_, _, _, ⟨alts⟩⟩ => Alts.ResetsIn P alts
  | .oset _ _ _ k _
  | .uset _ _ _ k _
  | .sset _ _ _ _ _ k _
  | .setTag _ _ k _
  | .inc _ _ _ _ k _
  | .dec _ _ _ _ _ k _
  | .del _ k _
  | .letValues _ _ _ k _ =>
    Code.ResetsIn P k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. | .fun .. => True

def Alts.ResetsIn (P : FVarId → Prop) : List (Alt .impure) → Prop
  | [] => True
  | .ctorAlt _ k _ :: alts | .default k :: alts | .alt _ _ k _ :: alts =>
    Code.ResetsIn P k ∧ Alts.ResetsIn P alts

end

mutual

/-- The `reset` targets of `c` are in `P`. -/
theorem Code.ResetsIn.resetTarget {P : FVarId → Prop}
    : ∀ {c : Code .impure} {y : FVarId}, Code.ResetsIn P c → Code.ResetTarget c y → P y
  | .let _ _, _, h, .inl ⟨n, hh, he⟩ => h.1 n _ hh he
  | .let _ k, _, h, .inr hr => Code.ResetsIn.resetTarget (c := k) h.2 hr
  | .jp ⟨_, _, _, _, b⟩ k, _, h, hr =>
    hr.elim (Code.ResetsIn.resetTarget (c := b) h.1 ·) (Code.ResetsIn.resetTarget (c := k) h.2 ·)
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, h, hr =>
    Alts.ResetsIn.resetTarget (alts := alts) h hr
  | .oset _ _ _ k _, _, h, hr
  | .uset _ _ _ k _, _, h, hr
  | .sset _ _ _ _ _ k _, _, h, hr
  | .setTag _ _ k _, _, h, hr
  | .inc _ _ _ _ k _, _, h, hr
  | .dec _ _ _ _ _ k _, _, h, hr
  | .del _ k _, _, h, hr
  | .letValues _ _ _ k _, _, h, hr =>
    Code.ResetsIn.resetTarget (c := k) h hr
  | .jmp .., _, _, hr
  | .return .., _, _, hr
  | .returnValues .., _, _, hr
  | .unreach .., _, _, hr
  | .fun .., _, _, hr =>
    hr.elim

theorem Alts.ResetsIn.resetTarget {P : FVarId → Prop}
    : ∀ {alts : List (Alt .impure)} {y : FVarId},
      Alts.ResetsIn P alts → Alts.ResetTarget alts y → P y
  | [], _, _, hr => hr.elim
  | .ctorAlt _ k _ :: alts, _, h, hr
  | .default k :: alts, _, h, hr
  | .alt _ _ k _ :: alts, _, h, hr =>
    hr.elim (Code.ResetsIn.resetTarget (c := k) h.1 ·)
      (Alts.ResetsIn.resetTarget (alts := alts) h.2 ·)

end

/-! ## `Code.SetsFollow` from the typing -/

mutual

/-- Typed code satisfies `Code.SetsFollow`, if `o` is every exclusively referenced fresh object. -/
theorem Code.ImpureTypedInv.setsFollow
    {st : ImpureStage} {S : Sigs} {Rt : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}
    : ∀ (c : Code .impure) {JK : JPreCtx} {K : KCtx} {E : FVarId → Prop} {o : Option FVarId},
      Code.ImpureTypedInv st S Rt rt rl? JK K E c → (∀ b, E b → o = some b) → Code.SetsFollow o c
  | .let decl k, JK, K, E, o, h, hE => by
    simp only [Code.ImpureTypedInv] at h
    refine Code.ImpureTypedInv.setsFollow k h.2.2.2.2.2.2 fun b hb => ?_
    rcases hb with ⟨rfl, ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, he⟩⟩ | ⟨_, z, _, he, hb, hne⟩
      <;> simp only [he, LetValue.setsTarget]
    simp [hE b hb, hne]
  | .letValues _ _ _ k _, _, _, _, _, h, _ => by
    simp only [Code.ImpureTypedInv] at h
    exact Code.ImpureTypedInv.setsFollow k h.2.2.2.2.2.2 fun _ h => h.elim
  | .jp ⟨_, _, _, _, b⟩ k, _, _, _, _, h, _ => by
    simp only [Code.ImpureTypedInv] at h
    exact ⟨Code.ImpureTypedInv.setsFollow b h.2.2.2.1 fun _ h => h.elim,
      Code.ImpureTypedInv.setsFollow k h.2.2.2.2 fun _ h => h.elim⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, _, _, _, _, h, _ => by
    simp only [Code.ImpureTypedInv] at h
    obtain ⟨-, i, -, -, -, -, -, halts⟩ := h
    exact Alts.ImpureTypedInv.setsFollow alts halts
  | .sset y _ _ _ _ k _, _, _, _, _, h, hE
  | .uset y _ _ k _, _, _, _, _, h, hE => by
    simp only [Code.ImpureTypedInv] at h
    first | obtain ⟨hy, -, -, -, -, -, -, -, hk⟩ := h | obtain ⟨hy, -, -, -, -, -, hk⟩ := h
    exact ⟨hE y hy, Code.ImpureTypedInv.setsFollow k hk hE⟩
  | .jmp .., _, _, _, _, _, _
  | .return .., _, _, _, _, _, _
  | .returnValues .., _, _, _, _, _, _
  | .unreach _, _, _, _, _, _, _ =>
    trivial
  | .oset .., _, _, _, _, h, _
  | .setTag .., _, _, _, _, h, _
  | .inc .., _, _, _, _, h, _
  | .dec .., _, _, _, _, h, _
  | .del .., _, _, _, _, h, _
  | .fun .., _, _, _, _, h, _ => by
    simp only [Code.ImpureTypedInv] at h

theorem Alts.ImpureTypedInv.setsFollow
    {st : ImpureStage} {S : Sigs} {Rt : FVarId → Prop} {rt : Expr} {rl? : Option ResultLayout}
    : ∀ (alts : List (Alt .impure)) {JK : JPreCtx} {K : KCtx} {d : FVarId} {rf : Bool},
      Alts.ImpureTypedInv st S Rt rt rl? JK K (fun _ => False) d rf alts → Alts.SetsFollow alts
  | [], _, _, _, _, _ => trivial
  | .ctorAlt _ k _ :: alts, _, _, _, _, h
  | .default k :: alts, _, _, _, _, h => by
    simp only [Alts.ImpureTypedInv] at h
    exact ⟨Code.ImpureTypedInv.setsFollow k h.1 fun _ h => h.elim,
      Alts.ImpureTypedInv.setsFollow alts h.2⟩
  | .alt .. :: _, _, _, _, _, h => by simp only [Alts.ImpureTypedInv] at h

end

theorem Decl.setsFollow_of_typed
    {st : ImpureStage} {S : Sigs} {d : Decl .impure} (ht : Decl.ImpureTypedInv st S d)
    : Decl.SetsFollow d := by
  unfold Decl.ImpureTypedInv Decl.SetsFollow at *
  rcases hv : d.value with c | e <;> simp only [hv] at ht ⊢
  exact Code.ImpureTypedInv.setsFollow c ht.2 fun _ h => h.elim

mutual

theorem Code.resetsIn_bot_of_letValuesNoMemory
    : ∀ {c : Code .impure}, Code.LetValuesNoMemory c → Code.ResetsIn (fun _ => False) c
  | .let decl k, h => ⟨
    fun _ _ _ hv => by have : LetValue.NoMemory decl.value := h.1; rw [hv] at this; exact this.elim,
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2
  ⟩
  | .jp ⟨_, _, _, _, b⟩ k, h => ⟨
    Code.resetsIn_bot_of_letValuesNoMemory (c := b) h.2.1,
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2.2
  ⟩
  | .cases ⟨_, _, _, ⟨alts⟩⟩, h =>
    Alts.resetsIn_bot_of_letValuesNoMemory (alts := alts) h.2
  | .oset _ _ _ k _, h
  | .uset _ _ _ k _, h
  | .sset _ _ _ _ _ k _, h
  | .setTag _ _ k _, h
  | .inc _ _ _ _ k _, h
  | .dec _ _ _ _ _ k _, h
  | .del _ k _, h
  | .letValues _ _ _ k _, h =>
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.2
  | .jmp .., _
  | .return .., _
  | .returnValues .., _
  | .unreach .., _
  | .fun .., _ =>
    trivial

theorem Alts.resetsIn_bot_of_letValuesNoMemory
    : ∀ {alts : List (Alt .impure)},
      Alts.LetValuesNoMemory alts → Alts.ResetsIn (fun _ => False) alts
  | [], _ => trivial
  | .ctorAlt _ k _ :: alts, h
  | .default k :: alts, h
  | .alt _ _ k _ :: alts, h => ⟨
    Code.resetsIn_bot_of_letValuesNoMemory (c := k) h.1,
    Alts.resetsIn_bot_of_letValuesNoMemory (alts := alts) h.2
  ⟩

end

end Lean.Compiler.LCNF.Sem
