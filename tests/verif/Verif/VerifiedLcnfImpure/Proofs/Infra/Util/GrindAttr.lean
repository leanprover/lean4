module

public meta import Lean.Meta.Tactic.Grind.RegisterCommand
public import Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Basic

/-!
`grind` attributes for the proofs of this project. Each holds the unfold equations and the lemmas
that the proofs about one family of predicates chain, so that the calls read `grind [coverage]`
instead of repeating the list.
-/

/--
Coverage: `Code.SetsFollow`, `Code.setsAfter`, `Code.setsAfterR`, `Code.CtorsCovered`,
`Code.CtorsCoveredR` and `Code.ReuseCovered`.
-/
register_grind_attr coverage

@[expose] public section

namespace Lean.Compiler.LCNF

/-! The accessors of `FunDecl` and `Cases` are functions, not projections. -/

variable
  {pu : Purity} {x : FVarId} {bn : Name} {ps : Array (Param pu)} {ty : Expr} {v : Code pu}
  {tn : Name} {rt : Expr} {d : FVarId} {alts : Array (Alt pu)}

@[grind =]
theorem FunDecl.fvarId_mk : (FunDecl.mk x bn ps ty v).fvarId = x := by rfl
@[grind =]
theorem FunDecl.binderName_mk : (FunDecl.mk x bn ps ty v).binderName = bn := by rfl
@[grind =]
theorem FunDecl.params_mk : (FunDecl.mk x bn ps ty v).params = ps := by rfl
@[grind =]
theorem FunDecl.type_mk : (FunDecl.mk x bn ps ty v).type = ty := by rfl
@[grind =]
theorem FunDecl.value_mk : (FunDecl.mk x bn ps ty v).value = v := by rfl
@[grind =]
theorem Cases.typeName_mk : (Cases.mk tn rt d alts).typeName = tn := by rfl
@[grind =]
theorem Cases.resultType_mk : (Cases.mk tn rt d alts).resultType = rt := by rfl
@[grind =]
theorem Cases.discr_mk : (Cases.mk tn rt d alts).discr = d := by rfl
@[grind =]
theorem Cases.alts_mk : (Cases.mk tn rt d alts).alts = alts := by rfl

end Lean.Compiler.LCNF
