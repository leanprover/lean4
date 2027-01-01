module

public import Verif.VerifiedLcnfImpure.Passes.ElimDead
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.GrindAttr
import all Lean.Compiler.LCNF.Basic

/-!
Pure specification of `elimDeadVars`. Its `CompilerM` effects only erase dropped declarations from
the local context, so the code it produces is a pure function of its input, given here with the used
set represented by its characteristic function and with `cases` alternatives as lists.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ElimDeadSpec

/-- A set of variables, as its characteristic function. -/
abbrev Used := FVarId → Bool

def Used.insert (s : Used) (x : FVarId) : Used := fun y => y == x || s y

def collectArg (s : Used) : Arg pu → Used
  | .fvar fvarId => s.insert fvarId
  | .type _ _ | .erased => s

def collectArgs (s : Used) (args : Array (Arg pu)) : Used := args.foldl (init := s) collectArg

def collectLetValue (s : Used) : LetValue pu → Used
  | .erased | .lit .. => s
  | .proj _ _ fvarId _
  | .reset _ fvarId _
  | .sproj _ _ fvarId _
  | .uproj _ fvarId _
  | .oproj _ fvarId _
  | .box _ fvarId _
  | .unbox fvarId _
  | .isShared fvarId _ =>
    s.insert fvarId
  | .const _ _ args _ => collectArgs s args
  | .fvar fvarId args | .reuse fvarId _ _ args _ => collectArgs (s.insert fvarId) args
  | .fap _ args _ | .pap _ args _ | .ctor _ args _ => collectArgs s args

mutual

/--
`Code.elimDead code s` is the code produced from `code` and the used set after processing it, when
`s` is the used set before.
-/
def Code.elimDead : Code pu → Used → Code pu × Used
  | .let decl k, s =>
    let r := Code.elimDead k s
    if r.2 decl.fvarId || !decl.value.safeToElim then
      (.let decl r.1, collectLetValue r.2 decl.value)
    else
      r
  | .fun decl k h, s =>
    let r := Code.elimDead k s
    if r.2 decl.fvarId then
      let d := visitFunDecl decl r.2
      (.fun d.1 r.1 h, d.2)
    else
      r
  | .jp decl k, s =>
    let r := Code.elimDead k s
    if r.2 decl.fvarId then
      let d := visitFunDecl decl r.2
      (.jp d.1 r.1, d.2)
    else
      r
  | .cases ⟨typeName, resultType, discr, ⟨alts⟩⟩, s =>
    let r := Alts.elimDead alts s
    (.cases ⟨typeName, resultType, discr, ⟨r.1⟩⟩, r.2.insert discr)
  | .letValues ps fn args k h, s =>
    let r := Code.elimDead k s
    (.letValues ps fn args r.1 h, collectArgs r.2 args)
  | .returnValues args h, s =>
    (.returnValues args h, collectArgs s args)
  | .return fvarId, s =>
    (.return fvarId, s.insert fvarId)
  | .jmp fvarId args, s =>
    (.jmp fvarId args, collectArgs (s.insert fvarId) args)
  | .unreach type, s =>
    (.unreach type, s)
  | .oset fvarId i y k h, s =>
    let r := Code.elimDead k s
    if r.2 fvarId then (.oset fvarId i y r.1 h, collectArg r.2 y) else r
  | .uset fvarId i y k h, s =>
    let r := Code.elimDead k s
    if r.2 fvarId then (.uset fvarId i y r.1 h, r.2.insert y) else r
  | .sset fvarId i offset y ty k h, s =>
    let r := Code.elimDead k s
    if r.2 fvarId then (.sset fvarId i offset y ty r.1 h, r.2.insert y) else r
  | .inc fvarId n check persistent k h, s =>
    let r := Code.elimDead k s
    (.inc fvarId n check persistent r.1 h, r.2.insert fvarId)
  | .dec fvarId n check persistent objs? k h, s =>
    let r := Code.elimDead k s
    (.dec fvarId n check persistent objs? r.1 h, r.2.insert fvarId)
  | .setTag fvarId cidx k h, s =>
    let r := Code.elimDead k s
    (.setTag fvarId cidx r.1 h, r.2.insert fvarId)
  | .del fvarId k h, s =>
    let r := Code.elimDead k s
    (.del fvarId r.1 h, r.2.insert fvarId)

def visitFunDecl : FunDecl pu → Used → FunDecl pu × Used
  | ⟨fvarId, binderName, params, type, value⟩, s =>
    let r := Code.elimDead value s
    (⟨fvarId, binderName, params, type, r.1⟩, r.2)

def Alt.elimDead : Alt pu → Used → Alt pu × Used
  | .alt ctorName params k h, s =>
    let r := Code.elimDead k s
    (.alt ctorName params r.1 h, r.2)
  | .default k, s =>
    let r := Code.elimDead k s
    (.default r.1, r.2)
  | .ctorAlt info k h, s =>
    let r := Code.elimDead k s
    (.ctorAlt info r.1 h, r.2)

def Alts.elimDead : List (Alt pu) → Used → List (Alt pu) × Used
  | [], s => ([], s)
  | alt :: alts, s =>
    let a := Alt.elimDead alt s
    let r := Alts.elimDead alts a.2
    (a.1 :: r.1, r.2)

end

def Decl.elimDeadVars (decl : Decl pu) : Decl pu := {
  decl with
  value := decl.value.mapCode fun code => (Code.elimDead code fun _ => false).1
}

/-! ## The graph of `Code.elimDead` on impure code -/

mutual

/--
`Code.ED c s c' s'` holds iff `Code.elimDead c s = (c', s')`, for impure code: one rule per case of
the pass.
-/
inductive Code.ED : Code .impure → Used → Code .impure → Used → Prop
  | letKeep {x bn ty v k s k' s'}
    : Code.ED k s k' s' → (s' x = true ∨ v.safeToElim = false)
      → Code.ED (.let ⟨x, bn, ty, v⟩ k) s (.let ⟨x, bn, ty, v⟩ k') (collectLetValue s' v)
  | letDrop {x bn ty v k s k' s'}
    : Code.ED k s k' s' → s' x = false → v.safeToElim = true
      → Code.ED (.let ⟨x, bn, ty, v⟩ k) s k' s'
  | jpKeep {j bn ps ty b k s k' s' b' s''}
    : Code.ED k s k' s' → s' j = true → Code.ED b s' b' s''
      → Code.ED (.jp ⟨j, bn, ps, ty, b⟩ k) s (.jp ⟨j, bn, ps, ty, b'⟩ k') s''
  | jpDrop {j bn ps ty b k s k' s'}
    : Code.ED k s k' s' → s' j = false → Code.ED (.jp ⟨j, bn, ps, ty, b⟩ k) s k' s'
  | cases {tn rt d alts s alts' s'}
    : Alts.ED alts s alts' s'
      → Code.ED (.cases ⟨tn, rt, d, ⟨alts⟩⟩) s (.cases ⟨tn, rt, d, ⟨alts'⟩⟩) (s'.insert d)
  | letValues {ps f as k h s k' s'}
    : Code.ED k s k' s'
      → Code.ED (.letValues ps f as k h) s (.letValues ps f as k' h) (collectArgs s' as)
  | returnValues {as h s}
    : Code.ED (.returnValues as h) s (.returnValues as h) (collectArgs s as)
  | ret {x s} : Code.ED (.return x) s (.return x) (s.insert x)
  | jmp {j as s} : Code.ED (.jmp j as) s (.jmp j as) (collectArgs (s.insert j) as)
  | unreach {ty s} : Code.ED (.unreach ty) s (.unreach ty) s
  | osetKeep {x i y k h s k' s'}
    : Code.ED k s k' s' → s' x = true
      → Code.ED (.oset x i y k h) s (.oset x i y k' h) (collectArg s' y)
  | osetDrop {x i y k h s k' s'}
    : Code.ED k s k' s' → s' x = false → Code.ED (.oset x i y k h) s k' s'
  | usetKeep {x i y k h s k' s'}
    : Code.ED k s k' s' → s' x = true → Code.ED (.uset x i y k h) s (.uset x i y k' h) (s'.insert y)
  | usetDrop {x i y k h s k' s'}
    : Code.ED k s k' s' → s' x = false → Code.ED (.uset x i y k h) s k' s'
  | ssetKeep {x i o y ty k h s k' s'}
    : Code.ED k s k' s' → s' x = true
      → Code.ED (.sset x i o y ty k h) s (.sset x i o y ty k' h) (s'.insert y)
  | ssetDrop {x i o y ty k h s k' s'}
    : Code.ED k s k' s' → s' x = false → Code.ED (.sset x i o y ty k h) s k' s'
  | setTag {x i k h s k' s'}
    : Code.ED k s k' s' → Code.ED (.setTag x i k h) s (.setTag x i k' h) (s'.insert x)
  | inc {x n c p k h s k' s'}
    : Code.ED k s k' s' → Code.ED (.inc x n c p k h) s (.inc x n c p k' h) (s'.insert x)
  | dec {x n c p o k h s k' s'}
    : Code.ED k s k' s' → Code.ED (.dec x n c p o k h) s (.dec x n c p o k' h) (s'.insert x)
  | del {x k h s k' s'} : Code.ED k s k' s' → Code.ED (.del x k h) s (.del x k' h) (s'.insert x)

/-- The graph of `Alts.elimDead` on impure alternatives. -/
inductive Alts.ED : List (Alt .impure) → Used → List (Alt .impure) → Used → Prop
  | nil {s} : Alts.ED [] s [] s
  | ctor {info k h as s k' s' as' s''}
    : Code.ED k s k' s' → Alts.ED as s' as' s''
      → Alts.ED (.ctorAlt info k h :: as) s (.ctorAlt info k' h :: as') s''
  | default {k as s k' s' as' s''}
    : Code.ED k s k' s' → Alts.ED as s' as' s''
      → Alts.ED (.default k :: as) s (.default k' :: as') s''

end

mutual

theorem Code.ed_elimDead
    : ∀ (c : Code .impure) (s : Used), Code.ED c s (Code.elimDead c s).1 (Code.elimDead c s).2
  | .let ⟨x, bn, ty, v⟩ k, s => by
    have ih := Code.ed_elimDead k s
    simp only [Code.elimDead]
    split
    · next h => exact .letKeep ih (by simpa using h)
    · next h =>
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false]
          at h
        exact .letDrop ih h.1 h.2
  | .jp ⟨j, bn, ps, ty, b⟩ k, s => by
    have ih := Code.ed_elimDead k s
    simp only [Code.elimDead, visitFunDecl]
    split
    · next h => exact .jpKeep ih h (Code.ed_elimDead b _)
    · next h => exact .jpDrop ih (by simpa [FunDecl.fvarId] using h)
  | .cases ⟨tn, rt, d, ⟨alts⟩⟩, s =>
    .cases (Alts.ed_elimDead alts s)
  | .letValues _ _ _ k _, s =>
    .letValues (Code.ed_elimDead k s)
  | .returnValues .., _ =>
    .returnValues
  | .return _, _ =>
    .ret
  | .jmp .., _ =>
    .jmp
  | .unreach _, _ =>
    .unreach
  | .oset x i y k h, s => by
    have ih := Code.ed_elimDead k s
    simp only [Code.elimDead]
    split
    · exact .osetKeep ih ‹_›
    · next h => exact .osetDrop ih (by simpa using h)
  | .uset x i y k h, s => by
    have ih := Code.ed_elimDead k s
    simp only [Code.elimDead]
    split
    · exact .usetKeep ih ‹_›
    · next h => exact .usetDrop ih (by simpa using h)
  | .sset x i o y ty k h, s => by
    have ih := Code.ed_elimDead k s
    simp only [Code.elimDead]
    split
    · exact .ssetKeep ih ‹_›
    · next h => exact .ssetDrop ih (by simpa using h)
  | .setTag _ _ k _, s => .setTag (Code.ed_elimDead k s)
  | .inc _ _ _ _ k _, s => .inc (Code.ed_elimDead k s)
  | .dec _ _ _ _ _ k _, s => .dec (Code.ed_elimDead k s)
  | .del _ k _, s => .del (Code.ed_elimDead k s)
  | .fun _ _ h, _ => nomatch h

theorem Alts.ed_elimDead
    : ∀ (alts : List (Alt .impure)) (s : Used),
      Alts.ED alts s (Alts.elimDead alts s).1 (Alts.elimDead alts s).2
  | [], _ => .nil
  | .ctorAlt _ k _ :: alts, s => .ctor (Code.ed_elimDead k s) (Alts.ed_elimDead alts _)
  | .default k :: alts, s => .default (Code.ed_elimDead k s) (Alts.ed_elimDead alts _)
  | .alt _ _ _ h :: _, _ => nomatch h

end

end Lean.Compiler.LCNF.ElimDeadSpec
