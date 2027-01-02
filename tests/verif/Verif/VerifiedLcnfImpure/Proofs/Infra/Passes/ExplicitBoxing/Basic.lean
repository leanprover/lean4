module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Frames
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.Invariants
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Generic.ImpureTyped
import all Lean.Compiler.LCNF.Basic
public import Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing
import all Verif.VerifiedLcnfImpure.Passes.ExplicitBoxing

/-!
The notions that the statement of `explicitBoxing`'s correctness needs: the preconditions of the
pass on its input declarations and on the state (`Pre`).
-/

@[expose] public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

open Sem

/-! ## Preconditions -/

/-- Let values that the pass supports: not those that later passes introduce. -/
def LetValue.PreBoxing : LetValue .impure → Prop
  | .box .. | .unbox .. | .isShared .. => False
  | _ => True

/-- The value of a `let` satisfies `LetValue.PreBoxing`. -/
def Head.LetValuesPreBoxing : Head → Prop
  | .let decl => LetValue.PreBoxing decl.value
  | _ => True

abbrev Code.LetValuesPreBoxing : Code .impure → Prop := Code.AllH Head.LetValuesPreBoxing

/--
`decl` is in the phase of the pipeline that `explicitBoxing` expects: no memory management
instructions except `reset` and `reuse`, and no casts yet.
-/
def Decl.PreBoxing (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.NoRC c ∧ Code.LetValuesPreBoxing c
  | .extern .. => True

/--
The local context records the binders of `decl`: its `let` declarations with their values, its
parameters and join point parameters (which are not `let` declarations), and the join points that
it jumps to. The pass reads the types of variables, the values of `let` declarations (to box
constants through auxiliary declarations), and the parameters of join points from it.
-/
def LCtxRecords (lctx : LCtx) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c =>
    (∀ d ∈ Code.letDecls c, ∃ d', (lctx.letDecls .impure)[d.fvarId]? = some d' ∧ d'.value = d.value)
      ∧ (∀ p ∈ decl.params.toList ++ Code.jpParams c,
        (lctx.letDecls .impure)[p.fvarId]? = none ∧ ((lctx.params .impure)[p.fvarId]?).isSome)
      ∧ JmpsInLCtx lctx decl
  | .extern .. => True

/-- Every callee of a full or partial application in `decl` has a signature in `sigs`. -/
def SigsKnown (sigs : Std.HashMap Name (Signature .impure)) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => ∀ f, Code.Refs c f → (sigs[f]?).isSome
  | .extern .. => True

/-- Every `returnValues` in `decl` occurs in a declaration with a result layout in `rls`. -/
def ResultLayoutKnown (rls : Std.HashMap Name ResultLayout) (decl : Decl .impure) : Prop :=
  match decl.value with
  | .code c => Code.All (fun | .returnValues .. => (rls[decl.name]?).isSome | _ => True) c
  | .extern .. => True

/--
Distinct declarations have disjoint variables, as they do in the compiler, which takes all variables
from one name generator. The local context is shared between the declarations of `decls`, and the
pass updates the entries of the variables of each declaration it processes.
-/
def VarsDisjoint (decls : Array (Decl .impure)) : Prop :=
  (decls.toList.map Decl.vars).Pairwise fun xs ys => ∀ x ∈ xs, x ∉ ys

/-- The precondition of the pass on the state for an input declaration. -/
def Pre (decl : Decl .impure) (s : CompilerM.State) : Prop :=
  LCtxRecords s.lctx decl ∧ SigsKnown s.impureSigs decl ∧ NGenFresh s.ngen decl
    ∧ Decl.InLCtx s.lctx decl ∧ ResultLayoutKnown s.resultLayouts decl

end Lean.Compiler.LCNF.ExplicitBoxingSpec

end

public section

namespace Lean.Compiler.LCNF.ExplicitBoxingSpec

/-- `explicitBoxing` run on `decls` in `ctx` and `s` returns `decls'` in `s'`. -/
def Runs (decls : Array (Decl .impure)) (ctx : CompilerM.Context) (s : CompilerM.State)
    (decls' : Array (Decl .impure)) (s' : CompilerM.State) : Prop :=
  explicitBoxing.run decls ctx s = .ok (decls', s')

end Lean.Compiler.LCNF.ExplicitBoxingSpec

end
