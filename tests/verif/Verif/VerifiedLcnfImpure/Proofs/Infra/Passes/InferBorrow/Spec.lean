module

public import Verif.VerifiedLcnfImpure.Passes.InferBorrow
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.BorrowEq
public import Verif.VerifiedLcnfImpure.Proofs.Infra.Util.CompilerM
import all Lean.Compiler.LCNF.Basic

/-!
Relational specification of `inferBorrow`.

The pass decides the borrow annotations of the parameters of the declarations and of their join
points with a dataflow analysis (`infer`), whose precision is irrelevant for correctness: the
semantics ignores borrow annotations. So the specification only describes the shape of the change.
The output is the input with the borrow annotations of the parameters and join point parameters
changed (`Rel`), and the pass saves the output declarations and their signatures in the impure
declaration store (`Saved`), where later passes look up the signatures of the callees. It does not
change the environment or the name generator.

The specification is partial: it says nothing about failing runs. The pass throws if a callee has no
signature (for callees from modules built with `meta.restrict`), if a borrowed parameter of an
`@[export]` declaration must be owned, or if the loop of the analysis runs out of fuel.

The input is well-formed and contains no reference counting instructions or in-place updates yet
(`Decl.NoRC`; it may contain `reset` and `reuse`, since `inferBorrow` runs after
`insertResetReuse`), otherwise the pass panics or drops parameters. These preconditions are defined
in `Semantics/Generic/Invariants.lean`.
-/

@[expose] public section

set_option experimental.vcgen true

open Std.WP

namespace Lean.Compiler.LCNF.InferBorrowSpec

open Sem

/-! ## The relation -/

mutual

/-- `c₂` is `c₁` with the borrow annotations of join point parameters changed. -/
inductive Code.BorrowEq : Code .impure → Code .impure → Prop
  | let (decl : LetDecl .impure) {k₁ k₂}
    : Code.BorrowEq k₁ k₂ → Code.BorrowEq (.let decl k₁) (.let decl k₂)
  | letValues (ps : Array (Param .impure)) (f : Name) (as : Array (Arg .impure)) {k₁ k₂}
    : Code.BorrowEq k₁ k₂ → Code.BorrowEq (.letValues ps f as k₁) (.letValues ps f as k₂)
  | jp
    (j : FVarId) (binderName : Name) (ps₁ ps₂ : Array (Param .impure)) (type : Expr) {b₁ b₂ k₁ k₂}
    : Params.BorrowEq ps₁ ps₂ → Code.BorrowEq b₁ b₂ → Code.BorrowEq k₁ k₂
      → Code.BorrowEq (.jp ⟨j, binderName, ps₁, type, b₁⟩ k₁)
        (.jp ⟨j, binderName, ps₂, type, b₂⟩ k₂)
  | cases (typeName : Name) (resultType : Expr) (discr : FVarId) {alts₁ alts₂}
    : Alts.BorrowEq alts₁ alts₂
      → Code.BorrowEq (.cases ⟨typeName, resultType, discr, ⟨alts₁⟩⟩)
        (.cases ⟨typeName, resultType, discr, ⟨alts₂⟩⟩)
  | sset (x : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr) {k₁ k₂}
    : Code.BorrowEq k₁ k₂ → Code.BorrowEq (.sset x i offset y ty k₁) (.sset x i offset y ty k₂)
  | uset (x : FVarId) (i : Nat) (y : FVarId) {k₁ k₂}
    : Code.BorrowEq k₁ k₂ → Code.BorrowEq (.uset x i y k₁) (.uset x i y k₂)
  | return (x : FVarId) : Code.BorrowEq (.return x) (.return x)
  | returnValues (as : Array (Arg .impure)) : Code.BorrowEq (.returnValues as) (.returnValues as)
  | jmp (j : FVarId) (args : Array (Arg .impure)) : Code.BorrowEq (.jmp j args) (.jmp j args)
  | unreach (type : Expr) : Code.BorrowEq (.unreach type) (.unreach type)

/-- The alternatives of a `cases` are related pointwise by `Code.BorrowEq`. -/
inductive Alts.BorrowEq : List (Alt .impure) → List (Alt .impure) → Prop
  | nil : Alts.BorrowEq [] []
  | ctorAlt (info : CtorInfo) {k₁ k₂ alts₁ alts₂}
    : Code.BorrowEq k₁ k₂ → Alts.BorrowEq alts₁ alts₂
      → Alts.BorrowEq (.ctorAlt info k₁ :: alts₁) (.ctorAlt info k₂ :: alts₂)
  | default {k₁ k₂ alts₁ alts₂}
    : Code.BorrowEq k₁ k₂ → Alts.BorrowEq alts₁ alts₂
      → Alts.BorrowEq (.default k₁ :: alts₁) (.default k₂ :: alts₂)

end

def DeclValue.BorrowEq : DeclValue .impure → DeclValue .impure → Prop
  | .code c₁, .code c₂ => Code.BorrowEq c₁ c₂
  | .extern e₁, .extern e₂ => e₂ = e₁
  | _, _ => False

/--
The relation between an input declaration of `inferBorrow` and its output: `d₂` is `d₁` with the
borrow annotations of the parameters and join point parameters changed.
-/
structure Rel (d₁ d₂ : Decl .impure) : Prop where
  eq : d₂ = { d₁ with params := d₂.params, value := d₂.value }
  params : Params.BorrowEq d₁.params d₂.params
  value : DeclValue.BorrowEq d₁.value d₂.value

/-! ## The impure declaration store -/

/--
The store after the pass: the output declarations `out` and their signatures are saved, and the
entries of all other names are those of the store `sigs`, `decls` before the pass.
-/
structure Saved
    (sigs : Std.HashMap Name (Signature .impure)) (decls : Std.HashMap Name (Decl .impure))
    (out : Array (Decl .impure)) (s' : CompilerM.State)
    : Prop where
  sig : ∀ d ∈ out, s'.impureSigs[d.name]? = some d.toSignature
  decl : ∀ d ∈ out, s'.impureDecls[d.name]? = some d
  sigsFrame : ∀ n, (∀ d ∈ out, d.name ≠ n) → s'.impureSigs[n]? = sigs[n]?
  declsFrame : ∀ n, (∀ d ∈ out, d.name ≠ n) → s'.impureDecls[n]? = decls[n]?

/-! ## Statements -/

/--
On well-formed input without reference counting instructions, a successful run of `inferBorrow`
relates each input declaration to its output, saves the output in the impure declaration store, and
keeps the environment and the name generator.
-/
def PassSpec : Prop :=
  ∀ decls,
    Decls.WF decls → (∀ decl ∈ decls, Decl.NoRC decl)
      → ∀ env ngen sigs impureDecls,
        ⦃fun _ s => s.env = env ∧ s.ngen = ngen ∧ s.impureSigs = sigs ∧ s.impureDecls = impureDecls⦄
        inferBorrow.run decls
        ⦃
          fun r _ s' =>
            AlphaEqv.ListRel Rel decls.toList r.toList ∧ s'.env = env ∧ s'.ngen = ngen
              ∧ Saved sigs impureDecls r s';
          fun _ => True
        ⦄

end Lean.Compiler.LCNF.InferBorrowSpec
