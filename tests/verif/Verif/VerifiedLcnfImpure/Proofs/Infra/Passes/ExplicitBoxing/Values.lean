module

public import Verif.VerifiedLcnfImpure.Proofs.Infra.Semantics.Impure.Lemmas

/-!
Constructor values (`Impure.Val.IsCtor`): the values that `sset` and `uset` update, which literals are
not.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Sem

open Impure

def Impure.Val.IsCtor : Val → Prop
  | .ctor .. => True
  | _ => False

theorem Impure.Val.setUSize?_isCtor {v y v' : Val} {i : Nat} (h : v.setUSize? i y = some v')
    : Val.IsCtor v := by
  unfold Val.setUSize? at h
  split at h <;> simp_all [Val.IsCtor]

theorem Impure.Val.setScalar?_isCtor
    {v y v' : Val} {n off : Nat} {t : ScalarTy} (h : v.setScalar? n off t y = some v')
    : Val.IsCtor v := by
  unfold Val.setScalar? at h
  split at h <;> simp_all [Val.IsCtor]

theorem Impure.Val.ofLit_not_isCtor (l : LitValue) : ¬ Val.IsCtor (Val.ofLit l) := by
  cases l <;> simp [Val.ofLit, Val.IsCtor]

end Lean.Compiler.LCNF.Sem
