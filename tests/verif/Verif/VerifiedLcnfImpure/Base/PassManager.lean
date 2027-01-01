module

public import Verif.VerifiedLcnfImpure.Base.CompilerM

/-!
The subset of `Lean.Compiler.LCNF.PassManager` used by the translated passes, over the replacement
`CompilerM`.
-/

@[expose] public section

namespace Lean.Compiler.LCNF

def Phase.toNat : Phase → Nat
  | .base => 0
  | .mono => 1
  | .impure => 2

instance : LT Phase where
  lt l r := l.toNat < r.toNat

instance : LE Phase where
  le l r := l.toNat ≤ r.toNat

instance {p1 p2 : Phase} : Decidable (p1 < p2) := Nat.decLt p1.toNat p2.toNat
instance {p1 p2 : Phase} : Decidable (p1 ≤ p2) := Nat.decLe p1.toNat p2.toNat

@[simp] theorem Phase.le_refl (p : Phase) : p ≤ p := by
  cases p <;> decide

structure Pass where
  occurrence : Nat := 0
  phase : Phase
  phaseOut : Phase := phase
  phaseInv : phaseOut ≥ phase := by simp +arith +decide
  shouldAlwaysRunCheck : Bool := false
  name : Name
  run : Array (Decl phase.toPurity) → CompilerM (Array (Decl phaseOut.toPurity))

instance : Inhabited Pass where
  default := { phase := .base, name := default, run := fun decls => return decls }

def checkSystem (_moduleName : String) : CompilerM Unit :=
  return ()

namespace Pass

def mkPerDeclaration (name : Name) (phase : Phase)
    (run : Decl phase.toPurity → CompilerM (Decl phase.toPurity)) (occurrence : Nat := 0) : Pass where
  occurrence := occurrence
  phase := phase
  name := name
  run := fun xs => xs.mapM fun decl => do checkSystem "LCNF compiler"; run decl

end Pass

end Lean.Compiler.LCNF
