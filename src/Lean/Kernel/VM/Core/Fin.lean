/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Binary
import all Lean.Kernel.VM.Core.Ternary
import all Lean.Kernel.VM.Core.Prefix
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.FinDivision
import all Lean.Kernel.VM.Refinement.FinSucc
import all Lean.Kernel.VM.Refinement.Finite
import all Lean.Kernel.VM.Refinement.IntegerEq
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.Modular
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Natural
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Refinement.WordArithmetic
import all Lean.Kernel.VM.Refinement.WordComparison
import all Lean.Kernel.VM.Refinement.Wrapper
import all Lean.Kernel.VM.Refinement.WrapperCode
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Scalar
import all Lean.Kernel.VM.Symbolic

/-! Emit erased scalar wrappers, modular arithmetic, and comparisons. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

variable {env : Decls} {Γ : List Slot}

def wrap (next : Lower env) (e : @& Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  let .const name _ := e.getAppFn | none
  let some (arity, _) := Scalar.identityArg? name | none
  guard (e.getAppNumArgs == arity)
  let a ← Wrapper.payload e
  let x ← next Γ a.arg ds
  match hx : x.data? with
  | none => none
  | some ty =>
    if let some l := Wrapper.layerOf name then
      if ok : Wrapper.construct (context env) l a.pat then
        return .scalar x.decls x.code (.wrap l ty) x.grows fun p view h =>
          NatCode.retype (by
            intro ρ v hv
            obtain ⟨σ, cl, input, output⟩ := a.valid ρ
            rw [← output]
            exact Wrapper.construct_sound (c := contextAt env p) (L := l) (p := a.pat) ok cl
              (input.symm ▸ hv)) (x.data hx p view h)
      else none
    else
      let ⟨out, cast⟩ ← a.retypeAt (context env) ty
      return .scalar x.decls x.code out x.grows fun p view h =>
        NatCode.retype (cast (some p)) (x.data hx p view h)

def finNumeral (nums : Option (PLift (Numerals env))) (next : Lower env)
    (e : @& Expr) (ds : DeclBuffer env) :
    Option (Output env Γ e ds) := do
  let shape ← Finite.finArgs e
  let ⟨cast⟩ ← Finite.finSource (context env) shape
  if let some ⟨std⟩ := nums then
    if let some ⟨m,hm,left⟩ := Prefix.number std shape.a then
      if let some ⟨n,_,right⟩ := Prefix.number std shape.b then
        if m < 2^63 && n < 2^63 then
          return .scalar ds (.lit (.natVal (m%n))) (.wrap Wrapper.fin .nat) .refl fun p _ _ => by
            apply NatCode.ofSucc
            intro vs ρ limit slots d s valid
            rw [eval.eq_def]
            apply Realizes.tick
            intro _
            have small := bounded_of_le hm (Nat.mod_le m n)
            have result : Returns (context env) (ρ.read (mkApp2 (mkConst ``Nat.mod) shape.a shape.b))
                [] (.nat (m%n)) :=
              Returns.binary (op := fun a b => Spec.numeral (context env).limit (a%b))
                rfl (left ρ) (right ρ) (numeral_ok limit small)
            exact ⟨cast ρ _ (.inl ⟨_,rfl,small,result⟩),valid⟩
  let x ← next Γ (mkApp2 (mkConst ``Nat.mod) shape.a shape.b) ds
  if ok : x.data? = some .nat then
    return .scalar x.decls x.code (.wrap Wrapper.fin .nat) x.grows fun p view h =>
      NatCode.retype (by intro ρ v hv; exact cast ρ v hv) (x.data ok p view h)
  else none

def divide (next : Lower env) (key : Name) (n a b : Expr) :
    Option (Emitter env (.app (.app (.app (.const key []) n) a) b)) := do
  let ⟨(op,wrapped), impl⟩ ← FinDivision.ofKey key
  let ⟨ok⟩ ← FinDivision.check (context env) key op wrapped
  return fun Γ ds => do
    let x ← next Γ a ds
    let y ← next Γ b x.decls
    if h : x.data? = some FinDivision.ty ∧ y.data? = some (FinDivision.input wrapped) then
      return .call key _ impl #[.erased,x.code,y.code] FinDivision.ty y.decls
        (x.grows.trans y.grows) fun p view keep link =>
          FinDivision.code (op := op) (wrapped := wrapped) ok ⟨link.bound,implements link⟩
            (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
    else none

-- Check once with an abstract width. The actual width is still evaluated at each call.
def modular (env : Decls) (key : Name) : Thunk (Option (WidthRule env key)) :=
    Thunk.mk fun _ => do
  let ⟨(op,m), impl⟩ ← Word.Arithmetic.ofKey key
  let f := Expr.app (.const key []) (.bvar 0)
  if ok : op.check m (context env) (operator 0 (.bvar 0)) (Word.operands f) then
    return ⟨_,impl,m.ty,m.ty,m.ty,by
      intro p Γ i x y z n a b link w l r
      refine Word.Arithmetic.codeWith (op := op) (m := m) ?_ link w l r
      intro ρ t v u s₀ s₁ s₂ limit ht hv hu
      let bind (σ : Locals) (e : Expr) := σ.push (ρ.read e) (ρ.read_closed e)
      let η := bind (bind (bind .empty b) a) n
      exact Word.Arithmetic.result (op := op) (m := m) (f := f) (n := .bvar 0)
        (l := .bvar 1) (r := .bvar 2) η (by cases m <;> cases op <;> exact ok) limit ht hv hu⟩
  else none

structure ComparisonRule (env : Decls) (key : Name) where
  layers : List Wrapper.Layer
  rel : Natural.Relation
  impl : builtin? key = some (.ternary 6 (fun _ => rel.compare))
  test : Unsigned.Comparison (context env) layers rel (Unsigned.comparisonPrefix key)

def comparisonRule (env : Decls) (key : Name) :
    Thunk (Option (ComparisonRule env key)) := Thunk.mk fun _ => do
  let ⟨(ls,r), impl⟩ ← Unsigned.ternaryCompare? key
  return ⟨ls,r,impl,← Unsigned.comparison (context env) ls r (Unsigned.comparisonPrefix key)⟩

structure FinChecks (env : Decls) where
  succ : Thunk (Option (PLift (FinSucc.Rules (context env)))) :=
    Thunk.mk fun _ => FinSucc.check (context env)
  eqFin : Thunk (Option (ComparisonRule env ``instDecidableEqFin)) := comparisonRule env _
  eqVec : Thunk (Option (ComparisonRule env ``instDecidableEqBitVec)) := comparisonRule env _
  decEq : Thunk (Option (ComparisonRule env ``BitVec.decEq)) := comparisonRule env _
  lt : Thunk (Option (ComparisonRule env ``Fin.decLt)) := comparisonRule env _
  le : Thunk (Option (ComparisonRule env ``Fin.decLe)) := comparisonRule env _
  finAdd : Thunk (Option (WidthRule env ``Fin.add)) := modular env _
  finSub : Thunk (Option (WidthRule env ``Fin.sub)) := modular env _
  finMul : Thunk (Option (WidthRule env ``Fin.mul)) := modular env _
  bvAdd : Thunk (Option (WidthRule env ``BitVec.add)) := modular env _
  bvSub : Thunk (Option (WidthRule env ``BitVec.sub)) := modular env _
  bvMul : Thunk (Option (WidthRule env ``BitVec.mul)) := modular env _

def FinChecks.modular (lib : FinChecks env) : (key : Name) → Option (WidthRule env key)
  | ``Fin.add => lib.finAdd.get
  | ``Fin.sub => lib.finSub.get
  | ``Fin.mul => lib.finMul.get
  | ``BitVec.add => lib.bvAdd.get
  | ``BitVec.sub => lib.bvSub.get
  | ``BitVec.mul => lib.bvMul.get
  | _ => none

def FinChecks.comparison (lib : FinChecks env) : (key : Name) → Option (ComparisonRule env key)
  | ``instDecidableEqFin => lib.eqFin.get
  | ``instDecidableEqBitVec => lib.eqVec.get
  | ``BitVec.decEq => lib.decEq.get
  | ``Fin.decLt => lib.lt.get
  | ``Fin.decLe => lib.le.get
  | _ => none

def compareWrapped (lib : FinChecks env) (next : Lower env) (key : Name) (n a b : Expr) :
    Option (Emitter env (.app (.app (.app (.const key []) n) a) b)) := do
  let ⟨ls,r,impl,ok⟩ ← lib.comparison key
  return fun Γ ds => do
    let x ← next Γ a ds
    let y ← next Γ b x.decls
    if h : x.data? = some (Wrapper.scalarStack ls .nat) ∧ y.data? = some (Wrapper.scalarStack ls .nat) then
      return .typedBinary key _ impl x.code y.code Integer.decision y.decls
        (x.grows.trans y.grows) fun p view keep link =>
          Unsigned.codeWrapped (r := r) (layers := ls) (pat := Unsigned.comparisonPrefix key)
            (fun ρ => ⟨_, inst_closed ρ a b n, rfl, rfl, rfl⟩)
            ⟨_,_,ok.view,ok.closed,⟨_,_,ok.test.head,ok.test.left,ok.test.right⟩⟩
            link (x.data h.1 p view (y.grows.trans keep)) (y.data h.2 p view keep)
    else none

def selectFin (next : Lower env) (e : @& Expr) (lib : FinChecks env := {}) :
    Option (Emitter env e) := do
  match (dependent := true) e with
  | .app (.app (.const ``Fin.succ []) _n) a =>
    let ⟨ok⟩ ← lib.succ.get
    return fun Γ ds => do
      let x ← next Γ a ds
      if h : x.data? = some FinSucc.finTy then
        return .call ``Fin.succ (.binary FinSucc.op) rfl #[.erased,x.code] FinSucc.finTy x.decls
          x.grows fun p view keep link =>
            FinSucc.code (ty := .erased) ok link.bound (implements link) .erased (x.data h p view keep)
      else none
  | .app (.app (.app (.const key []) n) a) b =>
    if let some op := lib.modular key then
      return fun _ ds => op.emit next n a b ds
    compareWrapped lib next key n a b <|> divide next key n a b
  | _ => none

def lowerWrapped (next : Lower env)
    (nums : Option (PLift (Numerals env)))
    (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) : Option (Output env Γ e ds) :=
  finNumeral nums next e ds <|> wrap next e ds

end Lean.Kernel.VM.Core
