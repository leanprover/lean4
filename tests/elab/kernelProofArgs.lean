module
import Lean

/-!
Check that the kernel does not compare the types of two proofs when it compares the arguments of two
applications, and that it still compares all the arguments that are not proofs.
-/

open Lean Meta

def slow1 : Nat → Nat
  | 0 => 0
  | n+1 => slow1 n + 1

def slow2 : Nat → Nat
  | 0 => 0
  | n+1 => 1 + slow2 n

axiom c (n : Nat) (h : n = 300) : Nat
axiom p1 : slow1 300 = 300
axiom p2 : slow2 300 = 300

noncomputable def viaSlow1 : Nat := c (slow1 300) p1

/-- Checks `lhs = rhs := Eq.refl lhs` at type `α : Type` with the kernel. -/
def kernelRfl (env : Kernel.Environment) (α lhs rhs : Expr) (maxHeartbeats : USize := 0) :
    Except Kernel.Exception Kernel.Environment :=
  env.addDeclCore maxHeartbeats 0 (.thmDecl {
    name := `kernelProofArgsTest, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) α lhs rhs
    value := mkApp2 (mkConst ``Eq.refl [1]) α lhs }) none

/-!
`viaSlow1` and `viaSlow2` unfold to `c (slow1 300) p1` and `c (slow1 300) p2`. Comparing `p1` with `p2`
compares their types `slow1 300 = 300` and `slow2 300 = 300`, which evaluates both functions.
-/
run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let .defnInfo info ← getConstInfo ``viaSlow1 | unreachable!
  let n := info.value.appFn!.appArg!
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.defnDecl {
    name := `viaSlow2, levelParams := [], type := nat, hints := info.hints, safety := .safe
    value := mkApp2 (mkConst ``c) n (mkConst ``p2) }) none
  let .ok _ := kernelRfl env nat (mkConst ``viaSlow1) (mkConst `viaSlow2) (maxHeartbeats := 1000)
    | throwError "the kernel compared the types of two proofs"

axiom g (n : Nat) (h : n = n) (m : Nat) : Nat
axiom pred (p : Nat → Prop) (n : Nat) (h : p n) (m : Nat) : Nat
axiom poly.{u} (α : Sort u) (x : α) : Nat
axiom family (T : Nat → Type) (n : Nat) (x : T n) : Nat
axiom wrapped (h : optParam (0 = 0) rfl) (m : Nat) : Nat
axiom q1 : 0 = 0
axiom q2 : 0 = 0
axiom r1 : 1 = 1
axiom r2 : 2 = 2

def regular (n : Nat) (h : n = n) (m : Nat) : Nat :=
  match n with
  | 0 => m
  | _ + 1 => 0

def proofFirst (_h : 0 = 0) (m : Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => k

def regularId (α : Type) (_h : 0 = 0) (x : α) : α := x
axiom fn : Nat → Nat

/-! Propositions and types headed by a variable bound by an enclosing binder, or by the domain itself. -/
axiom outer (p : Nat → Prop) (T : Nat → Type) (h : ∀ n, p n) (x : ∀ n, T n) (m : Nat) : Nat
axiom outerNext (T : Nat → Type) (p : Nat → Prop) (x : T 0) (m : Nat) : Nat
axiom own (h : ∀ (p : Nat → Prop), p 0 → p 0) (x : ∀ (A : Nat → Type), A 0 → A 0) (m : Nat) : Nat
axiom ownNext (x : ∀ (A : Nat → Type) (_ : Nat → Prop), A 0 → A 0) (m : Nat) : Nat
axiom hp1 : ∀ n : Nat, n = n
axiom hp2 : ∀ n : Nat, n = n
axiom ho1 : ∀ (p : Nat → Prop), p 0 → p 0
axiom ho2 : ∀ (p : Nat → Prop), p 0 → p 0
axiom xo1 : ∀ (A : Nat → Type), A 0 → A 0
axiom xo2 : ∀ (A : Nat → Type), A 0 → A 0
axiom xn1 : ∀ (A : Nat → Type) (_ : Nat → Prop), A 0 → A 0
axiom xn2 : ∀ (A : Nat → Type) (_ : Nat → Prop), A 0 → A 0

/-! `IM.{u, v}` is a proposition if and only if `v` is zero. -/
axiom IM.{u, v} : Sort (imax u v)
axiom useIM.{u, v} (x : IM.{u, v}) (m : Nat) : Nat
axiom useIM01 (x : IM.{0, 1}) (m : Nat) : Nat
axiom useIM10 (x : IM.{1, 0}) (m : Nat) : Nat
axiom im01a : IM.{0, 1}
axiom im01b : IM.{0, 1}
axiom im10a : IM.{1, 0}
axiom im10b : IM.{1, 0}

def FnType : Type := Nat → Nat
axiom over (h : 0 = 0) : FnType

run_meta do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let lit := mkRawNatLit
  let q1 := mkConst ``q1
  let q2 := mkConst ``q2
  let r1 := mkConst ``r1
  let r2 := mkConst ``r2
  let eq00 := mkApp3 (mkConst ``Eq [1]) nat (lit 0) (lit 0)
  -- `wide` has proofs at the positions 0 and 63, and natural numbers at the other 64 positions.
  let mut wideType := nat
  for i in [0:66] do
    let i := 65 - i
    wideType := mkForall `x .default (if i == 0 || i == 63 then eq00 else nat) wideType
  let env ← ofExceptKernelException <| env.addDeclCore 0 0 (.axiomDecl {
    name := `wide, levelParams := [], type := wideType, isUnsafe := false }) none
  let accept (α lhs rhs : Expr) : MetaM Unit := do
    discard <| ofExceptKernelException (kernelRfl env α lhs rhs)
  let reject (α lhs rhs : Expr) : MetaM Unit := do
    let .error (.declTypeMismatch ..) := kernelRfl env α lhs rhs
      | throwError "the kernel accepted{indentExpr lhs}\n=\n{indentExpr rhs}"
  -- The argument after a proof is compared, and so is the one before it.
  let g := mkConst ``g
  accept nat (mkApp3 g (lit 0) q1 (lit 1)) (mkApp3 g (lit 0) q2 (lit 1))
  reject nat (mkApp3 g (lit 0) q1 (lit 1)) (mkApp3 g (lit 0) q2 (lit 2))
  reject nat (mkApp3 g (lit 0) q1 (lit 1)) (mkApp3 g (lit 1) r1 (lit 1))
  -- The same holds for partial applications.
  let natToNat := mkForall `m .default nat nat
  accept natToNat (mkApp2 g (lit 0) q1) (mkApp2 g (lit 0) q2)
  reject natToNat (mkApp2 g (lit 0) q1) (mkApp2 g (lit 1) r1)
  -- An argument that the type of the constant does not mention is compared.
  let over := mkConst ``over
  accept nat (mkApp2 over q1 (lit 1)) (mkApp2 over q2 (lit 1))
  reject nat (mkApp2 over q1 (lit 1)) (mkApp2 over q2 (lit 2))
  -- All the other arguments of an application with many arguments are compared.
  let wide (proof0 proof63 : Expr) (changed : Nat) : Expr := Id.run do
    let mut e := mkConst `wide
    for i in [0:66] do
      e := mkApp e (if i == 0 then proof0 else if i == 63 then proof63 else lit (if i == changed then 1 else 0))
    return e
  accept nat (wide q1 q1 0) (wide q2 q2 0)
  for changed in [1, 62, 64, 65] do
    reject nat (wide q1 q1 0) (wide q2 q2 changed)
  -- A proof of a proposition headed by a bound predicate.
  let pred := mkConst ``pred
  let p := mkLambda `n .default nat eq00
  accept nat (mkApp4 pred p (lit 0) q1 (lit 1)) (mkApp4 pred p (lit 0) q2 (lit 1))
  reject nat (mkApp4 pred p (lit 0) q1 (lit 1)) (mkApp4 pred p (lit 1) q1 (lit 1))
  reject nat (mkApp4 pred p (lit 0) q1 (lit 1)) (mkApp4 pred p (lit 0) q2 (lit 2))
  -- `h : ∀ n, p n` is a proof, and `x : ∀ n, T n` is not.
  let outer := mkConst ``outer
  let pn := mkLambda `n .default nat (mkApp3 (mkConst ``Eq [1]) nat (mkBVar 0) (mkBVar 0))
  let T := mkLambda `n .default nat nat
  let x0 := mkLambda `n .default nat (lit 0)
  let x1 := mkLambda `n .default nat (lit 1)
  accept nat (mkApp5 outer pn T (mkConst ``hp1) x0 (lit 1)) (mkApp5 outer pn T (mkConst ``hp2) x0 (lit 1))
  reject nat (mkApp5 outer pn T (mkConst ``hp1) x0 (lit 1)) (mkApp5 outer pn T (mkConst ``hp2) x1 (lit 1))
  reject nat (mkApp5 outer pn T (mkConst ``hp1) x0 (lit 1)) (mkApp5 outer pn T (mkConst ``hp2) x0 (lit 2))
  -- `x : T 0` is not a proof, although the binder after `T` is a predicate.
  let outerNext := mkConst ``outerNext
  accept nat (mkApp4 outerNext T pn (lit 0) (lit 1)) (mkApp4 outerNext T pn (lit 0) (lit 1))
  reject nat (mkApp4 outerNext T pn (lit 0) (lit 1)) (mkApp4 outerNext T pn (lit 1) (lit 1))
  -- The same when the predicate and the family are bound by the domains themselves.
  let own := mkConst ``own
  accept nat (mkApp3 own (mkConst ``ho1) (mkConst ``xo1) (lit 1)) (mkApp3 own (mkConst ``ho2) (mkConst ``xo1) (lit 1))
  reject nat (mkApp3 own (mkConst ``ho1) (mkConst ``xo1) (lit 1)) (mkApp3 own (mkConst ``ho2) (mkConst ``xo2) (lit 1))
  reject nat (mkApp3 own (mkConst ``ho1) (mkConst ``xo1) (lit 1)) (mkApp3 own (mkConst ``ho2) (mkConst ``xo1) (lit 2))
  let ownNext := mkConst ``ownNext
  accept nat (mkApp2 ownNext (mkConst ``xn1) (lit 1)) (mkApp2 ownNext (mkConst ``xn1) (lit 1))
  reject nat (mkApp2 ownNext (mkConst ``xn1) (lit 1)) (mkApp2 ownNext (mkConst ``xn2) (lit 1))
  -- Whether `x : α` is a proof depends on the universe level. Data is compared.
  let poly0 := fun x => mkApp2 (mkConst ``poly [0]) eq00 x
  let poly1 := fun n => mkApp2 (mkConst ``poly [1]) nat (lit n)
  accept nat (poly0 q1) (poly0 q2)
  reject nat (poly1 0) (poly1 1)
  -- Both universe levels in the same declaration.
  let natNat := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let pair := mkApp2 (mkConst ``Prod.mk [0, 0]) nat nat
  accept natNat (mkApp2 pair (poly0 q1) (poly1 0)) (mkApp2 pair (poly0 q2) (poly1 0))
  reject natNat (mkApp2 pair (poly0 q1) (poly1 0)) (mkApp2 pair (poly0 q2) (poly1 1))
  -- `IM.{u, v}` is a proposition only for some universe levels.
  let im01a := mkConst ``im01a
  let im01b := mkConst ``im01b
  let im10a := mkConst ``im10a
  let im10b := mkConst ``im10b
  reject nat (mkApp2 (mkConst ``useIM [0, 1]) im01a (lit 1)) (mkApp2 (mkConst ``useIM [0, 1]) im01b (lit 1))
  accept nat (mkApp2 (mkConst ``useIM [1, 0]) im10a (lit 1)) (mkApp2 (mkConst ``useIM [1, 0]) im10b (lit 1))
  reject nat (mkApp2 (mkConst ``useIM [1, 0]) im10a (lit 1)) (mkApp2 (mkConst ``useIM [1, 0]) im10b (lit 2))
  reject nat (mkApp2 (mkConst ``useIM01) im01a (lit 1)) (mkApp2 (mkConst ``useIM01) im01b (lit 1))
  accept nat (mkApp2 (mkConst ``useIM10) im10a (lit 1)) (mkApp2 (mkConst ``useIM10) im10b (lit 1))
  reject nat (mkApp2 (mkConst ``useIM10) im10a (lit 1)) (mkApp2 (mkConst ``useIM10) im10b (lit 2))
  -- The type of `x : T n` is not a proposition.
  let family := mkConst ``family
  reject nat (mkApp3 family T (lit 0) (lit 0)) (mkApp3 family T (lit 0) (lit 1))
  -- `optParam.{0} (0 = 0) rfl` is a proposition because its universe level is zero.
  let wrapped := mkConst ``wrapped
  accept nat (mkApp2 wrapped q1 (lit 1)) (mkApp2 wrapped q2 (lit 1))
  reject nat (mkApp2 wrapped q1 (lit 1)) (mkApp2 wrapped q2 (lit 2))
  -- Applications of a definition are compared in the same way before it is unfolded.
  let regular := mkConst ``regular
  accept nat (mkApp3 regular (lit 0) q1 (lit 1)) (mkApp3 regular (lit 0) q2 (lit 1))
  reject nat (mkApp3 regular (lit 0) q1 (lit 1)) (mkApp3 regular (lit 0) q2 (lit 2))
  let proofFirst := mkConst ``proofFirst
  accept nat (mkApp2 proofFirst q1 (lit 5)) (mkApp2 proofFirst q2 (lit 5))
  reject nat (mkApp2 proofFirst q1 (lit 5)) (mkApp2 proofFirst q2 (lit 6))
  reject nat (mkApp2 proofFirst q1 (lit 5)) (mkApp2 proofFirst q1 (lit 6))
  -- Unfolding decides when the arguments that are not proofs differ.
  accept nat (mkApp3 regular (lit 1) r1 (lit 1)) (mkApp3 regular (lit 2) r2 (lit 2))
  -- Applications of the same regular definition with different numbers of arguments.
  let regularId := mkConst ``regularId
  let fn := mkConst ``fn
  accept nat (mkApp4 regularId natToNat q1 fn (lit 0)) (mkApp3 regularId nat q2 (mkApp fn (lit 0)))
  reject nat (mkApp4 regularId natToNat q1 fn (lit 0)) (mkApp3 regularId nat q2 (mkApp fn (lit 1)))
