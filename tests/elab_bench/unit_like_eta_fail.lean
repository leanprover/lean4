import Lean

/-!
Benchmarks the kernel's unit-like eta check on failing definitional equality checks.

The theorem compares `c (p i a)` with `c (p i b)` for many `i`. The kernel first compares the
arguments `p i a` and `p i b`, which fails, and then unfolds `c`. After each failing comparison it
checks whether the type `T` is unit-like. The field `app` of `T` is a function into a structure
with a field of type `Chain d i → Chain d (i + 1)`, and seeing that `Chain d (i + 1)` is not
unit-like takes `d` unfoldings under a fresh free variable for `i`.

Distilled from the slowdown of Mathlib's `ModuleCat.Sheaf.PushforwardContinuous` after #16896.
-/

open Lean Meta

set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive N where
  | O : N
  | S : N → N

/-- `Chain d i` unfolds to `Fin (i + 1)` in `d` steps. -/
noncomputable def Chain (d : N) (i : Nat) : Type :=
  N.rec (motive := fun _ => Nat → Type) (fun i => Fin (i + 1)) (fun _ ih => ih) d i

structure Hom (A B : Type) where
  toFun : A → B

structure Wrap (A B : Type) where
  hom : Hom A B

structure T (d : N) where
  app : ∀ i : Nat, Wrap (Chain d i) (Chain d (i + 1))
  nat : True

def c {d : N} (_ : T d) : Nat := 0

run_meta do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let n := if bench then 20000 else 1000
  let depth := 200
  let d := (List.range depth).foldl (fun e _ => mkApp (mkConst ``N.S) e) (mkConst ``N.O)
  let ty := mkApp (mkConst ``T) d
  let pTy ← mkArrow (mkConst ``Nat) (← mkArrow ty ty)
  withLocalDeclD `p pTy fun p => withLocalDeclD `a ty fun a => withLocalDeclD `b ty fun b => do
    let side (x : Expr) : Expr := Id.run do
      let mut e := mkNatLit 0
      for i in [:n] do
        e := mkApp2 (mkConst ``Nat.add) e (mkApp2 (mkConst ``c) d (mkApp2 p (mkNatLit i) x))
      return e
    let lhs := side a
    let type ← mkForallFVars #[p, a, b] (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs (side b))
    let value ← mkLambdaFVars #[p, a, b] (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs)
    addDecl (.thmDecl { name := `unit_like_eta_fail, levelParams := [], type, value })
