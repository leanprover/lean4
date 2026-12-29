import Lean

/-!
Tests for the dependency rules of `Meta.letToHave` on hand-built terms: dependencies through the
values of `let`s, through sorts that need unfolding, through delayed-assigned metavariables, and a
tower of beta-redexes.
-/

open Lean Meta

/-- Prints the `nondep` flags of the outermost `let`/`have` telescope of `e`. -/
partial def flags (e : Expr) : List (Name × Bool) :=
  match e with
  | .letE n _ _ b nondep => (n, nondep) :: flags b
  | _ => []

/-!
`let x : Type := Nat; let y : Type := x; (fun (a : y) => a) 5`: checking the application unfolds
`y` and then `x`, so both remain `let`s.
-/
def transitive : Expr :=
  .letE `x (mkSort 1) (mkConst ``Nat)
    (.letE `y (mkSort 1) (.bvar 0)
      (mkApp (.lam `a (.bvar 0) (.bvar 0) .default) (mkNatLit 5)) false) false

/-- info: [(x, false), (y, false)] -/
#guard_msgs in
run_meta do logInfo m!"{flags (← letToHave transitive)}"

/--
The head `?d` of `?d z`, where `?d #[z] := ?p` is a delayed assignment and `z : type` is a local
hypothesis, or `let z : type := value` if `value?` is `some value`.
-/
def delayedMVar (type : Expr) (value? : Option Expr) : MetaM Expr := do
  let k (z : Expr) : MetaM Expr := do
    let p ← mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat)
    match ← mkLambdaFVars #[z] p (usedLetOnly := false) with
    | .lam _ _ b _ | .letE _ _ _ b _ => pure b.getAppFn
    | e => throwError "unexpected {e}"
  match value? with
  | some value => withLetDecl `z type value k
  | none => withLocalDeclD `z type k

/-! `let x : Nat := 1; ?d x`: `x` remains a `let` only if `?d` passes it to a `let` of `?p`. -/

/-- info: [(x, true)] -/
#guard_msgs in
run_meta do
  let d ← delayedMVar (mkConst ``Nat) none
  logInfo m!"{flags (← letToHave (.letE `x (mkConst ``Nat) (mkNatLit 1) (mkApp d (.bvar 0)) false))}"

/-- info: [(x, false)] -/
#guard_msgs in
run_meta do
  let d ← delayedMVar (mkConst ``Nat) (mkNatLit 0)
  logInfo m!"{flags (← letToHave (.letE `x (mkConst ``Nat) (mkNatLit 1) (mkApp d (.bvar 0)) false))}"

/-!
`let x : Type := Nat; let y : Type := x; ?d y`, where `?d` passes `y` to `let z : Type := Nat`:
an assignment `?p := (fun a : z => 0) 5` unfolds `z`, then `y`, then `x`, so both remain `let`s.
-/

/-- info: [(x, false), (y, false)] -/
#guard_msgs in
run_meta do
  let d ← delayedMVar (mkSort 1) (mkConst ``Nat)
  let e := Expr.letE `x (mkSort 1) (mkConst ``Nat)
    (.letE `y (mkSort 1) (.bvar 0) (mkApp d (.bvar 0)) false) false
  logInfo m!"{flags (← letToHave e)}"

/-!
`let x := true; fun (_ : G x) => True`, where `G x : H x` is a sort only after unfolding `x` and the
irreducible `H`.
-/

def H : Bool → Type 1 := fun b => match b with | true => Type | false => Type
axiom G : (b : Bool) → H b

/-- info: [(x, false)] -/
#guard_msgs in
run_meta do
  let e := Expr.letE `x (mkConst ``Bool) (mkConst ``Bool.true)
    (.lam `y (mkApp (mkConst ``G) (.bvar 0)) (mkConst ``True) .default) false
  setReducibilityStatus ``H .irreducible
  logInfo m!"{flags (← letToHave e)}"

/-! `let x := 0; (fun y₁ => (fun y₂ => … x …) 0) 0`, a tower of 300 beta-redexes. -/

/-- info: [(x, true)] -/
#guard_msgs in
run_meta do
  let n := 300
  let e := (List.range n).foldl (init := Expr.bvar n) fun e _ =>
    mkApp (.lam `y (mkConst ``Nat) e .default) (mkNatLit 0)
  logInfo m!"{flags (← letToHave (.letE `x (mkConst ``Nat) (mkNatLit 0) e false))}"
