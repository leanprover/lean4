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
  let e := Expr.letE `x (mkConst ``Nat) (mkNatLit 1) (mkApp d (.bvar 0)) false
  logInfo m!"{flags (← letToHave e)}"

/-- info: [(x, false)] -/
#guard_msgs in
run_meta do
  let d ← delayedMVar (mkConst ``Nat) (mkNatLit 0)
  let e := Expr.letE `x (mkConst ``Nat) (mkNatLit 1) (mkApp d (.bvar 0)) false
  logInfo m!"{flags (← letToHave e)}"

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

/-!
`let a := 0; Nat.add (let x : Type := Nat; T x) (let y : Type := Nat; T y)` with
`T z = have w₀ := a; have w₁ := 0; …; have w₆₃ := 0; (fun b : z => 0) 0`: the two copies of `T` are
equal terms in bound-variable form under different `let`s, and both `let`s remain `let`s.
-/

/-- info: [(x, false), (y, false)] -/
#guard_msgs in
run_meta do
  let nat := mkConst ``Nat
  let n := 64
  let leaf := mkApp (.lam `b (.bvar n) (mkNatLit 0) .default) (mkNatLit 0)
  let body := (List.range n).foldl (init := leaf) fun e k =>
    .letE `w nat (if k == n - 1 then .bvar 1 else mkNatLit 0) e true
  let e := Expr.letE `a nat (mkNatLit 0)
    (mkApp2 (mkConst ``Nat.add) (.letE `x (mkSort 1) nat body false)
      (.letE `y (mkSort 1) nat body false)) false
  let .letE _ _ _ (.app (.app _ x) y) _ ← letToHave e | throwError "unexpected result"
  logInfo m!"{(flags x).take 1 ++ (flags y).take 1}"

/-- The head `?d` of a delayed assignment `?d #[a, b] := ?p`, where `b : Type := Nat` is a `let`. -/
def delayedAB : MetaM Expr := do
  let p ← withLocalDeclD `a (mkConst ``Nat) fun a =>
    withLetDecl `b (mkSort 1) (mkConst ``Nat) fun b => do
      let p ← mkFreshExprSyntheticOpaqueMVar (mkConst ``Nat)
      mkLambdaFVars #[a, b] p (usedLetOnly := false)
  let .lam _ _ (.letE _ _ _ d _) _ := p | throwError "unexpected {p}"
  return d.getAppFn

/-!
`let x : Type := Nat; (fun g => g x) (?d 0)`: after beta-reduction `?d` receives `x` for `b`, so `x`
remains a `let`.
-/

/-- info: [(x, false)] -/
#guard_msgs in
run_meta do
  let gType := mkForall `b .default (mkSort 1) (mkConst ``Nat)
  let g := Expr.lam `g gType (mkApp (.bvar 0) (.bvar 1)) .default
  let arg := mkApp (← delayedAB) (mkNatLit 0)
  let e := Expr.letE `x (mkSort 1) (mkConst ``Nat) (mkApp g arg) false
  logInfo m!"{flags (← letToHave e)}"

/-!
`let x : Type := Nat; (fun g => let y : Type := Nat; g y) (?d 0)`: after beta-reduction `?d`
receives `y` for `b`, so `y` remains a `let`.
-/

/-- info: [(x, false), (y, false)] -/
#guard_msgs in
run_meta do
  let gType := mkForall `b .default (mkSort 1) (mkConst ``Nat)
  let g := Expr.lam `g gType
    (.letE `y (mkSort 1) (mkConst ``Nat) (mkApp (.bvar 1) (.bvar 0)) false) .default
  let arg := mkApp (← delayedAB) (mkNatLit 0)
  let e := Expr.letE `x (mkSort 1) (mkConst ``Nat) (mkApp g arg) false
  let r ← letToHave e
  let .letE _ _ _ (.app (.lam _ _ y _) _) _ := r | throwError "unexpected {r}"
  logInfo m!"{flags r ++ flags y}"

/-!
`let x := 0; let h : x = x := (let y := x; have w₁ := 0; …; have wₘ := 0; Eq.refl y); h` for
`m = 63` and `m = 64`: the reference to `y` crosses 63 binders.
-/

/-- `let x := 0; let h : x = x := (let y := x; have w₁ := 0; …; have wₘ := 0; Eq.refl y); h`. -/
def deepRefl (m : Nat) : Expr :=
  let nat := mkConst ``Nat
  let leaf := mkApp2 (mkConst ``Eq.refl [1]) nat (.bvar m)
  let v := Expr.letE `y nat (.bvar 0)
    ((List.range m).foldl (init := leaf) fun e _ => .letE `w nat (mkNatLit 0) e true) false
  let ty := mkApp3 (mkConst ``Eq [1]) nat (.bvar 0) (.bvar 0)
  .letE `x nat (mkNatLit 0) (.letE `h ty v (.bvar 0) false) false

/-- info: [(x, true), (h, true)] [(x, true), (h, true)] -/
#guard_msgs in
run_meta do
  let r₁ ← letToHave (deepRefl 63)
  let r₂ ← letToHave (deepRefl 64)
  check r₁; check r₂
  logInfo m!"{flags r₁} {flags r₂}"

/-!
`let z := 5; @id (∀ y₁ … yₙ : Nat, Fin (z + 1)) (let x := z; @id (∀ y₁ … yₙ : Nat, Fin (x + 1))
(fun y₁ … yₙ => Fin.last x))` for `n = 63` and `n = 64`: the type of the inner `let` body
references `x` under `n` binders.
-/

/-- The term above. -/
def deepId (n : Nat) : Expr :=
  let nat := mkConst ``Nat
  let pis (b : Expr) := Nat.iterate (fun e => .forallE `y nat e .default) n b
  let lams (b : Expr) := Nat.iterate (fun e => .lam `y nat e .default) n b
  let finSucc (x : Expr) := mkApp (mkConst ``Fin) (mkNatSucc x)
  let idE (T a : Expr) := mkApp2 (mkConst ``id [1]) T a
  let inner := Expr.letE `x nat (.bvar 0)
    (idE (pis (finSucc (.bvar n))) (lams (mkApp (mkConst ``Fin.last) (.bvar n)))) false
  .letE `z nat (mkNatLit 5) (idE (pis (finSucc (.bvar n))) inner) false

/-- info: [(z, true)] [(x, true)] [(z, true)] [(x, true)] -/
#guard_msgs in
run_meta do
  let r₁ ← letToHave (deepId 63)
  let r₂ ← letToHave (deepId 64)
  check r₁; check r₂
  logInfo m!"{flags r₁} {flags r₁.letBody!.appArg!} {flags r₂} {flags r₂.letBody!.appArg!}"
