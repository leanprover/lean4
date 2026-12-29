import Lean

/-!
Tests how the cost of `Meta.letToHave` grows with the size of its input. Every family of terms is
transformed at sizes `n`, `2n` and `4n`, with heartbeat counts `h₁`, `h₂` and `h₄`. For
`d₁ = h₂ - h₁` and `d₂ = h₄ - h₂`, a cost linear in the size gives `d₂ / d₁ = 2`, and a quadratic
cost gives `d₂ / d₁ = 4`. Every family has the upper bound `2.5` for `d₂ / d₁`.
-/

open Lean Meta

set_option maxHeartbeats 0

def nat : Expr := mkConst ``Nat

/-- `let x₀ := 0; let x₁ := Nat.succ x₀; …; let xₙ := Nat.succ xₙ₋₁; Eq.refl xₙ`. -/
def succChain (n : Nat) : MetaM Expr := do
  let mut e := mkApp2 (mkConst ``Eq.refl [1]) nat (.bvar 0)
  for _ in [0:n] do
    e := .letE `x nat (mkApp (mkConst ``Nat.succ) (.bvar 0)) e false
  return .letE `x nat (mkNatLit 0) e false

/-- `let x := 0; let z := Tₙ; z` with `T₀ = x` and `Tₖ₊₁ = let y := Tₖ; y`. -/
def nestedValues (n : Nat) : MetaM Expr := do
  let mut t := Expr.bvar 0
  for _ in [0:n] do
    t := .letE `y nat t (.bvar 0) false
  return .letE `x nat (mkNatLit 0) (.letE `z nat t (.bvar 0) false) false

/-- `nestedValues` with every `Tₖ₊₁` wrapped in metadata. -/
def nestedMData (n : Nat) : MetaM Expr := do
  let mut t := Expr.bvar 0
  for _ in [0:n] do
    t := .mdata {} (.letE `y nat t (.bvar 0) false)
  return .letE `x nat (mkNatLit 0) (.letE `z nat t (.bvar 0) false) false

/--
`let x := 0; let A₁ : Type := Nat; …; let Aₙ : Type := Aₙ₋₁; have h : Aₙ := 0; fun y₁ … yₙ => x`,
where checking `h` unfolds every `Aᵢ` and `x` stays live.
-/
def deadAliases (n : Nat) : MetaM Expr := do
  let mut body := Expr.bvar (2 * n + 1)
  for _ in [0:n] do
    body := .lam `y nat body .default
  let mut e := Expr.letE `h (.bvar 0) (mkNatLit 0) body true
  for k in [0:n] do
    e := .letE `A (mkSort 1) (if k == n - 1 then nat else .bvar 0) e false
  return .letE `x nat (mkNatLit 0) e false

/-- `let x := 0; g x x … x` for an axiom `g : Nat → … → Nat` with `n` arguments. -/
def spine (n : Nat) : MetaM Expr := do
  let g := Name.mkSimple s!"g{n}"
  unless (← getEnv).contains g do
    let type := (List.range n).foldl (fun t _ => mkForall `a .default nat t) nat
    addDecl (.axiomDecl { name := g, levelParams := [], type, isUnsafe := false })
  return .letE `x nat (mkNatLit 0) (mkAppN (mkConst g) (Array.replicate n (.bvar 0))) false

/-- `let x := 0; (fun y₁ => (fun y₂ => … x …) 0) 0`, a tower of `n` beta-redexes. -/
def redexes (n : Nat) : MetaM Expr := do
  let e := (List.range n).foldl (init := Expr.bvar n) fun e _ =>
    mkApp (.lam `y nat e .default) (mkNatLit 0)
  return .letE `x nat (mkNatLit 0) e false

def heartbeatsOf (mk : Nat → MetaM Expr) (n : Nat) : MetaM Nat := do
  let e ← mk n
  let start ← IO.getNumHeartbeats
  discard <| letToHave e
  return (← IO.getNumHeartbeats) - start

/--
Transforms the family `mk` at sizes `n`, `2n` and `4n` and throws unless `d₂ / d₁ ≤ 2.5`.
A run at size `n / 4` fills the caches first.
-/
def checkScaling (tag : String) (mk : Nat → MetaM Expr) (n : Nat) : MetaM Unit := do
  discard <| heartbeatsOf mk (max 1 (n / 4))
  let h₁ ← heartbeatsOf mk n
  let h₂ ← heartbeatsOf mk (2 * n)
  let h₄ ← heartbeatsOf mk (4 * n)
  let ratio := (h₄ - h₂).toFloat / (h₂ - h₁).toFloat
  unless ratio ≤ 2.5 do
    throwError "`{tag}`: heartbeats {h₁}, {h₂}, {h₄} at sizes {n}, {2 * n}, {4 * n} give \
      d₂ / d₁ = {ratio}, above the bound 2.5"

run_meta do
  checkScaling "succChain" succChain 200
  checkScaling "nestedValues" nestedValues 200
  checkScaling "nestedMData" nestedMData 200
  checkScaling "deadAliases" deadAliases 100
  checkScaling "spine" spine 200
  checkScaling "redexes" redexes 100
