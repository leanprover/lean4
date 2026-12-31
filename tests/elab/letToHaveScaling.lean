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

/-- `let x := 0; fun a => (fun y₁ => (fun y₂ => … x …) #1) #1`, where each argument is a binder. -/
def redexesUnderBinder (n : Nat) : MetaM Expr := do
  let e := (List.range n).foldl (init := Expr.bvar (n + 1)) fun e _ =>
    mkApp (.lam `y nat e .default) (.bvar 1)
  return .letE `x nat (mkNatLit 0) (.lam `a nat e .default) false

/--
`let x := 0; fun a => let f : Nat → Nat := Lₙ; f a` with `L₀ = fun y => x` and
`Lₖ₊₁ = fun y => let f : Nat → Nat := Lₖ; f #2`, where `#2` is the enclosing binder of `y`.
-/
def lambdaValues (n : Nat) : MetaM Expr := do
  let fn := mkForall `y .default nat nat
  let e := (List.range n).foldl (init := Expr.lam `y nat (.bvar (n + 2)) .default) fun body _ =>
    .lam `y nat (.letE `f fn body (mkApp (.bvar 0) (.bvar 2)) false) .default
  return .letE `x nat (mkNatLit 0) (.lam `a nat (.letE `f fn e (mkApp (.bvar 0) (.bvar 1)) false)
    .default) false

/-- `let x := 0; Tₙ` with `T₀ = x` and `Tₖ₊₁ = let z := (let y := 0; Tₖ); z`. -/
def nestedBodies (n : Nat) : MetaM Expr := do
  let mut t := Expr.bvar n
  for _ in [0:n] do
    t := .letE `z nat (.letE `y nat (mkNatLit 0) t false) (.bvar 0) false
  return .letE `x nat (mkNatLit 0) t false

/-- `let x := 0; Tₙ` with `T₀ = x` and `Tₖ₊₁ = let z := (fun y => Tₖ) 0; z`. -/
def redexBodies (n : Nat) : MetaM Expr := do
  let mut t := Expr.bvar n
  for _ in [0:n] do
    t := .letE `z nat (mkApp (.lam `y nat t .default) (mkNatLit 0)) (.bvar 0) false
  return .letE `x nat (mkNatLit 0) t false

/-- `let x : Type := Nat; fun _ : Dₙ => 0` with `D₀ = x` and `Dₖ₊₁ = (_ : Nat) → Dₖ → Nat`. -/
def nestedDomains (n : Nat) : MetaM Expr := do
  let mut d := Expr.bvar n
  for _ in [0:n] do
    d := mkForall `a .default nat (mkForall `b .default d nat)
  return .letE `x (mkSort 1) nat (.lam `c d (mkNatLit 0) .default) false

/--
`let x := 0; G fun y₁ => G fun y₂ => … G fun yₙ => x` for an axiom
`G : (f : Nat → Nat) → (fun _ => Nat) f`.
-/
def dependentTower (n : Nat) : MetaM Expr := do
  unless (← getEnv).contains `G do
    let type := mkForall `f .default (mkForall `y .default nat nat)
      (mkApp (.lam `z (mkForall `y .default nat nat) nat .default) (.bvar 0))
    addDecl (.axiomDecl { name := `G, levelParams := [], type, isUnsafe := false })
  let e := (List.range n).foldl (init := Expr.bvar n) fun e _ =>
    mkApp (mkConst `G) (.lam `y nat e .default)
  return .letE `x nat (mkNatLit 0) e false

/-- `dependentTower` with the leaf `Nat.add yₙ₋₆₃ x`, which references a binder 63 levels up. -/
def farTower (n : Nat) : MetaM Expr := do
  discard <| dependentTower 0
  let leaf := mkApp2 (mkConst ``Nat.add) (.bvar (min 63 (n - 1))) (.bvar n)
  let e := (List.range n).foldl (init := leaf) fun e _ =>
    mkApp (mkConst `G) (.lam `y nat e .default)
  return .letE `x nat (mkNatLit 0) e false

/--
`let x := 0; fun z₀ … zₙ => uₙ` with `u₀ = T`, `uᵢ₊₁ = (fun y => uᵢ) T` and one shared
`T = x + z₀ + … + zₙ`, so that every `uᵢ` references about `n` binders.
-/
def shiftedUnions (n : Nat) : MetaM Expr := do
  let add := mkConst ``Nat.add
  let t := (List.range n).foldl (init := mkApp2 add (.bvar (n + 1)) (.bvar 0)) fun s i =>
    mkApp2 add s (.bvar (i + 1))
  let u := (List.range n).foldl (init := t) fun u _ => mkApp (.lam `y nat u .default) t
  let e := (List.range (n + 1)).foldl (init := u) fun e _ => .lam `z nat e .default
  return .letE `x nat (mkNatLit 0) e false

/-- `let x := 0; ∀ a₁ : Nat, let y₁ := x; ∀ a₂ : Nat, let y₂ := y₁; …; Fin yₙ`. -/
def letForall (n : Nat) : MetaM Expr := do
  let e := (List.range n).foldl (init := mkApp (mkConst ``Fin) (.bvar 0)) fun e _ =>
    .forallE `a nat (.letE `y nat (.bvar 1) e false) .default
  return .letE `x nat (mkNatLit 0) e false

/-- `let x := 0; ∀ h₁ : (let y₁ := x; ∀ h₂ : (let y₂ := y₁; … Fin yₙ), Nat), Nat`. -/
def letDomains (n : Nat) : MetaM Expr := do
  let d := (List.range n).foldl (init := mkApp (mkConst ``Fin) (.bvar 0)) fun d _ =>
    .letE `y nat (.bvar 0) (.forallE `h d nat .default) false
  return .letE `x nat (mkNatLit 0) (.forallE `h d nat .default) false

/--
`let x := 0; P T ∧ P (Fin (x + 1) → T) ∧ … ∧ P (Fin (x + n) → T)` with `P D = Nonempty (D → Nat)`
and one shared `T = Nat → … → Nat` of `n` arrows.
-/
def sharedArrowDomains (n : Nat) : MetaM Expr := do
  let t := (List.range n).foldl (init := nat) fun t _ => .forallE `a nat t .default
  let p (d : Expr) := mkApp (mkConst ``Nonempty [1]) (.forallE `d d nat .default)
  let fin (i : Nat) := mkApp (mkConst ``Fin) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit i))
  let e := (List.range n).foldl (init := p t) fun e i =>
    mkApp2 (mkConst ``And) e (p (.forallE `i (fin (i + 1)) t .default))
  return .letE `x nat (mkNatLit 0) e false

/--
`let x := 0; [(fun y : Fin 1 => T) ⟨0, _⟩, …, (fun y : Fin n => T) ⟨0, _⟩]` with one shared
`T = Nat.succ (… (Nat.succ x))` of size `n`.
-/
def distinctBinders (n : Nat) : MetaM Expr := do
  let mut t := Expr.bvar 1
  for _ in [0:n] do
    t := mkApp (mkConst ``Nat.succ) t
  let mut l := mkApp (mkConst ``List.nil [0]) nat
  for k in [0:n] do
    let f := Expr.lam `y (mkApp (mkConst ``Fin) (mkNatLit (k + 1))) t .default
    let i := mkApp3 (mkConst ``Fin.mk) (mkNatLit (k + 1)) (mkNatLit 0)
      (mkApp (mkConst ``Nat.zero_lt_succ) (mkNatLit k))
    l := mkApp3 (mkConst ``List.cons [0]) nat (mkApp f i) l
  return .letE `x nat (mkNatLit 0) l false

/-- `let x := 0; (… (x + T) + …) + T` with `n` occurrences of one shared `T = ?m 0 … 0`. -/
def sharedMVarSpine (n : Nat) : MetaM Expr := do
  let ty := (List.range n).foldl (init := nat) fun t _ => .forallE `a nat t .default
  let t := mkAppN (← mkFreshExprMVar ty) (.replicate n (mkNatLit 0))
  let e := (List.range n).foldl (init := Expr.bvar 0) fun e _ => mkApp2 (mkConst ``Nat.add) e t
  return .letE `x nat (mkNatLit 0) e false

/-- The head `?d` of a delayed assignment `?d #[z] := ?p`, where `z : Nat := 0` is a `let`. -/
def delayedHead : MetaM Expr := do
  withLetDecl `z nat (mkNatLit 0) fun z => do
    let p ← mkFreshExprSyntheticOpaqueMVar nat
    let .letE _ _ _ b _ ← mkLambdaFVars #[z] p (usedLetOnly := false) | throwError "unexpected"
    return b.getAppFn

/-- `let x₀ := 0; let x₁ := x₀ + ?d x₀; …; let xₙ := xₙ₋₁ + ?d xₙ₋₁; xₙ`. -/
def delayedChain (n : Nat) : MetaM Expr := do
  let d ← delayedHead
  let mut e := Expr.bvar 0
  for _ in [0:n] do
    e := .letE `x nat (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkApp d (.bvar 0))) e false
  return .letE `x nat (mkNatLit 0) e false

/--
`let x := 0; let f : ∀ a₁ … aₙ : Nat, S = S := fun a₁ … aₙ => Eq.refl S; f` with
`S = x + a₁ + … + aₙ`.
-/
def dependentLambdaValue (n : Nat) : MetaM Expr := do
  let s := (List.range n).foldl (init := Expr.bvar n) fun s i =>
    mkApp2 (mkConst ``Nat.add) s (.bvar (n - 1 - i))
  let ty := (List.range n).foldl (init := mkApp3 (mkConst ``Eq [1]) nat s s) fun t _ =>
    .forallE `a nat t .default
  let v := (List.range n).foldl (init := mkApp2 (mkConst ``Eq.refl [1]) nat s) fun v _ =>
    .lam `a nat v .default
  return .letE `x nat (mkNatLit 0) (.letE `f ty v (.bvar 0) false) false

/-- `let x := 0; let y₁ := T; …; let yₙ := T; 0` with one shared `T = Nat.succⁿ ?m`. -/
def sharedMVar (n : Nat) : MetaM Expr := do
  let t := (List.range n).foldl (init := ← mkFreshExprMVar nat) fun t _ =>
    mkApp (mkConst ``Nat.succ) t
  let e := (List.range n).foldl (init := mkNatLit 0) fun e _ => .letE `y nat t e false
  return .letE `x nat (mkNatLit 0) e false

/--
`let x := 0; (fun y₁ => T + (fun y₂ => T + (… x …)) 0) 0` with one shared
`T = ?m + (?m + … + ?m)` of size 400.
-/
def sharedMVarRedexes (n : Nat) : MetaM Expr := do
  let m ← mkFreshExprMVar nat
  let t := (List.range 400).foldl (init := m) fun t _ => mkApp2 (mkConst ``Nat.add) m t
  let e := (List.range n).foldl (init := Expr.bvar n) fun e _ =>
    mkApp (.lam `y nat (mkApp2 (mkConst ``Nat.add) t e) .default) (mkNatLit 0)
  return .letE `x nat (mkNatLit 0) e false

/--
`∀ (_ : T) (_ : Fin 0 → T) … (_ : Fin (n - 1) → T), Nat` with one shared
`T = Nat → … → Nat → (let x := 0; Nat)` of `n` arrows.
-/
def sharedTelescope (n : Nat) : MetaM Expr := do
  let t := (List.range n).foldl (init := Expr.letE `x nat (mkNatLit 0) nat false) fun t _ =>
    .forallE `a nat t .default
  let doms := #[t] ++ (List.range n).toArray.map fun i =>
    Expr.forallE `i (mkApp (mkConst ``Fin) (mkNatLit i)) t .default
  return doms.foldr (init := nat) fun d e => .forallE `p d e .default

/-- `let x := 0; (… (0 + T) + …) + T` with `n` occurrences of one shared `T = ?d (Nat.succⁿ x)`. -/
def sharedDelayed (n : Nat) : MetaM Expr := do
  let t := mkApp (← delayedHead)
    ((List.range n).foldl (init := Expr.bvar 0) fun t _ => mkApp (mkConst ``Nat.succ) t)
  let e := (List.range n).foldl (init := mkNatLit 0) fun e _ => mkApp2 (mkConst ``Nat.add) e t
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
  checkScaling "redexesUnderBinder" redexesUnderBinder 100
  checkScaling "lambdaValues" lambdaValues 100
  checkScaling "nestedBodies" nestedBodies 100
  checkScaling "redexBodies" redexBodies 100
  checkScaling "nestedDomains" nestedDomains 100
  checkScaling "dependentTower" dependentTower 100
  checkScaling "farTower" farTower 100
  checkScaling "shiftedUnions" shiftedUnions 100
  checkScaling "letForall" letForall 50
  checkScaling "letDomains" letDomains 50
  checkScaling "sharedArrowDomains" sharedArrowDomains 50
  checkScaling "sharedMVarSpine" sharedMVarSpine 200
  checkScaling "distinctBinders" distinctBinders 50
  checkScaling "delayedChain" delayedChain 100
  checkScaling "dependentLambdaValue" dependentLambdaValue 100
  checkScaling "sharedMVar" sharedMVar 100
  checkScaling "sharedMVarRedexes" sharedMVarRedexes 50
  checkScaling "sharedTelescope" sharedTelescope 50
  checkScaling "sharedDelayed" sharedDelayed 100
