import Lean

/-!
Heavily shared terms are handled in time and space linear in their DAG size (the number of
distinct subterms), not their tree size. Each case would take exponential (or, for open
meta-lets, quadratic) time and space if sharing were lost.
-/

open Lean Meta Elab.RawTerm

/-- The number of distinct subterms of `e`, by pointer. -/
partial def dagSize (e : Expr) : Nat :=
  (go e).run {} |>.2.size
where
  go (e : Expr) : StateM (Std.HashSet USize) Unit := do
    if (← get).contains (exprPtr e) then return
    modify (·.insert (exprPtr e))
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

def check (what : String) (e : Expr) (bound : Nat) : MetaM Unit := do
  let n := dagSize e
  unless n ≤ bound do throwError "{what}: DAG size {n} exceeds {bound}"

-- Open meta-lets used under a further binder: the lifted copies share the lifted copies of the
-- meta-lets they mention.
#eval show MetaM Unit from do
  let n := 2000
  let mut s := "fun x : @Nat => raw_let $a0 := (@Nat.add x x);\n"
  for i in [1:n+1] do
    s := s ++ s!"raw_let $a{i} := (@Nat.add $a{i-1} $a{i-1});\n"
  -- use every meta-let under `y`
  s := s ++ "fun y : @Nat => "
  for i in [0:n+1] do
    s := s ++ s!"(@List.cons.\{0} @Nat $a{i} "
  s := s ++ "(@List.nil.{0} @Nat)" ++ String.ofList (List.replicate (n+1) ')')
  let r ← parse s (allowHoles := false)
  check "open meta-lets" r.expr (20 * n)

-- Beta-reducing a meta-let applied to an open argument that it uses twice.
#eval show MetaM Unit from do
  let n := 60
  let mut t := "x"
  for _ in [0:n] do t := s!"($d {t})"
  let s := "fun x : @Nat => raw_let $d := fun (a : @Nat) => (@Nat.add a a);\n" ++ t
  let r ← parse s (allowHoles := false)
  check "beta" r.expr (10 * n)

-- The same, with the copies under a binder of the meta-let's value.
#eval show MetaM Unit from do
  let n := 60
  let mut t := "x"
  for _ in [0:n] do t := s!"($d {t})"
  let s := "fun x : @Nat => raw_let $d := fun (a : @Nat) => fun (z : @Nat) => (@Nat.add a a);\n" ++
    "(@Nat.add (" ++ t ++ " 0) 0)"
  let r ← parse s (allowHoles := false)
  check "beta under binder" r.expr (20 * n)

-- `stripMData` with two `mdata` nodes per level, each over both nodes of the level below.
#eval show MetaM Unit from do
  let n := 60
  let mut a := mkNatLit 0
  let mut b := mkNatLit 1
  for i in [0:n] do
    let ab := mkApp2 (mkConst ``Nat.add) a b
    a := .mdata (KVMap.empty.insert `k (.ofNat i)) ab
    b := .mdata (KVMap.empty.insert `k (.ofNat (i + 1000))) ab
  check "stripMData" (stripMData (mkApp2 (mkConst ``Nat.add) a b)) (10 * n)

-- `inlineNewConsts`: an auxiliary constant applied to two copies of the same term, nested.
#eval show MetaM Unit from do
  let oldEnv ← getEnv
  let ty := mkForall `a .default (mkConst ``Nat) (mkForall `b .default (mkConst ``Nat) (mkConst ``Nat))
  let val := mkLambda `a .default (mkConst ``Nat) (mkLambda `b .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)))
  addDecl (.defnDecl (mkDefinitionValEx `aux [] ty val .abbrev .safe [`aux]))
  let n := 60
  -- under a binder, so that the arguments are open
  let mut t : Expr := .bvar 0
  for _ in [0:n] do t := mkApp2 (mkConst `aux) t t
  let e := mkLambda `x .default (mkConst ``Nat) t
  check "inlineNewConsts" (← Delab.inlineNewConsts oldEnv e) (10 * n)

/-- Print `e` as a raw term, check the size of the text, and that it parses back to `e`. -/
def checkDelab (what : String) (e : Expr) (maxBytes : Nat) : MetaM Unit := do
  let s ← Delab.exprToRaw e
  unless s.utf8ByteSize ≤ maxBytes do
    throwError "{what}: output of {s.utf8ByteSize} bytes exceeds {maxBytes}"
  if let some err ← roundtrip e then throwError "{what}: {err}"

/-- `a₀ = x`, `aᵢ₊₁ = Nat.add aᵢ aᵢ`, for the loose bound variable `x`. -/
def doubling (x : Expr) (n : Nat) : Expr := Id.run do
  let mut a := x
  for _ in [0:n] do a := mkApp2 (mkConst ``Nat.add) a a
  return a

def nat : Expr := mkConst ``Nat

-- A closed `fun` used twice under a binder: shared with a meta-let at the top level, and the
-- sharing inside its body is kept.
#eval show MetaM Unit from do
  let n := 40
  let l := mkLambda `y .default nat (doubling (.bvar 0) n)
  checkDelab "closed fun" (mkLambda `x .default nat (mkApp2 (mkConst ``Nat.add) (mkApp l (.bvar 0)) (mkApp l (.bvar 0)))) (200 * n)

-- An open chain under a binder, and a long unshared spine.
#eval show MetaM Unit from do
  let n := 4000
  checkDelab "open chain" (mkLambda `x .default nat (doubling (.bvar 0) n)) (100 * n)
  let mut t : Expr := .bvar 0
  for i in [0:n] do t := mkApp2 (mkConst ``Nat.add) t (mkRawNatLit i)
  checkDelab "unshared spine" (mkLambda `x .default nat t) (100 * n)

-- Many shared terms with the same head, and many distinct numerals.
#eval show MetaM Unit from do
  let n := 4000
  let mut t : Expr := mkConst ``Nat.zero
  for i in [0:n] do
    let s := mkApp (mkConst ``Nat.succ) (mkRawNatLit i)
    t := mkApp3 (mkConst ``Nat.add) t s s |>.appFn!
  checkDelab "same head" t (200 * n)
  let ofNat (i : Nat) := mkApp3 (mkConst ``OfNat.ofNat [0]) nat (mkRawNatLit i)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit i))
  let mut u : Expr := mkConst ``Nat.zero
  for i in [0:n] do u := mkApp2 (mkConst ``Nat.add) u (ofNat i)
  checkDelab "numerals" u (200 * n)

-- `inlineNewConsts`: a new constant applied to a `fun` that its value applies to two copies of
-- the same term, nested (the substituted `fun` is beta-reduced at every level).
#eval show MetaM Unit from do
  let oldEnv ← getEnv
  let k := 40
  let gTy := mkForall `a .default nat (mkForall `b .default nat nat)
  let mut e : Expr := mkNatLit 0
  for _ in [0:k] do e := mkApp2 (.bvar 0) e e
  addDecl (.defnDecl (mkDefinitionValEx `aux2 [] (mkForall `g .default gTy nat)
    (mkLambda `g .default gTy e) .abbrev .safe [`aux2]))
  let f := mkLambda `a .default nat (mkLambda `b .default nat (mkApp2 (mkConst ``Nat.add) (.bvar 1) (.bvar 0)))
  check "inlineNewConsts with beta" (← Delab.inlineNewConsts oldEnv (mkApp (mkConst `aux2) f)) (10 * k)

def fₚ.{v} (a _b : Nat) (_ : PUnit.{v} := ⟨⟩) : Nat := a
def gₚ.{v} (a _b : Nat) (_ : PUnit.{v} := ⟨⟩) : Nat := a

-- `inlineNewConsts` on universe-polymorphic new constants whose values mention another new
-- constant: the results are correct (their memo keys stay valid).
#eval show MetaM Unit from do
  let oldEnv ← getEnv
  addDecl (.defnDecl (mkDefinitionValEx `C [] nat (mkNatLit 42) .abbrev .safe [`C]))
  let mkVal (h : Name) (k : Nat) : Expr := Id.run do
    let mut e := mkConst `C
    for i in [0:30] do
      e := mkApp3 (mkConst h [.param `u]) e (mkRawNatLit (k + i)) (mkConst ``PUnit.unit [.param `u])
    return e
  for j in [0:100] do
    addDecl (.defnDecl (mkDefinitionValEx ((`A).appendIndexAfter j) [`u] nat (mkVal ``fₚ 1) .abbrev .safe
      [(`A).appendIndexAfter j]))
    addDecl (.defnDecl (mkDefinitionValEx ((`B).appendIndexAfter j) [`u] nat (mkVal ``gₚ 100) .abbrev .safe
      [(`B).appendIndexAfter j]))
  let fix (e : Expr) := e.instantiateLevelParams [`u] [.zero] |>.replace fun e =>
    if e.isConstOf `C then some (mkNatLit 42) else none
  let expected := mkApp2 (mkConst ``Nat.add) (fix (mkVal ``fₚ 1)) (fix (mkVal ``gₚ 100))
  for j in [0:100] do
    let e := mkApp2 (mkConst ``Nat.add) (mkConst ((`A).appendIndexAfter j) [.zero])
      (mkConst ((`B).appendIndexAfter j) [.zero])
    unless (← Delab.inlineNewConsts oldEnv e) == expected do throwError "wrong result for {j}"

-- A hole whose type is heavily shared: the type is printed with meta-lets.
#eval show MetaM Unit from do
  let k := 40
  let ty := mkApp3 (mkConst ``Eq [1]) nat (doubling (mkNatLit 1) k) (mkNatLit 0)
  let m ← mkFreshExprMVar ty .syntheticOpaque `h
  let s ← Delab.exprToRaw m
  unless s.utf8ByteSize ≤ 100 * k do throwError "hole type: output of {s.utf8ByteSize} bytes"

-- A body mentioning its binder, shared by binders of different types, nested: printed once per
-- binder, with the closed subterms inside it shared.
#eval show MetaM Unit from do
  let k := 30
  let int := mkConst ``Int
  let mut e : Expr := mkNatLit 0
  for _ in [0:k] do
    -- `fun y : Nat => (e, y)` and `fun y : Int => (e, y)` with the same body
    let body := mkApp4 (mkConst ``Prod.mk [1, 1]) nat nat e (.bvar 0)
    e := mkApp2 (mkConst ``Nat.add) (mkApp (mkLambda `y .default nat body) (mkNatLit 1))
      (mkApp (mkLambda `y .default int body) (mkNatLit 1))
  let s ← Delab.exprToRaw e
  unless s.utf8ByteSize ≤ 400 * k do throwError "shared body: output of {s.utf8ByteSize} bytes"

-- `cases` in major position of `cases`, with and without the `ctorIdx` hypothesis: no copies per
-- alternative. (With `with h`, the major premise needs one lifted copy per binder depth it is
-- used at, so the size is quadratic in the nesting depth.)
#eval show MetaM Unit from do
  for (withH, k, bound) in [(false, 1000, 20 * 1000), (true, 30, 40 * 30 * 30)] do
    let h := if withH then " with h" else ""
    let mut t := "n"
    for _ in [0:k] do
      t := s!"cases.\{1} {t} : @Nat motive (fun _ : @Nat => @Nat){h} \{ zero => n | succ m => m }"
    let r ← parse s!"fun n : @Nat => {t}" (allowHoles := false)
    check s!"nested cases (with h: {withH})" r.expr bound

-- Many `cases` on a type with a large open parameter: the parameter is not copied per `cases`.
#eval show MetaM Unit from do
  let k := 1000
  let n := 1000
  let mut s := "fun x : @Nat => raw_let $a0 := (@Nat.add x x);\n"
  for i in [1:k+1] do
    s := s ++ s!"raw_let $a{i} := (@Nat.add $a{i-1} $a{i-1});\n"
  s := s ++ s!"raw_let $P := (@Prod.\{0, 0} $a{k} @Nat);\n"
  for _ in [0:n] do
    s := s ++ "(@Nat.add (cases.{1} p : (@Prod.{0, 0} @Nat @Nat) motive (fun _ : (@Prod.{0, 0} @Nat @Nat) => @Nat) { mk a b => a }) <| "
  s := s ++ "0" ++ String.ofList (List.replicate n ')')
  let s' := s.replace "cases.{1} p : (@Prod.{0, 0} @Nat @Nat) motive (fun _ : (@Prod.{0, 0} @Nat @Nat)"
    "cases.{1} (@Prod.mk.{0, 0} $a0 @Nat x 0) : $P motive (fun _ : $P"
  let r ← parse s' (allowHoles := false)
  check "cases with a large parameter" r.expr (30 * (k + n))
