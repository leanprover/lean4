import Lean

/-! Basic tests of raw terms `raw⟦ … ⟧`: binders, meta-lets, constants and universe levels, literals, `case` (also with a catch-all), holes, and `#print raw`. -/

def t1 : Nat := raw⟦ (@Nat.add 1 2) ⟧
#print t1

def t2 : Nat → Nat := raw⟦ fun x : @Nat => (@Nat.add x x) ⟧
#print t2

def t3 := raw⟦ fun (α : Type) (xs : (@List.{0} α)) => (@List.length.{0} α xs) ⟧
#check t3

-- meta-lets with beta reduction
def t4 : Nat := raw⟦
  raw_let $add := fun a : @Nat => fun b : @Nat => (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) a b);
  raw_let $two := (@OfNat.ofNat.{0} @Nat 2 (@instOfNatNat 2));
  ($add $two ($add $two $two)) ⟧
#print t4
example : t4 = 6 := rfl

-- let / have / proj / string
def t5 : Nat × String := raw⟦ let x : @Nat := 3; have y : @String := "a\"b\n"; (@Prod.mk.{0,0} @Nat @String x y) ⟧
#print t5
def t6 : Nat := raw⟦ proj @Prod 0 @t5 ⟧
example : t6 = 3 := rfl

-- universes
def t7.{u} := raw⟦ fun (α : Sort.{u}) (a : α) => a ⟧
#check t7
def t8.{u,v} := raw⟦ ∀ (α : Type.{u}) (β : Type.{v}), Sort.{(max u v)+1} ⟧
#check t8

-- case
def pred : Nat → Nat := raw⟦ fun n : @Nat => case.{1} n : @Nat returns @Nat { zero => 0 | succ m => m } ⟧
example : pred 5 = 4 := rfl
def isSome' : Option Nat → Bool := raw⟦ fun o : (@Option.{0} @Nat) => case.{1} o : (@Option.{0} @Nat) returns @Bool { none => @Bool.false | some x => @Bool.true } ⟧
example : isSome' (some 3) = true := rfl

-- catch-all
def getD (o : Option Nat) : Nat := raw⟦ case.{1} o : (@Option.{0} @Nat) returns @Nat { some x => x | _ => 42 } ⟧
example : getD (some 3) = 3 := rfl
example : getD none = 42 := rfl

def t10 (o : Option Nat) : Nat := raw⟦ case.{1} o : (@Option.{0} @Nat) returns @Nat { some x => x | _ h => 42 } ⟧
#print t10

-- dependent motive
def t11 (n : Nat) : Fin (n+1) := raw⟦
  case.{1} n : @Nat motive fun k : @Nat => (@Fin (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) k 1))
  { zero => (@Fin.mk 1 0 (@Nat.zero_lt_one))
  | succ m => (@Fin.last (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (@instHAdd.{0} @Nat @instAddNat) m 1)) } ⟧

-- holes
theorem t12 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  refine raw⟦ (@And.intro p q (?left : p) (?right : q)) ⟧
  case left => exact hp
  case right => exact hq

theorem t13 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h => rfl

-- delaboration
example : Nat → Nat → Nat := show_raw_term fun x y => x + y * 2 + y * 2
#print raw Nat.add_comm
open Lean Meta in
#eval show MetaM Unit from do
  for n in [``Nat.add_comm, ``List.map, ``List.foldl, ``Nat.rec, ``t10, ``t11] do
    let ci ← getConstInfo n
    for e in [some ci.type, ci.value? (allowOpaque := true)].filterMap id do
      if let some err ← Elab.RawTerm.roundtrip e then throwError "{n}: {err}"

-- implicit binders in the expected type: no implicit lambda is inserted around `raw⟦⟧`
def t14 : ∀ {α : Type} [Inhabited α], α := raw⟦ fun {α : Type} [inst : (@Inhabited.{1} α)] => (@Inhabited.default.{1} α inst) ⟧
#print t14

-- holes under `let` / `have` binders
theorem t15 : ∀ n : Nat, n + 0 = n := by
  refine raw⟦ fun n : @Nat => let m : @Nat := n; have k : @Nat := m; (?h : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧
  case h =>
    show n + 0 = n
    rfl

-- `?(tac)`: holes solved right away by a tactic, here typeclass inference
def t16 : Nat → Nat → Nat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?(infer_instance) : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
  fun (a b : @Nat) => ($add a ($add b b)) ⟧
example : t16 1 2 = 5 := rfl

-- with a type annotation, e.g. as the value of a meta-let
def t17 : Nat := raw⟦
  raw_let $inst := ?(infer_instance) : (@Add.{0} @Nat);
  (@Add.add.{0} @Nat $inst 2 3) ⟧
example : t17 = 5 := rfl

-- under binders: the tactic sees the local context
theorem t18 : ∀ n : Nat, n + 0 = n := raw⟦ fun n : @Nat => (?(simp) : (@Eq.{1} @Nat (@Nat.add n 0) n)) ⟧

-- open meta-let values: all uses at the same depth share one `Expr`
open Lean Meta in
#eval show MetaM Unit from do
  let r ← Elab.RawTerm.parse "fun x : @Nat => raw_let $x2 := (@Nat.add x x); fun y : @Nat => (@Prod.mk.{0,0} @Nat @Nat $x2 $x2)"
  let .lam _ _ (.lam _ _ body _) _ := r.expr | throwError "unexpected"
  let args := body.getAppArgs
  unless ptrEq args[2]! args[3]! do throwError "not shared"

-- `?[]`: shorthand for an instance found by typeclass resolution
def t19 : Nat → Nat := raw⟦
  raw_let $add := (@HAdd.hAdd.{0,0,0} @Nat @Nat @Nat (?[] : (@HAdd.{0,0,0} @Nat @Nat @Nat)));
  fun a : @Nat => ($add a a) ⟧
example : t19 3 = 6 := rfl
def t20 : Nat := raw⟦ raw_let $inst := ?[] : (@Add.{0} @Nat); (@Add.add.{0} @Nat $inst 2 3) ⟧
example : t20 = 5 := rfl

-- `⟧` in string literals is printed as `\u27e7`, so that it does not end the raw term
/-- info: Try this:
  [apply] raw⟦ "a\u27e7b" ⟧ -/
#guard_msgs in
example : String := show_raw_term "a⟧b"
open Lean Meta in
#eval show MetaM Unit from do
  if let some err ← Elab.RawTerm.roundtrip (mkStrLit "a⟧b") then throwError err

-- `<|`: everything after it, up to the closing parenthesis, is the last argument
example : raw⟦ (@List.cons.{0} @Nat 1 <| @List.cons.{0} @Nat 2 <| @List.nil.{0} @Nat) ⟧ = [1, 2] := rfl
open Lean Meta in
#eval show MetaM Unit from do
  let pre := "raw_let $f := fun (k : @Nat) => (@Nat.add k k); "
  let a ← Elab.RawTerm.parse (pre ++ "(@Nat.add 1 <| @Nat.succ <| $f 2)")
  let b ← Elab.RawTerm.parse (pre ++ "(@Nat.add 1 (@Nat.succ ($f 2)))")
  unless a.expr == b.expr do throwError "unexpected: {a.expr}"

-- long chains in the last argument are printed with `<|`
example : List Nat := show_raw_term [1, 2, 3, 4, 5, 6]

-- holes under dependent `let`s, mixed with `have` and `fun`: their types mention the `let`s,
-- and `rfl` needs the `let` values
set_option raw.check true in
theorem holesUnderLets : ∀ n m : Nat, True := by
  refine raw⟦ fun n : @Nat => let a : @Nat := (@Nat.succ n); have b : @Nat := a;
    let c : @Nat := (@Nat.add a b); fun m : @Nat => let d : @Nat := (@Nat.add c m);
    (@And.left @True (@Eq.{1} @Nat d (@Nat.add (@Nat.add a b) m))
      (@And.intro @True (@Eq.{1} @Nat d (@Nat.add (@Nat.add a b) m)) (?t : @True)
        (?e : (@Eq.{1} @Nat d (@Nat.add (@Nat.add a b) m))))) ⟧
  case t => trivial
  case e => rfl

-- universe metavariables cannot be printed
/--
error: raw delab: the term contains universe metavariables, which raw terms cannot express
  @id
-/
#guard_msgs in
open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  discard <| Delab.exprToRaw (mkConst ``id [← mkFreshLevelMVar])

-- quoted local names, also for locals named like keywords, print and parse back
example («foo bar» : Nat) : Nat := raw⟦ «foo bar» ⟧
-- non-ASCII tokens, also without whitespace after them
example : ∀ ⦃n : Nat⦄, n = n := raw⟦ λ ⦃n : @Nat⦄ => (@Eq.refl.{1} @Nat n) ⟧
example : ∀ ⦃n : Nat⦄, n = n := raw⟦ λ⦃n : @Nat⦄=>(@Eq.refl.{1} @Nat n) ⟧
example : Prop := raw⟦ ∀(n : @Nat), (@Eq.{1} @Nat n n) ⟧

-- `_._` and `_x` are names, only `_` is the anonymous binder
example : Nat → Nat := raw⟦ fun (_._ : @Nat) => _._ ⟧
example : Nat → Nat := raw⟦ fun _x : @Nat => _x ⟧
example : Nat → Nat := raw⟦ fun _ : @Nat => @Nat.zero ⟧
example : Nat → Nat := raw⟦ fun n : @Nat => case.{1} n : @Nat returns @Nat
  { zero => @Nat.zero | succ _._ => _._ } ⟧

example («fun» : Nat) : Nat := raw⟦ «fun» ⟧
example («Prop» : Nat) : Nat := raw⟦ (@Nat.add «Prop» «Prop») ⟧

/-- info: Try this:
  [apply] raw⟦ «foo bar» ⟧ -/
#guard_msgs in
example («foo bar» : Nat) : Nat := show_raw_term «foo bar»

/-- info: Try this:
  [apply] raw⟦ (@Nat.add «with» «with») ⟧ -/
#guard_msgs in
example («with» : Nat) : Nat := show_raw_term Nat.add «with» «with»

-- names containing `⟧` or `»` cannot be printed: `⟧` would end the raw term
def «foo⟧bar» : Nat := 1

/--
error: raw delab: raw terms cannot express the name `«foo⟧bar»`: it contains `⟧` or `»` or is anonymous
-/
#guard_msgs in
example : Nat := show_raw_term «foo⟧bar»

-- nor names starting with a number, which would be read back as a string component
/--
error: raw delab: raw terms cannot express the name `7`: it contains `⟧` or `»`, starts with a number or is anonymous
-/
#guard_msgs in
open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  discard <| Delab.exprToRaw (mkSort (.param (.num .anonymous 7)))

-- a constant named like the printer's internal literal marker is printed as itself
def _raw_lit : Nat := 9

/--
info: Try this:
  [apply] raw⟦ raw_let $add := (@Nat.add @_raw_lit);
  raw_let $ofNat := (@OfNat.ofNat.{0} @Nat);
  raw_let $add_1 := fun (n : @Nat) => (@Nat.add ($ofNat n (@instOfNatNat n)) ($ofNat n (@instOfNatNat n)));
  (@Nat.add ($add ($add_1 2)) ($add ($add_1 3))) ⟧
-/
#guard_msgs in
example : Nat := show_raw_term Nat.add (Nat.add _raw_lit (Nat.add 2 2)) (Nat.add _raw_lit (Nat.add 3 3))

open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  let e := mkApp2 (mkConst ``Nat.add)
    (mkApp2 (mkConst ``Nat.add) (mkConst `_raw_lit) (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 2) (mkRawNatLit 2)))
    (mkApp2 (mkConst ``Nat.add) (mkConst `_raw_lit) (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 3) (mkRawNatLit 3)))
  if let some err ← roundtrip e then throwError err

-- the printer reserves the free variable ids `_raw_hgt.k` for itself
/--
error: raw delab: the local `x` has the free variable id `_raw_hgt.0`, which the raw term printer reserves for its own use
-/
#guard_msgs in
open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  let fid : FVarId := ⟨.num `_raw_hgt 0⟩
  withLCtx ((← getLCtx).mkLocalDecl fid `x (mkConst ``Nat)) (← getLocalInstances) do
    discard <| Delab.exprToRaw (.lam `y (mkConst ``Nat) (mkFVar fid) .default)

-- a local shadowed by a later local of the same name cannot be referred to by its name
/--
error: raw delab: the local `x` is shadowed by a later local of the same name, which raw terms cannot express
-/
#guard_msgs in
open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  withLocalDeclD `x (mkConst ``Nat) fun x₁ => withLocalDeclD `x (mkConst ``Nat) fun x₂ => do
    -- the innermost `x` is fine
    discard <| Delab.exprToRaw x₂
    discard <| Delab.exprToRaw x₁

-- constant names can start with a number, since no numeral can follow the `@`
/-- info: (@Nat.add @7.foo @7) -/
#guard_msgs in
open Lean Meta Elab.RawTerm in
#eval show MetaM Unit from do
  let names : List Name := [.num .anonymous 7, .str (.num .anonymous 7) "foo"]
  for n in names do
    addDecl <| .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkNatLit 7, hints := .abbrev, safety := .safe }
  let e := mkApp2 (mkConst ``Nat.add) (mkConst (.str (.num .anonymous 7) "foo")) (mkConst (.num .anonymous 7))
  IO.println (← Delab.exprToRaw e)
  if let some err ← roundtrip e then throwError err
