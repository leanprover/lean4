module

public import Lean

/-!
Compare `decide +kernel` on the same Boolean predicate defined by well-founded recursion
on `sizeOf` and by structural recursion. The mutual and nested inductives contain repeated
subterms reached through different recursive calls.

Set `TEST_BENCH=1` to run the original example with `gen_term t 160000`.
-/

open Lean Elab Command

mutual
inductive Tm where
  | leaf (n : Nat)
  | mark
  | un (a : Tm)
  | bin (a b : Tm)
  | seq (xs : List Tm)
  | sel (arms : Arms)
inductive Arms where
  | nil
  | cons (tag : Nat) (t : Tm) (rest : Arms)
end

mutual
def Tm.flagWF : Tm → Bool
  | .leaf _ => false
  | .mark => true
  | .un a => a.flagWF
  | .bin a b => a.flagWF || b.flagWF
  | .seq xs => flagsWF xs
  | .sel arms => arms.flagWF
termination_by t => sizeOf t
def Arms.flagWF : Arms → Bool
  | .nil => false
  | .cons _ t rest => t.flagWF || rest.flagWF
termination_by a => sizeOf a
def flagsWF : List Tm → Bool
  | [] => false
  | t :: ts => t.flagWF || flagsWF ts
termination_by ts => sizeOf ts
end

mutual
def Tm.flagS : Tm → Bool
  | .leaf _ => false
  | .mark => true
  | .un a => a.flagS
  | .bin a b => a.flagS || b.flagS
  | .seq xs => flagsS xs
  | .sel arms => arms.flagS
termination_by structural t => t
def Arms.flagS : Arms → Bool
  | .nil => false
  | .cons _ t rest => t.flagS || rest.flagS
termination_by structural a => a
def flagsS : List Tm → Bool
  | [] => false
  | t :: ts => t.flagS || flagsS ts
termination_by structural ts => ts
end

/-- A closed `Tm` with about `n` constructors and no `mark`. -/
meta partial def mkTm (n : Nat) : Expr :=
  if n ≤ 2 then mkApp (mkConst ``Tm.leaf) (mkNatLit n)
  else match n % 4 with
    | 0 => mkApp2 (mkConst ``Tm.bin) (mkTm (n / 2)) (mkTm (n - n / 2 - 1))
    | 1 => mkApp (mkConst ``Tm.un) (mkTm (n - 1))
    | 2 =>
      let k := (n - 4) / 3
      let tm := mkConst ``Tm
      let nil := mkApp (mkConst ``List.nil [.zero]) tm
      let cons a b := mkApp3 (mkConst ``List.cons [.zero]) tm a b
      mkApp (mkConst ``Tm.seq) (cons (mkTm k) (cons (mkTm k) (cons (mkTm (n - 4 - 2 * k)) nil)))
    | _ =>
      let k := (n - 4) / 3
      let cons i a b := mkApp3 (mkConst ``Arms.cons) (mkNatLit i) a b
      mkApp (mkConst ``Tm.sel)
        (cons 0 (mkTm k) (cons 1 (mkTm k) (cons 2 (mkTm (n - 4 - 2 * k)) (mkConst ``Arms.nil))))

/-- `gen_term t n` defines `t : Tm` as a literal term with about `n` constructors. -/
elab "gen_term " id:ident n:num : command => do
  liftCoreM <| addDecl <| .defnDecl {
    name := id.getId, levelParams := [], type := mkConst ``Tm, value := mkTm n.getNat,
    hints := .abbrev, safety := .safe }

-- Finish checking the generated input before timing either proof.
set_option Elab.async false

set_option hygiene false in
run_cmd do
  if (← IO.getEnv "TEST_BENCH") == some "1" then
    elabCommand (← `(gen_term t 160000))
  else
    elabCommand (← `(gen_term t 1600))

set_option maxRecDepth 1000000

local elab "#bench " name:ident " : " p:term : command => do
  let start ← IO.monoNanosNow
  elabCommand (← `(theorem $name : $p := by decide +kernel))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: {name.getId} {elapsed.toFloat / 1e9} s"

#bench viaWF : t.flagWF = false
#bench viaStructural : t.flagS = false
