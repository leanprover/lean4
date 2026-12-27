import Lean

/-!
Throughput of the raw term parser (`raw⟦ … ⟧`) on a long list of numerals, generated
in-process, compared with Lean's parser and elaborator on the same list written as `[…]`. The raw
list is written with raw literals (`($c 468 …)`), with `OfNat` numerals via a meta-let
(`($c ($n 468) …)`), and with numerals and `<|` (`($c ($n 468) <| $c … <| …)`). The latter two
give the same term as the surface syntax, which is checked.
-/

open Lean Elab Term Meta

/-- Pseudo-random numbers below 1000. -/
def values (n : Nat) : Array Nat := Id.run do
  let mut xs := Array.mkEmpty n
  let mut s := 12345
  for _ in 0...n do
    s := (s * 1103515245 + 12345) % 2147483648
    xs := xs.push (s / 65536 % 1000)
  return xs

/-- `($c x₁ ($c x₂ … (@List.nil.{0} @Nat)))`, with each `x` printed by `elem`. -/
def rawList (pre : String) (elem : Nat → String) (xs : Array Nat) : String := Id.run do
  let mut s := pre ++ "raw_let $c := (@List.cons.{0} @Nat);\n"
  for x in xs do s := s ++ "($c " ++ elem x ++ " "
  s := s ++ "(@List.nil.{0} @Nat)"
  for _ in xs do s := s.push ')'
  return s

/-- `($c x₁ <| $c x₂ <| … <| @List.nil.{0} @Nat)`, with each `x` printed by `elem`. -/
def rawPipeList (pre : String) (elem : Nat → String) (xs : Array Nat) : String := Id.run do
  let mut s := pre ++ "raw_let $c := (@List.cons.{0} @Nat);\n("
  for x in xs do s := s ++ "$c " ++ elem x ++ " <| "
  return s ++ "@List.nil.{0} @Nat)"

def surfaceList (xs : Array Nat) : String :=
  "[" ++ ", ".intercalate (xs.toList.map toString) ++ "]"

/-- Runs `act`, returning its result and the elapsed time in seconds. -/
def timed (act : TermElabM α) : TermElabM (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e9)

/-- Long `[…]` literals elaborate to `let`s of chunks; inline them for the comparison. -/
partial def zeta (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ v b _ => some (zeta (b.instantiate1 v))
    | _ => none

def benchRaw (label : String) (text : String) (n : Nat) : TermElabM Expr := do
  let (e, t) ← timed ((·.expr) <$> RawTerm.parse text (allowHoles := false))
  IO.println s!"measurement: raw_{label}_ns_per_elem {t * 1e9 / n.toFloat} ns"
  IO.println s!"measurement: raw_{label}_throughput {text.utf8ByteSize.toFloat / t / 1e6} MB/s"
  return e

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
#eval show TermElabM Unit from do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  let n := if bench then 1000000 else 1000
  let xs := values n
  let numeralPre := "raw_let $n := fun (k : @Nat) => (@OfNat.ofNat.{0} @Nat k (@instOfNatNat k));\n"
  let lit ← benchRaw "literals" (rawList "" toString xs) n
  let numeral ← benchRaw "numerals" (rawList numeralPre (fun x => "($n " ++ toString x ++ ")") xs) n
  let pipe ← benchRaw "pipe" (rawPipeList numeralPre (fun x => "($n " ++ toString x ++ ")") xs) n
  unless lit.isAppOf ``List.cons && numeral.isAppOf ``List.cons do throwError "unexpected result"
  unless pipe == numeral do throwError "`<|` and nested parentheses give different terms"
  -- the surface elaborator is much slower per element, so it gets a shorter list
  let m := if bench then 10000 else 1000
  let ys := values m
  let text := surfaceList ys
  let env ← getEnv
  -- `lazyPure`, so that the pure call is not evaluated once outside the measurement
  let (stx, tp) ← timed do ofExcept (← IO.lazyPure fun _ => Parser.runParserCategory env `term text)
  let (e, te) ← timed do
    let e ← elabTermEnsuringType stx (mkApp (.const ``List [0]) (.const ``Nat []))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  IO.println s!"measurement: surface_parse_ns_per_elem {tp * 1e9 / m.toFloat} ns"
  IO.println s!"measurement: surface_elab_ns_per_elem {te * 1e9 / m.toFloat} ns"
  let (raw, _) ← timed ((·.expr) <$> RawTerm.parse
    (rawList numeralPre (fun x => "($n " ++ toString x ++ ")") ys) (allowHoles := false))
  unless zeta e == raw do throwError "raw and surface terms differ"
