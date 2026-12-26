module
import Std.Data.ExtTreeSet
import Std.Data.ExtTreeMap
public meta import Lean
import Lean

/-!
Measure kernel checking of `decide +kernel` proofs about logarithms, binary rounding,
string tables and ordered collections. Recheck the auxiliary declarations to exclude
elaboration of the input literals and decision procedures. Run the smallest example
of each family in tests and all sizes when `TEST_BENCH=1`.
-/

set_option Elab.async false

open Lean Elab Command in
local elab "#bench_decide " large?:(&"large")? name:ident " : " p:term : command => do
  let bench := (← IO.getEnv "TEST_BENCH") == some "1"
  if large?.isSome && !bench then return
  elabCommand (← `(theorem $name : $p := by decide +kernel))
  let .thmInfo thm ← getConstInfo (← resolveGlobalConstNoOverload name)
    | throwError "expected theorem {name}"
  let .const auxName _ := thm.value | throwError "expected an auxiliary theorem for {name}"
  let .thmInfo aux ← getConstInfo auxName
    | throwError "missing auxiliary declaration for {name}"
  unless aux.value.isAppOfArity ``of_decide_eq_true 3 &&
      aux.value.appArg!.isAppOfArity ``nbeReduce 2 do
    throwError "missing hint on {name}"
  let decl := Declaration.thmDecl { aux with name := `replay }
  let env := (← getEnv).toKernelEnv
  if (← IO.getEnv "LEAN_KERNEL_NBE").getD "on" == "on" then
    let diag := (env.enableDiag true).resetDiag
    let checked ← ofExceptKernelException (diag.addDeclCore 0 0 decl none)
    if checked.getDiagnostics.unfoldCounter.contains ``Decidable.decide then
      throwError "unexpected fallback on {name}"
  let count := if bench then 3 else 1
  let start ← IO.monoNanosNow
  for _ in [:count] do
    let result ← IO.lazyPure fun _ => env.addDeclCore 0 0 decl none
    unless result.isOk do throwError "kernel rejected {name}"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: {name.getId} {elapsed.toFloat / count.toFloat / 1e9} s"

/-! The decimal logarithm uses the input itself as fuel, so every step takes the
predecessor of a large natural number as well as dividing by ten. -/

def ilog10Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 10 then 0 else ilog10Aux fuel (n / 10) + 1

def ilog10 (n : Nat) : Nat :=
  ilog10Aux n n

#bench_decide ilog10_1023 : ilog10 (2 ^ 1023) = 307
#bench_decide large ilog10_4000 : ilog10 (2 ^ 4000) = 1204
#bench_decide large ilog10_16383 : ilog10 (2 ^ 16383) = 4931
#bench_decide large ilog10_32766 : ilog10 (2 ^ 32766) = 9863
#bench_decide large ilog10_65532 : ilog10 (2 ^ 65532) = 19727

/-! Round an exact binary magnitude to a format of precision `p` and exponent width `w`.
Computing the spacing of adjacent values repeatedly takes the binary logarithm. -/

#bench_decide log2_8000 : Nat.log2 (2 ^ 8000) = 8000
#bench_decide large log2_16000 : Nat.log2 (2 ^ 16000) = 16000
#bench_decide large log2_31500 : Nat.log2 (2 ^ 31500) = 31500
#bench_decide large log2_32000 : Nat.log2 (2 ^ 32000) = 32000
#bench_decide large log2_32500 : Nat.log2 (2 ^ 32500) = 32500

/-- A binary format with precision `p` and exponent width `w`. -/
structure Fmt where
  p : Nat
  w : Nat
  deriving DecidableEq

namespace Fmt

def maxExp (f : Fmt) : Nat :=
  2 ^ f.w - 2 - (2 ^ (f.w - 1) - 1)

def minExp (f : Fmt) : Int :=
  1 - (f.maxExp : Int)

/-- The largest finite magnitude. -/
def top (f : Fmt) : Int :=
  ((2 ^ f.p - 1) * 2 ^ (2 * f.maxExp - 1) : Nat)

/-- The smallest normal magnitude. -/
def smallestNormal (f : Fmt) : Int :=
  (2 ^ (f.p - 1) : Nat)

/-- The magnitude of the value one. -/
def unit (f : Fmt) : Nat :=
  2 ^ (f.p + f.maxExp - 2)

end Fmt

inductive Sgn where
  | pos | neg
  deriving DecidableEq

inductive Dir where
  | nearestEven | towardZero | up | down
  deriving DecidableEq

inductive Cls where
  | zero
  | subnormal (significand : Nat)
  | normal (exponent : Int) (significand : Nat)
  | infinity
  deriving DecidableEq

structure Val where
  sign : Sgn
  cls : Cls
  deriving DecidableEq

structure Flags where
  invalid : Bool
  divByZero : Bool
  overflow : Bool
  underflow : Bool
  inexact : Bool
  deriving DecidableEq

def Flags.none : Flags := ⟨false, false, false, false, false⟩

structure Rounded where
  val : Val
  raised : Flags
  deriving DecidableEq

/-- An exact magnitude, as a fraction. -/
structure Exact where
  num : Nat
  den : Nat

namespace Exact

def IsExactly (e : Exact) (n : Nat) : Prop := e.num = n * e.den
instance (e : Exact) (n : Nat) : Decidable (e.IsExactly n) :=
  inferInstanceAs (Decidable (e.num = n * e.den))

def IsAtLeast (e : Exact) (n : Nat) : Prop := n * e.den ≤ e.num
instance (e : Exact) (n : Nat) : Decidable (e.IsAtLeast n) :=
  inferInstanceAs (Decidable (n * e.den ≤ e.num))

def floor (e : Exact) : Nat := e.num / e.den

def TwiceExceeds (e : Exact) (n : Nat) : Prop := n * e.den < 2 * e.num
instance (e : Exact) (n : Nat) : Decidable (e.TwiceExceeds n) :=
  inferInstanceAs (Decidable (n * e.den < 2 * e.num))

def TwiceIs (e : Exact) (n : Nat) : Prop := 2 * e.num = n * e.den
instance (e : Exact) (n : Nat) : Decidable (e.TwiceIs n) :=
  inferInstanceAs (Decidable (2 * e.num = n * e.den))

end Exact

/-- The binary logarithm of the distance from `m` to the next magnitude of the format. -/
def gapExp (f : Fmt) (m : Nat) : Nat :=
  if m < 2 ∨ m < 2 ^ f.p then 0
  else m.log2 + 1 - max f.p 1

def gap (f : Fmt) (m : Nat) : Nat :=
  2 ^ gapExp f m

def truncate (f : Fmt) (m : Nat) : Nat :=
  (m / gap f m) * gap f m

def next (f : Fmt) (m : Nat) : Nat :=
  m + gap f m

def below (f : Fmt) (e : Exact) : Nat :=
  truncate f e.floor

def above (f : Fmt) (e : Exact) : Nat :=
  next f (below f e)

def SigIsEven (f : Fmt) (m : Nat) : Prop :=
  (m / gap f m) % 2 = 0

instance (f : Fmt) (m : Nat) : Decidable (SigIsEven f m) :=
  inferInstanceAs (Decidable (_ = _))

def RoundsUp (f : Fmt) (d : Dir) (s : Sgn) (e : Exact) : Prop :=
  let lo := below f e
  let hi := above f e
  if e.IsExactly lo then False
  else
    match d with
    | .nearestEven => e.TwiceExceeds (lo + hi) ∨ (e.TwiceIs (lo + hi) ∧ ¬ SigIsEven f lo)
    | .towardZero => False
    | .up => s = .pos
    | .down => s = .neg

instance (f : Fmt) (d : Dir) (s : Sgn) (e : Exact) : Decidable (RoundsUp f d s e) := by
  unfold RoundsUp
  cases d <;> dsimp only <;> infer_instance

def roundedMag (f : Fmt) (d : Dir) (s : Sgn) (e : Exact) : Nat :=
  if RoundsUp f d s e then above f e else below f e

def OverflowsToInf (d : Dir) (s : Sgn) : Prop :=
  match d with
  | .nearestEven => True
  | .towardZero => False
  | .up => s = .pos
  | .down => s = .neg

instance (d : Dir) (s : Sgn) : Decidable (OverflowsToInf d s) := by
  cases d <;> unfold OverflowsToInf <;> infer_instance

def IsTiny (f : Fmt) (e : Exact) : Prop :=
  1 ≤ e.num ∧ ¬ e.IsAtLeast f.smallestNormal.toNat

instance (f : Fmt) (e : Exact) : Decidable (IsTiny f e) :=
  inferInstanceAs (Decidable (_ ∧ _))

def clsOfMag (f : Fmt) (m : Nat) : Cls :=
  if m = 0 then .zero
  else if m < 2 ^ (f.p - 1) then .subnormal m
  else .normal (f.minExp + (gapExp f m : Int)) (m / gap f m)

def valOfMag (f : Fmt) (s : Sgn) (m : Nat) : Val :=
  ⟨s, clsOfMag f m⟩

def round (f : Fmt) (d : Dir) (s : Sgn) (e : Exact) : Rounded :=
  let m := roundedMag f d s e
  if f.top < (m : Int) then
    { val := if OverflowsToInf d s then ⟨s, .infinity⟩ else valOfMag f s f.top.toNat
      raised := { Flags.none with overflow := true, inexact := true } }
  else
    let inexact := decide ¬ e.IsExactly (below f e)
    { val := valOfMag f s m
      raised := { Flags.none with
        underflow := inexact && decide (IsTiny f e), inexact := inexact } }

def Cls.mag (c : Cls) (f : Fmt) : Nat :=
  match c with
  | .subnormal s => s
  | .normal e s => s * 2 ^ (e - f.minExp).toNat
  | .zero | .infinity => 0

/-- The magnitude `m` of the format `src`, counted in the units of `tgt`. -/
def restated (src tgt : Fmt) (m : Nat) : Exact :=
  ⟨m * tgt.unit, src.unit⟩

/-- `r` is the result of converting `v` from the format `src` to the format `tgt`. -/
def Converts (src tgt : Fmt) (d : Dir) (v : Val) (r : Rounded) : Prop :=
  match v.cls with
  | .infinity => r = ⟨⟨v.sign, .infinity⟩, .none⟩
  | .zero | .subnormal _ | .normal _ _ => r = round tgt d v.sign (restated src tgt (v.cls.mag src))

instance (src tgt : Fmt) (d : Dir) (v : Val) (r : Rounded) :
    Decidable (Converts src tgt d v r) := by
  unfold Converts
  split <;> infer_instance

/-- IEEE binary64. -/
def src : Fmt := ⟨53, 11⟩

/-- A target format with a 64-bit significand and exponent width `w`. -/
def tgt (w : Nat) : Fmt := ⟨64, w⟩

/-- Converting `1 + 2^-31` from binary64 to the target format is exact. -/
abbrev Goal (w : Nat) : Prop :=
  Converts src (tgt w) .nearestEven ⟨.pos, .normal 0 (2 ^ 52 + 2 ^ 21)⟩
    ⟨⟨.pos, .normal 0 (2 ^ 63 + 2 ^ 32)⟩, .none⟩

#bench_decide convert_w12 : Goal 12
#bench_decide large convert_w13 : Goal 13
#bench_decide large convert_w14 : Goal 14
#bench_decide large convert_w15 : Goal 15

/-! Look for a missing name in a table of string literals. Compare decoding via
`String.toList` with precomputed character lists and direct string equality. -/

open Lean Elab Term

set_option maxRecDepth 100000

public meta def nameOf (i : Nat) : String := Id.run do
  let mut s := "fn"
  let mut x := i
  for _ in [0:4 + i % 4] do
    s := s.push (Char.ofNat (97 + x % 26))
    x := x / 26
  return s ++ toString (i % 10)

local elab "words% " n:num : term => do
  let lits := (Array.range n.getNat).map fun i => (Syntax.mkStrLit (nameOf i) : Term)
  elabTerm (← `([$lits,*])) none

local elab "chars% " n:num : term => do
  let lits ← (Array.range n.getNat).mapM fun i => do
    let cs := (nameOf i).toList.toArray.map fun c => (Syntax.mkCharLit c : Term)
    `([$cs,*])
  elabTerm (← `([$lits,*])) none

abbrev needle : List Char := ['m', 'a', 'i', 'n']

#bench_decide strings_50 : needle ∉ (words% 50).map String.toList
#bench_decide large strings_100 : needle ∉ (words% 100).map String.toList
#bench_decide large strings_200 : needle ∉ (words% 200).map String.toList
#bench_decide large strings_400 : needle ∉ (words% 400).map String.toList

#bench_decide chars_200 : needle ∉ (chars% 200 : List (List Char))
#bench_decide large chars_400 : needle ∉ (chars% 400 : List (List Char))

#bench_decide native_200 : "main" ∉ (words% 200 : List String)
#bench_decide large native_400 : "main" ∉ (words% 400 : List String)

/-! Insert keys in the order `7 * i % n`, with `n` coprime to 7. Compare enumerations
ordered by constructor index with natural number keys. -/

open Lean.Elab.Command

local elab "gen_enum " id:ident n:num : command => do
  let ctors ← (Array.range n.getNat).mapM fun i =>
    `(Lean.Parser.Command.ctor| | $(mkIdent (Name.mkSimple s!"c{i}")):ident)
  elabCommand (← `(inductive $id where $ctors* deriving DecidableEq))

local elab "ctors% " id:ident m:num n:num : term => do
  let cs := (Array.range m.getNat).map fun i =>
    (mkIdent (id.getId ++ Name.mkSimple s!"c{7 * i % n.getNat}") : Term)
  elabTerm (← `([$cs,*])) none

local elab "nats% " m:num n:num : term => do
  let cs := (Array.range m.getNat).map fun i =>
    (Syntax.mkNumLit (toString (7 * i % n.getNat)) : Term)
  elabTerm (← `([$cs,*])) none

local elab "pairs% " m:num n:num : term => do
  let cs ← (Array.range m.getNat).mapM fun i => do
    let k : Term := Syntax.mkNumLit (toString (7 * i % n.getNat))
    `(($k, $k))
  elabTerm (← `([$cs,*])) none

gen_enum Small 60
instance : Ord Small := ⟨compareOn Small.ctorIdx⟩
instance : Std.TransOrd Small := inferInstanceAs (Std.TransCmp (compareOn Small.ctorIdx))

gen_enum Large 240
instance : Ord Large := ⟨compareOn Large.ctorIdx⟩
instance : Std.TransOrd Large := inferInstanceAs (Std.TransCmp (compareOn Large.ctorIdx))

#bench_decide set_enum60_45 : Small.c0 ∈ Std.ExtTreeSet.ofList (ctors% Small 45 60) compare
#bench_decide large set_enum240_45 : Large.c0 ∈ Std.ExtTreeSet.ofList (ctors% Large 45 240) compare
#bench_decide large set_enum240_90 : Large.c0 ∈ Std.ExtTreeSet.ofList (ctors% Large 90 240) compare
#bench_decide large set_enum240_180 :
    Large.c0 ∈ Std.ExtTreeSet.ofList (ctors% Large 180 240) compare

#bench_decide set_nat_45 : 0 ∈ Std.ExtTreeSet.ofList (nats% 45 1000) compare
#bench_decide large set_nat_90 : 0 ∈ Std.ExtTreeSet.ofList (nats% 90 1000) compare
#bench_decide large set_nat_180 : 0 ∈ Std.ExtTreeSet.ofList (nats% 180 1000) compare
#bench_decide large set_nat_360 : 0 ∈ Std.ExtTreeSet.ofList (nats% 360 1000) compare

#bench_decide map_nat_45 : (Std.ExtTreeMap.ofList (pairs% 45 1000) compare).get? 7 = some 7
#bench_decide large map_nat_90 : (Std.ExtTreeMap.ofList (pairs% 90 1000) compare).get? 7 = some 7
#bench_decide large map_nat_180 : (Std.ExtTreeMap.ofList (pairs% 180 1000) compare).get? 7 = some 7
#bench_decide large map_nat_360 : (Std.ExtTreeMap.ofList (pairs% 360 1000) compare).get? 7 = some 7
