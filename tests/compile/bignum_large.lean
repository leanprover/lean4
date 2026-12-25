/-!
Tests big `Nat` multiplication and division on large and unbalanced operands, which use Karatsuba
multiplication and Newton division (`Init.Data.Nat.Big`), and printing and parsing by divide and
conquer. Except for the last three lines, the expected output was produced with the former GMP-based
implementation.
-/

def P : Nat := 2^61 - 1

def digest (n : Nat) : String := s!"{n % P} {n.log2}"

/-- `3^2400`, a literal above the divide-and-conquer parsing threshold. -/
def lit : Nat :=
  123313699526477253432737743221759831638595141060516462075484818741283290075518589052677097304176684050669795273879415397367309979082696516036369176239929230311362991064820698529655266740728392470112830808416843590877540516945476272590696463519123953959624686805331202089975870459906024364344753141525179393739878754178201304792154064857882570138590040421154797110654473000598026876218335517803795124666490161840490461191302235546737401214868545498450121599766714209531751755863682812189392535845174765674499004303736303984811561708542800405032198006279564569834078717442236377637183953025868484980540642899360979838439095415033514583954183232421088191023547782930152722633911002271770973550421936763192623657212525472548353565682292234390687221224579501254743349986993823528702937091846273539865765944119402155063516078612641690045254131829219247567028723469172060503978457605512960885310138051096399857602310217852002006482585431886215035400041861379127364296052425837798284291304579271411982916208724604395934286793928581307982505888628652772828111697373382001968656809399498591695055273528848656165220740008580894755143220883190431016164528001

/-- Inserts `_` between groups of seven characters. -/
def sep (s : String) : String := Id.run do
  let mut r := ""
  let mut i := 0
  for c in s.toList do
    if i > 0 && i % 7 == 0 then r := r.push '_'
    r := r.push c
    i := i + 1
  return r

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def main : IO Unit := do
  let a := 3^200000
  let b := 7^150000
  IO.println (digest (a * b))
  IO.println (digest ((2^100000 - 1) * (2^100000 - 1)))
  IO.println (digest ((2^200000 - 1) * (2^3001 + 12345)))
  IO.println (digest (a * 1000000007))
  IO.println (digest (fact 4000))
  IO.println (digest ((a * b + 17) / b))
  IO.println (digest ((a * b + 17) % a))
  IO.println (digest ((a * b) / (2^5000 + 1)))
  IO.println (Nat.gcd (a * 2^1000) (b * 6^500) == 3^500 * 2^500)
  IO.println (toString (fact 1000)).length
  -- Newton division: exact multiples, remainder `b - 1`, and divisors `2^k - 1` and `2^k`
  let c := 5^170000
  let d := 3^250000
  IO.println (digest ((d * c) / c))
  IO.println (digest ((d * c + c - 1) / c))
  IO.println (digest ((d * c + c - 1) % c))
  IO.println (digest ((b * b) / (2^400000 - 1)))
  IO.println (digest ((b * b) % (2^400000 - 1)))
  IO.println (digest ((b * b) / 2^400000))
  IO.println (digest ((d * d) / (d + 1)))
  IO.println (digest ((d * d) % (d + 1)))
  -- quotient just above the threshold
  IO.println (digest ((c * 2^393300 + 3) / c))
  -- printing and parsing by divide and conquer
  let s := toString a
  IO.println s!"{s.length} {s.toNat! == a}"
  IO.println s!"{(sep s).toNat? == some a} {("-" ++ sep s).toInt? == some (-(a : Int))} \
    {(sep s ++ "_").toNat?.isNone} {("00" ++ s).toNat! == a} {(s ++ "x").toNat?.isNone}"
  IO.println s!"{digest lit} {lit == 3^2400}"
