/-!
Parses a decimal numeral with many digits, as a string and as a literal, which takes subquadratic
time since parsing big numbers works by divide and conquer.
-/

def P : Nat := 2^61 - 1

def main : List String → IO Unit
  | [k] => do
    let s := String.ofList ((List.replicate (k.toNat! / 10) "3141592653".toList).flatten)
    let n := s.toNat!
    IO.println s!"{s.length} {n % P} {n.log2} {Lean.Syntax.decodeNatLitVal? s == some n}"
  | _ => throw <| IO.userError "give a number of digits"
