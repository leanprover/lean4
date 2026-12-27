/-!
Prints a power of 7 with many decimal digits, which takes subquadratic time since printing big
numbers works by divide and conquer (#5771).
-/

def main : List String → IO Unit
  | [e] => IO.println (toString (7 ^ e.toNat!)).length
  | _ => throw <| IO.userError "give an exponent"
