module

/-!
Equation lemmas of a `match` on 32 or more string literals in an exposed public definition of a
module (#17095).
-/

@[expose] public def f : Option String → Nat
  | some "s0" => 0
  | some "s1" => 1
  | some "s2" => 2
  | some "s3" => 3
  | some "s4" => 4
  | some "s5" => 5
  | some "s6" => 6
  | some "s7" => 7
  | some "s8" => 8
  | some "s9" => 9
  | some "s10" => 10
  | some "s11" => 11
  | some "s12" => 12
  | some "s13" => 13
  | some "s14" => 14
  | some "s15" => 15
  | some "s16" => 16
  | some "s17" => 17
  | some "s18" => 18
  | some "s19" => 19
  | some "s20" => 20
  | some "s21" => 21
  | some "s22" => 22
  | some "s23" => 23
  | some "s24" => 24
  | some "s25" => 25
  | some "s26" => 26
  | some "s27" => 27
  | some "s28" => 28
  | some "s29" => 29
  | some "s30" => 30
  | some "s31" => 31
  | _ => 0

example : f (some "s31") = 31 := by simp [f]
example : f none = 0 := by simp [f]

@[expose] public def g : String → Nat
  | "s0" => 0
  | "s1" => 1
  | "s2" => 2
  | "s3" => 3
  | "s4" => 4
  | "s5" => 5
  | "s6" => 6
  | "s7" => 7
  | "s8" => 8
  | "s9" => 9
  | "s10" => 10
  | "s11" => 11
  | "s12" => 12
  | "s13" => 13
  | "s14" => 14
  | "s15" => 15
  | "s16" => 16
  | "s17" => 17
  | "s18" => 18
  | "s19" => 19
  | "s20" => 20
  | "s21" => 21
  | "s22" => 22
  | "s23" => 23
  | "s24" => 24
  | "s25" => 25
  | "s26" => 26
  | "s27" => 27
  | "s28" => 28
  | "s29" => 29
  | "s30" => 30
  | "s31" => 31
  | _ => 0

example : g "s31" = 31 := by simp [g]
example : g "t" = 0 := by simp [g]
