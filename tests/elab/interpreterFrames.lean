module

/-!
Exercise argument movement in interpreted calls, self tail calls with overlapping
arguments, and calls through closures with live variables in the caller.
-/

meta section

@[noinline] def rotate (n : Nat) (a b c : String) : String :=
  match n with
  | 0 => a ++ b ++ c
  | n+1 => rotate n b c a

@[noinline] def callTwice (f : String → String) (x : String) : String :=
  f x ++ f (x ++ "!")

@[noinline] def nest (n : Nat) (x : String) : Nat :=
  match n with
  | 0 => (callTwice (rotate 10000 x "b") "c").length
  | n+1 =>
    let v := rotate (n % 3) x "d" "e"
    let k := nest n x
    k + v.length

#guard rotate 10000 "a" "b" "c" == "bca"
#guard callTwice (rotate 10000 "a" "b") "c" == "bcabc!a"
#guard nest 200 "a" == 607
