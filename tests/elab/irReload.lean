module
import Init

/-! Check frame-relative slot access after nested interpreted calls and native callbacks. -/

@[noinline, nospecialize] def bounced (f : Nat → Nat) (n : Nat) := f n

@[noinline] def descend (xs : Array Nat) (seed : Nat) : Nat → Nat
  | 0 => seed
  | k + 1 =>
    let i := k % xs.size
    let saved := toString k
    let inner := descend xs seed k
    let out := bounced (fun n => n + saved.toNat!) inner
    out + xs[i]!

#eval show IO Unit from do
  for d in [3, 20, 128, 4, 256, 160, 24] do
    let n := 2^80 + d
    let s := descend #[11, 11, 11] n d
    unless s == n + 11*d + d*(d-1)/2 do throw <| IO.userError "incorrect frame {d}"
