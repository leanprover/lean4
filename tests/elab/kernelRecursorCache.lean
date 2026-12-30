/-!
Tests that the kernel's `whnf_core` caches the result of reducing a recursor application.

`fibs (n+1)` reduces to a list whose tail is the recursor application `fibs n`. Computing the next
element reaches `fibs n` twice: as itself, and in the middle of reducing `(fibs (n+1)).tail`. Its
recursor should be reduced only once, so `Nat.rec` is unfolded once for each of `fibs 0`, …,
`fibs 20`.
-/

def fibs (n : Nat) : List Nat :=
  Nat.rec [1, 1] (fun _ l => (l.headD 0 + l.tail.headD 0) :: l) n

/--
trace: [diag] Diagnostics
  [kernel] unfolded declarations (max: 61, num: 9):
    [kernel] List.casesOn ↦ 61
    [kernel] List.rec ↦ 61
    [kernel] List.headD ↦ 41
    [kernel] List.getLastD.match_1 ↦ 41
    [kernel] Add.add ↦ 38
    [kernel] HAdd.hAdd ↦ 38
    [kernel] Nat.rec ↦ 21
    [kernel] List.tail ↦ 20
    [kernel] List.getLast?.match_1 ↦ 20
  use `set_option diagnostics.threshold <num>` to control threshold for reporting counters
-/
#guard_msgs in
set_option diagnostics true in
set_option diagnostics.threshold 10 in
theorem fibs_20 : (fibs 20).headD 0 = 17711 := by decide +kernel
