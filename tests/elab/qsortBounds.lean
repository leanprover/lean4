module

/-! Check quicksort's permutation of tied keys, subarray bounds and oversized indices. -/

private def sortTests : Bool := Id.run do
  let xs := #[(3, 0), (1, 1), (2, 2), (3, 3), (2, 4), (2, 5), (0, 6)]
  let lt := fun (x y : Nat × Nat) => decide (x.1 < y.1)
  let sorted := xs.qsort lt
  let part := xs.qsort lt 1 5
  let huge := 2 ^ 100 + 1
  return sorted.map Prod.snd == #[6, 1, 2, 5, 4, 0, 3] &&
    part.map Prod.snd == #[0, 1, 5, 2, 4, 3, 6] &&
    xs.qsort lt 1 huge == xs.qsort lt 1 6 &&
    xs.qsort lt huge huge == xs && xs.qsort lt 4 3 == xs &&
    xs.map Prod.snd == Array.range 7

#guard sortTests
#guard ((#[] : Array Nat).qsort (· < ·)).isEmpty
#guard #[11].qsort (· < ·) == #[11]
