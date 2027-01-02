/-!
Kernel reduction of `Array` search operations (`findIdx?`, `findFinIdx?`, `idxOf?`, `isPrefixOf`,
`firstM`, `findSomeRevM?`, `takeWhile`, `popWhile`, `zipWithAll`, `partition`, `unzip`,
`eraseReps`). Their reference implementations go through `Array.toList`, so `decide +kernel`
is linear in the array size. With the previous index-based loops these examples took minutes or
ran out of memory.
-/

def xs : Array Nat := (List.range 2048).toArray
def ps : Array (Nat × Nat) := ((List.range 2048).map fun i => (i, i + 1)).toArray
def rs : Array Nat := ((List.range 2048).map (· / 2)).toArray

example : xs.findIdx? (· == 2047) = some 2047 := by decide +kernel
example : xs.findIdx? (· == 3000) = none := by decide +kernel
example : (xs.findFinIdx? (· == 2047)).map (·.val) = some 2047 := by decide +kernel
example : xs.idxOf? 2047 = some 2047 := by decide +kernel
example : xs.idxOf 3000 = 2048 := by decide +kernel
example : xs.isPrefixOf (xs.push 0) = true := by decide +kernel
example : xs.firstM (fun i => if i == 2047 then some i else none) = some 2047 := by decide +kernel
example : xs.findSomeRev? (fun i => if i == 0 then some i else none) = some 0 := by decide +kernel
example : xs.findRev? (· == 0) = some 0 := by decide +kernel
example : (xs.takeWhile (· < 2000)).size = 2000 := by decide +kernel
example : (xs.popWhile (· > 10)).size = 11 := by decide +kernel
example : (xs.zipWithAll (fun a b => a.getD 0 + b.getD 0) #[1, 2]).size = 2048 := by decide +kernel
example : (xs.partition (· % 2 == 0)).1.size = 1024 := by decide +kernel
example : ps.unzip.2.size = 2048 := by decide +kernel
example : rs.eraseReps.size = 1024 := by decide +kernel

/-! These used well-founded recursion, so the elaborator's `decide` could not evaluate them. -/

example : #[1, 2, 3].findIdx? (· == 3) = some 2 := by decide
example : #[1, 2, 3].idxOf? 3 = some 2 := by decide
example : #[1, 2].isPrefixOf #[1, 2, 3] = true := by decide
example : #[1, 2, 3].takeWhile (· < 3) = #[1, 2] := by decide
example : #[1, 2, 3].popWhile (· > 1) = #[1] := by decide
example : #[1, 2].zipWithAll (fun a b => (a, b)) #[3] = #[(some 1, some 3), (some 2, none)] := by
  decide

/-! Symbolic arrays. -/

example (a b : Nat) : #[a, b].findIdx? (fun _ => false) = none := rfl
example (a b : Nat) : #[a, b].firstM (m := Option) (fun _ => (none : Option Nat)) = none := rfl
example (a b : Nat) : #[a, b].takeWhile (fun _ => true) = #[a, b] := rfl
example (a b : Nat) : #[a, b].popWhile (fun _ => false) = #[a, b] := rfl
example (a b c d : Nat) : #[(a, b), (c, d)].unzip = (#[a, c], #[b, d]) := rfl

/-! Compiled code still uses the index-based implementations. -/

/-- info: (some 2047, some 2047, true, 2000, 11, 1024, 1024) -/
#guard_msgs in
#eval (xs.findIdx? (· == 2047), xs.idxOf? 2047, xs.isPrefixOf (xs.push 0),
  (xs.takeWhile (· < 2000)).size, (xs.popWhile (· > 10)).size,
  (xs.partition (· % 2 == 0)).1.size, rs.eraseReps.size)
