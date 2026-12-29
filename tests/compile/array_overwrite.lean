module

/-! Array overwrites in specialized map loops must preserve shared inputs and heap elements. -/

@[noinline] def firsts (xs : Array (Nat × Nat)) := xs.map Prod.fst

@[noinline] def bump (n : Nat) := n + 1

@[noinline] def bumpAll (xs : Array Nat) := xs.map bump

@[noinline] def updateChoice (xs : Array (Option Nat)) (i : Nat) :=
  xs.modify i fun
    | none => some 0
    | some n => some (bump n)

@[noinline] def retain (xs : @& Array Nat) := (xs, xs.size)

@[noinline] def escaping (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  let r := retain ys
  (r, ys.set i v (by simpa [ys]))

@[noinline] def overwrite (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  ys.set i v (by simpa [ys])

@[noinline] def zeroIndex (xs : Array Nat) (v : Nat) (h : 0 < xs.size) :=
  let ys := xs.set 0 0
  ys.set 0 v (by simpa [ys])

@[noinline] def snapshot (xs : Array Nat) (i v : Nat) (h : i < xs.size) :=
  let ys := xs.set i 0
  (ys, ys.set i v (by simpa [ys]))

@[noinline] def useUnit (u : Unit) : Nat := if u == () then 1 else 2
def popAndPush (xs : Array (Array Nat)) (n : Nat) : Array (Array Nat) × Unit :=
  let v := useUnit ()
  (xs.modify n (fun row => row.push v), ())

@[noinline] def stepArray (xs : Array Nat) : Option (Array Nat) :=
  if xs.isEmpty then none else some (xs.push 9)

def tryRows (xs : Array (Array Nat)) :=
  xs.mapFinIdxM fun i a _ => if i == 0 then some a else stepArray a

public def main : IO Unit := do
  unless firsts #[] == #[] do throw <| IO.userError "empty"
  for n in [7, 2^80, 2^120] do
    let xs := #[(n, n+1), (n+1, n)]
    unless firsts xs == #[n, n+1] && xs == #[(n, n+1), (n+1, n)] do
      throw <| IO.userError "shared"
    unless firsts #[(n+2, n), (n+3, n+1)] == #[n+2, n+3] do
      throw <| IO.userError "fresh"
    unless zeroIndex #[n, n+1] (n+2) (by simp) == #[n+2, n+1] do
      throw <| IO.userError "placeholder used as the index"
    unless overwrite #[n, n+1] 0 n (by simp) == #[n, n+1] do
      throw <| IO.userError "aliased element"
    unless snapshot #[n] 0 (n+1) (by simp) == (#[0], #[n+1]) do
      throw <| IO.userError "snapshot"
    unless escaping #[n] 0 (n+1) (by simp) == ((#[0], 1), #[n+1]) do
      throw <| IO.userError "escaping borrow"
    let ys := #[n, n+1, n]
    unless bumpAll ys == #[n+1, n+2, n+1] && ys == #[n, n+1, n] do
      throw <| IO.userError "map"
    let zs := #[some n, none]
    unless updateChoice zs 0 == #[some (n+1), none] && updateChoice zs 1 == #[some n, some 0] &&
        updateChoice zs 2 == zs && zs == #[some n, none] do
      throw <| IO.userError "modify"
    let rows := #[#[], #[n]]
    unless tryRows rows == some #[#[], #[n, 9]] && tryRows #[#[n], #[]] == none do
      throw <| IO.userError "early exit"
    unless (popAndPush rows 1).1 == #[#[], #[n, 1]] && rows == #[#[], #[n]] do
      throw <| IO.userError "shared placeholder"
