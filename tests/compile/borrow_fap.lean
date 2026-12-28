module

/-! Check fields that are used with the parent and fields retained past its release. -/

structure Holder where
  items : Array Nat
  len : Nat

@[noinline] def wrap (xs : Array Nat) : Holder := ⟨xs, xs.size⟩
@[noinline] def readItems (xs : @& Array Nat) (h : @& Holder) := xs.size + h.len
@[noinline] def readRev (h : @& Holder) (xs : @& Array Nat) := xs[0]! + h.len
@[noinline] def extend (xs : Array Nat) (h : @& Holder) := xs.push h.len
@[noinline] def forward (xs : @& Array Nat) (h : @& Holder) :=
  if h.len == 0 then #[] else xs

@[noinline] def lengthSum (xs : Array Nat) :=
  let h := wrap xs
  readItems h.items h

@[noinline] def firstPlusLen (xs : Array Nat) :=
  let h := wrap xs
  readRev h h.items

@[noinline] def update (xs : Array Nat) :=
  let h := wrap xs
  extend h.items h

@[noinline] def keep (xs : Array Nat) :=
  let h := wrap xs
  (readItems h.items h, h.items)

@[noinline] def getBack (xs : Array Nat) :=
  let h := wrap xs
  forward h.items h

public def main : IO Unit := do
  for i in [:200] do
    let x := 2^90 + i
    let xs := #[x,i]
    unless firstPlusLen #[x] == x + 1 && lengthSum #[x, x, i] == 6 &&
        update xs == #[x,i,2] && xs == #[x,i] && keep xs == (4,xs) &&
        getBack #[x] == #[x] && getBack #[] == #[] do
      throw <| IO.userError "incorrect lifetime for borrowed payload"
