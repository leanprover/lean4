module

/-!
Consume projected arrays from exclusive and shared constructors. Both fields can refer to the same
array, and a drop of a larger constructor must still release any unused fields.
-/

inductive Packet where
  | single (a : Array Nat)
  | pair (a b : Array Nat)
  | triple (a b c : Array Nat)
  | other

@[noinline] def takePacket (p : Packet) : Array Nat :=
  match p with
  | .single a => a.push 1
  | .pair a b => (a.push b.size) ++ b
  | .triple a _ c => (a.push c.size) ++ c
  | .other => #[]

@[noinline] def takePair (p : Array Nat × Array Nat) : Array Nat :=
  p.1.push p.2.size ++ p.2

@[noinline] def makePacket (n : Nat) : Packet :=
  let a := #[n]
  match n % 3 with
  | 0 => .single a
  | 1 => .pair a a
  | _ => .triple a #[n+1] a

@[noinline] def makePair (n : Nat) : Array Nat × Array Nat :=
  let a := #[n]
  (a, a)

@[noinline] def useThree (a b c : Array Nat) : Array Nat :=
  a.push 2 ++ b.push 3 ++ c.push 4

@[noinline] def usePacket (p : Packet) : Array Nat :=
  match p with
  | .single a => useThree a a a
  | .pair a b => useThree a b a
  | .triple a _ c => useThree a a c
  | .other => #[]

@[noinline] def usePair (p : Array Nat × Array Nat) : Array Nat :=
  useThree p.1 p.2 p.1

@[noinline] def checkShared (p : @& Packet) (q : @& (Array Nat × Array Nat))
    (expected : @& Array Nat) (n : Nat) : Bool :=
  takePacket p == expected && takePair q == #[n, 1, n]

@[noinline] def checkThree (p : @& Packet) (q : @& (Array Nat × Array Nat)) (n : Nat) : Bool :=
  let expected := #[n, 2, n, 3, n, 4]
  usePacket p == expected && usePair q == expected

@[noinline] def takeNested (p : Array Nat × (Array Nat × Array Nat)) : Array Nat :=
  p.2.1.push 4

@[noinline] def takeDeep (p : (Array Nat × (Array Nat × Array Nat)) × Nat) : Array Nat :=
  p.1.2.1.push 5

@[noinline] def checkNested (p : @& (Array Nat × (Array Nat × Array Nat))) (n : Nat) : Bool :=
  takeNested p == #[n, 4] && takeDeep (p, n) == #[n, 5] && p.2.1 == #[n]

public def main : IO Unit := do
  for n in [:200] do
    let nested := (#[n+1], makePair n)
    unless checkNested nested n && takeNested nested == #[n, 4] &&
        takeDeep ((#[n], #[n+1], #[n+2]), n) == #[n+1, 5] do
      throw <| IO.userError "nested projections"
    let p := makePacket n
    let q := makePair n
    let expected := if n % 3 == 0 then #[n, 1] else #[n, 1, n]
    unless checkShared p q expected n do
      throw <| IO.userError "shared constructor"
    unless takePacket p == expected && takePair q == #[n, 1, n] do
      throw <| IO.userError "exclusive constructor"
    let p := makePacket n
    let q := makePair n
    unless checkThree p q n do
      throw <| IO.userError "multiple references from a shared constructor"
    let more := #[n, 2, n, 3, n, 4]
    unless usePacket p == more && usePair q == more do
      throw <| IO.userError "multiple references from an exclusive constructor"
    unless usePacket (.triple #[n] #[] #[n+1]) == #[n, 2, n, 3, n+1, 4] &&
        usePair (#[n], #[n+1]) == #[n, 2, n+1, 3, n, 4] do
      throw <| IO.userError "multiple references from distinct fields"
