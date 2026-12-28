module

/-! Check ownership after moving increments into branches, with aliases and intervening updates. -/
public structure Packet where
  left : Array Nat
  right : Array Nat
  index : USize
  mark : UInt8

@[noinline] public def conditional (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  if save then (p, a, b) else (p, #[], #[])

@[noinline] public def keepLeft (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  if save then (p, a, b) else (p, a, #[])

public structure Wrap where
  p : Packet
  right : Array Nat

@[noinline] public def fallback (a : Packet) (b : Array Nat) (save : Bool) :=
  let c := a.left
  let d := a.right
  let p := Wrap.mk a b
  if save then (p, a, b) else (p, Packet.mk c d 0 0, c)

@[noinline] public def change (a : Array Nat) := a.push 22

@[noinline] public def intervening (a b : Array Nat) (i : USize) (m : UInt8) (save : Bool) :=
  let p := Packet.mk a b i m
  let c := change a
  if save then (p, c, b) else (p, c, #[])

public def main : IO Unit := do
  for i in [:256] do
    let f := i.toUInt8
    let n := i + 2^100
    for save in [false, true] do
      let a := #[n]
      let (p, l, r) := conditional a a i.toUSize f save
      let l := l.push 23
      let r := r.push 42
      unless p.index == i.toUSize && p.mark == f && p.left == #[n] && p.right == #[n] &&
          l == (if save then #[n,23] else #[23]) && r == (if save then #[n,42] else #[42]) do
        throw <| IO.userError "incorrect branch ownership"
      let (p, l, r) := keepLeft #[i] #[n] i.toUSize f save
      unless l.push 23 == #[i,23] && r == (if save then #[n] else #[]) &&
          p.left == #[i] && p.right == #[n] do throw <| IO.userError "lost field"
      let (p, l, r) := intervening #[i] #[n] i.toUSize f save
      unless l == #[i,22] && p.left == #[i] && r == (if save then #[n] else #[]) do
        throw <| IO.userError "intervening update"
      let c := #[i+1]
      let (w, p, r) := fallback ⟨a, c, i.toUSize, f⟩ c save
      unless w.p.left == a && w.right == c && p.left.push i == a.push i && p.right == c &&
          r == (if save then c else a) && p.mark == (if save then f else 0) do
        throw <| IO.userError "lost fallback reference"
