/-!
Interpreted code that reads an array slot and overwrites it: on an exclusive and on a shared array,
with `Nat` and `USize` indices, and with an element that the array contains twice.
-/

@[noinline] def exchange (xs : Array String) (i : Nat) (h : i < xs.size) (v : String) :
    String × Array String :=
  let old := xs[i]
  let ys := xs.set i v
  (old, ys)

@[noinline] def uexchange (xs : Array String) (i : USize) (h : i.toNat < xs.size) (v : String) :
    String × Array String :=
  let old := xs.uget i h
  let ys := xs.uset i v h
  (old, ys)

@[noinline] def mk (n : Nat) : Array String :=
  let s := toString (n + 1000)
  #[s, s, toString n]

def run (n : Nat) : Bool := Id.run do
  let xs := mk n
  if h : 1 < xs.size then
    let (a, ys) := exchange xs 1 h "x"
    -- `xs` is still in use, so the update copied it
    unless a == xs[0]! && xs[1]! == a && ys[1]! == "x" && ys[0]! == a do return false
  if h : (0 : USize).toNat < xs.size then
    let (a, ys) := uexchange xs 0 h "y"
    unless ys == #["y", a, toString n] do return false
    let zss := (Array.replicate 3 ys).modify 1 (·.push a)
    unless zss == #[ys, ys.push a, ys] do return false
  return true

#guard (List.range 3000).all run
