/-!
Check that a partially applied function shares a captured computation and leaves it unevaluated
when the returned function is never called. Also exercise an unannotated factory with multiple
setup bindings, further partial applications, inlining, and specialization.
-/

@[noinline] def build (rows : List Nat) : Nat :=
  dbgTrace "build" fun _ => rows.foldl (· + ·) 0

@[noinline] def makeProbe (rows : List Nat) : Nat → Nat :=
  let index := build rows
  fun key => index + key

@[noinline] def probeAll (rows keys : List Nat) : List Nat :=
  let probe := makeProbe rows
  keys.map probe

@[noinline] def scale (index : Nat) : Nat :=
  dbgTrace "scale" fun _ => index * 2

def addOffsets (index offset key : Nat) : Nat :=
  index + offset + key

def makeOffsetProbe (rows : List Nat) : Nat → Nat → Nat :=
  let index := build rows
  let scaled := scale index
  addOffsets scaled

@[noinline] def probeOffsets (probe : Nat → Nat → Nat) (keys : Array Nat) : Array Nat :=
  let atTen := probe 10
  let atTwenty := probe 20
  keys.map fun key => atTen key + atTwenty key

@[specialize] def makeSpecializedProbe (weight : Nat → Nat) (rows : List Nat) : Nat → Nat :=
  let index := build rows
  fun key => index + weight key

@[inline] def makeInlineProbe (rows : List Nat) : Nat → Nat :=
  let index := build rows
  fun key => index + key

@[noinline] def probeInline (rows keys : List Nat) : List Nat :=
  keys.map (makeInlineProbe rows)

def main : IO Unit := do
  IO.eprintln (probeAll [1, 2] [])
  IO.eprintln (probeAll [1, 2] [4, 5, 6])
  let probe := makeProbe [4, 5]
  IO.eprintln (probe 10, probe 20)
  IO.eprintln (probeOffsets (makeOffsetProbe [1, 2]) #[])
  IO.eprintln (probeOffsets (makeOffsetProbe [1, 2]) #[4, 5])
  IO.eprintln ([4, 5, 6].map (makeSpecializedProbe (· + 1) [1, 2]))
  IO.eprintln (probeInline [1, 2] [4, 5, 6])
