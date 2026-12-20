/-! `ByteArray.copySlice` with heap-allocated (bignum) offsets and lengths, extending `16801.lean`. -/

def main (args : List String) : IO Unit := do
  -- Depends on `args` so that it is a heap `Nat` rather than a persistent constant.
  let huge := 2 ^ 64 + args.length
  let src := ByteArray.mk #[10, 11, 12, 13]
  let dst := ByteArray.mk #[1, 2, 3]
  IO.println (src.copySlice huge dst 0 2).toList
  IO.println (src.copySlice 0 dst huge 2).toList
  IO.println (src.copySlice 1 dst 1 huge).toList
  IO.println (src.copySlice huge dst huge huge).toList
