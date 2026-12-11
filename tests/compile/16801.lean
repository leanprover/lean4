def main (args : List String) : IO Unit := do
  let k := args.length
  let src := (ByteArray.mk #[1, 2, 3]).extract 0 (3 + k)
  let dst := (ByteArray.mk #[9, 9]).extract 0 (2 + k)
  let srcOff := 2^64
  IO.println s!"src {src.toList} dst {dst.toList} srcOff {srcOff}"
  let r := src.copySlice srcOff dst 0 1
  IO.println s!"result {r.toList}"
