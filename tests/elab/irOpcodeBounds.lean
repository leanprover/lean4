module
import Init

/-! Exercise decoded shift and xor instructions at the end of the opcode table after warmup. -/

@[noinline] def shiftMask (n k : UInt64) := (n ^^^ 0x8000000000000000) >>> k

#eval show IO Unit from do
  for i in [:256] do
    let n := i.toUInt64
    let k := i % 64
    let expected := ((2^63 + i) / 2^k).toUInt64
    unless shiftMask n k.toUInt64 == expected && shiftMask n 63 == 1 do
      throw <| IO.userError "invalid decoded shift"
