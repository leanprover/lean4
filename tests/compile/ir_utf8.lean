module
import Init

/-! Exercise interpreted UTF-8 reads and position advances on one- to four-byte characters. -/

@[noinline] private def readChar (s : String) (p : s.Pos) (h : p ≠ s.endPos) : Char × s.Pos :=
  (p.get h, p.next h)

public def main (args : List String) : IO Unit := do
  let s := (String.ofList ['a', 'λ', '語', '😀', '\x00']) ++ toString args.length
  for _ in [:128] do
    let mut p := s.startPos
    for c in s.toList do
      if h : p ≠ s.endPos then
        let (v, q) := readChar s p h
        unless v == c && q.offset.byteIdx == p.offset.byteIdx + c.utf8Size do
          throw <| IO.userError "invalid character or byte count"
        p := q
      else
        throw <| IO.userError "reached end of string early"
    unless p == s.endPos do throw <| IO.userError "unexpected trailing characters"
