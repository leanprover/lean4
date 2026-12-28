module

/-! Byte comparisons with short constants, embedded zeroes and dynamically sized strings. -/

@[noinline] def marker (s : String) := "_".isPrefixOf s
@[noinline] def dotted (s : String) := "α\x00β".isPrefixOf s
@[noinline] def sameStart (s t : String) := s.isPrefixOf t

public def main : IO Unit := do
  for s in ["", "_", "__", "_β", "α", "α\x00", "α\x00β", "α\x00γ", "α\x00β_"] do
    unless marker s == (s.toList.head? == some '_') do
      throw <| IO.userError "bad byte comparison"
    let expected := s.toList.take 3 == ['α', '\x00', 'β']
    unless dotted s == expected && sameStart "α\x00β" s == expected do
      throw <| IO.userError "bad string comparison"
