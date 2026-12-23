module

/-! Exercise bounded string operations at every byte index, including UTF-8 continuation bytes. -/

open String

@[noinline] def check (s : String) (i : Nat) : IO Unit := do
  let p : Pos.Raw := ⟨i⟩
  if h : p < s.rawEndPos then
    unless s.getUTF8Byte p h == s.toByteArray[i]! do
      throw <| IO.userError s!"incorrect byte at {i}"
  if h : ¬p.atEnd s then
    unless p.get' s h == p.get s && p.next' s h == p.next s do
      throw <| IO.userError s!"incorrect character or advance at {i}"

public def main : IO Unit := do
  for s in ["", "\x00", "xa\x00yz", "é✓😃Z", "∀α", "🙂𐐷💯", String.ofList (List.replicate 128 'ü')] do
    for i in [:s.utf8ByteSize + 1] do check s i
    for i in [2^31, 2^63 - 1, 2^63, 2^128] do check s i
