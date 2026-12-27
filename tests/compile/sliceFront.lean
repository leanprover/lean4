module
import Init.Data.String

/-! Check lookup at the front, interior and end of slices with multibyte characters. -/

example (s : String.Slice) : s.front = s.front?.getD default := rfl
example (s : String) : s.front = s.toSlice.front := rfl
example (s : String) : s.front = s.front?.getD default := String.front_eq

def check : Bool := Id.run do
  for text in ["", "ab", "aκ", "π🙂α", "/--", "--", "🍣a", "a\x00b"] do
    let s := ("🐈" ++ text ++ "!!").toSlice.drop 1 |>.dropEnd 2
    unless s.copy == text do return false
    unless s.front == text.toList.headD default do return false
    for n in [:text.length + 2] do
      unless (s.drop n).copy.toList == text.toList.drop n do return false
      let p := s.startPos.nextn n
      unless p.get? == text.toList[n]? do return false
      unless (s.drop n).front == text.toList[n]?.getD default do return false
    unless s.endPos.get?.isNone do return false
  return true

#guard check

public def main : IO Unit := do
  unless check do throw <| IO.userError "incorrect string operation"
