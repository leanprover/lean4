module

/-! Exercise unary calls with two fixed captures and distinguish partial and complete calls. -/

@[noinline, nospecialize] def runOnce {α β : Type} (f : α → β) (x : α) := f x

@[noinline] def merge (a b : Array String) (s : String) : Array String := (a ++ b).push s
@[noinline] def append (a : Array String) (s : String) := a.push s

def fixedTwo := some (merge #["a"] #["b"])
def fixedOne := some (append #["a"])

public def main (args : List String) : IO Unit := do
  let some g := fixedTwo | throw <| IO.userError "missing function"
  let some h := fixedOne | throw <| IO.userError "missing function"
  let a := #[toString args.length]
  let b := #["end"]
  let f := runOnce (runOnce merge a) b
  for i in [:128] do
    let s := toString i
    unless runOnce g s == #["a", "b", s] && runOnce h s == #["a", s] do
      throw <| IO.userError "wrong persistent arguments"
    unless runOnce f s == #[toString args.length, "end", s] do
      throw <| IO.userError "wrong local arguments"
  unless runOnce (runOnce (runOnce merge b) a) "!" == #["end", toString args.length, "!"] do
    throw <| IO.userError "wrong exclusive arguments"
