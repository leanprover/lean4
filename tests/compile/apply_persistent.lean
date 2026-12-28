module

/-! Exercise calls with zero to two fixed captures and distinguish partial and complete calls. -/

@[noinline, nospecialize] def runOnce {α β : Type} (f : α → β) (x : α) := f x

@[noinline] def merge (a b : Array String) (s : String) : Array String := (a ++ b).push s
@[noinline] def append (a : Array String) (s : String) := a.push s

def fixedTwo := some (merge #["a"] #["b"])
def fixedOne := some (append #["a"])

@[noinline, nospecialize] def runPair {α β γ : Type} (f : α → β → γ) (x : α) (y : β) := f x y

@[noinline, nospecialize] def runTriple {α β γ δ : Type} (f : α → β → γ → δ) (x : α) (y : β) (z : γ) :=
  f x y z

@[noinline] def combine (a b : Array String) (s t : String) : Array String :=
  ((a ++ b).push s).push t

def pairOne := some (merge #["a"])
def pairTwo := some (combine #["a"] #["b"])

def checkPairs (a b : Array String) : IO Unit := do
  let some f := pairOne | throw <| IO.userError "missing function"
  let some g := pairTwo | throw <| IO.userError "missing function"
  let partialCall := runPair combine a b
  for i in [:128] do
    let s := toString i
    unless runPair f b s == (#["a"] ++ b).push s &&
        runPair g s "!" == #["a", "b", s, "!"] &&
        runTriple merge a b s == (a ++ b).push s &&
        runPair partialCall s "!" == ((a ++ b).push s).push "!" &&
        runOnce (runPair (combine a) b s) "!" == ((a ++ b).push s).push "!" do
      throw <| IO.userError "wrong argument order"

public def main (args : List String) : IO Unit := do
  let some g := fixedTwo | throw <| IO.userError "missing function"
  let some h := fixedOne | throw <| IO.userError "missing function"
  let a := #[toString args.length]
  let b := #["end"]
  checkPairs a b
  let f := runOnce (runOnce merge a) b
  for i in [:128] do
    let s := toString i
    unless runOnce g s == #["a", "b", s] && runOnce h s == #["a", s] do
      throw <| IO.userError "wrong persistent arguments"
    unless runOnce f s == #[toString args.length, "end", s] do
      throw <| IO.userError "wrong local arguments"
  unless runOnce (runOnce (runOnce merge b) a) "!" == #["end", toString args.length, "!"] do
    throw <| IO.userError "wrong exclusive arguments"
