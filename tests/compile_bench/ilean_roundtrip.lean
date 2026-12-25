import Lean.Server.Ilean

/-!
Measures the encoding and the decoding of a module artifact (`.ilean` file) with many references.
-/

def genIlean (n : Nat) : IO Lean.Server.Ilean := do
  let someLoc : Lean.Lsp.RefInfo.Location :=
    .mk ⟨⟨333, 444⟩, ⟨444, 555⟩⟩ <| some "A.Reasonably.Long.ParentDecl.Name.barfoo"

  let mut someUsages : Array Lean.Lsp.RefInfo.Location := #[]
  for _ in [0, 200] do
    someUsages := someUsages.push someLoc

  let someInfo : Lean.Lsp.RefInfo := {
      definition? := someLoc
      usages := someUsages
    }

  let mut refs : Lean.Lsp.ModuleRefs := .empty
  for i in *...n do
    let someIdent := Lean.Lsp.RefIdent.const s!"A.Reasonably.Long.Module.Name{i}" s!"A.Reasonably.Long.Declaration.Name.foobar{i}"
    refs := refs.insert someIdent someInfo

  return { module := `A.Reasonably.Long.Module.Name, directImports := #[], references := refs, decls := {} }

@[noinline]
def encode (ilean : Lean.Server.Ilean) : IO ByteArray := do
  return ilean.encode

@[noinline]
def decode (b : ByteArray)
    : IO (Except Lean.Server.Ilean.ReadError Lean.Server.Ilean.Decoded) := do
  return Lean.Server.Ilean.decode b

def main (args : List String) : IO Unit := do
  let n := (args[0]!).toNat!
  let ilean ← genIlean n
  let encodeStartTime ← IO.monoMsNow
  let b ← encode ilean
  let encodeEndTime ← IO.monoMsNow
  let encodeTime : Float := (encodeEndTime - encodeStartTime).toFloat / 1000.0
  IO.println s!"measurement: encode {encodeTime} s"
  let decodeStartTime ← IO.monoMsNow
  let r ← decode b
  let decodeEndTime ← IO.monoMsNow
  let decodeTime : Float := (decodeEndTime - decodeStartTime).toFloat / 1000.0
  IO.println s!"measurement: decode {decodeTime} s"
  if let .error e := r then
    IO.println s!"error: {e}"
