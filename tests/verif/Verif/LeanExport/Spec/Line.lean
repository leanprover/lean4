module

/-!
# Specification: the lines of an export

An export is read line by line. `lineAt b i` is the line that starts at position `i` of `b`: its
bytes up to the first newline (byte 10), or up to the end of the array when no newline follows.
`nextLine b i` is where the following line starts: just past that newline, or `0` when there is
none (the line is the last one, and may be incomplete).

The scanner reads `b` with machine-word positions, so it sees the array's first `b.usize.toNat`
bytes: the whole array whenever it fits in memory.
-/

@[expose] public section

namespace LeanExport.Scan

/-- The bytes of the line at `i`: up to its newline, or to the end. -/
def lineAt (b : ByteArray) (i : USize) : ByteArray :=
  ⟨⟨((b.data.toList.take b.usize.toNat).drop i.toNat).takeWhile (· != 10)⟩⟩

/-- Where the line after the one at `i` begins: past the newline that ends it, or `0` when no
newline does. -/
def nextLine (b : ByteArray) (i : USize) : USize :=
  let rest := (b.data.toList.take b.usize.toNat).drop i.toNat
  let line := rest.takeWhile (· != 10)
  if line.length < rest.length then (i.toNat + line.length + 1).toUSize else 0

end LeanExport.Scan
