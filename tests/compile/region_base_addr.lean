module

import all Lean.CompactedRegion

open Lean

/-!
Tests that the base addresses of compacted regions lie in an address range that the process itself
leaves free.

A region is mapped at the base address that its key determines. If that address is taken, the region
is copied to another address and all pointers into it need a fixup, including those of regions that
depend on it. Loading a snapshot of `import Lean` maps thousands of regions, so it is slow in every
process that puts one large mapping between them.
-/

/-- The range of base addresses, from 8 TiB to 111 TiB. -/
def lo : Nat := 0x080000000000
def hi : Nat := 0x6f0000000000

structure Mapping where
  start : Nat
  stop  : Nat
  path  : String

def parseHex (s : String) : Nat :=
  s.foldl (init := 0) fun n c =>
    16 * n + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)

/-- The memory mappings of this process, by increasing address. -/
def readMappings : IO (Array Mapping) := do
  let mut result := #[]
  for line in ← IO.FS.lines "/proc/self/maps" do
    -- `start-stop perms offset dev inode path`
    let fields := line.splitOn " " |>.filter (· ≠ "")
    let [start, stop] := fields[0]!.splitOn "-" | throw <| IO.userError s!"unexpected line: {line}"
    result := result.push {
      start := parseHex start, stop := parseHex stop, path := " ".intercalate (fields.drop 5) }
  return result

def isRegionFile (path : String) : Bool :=
  [".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".snap"].any fun ext => path.endsWith ext

/--
Checks that no mapping other than a region overlaps the range of base addresses. The kernel puts the
executable and the `brk` heap after it inside the range. Both are small.
-/
def checkMappings : IO Unit := do
  let exe := (← IO.appPath).toString
  let mut exeEnd := 0
  for m in ← readMappings do
    if m.path == exe || m.path == "[heap]" || (m.path == "" && m.start == exeEnd) then
      exeEnd := m.stop
    else if !isRegionFile m.path && m.start < hi && lo < m.stop then
      throw <| IO.userError
        s!"mapping '{m.path}' of {m.stop - m.start} bytes at {m.start} is in the range of base addresses"

/--
Checks the base address of a region for each of `n` keys. If `mapped`, also checks that the region is
mapped at this address.
-/
unsafe def checkBaseAddrs (n : Nat) (mapped : Bool) : IO Unit := do
  let file : System.FilePath := "_tmp_region_base_addr.olean"
  for i in [0:n] do
    let key := (`RegionBaseAddr).num i
    discard <| CompactedRegion.save file key i #[] none
    let (j, region) ← CompactedRegion.read (α := Nat) file #[]
    let addr := region.baseAddr.toNat
    let isMapped := region.isMemoryMapped
    unless i == j do throw <| IO.userError s!"read {j} instead of {i}"
    region.free
    unless lo ≤ addr && addr < hi do
      throw <| IO.userError s!"base address {addr} of key {key} is out of range"
    if mapped && !isMapped then
      throw <| IO.userError s!"region of key {key} is not mapped at {addr}"
  IO.FS.removeFile file

/-- With the argument `sanitizer`, checks only the base addresses. -/
public unsafe def main (args : List String) : IO Unit := do
  let mappings := System.Platform.isLinux && !args.contains "sanitizer"
  checkBaseAddrs 1000 (mapped := mappings)
  if mappings then checkMappings
