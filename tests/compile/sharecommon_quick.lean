module
import Init

/-!
Test sharing of equal arrays, constructors and terminals alongside repeated references
and distinct values after the local sharing table grows.
-/

private structure Entry where
  text : String
  bytes : ByteArray
  tag : Nat
  deriving BEq, Inhabited

@[noinline] private def entry (i capacity tag : Nat) : Entry :=
  { text := toString i, bytes := (ByteArray.emptyWithCapacity capacity).push i.toUInt8, tag }

private unsafe def check (xs : Array (Array Entry)) : IO Unit := do
  let ys := ShareCommon.shareCommon xs
  unless xs == ys do throw <| IO.userError "sharing changed the data"
  for i in [:256] do
    let a := ys[i]!
    unless ptrEq a ys[i + 256]! && ptrEq a ys[i + 512]! do
      throw <| IO.userError "equal arrays were not shared"
    let b := ys[i + 768]!
    if ptrEq a b || ptrEq a[0]! b[0]! then
      throw <| IO.userError "distinct entries were shared"
    unless ptrEq a[0]!.bytes b[0]!.bytes && ptrEq a[0]!.text b[0]!.text do
      throw <| IO.userError "equal terminals were not shared"

private structure Node where
  left : Entry
  right : Entry
  data : UInt64
  deriving BEq, Inhabited

private unsafe def checkNodes : IO Unit := do
  let make := fun (capacity : Nat) (data : UInt64) =>
    (Array.range 256).map fun i =>
      let e := entry i capacity 0
      Node.mk e e (data + i.toUInt64)
  let xs := make 1 0 ++ make 32 0 ++ make 64 0x8000000000000000
  let ys := ShareCommon.shareCommon xs
  unless xs == ys do throw <| IO.userError "sharing changed a node"
  for i in [:256] do
    let a := ys[i]!
    let b := ys[i + 512]!
    unless ptrEq a ys[i + 256]! && ptrEq a.left b.right do
      throw <| IO.userError "equal nodes or children were not shared"
    if ptrEq a b then throw <| IO.userError "sharing ignored the high bit of a scalar"

private inductive Small where
  | single (e : Entry)
  | pair (e f : Entry)
  | tagged (e : Entry) (tag : UInt64)
  deriving BEq, Inhabited

private unsafe def checkSmall : IO Unit := do
  let make := fun (capacity i : Nat) =>
    let a := entry i capacity 0
    let b := entry i capacity 1
    #[Small.single a, .single b, .pair a b, .pair b a,
      .tagged a 0, .tagged a 0x8000000000000000]
  let rows := (Array.range 256).map fun i => make 1 i ++ make 32 i
  let result := ShareCommon.shareCommon rows
  unless rows == result do throw <| IO.userError "sharing changed a small constructor"
  for row in result do
    for i in [:6] do
      unless ptrEq row[i]! row[i + 6]! do
        throw <| IO.userError "equal small constructors were not shared"
      if ptrEq row[i]! row[i ^^^ 1]! then
        throw <| IO.userError "distinct small constructors were shared"

public unsafe def main : IO Unit := do
  let xs := (Array.range 256).map fun i => #[entry i 1 0]
  let ys := (Array.range 256).map fun i => #[entry i 32 0]
  let zs := (Array.range 256).map fun i => #[entry i 64 1]
  let input := xs ++ xs ++ ys ++ zs
  check input
  check (ShareCommon.shareCommon input)
  checkNodes
  checkSmall
