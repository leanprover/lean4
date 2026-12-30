module

/-! Exercise projections of generic, concrete, scalar, nested option and void-only constructors. -/

private inductive Token where
  | empty (x : ST.Internal.Void Unit)
  | full (n : Nat)

@[noinline] private def retainToken (p : @& (Token × Nat)) := some p.1
@[noinline] private def duplicateToken (o : @& Option Token) : Option (Token × Token) :=
  match o with
  | some t => some (t, t)
  | none => none

@[noinline] private def first {α : Type} (p : @& (α × Nat)) := p.1
@[noinline] private def getStr (o : @& Option String) := o.getD "missing"
@[noinline] private def getArray (o : @& Option (Array Nat)) := o.getD #[]
@[noinline] private def getOptional (o : @& Option (Option String)) := o.getD (some "default")
@[noinline] private def getUInt64 (p : @& (UInt64 × Nat)) := p.1
@[noinline] private def getUInt8 (p : @& (UInt8 × Nat)) := p.1
@[noinline] private def getUInt32 (p : @& (UInt32 × Nat)) := p.1
@[noinline] private def getNat (p : @& (Nat × Nat)) := p.1

public def main (args : List String) : IO Unit := do
  let t := Token.empty (ST.Internal.Void.mk ())
  unless (retainToken (t, args.length)).isSome && (duplicateToken (some t)).isSome do
    throw <| IO.userError "lost a void-only constructor"
  for n in [:512] do
    let s := toString (args.length+n)
    let a := #[n, n+1]
    let b := if n % 2 == 0 then n else n+2^100
    unless first (s,n) == s && getStr (some s) == s && getStr none == "missing" do
      throw <| IO.userError "wrong string"
    unless (getArray (some a)).push b == #[n, n+1, b] && a.size == 2 && getArray none == #[] do
      throw <| IO.userError "wrong array"
    unless getOptional (some none) == none && getOptional (some (some s)) == some s do
      throw <| IO.userError "wrong nested option"
    unless getUInt64 (b.toUInt64,n) == b.toUInt64 && getUInt8 (n.toUInt8,n) == n.toUInt8 &&
        getUInt32 (b.toUInt32,n) == b.toUInt32 && getNat (b,n) == b && first (b,n) == b do
      throw <| IO.userError "wrong number"
