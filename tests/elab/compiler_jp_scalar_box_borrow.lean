/-!
This is a regression test for borrow inference in the presence of types only compatible up to
boxing.

When we pass a scalar into a borrowed jp argument of object type, we must assume that this scalar
will be boxed later on (i.e. turned into an owned allocation) which is then passed into the borrowed
parameter. This will cause a mem-leak. Thus, when we encounter such a mismatch we must make the
parameter owned.
-/
def DepBox : Bool → Type
  | true => UInt64
  | false => Nat

@[noinline] def useDepBox : (b : Bool) → (t : @& DepBox b) → Nat
  | true, t => (t : UInt64).toNat
  | false, t => (t : Nat)

def jpBoxedArg (b : Bool) (x : UInt64) (n : Nat) : Nat :=
  let r : DepBox b :=
    match b with
    | true => (x : DepBox true)
    | false => (n : DepBox false)
  let z := useDepBox b r
  z + z * z + 7 + n
