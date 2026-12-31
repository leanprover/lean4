/-!
Similar to compiler_jp_scalar_box_borrow
-/

def DepBox : Bool → Type
  | true => UInt64
  | false => Nat

@[noinline] def useDepBox : (b : Bool) → (t : @& DepBox b) → Nat
  | true, t => (t : UInt64).toNat
  | false, t => (t : Nat)

def jpScalarGet (a : @& Array UInt64) (d : UInt64) (i : Nat) (b : Bool) (n : Nat) : Nat :=
  let r : DepBox b :=
    match b with
    | true => (@getElem! (Array UInt64) Nat UInt64 _ _ ⟨d⟩ a i : DepBox true)
    | false => (n : DepBox false)
  let z := useDepBox b r
  z + z * z + 7 + n
