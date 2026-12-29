import Lean

/-!
The kernel must refuse a `Nat` literal whose runtime object is not in normal form.

The runtime stores a `Nat` up to `LEAN_MAX_SMALL_NAT` as a scalar and a larger one as a byte array of
little-endian 64-bit digits whose top digit is not zero. Its arithmetic relies on this form: a scalar
never equals a big number, and `BigNat.cmp` compares digit counts first. The kernel computes with
literals through that arithmetic, but `unsafeCast` can put any object into `Expr.lit`. With `one` the
number `1` in a big number object, `one - 0` is the scalar `1`, so the kernel reduced
`Nat.beq (one - 0) one` to `false`, and with `Nat.sub_zero one` it accepted a proof of `False` that
depends on no axioms.
-/

open Lean

unsafe def natOfBytesImpl (bytes : Array UInt8) : Nat := unsafeCast (ByteArray.mk bytes)

/-- The `Nat` whose runtime object is the byte array `bytes`. -/
@[implemented_by natOfBytesImpl] opaque natOfBytes (bytes : Array UInt8) : Nat

/-- The literal whose object is the byte array `bytes`. -/
private def lit (bytes : Array UInt8) : Expr := .lit (.natVal (natOfBytes bytes))

/-- The number `1` in a big number object. -/
private def one : Expr := lit #[1, 0, 0, 0, 0, 0, 0, 0]

private def nat : Expr := mkConst ``Nat

private def addNat (n : Name) (value : Expr) : CoreM Unit :=
  addDecl <| .defnDecl { name := n, levelParams := [], type := nat, value, hints := .opaque, safety := .safe }

/-! Refused: `1`, `2^63` with a zero top digit, `2^64` with the sign byte that a negative big `Int`
carries, and objects that are not whole digits. -/

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addNat `n1 one

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addNat `n2 (lit #[0, 0, 0, 0, 0, 0, 0, 0x80, 0, 0, 0, 0, 0, 0, 0, 0])

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addNat `n3 (lit #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1])

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addNat `n4 (lit #[])

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addNat `n5 (lit #[1, 2, 3])

/-! Refused inside a larger term (under a binder and `mdata`), and in the proof of `False`. -/

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addDecl <| .defnDecl {
  name := `f, levelParams := [], type := .forallE `x nat nat .default,
  value := .lam `x nat (mkNatAdd (.bvar 0) (.mdata {} one)) .default,
  hints := .opaque, safety := .safe }

/-- error: (kernel) the kernel refused a `Nat` numeral whose runtime object is not in normal form -/
#guard_msgs in
#eval addDecl <| .thmDecl {
  name := `bad, levelParams := [], type := mkConst ``False,
  value := mkApp4 (mkConst ``Nat.ne_of_beq_eq_false)
    (mkApp2 (mkConst ``Nat.sub) one (mkRawNatLit 0)) one
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false))
    (mkApp (mkConst ``Nat.sub_zero) one) }

/-! Accepted: the numerals on both sides of the largest scalar, in normal form. -/

#guard_msgs in
#eval addNat `small (mkRawNatLit 9223372036854775807)

#guard_msgs in
#eval addNat `big63 (lit #[0, 0, 0, 0, 0, 0, 0, 0x80])

#guard_msgs in
#eval addNat `big64 (lit #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])

example : small + 1 = big63 := rfl
example : big63 + big63 = big64 := rfl
example : Nat.beq (big63 - 0) big63 = true := rfl
