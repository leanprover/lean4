/-!
`decide +kernel` on a conjunction of eleven ground facts about X25519 on `List (BitVec 8)`: low-order, non-canonical
and twist public keys (Montgomery ladders and Edwards scalar multiplications with `Nat` arithmetic modulo `2 ^ 255 - 19`).

From LibsignalBinary/Proofs/HookDischarge/CryptoX25519/X25519Ref.lean, `low_order_noncanonical_and_twist_ok`,
which uses `decide +kernel`.
-/

set_option autoImplicit false

abbrev p25519 : Nat := 2 ^ 255 - 19

abbrev edOrderL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def modPowLoop : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m, acc => acc % m
  | fuel + 1, base, exp, m, acc =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      modPowLoop fuel ((base * base) % m) (exp / 2) m acc'

def modPow (base exp m : Nat) : Nat :=
  modPowLoop 256 (base % m) exp m 1

def fpAdd (a b : Nat) : Nat := (a + b) % p25519

def fpSub (a b : Nat) : Nat := (a + p25519 - (b % p25519)) % p25519

def fpNeg (a : Nat) : Nat := (p25519 - (a % p25519)) % p25519

def fpMul (a b : Nat) : Nat := ((a % p25519) * (b % p25519)) % p25519

def fpSq (a : Nat) : Nat := fpMul a a

def fpPow (a e : Nat) : Nat := modPow a e p25519

def fpInv (a : Nat) : Nat := fpPow a (p25519 - 2)

def sqrtM1 : Nat :=
  19681161376707505956807079304988542015446066515923890162744021073123829784752

def edD : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

def edD2 : Nat :=
  fpAdd edD edD

structure EdPoint where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

structure EdExtPoint where
  X : Nat
  Y : Nat
  Z : Nat
  T : Nat
  deriving DecidableEq, Repr

def edZero : EdPoint := ⟨0, 1⟩

def edExtZero : EdExtPoint := ⟨0, 1, 1, 0⟩

def edExtOfAffine (P : EdPoint) : EdExtPoint :=
  let x := P.x % p25519
  let y := P.y % p25519
  ⟨x, y, 1, fpMul x y⟩

def edExtToAffine (P : EdExtPoint) : EdPoint :=
  let zInv := fpInv P.Z
  ⟨fpMul P.X zInv, fpMul P.Y zInv⟩

def edExtAdd (P Q : EdExtPoint) : EdExtPoint :=
  let A := fpMul (fpSub P.Y P.X) (fpSub Q.Y Q.X)
  let B := fpMul (fpAdd P.Y P.X) (fpAdd Q.Y Q.X)
  let C := fpMul P.T (fpMul edD2 Q.T)
  let D := fpMul P.Z (fpAdd Q.Z Q.Z)
  let E := fpSub B A
  let F := fpSub D C
  let G := fpAdd D C
  let H := fpAdd B A
  ⟨fpMul E F, fpMul G H, fpMul F G, fpMul E H⟩

def edExtSmulLoop : Nat → Nat → EdExtPoint → EdExtPoint → EdExtPoint
  | 0, _, _, acc => acc
  | fuel + 1, n, P, acc =>
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then edExtAdd acc P else acc
      edExtSmulLoop fuel (n / 2) (edExtAdd P P) acc'

def edSmul (n : Nat) (P : EdPoint) : EdPoint :=
  edExtToAffine (edExtSmulLoop 256 n (edExtOfAffine P) edExtZero)

def isSmallOrder (P : EdPoint) : Bool :=
  edSmul 8 P == edZero

def leBytesToNat (bs : List (BitVec 8)) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

def natToLeBytes (len n : Nat) : List (BitVec 8) :=
  (List.range len).map fun i => BitVec.ofNat 8 ((n / (256 ^ i)) % 256)

def recoverXEven (y : Nat) : Option Nat :=
  let y2 := fpSq y
  let u := fpSub y2 1
  let v := fpAdd (fpMul edD y2) 1
  let v3 := fpMul (fpSq v) v
  let v7 := fpMul (fpSq v3) v
  let r0 := fpMul (fpMul u v3) (fpPow (fpMul u v7) ((p25519 - 5) / 8))
  let check := fpMul v (fpSq r0)
  if check == u then
    some (if r0 % 2 == 1 then fpNeg r0 else r0)
  else if check == fpNeg u then
    let r1 := fpMul r0 sqrtM1
    some (if r1 % 2 == 1 then fpNeg r1 else r1)
  else
    none

def clampScalarBytes (bs : List (BitVec 8)) : List (BitVec 8) :=
  let b0 := (bs.getD 0 0#8) &&& 0xf8#8
  let b31 := ((bs.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8
  [b0] ++ (bs.drop 1).take 30 ++ [b31]

def clampScalar (bs : List (BitVec 8)) : Nat :=
  leBytesToNat (clampScalarBytes (bs.take 32))

universe u

/-! The Mathlib instances that `^` on `Nat` uses in the source. -/

class NPow (M : Type u) where
  npow : Nat → M → M

instance NPow.toPow {M : Type u} [NPow M] : Pow M Nat :=
  ⟨fun x n => NPow.npow n x⟩

attribute [default_instance high] NPow.toPow

class Monoid (M : Type u) extends One M, Mul M where
  mul_assoc : ∀ a b c : M, a * b * c = a * (b * c)
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a
  [toNPow : NPow M]
  npow_zero : ∀ x : M, x ^ 0 = 1 := by intros; rfl
  npow_succ : ∀ (n : Nat) (x : M), x ^ (n + 1) = x ^ n * x := by intros; rfl

attribute [instance_reducible, instance] Monoid.toNPow

class CommMonoid (M : Type u) extends Monoid M where
  mul_comm : ∀ a b : M, a * b = b * a

instance Nat.instCommMonoid : CommMonoid Nat where
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc
  one := Nat.succ Nat.zero
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  toNPow := ⟨fun m n => n ^ m⟩
  npow_zero := Nat.pow_zero
  npow_succ _ _ := rfl

instance Nat.instMonoid : Monoid Nat := inferInstance

abbrev a24 : Nat := 121665

def decodeU255 (bs : List (BitVec 8)) : Nat :=
  leBytesToNat (bs.take 32) % (2 ^ 255)

structure MontProjPoint where
  U : Nat
  W : Nat
  deriving DecidableEq, Repr

def montDiffAddAndDouble (u1 : Nat) (P Q : MontProjPoint) :
    MontProjPoint × MontProjPoint :=
  let A := fpAdd P.U P.W
  let AA := fpSq A
  let B := fpSub P.U P.W
  let BB := fpSq B
  let E := fpSub AA BB
  let C := fpAdd Q.U Q.W
  let D := fpSub Q.U Q.W
  let DA := fpMul D A
  let CB := fpMul C B
  let U2 := fpMul AA BB
  let W2 := fpMul E (fpAdd AA (fpMul a24 E))
  let U3 := fpSq (fpAdd DA CB)
  let W3 := fpMul u1 (fpSq (fpSub DA CB))
  (⟨U2, W2⟩, ⟨U3, W3⟩)

def montLadderLoop : Nat → Nat → Nat → MontProjPoint → MontProjPoint → MontProjPoint
  | 0, _, _, x0, _ => x0
  | fuel + 1, k, u1, x0, x1 =>
    let bit := (k / (2 ^ fuel)) % 2
    let (p0, p1) := if bit == 1 then (x1, x0) else (x0, x1)
    let (q0, q1) := montDiffAddAndDouble u1 p0 p1
    let (x0', x1') := if bit == 1 then (q1, q0) else (q0, q1)
    montLadderLoop fuel k u1 x0' x1'

def x25519Ladder (k u : Nat) : Nat :=
  let u1 := u % p25519
  let res := montLadderLoop 255 k u1 ⟨1, 0⟩ ⟨u1, 1⟩
  fpMul res.U (fpInv res.W)

def x25519 (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (x25519Ladder (clampScalar scalar) (decodeU255 uBytes))

def x25519Basepoint : List (BitVec 8) :=
  natToLeBytes 32 9

def x25519Pubkey (secret : List (BitVec 8)) : List (BitVec 8) :=
  x25519 secret x25519Basepoint

def montToEdwards (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    match recoverXEven y with
    | none => none
    | some xEven =>
      let x := if sign % 2 == 1 then fpNeg xEven else xEven
      some ⟨x, y⟩

def isCanonicalX25519 (bs : List (BitVec 8)) : Bool :=
  bs.length == 32 &&
  leBytesToNat bs < p25519 &&
  match montToEdwards bs 0 with
  | none => false
  | some P => edSmul edOrderL P == edZero

def lowOrderUs : List Nat :=
  [ 0,
    1,
    325606250916557431795983626356110631294008115727848805560023387167927233504,
    39382357235489614581723060781553021112529911719440698176882885853963445705823,
    p25519 - 1 ]

def rfc7748AlicePriv : List (BitVec 8) :=
  [ 0x77#8, 0x07#8, 0x6d#8, 0x0a#8, 0x73#8, 0x18#8, 0xa5#8, 0x7d#8,
    0x3c#8, 0x16#8, 0xc1#8, 0x72#8, 0x51#8, 0xb2#8, 0x66#8, 0x45#8,
    0xdf#8, 0x4c#8, 0x2f#8, 0x87#8, 0xeb#8, 0xc0#8, 0x99#8, 0x2a#8,
    0xb1#8, 0x77#8, 0xfb#8, 0xa5#8, 0x1d#8, 0xb9#8, 0x2c#8, 0x2a#8 ]

def zeroBytes32 : List (BitVec 8) := List.replicate 32 0#8

def mixedOrderPub : List (BitVec 8) :=
  [ 0xa9#8, 0x56#8, 0x56#8, 0x02#8, 0xff#8, 0x57#8, 0x5d#8, 0x6f#8,
    0xb9#8, 0x6f#8, 0xc1#8, 0xf6#8, 0x25#8, 0x15#8, 0x40#8, 0xe1#8,
    0x1e#8, 0x65#8, 0x8d#8, 0x27#8, 0xe1#8, 0x5c#8, 0x62#8, 0x70#8,
    0x60#8, 0x20#8, 0xf0#8, 0xb1#8, 0xf9#8, 0x96#8, 0xe7#8, 0x15#8 ]

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 1600000 in
theorem low_order_noncanonical_and_twist_ok :
    (lowOrderUs.all fun u =>
      let bs := natToLeBytes 32 u
      x25519 rfc7748AlicePriv bs == zeroBytes32 &&
      !isCanonicalX25519 bs) = true ∧
    (let lowVariants :=
       [ natToLeBytes 32 p25519,
         natToLeBytes 32 (p25519 + 1),
         natToLeBytes 32 (325606250916557431795983626356110631294008115727848805560023387167927233504 + 2 ^ 255) ]
     lowVariants.all fun bs =>
       x25519 rfc7748AlicePriv bs == zeroBytes32 &&
       !isCanonicalX25519 bs) = true ∧
    isCanonicalX25519 x25519Basepoint = true ∧
    isCanonicalX25519 (natToLeBytes 32 (9 + p25519)) = false ∧
    isCanonicalX25519 (natToLeBytes 32 (9 + 2 ^ 255)) = false ∧
    decide (leBytesToNat mixedOrderPub < p25519) = true ∧
    (match montToEdwards mixedOrderPub 0 with
     | some P => !isSmallOrder P && (edSmul edOrderL P != edZero)
     | none => false) = true ∧
    isCanonicalX25519 mixedOrderPub = false ∧
    (x25519 rfc7748AlicePriv mixedOrderPub != zeroBytes32) = true ∧
    isCanonicalX25519 (natToLeBytes 32 2) = false ∧
    (x25519 rfc7748AlicePriv (natToLeBytes 32 2) != zeroBytes32) = true := by
  decide +kernel
