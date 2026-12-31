/-!
`decide` on `check = true`: a Lucas-Pratt primality certificate for `2 ^ 252 + 27742317777372353535851937790883648493`,
with modular exponentiation on `Nat`.

From Computational/Proofs/SignalPqxdh/XeddsaRom/PrimeL25519.lean, `prime_l25519`, which uses `decide` for the
hypothesis of `primes_of_checkLucasChain`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

universe u

/-! The Mathlib instances that `^` and `List.prod` on `Nat` use in the source. -/

class MulOne (M : Type u) extends One M, Mul M

class MulOneClass (M : Type u) extends One M, Mul M where
  one_mul : ∀ a : M, 1 * a = a
  mul_one : ∀ a : M, a * 1 = a

@[reducible] instance MulOneClass.toMulOne {M : Type u} [self : MulOneClass M] : MulOne M :=
  @MulOne.mk M self.toOne self.toMul

instance Nat.instMulOneClass : MulOneClass Nat where
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one

instance Nat.instOne : One Nat := @inferInstance (One Nat) MulOne.toOne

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

abbrev l25519 : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

def fastPowModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, p => 1 % p
  | fuel + 1, a, e, p =>
      if e = 0 then 1 % p
      else
        let h := fastPowModFuel fuel a (e / 2) p
        let sq := (h * h) % p
        if e % 2 == 1 then (sq * a) % p else sq

def fastPowMod (a e p : Nat) : Nat := fastPowModFuel 255 a e p

def lucasLeafPrimes : List Nat :=
  [2, 3, 5, 7, 11, 23, 41, 43, 73, 269, 307, 1361, 2551, 2851, 5879,
   30703, 82163, 132667, 137849, 409477, 531581]

def checkLucasStep (known : List Nat) (p a : Nat) (qs : List (Nat × Nat)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 255) && ((qs.map (fun qe => qe.1 ^ qe.2)).prod == p - 1) &&
  (fastPowMod a (p - 1) p == 1) &&
  qs.all (fun qe => known.contains qe.1 && (fastPowMod a ((p - 1) / qe.1) p != 1))

def checkLucasChain (known : List Nat) : List (Nat × Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (p, a, qs) :: rest => checkLucasStep known p a qs && checkLucasChain (p :: known) rest

def l25519CertChain : List (Nat × Nat × List (Nat × Nat)) :=
  [ (14741173, 2, [(2, 2), (3, 2), (409477, 1)]),
    (58964693, 2, [(2, 2), (14741173, 1)]),
    (3044861653679985063343, 5, [(2, 1), (3, 1), (11, 1), (30703, 1), (82163, 1), (132667, 1), (137849, 1)]),
    (198211423230930754013084525763697, 5, [(2, 4), (3, 1), (23, 1), (58964693, 1), (3044861653679985063343, 1)]),
    (292386187, 2, [(2, 1), (3, 4), (307, 1), (5879, 1)]),
    (213441916511, 13, [(2, 1), (5, 1), (73, 1), (292386187, 1)]),
    (1224481, 13, [(2, 5), (3, 1), (5, 1), (2551, 1)]),
    (1257559732178653, 2, [(2, 2), (3, 1), (7, 1), (23, 1), (531581, 1), (1224481, 1)]),
    (4434155615661930479, 17, [(2, 1), (41, 1), (43, 1), (1257559732178653, 1)]),
    (172054593956031949258510691, 2, [(2, 1), (5, 1), (1361, 1), (2851, 1), (4434155615661930479, 1)]),
    (19757330305831588566944191468367130476339, 2, [(2, 1), (269, 1), (213441916511, 1),
        (172054593956031949258510691, 1)]),
    (276602624281642239937218680557139826668747, 2, [(2, 1), (7, 1),
        (19757330305831588566944191468367130476339, 1)]),
    (l25519, 2, [(2, 2), (3, 1), (11, 1), (198211423230930754013084525763697, 1),
        (276602624281642239937218680557139826668747, 1)]) ]

theorem prime_l25519_check : checkLucasChain lucasLeafPrimes l25519CertChain = true := by
  decide
