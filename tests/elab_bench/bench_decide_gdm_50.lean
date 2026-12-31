/-!
`decide` on `BitVec 8`: a bitsliced inverse AES S-box over `BitVec 64` against a table lookup.
The equality is on a nested product, and its instance goes through Mathlib's `FinEnum.decEq`.

From LibsignalBinary/Proofs/HookDischarge/CryptoAes/Fixslice64/Equiv.lean, `invSubBytesFs_eq_invSbox_tup`,
which uses `decide`.
`FinEnum` and the definitions before it are from Mathlib, with the axiom `prf` for the proofs that need Mathlib lemmas.
-/

set_option autoImplicit false

axiom prf (p : Prop) : p

universe u v w

class NPow (M : Type u) where
  protected npow : Nat → M → M

instance NPow.toPow {M : Type u} [NPow M] : Pow M Nat :=
  ⟨fun x n ↦ NPow.npow n x⟩

class Monoid (M : Type u) extends One M, Mul M, NPow M where
  mul_assoc (a b c : M) : a * b * c = a * (b * c)
  one_mul (a : M) : 1 * a = a
  mul_one (a : M) : a * 1 = a
  npow_zero (x : M) : x ^ 0 = 1
  npow_succ (n : Nat) (x : M) : x ^ (n + 1) = x ^ n * x

class CommMonoid (M : Type u) extends Monoid M where
  mul_comm (a b : M) : a * b = b * a

instance Nat.instCommMonoid : CommMonoid Nat where
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc
  one := Nat.succ Nat.zero
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  npow m n := n ^ m
  npow_zero := Nat.pow_zero
  npow_succ _ _ := rfl

instance Nat.instMonoid : Monoid Nat := inferInstance

class DFunLike (F : Sort u) (α : outParam (Sort v)) (β : outParam <| α → Sort w) where
  coe : F → ∀ a : α, β a
  coe_injective : Function.Injective coe

abbrev FunLike (F : Sort u) (α : Sort v) (β : Sort w) := DFunLike F α fun _ => β

instance {F : Sort u} {α : Sort v} {β : α → Sort w} [DFunLike F α β] :
    CoeFun F (fun _ ↦ ∀ a : α, β a) where
  coe := @DFunLike.coe _ _ β _

class EquivLike (E : Sort u) (α : outParam (Sort v)) (β : outParam (Sort w)) where
  coe : E → α → β
  inv : E → β → α
  left_inv : ∀ e, Function.LeftInverse (inv e) (coe e)
  right_inv : ∀ e, Function.RightInverse (inv e) (coe e)
  coe_injective' : ∀ e g, coe e = coe g → inv e = inv g → e = g

instance (priority := 100) EquivLike.toFunLike {E : Sort u} {α : Sort v} {β : Sort w}
    [EquivLike E α β] : FunLike E α β where
  coe := (EquivLike.coe : E → α → β)
  coe_injective := prf _

structure Equiv (α : Sort u) (β : Sort v) where
  protected toFun : α → β
  protected invFun : β → α
  protected left_inv : Function.LeftInverse invFun toFun
  protected right_inv : Function.RightInverse invFun toFun

infixl:25 " ≃ " => Equiv

instance Equiv.instEquivLike {α : Sort u} {β : Sort v} : EquivLike (α ≃ β) α β where
  coe := Equiv.toFun
  inv := Equiv.invFun
  left_inv := Equiv.left_inv
  right_inv := Equiv.right_inv
  coe_injective' := prf _

protected def Equiv.symm {α : Sort u} {β : Sort v} (e : α ≃ β) : β ≃ α :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

class SProd (α : Type u) (β : Type v) (γ : outParam (Type w)) where
  sprod : α → β → γ

infixr:82 " ×ˢ " => SProd.sprod

namespace List

variable {α : Type u} {β : Type v}

def pwFilter (R : α → α → Prop) [DecidableRel R] (l : List α) : List α :=
  l.foldr (fun x IH => if ∀ y ∈ IH, R x y then x :: IH else IH) []

def dedup [DecidableEq α] : List α → List α :=
  pwFilter (· ≠ ·)

def product (l₁ : List α) (l₂ : List β) : List (α × β) := l₁.flatMap fun a => l₂.map (Prod.mk a)

instance instSProd : SProd (List α) (List β) (List (α × β)) where
  sprod := List.product

end List

class FinEnum (α : Sort u) where
  card : Nat
  equiv : α ≃ Fin card
  [decEq : DecidableEq α]

attribute [instance_reducible, instance 100] FinEnum.decEq

namespace FinEnum

variable {α : Type u}

@[instance_reducible]
def ofNodupList [DecidableEq α] (xs : List α) (h : ∀ x : α, x ∈ xs) (h' : List.Nodup xs) :
    FinEnum α where
  card := xs.length
  equiv := ⟨fun x => ⟨xs.idxOf x, prf _⟩, xs.get, prf _, prf _⟩

@[instance_reducible]
def ofList [DecidableEq α] (xs : List α) (h : ∀ x : α, x ∈ xs) : FinEnum α :=
  ofNodupList xs.dedup (prf _) (prf _)

def toList (α : Type u) [FinEnum α] : List α :=
  (List.finRange (card α)).map equiv.symm

instance prod {β : Type v} [FinEnum α] [FinEnum β] : FinEnum (α × β) :=
  ofList (toList α ×ˢ toList β) (prf _)

instance instBitVec (n : Nat) : FinEnum (BitVec n) where
  card := 2 ^ n
  equiv := ⟨BitVec.toFin, BitVec.ofFin, by intro x; simp, by intro x; simp⟩

end FinEnum

def invSboxTable : Vector (Vector (BitVec 8) 16) 16 := #v[
  #v[0x52#8, 0x09#8, 0x6a#8, 0xd5#8, 0x30#8, 0x36#8, 0xa5#8, 0x38#8, 0xbf#8, 0x40#8, 0xa3#8, 0x9e#8, 0x81#8, 0xf3#8, 0xd7#8, 0xfb#8],
  #v[0x7c#8, 0xe3#8, 0x39#8, 0x82#8, 0x9b#8, 0x2f#8, 0xff#8, 0x87#8, 0x34#8, 0x8e#8, 0x43#8, 0x44#8, 0xc4#8, 0xde#8, 0xe9#8, 0xcb#8],
  #v[0x54#8, 0x7b#8, 0x94#8, 0x32#8, 0xa6#8, 0xc2#8, 0x23#8, 0x3d#8, 0xee#8, 0x4c#8, 0x95#8, 0x0b#8, 0x42#8, 0xfa#8, 0xc3#8, 0x4e#8],
  #v[0x08#8, 0x2e#8, 0xa1#8, 0x66#8, 0x28#8, 0xd9#8, 0x24#8, 0xb2#8, 0x76#8, 0x5b#8, 0xa2#8, 0x49#8, 0x6d#8, 0x8b#8, 0xd1#8, 0x25#8],
  #v[0x72#8, 0xf8#8, 0xf6#8, 0x64#8, 0x86#8, 0x68#8, 0x98#8, 0x16#8, 0xd4#8, 0xa4#8, 0x5c#8, 0xcc#8, 0x5d#8, 0x65#8, 0xb6#8, 0x92#8],
  #v[0x6c#8, 0x70#8, 0x48#8, 0x50#8, 0xfd#8, 0xed#8, 0xb9#8, 0xda#8, 0x5e#8, 0x15#8, 0x46#8, 0x57#8, 0xa7#8, 0x8d#8, 0x9d#8, 0x84#8],
  #v[0x90#8, 0xd8#8, 0xab#8, 0x00#8, 0x8c#8, 0xbc#8, 0xd3#8, 0x0a#8, 0xf7#8, 0xe4#8, 0x58#8, 0x05#8, 0xb8#8, 0xb3#8, 0x45#8, 0x06#8],
  #v[0xd0#8, 0x2c#8, 0x1e#8, 0x8f#8, 0xca#8, 0x3f#8, 0x0f#8, 0x02#8, 0xc1#8, 0xaf#8, 0xbd#8, 0x03#8, 0x01#8, 0x13#8, 0x8a#8, 0x6b#8],
  #v[0x3a#8, 0x91#8, 0x11#8, 0x41#8, 0x4f#8, 0x67#8, 0xdc#8, 0xea#8, 0x97#8, 0xf2#8, 0xcf#8, 0xce#8, 0xf0#8, 0xb4#8, 0xe6#8, 0x73#8],
  #v[0x96#8, 0xac#8, 0x74#8, 0x22#8, 0xe7#8, 0xad#8, 0x35#8, 0x85#8, 0xe2#8, 0xf9#8, 0x37#8, 0xe8#8, 0x1c#8, 0x75#8, 0xdf#8, 0x6e#8],
  #v[0x47#8, 0xf1#8, 0x1a#8, 0x71#8, 0x1d#8, 0x29#8, 0xc5#8, 0x89#8, 0x6f#8, 0xb7#8, 0x62#8, 0x0e#8, 0xaa#8, 0x18#8, 0xbe#8, 0x1b#8],
  #v[0xfc#8, 0x56#8, 0x3e#8, 0x4b#8, 0xc6#8, 0xd2#8, 0x79#8, 0x20#8, 0x9a#8, 0xdb#8, 0xc0#8, 0xfe#8, 0x78#8, 0xcd#8, 0x5a#8, 0xf4#8],
  #v[0x1f#8, 0xdd#8, 0xa8#8, 0x33#8, 0x88#8, 0x07#8, 0xc7#8, 0x31#8, 0xb1#8, 0x12#8, 0x10#8, 0x59#8, 0x27#8, 0x80#8, 0xec#8, 0x5f#8],
  #v[0x60#8, 0x51#8, 0x7f#8, 0xa9#8, 0x19#8, 0xb5#8, 0x4a#8, 0x0d#8, 0x2d#8, 0xe5#8, 0x7a#8, 0x9f#8, 0x93#8, 0xc9#8, 0x9c#8, 0xef#8],
  #v[0xa0#8, 0xe0#8, 0x3b#8, 0x4d#8, 0xae#8, 0x2a#8, 0xf5#8, 0xb0#8, 0xc8#8, 0xeb#8, 0xbb#8, 0x3c#8, 0x83#8, 0x53#8, 0x99#8, 0x61#8],
  #v[0x17#8, 0x2b#8, 0x04#8, 0x7e#8, 0xba#8, 0x77#8, 0xd6#8, 0x26#8, 0xe1#8, 0x69#8, 0x14#8, 0x63#8, 0x55#8, 0x21#8, 0x0c#8, 0x7d#8]
]

def invSbox (b : BitVec 8) : BitVec 8 := invSboxTable[b.toNat / 16][b.toNat % 16]

structure FsState where
  s0 : BitVec 64
  s1 : BitVec 64
  s2 : BitVec 64
  s3 : BitVec 64
  s4 : BitVec 64
  s5 : BitVec 64
  s6 : BitVec 64
  s7 : BitVec 64
  deriving Repr

def FsState.zipWith (f : BitVec 64 → BitVec 64 → BitVec 64) (a b : FsState) : FsState :=
  ⟨f a.s0 b.s0, f a.s1 b.s1, f a.s2 b.s2, f a.s3 b.s3,
   f a.s4 b.s4, f a.s5 b.s5, f a.s6 b.s6, f a.s7 b.s7⟩

def notsMask : FsState :=
  ⟨0xffffffffffffffff#64, 0xffffffffffffffff#64, 0#64, 0#64,
   0#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0#64⟩

def subBytesNots (st : FsState) : FsState :=
  st.zipWith (· ^^^ ·) notsMask

structure InvSubBytesW1 where
  m1 : BitVec 64
  m14 : BitVec 64
  m2 : BitVec 64
  m7 : BitVec 64
  m9 : BitVec 64
  r13 : BitVec 64
  t1 : BitVec 64
  t10 : BitVec 64
  t13 : BitVec 64
  t17 : BitVec 64
  t19 : BitVec 64
  t2 : BitVec 64
  t20 : BitVec 64
  t22 : BitVec 64
  t23 : BitVec 64
  t24 : BitVec 64
  t25 : BitVec 64
  t3 : BitVec 64
  t4 : BitVec 64
  t6 : BitVec 64
  t8 : BitVec 64
  t9 : BitVec 64
  u2 : BitVec 64
  u4 : BitVec 64
  u5 : BitVec 64
  u6 : BitVec 64
  y5 : BitVec 64
  deriving Repr

structure InvSubBytesW2 where
  m10 : BitVec 64
  m15 : BitVec 64
  m20 : BitVec 64
  m21 : BitVec 64
  m22 : BitVec 64
  m25 : BitVec 64
  m26 : BitVec 64
  t1 : BitVec 64
  t10 : BitVec 64
  t13 : BitVec 64
  t15 : BitVec 64
  t16 : BitVec 64
  t17 : BitVec 64
  t19 : BitVec 64
  t2 : BitVec 64
  t20 : BitVec 64
  t22 : BitVec 64
  t23 : BitVec 64
  t25 : BitVec 64
  t27 : BitVec 64
  t3 : BitVec 64
  t4 : BitVec 64
  t6 : BitVec 64
  t8 : BitVec 64
  t9 : BitVec 64
  y5 : BitVec 64
  deriving Repr

structure InvSubBytesW3 where
  m21 : BitVec 64
  m22 : BitVec 64
  m24 : BitVec 64
  m36 : BitVec 64
  m38 : BitVec 64
  m39 : BitVec 64
  m42 : BitVec 64
  m43 : BitVec 64
  m48 : BitVec 64
  m49 : BitVec 64
  m51 : BitVec 64
  m57 : BitVec 64
  m60 : BitVec 64
  p0 : BitVec 64
  p16 : BitVec 64
  t10 : BitVec 64
  t13 : BitVec 64
  t2 : BitVec 64
  t22 : BitVec 64
  t23 : BitVec 64
  t27 : BitVec 64
  t3 : BitVec 64
  t4 : BitVec 64
  t6 : BitVec 64
  t8 : BitVec 64
  t9 : BitVec 64
  deriving Repr

structure InvSubBytesW4 where
  m39 : BitVec 64
  m40 : BitVec 64
  m48 : BitVec 64
  m50 : BitVec 64
  m51 : BitVec 64
  m57 : BitVec 64
  m63 : BitVec 64
  p0 : BitVec 64
  p15 : BitVec 64
  p16 : BitVec 64
  p17 : BitVec 64
  p2 : BitVec 64
  p22 : BitVec 64
  p23 : BitVec 64
  p6 : BitVec 64
  p7 : BitVec 64
  s0 : BitVec 64
  s6 : BitVec 64
  t13 : BitVec 64
  t23 : BitVec 64
  t6 : BitVec 64
  t8 : BitVec 64
  deriving Repr

structure InvSubBytesW5 where
  p11 : BitVec 64
  p17 : BitVec 64
  p25 : BitVec 64
  s0 : BitVec 64
  s1 : BitVec 64
  s3 : BitVec 64
  s4 : BitVec 64
  s5 : BitVec 64
  s6 : BitVec 64
  s7 : BitVec 64
  deriving Repr

def invSubBytesFsStage1 (inp : FsState) : InvSubBytesW1 :=
  let u7 := inp.s0
  let u6 := inp.s1
  let u5 := inp.s2
  let u4 := inp.s3
  let u3 := inp.s4
  let u2 := inp.s5
  let u1 := inp.s6
  let u0 := inp.s7
  let t23 := u0 ^^^ u3
  let t8 := u1 ^^^ t23
  let m2 := t23 &&& t8
  let t4 := u4 ^^^ t8
  let t22 := u1 ^^^ u3
  let t2 := u0 ^^^ u1
  let t1 := u3 ^^^ u4
  let t9 := u7 ^^^ t1
  let m7 := t22 &&& t9
  let t24 := u4 ^^^ u7
  let t10 := t2 ^^^ t24
  let m14 := t2 &&& t10
  let r5 := u6 ^^^ u7
  let t3 := t1 ^^^ r5
  let t13 := t2 ^^^ r5
  let t19 := t22 ^^^ r5
  let t17 := u2 ^^^ t19
  let t25 := u2 ^^^ t1
  let r13 := u1 ^^^ u6
  let t20 := t24 ^^^ r13
  let m9 := t20 &&& t17
  let r17 := u2 ^^^ u5
  let t6 := t22 ^^^ r17
  let m1 := t13 &&& t6
  let y5 := u0 ^^^ r17
  ⟨m1, m14, m2, m7, m9, r13, t1, t10, t13, t17, t19, t2, t20, t22, t23, t24, t25, t3, t4, t6, t8, t9, u2, u4, u5, u6, y5⟩

def invSubBytesFsStage2 (inp : InvSubBytesW1) : InvSubBytesW2 :=
  let m1 := inp.m1
  let m14 := inp.m14
  let m2 := inp.m2
  let m7 := inp.m7
  let m9 := inp.m9
  let r13 := inp.r13
  let t1 := inp.t1
  let t10 := inp.t10
  let t13 := inp.t13
  let t17 := inp.t17
  let t19 := inp.t19
  let t2 := inp.t2
  let t20 := inp.t20
  let t22 := inp.t22
  let t23 := inp.t23
  let t24 := inp.t24
  let t25 := inp.t25
  let t3 := inp.t3
  let t4 := inp.t4
  let t6 := inp.t6
  let t8 := inp.t8
  let t9 := inp.t9
  let u2 := inp.u2
  let u4 := inp.u4
  let u5 := inp.u5
  let u6 := inp.u6
  let y5 := inp.y5
  let m4 := t19 &&& y5
  let m5 := m4 ^^^ m1
  let m17 := m5 ^^^ t24
  let r18 := u5 ^^^ u6
  let t27 := t1 ^^^ r18
  let t15 := t10 ^^^ t27
  let m11 := t1 &&& t15
  let m15 := m14 ^^^ m11
  let m21 := m17 ^^^ m15
  let m12 := t4 &&& t27
  let m13 := m12 ^^^ m11
  let t14 := t10 ^^^ r18
  let m3 := t14 ^^^ m1
  let m16 := m3 ^^^ m2
  let m20 := m16 ^^^ m13
  let r19 := u2 ^^^ u4
  let t16 := r13 ^^^ r19
  let t26 := t3 ^^^ t16
  let m6 := t3 &&& t16
  let m8 := t26 ^^^ m6
  let m18 := m8 ^^^ m7
  let m22 := m18 ^^^ m13
  let m25 := m22 &&& m20
  let m26 := m21 ^^^ m25
  let m10 := m9 ^^^ m6
  ⟨m10, m15, m20, m21, m22, m25, m26, t1, t10, t13, t15, t16, t17, t19, t2, t20, t22, t23, t25, t27, t3, t4, t6, t8, t9, y5⟩

def invSubBytesFsStage3 (inp : InvSubBytesW2) : InvSubBytesW3 :=
  let m10 := inp.m10
  let m15 := inp.m15
  let m20 := inp.m20
  let m21 := inp.m21
  let m22 := inp.m22
  let m25 := inp.m25
  let m26 := inp.m26
  let t1 := inp.t1
  let t10 := inp.t10
  let t13 := inp.t13
  let t15 := inp.t15
  let t16 := inp.t16
  let t17 := inp.t17
  let t19 := inp.t19
  let t2 := inp.t2
  let t20 := inp.t20
  let t22 := inp.t22
  let t23 := inp.t23
  let t25 := inp.t25
  let t27 := inp.t27
  let t3 := inp.t3
  let t4 := inp.t4
  let t6 := inp.t6
  let t8 := inp.t8
  let t9 := inp.t9
  let y5 := inp.y5
  let m19 := m10 ^^^ m15
  let m23 := m19 ^^^ t25
  let m28 := m23 ^^^ m25
  let m24 := m22 ^^^ m23
  let m30 := m26 &&& m24
  let m39 := m23 ^^^ m30
  let m48 := m39 &&& y5
  let m57 := m39 &&& t19
  let m36 := m24 ^^^ m25
  let m31 := m20 &&& m23
  let m27 := m20 ^^^ m21
  let m32 := m27 &&& m31
  let m29 := m28 &&& m27
  let m37 := m21 ^^^ m29
  let m42 := m37 ^^^ m39
  let m52 := m42 &&& t15
  let m61 := m42 &&& t1
  let p0 := m52 ^^^ m61
  let p16 := m57 ^^^ m61
  let m60 := m37 &&& t20
  let m51 := m37 &&& t17
  let m33 := m27 ^^^ m25
  let m38 := m32 ^^^ m33
  let m43 := m37 ^^^ m38
  let m49 := m43 &&& t16
  ⟨m21, m22, m24, m36, m38, m39, m42, m43, m48, m49, m51, m57, m60, p0, p16, t10, t13, t2, t22, t23, t27, t3, t4, t6, t8, t9⟩

def invSubBytesFsStage4 (inp : InvSubBytesW3) : InvSubBytesW4 :=
  let m21 := inp.m21
  let m22 := inp.m22
  let m24 := inp.m24
  let m36 := inp.m36
  let m38 := inp.m38
  let m39 := inp.m39
  let m42 := inp.m42
  let m43 := inp.m43
  let m48 := inp.m48
  let m49 := inp.m49
  let m51 := inp.m51
  let m57 := inp.m57
  let m60 := inp.m60
  let p0 := inp.p0
  let p16 := inp.p16
  let t10 := inp.t10
  let t13 := inp.t13
  let t2 := inp.t2
  let t22 := inp.t22
  let t23 := inp.t23
  let t27 := inp.t27
  let t3 := inp.t3
  let t4 := inp.t4
  let t6 := inp.t6
  let t8 := inp.t8
  let t9 := inp.t9
  let p6 := m49 ^^^ m60
  let p13 := m49 ^^^ m51
  let m58 := m43 &&& t3
  let m50 := m38 &&& t9
  let m59 := m38 &&& t22
  let p1 := m58 ^^^ m59
  let p7 := p0 ^^^ p1
  let m34 := m21 &&& m22
  let m35 := m24 &&& m34
  let m40 := m35 ^^^ m36
  let m41 := m38 ^^^ m40
  let m45 := m42 ^^^ m41
  let m53 := m45 &&& t27
  let p8 := m50 ^^^ m53
  let p23 := p7 ^^^ p8
  let m62 := m45 &&& t4
  let p14 := m49 ^^^ m62
  let s6 := p14 ^^^ p23
  let m54 := m41 &&& t10
  let p2 := m54 ^^^ m62
  let p22 := p2 ^^^ p7
  let s0 := p13 ^^^ p22
  let p17 := m58 ^^^ p2
  let p15 := m54 ^^^ m59
  let m63 := m41 &&& t2
  ⟨m39, m40, m48, m50, m51, m57, m63, p0, p15, p16, p17, p2, p22, p23, p6, p7, s0, s6, t13, t23, t6, t8⟩

def invSubBytesFsStage5 (inp : InvSubBytesW4) : InvSubBytesW5 :=
  let m39 := inp.m39
  let m40 := inp.m40
  let m48 := inp.m48
  let m50 := inp.m50
  let m51 := inp.m51
  let m57 := inp.m57
  let m63 := inp.m63
  let p0 := inp.p0
  let p15 := inp.p15
  let p16 := inp.p16
  let p17 := inp.p17
  let p2 := inp.p2
  let p22 := inp.p22
  let p23 := inp.p23
  let p6 := inp.p6
  let p7 := inp.p7
  let s0 := inp.s0
  let s6 := inp.s6
  let t13 := inp.t13
  let t23 := inp.t23
  let t6 := inp.t6
  let t8 := inp.t8
  let m44 := m39 ^^^ m40
  let m46 := m44 &&& t6
  let p5 := m46 ^^^ m51
  let p18 := m63 ^^^ p5
  let p24 := p5 ^^^ p7
  let p12 := m46 ^^^ m48
  let s3 := p12 ^^^ p22
  let m55 := m44 &&& t13
  let p9 := m55 ^^^ m63
  let s7 := p9 ^^^ p16
  let m47 := m40 &&& t8
  let p3 := m47 ^^^ m50
  let p19 := p2 ^^^ p3
  let s5 := p19 ^^^ p24
  let p11 := p0 ^^^ p3
  let p26 := p9 ^^^ p11
  let m56 := m40 &&& t23
  let p4 := m48 ^^^ m56
  let p20 := p4 ^^^ p6
  let p29 := p15 ^^^ p20
  let s1 := p26 ^^^ p29
  let p10 := m57 ^^^ p4
  let p27 := p10 ^^^ p18
  let s4 := p23 ^^^ p27
  let p25 := p6 ^^^ p10
  ⟨p11, p17, p25, s0, s1, s3, s4, s5, s6, s7⟩

def invSubBytesFsStage6 (inp : InvSubBytesW5) : FsState :=
  let p11 := inp.p11
  let p17 := inp.p17
  let p25 := inp.p25
  let s0 := inp.s0
  let s1 := inp.s1
  let s3 := inp.s3
  let s4 := inp.s4
  let s5 := inp.s5
  let s6 := inp.s6
  let s7 := inp.s7
  let p28 := p11 ^^^ p25
  let s2 := p17 ^^^ p28
  ⟨s7, s6, s5, s4, s3, s2, s1, s0⟩

def invSubBytesFs (st : FsState) : FsState :=
  invSubBytesFsStage6 (invSubBytesFsStage5 (invSubBytesFsStage4 (invSubBytesFsStage3 (invSubBytesFsStage2 (invSubBytesFsStage1 st)))))

def bit64 (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

def pb (k : Nat) (x : BitVec 64) : BitVec 64 := bit64 (x.getLsbD k)

def pbFs (k : Nat) (st : FsState) : FsState :=
  ⟨pb k st.s0, pb k st.s1, pb k st.s2, pb k st.s3,
   pb k st.s4, pb k st.s5, pb k st.s6, pb k st.s7⟩

def byteToFs (b : BitVec 8) : FsState :=
  ⟨bit64 (b.getLsbD 0), bit64 (b.getLsbD 1), bit64 (b.getLsbD 2), bit64 (b.getLsbD 3),
   bit64 (b.getLsbD 4), bit64 (b.getLsbD 5), bit64 (b.getLsbD 6), bit64 (b.getLsbD 7)⟩

def fsTup (st : FsState) :=
  (st.s0, st.s1, st.s2, st.s3, st.s4, st.s5, st.s6, st.s7)

theorem invSubBytesFs_eq_invSbox_tup :
    ∀ b : BitVec 8, fsTup (invSubBytesFs (pbFs 0 (subBytesNots (byteToFs b)))) = fsTup (byteToFs (invSbox b)) := by
  decide
