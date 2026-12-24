/-!
Interpreted calls of native functions that take and return boxed values: the interpreter boxes scalar
arguments, unboxes a scalar result, and keeps borrowed arguments alive.
-/

def u8 (a b : UInt8) : UInt8 := (a * b).log2 ||| (a / b)
def u16 (a b : UInt16) : UInt16 := (a - b) % 1000
def u32 (a b : UInt32) : UInt64 := (a / b).toUInt64
def u64 (a b : UInt64) : UInt64 := ~~~(a / b)
def usize (a b : USize) : Bool := a % b != ~~~b
def i8 (a b : Int8) : Int8 := a / b
def i32 (a b : Int32) : Int64 := (a >>> b).toInt64
def i64 (a b : Int64) : Bool := a < b
def f64 (a b : Float) : UInt8 := (-(max a b)).toInt8.toUInt8
def f32 (a b : Float32) : Float := (a / b).toFloat

#guard u8 200 3 == 70
#guard u16 1 2 == 535
#guard u32 100 7 == 14
#guard u64 100 7 == 0xfffffffffffffff1
#guard usize 100 7
#guard i8 (-128) (-1) == -128
#guard i8 7 0 == 0
#guard i32 (-16) 2 == -4
#guard i64 (-1) 1
#guard f64 1.5 3.25 == 253
#guard f32 1 4 == 0.25

/-- `a` is live after calls that borrow it -/
def borrowed (a : ByteArray) (s : String) : Nat × Nat × ByteArray :=
  let n := a.size + (a.get! 1).toNat
  (n, s.utf8ByteSize + s.length, a.push 7)

#guard (let (n, m, a) := borrowed ⟨#[1, 2, 3]⟩ "äb"; (n, m, a.data)) == (5, 5, #[1, 2, 3, 7])

/-- 64-bit scalars in a loop, whose boxes are objects -/
def loop : Nat → UInt64 → Float → UInt64 × Float
  | 0, a, f => (a, f)
  | n + 1, a, f => loop n (a / 3 ^^^ 0xffffffffffff) (Float.floor (f / 2) + 100)

#guard loop 2 9 0 == (187649984473771, 150)
