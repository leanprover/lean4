/-!
Runs Lean programs in the interpreter. Each section has its own programs and tests one part of the
bytecode: array updates, calls of native functions, float literals, code that runs while another
function releases an object or panics, threads, and `extern` functions without native code.
-/

/-!
## Array updates

Interpreted code that reads an array slot and overwrites it: on an exclusive and on a shared array,
with `Nat` and `USize` indices, and with an element that the array contains twice.
-/

namespace ArrayExchange

@[noinline] def exchange (xs : Array String) (i : Nat) (h : i < xs.size) (v : String) :
    String × Array String :=
  let old := xs[i]
  let ys := xs.set i v
  (old, ys)

@[noinline] def uexchange (xs : Array String) (i : USize) (h : i.toNat < xs.size) (v : String) :
    String × Array String :=
  let old := xs.uget i h
  let ys := xs.uset i v h
  (old, ys)

@[noinline] def mk (n : Nat) : Array String :=
  let s := toString (n + 1000)
  #[s, s, toString n]

def run (n : Nat) : Bool := Id.run do
  let xs := mk n
  if h : 1 < xs.size then
    let (a, ys) := exchange xs 1 h "x"
    -- `xs` is still in use, so the update copied it
    unless a == xs[0]! && xs[1]! == a && ys[1]! == "x" && ys[0]! == a do return false
  if h : (0 : USize).toNat < xs.size then
    let (a, ys) := uexchange xs 0 h "y"
    unless ys == #["y", a, toString n] do return false
    let zss := (Array.replicate 3 ys).modify 1 (·.push a)
    unless zss == #[ys, ys.push a, ys] do return false
  return true

#guard (List.range 3000).all run

end ArrayExchange

/-!
## Calls with boxed values

Interpreted calls of native functions that take and return boxed values: the interpreter boxes scalar
arguments, unboxes a scalar result, and keeps borrowed arguments alive.
-/

namespace BoxedCall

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

end BoxedCall

/-!
## Float literals

Float literals in interpreted constants and functions.
-/

namespace FloatLit

@[noinline] def hide (x : α) : α := x

def c64 : Float := 2.5
def c32 : Float32 := -0.1
@[noinline] def f64 (x : Float) : Float := if x < 1e-3 then -0.0 else x * 1.5 + 5e-324
@[noinline] def f32 (x : Float32) : Float32 := if x < 1 then 3.4028235e38 else x * 0.1

#guard c64.toBits == (Float.ofScientific (hide 25) true 1).toBits
#guard c32.toBits == (-(Float32.ofScientific (hide 1) true 1)).toBits
#guard (f64 0).toBits == 0x8000000000000000
#guard (f32 0).toBits == 0x7f7fffff
#guard (f32 2).toBits == (Float32.ofScientific (hide 2) true 1).toBits
#guard (List.range 1000).foldl (fun s _ => s + f64 2) 0 == 3000

end FloatLit

/-!
## Code that runs at the release of an object

The release of an object can run interpreted code: the last reference to a promise runs its
`sync := true` continuations. Checks that such a continuation does not overwrite the variables of the
bytecode function that releases the object.
-/

namespace FreeReentry

@[noinline] def fill (n : Nat) (a b c d e f g h : Nat) : Nat :=
  if n = 0 then a + b + c + d + e + f + g + h
  else fill (n - 1) (b + 1) (c + 1) (d + 1) (e + 1) (f + 1) (g + 1) (h + 1) (a + 1)

@[noinline] def cont (r : IO.Ref Nat) (x : Option Nat) : BaseIO Unit :=
  r.set (fill 100 (x.getD 7) 2 3 4 5 6 7 8)

/-- a promise whose release calls `cont r none` -/
@[noinline] def mkPromise (r : IO.Ref Nat) : IO (IO.Promise Nat) := do
  let p ← IO.Promise.new
  discard <| BaseIO.mapTask (sync := true) (cont r) p.result?
  return p

@[noinline] def byDec (p : IO.Promise Nat) (a b : Nat) : Nat × Option (IO.Promise Nat) :=
  if a > 100 then (b, some p) else (a * 1000 + b, none)

/-- `byDec` in the frame of a call from bytecode -/
@[noinline] def byCall (p : IO.Promise Nat) (a b : Nat) : Nat :=
  let c := a + b
  (byDec p a b).1 + c

@[noinline] def byField (xs : IO.Promise Nat × Nat) (a b : Nat) : Nat × Nat :=
  let (_, n) := xs
  (a * 1000 + b, n)

@[noinline] def bySet (xs : Array (Option (IO.Promise Nat))) (i : Nat) (a b : Nat) :
    Array (Option (IO.Promise Nat)) × Nat :=
  (xs.set! i none, a * 1000 + b)

@[noinline] def byUSet (xs : Array (Option (IO.Promise Nat))) (i : USize) (h : i.toNat < xs.size)
    (a b : Nat) : Array (Option (IO.Promise Nat)) × Nat :=
  (xs.uset i none h, a * 1000 + b)

def test (f : IO.Promise Nat → Nat) : IO Unit := do
  let r ← IO.mkRef 0
  let n := f (← mkPromise r)
  IO.println s!"{n} {← r.get}"

/--
info: 5006 842
5017 842
5006 842
5006 842
5006 842
-/
#guard_msgs in
#eval do
  test fun p => (byDec p 5 6).1
  test fun p => byCall p 5 6
  test fun p => (byField (p, 1) 5 6).1
  test fun p => (bySet #[some p] 0 5 6).2
  test fun p => (byUSet #[some p] 0 (by simp) 5 6).2

end FreeReentry

/-!
## Code that runs at a panic

An index out of bounds panics, and the panic message goes to the current `stderr` stream, which can be
interpreted code. Checks that this code does not overwrite the variables of the bytecode function that
panics.
-/

namespace PanicReentry

@[noinline] def count (n : Nat) (s : String) : Nat :=
  let a := n % 100 + 1
  let b := a * 3
  let c := b + a
  let d := c * b
  [a, b, c, d, d + c].foldl (· + ·) s.length

def stream (r : IO.Ref Nat) : IO.FS.Stream where
  flush := pure ()
  read _ := pure .empty
  write _ := pure ()
  getLine := pure ""
  putStr s := do r.set (count (← r.get) s)
  isTty := pure false

@[noinline] def getOutOfBounds (xs : Array Nat) (i a b c d : Nat) : Nat :=
  let p := a * 7
  let q := b * 11
  let r := c * 13
  let s := d * 17
  let y := xs[i]!
  p + q + r + s + y + a + b + c + d

@[noinline] def nested (n : Nat) (xs : Array Nat) (i : Nat) : Nat :=
  match n with
  | 0 => let k := xs.size; getOutOfBounds xs i (k - 1) k (k + 1) (k + 2)
  | n + 1 => nested n xs i + 1

/--
info: 166
167
168
-/
#guard_msgs in
#eval show IO Unit from do
  let r ← IO.mkRef 0
  let calls ← IO.mkRef 0
  for _ in *...3 do
    let v ← IO.withStderr (stream r) do
      let c ← calls.get
      return nested (20 + c) #[c, c] (c + 100)
    calls.modify (· + 1)
    IO.println s!"{v}"

end PanicReentry

/-!
## Threads

Many threads that start at the same time and all run interpreted code: each one gets its own value
stack and releases it at its end.
-/

namespace Threads

def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + n % 7

def round (threads : Nat) : IO Nat := do
  let tasks ← (List.range threads).mapM fun i =>
    IO.asTask (prio := .dedicated) (return sumTo (100 + i))
  tasks.foldlM (init := 0) fun s t => return s + (← IO.ofExcept (← IO.wait t))

def expected (threads : Nat) : Nat :=
  (List.range threads).foldl (fun s i => s + sumTo (100 + i)) 0

#eval show IO Unit from do
  for _ in [0:100] do
    unless (← round 16) == expected 16 do throw <| .userError "wrong result"

end Threads

/-!
## `extern` functions without native code

An `extern` declaration of an interpreted module has no compiled wrapper. A call must throw, also if
the process has a C function with the name of the `extern` declaration, because the interpreter cannot
know that this function has the type of the declaration.
-/

@[extern "strlen"] opaque size (s : @& String) : USize
@[noinline] def viaSize (s : String) : USize := size s

/--
error: Could not find native implementation of external declaration 'size' (symbols 'l_size___boxed' or 'l_size').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
-/
#guard_msgs in
#eval viaSize "hello"

@[extern "index"] opaque index (s : @& String) (n : @& Nat) : Nat
@[noinline] def viaIndex (s : String) (n : Nat) : Nat := index s n

/--
error: Could not find native implementation of external declaration 'index' (symbols 'l_index___boxed' or 'l_index').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
-/
#guard_msgs in
#eval viaIndex "hello" 3

-- the interpreter has an instruction for `lean_nat_add`
@[extern "lean_nat_add"] opaque add (a b : @& Nat) : Nat
@[noinline] def viaAdd (a b : Nat) : Nat := add a b

/--
error: Could not find native implementation of external declaration 'add' (symbols 'l_add___boxed' or 'l_add').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
-/
#guard_msgs in
#eval viaAdd 1 2

@[extern "abs"] opaque absolute : UInt32 → UInt32
@[noinline] def viaAbsolute (n : UInt32) : UInt32 := absolute n

/--
error: Could not find native implementation of external declaration 'absolute' (symbols 'l_absolute___boxed' or 'l_absolute').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
-/
#guard_msgs in
#eval viaAbsolute 1
