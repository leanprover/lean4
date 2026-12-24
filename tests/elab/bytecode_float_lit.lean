/-!
Float literals in interpreted constants and functions.
-/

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
