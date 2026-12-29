/-!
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
