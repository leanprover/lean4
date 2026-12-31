/-! Test multiple results through binds, error forwarding, boxed boundaries and tail calls. -/

@[noinline] def step (x : Nat) : Except String Nat :=
  if x == 0 then .error (toString x) else .ok (x + 1)

@[noinline] def twice (x : Nat) : Except String Nat := do
  step (← step x)

@[noinline] def keep (x : Nat) : Except String Nat × Except String Nat :=
  let r := twice x
  (r, r)

@[noinline, nospecialize] def applyStep (f : Nat → Except String Nat) (x : Nat) : Except String Nat :=
  f x

@[noinline] def choose (x y : Except String Nat) (b : Bool) : Except String Nat :=
  if b then x else y

@[noinline] def readArg (x : @& String) (b : Bool) : EIO String String := do
  if b then throw x
  return x

@[noinline] def go (x : String) (n : Nat) : EIO String String := do
  match n with
  | 0 => return x
  | n+1 => go (← readArg x false) n

@[noinline] def scalar (x : UInt64) : Except UInt64 UInt64 :=
  if x == 0 then .error x else .ok (x + 1)

@[unbox] inductive PairResult where
  | left (a b : String)
  | right (a b : String)

@[noinline] def dup (x : @& String) (b : Bool) : PairResult :=
  if b then .left x x else .right x x

@[noinline] def useDup (x : @& String) (b : Bool) : String :=
  match dup x b with
  | .left a c => a ++ c
  | .right _ _ => x

@[noinline] def ioStep (ref : IO.Ref Nat) : IO Unit := do
  ref.modify (· + 1)

def main : IO Unit := do
  let n := 2^100
  unless (twice n).toOption == some (n+2) do throw <| IO.userError "big nat"
  unless (applyStep twice 0).toOption == none do throw <| IO.userError "closure"
  let (a, b) := keep n
  unless a.toOption == b.toOption && a.toOption == some (n+2) do throw <| IO.userError "escape"
  let .ok p := choose a (.error "error") true | throw <| IO.userError "boxed success"
  let .error e := choose b (.error "error") false | throw <| IO.userError "boxed error"
  unless p == n+2 && e == "error" && a.toOption == some p do throw <| IO.userError "shared"
  let x := toString n
  let .error e ← (readArg x true).toBaseIO | throw <| IO.userError "throw"
  let .ok y ← (go x 100000).toBaseIO | throw <| IO.userError "loop"
  unless e == x && y == x do throw <| IO.userError "borrow"
  let .ok y := scalar 0xffffffffffffffff | throw <| IO.userError "scalar"
  unless y == 0 do throw <| IO.userError "unbox"
  unless useDup x true == x ++ x && useDup x false == x do throw <| IO.userError "duplicate fields"
  let ref ← IO.mkRef 0
  ioStep ref
  ioStep ref
  unless (← ref.get) == 2 do throw <| IO.userError "effects"
