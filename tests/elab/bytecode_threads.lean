/-!
Many threads that start at the same time and all run interpreted code: each one gets its own value
stack and releases it at its end.
-/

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
