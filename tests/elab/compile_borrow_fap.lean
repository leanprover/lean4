module
meta import Lean.Compiler.LCNF.EmitC
meta import Lean.Compiler.LCNF.EmitUtil

/-! A borrowed field can use its parent as owner throughout an immediate call. -/

set_option compiler.postponeCompile false

public structure Frame where
  payload : Array Nat
  count : Nat

@[noinline] public def frame (n : Nat) : Frame := ⟨#[n, n+1], n⟩
@[noinline] public def sizeOfFrame (a : @& Array Nat) (f : @& Frame) := a.size + f.count
@[noinline] public def extend (a : Array Nat) (f : @& Frame) := a.push f.count

public def readFrame (n : Nat) :=
  let f := frame n
  sizeOfFrame f.payload f

public def own (n : Nat) :=
  let f := frame n
  extend f.payload f

public def save (n : Nat) :=
  let f := frame n
  (sizeOfFrame f.payload f, f.payload)

open Lean Compiler LCNF

run_meta do
  let emit := fun n => do
    let (decls, _) ← collectUsedDecls #[n]
    emitCForDecls (← getMainModule) (decls.map (·.name))
  let c ← emit ``readFrame
  if c.contains "lean_inc_ref(v_payload" || c.contains "lean_dec_ref(v_payload" then
    throwError "unexpected retain around borrowed call"
  for n in [``own, ``save] do
    unless (← emit n).contains "lean_inc_ref(v_payload" do
      throwError "lost a required reference in {n}"
