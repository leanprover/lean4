module
import Lean

/-!
Check that hinted proofs respect the kernel's numeral, heartbeat, and cancellation limits.
The companion script sets the numeral limit to 16 bytes.
-/

open Lean Meta

def big : Nat := 18446744073709551616
def product := Nat.ble 1 (big * big)
def shifted := Nat.ble 1 (1 <<< 200)
def power := Nat.ble 1 (2 ^ 100)
def bounded := Nat.beq (4294967296 * 4294967296) big
def longLoop := Nat.beq (List.range 1000).length 1000

def hintedDecl (n : Name) (eager : Bool) : MetaM Declaration := do
  let type ← mkEq (mkConst n) (mkConst ``Bool.true)
  if eager then
    let value := mkApp2 (mkConst ``id [0]) type eagerReflBoolTrue
    return .thmDecl { name := `checked, levelParams := [], type, value }
  let dec ← mkDecide type
  let eq ← mkEq dec (mkConst ``Bool.true)
  let h := mkApp2 (mkConst ``nbeReduce [0]) eq reflBoolTrue
  let value := mkApp3 (mkConst ``of_decide_eq_true) type dec.appArg! h
  return .thmDecl { name := `checked, levelParams := [], type, value }

def checkLimits (eager : Bool) : MetaM Unit := do
  let env := (← getEnv).toKernelEnv
  for n in [``product, ``shifted, ``power] do
    let d ← hintedDecl n eager
    let .error (.other msg) := env.addDeclCore 0 0 d none
      | throwError "expected the kernel to reject the oversized numeral in {n}"
    unless msg.contains "LEAN_NAT_MAX_SIZE" do throwError "unexpected error for {n}: {msg}"
  let d ← hintedDecl ``longLoop eager
  let .error .deterministicTimeout := env.addDeclCore 150 0 d none
    | throwError "expected a heartbeat timeout"
  let token ← IO.CancelToken.new
  token.set
  let .error .interrupted := env.addDeclCore 0 0 d (some token)
    | throwError "expected cancellation"
  for n in [``bounded, ``longLoop] do
    let d ← hintedDecl n eager
    let _ ← ofExceptKernelException (env.addDeclCore 0 0 d none)

run_meta do
  checkLimits false
  checkLimits true
