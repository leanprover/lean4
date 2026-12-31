module

meta import Lean
meta import all Lean.Kernel.VM.Core

/-! Require the primitive instruction for each fixed-width operation, and check its result. -/

namespace Lean.Kernel.VM.Core
open Lean Elab Command Meta

meta def checkFixed (env : Kernel.Environment) (e : Expr) (key : Name)
    (expected := LBool.true) : CoreM Unit := do
  let some p := compile env e 512 | throwError "could not compile {e}"
  let emitted := p.val.decls.any fun d => match d.op with
    | .prim _ n _ => n == key
    | _ => false
  unless emitted do logError m!"did not emit {key} for {e}"
  let actual := evaluate env e
  unless actual == expected do
    logError m!"unexpected result {actual} for {e}, expected {expected}"

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (ty, width, signed) in [(``UInt8, 8, false), (``UInt16, 16, false),
      (``UInt32, 32, false), (``UInt64, 64, false), (``Int8, 8, true),
      (``Int16, 16, true), (``Int32, 32, true), (``Int64, 64, true)] do
    let field := Name.str ty
    let modulus := 2 ^ width
    let value (n : Nat) := mkApp (mkConst (field "ofNat")) (mkRawNatLit n)
    let eq (x : Expr) (n : Nat) := mkApp2 (mkConst ``Decidable.decide)
      (mkApp3 (mkConst ``Eq [1]) (mkConst ty) x (value n))
      (mkApp2 (mkConst (field "decEq")) x (value n))
    checkFixed env (eq (value (modulus + 1)) 1) (field "ofNat")
    checkFixed env (eq (value 1) 3) (field "decEq") .false
    for (op,a,b,ans) in [("add",modulus-1,2,1), ("sub",0,1,modulus-1), ("mul",modulus-1,3,modulus-3),
        ("land",13,6,4), ("lor",13,6,15), ("xor",13,6,11)] ++ (if signed then [] else
          [("div",15,3,5), ("mod",15,4,3), ("shiftLeft",3,width+1,6), ("shiftRight",7,width+1,3)]) do
      let key := field op
      checkFixed env (eq (mkApp2 (mkConst key) (value a) (value b)) ans) key
    for (op,ans) in [("neg",modulus-3), ("complement",modulus-4)] do
      let key := field op
      checkFixed env (eq (mkApp (mkConst key) (value 3)) ans) key
  for (prop,key) in [
      (← `(UInt8.add 255 3 = 2), ``UInt8.add),
      (← `(UInt8.sub 0 1 = 255), ``UInt8.sub),
      (← `(UInt32.mul 4294967295 2 = 4294967294), ``UInt32.mul),
      (← `(UInt64.shiftLeft 2 63 = 0), ``UInt64.shiftLeft),
      (← `(UInt16.complement 1 = 65534), ``UInt16.complement),
      (← `(UInt32.shiftLeft 1 32 = 1), ``UInt32.shiftLeft),
      (← `(UInt64.shiftRight 1024 67 = 128), ``UInt64.shiftRight),
      (← `(Int8.mul 85 3 = 255), ``Int8.mul),
      (← `(Int16.xor 65535 1 = 65534), ``Int16.xor),
      (← `(Int32.lor 4 2 = 6), ``Int32.lor),
      (← `(Int64.land 7 11 = 3), ``Int64.land),
      (← `((2 : UInt8) < 3), ``UInt8.decLt),
      (← `((2 : UInt16) ≤ 2), ``UInt16.decLe)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    checkFixed env e key

end Lean.Kernel.VM.Core
