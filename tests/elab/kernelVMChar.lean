module

meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Core.Environment
meta import all Lean.Kernel.VM.Run
meta import Lean

/-! Char.ofNat must account for surrogates and code points above the Unicode range. -/

namespace Lean.Kernel.VM.Core
open Lean

run_cmd do
  let env := (← getEnv).toKernelEnv
  for n in [0,97,0xd7ff,0xd800,0xdfff,0xe000,0x10ffff,0x110000] do
    let e := mkApp (mkConst ``Char.ofNat) (mkRawNatLit n)
    let some x := lower {nums := numerals env, dec := decisions env} 64 [] e .empty
      | throwError "could not compile {e}"
    let p := program x (lower {nums := numerals env, dec := decisions env} 64)
    unless p.decls.size == 1 && p.decls[0]!.name == ``Char.ofNat do
      throwError "expected one primitive call for {e}"
    let init : Store := { left := 10000, state := {p.state with decls := p.decls} }
    let (.ctor ``Char.mk 0 #[.nat actual,.erased], _) := (eval p 10000 #[] p.main).run init
      | throwError "expected a character"
    unless actual == (Char.ofNat n).toNat do throwError "incorrect character for {n}"

end Lean.Kernel.VM.Core
