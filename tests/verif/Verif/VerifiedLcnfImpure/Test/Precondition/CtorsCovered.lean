import Verif.VerifiedLcnfImpure.Test.Util.Serialize
import Lean.Compiler.LCNF.Semantics.Generic.Invariants

/-!
Executable checker for `Sem.ToImpureDeclsOk.ctorsCovered` (`Sem.Decl.CtorsCovered`) on the recorded
`toImpure` output: every `ctor` must be directly followed by non-overlapping `uset`/`sset`
instructions covering all `usize` slots and scalar bytes of its constructor.

This checker is unverified and serves as an empirical sanity check on the real compiler's output.
-/

open Lean Compiler LCNF Ser

namespace VerifPrecondition.CtorsCovered

/-- Executable check for `Sem.ObjSetsCover r info k`. -/
def setsCover (r : FVarId) (info : CtorInfo) (k : Code .impure) : Bool :=
  let (slots, ranges) := Sem.Code.setsAfter r k
  slots.Nodup && (List.range info.usize).all (fun s => slots.contains (info.size + s)) &&
    ranges.Pairwise (fun b₁ b₂ => b₁.1 + b₁.2 ≤ b₂.1 ∨ b₂.1 + b₂.2 ≤ b₁.1) &&
    (List.range info.ssize).all fun b => ranges.any fun o => o.1 ≤ b && b < o.1 + o.2

structure Stats where
  ctors : Nat := 0
  ctorsScalar : Nat := 0
  ctorsBad : Nat := 0
  examples : Array String := #[]

partial def visit (decl : Name) (s : Stats) : Code .impure → Stats
  | .let d k =>
    let s := match d.value with
      | .ctor info _ _ =>
        let bad := !setsCover d.fvarId info k
        { s with
          ctors := s.ctors + 1
          ctorsScalar := s.ctorsScalar + if info.usize == 0 && info.ssize == 0 then 0 else 1
          ctorsBad := s.ctorsBad + if bad then 1 else 0
          examples := if bad then s.examples.push s!"{decl}: ctor {info.name} into {d.binderName}" else s.examples }
      | _ => s
    visit decl s k
  | .jp d k => visit decl (visit decl s d.value) k
  | .cases c => c.alts.foldl (fun s a => visit decl s a.getCode) s
  | .letValues _ _ _ k _ | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => visit decl s k
  | _ => s

def liftDec (x : DecodeM α) : IO α :=
  match x with
  | .ok a => return a
  | .error e => throw <| IO.userError e

/-- Checks `Decl.CtorsCovered` on all recorded `toImpure` outputs. -/
def check (invocations : Array Json) : IO UInt32 := do
  let mut s : Stats := {}
  for inv in invocations do
    let name ← liftDec <| decName (← liftDec <| field inv "pass")
    unless name == `unboxResults do continue
    let decls ← liftDec <| decDecls (← liftDec <| field inv "input")
    for decl in decls do
      if let .code c := decl.value then
        s := visit decl.name s c
  for ex in s.examples do
    IO.eprintln s!"PRECONDITION FAILS (CtorsCovered): {ex}"
  IO.println s!"CtorsCovered: {s.ctors} ctors ({s.ctorsScalar} with scalar fields) checked, {s.ctorsBad} fail"
  return if s.ctorsBad == 0 then 0 else 1

end VerifPrecondition.CtorsCovered
