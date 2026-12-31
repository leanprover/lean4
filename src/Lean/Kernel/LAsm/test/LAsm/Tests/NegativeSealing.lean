module

import LAsm
import LAsm.MemLemmas
import LAsm.SemanticsLemmas
import LAsm.ByteInterp
public meta import Lean

namespace LAsm.Tests.NegativeSealing

open Lean Elab Command
open LAsm

/-! ### 1. Programmatic kernel-sealing verification harness (plain `import LAsm` only!) -/

private structure UnsealedAlign where
  impl : Fin 13

private def UnsealedAlign.log2 (a : UnsealedAlign) : Nat := a.impl.val
private def UnsealedAlign.bytes (a : UnsealedAlign) : Nat := 2 ^ a.impl.val

meta section

private def runCmdErrors (stx : Syntax) : CommandElabM (Array String) := do
  let savedMsgs := (← get).messages
  modify fun s => { s with messages := {} }
  let errs ← withoutModifyingEnv do
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
      try
        elabCommand stx
        let msgs := (← get).messages
        let mut out : Array String := #[]
        for m in msgs.toList do
          if m.severity == .error then
            out := out.push (← m.data.toString)
        pure out
      catch e =>
        pure #[← e.toMessageData.toString]
  modify fun s => { s with messages := savedMsgs }
  return errs

private def assertRejectsAllCmd (label : String) (expectedAll : List String) (stx : Syntax) :
    CommandElabM Unit := do
  let errs ← runCmdErrors stx
  if errs.isEmpty then
    throwError "[SEALING LEAK] {label}: command unexpectedly compiled without error"
  let combined := "\n".intercalate errs.toList
  for expected in expectedAll do
    if !(combined.contains expected) then
      throwError "[WRONG ERROR] {label}: expected substring `{expected}`, got:\n{combined}"

private def assertCompilesSrc (label : String) (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<pos>" with
  | .error e => throwError "[POS PARSE ERROR] {label}: {e}"
  | .ok stx =>
    let errs ← runCmdErrors stx
    if !errs.isEmpty then
      let msg := "\n".intercalate errs.toList
      throwError "[VACUOUS PROBE] positive control `{label}` failed:\n{msg}"

private def assertRejectsSrc (label : String) (expectedAll : List String) (src : String) :
    CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<neg>" with
  | .error e => throwError "[PARSE ERROR] {label}: {e}"
  | .ok stx => assertRejectsAllCmd label expectedAll stx

private def assertSealedStruct (tyName : Name) (ty : Term) (privField : Name := `impl) :
    CommandElabM Nat := do
  let ctorId := mkIdent (tyName ++ `mk)
  let fldId := mkIdent privField
  let privCtor := s!"Constructor for `{tyName}` is marked as private"
  let privStruct := "invalid {...} notation, constructor for `"
  let mkMsg := s!"Unknown constant `{tyName}.mk`"
  let privConst := "Unknown constant `_private."
  let probes : Array (String × List String × Syntax) := #[
    ("anon ctor", [privCtor], ← `(command| private def negAnon : $ty := ⟨()⟩)),
    (".mk", [mkMsg], ← `(command| private def negMk : $ty := $ctorId ())),
    ("struct lit", [privStruct], ← `(command| private def negSL : $ty := { impl := () })),
    ("struct upd", [privStruct], ← `(command| private def negSU (x : $ty) : $ty := { x with })),
    (s!".{privField}", [privConst], ← `(command| private def negFld (x : $ty) := x.$fldId)),
    (".1 proj", [privConst], ← `(command| private def negP1 (x : $ty) := x.1)),
    ("match", [privCtor],
      ← `(command| private def negM (x : $ty) : Nat := match x with | ⟨_⟩ => 0)),
    ("let destr", [privCtor],
      ← `(command| private def negLD (x : $ty) : Nat := let ⟨_⟩ := x; 0))
  ]
  for (lbl, exp, stx) in probes do
    assertRejectsAllCmd s!"{tyName} {lbl}" exp stx
  return probes.size

private def checkSealedStructs : CommandElabM (Array Name × Nat) := do
  let specs : Array (Name × Term × Name) := #[
    (`LAsm.MemWidth, ← `(LAsm.MemWidth), `impl),
    (`LAsm.Align, ← `(LAsm.Align), `impl),
    (`LAsm.Op, ← `(LAsm.Op [] []), `impl),
    (`LAsm.MemOp, ← `(LAsm.MemOp [] []), `impl),
    (`LAsm.ByteArrayExpr, ← `(LAsm.ByteArrayExpr (LAsm.Var.sem .W64)), `impl),
    (`LAsm.Body, ← `(LAsm.Body (LAsm.Var.sem .W64) []), `impl),
    (`LAsm.FnDef, ← `(LAsm.FnDef .W64 (LAsm.Var.sem .W64) [] []), `impl),
    (`LAsm.Module, ← `(LAsm.Module .W64 (LAsm.Var.sem .W64) []), `impl),
    (`LAsm.Body.State, ← `(LAsm.Body.State .W64), `impl),
    (`LAsm.Post, ← `(LAsm.Post .W64 []), `impl),
    (`LAsm.Body.Env, ← `(LAsm.Body.Env .W64), `impl),
    (`LAsm.Module.State, ← `(LAsm.Module.State .W64), `mem_),
    (`LAsm.Fn, ← `(LAsm.Fn .W64 [] []), `impl),
    (`LAsm.ByteInterp.CompiledMod, ← `(LAsm.ByteInterp.CompiledMod []), `impl)
  ]
  let mut total := 0
  for (n, ty, fld) in specs do
    total := total + (← assertSealedStruct n ty fld)
  return (specs.map Prod.fst, total)

private def checkSealedEnumExhaustiveness : CommandElabM Nat := do
  -- Positive controls on unsealed `AluWidth` and `UnsealedAlign` verify non-vacuity.
  assertCompilesSrc "AluWidth match"
    "private def posAluM (w : LAsm.AluWidth) : Nat := match w with | .W32 => 0 | .W64 => 1"
  assertCompilesSrc "AluWidth cases"
    "private theorem posAluC (w : LAsm.AluWidth) : w = .W32 ∨ w = .W64 := by cases w <;> simp"
  assertCompilesSrc "AluWidth injection"
    "private theorem posAluI (h : LAsm.AluWidth.W32 = LAsm.AluWidth.W64) : False := by injection h"
  assertCompilesSrc "UnsealedAlign cap cases+decide"
    "private theorem posAlignCapC : ∀ a : UnsealedAlign, a.bytes ≤ 4096 := \
     fun a => by cases a with | mk i => revert i; decide"
  assertCompilesSrc "UnsealedAlign casesOn"
    "private def posAlignCasesOn (a : UnsealedAlign) : Nat := \
     UnsealedAlign.casesOn (motive := fun _ => Nat) a (fun x => x.val)"
  assertCompilesSrc "UnsealedAlign bytes unfold"
    "private theorem posAlignBytesU (a : UnsealedAlign) : a.bytes ≤ 4096 := \
     by unfold UnsealedAlign.bytes; exact Nat.pow_le_pow_right (by decide) \
       (Nat.le_of_lt_succ a.impl.isLt)"
  assertCompilesSrc "UnsealedAlign cap omega"
    "private theorem posAlignCapO (a : UnsealedAlign) : a.log2 ≤ 12 := \
     by unfold UnsealedAlign.log2; omega"
  assertCompilesSrc "UnsealedAlign cap grind"
    "private theorem posAlignCapG (a : UnsealedAlign) : a.log2 ≤ 12 := \
     by grind [UnsealedAlign.log2]"
  let probes : Array (String × List String × String) := #[
    ("MemWidth match", ["Dependent elimination failed", "not exposed"],
      "private def negMemM (w : LAsm.MemWidth) : Nat := \
       match w with | .W8 => 0 | .W16 => 1 | .W32 => 2 | .W64 => 3"),
    ("MemWidth cases", ["Unknown constant `_private."],
      "private theorem negMemC (w : LAsm.MemWidth) : \
       w = .W8 ∨ w = .W16 ∨ w = .W32 ∨ w = .W64 := by cases w <;> simp"),
    ("MemWidth injection", ["Tactic `injection` failed"],
      "private theorem negMemI (h : LAsm.MemWidth.W8 = LAsm.MemWidth.W16) : \
       False := by injection h"),
    ("Align cap cases", ["Unknown constant `_private."],
      "private theorem negAlignCapC : ∀ a : LAsm.Align, a.bytes ≤ 4096 := \
       fun a => by cases a; exact Nat.le_refl _"),
    ("Align bytes unfold", ["failed to unfold"],
      "private theorem negAlignBytesU (a : LAsm.Align) : a.bytes ≤ 4096 := \
       by unfold LAsm.Align.bytes; omega"),
    ("Align cap grind", ["`grind` has failed"],
      "private theorem negAlignCapG : ∀ a : LAsm.Align, a.bytes ≤ 4096 := \
       by grind [LAsm.Align.bytes_pos, LAsm.Align.bytes_isPowerOfTwo]"),
    ("Align log2 inaccessible", ["Unknown constant"],
      "private def negAlignLog (a : LAsm.Align) : Nat := LAsm.Align.log2 a"),
    ("Align bytes_le_4096 inaccessible", ["Unknown constant"],
      "private theorem negAlignCapThm (a : LAsm.Align) : a.bytes ≤ 4096 := \
       LAsm.Align.bytes_le_4096 a"),
    ("Align casesOn leak", ["Unknown constant `_private."],
      "private def negAlignCasesOn (a : LAsm.Align) : Nat := \
       LAsm.Align.casesOn (motive := fun _ => Nat) a (fun x => x.val.val)"),
    ("Body.State casesOn Mem 64 leak", ["Unknown constant `_private."],
      "private def negStateCasesOn (s : LAsm.Body.State .W64) : Mem 64 := \
       LAsm.Body.State.casesOn (motive := fun _ => Mem 64) s id"),
    ("Post casesOn fn leak", ["Unknown constant `_private."],
      "private def negPostCasesOn (Q : LAsm.Post .W64 []) : \
       LAsm.Body.State .W64 → LAsm.vars LAsm.Ty.Interp [] → Prop := \
       LAsm.Post.casesOn \
         (motive := fun _ => LAsm.Body.State .W64 → LAsm.vars LAsm.Ty.Interp [] → Prop) Q id")
  ]
  for (lbl, exp, src) in probes do assertRejectsSrc lbl exp src
  return probes.size

private def checkOpaqueProbes : CommandElabM (Array Name × Nat) := do
  let wpProbes : Array (Name × String × List String × String) := #[
    (`LAsm.Body.Wp, "Body.Wp unfold", ["failed to unfold"],
      "private theorem n2 (e : LAsm.Body.Env .W64) (s : LAsm.Body.State .W64) \
       (b : LAsm.Body (LAsm.Var.sem .W64) []) (Q : LAsm.Post .W64 []) (h : LAsm.Body.Wp e s b Q) : \
       True := by unfold LAsm.Body.Wp at h; trivial"),
    (`LAsm.FnDef.Wp, "FnDef.Wp unfold", ["failed to unfold"],
      "private theorem n4 (e : LAsm.Body.Env .W64) (s : LAsm.Body.State .W64) \
       (f : LAsm.FnDef .W64 (LAsm.Var.sem .W64) [] []) (Q : LAsm.Post .W64 []) \
       (h : LAsm.FnDef.Wp e s f () Q) : True := by unfold LAsm.FnDef.Wp at h; trivial"),
    (`LAsm.Module.Wp, "Module.Wp unfold", ["failed to unfold"],
      "private theorem n5 (ms : LAsm.Module.State .W64) \
       (m : LAsm.Module .W64 (LAsm.Var.sem .W64) []) \
       (Q : LAsm.Module.State .W64 → LAsm.ExportFns .W64 [] → Prop) \
       (h : LAsm.Module.Wp ms m Q) : \
       True := by unfold LAsm.Module.Wp at h; trivial"),
    (`LAsm.Fn.Wp, "Fn.Wp unfold", ["failed to unfold"],
      "private theorem n6 (e : LAsm.Body.Env .W64) (s : LAsm.Body.State .W64) \
       (f : LAsm.Fn .W64 [] []) (Q : LAsm.Post .W64 []) (h : LAsm.Fn.Wp e s f () Q) : \
       True := by unfold LAsm.Fn.Wp at h; trivial"),
    (`LAsm.Op.Wp, "Op.Wp unfold", ["failed to unfold"],
      "private theorem n7 (op : LAsm.Op [] []) (Q : LAsm.vars LAsm.Ty.Interp [] → Prop) \
       (h : LAsm.Op.Wp op () Q) : True := by unfold LAsm.Op.Wp at h; trivial"),
    (`LAsm.MemOp.Wp, "MemOp.Wp unfold", ["failed to unfold"],
      "private theorem n8 (ro m : Mem 64) (op : LAsm.MemOp [] []) \
       (Q : Mem 64 → LAsm.vars LAsm.Ty.Interp [] → Prop) (h : LAsm.MemOp.Wp ro m op () Q) : \
       True := by unfold LAsm.MemOp.Wp at h; trivial"),
    (`LAsm.ByteArrayExpr.Wp, "ByteArrayExpr.Wp unfold", ["failed to unfold"],
      "private theorem n9 (e : LAsm.ByteArrayExpr (LAsm.Var.sem .W64)) (Q : ByteArray → Prop) \
       (h : LAsm.ByteArrayExpr.Wp e Q) : True := by unfold LAsm.ByteArrayExpr.Wp at h; trivial")
  ]
  let extraProbes : Array (String × List String × String) := #[
    ("Body.Wp cases", ["not an inductive"],
      "private theorem n1 (e : LAsm.Body.Env .W64) (s : LAsm.Body.State .W64) \
       (b : LAsm.Body (LAsm.Var.sem .W64) []) (Q : LAsm.Post .W64 []) (h : LAsm.Body.Wp e s b Q) : \
       True := by cases h"),
    ("Body.Wp.rec", ["Unknown constant"],
      "private theorem n3 : True := by let _ := @LAsm.Body.Wp.rec; trivial"),
    ("ByteInterp.Prog inaccessible", ["Unknown identifier"],
      "private def n16 (p : LAsm.ByteInterp.Prog) := p"),
    ("ByteInterp.Prog.Wp.rec", ["Unknown identifier"],
      "private theorem n17 : True := by let _ := @LAsm.ByteInterp.Prog.Wp.rec; trivial"),
    ("Body.Env.Sub unfold", ["failed to unfold"],
      "private theorem n10 (e₁ e₂ : LAsm.Body.Env .W64) (h : e₁.Sub e₂) : \
       True := by unfold LAsm.Body.Env.Sub at h; trivial"),
    ("Op.add unfold", ["failed to unfold"],
      "private theorem n11 : LAsm.Op.add (w := .W64) = LAsm.Op.add := by unfold LAsm.Op.add; rfl"),
    ("Body.State.mem unfold", ["failed to unfold"],
      "private theorem n12 (s : LAsm.Body.State .W64) : \
       s.mem = s.mem := by unfold LAsm.Body.State.mem; rfl"),
    ("Post.apply unfold", ["failed to unfold"],
      "private theorem n13 (Q : LAsm.Post .W64 []) (s : LAsm.Body.State .W64) \
       (h : Q.apply s ()) : True := by unfold LAsm.Post.apply at h; trivial"),
    ("MemWidth.bytes unfold", ["failed to unfold"],
      "private theorem n14 (w : LAsm.MemWidth) : \
       w.bytes = w.bytes := by unfold LAsm.MemWidth.bytes; rfl")
  ]
  for (_, lbl, exp, src) in wpProbes do assertRejectsSrc lbl exp src
  for (lbl, exp, src) in extraProbes do assertRejectsSrc lbl exp src
  return (wpProbes.map Prod.fst, wpProbes.size + extraProbes.size)

private def checkProbeCompleteness (probedStructs probedWps : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let hasPfx (p n : Name) : Bool := n == p || (p.isPrefixOf n && n != p)
  let mut (visited, queue, i) : NameSet × Array Name × Nat :=
    ({}, #[`LAsm, `LAsm.MemLemmas, `LAsm.SemanticsLemmas, `LAsm.ByteInterp], 0)
  let mut (missingStructs, missingWps) : Array Name × Array Name := (#[], #[])
  let mut (foundStructs, foundWps) : Nat × Nat := (0, 0)
  while h : i < queue.size do
    let m := queue[i]; i := i + 1
    if visited.contains m then continue
    visited := visited.insert m
    let some idx := env.getModuleIdx? m
      | throwError "[COMPLETENESS] public module `{m}` not imported"
    let md := env.header.moduleData[idx.toNat]!
    for imp in md.imports do
      if imp.isExported && !imp.isMeta && hasPfx `LAsm imp.module &&
         !visited.contains imp.module then
        queue := queue.push imp.module
    for n in md.constNames do
      if isPrivateName n || isMarkedMeta env n then continue
      if let some ci := env.find? n then
        match ci with
        | .inductInfo iv =>
          if (env.find? (n ++ `mk)).isNone && !iv.ctors.isEmpty &&
             iv.ctors.all isPrivateName then
            foundStructs := foundStructs + 1
            if !probedStructs.contains n then missingStructs := missingStructs.push n
        | .axiomInfo _ =>
          if getOriginalConstKind? env n matches some .induct then
            foundStructs := foundStructs + 1
            if !probedStructs.contains n then missingStructs := missingStructs.push n
        | _ => pure ()
        if n matches .str _ "Wp" then
          foundWps := foundWps + 1
          if !probedWps.contains n then missingWps := missingWps.push n
  if foundStructs == 0 then
    throwError "[COMPLETENESS] no public sealed structs found"
  if foundWps == 0 then
    throwError "[COMPLETENESS] no public *.Wp definitions found"
  if !missingStructs.isEmpty then
    throwError "[COMPLETENESS] unprobed sealed structs: {missingStructs.toList}"
  if !missingWps.isEmpty then
    throwError "[COMPLETENESS] unprobed public *.Wp defs: {missingWps.toList}"

end

local elab "check_all_sealed" : command => do
  let (probedStructs, cSealed) ← checkSealedStructs
  let cEnum ← checkSealedEnumExhaustiveness
  let (probedWps, cOpaque) ← checkOpaqueProbes
  checkProbeCompleteness probedStructs probedWps
  let total := cSealed + cEnum + cOpaque
  IO.println <|
    s!"=== NEGATIVE_SEALING: PASS ({probedStructs.size} sealed types × 8 + {cEnum} enum + " ++
    s!"{cOpaque} opaque = {total} rejections, {probedWps.size} *.Wp covered) ==="

check_all_sealed

/-! ### 2. Direct `#guard_msgs` spot checks -/

/-- error: Invalid `⟨...⟩` notation: Constructor for `LAsm.Body` is marked as private -/
#guard_msgs in
private def guardBodyAnon : Body (Var.sem .W64) [] := ⟨()⟩

/-- error: Unknown constant `_private.LAsm.Align.0.LAsm.Align.impl` -/
#guard_msgs in
private def guardAlignImpl (a : Align) := a.impl

/--
error: Tactic `cases` failed: major premise type is not an inductive type
  Body.Wp env s b Q

Explanation: the `cases` tactic is for constructor-based reasoning as well as for applying custom
cases principles with a `using` clause or a registered `@[cases_eliminator]` theorem. The above
type neither is an inductive type nor has a registered theorem.

env : Body.Env AddrWidth.W64
s : Body.State AddrWidth.W64
b : Body (Var.sem AddrWidth.W64) []
Q : Post AddrWidth.W64 []
h : Body.Wp env s b Q
⊢ True
-/
#guard_msgs (whitespace := lax) in
private theorem guardBodyWpCases (env : Body.Env .W64) (s : Body.State .W64)
    (b : Body (Var.sem .W64) []) (Q : Post .W64 []) (h : Body.Wp env s b Q) : True := by cases h

end LAsm.Tests.NegativeSealing
