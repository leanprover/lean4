/-
Copyright (c) 2026 Benjamin Reesman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Reesman
-/
module

prelude
public import Lean.Compiler.LCNF.PassManager
public import Lean.Compiler.LCNF.Check
public import Lean.Compiler.LCNF.SplitSCC
public import Lean.Compiler.LCNF.Internalize
public import Lean.Compiler.LCNF.Simp

public section

namespace Lean.Compiler.LCNF.TailLoop

register_builtin_option compiler.tailLoop : Bool := {
  defValue := false
  descr := "Try bounded tail inlining in small monomorphic recursive groups"
}
builtin_initialize registerTraceClass `Compiler.tailLoop.fused

/- At the end of mono, the SCC split is still ahead of us. Eliminate
   small cycles before ownership inference sees a call between peers.
   The standard back end is responsible for lowering the self call. -/
private abbrev D := Decl .pure
private abbrev Block := Code .pure

/-- Accept only direct saturated tail references to the group. In the
    final check the only permitted target is the chosen loop header. -/
private partial def eligible (group : Array D) (header : Option Name) : Block → Bool
  | .return .. => true
  | .cases cs => cs.alts.all fun alt => eligible group header alt.getCode
  | .let l k =>
    match l.value with
    | .const f us args =>
      if let some d := group.find? (·.name == f) then
        (header.isNone || header == some f) && us.isEmpty &&
          args.size == d.params.size && args.all (· matches .fvar ..) &&
          k.isReturnOf l.fvarId
      else eligible group header k
    | .lit .. | .proj .. => eligible group header k
    | _ => false
  | _ => false

/-- The caller has already checked arities and tail position. Copy each
    peer at most once per path, freshening its binders on entry. -/
private partial def expand (group : Array D) (seen : List Name) (c : Block) :
    OptionT (StateT Nat CompilerM) Block := do
  match c with
  | .let l k =>
    if let .const f _ args := l.value then
      if !seen.contains f then
        if let some target := group.find? (·.name == f) then
          let .code body := target.value | failure
          let cost := target.size
          guard (cost ≤ (← get))
          modify (· - cost)
          let mut s : FVarSubst .pure := {}
          for p in target.params, a in args do
            s := s.insert p.fvarId a
          eraseLetDecl l
          return ← expand group (f :: seen) (← body.internalize s)
    return .let l (← expand group seen k)
  | .cases cs =>
    let alts ← cs.alts.mapM fun alt => alt.mapCodeM (expand group seen)
    return .cases (cs.updateAlts alts)
  | _ => return c

/-- Try one header. Simplifying the copy folds constant inner-loop bounds.
    Reject any remaining edge to a peer and any mutual cycle among peers. -/
private def attempt (group : Array D) (root : D) : CompilerM (Option D) := do
  -- Share one copy budget across all branches. Code.size counts LCNF nodes.
  let copy ← root.internalize
  let .code old := copy.value | return none
  let some next ← (expand group [root.name] old).run.run' 48 | return none
  let d ← ({copy with value := .code next, recursive := true} : D).simp {inlineDefs := false}
  let .code body := d.value | return none
  unless body.sizeLe 48 && eligible group (some root.name) body do return none
  -- Recompute the flag from just this body. Its original flag belongs to the SCC.
  unless (markRecDecls #[{d with recursive := false}])[0]!.recursive do return none
  let after := group.map fun x => if x.name == d.name then d else x
  unless (← splitScc after).all (·.size == 1) do return none
  return some d

private def fuse (group : Array D) : CompilerM (Option D) := do
  if group.size < 2 || group.size > 3 then return none
  for d in group do
    let .code b := d.value | return none
    unless d.safe && !d.noinlineAttr && d.levelParams.isEmpty &&
        d.params.size ≤ 32 && b.sizeLe 32 && eligible group none b do
      return none
  let root := group[0]!
  -- Restore the local context and binder counter on a failed speculation.
  let saved : CompilerM.State ← get
  let some d ← attempt group root | do
    set saved
    return none
  root.erase
  d.check
  trace[Compiler.tailLoop.fused] "FUSED {d.name} members={group.size} size={root.size}->{d.size}"
  return some d

private def runPass (ds : Array D) : CompilerM (Array D) := do
  unless ds.size > 1 && compiler.tailLoop.get (← getOptions) do return ds
  let mut changed : Std.HashMap Name D := {}
  for group in ← splitScc ds do
    if let some d ← fuse group then
      changed := changed.insert d.name d
  if changed.isEmpty then return ds
  return ds.map fun d => changed.getD d.name d

def loopPass : Pass where
  name := `tailLoop
  phase := .mono
  phaseOut := .mono
  run := runPass

end Lean.Compiler.LCNF.TailLoop
