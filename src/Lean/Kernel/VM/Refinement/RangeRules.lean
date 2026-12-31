/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Refinement.Symbolic
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-!
Both range iterators split large ranges and scan small ranges sequentially.
The stop bit is false for `Nat.allLTTR` and true for `Nat.anyLTTR`.
Holes 0–5 stand for the bound, predicate, split depth, length, start, and proof.
Holes 8 and 9 stand for the predecessors of the depth and length.
-/

namespace Lean.Kernel.VM.Refinement.Ranges
open Lean Derive

def probe (c : Context) (ass : Case) (p : Pattern) : Option Head :=
  (reduceWith true c.env c.limit ass false 512 ⟨2048,[]⟩ p []).map Prod.fst

def num (i : Nat) :=
  Pattern.app (.app (.app (.const ``OfNat.ofNat 1) (.const ``Nat 0)) (.lit (.natVal i)))
    (.app (.const ``instOfNatNat 0) (.lit (.natVal i)))

def op (n inst op : Name) (a b : Pattern) :=
  let ty := Pattern.const ``Nat 0
  Pattern.app (.app (.app (.app (.app (.app (.const n 3) ty) ty) ty)
    (.app (.app (.const inst 1) ty) (.const op 0))) a) b

def half := op ``HDiv.hDiv ``instHDiv ``Nat.instDiv (.hole 3) (num 2)
def rest := op ``HSub.hSub ``instHSub ``instSubNat (.hole 3) half
def add := op ``HAdd.hAdd ``instHAdd ``instAddNat (.hole 4)

def zero (i : Nat) : Case :=
  [⟨.call i [], ``Nat.zero, []⟩, ⟨.num 0, ``Nat.zero, []⟩]

def succ (i pred : Nat) : Case :=
  [⟨.call i [], ``Nat.succ, [.hole pred]⟩, ⟨.op ``Nat.succ [.hole pred], ``Nat.succ, [.hole pred]⟩]

def test (b : Bool) : Case :=
  [⟨.op ``Nat.ble [.hole 3,num 64], if b then ``Bool.true else ``Bool.false, []⟩]

def source (halt : Bool) := if halt then ``Nat.anyLTTR else ``Nat.allLTTR
def splitName (halt : Bool) := if halt then ``Nat.anyLTTR.split else ``Nat.allLTTR.split
def combiner (halt : Bool) := if halt then ``Bool.or else ``Bool.and

def root (halt : Bool) : Pattern :=
  ((List.range 6).map Pattern.hole).foldl Pattern.app (.const (splitName halt) 0)

def loop (g k i h : Pattern) := Pattern.app (.app (.proj ``PProd 0 (.app g k)) i) h
def split (g d k i h : Pattern) := Pattern.app (.app (.app (.proj ``PProd 0 (.app g d)) k) i) h

def loopTask (g : Pattern) := loop g (.hole 3) (.hole 4) (.hole 5)
def splitTask (g : Pattern) := split g (.hole 2) (.hole 3) (.hole 4) (.hole 5)

def next (halt : Bool) (g h h' : Pattern) :=
  Head.apply (combiner halt) 0 [.app (.app (.hole 1) (.hole 4)) h, loop g (.hole 9) (add (num 1)) h']

def divide (halt : Bool) (g h h' : Pattern) :=
  Head.apply (combiner halt) 0
    [split g (.hole 8) half (.hole 4) h, split g (.hole 8) rest (add half) h']

def Loop (c : Context) (halt : Bool) (ass : Case) (p gl : Pattern) :=
  probe c (ass ++ zero 3) p = some (.ctor (if !halt then ``Bool.true else ``Bool.false) []) ∧
  ∃ h h', h.bounded 0 ∧ h'.bounded 0 ∧ probe c (ass ++ succ 3 9) p = some (next halt gl h h')

def Split (c : Context) (halt : Bool) (p gl gs : Pattern) :=
  Loop c halt (zero 2) p gl ∧ Loop c halt (succ 2 8 ++ test true) p gl ∧
  ∃ h h', h.bounded 0 ∧ h'.bounded 0 ∧ probe c (succ 2 8 ++ test false) p = some (divide halt gs h h')

def keep : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | _ => .stuck

structure Rules (c : Context) (halt : Bool) (gl gs : Pattern) : Prop where
  start : Split c halt (root halt) gl gs
  split : Split c halt (splitTask gs) gl gs
  loop : Loop c halt [] (loopTask gl) gl
  closedLoop : gl.bounded 0
  closedSplit : gs.bounded 0
  fixedLoop : gl.replace keep = gl
  fixedSplit : gs.replace keep = gs
  combine : checkShort c (.app (.app (.const (combiner halt) 0) (.hole 0)) (.hole 1)) halt halt
  lit : ∀ i ∈ [0,2,64], Derive.run c.env c.limit [] (num i) = some (.num i)
  inc : Derive.run c.env c.limit [] (add (num 1)) = some (.inc (.hole 4))
  halfRule : Derive.run c.env c.limit [] half = some (.op ``Nat.div [.hole 3,num 2])
  restRule : Derive.run c.env c.limit [] rest = some (.op ``Nat.sub [.hole 3,half])
  addRule : Derive.run c.env c.limit [] (add half) = some (.op ``Nat.add [.hole 4,half])

variable {c : Context} {gl gs : Pattern}

def checkLoop (halt : Bool) (ass : Case) (p gl : Pattern) : Option (PLift (Loop c halt ass p gl)) := do
  let some (.apply _ _ [.app _ h,.app _ h']) := probe c (ass ++ succ 3 9) p | none
  if ok : probe c (ass ++ zero 3) p = some (.ctor (if !halt then ``Bool.true else ``Bool.false) []) ∧ h.bounded 0 ∧ h'.bounded 0 ∧
      probe c (ass ++ succ 3 9) p = some (next halt gl h h') then
    return ⟨ok.1,h,h',ok.2⟩
  else none

def checkSplit (halt : Bool) (p gl gs : Pattern) : Option (PLift (Split c halt p gl gs)) := do
  let first ← checkLoop (c := c) halt (zero 2) p gl
  let second ← checkLoop (c := c) halt (succ 2 8 ++ test true) p gl
  let some (.apply _ _ [.app _ h,.app _ h']) := probe c (succ 2 8 ++ test false) p | none
  if ok : h.bounded 0 ∧ h'.bounded 0 ∧
      probe c (succ 2 8 ++ test false) p = some (divide halt gs h h') then
    return ⟨first.down,second.down,h,h',ok⟩
  else none

def check (c : Context) (halt : Bool := false) : Option { pair : Pattern × Pattern // Rules c halt pair.1 pair.2 } := do
  let some (.apply _ _ [_,.app (.app (.proj _ _ (.app gl _)) _) _]) :=
    probe c (zero 2 ++ succ 3 9) (root halt) | none
  let some (.apply _ _ [.app (.app (.app (.proj _ _ (.app gs _)) _) _) _,_]) :=
    probe c (succ 2 8 ++ test false) (root halt) | none
  let first ← checkSplit (c := c) halt (root halt) gl gs
  let second ← checkSplit (c := c) halt (splitTask gs) gl gs
  let third ← checkLoop (c := c) halt [] (loopTask gl) gl
  if ok : gl.bounded 0 ∧ gs.bounded 0 ∧ gl.replace keep = gl ∧ gs.replace keep = gs ∧
      checkShort c (.app (.app (.const (combiner halt) 0) (.hole 0)) (.hole 1)) halt halt ∧
      ([0,2,64].all fun i => decide (Derive.run c.env c.limit [] (num i) = some (.num i))) ∧
      Derive.run c.env c.limit [] (add (num 1)) = some (.inc (.hole 4)) ∧
      Derive.run c.env c.limit [] half = some (.op ``Nat.div [.hole 3,num 2]) ∧
      Derive.run c.env c.limit [] rest = some (.op ``Nat.sub [.hole 3,half]) ∧
      Derive.run c.env c.limit [] (add half) = some (.op ``Nat.add [.hole 4,half]) then
    return ⟨(gl,gs), by
      obtain ⟨cl,cs,l,s,a,z,i,h,r,d⟩ := ok
      exact ⟨first.down,second.down,third.down,cl,cs,l,s,a,by simpa using z,i,h,r,d⟩⟩
  else none

end Lean.Kernel.VM.Refinement.Ranges
