/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic
import all Lean.Kernel.VM.DeriveProofs

/-!
Derive the three equations of `Nat.powMod` from the active declarations.
Well-founded recursion on the exponent lowers to a fuel-indexed recursor
applied to a dependent pair. Check the same equations at both entry points.
-/

namespace Lean.Kernel.VM.Refinement.Power
open Lean Derive

-- The two data fields occupy slots 0 and 1. Slot 2 is the fixed modulus,
-- 3 the packed argument, 6 the fuel and 7 its predecessor.
def root := Pattern.app (.app (.app (.const ``Nat.powMod 0) (.hole 0)) (.hole 1)) (.hole 2)

def test (a b : Pattern) (yes : Bool) : Assumption :=
  ⟨.op ``Nat.beq [a,b],if yes then ``Bool.true else ``Bool.false,[]⟩

def entry (fuel idx : Pattern) : Case :=
  [test fuel fuel true,⟨.inc idx,``Nat.succ,[.hole 7]⟩]

def child : Case :=
  [⟨.call 6 [],``Nat.succ,[.hole 7]⟩,⟨.call 3 [],``PSigma.mk,[.hole 0,.hole 1]⟩]

def pairCall (go pair : Pattern) := Pattern.app (.app go (.hole 7)) pair

def body (go : Pattern) := Pattern.app (.app go (.hole 6)) (.hole 3)

structure Shape where
  fuel : Pattern
  idx : Pattern
  zero : Pattern
  parity : Pattern
  one : Pattern
  two : Pattern
  go : Pattern
  pair : Pattern
  product : Pattern
  resume : Pattern
  square : Pattern
  mul : Pattern
  half : Pattern

def Shape.base (s : Shape) := test (.hole 1) s.zero true
def Shape.step (s : Shape) := test (.hole 1) s.zero false
def Shape.odd (s : Shape) (yes : Bool) := test s.parity s.one yes

abbrev Equations (c : Context) (s : Shape) (p : Pattern) (as : Case) :=
  Derive.run c.env c.limit (s.base :: as) p = some (.op ``Nat.mod [s.one,.hole 2]) ∧
  Derive.run c.env c.limit (s.odd false :: s.step :: as) p = some (.jump (pairCall s.go s.pair)) ∧
  Derive.run c.env c.limit (s.odd true :: s.step :: as) p = some (.op ``Nat.mod [s.product,.hole 2])

def keep (i : Nat) : Pattern := if i == 2 then .hole 2 else .stuck

structure Laws (c : Context) (s : Shape) : Prop where
  rootEq : Equations c s root (entry s.fuel s.idx)
  childEq : Equations c s (body s.go) child
  fuel : Derive.run c.env c.limit [] s.fuel = some (.inc s.idx)
  idx : Derive.run c.env c.limit [] s.idx = some (.call 1 [])
  zero : Derive.run c.env c.limit [] s.zero = some (.num 0)
  one : Derive.run c.env c.limit [] s.one = some (.num 1)
  two : Derive.run c.env c.limit [] s.two = some (.num 2)
  parity : Derive.run c.env c.limit [] s.parity = some (.op ``Nat.mod [.hole 1,s.two])
  product : Derive.run c.env c.limit [] s.product = some (.op ``Nat.mul [s.resume,.hole 0])
  resume : Derive.run c.env c.limit [] s.resume = some (.jump (pairCall s.go s.pair))
  pair : Derive.run c.env c.limit [] s.pair = some (.ctor ``PSigma.mk [s.square,s.half])
  square : Derive.run c.env c.limit [] s.square = some (.op ``Nat.mod [s.mul,.hole 2])
  mul : Derive.run c.env c.limit [] s.mul = some (.op ``Nat.mul [.hole 0,.hole 0])
  half : Derive.run c.env c.limit [] s.half = some (.op ``Nat.div [.hole 1,s.two])
  fixed : s.go.replace keep = s.go
  closed : s.pair.bounded 0 ∧ s.square.bounded 0 ∧ s.half.bounded 0

def check (c : Context) : Option {s : Shape // Laws c s} := do
  let run := Derive.run c.env c.limit
  let some (.test ``Nat.beq [fuel,_]) := run [] root | none
  let some (.inc idx) := run [] fuel | none
  let start := entry fuel idx
  let some (.test ``Nat.beq [_,zero]) := run start root | none
  let step := test (.hole 1) zero false :: start
  let some (.test ``Nat.beq [parity,one]) := run step root | none
  let some (.op ``Nat.mod [_,two]) := run [] parity | none
  let some (.jump (.app (.app go _) pair)) := run (test parity one false :: step) root | none
  let some (.op ``Nat.mod [product,_]) := run (test parity one true :: step) root | none
  let some (.op ``Nat.mul [resume,_]) := run [] product | none
  let some (.ctor ``PSigma.mk [square,half]) := run [] pair | none
  let some (.op ``Nat.mod [mul,_]) := run [] square | none
  let s : Shape := ⟨fuel,idx,zero,parity,one,two,go,pair,product,resume,square,mul,half⟩
  if h : Equations c s root start ∧ Equations c s (body go) child ∧
      run [] fuel = some (.inc idx) ∧ run [] idx = some (.call 1 []) ∧
      run [] zero = some (.num 0) ∧ run [] one = some (.num 1) ∧ run [] two = some (.num 2) ∧
      run [] parity = some (.op ``Nat.mod [.hole 1,two]) ∧
      run [] product = some (.op ``Nat.mul [resume,.hole 0]) ∧
      run [] resume = some (.jump (pairCall go pair)) ∧ run [] pair = some (.ctor ``PSigma.mk [square,half]) ∧
      run [] square = some (.op ``Nat.mod [mul,.hole 2]) ∧ run [] mul = some (.op ``Nat.mul [.hole 0,.hole 0]) ∧
      run [] half = some (.op ``Nat.div [.hole 1,two]) ∧ go.replace keep = go ∧
      pair.bounded 0 ∧ square.bounded 0 ∧ half.bounded 0 then
    return ⟨s,by
      obtain ⟨h,i,a,b,z,o,t,p,q,r,d,u,v,w,f,l⟩ := h
      exact ⟨h,i,a,b,z,o,t,p,q,r,d,u,v,w,f,l⟩⟩
  else none

end Lean.Kernel.VM.Refinement.Power
