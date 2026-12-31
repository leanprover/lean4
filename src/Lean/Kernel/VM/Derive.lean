/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Symbolic

/-!
Check the entry and recursive equations of loops against their symbolic reductions.
-/

namespace Lean.Kernel.VM.Derive

local instance : DecidableEq Literal := by
  intro a b
  cases a <;> cases b <;> simp <;> infer_instance

inductive Loop where
  | append
  | map
  | foldr
  | foldl
  | length
  | filterMap
  | take
  | drop
  | all
  | any
  | filter
  | flatten
  deriving Inhabited, DecidableEq

namespace Loop

-- Inputs 0 and 1 are the element types, 2 the operation and 3 the
-- initial accumulator or second list. Holes 4, 5 and 6 are xs, head and tail.
def start : Loop → Pattern
  | .append => .app (.app (.app (.const ``List.append 1) (.hole 0)) (.hole 4)) (.hole 3)
  | .map => .app (.app (.app (.app (.const ``List.map 2) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4)
  | .filterMap => .app (.app (.app (.app (.const ``List.filterMap 2)
      (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4)
  | .take => .app (.app (.app (.const ``List.take 1) (.hole 0)) (.hole 2)) (.hole 4)
  | .drop => .app (.app (.app (.const ``List.drop 1) (.hole 0)) (.hole 2)) (.hole 4)
  | .all => .app (.app (.app (.const ``List.all 1) (.hole 0)) (.hole 4)) (.hole 2)
  | .any => .app (.app (.app (.const ``List.any 1) (.hole 0)) (.hole 4)) (.hole 2)
  | .filter => .app (.app (.app (.const ``List.filter 1) (.hole 0)) (.hole 2)) (.hole 4)
  | .flatten => .app (.app (.const ``List.flatten 1) (.hole 2)) (.hole 4)
  | .length => .app (.app (.const ``List.length 1) (.hole 0)) (.hole 4)
  | .foldl => .app (.app (.app (.app (.app (.const ``List.foldl 2)
      (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)
  | .foldr => .app (.app (.app (.app (.app (.const ``List.foldr 2)
      (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)) (.hole 4)

def slice : Loop → Bool
  | .take | .drop => true
  | _ => false

def zeroCase : Case := [⟨.call 2 [], ``Nat.zero, []⟩, ⟨.num 0, ``Nat.zero, []⟩]
def succCase : Case := [⟨.call 2 [], ``Nat.succ, [.hole 7]⟩, ⟨.successor, ``Nat.succ, [.hole 7]⟩]
def nilInput : Assumption := ⟨.call 4 [], ``List.nil, []⟩
def nilCase (op : Loop) : Case := if op.slice then nilInput :: succCase else [nilInput]
def consInput : Assumption := ⟨.call 4 [], ``List.cons, [.hole 5, .hole 6]⟩

def predicate : Loop → Bool
  | .all | .any | .filter => true
  | _ => false

def predCase (b : Bool) : Case :=
  [consInput, ⟨.call 2 [.hole 5], if b then ``Bool.true else ``Bool.false, []⟩]

def consCase : Loop → Case
  | .all | .filter => predCase true
  | .any => predCase false
  | .filterMap => [consInput, ⟨.call 2 [.hole 5], ``Option.some, [.hole 7]⟩]
  | .take | .drop => consInput :: succCase
  | _ => [consInput]

def skipCase : Case := [consInput, ⟨.call 2 [.hole 5], ``Option.none, []⟩]

def otherCase (op : Loop) := predCase (decide (op = .any))

def other (op : Loop) (t : Pattern) : Head :=
  match op with
  | .all => .ctor ``Bool.false []
  | .any => .ctor ``Bool.true []
  | _ => .jump t

def nil : Loop → Head
  | .all => .ctor ``Bool.true []
  | .any => .ctor ``Bool.false []
  | .filter | .flatten => .ctor ``List.nil []
  | .length => .num 0
  | .append | .foldr | .foldl => .call 3 []
  | .map | .filterMap | .take | .drop => .ctor ``List.nil []

def zero : Loop → Head
  | .drop => .call 4 []
  | _ => .ctor ``List.nil []

def cons (tail : Pattern) : Loop → Head
  | .all | .any => .jump tail
  | .flatten => .apply ``List.append 1 [.hole 2, .hole 5, tail]
  | .append | .take | .filter => .ctor ``List.cons [.hole 5, tail]
  | .map => .ctor ``List.cons [.app (.hole 2) (.hole 5), tail]
  | .foldr => .call 2 [.hole 5, tail]
  | .foldl | .drop => .jump tail
  | .length => .inc tail
  | .filterMap => .ctor ``List.cons [.hole 7, tail]

def tail? (op : Loop) : Head → Option Pattern
  | .ctor _ [_, t] | .call _ [_, t] | .inc t | .apply _ _ [_,_,t] => some t
  | .jump (.app f x) => some (.app f (if op = .foldl then .hole 3 else x))
  | _ => none

def update : Loop → Nat → Pattern
  | .foldl, 3 => .app (.app (.hole 2) (.hole 3)) (.hole 5)
  | .take, 2 | .drop, 2 => .hole 7
  | _, 4 => .hole 6
  | _, i => .hole i

def literalCons : Pattern :=
  .app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 1)) (.hole 2)

def literalFields : Head := .ctor ``List.cons [.hole 1, .hole 2]

-- Simultaneously check the first step and the induction invariant. Renaming
-- the recursive template back must recover the entire unevaluated tail.
def check (env : Decls) (limit : Nat) (op : Loop) : Option Pattern := do
  let step ← run env limit op.consCase op.start
  let t ← op.tail? step
  let body := t.replace (fun i => .hole (if i == 6 then 4 else if i == 7 then 2 else if i < 5 then i else 0))
  guard (body.bounded 0)
  let tail := body.replace op.update
  guard (decide (step = op.cons tail))
  guard (decide (run env limit op.nilCase op.start = some op.nil))
  guard (decide (run env limit op.nilCase body = some op.nil))
  guard (decide (run env limit op.consCase body = some (op.cons tail)))
  guard (decide (op = .filterMap → run env limit skipCase op.start = some (.jump tail)))
  guard (decide (op = .filterMap → run env limit skipCase body = some (.jump tail)))
  guard (decide (op.predicate → run env limit op.otherCase op.start = some (op.other tail)))
  guard (decide (op.predicate → run env limit op.otherCase body = some (op.other tail)))
  guard (decide (op.slice → run env limit zeroCase op.start = some op.zero))
  guard (decide (op.slice → run env limit zeroCase body = some op.zero))
  guard (decide (run env limit [] literalCons = some literalFields))
  return body

def find? : Name → Nat → Option Loop
  | ``List.append, 1 => some .append
  | ``List.map, 2 => some .map
  | ``List.foldr, 2 => some .foldr
  | ``List.foldl, 2 => some .foldl
  | ``List.length, 1 => some .length
  | ``List.filterMap, 2 => some .filterMap
  | ``List.take, 1 => some .take
  | ``List.drop, 1 => some .drop
  | ``List.all, 1 => some .all
  | ``List.any, 1 => some .any
  | ``List.filter, 1 => some .filter
  | ``List.flatten, 1 => some .flatten
  | _, _ => none

def detect? (env : Decls) (limit : Nat) (name : Name) (arity : Nat) : Option Loop := do
  let op ← find? name arity
  guard (op.check env limit).isSome
  return op

end Loop

namespace Equal

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.beq 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 3)

def leftNil : Assumption := ⟨.call 2 [], ``List.nil, []⟩
def rightNil : Assumption := ⟨.call 3 [], ``List.nil, []⟩
def leftCons : Assumption := ⟨.call 2 [], ``List.cons, [.hole 4,.hole 6]⟩
def rightCons : Assumption := ⟨.call 3 [], ``List.cons, [.hole 5,.hole 7]⟩

def both (b : Bool) : Case :=
  [leftCons, rightCons, ⟨.apply ``BEq.beq 1 [.hole 0,.hole 1,.hole 4,.hole 5],
    if b then ``Bool.true else ``Bool.false, []⟩]

def step (env : Decls) (limit : Nat) (p tail : Pattern) : Bool :=
  decide (run env limit [leftNil,rightNil] p = some (.ctor ``Bool.true [])) &&
  decide (run env limit [leftNil,rightCons] p = some (.ctor ``Bool.false [])) &&
  decide (run env limit [leftCons,rightNil] p = some (.ctor ``Bool.false [])) &&
  decide (run env limit (both false) p = some (.ctor ``Bool.false [])) &&
  decide (run env limit (both true) p = some (.jump tail))

def rename : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 6 => .hole 2
  | 7 => .hole 3
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 6
  | 3 => .hole 7
  | _ => .stuck

def check (env : Decls) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.beq && arity == 1 &&
  match run env limit (both true) start with
  | some (.jump t) =>
    let body := t.replace rename
    let tail := body.replace update
    step env limit start tail && step env limit body tail &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields)
  | _ => false

end Equal

namespace DecideList

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.decidableBAll 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4)

def boolName (b : Bool) := if b then ``Bool.true else ``Bool.false

def test (b : Bool) : Case :=
  [Loop.consInput, ⟨.jump (.proj ``Decidable 0 (.app (.hole 2) (.hole 5))),boolName b,[]⟩]

def again (tail : Pattern) (b : Bool) : Case :=
  ⟨.jump tail, ``Decidable.intro, [.const (boolName b) 0,.hole 7]⟩ :: test true

def result (b : Bool) : Option Head → Bool
  | some (.ctor ``Decidable.intro [v,pf]) => decide (v = .const (boolName b) 0) && pf.bounded 0
  | _ => false

def step (env : Decls) (limit : Nat) (p t : Pattern) : Bool :=
  let eval := run env limit
  result true (eval [Loop.nilInput] p) && result false (eval (test false) p) &&
  result true (eval (again t true) p) && result false (eval (again t false) p)

def rename : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 6 => .hole 4
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 1 => .hole 1
  | 2 => .hole 2
  | 4 => .hole 6
  | _ => .stuck

def check (env : Decls) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.decidableBAll && arity == 1 &&
  match run env limit (test true) start with
  | some (.test _ [t]) =>
    let body := t.replace rename
    let tail := body.replace update
    step env limit start tail && step env limit body tail &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields)
  | _ => false

end DecideList

namespace Elem
def start := Pattern.app (.app (.app (.app (.const ``List.elem 1) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4)
def test (b : Bool) : Case :=
  [Loop.consInput, ⟨.apply ``BEq.beq 1 [.hole 0,.hole 1,.hole 2,.hole 5],
    if b then ``Bool.true else ``Bool.false, []⟩]
def step (env : Decls) (limit : Nat) (p t : Pattern) : Bool :=
  decide (run env limit [Loop.nilInput] p = some (.ctor ``Bool.false [])) &&
  decide (run env limit (test true) p = some (.ctor ``Bool.true [])) &&
  decide (run env limit (test false) p = some (.jump t))

def check (env : Decls) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.elem && arity == 1 &&
  match run env limit (test false) start with
  | some (.jump t) =>
    let body := t.replace DecideList.rename
    let tail := body.replace DecideList.update
    step env limit start tail && step env limit body tail &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields)
  | _ => false

end Elem

end Lean.Kernel.VM.Derive
