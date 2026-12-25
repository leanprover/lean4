/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.Nbe.Spec
import all Lean.Kernel.Nbe.Symbolic

/-!
Check the entry and recursive equations of loops against their symbolic reductions.
-/

namespace Lean.Kernel.Nbe.Derive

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
def check (env : Environment) (limit : Nat) (op : Loop) : Option Pattern := do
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

def detect? (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Option Loop := do
  let op ← find? name arity
  guard (op.check env limit).isSome
  return op

end Loop

namespace Lookup

def start : Pattern :=
  .app (.app (.app (.const ``List.get?Internal 1) (.hole 0)) (.hole 4)) (.hole 2)

def rename (i : Nat) : Pattern := .hole (if i == 6 then 4 else if i == 7 then 2 else 0)

def equations (env : Environment) (limit : Nat) (body p : Pattern) : Bool :=
  decide (run env limit [Loop.nilInput] p = some (.ctor ``Option.none [])) &&
  decide (run env limit (Loop.consInput :: Loop.zeroCase) p = some (.ctor ``Option.some [.hole 5])) &&
  decide (run env limit (Loop.consInput :: Loop.succCase) p = some (.jump (body.replace Loop.drop.update)))

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  if name != ``List.get?Internal || arity != 1 then false else
  match run env limit (Loop.consInput :: Loop.succCase) start with
  | some (.jump t) =>
    let body := t.replace rename
    equations env limit body start && equations env limit body body &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields)
  | _ => false

end Lookup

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

def step (env : Environment) (limit : Nat) (p tail : Pattern) : Bool :=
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

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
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

def step (env : Environment) (limit : Nat) (p t : Pattern) : Bool :=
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

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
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
def step (env : Environment) (limit : Nat) (p t : Pattern) : Bool :=
  decide (run env limit [Loop.nilInput] p = some (.ctor ``Bool.false [])) &&
  decide (run env limit (test true) p = some (.ctor ``Bool.true [])) &&
  decide (run env limit (test false) p = some (.jump t))

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.elem && arity == 1 &&
  match run env limit (test false) start with
  | some (.jump t) =>
    let body := t.replace DecideList.rename
    let tail := body.replace DecideList.update
    step env limit start tail && step env limit body tail &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields)
  | _ => false

end Elem

namespace NatSum

def zero : Expr := mkApp2 (mkConst ``Zero.ofOfNat0 [.zero]) (mkConst ``Nat)
  (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 0))

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.sum 1) (.hole 0)) (.const ``instAddNat 0))
    (quoteTerm (Spec.term zero))) (.hole 4)

def rename : Nat → Pattern
  | 0 => .hole 0
  | 6 => .hole 4
  | _ => .stuck

def update : Nat → Pattern
  | 0 => .hole 0
  | 4 => .hole 6
  | _ => .stuck

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.sum && arity == 1 &&
  match run env limit [Loop.consInput] start with
  | some (.op ``Nat.add [.hole 5,t]) =>
    let body := t.replace rename
    let tail := body.replace update
    decide (t = tail) &&
    decide (run env limit [Loop.nilInput] start = some (.num 0)) &&
    decide (run env limit [Loop.nilInput] body = some (.num 0)) &&
    decide (run env limit [Loop.consInput] body = some (.op ``Nat.add [.hole 5,tail])) &&
    Loop.detect? env limit ``List.map 2 == some .map
  | _ => false

end NatSum

-- Check all branches of a merge on numeric keys, including the reconstructed
-- list on the side that did not advance and the zero-fuel fallback.
namespace Merge

def entry (name : Name) : Pattern := .app (.app (.app (.const name 0) (.hole 2)) (.hole 0)) (.hole 1)
def cont (f : Pattern) : Pattern := .app (.app f (.hole 0)) (.hole 1)
def rename : Nat → Pattern
  | 7 => .hole 2
  | _ => .stuck
def advance : Nat → Pattern
  | 2 => .hole 7
  | _ => .stuck

def zero : Case := Loop.zeroCase
def left : Assumption := ⟨.call 0 [], ``List.cons, [.hole 3, .hole 5]⟩
def right : Assumption := ⟨.call 1 [], ``List.cons, [.hole 4, .hole 6]⟩
def noLeft : Case := Loop.succCase ++ [⟨.call 0 [], ``List.nil, []⟩]
def noRight : Case := Loop.succCase ++ [left, ⟨.call 1 [], ``List.nil, []⟩]
def both : Case := Loop.succCase ++ [left, right]
def cmp (a b : Pattern) (v : Bool) : Case :=
  ⟨.op ``Nat.ble [a,b], if v then ``Bool.true else ``Bool.false, []⟩ :: both

def key (pairs : Bool) (i : Nat) : Head :=
  if pairs then .jump (.proj ``Prod 0 (.hole i)) else .call i []

def checkZero : Option Head → Bool
  | some (.apply ``List.append 1 [ty,.hole 0,.hole 1]) => ty.bounded 0
  | _ => false

def cons (ty : Pattern) (h t : Nat) : Pattern :=
  .app (.app (.app (.const ``List.cons 1) ty) (.hole h)) (.hole t)

def checkLeft (f : Pattern) : Option Head → Bool
  | some (.ctor ``List.cons [.hole 3,.app (.app g (.hole 5)) (.app (.app (.app (.const ``List.cons 1)
      ty) (.hole 4)) (.hole 6))]) => decide (g = f.replace advance) && ty.bounded 0
  | _ => false

def checkRight (f : Pattern) : Option Head → Bool
  | some (.ctor ``List.cons [.hole 4,.app (.app g (.app (.app (.app (.const ``List.cons 1)
      ty) (.hole 3)) (.hole 5))) (.hole 6)]) => decide (g = f.replace advance) && ty.bounded 0
  | _ => false

def step (env : Environment) (limit : Nat) (pairs : Bool) (p f : Pattern) : Bool := Id.run do
  let eval := run env limit
  let some (.test ``Nat.ble [a,b]) := eval both p | return false
  return checkZero (eval zero p) &&
    decide (eval noLeft p = some (.call 1 [])) &&
    decide (eval noRight p = some (.ctor ``List.cons [.hole 3,.hole 5])) &&
    decide (eval [] a = some (key pairs 3)) &&
    decide (eval [] b = some (key pairs 4)) &&
    checkLeft f (eval (cmp a b true) p) && checkRight f (eval (cmp a b false) p)

def check (env : Environment) (limit : Nat) (name : Name) : Option Bool := do
  let eval := run env limit
  let p := entry name
  let .test ``Nat.ble [a,b] ← eval both p | none
  let .ctor _ [_,.app (.app g _) _] ← eval (cmp a b true) p | none
  let f := g.replace rename
  let pairs := decide (eval [] a = some (key true 3))
  guard (f.bounded 0)
  guard (step env limit pairs p f)
  guard (step env limit pairs (cont f) f)
  guard (decide (eval [] Loop.literalCons = some Loop.literalFields))
  return pairs

def detect? (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Option Bool := do
  guard (arity == 0)
  let some (.defnInfo d) := env.find? name | none
  let .lam _ _ (.lam _ _ (.lam _ _ body _) _) _ := d.value | none
  guard (body.isAppOf ``Nat.brecOn || body.isAppOf ``Nat.rec)
  check env limit name

end Merge

-- Recover the exact depth-limited split and the merge it calls. Test the
-- initial and residual terms independently, including both base cases.
namespace SortLoop

def entry (name : Name) : Pattern := .app (.app (.const name 0) (.hole 2)) (.hole 4)
def cont (f : Pattern) : Pattern := .app f (.hole 4)

def count (ty : Pattern) : Pattern :=
  .app (.app (.const ``List.length 1) ty) (.hole 4)

def cmp (ty b : Pattern) (v : Bool) : Case :=
  ⟨.op ``Nat.ble [count ty,b], if v then ``Bool.true else ``Bool.false, []⟩ :: Loop.succCase

def part (name : Name) (ty half : Pattern) : Pattern :=
  .app (.app (.app (.const name 1) ty) half) (.hole 4)

def branch (merge : Name) (f ty half : Pattern) : Head :=
  let g := f.replace Merge.advance
  .apply merge 0 [count ty, .app g (part ``List.take ty half), .app g (part ``List.drop ty half)]

structure Plan where
  ty : Pattern
  one : Pattern
  half : Pattern
  two : Pattern
  merge : Name
  body : Pattern

def step (env : Environment) (limit : Nat) (s : Plan) (q : Pattern) : Bool :=
  decide (run env limit Loop.zeroCase q = some (.call 4 [])) &&
  decide (run env limit (cmp s.ty s.one true) q = some (.call 4 [])) &&
  decide (run env limit (cmp s.ty s.one false) q = some (branch s.merge s.body s.ty s.half))

def valid (env : Environment) (limit : Nat) (name : Name) (s : Plan) : Bool :=
  s.ty.bounded 0 && s.body.bounded 0 && s.half.bounded 0 &&
  decide (run env limit [] s.one = some (.num 1)) &&
  decide (run env limit [] s.half = some (.op ``Nat.div [count s.ty, s.two])) &&
  decide (run env limit [] s.two = some (.num 2)) &&
  step env limit s (entry name) && step env limit s (cont s.body) &&
  decide (Loop.detect? env limit ``List.length 1 = some .length) &&
  decide (Loop.detect? env limit ``List.take 1 = some .take) &&
  decide (Loop.detect? env limit ``List.drop 1 = some .drop)

def discover? (env : Environment) (limit : Nat) (name : Name) : Option Plan := do
  let eval := run env limit
  let p := entry name
  let .test ``Nat.ble [.app (.app (.const ``List.length 1) ty) (.hole 4), b] ← eval Loop.succCase p | none
  let .apply m 0 [_, .app g (.app (.app _ half) _), _] ← eval (cmp ty b false) p | none
  let .op ``Nat.div [_,two] ← eval [] half | none
  return ⟨ty,b,half,two,m,g.replace Merge.rename⟩

def detect? (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Option Bool := do
  guard (arity == 0)
  let some (.defnInfo d) := env.find? name | none
  let .lam _ _ (.lam _ _ body _) _ := d.value | none
  guard (body.isAppOf ``Nat.brecOn || body.isAppOf ``Nat.rec)
  let s ← discover? env limit name
  guard (valid env limit name s)
  Merge.detect? env limit s.merge 0

end SortLoop

-- The compiler may only replace a method if its instance wrapper and base
-- instance actually reduce to an operation on the two original arguments.
structure Method where
  wrapper : Name
  base : Name

def Method.candidate : Name → Option Method
  | ``HAdd.hAdd => some ⟨``instHAdd, ``instAddNat⟩
  | ``HMul.hMul => some ⟨``instHMul, ``instMulNat⟩
  | ``HSub.hSub => some ⟨``instHSub, ``instSubNat⟩
  | ``HDiv.hDiv => some ⟨``instHDiv, ``Nat.instDiv⟩
  | ``HMod.hMod => some ⟨``instHMod, ``Nat.instMod⟩
  | _ => none

def Method.test (m : Method) (name : Name) : Pattern :=
  let inst := Pattern.app (.app (.const m.wrapper 1) (.hole 3)) (.const m.base 0)
  .app (.app (.app (.app (.app (.app (.const name 3) (.hole 0)) (.hole 1))
    (.hole 2)) inst) (.hole 4)) (.hole 5)

-- Binary search on numeric keys. Validate both continuations syntactically.
-- No ordering invariant on the input tree is needed.
structure Search where
  empty : Name
  node : Name

namespace Search

def start (name : Name) : Pattern := .app (.app (.const name 0) (.hole 0)) (.hole 1)

def fields : List Pattern := [.hole 2, .hole 3, .hole 6, .hole 7]

def literal (s : Search) : Pattern := fields.foldl .app (.const s.node 0)

def leaf (s : Search) : Case := [⟨.call 1 [], s.empty, []⟩]

def hit (s : Search) : Case :=
  [⟨.call 1 [], s.node, fields⟩, ⟨.op ``Nat.beq [.hole 0, .hole 2], ``Bool.true, []⟩]

def miss (s : Search) (left : Bool) : Case :=
  [⟨.call 1 [], s.node, fields⟩, ⟨.op ``Nat.beq [.hole 0, .hole 2], ``Bool.false, []⟩,
    ⟨.op ``Nat.ble [.hole 0, .hole 2], if left then ``Bool.true else ``Bool.false, []⟩]

def descend (left : Bool) (i : Nat) : Pattern :=
  if i == 0 then .hole 0 else .hole (if left then 6 else 7)

def step (env : Environment) (limit : Nat) (s : Search) (body q : Pattern) : Bool :=
  let eval := fun c => run env limit c q
  decide (eval s.leaf = some (.ctor ``Option.none [])) &&
  decide (eval s.hit = some (.ctor ``Option.some [.hole 3])) &&
  decide (eval (s.miss true) = some (.jump (body.replace (descend true)))) &&
  decide (eval (s.miss false) = some (.jump (body.replace (descend false))))

def check (env : Environment) (limit : Nat) (name : Name) (s : Search) : Option Pattern := do
  let .jump p ← run env limit (s.miss true) (start name) | none
  let body := p.replace (fun i => if i == 0 then .hole 0 else .hole 1)
  guard (body.bounded 0)
  guard (step env limit s body (start name))
  guard (step env limit s body body)
  guard (decide (run env limit [] s.literal = some (.ctor s.node fields)))
  return body

def detect? (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Option Search := do
  guard (arity == 0)
  let some (.defnInfo d) := env.find? name | none
  let .lam _ (.const ``Nat []) (.lam _ (.const ty []) (.app (.app _ (.bvar 0)) _) _) _ :=
    d.value | none
  let some (.inductInfo info) := env.find? ty | none
  let [empty,node] := info.ctors | none
  let s : Search := ⟨empty,node⟩
  guard (s.check env limit name).isSome
  return s

end Search

end Lean.Kernel.Nbe.Derive

namespace Lean.Kernel.Nbe.Derive.ListRec

def start : Pattern :=
  .app (.app (.app (.app (.const ``List.brecOn.go 2) (.hole 0)) (.hole 1)) (.hole 4)) (.hole 2)

def nil : Pattern := .app (.const ``List.nil 1) (.hole 0)
def cons : Pattern := .app (.app (.app (.const ``List.cons 1) (.hole 0)) (.hole 5)) (.hole 6)

def pair (xs ih : Pattern) : Head := .ctor ``PProd.mk [.app (.app (.hole 2) xs) ih, ih]

-- The first field applies the minor premise to a reconstructed list and the
-- table of earlier results. The second field is that exact table, even when
-- the minor premise does not use it.
def step (env : Environment) (limit : Nat) (p tail : Pattern) : Bool :=
  decide (run env limit [Loop.nilInput] p = some (pair nil (.const ``PUnit.unit 1))) &&
  decide (run env limit [Loop.consInput] p = some (pair cons tail))

def check (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Bool :=
  name == ``List.brecOn.go && arity == 2 &&
  match run env limit [Loop.consInput] start, env.find? ``PProd.mk with
  | some (.ctor _ [_,t]), some (.ctorInfo info) =>
    let body := t.replace DecideList.rename
    let tail := body.replace DecideList.update
    info.induct == ``PProd && body.bounded 0 &&
      decide (run env limit [] Loop.literalCons = some Loop.literalFields) &&
      decide (run env limit [] nil = some (.ctor ``List.nil [])) &&
      step env limit start tail && step env limit body tail
  | _, _ => false

end Lean.Kernel.Nbe.Derive.ListRec
namespace Lean.Kernel.Nbe.Derive

-- Binary course-of-values recursion. Both the reconstructed node and the
-- table of child results are observable by the minor premise.
structure TreeRec where
  node : Name
  tip : Name

namespace TreeRec

def start (name : Name) : Pattern :=
  .app (.app (.app (.app (.app (.const name 3) (.hole 0)) (.hole 1)) (.hole 2)) (.hole 4)) (.hole 3)

def fields : List Pattern := [.hole 5, .hole 6, .hole 7, .hole 8, .hole 9]

def empty (s : TreeRec) : Case := [⟨.call 4 [], s.tip, []⟩]
def branch (s : TreeRec) : Case := [⟨.call 4 [], s.node, fields⟩]

def literal (n : Name) : Pattern := .app (.app (.const n 2) (.hole 0)) (.hole 1)
def inner (s : TreeRec) : Pattern := fields.foldl .app (literal s.node)

def pair (x ih : Pattern) : Head := .ctor ``PProd.mk [.app (.app (.hole 3) x) ih, ih]

def use (child i : Nat) : Pattern :=
  if i < 4 then .hole i else if child = 4 ∨ i = 4 then .hole child else .stuck

def step (env : Environment) (limit : Nat) (s : TreeRec) (q ih : Pattern) : Bool :=
  decide (run env limit s.empty q = some (pair (literal s.tip) (.const ``PUnit.unit 1))) &&
  decide (run env limit s.branch q = some (pair s.inner ih))

def check (env : Environment) (limit : Nat) (name : Name) (s : TreeRec) : Bool :=
  let q := start name
  let eval := run env limit []
  match run env limit s.branch q with
  | some (.ctor _ [_,ih]) =>
    match eval ih with
    | some (.ctor _ [l,_]) =>
      let p := l.replace (use 4)
      p.bounded 0 && ih.bounded 0 &&
        decide (eval ih = some (.ctor ``PProd.mk [p.replace (use 8),p.replace (use 9)])) &&
        decide (eval (literal s.tip) = some (.ctor s.tip [])) &&
        decide (eval s.inner = some (.ctor s.node fields)) &&
        step env limit s q ih && step env limit s p ih
    | _ => false
  | _ => false

def detect? (env : Environment) (limit : Nat) (name : Name) (arity : Nat) : Option TreeRec := do
  let .str (.str ty "brecOn") "go" := name | none
  guard (arity == 3)
  let some (.inductInfo info) := env.find? ty | none
  let [node,tip] := info.ctors | none
  let s : TreeRec := ⟨node,tip⟩
  guard (check env limit name s)
  return s

end TreeRec
end Lean.Kernel.Nbe.Derive
