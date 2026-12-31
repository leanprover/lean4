module

meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Spec

/-! Test structural recursion that reads more than one step of the history. -/

namespace Lean.Kernel.VM.Core.HistoryChainTests
open Lean Elab Command Meta

def pairs : List Nat → Nat
  | x :: y :: xs => x + y + pairs xs
  | _ => 0

def everyThird : List Nat → Nat
  | a :: _ :: _ :: xs => a + everyThird xs
  | _ => 0

def mixed : List Nat → Nat
  | [] => 0
  | a :: xs =>
    if a == 0 then mixed xs else
      match xs with
      | _ :: _ :: _ :: ys => a + mixed ys
      | _ => 0

def groups (k : Nat) : Nat → List Nat → Nat
  | acc, x :: _ :: _ :: y :: xs => groups k (acc + k*x + y) xs
  | acc, _ => acc

def changes : List Nat → Nat → Nat → Nat
  | [], a, b => a + b
  | x :: xs, a, b =>
    if x == 0 then changes xs (a + 1) b else
      match xs with
      | y :: ys => changes ys (a + x) (b + y)
      | _ => b

def halves : Nat → Nat
  | 0 | 1 => 0
  | n+2 => halves n + 1

def fibonacci : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fibonacci n + fibonacci (n+1)

def strides : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | 1, _, step => step
  | n+2, acc, step => strides n (acc + step) (step+1)

def strideChoice : Nat → Bool → Nat
  | 0, _ => 0
  | n+1, mode =>
    if mode then strideChoice n false else
      match n with
      | 0 => 10
      | i+1 => 1 + strideChoice i true

noncomputable def explicitStrides (n a : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i h a =>
    match i, h with
    | 0, _ => a
    | 1, _ => 10
    | _+2, h => h.2.1 (a+2)) a

def escape : Bool → List Char → Option (List Char)
  | start, [] => if start then none else some []
  | _, c :: rest =>
    if c == 'a' then (escape false rest).map (c :: ·)
    else match rest with
      | 'u' :: a :: b :: more => (escape false more).map (a :: b :: ·)
      | _ => none

def early : Nat → Bool → Nat
  | 0, _ | 1, _ => 0
  | n+2, flag => if flag then early n flag else 7

def skipNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => if n > 100 then n else skipNat n

def skipList : List Nat → Nat
  | [] => 0
  | [x] => x
  | a :: _ :: xs => if a == 5 then 5 else skipList xs

def slow : Nat → Nat
  | 0 => 42
  | k+1 => slow k + 1

def skipResult : Nat → Nat
  | 0 => 42
  | 1 => slow 5000
  | n+2 => skipResult n

def skipListResult : List Nat → Nat
  | [] => 42
  | [x] => slow x
  | _ :: _ :: xs => skipListResult xs

noncomputable def splitHistory (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 42
    | 1, _ => slow 5000
    | _+2, h => let ⟨_,q⟩ := h; q.1

noncomputable def splitNested (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h =>
      PProd.rec (motive := fun _ => Nat) (fun _ q =>
        PProd.casesOn (motive := fun _ => Nat) q (fun a _ => a + 2)) h

opaque hiddenResult : Nat := 23

-- Peeling a tail checks only the requested pair, even if its predecessor is opaque.
noncomputable def splitTail (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => hiddenResult
    | _+2, h => PProd.casesOn (motive := fun _ => Nat) h.2 (fun a _ => a + 2)

noncomputable def splitSecondTail (xs : List Nat) : Nat :=
  List.brecOn (motive := fun _ => Nat) xs fun ys h =>
    match ys, h with
    | [], _ => 0
    | [_], _ | [_,_], _ => hiddenResult
    | _ :: _ :: _ :: _, h => PProd.rec (motive := fun _ => Nat) (fun a _ => a + 3) h.2.2

def skipBase : Nat → Nat
  | 0 => hiddenResult
  | 1 => 7
  | n+2 => skipBase (n+1) + 1

noncomputable def skipStep (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 5
    | _+1, _ => hiddenResult

-- Inspecting a pair need not force even its first field.
noncomputable def inspectOnly (xs : List Nat) : Nat :=
  List.brecOn (motive := fun _ => Nat) xs fun ys h =>
    match ys, h with
    | [], _ | [_], _ => hiddenResult
    | _ :: _ :: _, h => PProd.casesOn (motive := fun _ => Nat) h.2 (fun _ _ => 7)

noncomputable def splitList (xs : List Nat) : Nat :=
  List.brecOn (motive := fun _ => Nat) xs fun ys h =>
    match ys, h with
    | [], _ => 42
    | [x], _ => slow x
    | _ :: _ :: _, h => match h with | ⟨_,q⟩ => q.1

noncomputable def splitAcc (n a : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat → Nat) n (fun i h a =>
    match i, h with
    | 0, _ => a
    | 1, _ => slow 5000
    | _+2, h => let ⟨_,q⟩ := h; q.1 (a+2)) a

noncomputable def boxedPair (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 42
    | 1, _ => slow 5000
    | _+2, h =>
      let p := (h,h)
      p.1.2.1

noncomputable def boxedOption (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 42
    | 1, _ => slow 5000
    | _+2, h =>
      let p := some h
      p.elim 0 fun h => h.2.1

def earlier {α : Sort u} (p : PProd Nat (PProd Nat α)) : Nat := p.2.1
def current {α : Sort u} (p : PProd Nat α) : Nat := p.1

noncomputable def one (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | _+1, h => current h + 1

noncomputable def two (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => earlier h + 2

noncomputable def two' (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => h.2.1 + 2

noncomputable def skip2 (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => let t := h.2; t.1 + 2

def skipTwice : Nat → Nat
  | 0 => 10
  | 1 => slow 5000
  | n+2 => if n > 100 then n else skipTwice n + skipTwice n

noncomputable def twice (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => earlier h + current h

def tailH {α : Sort u} (p : PProd Nat α) : α := p.2
def keepH {α : Sort u} (x : α) : α := x
def addH {α : Sort u} (q : PProd Nat α) := q.1 + 2

noncomputable def idHistory (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => (id h).2.1 + 2

noncomputable def idTail (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => (id h.2).1 + 2

noncomputable def bindHistory (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => let p := keepH h; earlier p + 2

noncomputable def applyTail (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => addH (tailH h)

noncomputable def bindTail (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => let p := h.2; addH p

noncomputable def applyAnon (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => (fun p => addH p) h.2

noncomputable def branchHistory (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => (if true then h else h).2.1 + 2

noncomputable def branchTail (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | _+2, h => let q := if true then h.2 else h.2; q.1 + 2

noncomputable def branchHelper (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | k+2, h => addH (bif k == 0 then h.2 else h.2)

noncomputable def branchDeep (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | 2, _ => 2
    | k+3, h => (if _ : k = 0 then h else id h).2.2.1 + 3

opaque unknownGuard (k : Nat) : Bool

-- Even identical arms must not erase a stuck guard.
noncomputable def blockedHistory (n : Nat) : Nat :=
  Nat.brecOn (motive := fun _ => Nat) n fun i h =>
    match i, h with
    | 0, _ => 0
    | 1, _ => 1
    | k+2, h => (if unknownGuard k then h else h).2.1 + 2

set_option maxHeartbeats 0 in
-- A skipped step may itself use the history more than once.
-- Force only the requested results, even through helpers and local bindings.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,expected) in [
      (← `(skipNat 5000 = 4998), LBool.true),
      (← `(splitHistory 4 = 42), .true),
      (← `(splitHistory 2 = 41), .false),
      (← `(splitNested 8 = 8), .true),
      (← `(splitNested 7 = 8), .false),
      (← `(splitTail 8 = 8), .true),
      (← `(splitTail 2 = 4), .false),
      (← `(splitTail 3 = 25), .undef),
      (← `(splitSecondTail [1,2,3,4,5,6] = 6), .true),
      (← `(splitSecondTail [1,2,3] = 2), .false),
      (← `(splitSecondTail [1,2,3,4] = 26), .undef),
      (← `(skipBase 2 = 8), .true),
      (← `(skipBase 3 = 8), .false),
      (← `(skipBase 0 = 23), .undef),
      (← `(skipStep 0 = 5), .true),
      (← `(skipStep 1 = 23), .undef),
      (← `(inspectOnly [1,2] = 7), .true),
      (← `(inspectOnly [1,2,3] = 23), .false),
      (← `(inspectOnly [1] = 23), .undef),
      (← `(inspectOnly [] = 23), .undef),
      (← `(splitList [1,5000] = 42), .true),
      (← `(splitList [1,2,3,5000] = 43), .false),
      (← `(splitAcc 4 2 = 6), .true),
      (← `(boxedPair 4 = 42), .true),
      (← `(boxedPair 6 = 40), .false),
      (← `(boxedOption 4 = 42), .true),
      (← `(boxedOption 2 = 43), .false),
      (← `(skipList (5 :: List.replicate 5000 1) = 5), .true),
      (← `(skipResult 2 = 42), .true),
      (← `(skipResult 4 = 41), .false),
      (← `(skipListResult [1,5000] = 42), .true),
      (← `(idHistory 10 = 10), .true),
      (← `(idTail 10 = 10), .true),
      (← `(bindHistory 10 = 10), .true),
      (← `(applyTail 10 = 10), .true),
      (← `(bindTail 10 = 10), .true),
      (← `(applyAnon 10 = 10), .true),
      (← `(branchHistory 8 = 8), .true),
      (← `(branchTail 8 = 8), .true),
      (← `(branchHelper 8 = 7), .false),
      (← `(branchDeep 9 = 9), .true),
      (← `(blockedHistory 8 = 8), .undef),
      (← `(one 10 = 10), .true),
      (← `(two 10 = 10), .true),
      (← `(two' 10 = 10), .true),
      (← `(skip2 10 = 10), .true),
      (← `(skipTwice 5000 = 4998), .true),
      (← `(skipTwice 2 = 20), .true),
      (← `(twice 5 = 5), .true),
      (← `(skipListResult [2,3,1,5000] = 43), .false)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless evaluate env e 500 == expected do
      throwError "forced an unused predecessor in {e}"
    unless Kernel.VM.Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong specification result for {e}"

-- Without sharing, this requires millions of recursive calls.
run_cmd liftTermElabM do
  let prop ← Term.elabTermEnsuringType (← `(twice 35 = 9227465)) (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars (← mkDecide (← instantiateMVars prop))
  unless evaluate (← getEnv).toKernelEnv e 10000 == .true do
    throwError "recursive result not shared in {e}"

set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (prop,answer) in [
      (← `(escape true [] = none), LBool.true),
      (← `(escape true ['a'] = some ['a']), .true),
      (← `(escape true ['a', '#', 'u', '1', '2'] = some ['a', '1', '2']), .true),
      (← `(escape true ['a', '#', 'u', '1'] = some ['a', '1']), .false),
      (← `(halves 0 = 0), LBool.true),
      (← `(halves 1 = 1), .false),
      (← `(halves 9 = 4), .true),
      (← `(fibonacci 7 = 13), .true),
      (← `(fibonacci 6 = 13), .false),
      (← `(strides 0 3 2 = 3), .true),
      (← `(strides 1 3 2 = 3), .false),
      (← `(strides 8 3 2 = 17), .true),
      (← `(strides 9 3 2 = 17), .false),
      (← `(strideChoice 6 true = 2), .true),
      (← `(explicitStrides 6 3 = 9), .true),
      (← `(explicitStrides 7 3 = 9), .false),
      (← `(early 60 false = 7), .true),
      (← `(early 8 true = 0), .true),
      (← `(pairs [] = 0), .true),
      (← `(groups 2 3 [] = 3), .true),
      (← `(groups 2 3 [1,2,3] = 4), .false),
      (← `(groups 2 3 [1,2,3,4,5,6,7,8] = 27), .true),
      (← `(groups 2 3 (List.range 10) = 21), .true),
      (← `(changes [0,2,3,4,5] 6 7 = 28), .true),
      (← `(changes [0,2,3,4] 6 7 = 11), .false),
      (← `(pairs [8] = 8), .false),
      (← `(pairs [1,2,3,4,5] = 10), .true),
      (← `(pairs ([0,1,2,3,4].map Nat.succ) = 10), .true),
      (← `(everyThird [1,2] = 1), .false),
      (← `(everyThird [1,2,3,4,5,6,7] = 5), .true),
      (← `(mixed [0,2,3,4,5,0,1,2,3,4] = 3), .true)] do
    let expr ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars expr))
    unless Kernel.VM.Spec.evalBool (.kernel env) e 10000 == answer do
      throwError "wrong specification result for {e}"
    let actual := evaluate env e
    unless actual == answer do logError m!"unexpected result {actual} for {e}, expected {answer}"

end Lean.Kernel.VM.Core.HistoryChainTests
