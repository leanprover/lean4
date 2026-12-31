module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Join
meta import all Lean.Kernel.VM.Refinement.Nat

/-! Joining tree layouts and eliminating recursive histories by projections and case analysis. -/

namespace Lean.Kernel.VM.Core.TreeTests
open Lean Meta Elab Command

def use {α : Type} (f : α → Nat) (x : α) := f x

inductive Tree (α : Type) where
  | node (payload : α) (left right : Tree α)
  | tip

run_cmd do
  let fields := Refinement.FieldTypes.cons .nat .nil
  let tree := Refinement.ScalarType.tree ``Tree.node ``Tree.tip fields
  let tip := Refinement.ScalarType.record ``Tree.tip 1 .nil
  let fork (l r : Refinement.ScalarType) := Refinement.ScalarType.record ``Tree.node 0
    (.cons .nat (.cons l (.cons r .nil)))
  let a := fork tree (fork tip tip)
  let b := fork (fork tip tip) tree
  for (x,y) in [(a,b),(b,a)] do
    unless (Widen.common x y).map (·.val) == some (fork tree tree) do
      throwError "failed to join tree branches"
  let family := Refinement.ScalarType.family [(``Tree.node,[some 0,none,none]),(``Tree.tip,[])] fields
  for layout in [tree,family] do
    let choice := Refinement.ScalarType.choice tip (fork layout tip)
    for (x,y) in [(choice,layout),(layout,choice)] do
      unless (Widen.common x y).map (·.val) == some layout do
        throwError "failed to join recursive and unfolded layouts"
    let broken := Refinement.ScalarType.choice tip (fork layout .bool)
    unless (Widen.common broken layout).isNone && (Widen.common layout broken).isNone do
      throwError "accepted an incompatible recursive field"

def root : Tree Nat → Nat
  | .tip => 0
  | .node n _ _ => n

def pick (b : Bool) : Tree Nat :=
  if b then .tip else .node 1 (.node 2 .tip .tip) .tip

def child : Tree Nat → Tree Nat
  | .tip => .tip
  | .node _ l _ => l

def total : Tree Nat → Nat
  | .tip => 0
  | .node n l r => n + total l + total r

def walk : Tree Nat → Nat
  | .tip => 4
  | .node n l r => if n == 0 then walk l else walk r + n

def sumFrom : Tree Nat → Nat → Nat
  | .tip, a => a
  | .node n l r, a => sumFrom l (sumFrom r (n+a))

def follow : Tree Nat → Bool → Nat → Nat
  | .tip, _, a => a
  | .node n l r, b, a => if b then follow l false (a+n) else follow r true (a+n)

def find? : Tree Nat → Nat → Option Nat
  | .tip, _ => none
  | .node n l r, k => if k == n then some n else if k < n then find? l k else find? r k

def insert : Tree Nat → Nat → Tree Nat
  | .tip, k => .node k .tip .tip
  | .node n l r, k => if k < n then .node n (insert l k) r else .node n l (insert r k)

def first? : (t : Tree Nat) → t = t → Option Nat
  | .tip, _ => none
  | .node n l _, _ => if n == 0 then first? l rfl else some n

def exampleTree : Tree Nat := .node 7 (.node 5 .tip .tip) (.node 8 .tip .tip)

def combine (x : Tree Nat) := total x + walk x

def belowSum {α β : Sort _} (h : PProd (PProd Nat α) (PProd Nat β)) :=
  h.1.1 + 2 * h.2.1

noncomputable def totalViaHelper (t : Tree Nat) : Nat :=
  Tree.brecOn (motive := fun _ => Nat) t fun u h =>
    match u with
    | .tip => 0
    | .node n _ _ => n + belowSum h

noncomputable def totalViaCast (t : Tree Nat) : Nat :=
  Tree.brecOn (motive := fun _ => Nat) t fun u h =>
    match u with
    | .tip => 0
    | .node n _ _ =>
      n + (Eq.rec (motive := fun _ _ => _ → Nat) (fun x => belowSum x) (Eq.refl n)) h

noncomputable def splitChildren (t : Tree Nat) :=
  Tree.brecOn (motive := fun _ => Nat) t fun u h =>
    match u, h with
    | .tip, _ => 0
    | .node n _ _, h =>
      PProd.casesOn (motive := fun _ => Nat) h fun l r => n + l.1 + 2 * r.1

noncomputable def splitRight (t : Tree Nat) :=
  Tree.brecOn (motive := fun _ => Nat) t fun u h =>
    match u, h with
    | .tip, _ => 0
    | .node n _ _, h =>
      PProd.casesOn (motive := fun _ => Nat) h.2 fun a _ => n + a

noncomputable def splitTwice (t : Tree Nat) :=
  Tree.brecOn (motive := fun _ => Nat) t fun u h =>
    match u, h with
    | .tip, _ => 0
    | .node n _ _, h =>
      PProd.casesOn (motive := fun _ => Nat) h fun l _ =>
        PProd.rec (motive := fun _ => Nat) (fun a _ => n + a) l

-- A binary tree can skip an intermediate recursive result.
def deep : Tree Nat → Nat
  | .tip => 3
  | .node _ (.node _ l _) _ => deep l
  | _ => 7

def prepend : Tree Nat → Tree Nat
  | .tip => .node 1 .tip .tip
  | .node n l r => .node n (prepend l) r

def copy : Tree Nat → Tree Nat
  | .tip => .tip
  | .node n l r => .node n (copy l) (copy r)

def withFunction : Tree (Nat → Nat) → Nat
  | .tip => 0
  | .node f l r => f (withFunction l + withFunction r)

-- A payload of the same type constructor is not a recursive field.
def nested : Tree (Tree Nat) → Nat
  | .tip => 0
  | .node t l r => total t + nested l + nested r

inductive Decorated where
  | num (k : Nat)
  | link (f : Nat → Nat) (x : Decorated)

def value : Decorated → Nat
  | .num k => k
  | .link f x => f (value x)

inductive Chain (α β γ : Type) where
  | endPoint (a : α)
  | link (b : β) (tail : Chain α β γ) (c : γ)

def totalChain : Chain Nat Bool Nat → Nat
  | .endPoint a => a
  | .link b xs c => if b then c + totalChain xs else totalChain xs

def hop : Chain Nat Bool Nat → Nat
  | .endPoint a => a
  | .link _ (.link _ rest _) _ => hop rest
  | _ => 0

def chain : Chain Nat Bool Nat := .link true (.link false (.endPoint 5) 7) 4

noncomputable def splitChain (t : Chain Nat Bool Nat) :=
  Chain.brecOn (motive := fun _ => Nat) t fun u h =>
    match u, h with
    | .endPoint n, _ => n
    | .link _ _ n, h => PProd.casesOn (motive := fun _ => Nat) h fun a _ => n + a

opaque hiddenResult : Nat
opaque hiddenChild : Chain Nat Bool Nat := .endPoint 0

-- Case analysis needs the child's constructor even when both fields are unused.
noncomputable def inspectChain (t : Chain Nat Bool Nat) :=
  Chain.brecOn (motive := fun _ => Nat) t fun u h =>
    match u, h with
    | .endPoint _, _ => hiddenResult
    | .link _ _ n, h => PProd.casesOn (motive := fun _ => Nat) h fun _ _ => n

inductive Many (α : Type) (n : Nat) (β : Type) (b : Bool) (γ : Type) where
  | data (x : γ)
  | split (left : Many α n β b γ) (y : β) (right : Many α n β b γ)

def manySum : Many Bool 7 Nat true Nat → Nat
  | .data n => n
  | .split l y r => manySum l + y + manySum r

run_cmd liftTermElabM do
  for (prop, expected) in #[
      (← `(totalChain chain = 9), .true),
      (← `(totalChain chain = 16), .false),
      (← `(hop chain = 5), .true),
      (← `(splitChain chain = 16), .true),
      (← `(splitChildren exampleTree = 28), .true),
      (← `(splitRight exampleTree = 15), .true),
      (← `(splitTwice exampleTree = 15), .false),
      (← `(inspectChain (.link true (.endPoint 0) 3) = 3), .true),
      (← `(inspectChain (.link true hiddenChild 3) = 3), .undef),
      (← `(manySum (.split (.data 1) 3 (.data 7)) = 11), .true),
      (← `(deep (.node 0 (.node 1 .tip .tip) .tip) = 3), LBool.true),
      (← `(deep (.node 0 (.node 1 .tip .tip) .tip) = 7), .false),
      (← `(total (prepend .tip) = 1), .true),
      (← `(total (copy exampleTree) = 20), .true),
      (← `(total (copy (prepend exampleTree)) = 21), .true),
      (← `(withFunction (.node (fun n => n+1) .tip .tip) = 1), .true),
      (← `(nested (.node exampleTree .tip .tip) = 20), .true),
      (← `(value (.link (fun n => n+1) (.num 4)) = 5), .true),
      (← `(totalViaCast (.node 1 (.node 2 .tip .tip) (.node 3 .tip .tip)) = 9), LBool.true),
      (← `(totalViaCast (.node 1 .tip (.node 3 .tip .tip)) = 4), .false),
      (← `(totalViaHelper (.node 1 (.node 2 .tip .tip) (.node 3 .tip .tip)) = 9), LBool.true),
      (← `(totalViaHelper (.node 1 .tip (.node 3 .tip .tip)) = 4), .false),
      (← `(first? exampleTree rfl = some 7), .true),
      (← `(first? (.node 0 .tip exampleTree) rfl = some 7), .false),
      (← `(find? exampleTree 5 = some 5), .true),
      (← `(find? exampleTree 8 = none), .false),
      (← `(find? exampleTree 3 = none), .true),
      (← `(find? (insert exampleTree 6) 6 = some 6), .true),
      (← `(root (insert exampleTree 10) = 10), .false),
      (← `(sumFrom (pick false) 20 = 23), .true),
      (← `(sumFrom (pick true) 20 = 21), .false),
      (← `(follow (pick false) true 20 = 23), .true),
      (← `(follow (pick false) false 20 = 23), .false),
      (← `(use (fun t : Tree Nat => total t) (pick false) = 3), .true),
      (← `(use (fun t : Tree Nat => walk t) (pick false) = 7), .false),
      (← `(use (fun t : Tree Nat => combine t) (.node 0 (.node 2 .tip .tip) .tip) = 8), .true),
      (← `(use (fun x : Tree Nat => root x) .tip = 0), .true),
      (← `(use (fun x : Tree Nat => root x) (.node 3 .tip .tip) = 2), .false),
      (← `(root (child (pick false)) = 2), .true),
      (← `(root (child (pick true)) = 2), .false),
      (← `(root (child (child (pick false))) = 0), .true)] do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

end Lean.Kernel.VM.Core.TreeTests
