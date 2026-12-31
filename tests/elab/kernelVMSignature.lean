module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Signature
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.Refinement.NatCode

/-! Infer the domains of lambdas passed through polymorphic functions. -/

namespace Lean.Kernel.VM.Core.SignatureTests
open Lean Meta Elab Command

def use {α : Type} (f : α → Nat) (x : α) := f x

inductive Item (α : Type) where
  | empty
  | atom (x : α)
  | link (a : Item α) (n : Nat)
  | pair (l r : Item α)

inductive PayloadTag where
  | none
  | value (n : Nat)
  | done

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Bool) (mkBVar 0)
  let result := mkApp2 (mkConst ``Except [.zero,.zero]) (mkConst ``Nat)
    (mkApp (mkConst ``Option [.zero]) pair)
  let (cache,out) := cachedSignature env [.typeHint (.data .int)] result {}
  let some (.data (.choice (.record ``Except.error 0 (.cons .nat .nil))
      (.record ``Except.ok 1 (.cons (.choice (.record ``Option.none 0 .nil)
        (.record ``Option.some 1 (.cons (.record ``Prod.mk 0 (.cons .bool (.cons .int .nil))) .nil))) .nil)))) := out
    | throwError "wrong constructor order or field layout"
  let some saved := cache.signatures[result.hash]? | throwError "missing result layout"
  unless saved.rows == 4 && saved.nodes == 6 do throwError "incorrect layout budget {saved.rows} {saved.nodes}"
  if (cachedSignature env [] result cache).2.isSome then throwError "reused an unbound parameter"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let dom := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkBVar 0)
  let frame (x : Refinement.ScalarType) : List Refinement.Slot := [.typeHint (.data x)]
  let (cache,a) := cachedSignature env (frame .nat) dom {}
  unless a.isSome && cache.signatures.contains dom.hash do
    throwError "missed a layout specialized to a type parameter"
  let (_,b) := cachedSignature env (frame .bool) dom cache
  unless a != b && b == signatureOf? env (frame .bool) dom true do
    throwError "reused a layout with a different type parameter"
  unless (cachedSignature env [] dom cache).2.isNone do
    throwError "reused a layout with a missing type parameter"
  let nested := mkApp (mkConst ``Option [.zero]) dom
  let (cache,a) := cachedSignature env (frame .nat) nested cache
  unless a.isSome && cache.signatures.contains nested.hash do
    throwError "missed a layout specialized to a nested type parameter"
  let (_,b) := cachedSignature env (frame .bool) nested cache
  unless a != b && b == signatureOf? env (frame .bool) nested true do
    throwError "reused a layout with a different nested type parameter"
  unless (cachedSignature env [] nested cache).2.isNone do
    throwError "reused a layout with a missing nested parameter"
  let moved := nested.liftLooseBVars 0 2
  let (next,c) := cachedSignature env (.ignored :: .ignored :: frame .nat) moved cache
  unless c == a && next.signatures.size == cache.signatures.size do
    throwError "duplicated the layout of a parameter under two more binders"
  let (_,d) := cachedSignature env (.ignored :: .ignored :: frame .bool) moved cache
  unless d == b do
    throwError "lost a moved type parameter's representation"
  let both := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkBVar 1) nested
  let (cache,_) := cachedSignature env (frame .nat ++ frame .bool) both cache
  unless !cache.signatures.contains both.hash do
    throwError "cached a layout depending on two parameters"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let tag := mkConst ``PayloadTag
  let wrap := mkApp (mkConst ``Option [.zero])
  let (cache,a) := cachedSignature env [] tag {}
  let (cache,b) := cachedSignature env [] (wrap tag) cache
  let some saved := cache.signatures[(wrap tag).hash]? | throwError "missing wrapped signature"
  unless a.isSome && b.isSome && saved.depth == 3 do
    throwError "expected the depth of the cached constructor under its parent"
  let limit := (List.range 30).foldl (fun x _ => wrap x) tag
  unless (cachedSignature env [] limit cache).2.isSome &&
      (cachedSignature env [] (wrap limit) cache).2.isNone do
    throwError "layout reuse changed the allowed nesting depth"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := fun t => mkApp2 (mkConst ``Prod [.zero,.zero]) t t
  let raw := (List.range 10).foldl (fun t _ => pair t) (mkConst ``Nat)
  let (cache,a) := cachedSignature env [] raw {}
  let some saved := cache.signatures[raw.hash]? | throwError "expected the product of scalar fields"
  unless a.isSome && saved.nodes == 2047 && (cachedSignature env [] (pair raw) cache).2.isNone do
    throwError "scalar fields must count toward the expansion limit"
  let wide := (List.range 9).foldl (fun t _ => pair t) (mkConst ``PayloadTag)
  unless (signatureOf? env [] wide).isSome do
    throwError "failed to infer a product with 512 three-way choices"
  unless (signatureOf? env [] (pair wide)).isNone do
    throwError "unbounded expansion of a shared product"
  let (fromLiteral,item) := cachedLiteral env [] wide {}
  unless fromLiteral.signatures.contains wide.hash && item.isSome &&
      (cachedSignature env [] wide fromLiteral (complete := true)).2 == item &&
      (cachedSignature env [] (pair wide) fromLiteral).2.isNone do
    throwError "expected a complete shared layout with the full expansion cost"
  let (cache,sig) := cachedSignature env [] wide {}
  unless sig == signatureOf? env [] wide true && cache.signatures.size > 1 do
    throwError "expected shared closed subterms"
  let (_,again) := cachedSignature env [] wide cache
  unless sig == again && (cachedSignature env [] (pair wide) cache).2.isNone do
    throwError "reuse changed a layout or exceeded the expansion limit"
  let large := pair wide
  let start ← IO.getNumHeartbeats
  let (cache,rejected) := typeHint? env [] (mkSort (.succ .zero)) large {}
  let middle ← IO.getNumHeartbeats
  let (_,retry) := typeHint? env [] (mkSort (.succ .zero)) large cache
  let finish ← IO.getNumHeartbeats
  unless rejected.isNone && retry.isNone && 8 * (finish-middle) < middle-start do
    throwError "rechecked an oversized signature ({finish-middle} vs {middle-start})"
  let some saved := cache.signatures[large.hash]? | throwError "missing rejected signature"
  let collision := { cache with signatures := cache.signatures.insert wide.hash saved }
  unless (cachedSignature env [] wide collision).2 == sig do
    throwError "a failed signature shadowed a different product"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let nat := mkConst ``Nat
  let below := mkApp2 (mkConst ``Nat.below [.succ .zero]) (mkLambda `n .default nat nat)
    (mkRawNatLit 4)
  let below := mkApp (mkConst ``Array [.zero]) below
  let frame (x : Refinement.ScalarType) : List Refinement.Slot :=
    [.value (.family [(``PProd.mk,[some 0,none])] (.cons x .nil))]
  let (cache,missing) := cachedSignature env [] below {}
  unless missing.isNone && !cache.signatures.contains below.hash do
    throwError "a missing local history became a closed signature failure"
  let (cache,missing) := cachedLiteral env [.value (.chunk .nat)] below cache
  unless missing.isNone && !cache.signatures.contains (literalKey below) do
    throwError "a missing local history became a closed literal failure"
  let list := mkApp (mkConst ``List [.zero]) below
  let (cache,a) := cachedLiteral env [] list cache
  let (_,b) := cachedLiteral env (frame .nat) list cache
  unless a.isSome && b.isSome && a != b && !cache.signatures.contains (literalKey list) do
    throwError "a placeholder masked a dependency on the local history"
  let (cache,a) := cachedSignature env (frame .nat) below cache
  let (_,b) := cachedSignature env (frame .bool) below cache
  unless a.isSome && b.isSome && a != b do
    throwError "a closed history type used the wrong local layout"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let α := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let (cache,a) := cachedSignature env [] α {}
  let (cache,b) := cachedLiteral env [] α cache
  -- Each deferred body starts with just the shared cache.
  unless cache.signatures.size == 2 do
    throwError "expected both list representations in the shared layout cache"
  let cache : Layouts env := {signatures := cache.signatures}
  let (cache,c) := cachedLiteral env [.value (.chunk .nat)] α cache
  let (cache,d) := cachedSignature env [] α cache
  let (_,e) := cachedLiteral env [] α cache
  unless a == some (.data (.chunk .nat)) && b == some (.data (.list .nat)) &&
      c == a && d == a && e == b && cache.signatures.contains (literalKey α) do
    throwError "empty list element layouts depend on packing and local tails"
  let other := mkApp (mkConst ``List [.zero]) (mkConst ``Bool)
  let some saved := cache.signatures[literalKey α]? | throwError "missing checked signature"
  let collision := { cache with signatures := cache.signatures.insert (literalKey other) saved }
  let (_,f) := cachedLiteral env [] other collision
  unless f == some (.data (.list .bool)) do
    throwError "empty list element layout reused a different type"

  let packed (ty : Refinement.ScalarType) := [Refinement.Slot.value (.chunk ty)]
  let (cache,x) := cachedLiteral env (packed .nat) α cache
  let some saved := cache.signatures[literalKey α]? | throwError "missing literal layout"
  let cache : Layouts env := {signatures := cache.signatures}
  let (cache,y) := cachedLiteral env (packed .bool) α cache
  let (_,z) := cachedLiteral env (packed .nat) α cache
  unless saved.result == x && x == a && y == b && z == a do
    throwError "reusing a packed layout changed the tail's element type"

  let prod := mkApp2 (mkConst ``Prod [.zero,.zero]) α other
  let mut layouts := cache
  for hints in [packed .nat, packed .bool, packed .nat ++ packed .bool, []] do
    let (fresh,ty) := cachedLiteral env hints prod {signatures := layouts.signatures}
    unless ty.isSome && ty == signatureOf? env hints prod do
      throwError "a nested layout reused an incompatible list representation"
    layouts := fresh
  let free := mkApp (mkConst ``List [.zero]) (mkBVar 0)
  let (cache,_) := cachedLiteral env [.typeHint (.data .nat)] free cache
  unless !cache.signatures.contains (literalKey free) do
    throwError "an open literal layout escaped its frame"

inductive Forest (α : Type) where
  | leaf (item : α)
  | node (children : List (Forest α))

run_cmd do
  let env := (← getEnv).toKernelEnv
  let p := mkApp2 (mkConst ``Prod [.zero,.zero])
  let wide := (List.range 9).foldl (fun t _ => p t t) (mkConst ``PayloadTag)
  let forest := mkApp (mkConst ``Forest) wide
  let tree := mkApp (mkConst ``List [.zero]) forest
  let dom := p tree wide
  let (cache,a) := cachedLiteral env [] dom {}
  unless (signatureOf? env [] forest).isNone && a.isSome && a == signatureOf? env [] dom do
    throwError "a nested list consumed the sibling field's constructor budget"
  let other := mkApp (mkConst ``Forest) (mkConst ``Int)
  let item := mkApp (mkConst ``Item) (mkConst ``Int)
  unless cache.nestedList == some ``Forest && (cachedSignature env [] other cache).2.isNone &&
      (cachedSignature env [] item cache).2.isSome do
    throwError "nested list detection should identify exactly the blocked inductive"
  unless (cachedSignature env [] dom cache (complete := true)).2.isNone do
    throwError "a placeholder for nested recursion cannot justify a deferred branch"

inductive WidePayload where
  | none | read | write | copy | add | load (n : Nat)

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let nat := mkConst ``Nat
  let blocked := pair nat (mkApp (mkConst ``Forest) nat)
  let (cache,a) := cachedSignature env [] (pair blocked nat) {}
  let some saved := cache.signatures[blocked.hash]? | throwError "expected a nested rejection"
  unless a.isNone && saved.result.isNone && saved.rows == 2 && saved.nodes == 3 &&
      saved.depth == 2 do
    throwError "a nested rejection did not record its expansion cost"
  let nested := mkApp (mkConst ``Option [.zero]) (pair blocked (mkBVar 0))
  let slots : List Refinement.Slot := [.typeHint (.data .nat)]
  let (cache,rejected) := cachedSignature env slots nested {}
  let some saved := cache.signatures[nested.hash]? | throwError "expected an open rejection"
  let (moved,again) := cachedSignature env (.ignored :: slots) (nested.liftLooseBVars 0 1) cache
  unless rejected.isNone && saved.result.isNone && again.isNone &&
      moved.signatures.size == cache.signatures.size do
    throwError "missed rejection under another binder"
  let wide := (List.range 7).foldl (fun t _ => pair t t) (mkConst ``WidePayload)
  let wrap := mkApp (mkConst ``Option [.zero])
  let deep := (List.range 31).foldl (fun t _ => wrap t) nat
  for (dom,child) in [(pair (pair wide wide) wide,wide), (pair nat deep,deep)] do
    let (cache,rejected) := cachedSignature env [] dom cache
    unless rejected.isNone && (cachedSignature env [] child cache).2.isSome do
      throwError "resource exhaustion poisoned a complete inner layout"

structure Ledger (α : Type) where
  tasks : List (Forest Nat)
  state : α

run_cmd do
  let env := (← getEnv).toKernelEnv
  let emit := lower (env := env) {nums := numerals env, dec := decisions env} 128
  let item := Refinement.ScalarType.record ``Forest.leaf 0 (.cons .nat .nil)
  let ty := Refinement.ScalarType.record ``Ledger.mk 0 (.cons (.list item) (.cons .nat .nil))
  let dom := mkApp (mkConst ``Ledger) (mkBVar 1)
  let id := mkLambda .anonymous .default dom (mkBVar 0)
  let some x := emit [.value ty, .typeHint (.data .nat)] id .empty
    | throwError "could not compile an identity on an open structure"
  unless x.result == .more (.cons ty .nil) (.data ty) do
    throwError "a placeholder replaced the known local element type"

opaque Payload : Type

structure Header where
  code : Nat
  payload : List Payload

run_cmd do
  let env := (← getEnv).toKernelEnv
  let elem := mkConst ``Header
  let key := mkApp (mkConst ``Array [.zero]) elem
  let (cache,a) := cachedLiteral env [] key {}
  unless !cache.signatures.contains key.hash do
    throwError "published a provisional literal layout as a complete result"
  let (cache,b) := cachedLiteral env [] key cache
  unless a.isSome && b == a && cache.signatures.contains (literalKey key) &&
      !cache.signatures.contains (literalKey elem) do
    throwError "an empty field should allow reuse only under the original root limits"
  unless (cachedSignature env [] key cache (complete := true)).2.isNone do
    throwError "an empty field became a complete deferred result"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let p := mkApp2 (mkConst ``Prod [.zero,.zero])
  let wide := (List.range 8).foldl (fun t _ => p t t) (mkConst ``PayloadTag)
  let key := p (mkConst ``Header) wide
  let start ← IO.getNumHeartbeats
  let (cache,rejected) := cachedSignature env [] key {} (complete := true)
  let middle ← IO.getNumHeartbeats
  let (_,provisional) := cachedSignature env [] key cache
  let finish ← IO.getNumHeartbeats
  unless rejected.isNone && provisional.isSome do
    throwError "rejecting an incomplete branch signature changed a later operand check"
  unless 8 * (middle-start) < finish-middle do
    throwError "inferred fields beyond the first placeholder ({middle-start} vs {finish-middle})"

def plusCode (rows : List Header) : Nat := Id.run do
  let mut total := 0
  for x in rows do total := total + x.code
  return total

inductive Sized : Nat → Type where
  | mk (n : Nat) : Sized n
  | second : Sized 4

structure PacketHeader where
  code : Nat
  payload : List (Sized 3)

def inspect {α : Type} (xs : List α) (f : α → Nat) :=
  Nat.succ <| match xs with
  | [] => 0
  | x::_ => f x

def inspectTwo {α β : Type} (xs : @& List α) (ys : List β) (f : α → Nat) :=
  ys.length + match xs with
  | [] => 0
  | x::_ => f x

def read : Item Nat → Nat
  | .empty => 0
  | .atom x => x
  | .link _ n => n
  | .pair _ _ => 1

def beneath : Item Nat → Nat
  | .link a _ => read a
  | .pair a b => read a + read b
  | _ => 0

abbrev Byte := BitVec 8
def Chain := Byte
def Index (n : Nat) := Fin n
def Packet (α : Type) := List α
def Fixed (α : Type) (n : Nat) := { l : List α // l.length = n }
abbrev Table := Array (Index 7)
structure Point where
  x : Nat
  y : Nat

def make {α : Type} (x : α) : Array α := (Array.empty : Array α).push x
def nested {α : Type} (x : α) := make x

def build {α : Type} (f : Fin 3 → α) := List.ofFn f

def IndexType : Nat → Type
  | 0 => Nat
  | n+1 => Fin (n+1)

def unpack : (n : Nat) → IndexType n → Nat
  | 0 => id
  | _+1 => Fin.val

def receive (n : Nat) (x : IndexType n) : Nat :=
  use (fun y : IndexType n => unpack n y) x

inductive CommandArg (α : Type) where
  | empty
  | token (x : α)
  | pair (x y : α)

def argSize : CommandArg Nat → Nat
  | .empty => 1
  | .token n => n
  | .pair a b => a + b

inductive Tag where
  | low | mid | high
  deriving DecidableEq

inductive Symbol : Nat → Type where
  | lit : Symbol 0
  | add : Symbol 2
  | mul : Symbol 2
  deriving DecidableEq

structure Language where
  term : Nat → Type

def terms : Language := ⟨Symbol⟩

def rank {n} : Symbol n → Nat
  | .lit => 1
  | .add => 2
  | .mul => 3

def priority : Tag → Nat
  | .low => 2
  | .mid => 7
  | .high => 11

def expose {α β : Type} (f : α → β) : α → β := f

def atIdx {α : Type} {β : α → Type} (x : α) : ((i : α) → β i) → β x :=
  fun f => f x

def row {α : Type} (f : Nat → Nat → α) : Nat → α :=
  expose (atIdx (β := fun _ => Nat → α) 4) f

structure Store where
  entries : List (Option Nat)

structure State (n : Nat) where
  hidden : if n = 0 then Bool else Nat
  store : Store

def dropEntry {n} (s : State n) (i : Nat) : Bool :=
  let check (s : State n) := (s.store.entries.getD 0 none).isSome
  check {s with store := ⟨s.store.entries.set i none⟩}

def project {α : Type} (x : α) : (α → Nat) → Nat := fun f => f x

meta def checkDecisions (cases : Array (TSyntax `term × LBool)) : Term.TermElabM Unit := do
  for (prop, expected) in cases do
    let p ← Term.elabTermEnsuringType prop (mkSort .zero)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars (← mkDecide (← instantiateMVars p))
    let env := (← getEnv).toKernelEnv
    unless Spec.evalBool (.kernel env) e 10000 == expected do throwError "wrong specification result for {e}"
    unless evaluate env e == expected do logError m!"wrong result for {e}"

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(dropEntry (n := 0) ⟨true,⟨[some 5,some 2]⟩⟩ 0 = true), LBool.false),
    (← `(dropEntry (n := 0) ⟨true,⟨[some 5,some 2]⟩⟩ 1 = true), .true),
    (← `(use (fun x : Byte => x.toNat) 7#8 = 7), LBool.true),
    (← `(use (fun t : CommandArg Nat => argSize t) .empty = 1), .true),
    (← `(inspect [⟨7,[.mk 3]⟩] (fun h : PacketHeader => h.code) = 8), .true),
    (← `(inspect [⟨7,[.mk 3]⟩] (fun h : PacketHeader => h.code) = 7), .false),
    (← `(inspect [⟨7,[.mk 3]⟩] (fun h : PacketHeader => h.payload.length) = 2), .true),
    (← `(inspectTwo [⟨7,[.mk 3]⟩] [true] (fun h : PacketHeader => h.code) = 8), .true),
    (← `(use (fun h : Header => h.code) ⟨7,[]⟩ = 7), .true),
    (← `(use (fun h : Header => h.code) ⟨7,[]⟩ = 8), .false),
    (← `(use (fun h : Header => h.payload.length) ⟨7,[]⟩ = 0), .true),
    (← `(plusCode [⟨7,[]⟩,⟨3,[]⟩] = 10), .true),
    (← `(use (fun t : CommandArg Nat => argSize t) (.token 9) = 8), .false),
    (← `(use (fun t : CommandArg Nat => argSize t) (.pair 2 5) = 7), .true),
    (← `(use (fun t : Option Nat => t.getD 2) (some 6) = 6), .true),
    (← `(use (fun t : Option Nat => t.getD 2) none = 3), .false),
    (← `(use (fun t : Tag => priority t) .mid = 7), .true),
    (← `(use (fun t : Tag => priority t) .high = 7), .false)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(use (fun t : Symbol 2 => rank t) .add = 2), .true),
    (← `(use (fun t : terms.term 2 => rank t) Symbol.mul = 2), .false),
    (← `(use (fun t : Sigma terms.term => rank t.2) ⟨0,Symbol.lit⟩ = 1), .true),
    (← `(use (fun t : Sigma terms.term ⊕ Empty => t.elim (fun a => a.1) Empty.elim)
             (.inl ⟨2,Symbol.add⟩) = 2), .true),
    (← `(use (fun ts : List Tag => ts.length) [.high, .mid, .low] = 3), .true),
    (← `(use (fun p : Tag × Nat => priority p.1 + p.2) (.low,3) = 5), .true),
    (← `(use (fun x : IndexType 0 => Nat.succ x) (2 : Nat) = 3), .true),
    (← `(use (fun x : IndexType 4 => Fin.val (n := 4) x) (2 : Fin 4) = 3), .false),
    (← `(receive 0 (3 : Nat) = 3), .true),
    (← `(receive 5 (3 : Fin 5) = 1), .false),
    (← `(expose (atIdx (β := fun _ => Nat) 2) Nat.succ = 3), .true),
    (← `(use (fun x : Item Nat => beneath x) (.link (.atom 12) 4) = 12), .true),
    (← `(use (fun x : Item Nat => beneath x) (.link .empty 4) = 4), .false),
    (← `(use (fun x : Item Nat => beneath x) (.pair (.atom 3) (.link .empty 7)) = 10), .true),
    (← `(use (fun x : Item Nat => beneath x) .empty = 1), .false),
    (← `(row Nat.add 2 = 6), .true),
    (← `(row (fun _ x => Nat.succ x) 2 = 6), .false),
    (← `(expose (project Nat.succ) (fun f => f 4) = 5), .true)]

run_cmd liftTermElabM do
  checkDecisions #[
    (← `(use (fun x : Chain => x.toNat) 7#8 = 8), .false),
    (← `(use (fun x : Index 4 => x.val) (2 : Fin 4) = 2), .true),
    (← `(use (fun xs : Packet Byte => xs.length) [5#8, 4#8] = 2), .true),
    (← `(use (fun xs : Fixed Nat 2 => xs.val.length) ⟨[4,5],rfl⟩ = 2), .true),
    (← `(use (fun t : Table => t.size) #[(1 : Fin 7), (3 : Fin 7)] = 2), .true),
    (← `(use (fun p : Byte × Nat => p.1.toNat + p.2) (2#8,5) = 7), .true),
    (← `(use (fun p : Point => p.x + p.y) ⟨3,5⟩ = 8), .true),
    (← `(use (fun f : Byte → Nat => f 3#8) (fun x => x.toNat + 1) = 4), .true),
    (← `(use (fun x : UInt8 => x.toNat) (UInt8.ofNat 33) = 33), .true),
    (← `((nested 7#8).size = 1), .true),
    (← `((make 7#8).size = 1), .true),
    (← `((make (7#8, 2)).size = 1), .true),
    (← `((build (fun x => BitVec.ofNat 8 x.val)).length = 3), .true),
    (← `(use (fun x : Vector Byte 2 => x.toArray.size) #v[3#8, 5#8] = 2), .true)]

inductive Op where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | p | q

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let wide := (List.range 7).foldl (fun t _ => pair t t) (mkConst ``PayloadTag)
  let dom := pair (mkConst ``Header) wide
  let (cache,_) := cachedSignature env [] wide {}
  let start ← IO.getNumHeartbeats
  let (_,slow) := cachedSignature env [] dom {}
  let middle ← IO.getNumHeartbeats
  let (cache,fast) := cachedSignature env [] dom cache
  let finish ← IO.getNumHeartbeats
  unless slow.isSome && slow == fast && !cache.signatures.contains dom.hash do
    throwError "a provisional sibling escaped its frame"
  unless 4 * (finish-middle) < middle-start do
    throwError "an earlier placeholder prevented reuse ({finish-middle} vs {middle-start})"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let tag := mkConst ``Op
  let tail := (List.range 7).foldl (fun x _ => pair x x) tag
  let row := pair (pair (mkConst ``Tag) tag) tail
  let (cache,_) := cachedSignature env [] tail {}
  let start ← IO.getNumHeartbeats
  let (_,slow) := cachedSignature env [] row {}
  let middle ← IO.getNumHeartbeats
  let (cache,fast) := cachedSignature env [] row cache
  let finish ← IO.getNumHeartbeats
  let some saved := cache.signatures[row.hash]? | throwError "expected the product layout"
  unless slow.isSome && slow == fast && saved.rows == 19 && saved.nodes == 259 do
    throwError "unexpected charge for shared enumerations ({saved.rows} rows, {saved.nodes} nodes)"
  unless 4 * (finish-middle) < middle-start do
    throwError "revisited a previously inferred sibling ({finish-middle} vs {middle-start})"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let tag := mkConst ``Op
  let mut row := tag
  for _ in [:16] do row := pair tag row
  let (cache,a) := cachedSignature env [] row {}
  let (_,b) := cachedSignature env [] (pair row row) cache
  unless a.isSome && b == signatureOf? env [] (pair row row) true do
    throwError "reuse discarded previously discovered enumerations"
  unless (signatureOf? env [] row).isSome do
    throwError "repeated enumeration exhausted the signature budget"
  let mut large := tag
  for _ in [:10] do large := pair large large
  unless (signatureOf? env [] large).isSome do
    throwError "failed to infer a product with 1024 uses of an enumeration"
  if (signatureOf? env [] (pair large large)).isSome then
    throwError "unbounded product expansion"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero])
  let tag := mkConst ``Tag
  let data := mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)
  let dependent := pair data tag
  let root := pair tag dependent
  let (cache,a) := cachedSignature env [] root {}
  let some saved := cache.signatures[data.hash]? | throwError "expected the independent payload"
  unless a.isSome && saved.rows == 2 && saved.nodes == 2 && saved.enums.isEmpty do
    throwError "independent payload charged for a preceding enumeration"
  let (cache,b) := cachedSignature env [] dependent cache
  let some saved := cache.signatures[dependent.hash]? | throwError "expected the product"
  unless b == signatureOf? env [] dependent true && saved.enums.contains ``Tag &&
      saved.rows == 5 && saved.nodes == 4 do
    throwError "product reuse ignored a preceding enumeration"
  let wrapper := pair dependent data
  let (cache,c) := cachedSignature env [] (pair tag wrapper) cache
  let (cache,d) := cachedSignature env [] wrapper cache
  let some saved := cache.signatures[wrapper.hash]? | throwError "expected the outer product"
  unless c.isSome && d == signatureOf? env [] wrapper true && saved.enums.contains ``Tag &&
      saved.rows == 7 && saved.nodes == 7 do
    throwError "reuse lost the enumeration dependencies of a cached field"

-- The set of possible constructors can change at a match.
namespace NestedResult
inductive Instr where
  | start | done | emitted | finish
  | block (xs : List Instr)
  | leaf (n : Nat)
  | node (child : Instr)
  | error

def next (i : Instr) : Instr :=
  match i with
  | .start => .emitted
  | .done => .finish
  | _ => .error

def check (b : Bool) : Bool :=
  match next (if b then .start else .done) with
  | .emitted | .finish => true
  | _ => false

run_cmd do
  let env := (← getEnv).toKernelEnv
  for b in [``Bool.true,``Bool.false] do
    let e := mkApp (mkConst ``check) (mkConst b)
    unless Spec.evalBool (.kernel env) e 10000 == .true && evaluate env e == .true do
      throwError "match returned a new constructor in {e}"

end NestedResult
end Lean.Kernel.VM.Core.SignatureTests
