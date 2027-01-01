module

meta import Lean
meta import all Lean.Kernel.VM.SourceTerm
meta import all Lean.Kernel.VM.Refinement.Carrier
meta import all Lean.Kernel.VM.Refinement.Freeze
meta import all Lean.Kernel.VM.Spec
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Deferred
meta import all Lean.Kernel.VM.Core.Emit
meta import all Lean.Kernel.VM.Run
meta import all Std.Data.HashMap.Basic

/-! Check that cold branches stay unloaded and that nested loads preserve the decision. -/

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

inductive Tag where
  | a | b | c | d | e | f | g | h | i | j

def offset (t : Tag) (x : Nat) : Nat :=
  match t with
  | .a => x+1 | .b => x+2 | .c => x+3 | .d => x+4 | .e => x+5
  | .f => x+6 | .g => x+7 | .h => x+8 | .i => x+9 | .j => x+10

def dispatch (t : Tag) (x : Nat) : Nat :=
  match t with
  | .a => offset t (x+1) | .b => offset t (x+2) | .c => offset t (x+3)
  | .d => offset t (x+4) | .e => offset t (x+5) | .f => offset t (x+6)
  | .g => offset t (x+7) | .h => offset t (x+8) | .i => offset t (x+9)
  | .j => offset t (x+10)

def tags := [Tag.a, .d, .a, .b, .c, .e, .f, .g, .h, .i, .j]

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(decide (tags.foldl (fun x t => dispatch t x) 0 = 112)), LBool.true),
      (← `(decide (tags.foldl (fun x t => dispatch t x) 0 = 15)), .false)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let count := fun (ds : Array Decl) => (ds.filter (·.op matches .pending ..)).size
    let (result, state) := execute r.val defaultFuel false
    for fuel in [100, defaultFuel] do
      let (ref, original) := execute r.val fuel false
      let (live, linked) := executeLive r.val fuel
      unless ref.answer == live.answer && ref.steps == live.steps &&
          original.blocks.size == linked.blocks.size && original.decls.size == linked.decls.size do
        throwError "live table differs at fuel {fuel}"
    unless result.answer == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result for {e}"
    unless r.val.decls.zipIdx.any (fun (d,i) => match d.op with
      | .pending _ original (some input) =>
        (input.prepare i original).any (fun b =>
          b != original && (input.prepare (i+9) original).any (· != b))
      | _ => false) do
      throwError "missing shared preparation for the first and last tags"
    unless state.blocks.size == 20 && count state.decls == 20 do
      throwError "initial {count r.val.decls}, final {count state.decls}, loaded {state.blocks.size} for {e}"
    unless count state.decls > count r.val.decls do throwError "missing nested branch"
    let offsets := (state.decls.filter (·.name == ``offset)).size
    unless offsets == 1 do throwError "compiled {offsets} copies of the nested switch"
    unless (run (freeze r.val state)).answer == expected do throwError "replay differs"
    unless evaluate env e 1 == .undef do throwError "insufficient fuel"

-- A session can contain thousands of declarations. This decision
-- demands two constants, each more than once.
run_cmd do
  let value := fun n => Decl.mk .anonymous 0 0 0 (.body (.lit (.natVal n))) false
  let decls := (Array.replicate 4096 (value 3)).push (value 7)
  let main := Code.array #[.call 0 #[], .call 4096 #[], .call 0 #[], .call 4096 #[]]
  let p : Program := ⟨decls,main,fun _ _ => none,{},fun _ _ _ _ t => t⟩
  let init := Refinement.Linker.initial p 100
  unless init.constants.size == 0 do throwError "allocated a slot for each declaration"
  let (.array #[.nat 3,.nat 7,.nat 3,.nat 7], s) := (eval p 100 #[] main).run init
    | throwError "wrong constants"
  unless s.constants.size == 2 do throwError "expected two cached constants"
  let r := run p 100 true
  unless r.calls[0]? == some 1 && r.calls[4096]? == some 1 do
    throwError "recomputed a constant"

-- Use one compiled switch on different inputs, with fresh runtime state.
def offsetSum (n : Nat) := tags.foldl (fun x t => dispatch t x) n

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let mut session := Session.empty env
  for (term,expected) in [
      (← `(decide (offsetSum 0 = 112)), LBool.true),
      (← `(decide (offsetSum 1 = 112)), .false),
      (← `(decide (offsetSum 1 = 113)), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let (result,s) := session.eval e
    unless result == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong result in a reused session for {e}"
    unless s.state.val.blocks.size == 20 &&
        (s.state.val.decls.filter (·.name == ``offset)).size == 1 do
      throwError "recompiled a switch, loaded {s.state.val.blocks.size} blocks"
    unless (s.eval e 1).1 == .undef do throwError "reused a previous answer"
    unless (s.eval (.bvar 0)).1 == .undef do throwError "accepted an open expression"
    session := s

-- A failed computation can force a primitive rule before the next goal uses it.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let mut session := Session.empty env
  for (term,expected) in [
      (← `(decide ((7 : UInt32) + 1 = 8)), LBool.true),
      (← `(decide ((7 : UInt32) + 2 = 8)), .false),
      (← `(decide ((7 : Int) - 9 = -2)), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let (short,s) := session.eval e 1
    unless short == .undef do throwError "expected fuel exhaustion"
    let (answer,t) := s.eval e
    unless answer == expected && evaluate env e == expected do
      throwError "wrong primitive result after fuel exhaustion for {e}"
    session := t
  let savedCount := session.state.val.decls.size
  let (invalid,next) := session.eval (mkRawNatLit 0)
  unless invalid == .undef && next.state.val.decls.size == savedCount do
    throwError "expected failed compilation to preserve the table"
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(decide (2+3 = 5))) none)
  unless (next.eval e).1 == .true do throwError "could not continue after a failed compilation"

-- Each proposition produces a different specialization of the same instance.
set_option maxHeartbeats 2000000 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let mut session := Session.empty env
  for i in [:48] do
    let n := quote i
    let term ← `(decide (1 ≤ $n ∧ $n ≤ 48 → $n + 1 ≤ 49))
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let (result,s) := session.eval e
    unless result == .true do throwError "wrong implication result for {i}"
    session := s
  for (_,entries) in session.state.val.bodies.calls do
    unless entries.length ≤ 16 do throwError "retained {entries.length} specializations"

def tagStep (x : Nat) (t : Tag) :=
  match t with
  | .a => x+3
  | .b => x+4
  | .j => x+5
  | _ => x+7

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([Tag.j, .a, .g, .j, .d, .b].foldl tagStep 0 = 31))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile a mixed tag table"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && (run (freeze p state)).answer == .true &&
      Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "wrong branch in a tag table with a repeated default"

inductive Tree where
  | leaf (n : Nat)
  | node (xs : List Tree)

structure Packet where
  data : List Tree

def tagWith {α : Type} (x : α) (_ : Nat) := x

def relay {α : Type} (b : Bool) (x y : α) : α :=
  if b then tagWith x (1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 9 + 10)
  else y

def pick (b : Bool) : Packet :=
  relay b ⟨[.leaf 3]⟩ ⟨[.node [], .leaf 4]⟩

def byTag (tag : Tag) : Packet :=
  match tag with
  | .a => ⟨[.leaf 1]⟩ | .b => ⟨[.leaf 2]⟩ | .c => ⟨[.leaf 3]⟩
  | .d => ⟨[.leaf 4]⟩ | .e => ⟨[.leaf 5]⟩ | .f => ⟨[.leaf 6]⟩
  | .g => ⟨[.leaf 7]⟩ | .h => ⟨[.leaf 8]⟩ | .i => ⟨[.leaf 9]⟩
  | .j => ⟨[.node [], .leaf 10]⟩

def choosePacket (b : Bool) (x : Nat) : Packet :=
  if b then ⟨[.leaf (x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12))]⟩
  else ⟨[.node [], .leaf (x + (4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12))]⟩

run_cmd liftTermElabM do
  for (term,expected) in [
      (← `(decide ((pick true).data.length = 1)), LBool.true),
      (← `(decide ((pick false).data.length = 1)), .false),
      (← `(decide ((byTag .a).data.length = 1)), .true),
      (← `(decide ((byTag .j).data.length = 1)), .false),
      (← `(decide (tags.foldl (fun x t => x + (byTag t).data.length) 0 = 12)), .true),
      (← `(decide ((choosePacket true 2).data.length = 1)), LBool.true),
      (← `(decide ((choosePacket false 2).data.length = 1)), .false)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "incorrect nested list layout for {e}"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

def bounded (x : Nat) : Nat := if h : x < 8 then (⟨x,h⟩ : Fin 8).val + 1 else x

def equalItems (x y : Option Nat) : Bool :=
  match x, y with
  | some a, some b => a + 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 == b
  | none, none => true
  | _, _ => false

def boundedIndex (x : Option Nat) : Fin (x.getD 0 + 1) :=
  match x with
  | none => ⟨0,Nat.lt_succ_self 0⟩
  | some n => ⟨n,Nat.lt_succ_self n⟩

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo dependent) := env.find? ``boundedIndex | throwError "expected a definition"
  unless (callbackTarget env dependent.value.getLambdaBody).isNone do
    throwError "extracted a target from a dependent motive"
  let some (.defnInfo d) := env.find? ``equalItems | throwError "expected a definition"
  let body := d.value.getLambdaBody
  let arg := Refinement.Slot.value (.option .nat)
  let some out := conditionalBody (env := env) (fun _ _ _ => none)
      [arg,arg] body (Deferred.start env #[])
    | throwError "compiled an unopened matcher, depth {body.data.approxDepth.toNat}"
  unless out.code matches .block .. do throwError "expected a suspended matcher"
  for (term,expected) in [
      (← `(equalItems (some 6) (some 42)), LBool.true),
      (← `(equalItems none (some 42)), .false),
      (← `(equalItems none none), .true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "incorrect matcher for {e}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let some (.defnInfo d) := env.find? ``bounded | throwError "expected a definition"
  let body := d.value.getLambdaBody
  let some out := conditionalBody (env := env) (fun _ _ _ => none)
      [.value .nat] body (Deferred.start env #[])
    | throwError "lowered the body of a cold conditional, depth {body.data.approxDepth.toNat}"
  unless out.code matches .block .. do throwError "expected a suspended conditional"
  for term in [← `(decide (bounded 2 = 3)), ← `(decide (bounded 10 = 10))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    unless (execute r.val defaultFuel false).1.answer == .true &&
        Spec.evalBool (.kernel env) e 30000 == .true do throwError "incorrect conditional for {e}"

def namedArm (x y : Nat) := (x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12), y)

def smallCall (b : Bool) (x y : Nat) :=
  if b then (x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11), y)
  else namedArm x y

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [← `(decide ((smallCall true 2 4).1 = 65)),
               ← `(decide ((smallCall false 2 4).1 = 77))] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    unless r.val.decls.any (fun d => match d.op with
        | .pending _ original _ => original.isAppOf ``namedArm
        | _ => false) do
      throwError "eagerly compiled the large definition behind a variable-only call"
    unless (execute r.val defaultFuel false).1.answer == .true &&
        Spec.evalBool (.kernel env) e 30000 == .true do throwError "incorrect arm for {e}"

def boundedDifference (x : Nat) : Int :=
  if x < 42 then (42 : Int) - x else (x : Int) - 42

def offsetResult (x : Int) : Nat := (x + 2).toNat

def adjusted (b : Bool) (x : Nat) :=
  if b then offsetResult (boundedDifference x) else x

def packed (b : Bool) (x : Nat) :=
  if b then UInt32.ofNat (offsetResult (boundedDifference x)) else UInt32.ofNat x

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, loaded) in [
      (← `(decide (adjusted false 12 = 12)), false),
      (← `(decide (adjusted true 12 = 32)), true),
      (← `(decide (packed false 15 = 15)), false),
      (← `(decide (packed true 15 = 29)), true)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile {e}"
    unless p.decls.any (fun d => match d.op with
        | .pending _ original _ => original.isAppOf ``offsetResult ||
            (original.isAppOf ``UInt32.ofNat && original.appArg!.isAppOf ``offsetResult)
        | _ => false) do logError m!"eagerly compiled the composed call in {e}"
    let (result,state) := execute p defaultFuel false
    unless result.answer == .true && (run (freeze p state)).answer == .true &&
        Spec.evalBool (.kernel env) e 30000 == .true && (state.blocks.size != 0) == loaded do
      logError m!"incorrect conditional for {e}"

def chooseLarge (b : Bool) (x : Nat) :=
  if b then dispatch .a (x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12))
  else dispatch .b (x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12))

run_cmd liftTermElabM do
  for term in [← `(decide (chooseLarge true 2 = 79)), ← `(decide (chooseLarge false 2 = 81))] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let (result, state) := execute r.val defaultFuel false
    unless result.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
      throwError "incorrect conditional for {e}"
    unless state.blocks.size > 0 && state.blocks.size < (state.decls.filter (·.op matches .pending ..)).size do
      throwError "expected cold branch for {e}"
    unless (run (freeze r.val state)).answer == .true do throwError "replay differs"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean
run_cmd do
  let env := (← getEnv).toKernelEnv
  let ds := Array.replicate 10000 (default : Decl)
  let start := Deferred.start env ds
  unless start.rev.isEmpty && start.size == ds.size do throwError "copied the loaded declarations"
  unless (start.push default).toArray.size == ds.size + 1 do throwError "invalid declaration index"
  let s : Lean.Kernel.VM.Table := {decls := ds}
  let x := Deferred.piece (env := env) (fun _ _ _ => none) s 1
  unless x.extra.size == 1 && (x.extra[0]!.op matches .unknown) do
    throwError "a missing block should contribute just its unavailable declaration"
  let t := Deferred.load (env := env) (fun _ _ _ => none) 1 0 (mkConst ``Nat) 0 s
  unless t.decls.size == ds.size+1 && (t.blocks[1]? matches some (Lean.Kernel.VM.Code.call 10000 #[])) do
    throwError "incorrect index after appending the block"
end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

def shared (x : Nat) := if x == 0 then 100 else (x+1)*(x+2)

def twice (t : Tag) (x : Nat) : Nat :=
  match t with
  | .a => shared (x+1) | .b => shared (x+2)
  | .c => shared (x+3) | .d => shared (x+4)
  | .e => shared (x+5) | .f => shared (x+6)
  | .g => shared (x+7) | .h => shared (x+8)
  | .i => shared (x+9) | .j => shared (x+10)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (tags.foldl (fun x t => x + twice t 0) 0 = 576))) none)
  let some r := compile env e 1024 | throwError "could not compile {e}"
  let (result,state) := execute r.val defaultFuel false
  let count := (state.decls.filter (·.name == ``shared)).size
  unless result.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do throwError "wrong sum"
  unless state.blocks.size ≥ 10 && count == 1 do
    throwError "expected one shared declaration for {state.blocks.size} loads, got {count}"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean
run_cmd do
  let env := (← getEnv).toKernelEnv
  let initial := Deferred.start env #[]
  let e := mkConst ``List.nil [.zero]
  if (Deferred.suspend [] e (.chunk .bottom) initial).isSome then
    throwError "a list of unknown element type needs branch inference"
  unless (Deferred.suspend [] e (.chunk .nat) initial).isSome do
    throwError "known element type should permit suspension"
end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

structure Stamp where
  n : Nat
  valid : Bool

def branchRecord (x : Nat) : Stamp :=
  if x < 20 then ⟨x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12),true⟩
  else ⟨x + (4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13),false⟩

def through (b : Bool) (x : Nat) : Bool :=
  if b then (branchRecord (x + (0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0))).valid
  else (branchRecord (x + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))).valid

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for term in [← `(through true 1), ← `(through false 20)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some r := compile env e 1024 | throwError "could not compile {e}"
    let (result,state) := execute r.val defaultFuel false
    unless result.answer != .undef && Spec.evalBool (.kernel env) e 30000 == result.answer do
      throwError "incorrect record comparison"
    unless state.signatures.size > 0 do throwError "lost layout across branch loads"
end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

def initial (x : Nat) : Nat :=
  shared x + tags.foldl (fun n t => n + twice t x) 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(decide (initial 0 = 676))) none)
  let some r := compile env e 1024 | throwError "could not compile {e}"
  let count := fun (ds : Array Decl) => (ds.filter (·.name == ``shared)).size
  let (result,state) := execute r.val defaultFuel false
  unless result.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do throwError "wrong sum"
  unless count r.val.decls == 1 && state.blocks.size ≥ 10 && count state.decls == 1 do
    throwError "duplicated shared across loads, initially {count r.val.decls}, finally {count state.decls}"
end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

def nextOffset (t : Tag) (x : Nat) := offset t x + 1
def shiftedOffset (t : Tag) (x : Nat) := nextOffset t x + 2
def otherOffset (t : Tag) (x : Nat) := shiftedOffset t x + 3

-- Uses of offset occur at different depths of suspended switches.
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (tags.foldl (fun x t => offset t x + otherOffset t x + dispatch t x) 0 > 0))) none)
  let some r := compile env e 1024 | throwError "could not compile {e}"
  let count := fun (ds : Array Decl) => (ds.filter (·.name == ``offset)).size
  let (result,state) := execute r.val defaultFuel false
  unless result.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do throwError "wrong sum"
  unless count r.val.decls == 1 && state.blocks.size ≥ 20 && count state.decls == 1 do
    throwError "compiled offset {count r.val.decls} then {count state.decls} times in {state.blocks.size} loads"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

def selectFn (t : Tag) : Nat → Nat :=
  match t with
  | .a => (· + 1) | .b => (· + 2) | .c => (· + 3) | .d => (· + 4)
  | .e => (· + 5) | .f => (· + 6) | .g => (· + 7) | .h => (· + 8)
  | .i => (· + 9) | .j => (· + 10)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (tags.foldl (fun x t => selectFn t x) 0 = 56))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile selected function"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "wrong result for the selected function"
  unless state.blocks.size == 10 do
    throwError "compiled functions before selecting their arms ({state.blocks.size} blocks)"

noncomputable def applied (t : Tag) (a b : Nat) : Nat :=
  Tag.rec (motive := fun _ => Nat → (fun _ : Tag => Nat → Nat) t)
    (fun x y => x+y) (fun x y => x*y) (fun x y => x-y) (fun x y => x/y) (fun x y => x%y)
    (fun x y => x+y) (fun x y => x*y) (fun x y => x-y) (fun x y => x/y) (fun x y => x%y) t a b

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide (tags.all (fun t => applied t 5 7 < 36) = true))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile application"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "wrong result for nested motive"
  unless state.blocks.size ≥ 5 do throwError "loaded {state.blocks.size} arms"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let term ← `(fun x : Nat =>
    if x < 8 then x + (3 + 4 + 5 + 6 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16)
    else x + 1)
  let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
  let some x := lower (env := env) {nums := numerals env, dec := decisions env} 1024 [] e .empty
    | throwError "could not compile lambda"
  unless x.code matches .lam 1 (.block ..) _ do
    throwError "compiled the condition before a call"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

inductive Payload where
  | none | unary (x : Nat) | p (b : Bool) (x : Nat)
  | a | b | c | d | tail (x y : Nat)

def weight : Payload → Nat
  | .none => 1
  | .unary x => x
  | .p b x => if b then x else 1
  | .tail x y => x+y
  | _ => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([Payload.none, .unary 8, .p true 2, .a, .b, .c, .d, .tail 3 4, .p false 5].foldl
      (fun x p => x + weight p) 0 = 19))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile payload match"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "selected the wrong constructor payload"
  let pending := p.decls.zipIdx.filterMap fun (d,i) => match d.op with
    | .pending _ original (some input) =>
      if (input.prepare i original).any (· != original) then some (input.slots i).length else none
    | _ => none
  unless pending.size == 8 && pending[0]! + 2 == pending[2]! &&
      pending[1]! + 1 == pending[7]! && state.blocks.size ≥ 4 do
    throwError "missing constructor fields {pending}"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([Payload.p true 2, .none, .tail 3 4, .unary 8, .p false 5].foldl
      (fun x p => x + weight p) 0 = 18))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile sparse payload match"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .false && Spec.evalBool (.kernel env) e 30000 == .false do
    throwError "selected the wrong sparse constructor payload"
  let n : Nat := p.decls.foldl (fun n d => if d.op matches .pending .. then n+1 else n) 0
  unless n == 4 && state.blocks.size ≥ 4 do
    throwError "unexpected number of sparse blocks {n}"

inductive Choice4 where
  | none | unary (x : Nat) | both (x y : Nat) | last

def score : Choice4 → Nat
  | .none => 1
  | .unary x => x
  | .both x y => (x + y) * 2 + 1
  | .last => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([Choice4.none, .both 3 4, .last, .unary 2].foldl
      (fun x p => x + score p) 0 = 18))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile four-way match"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "selected the wrong field"
  let count : Nat := p.decls.foldl (fun n d => if d.op matches .pending .. then n+1 else n) 0
  unless count == 1 && state.blocks.size == 1 do
    throwError "expected to defer the arithmetic branch, got {count} blocks, loaded {state.blocks.size}"

inductive PairTag where
  | left | right

def advance (t : PairTag) (x : Nat) :=
  match t with
  | .left => x+1
  | .right => x+2

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([PairTag.left, .right].foldl (fun x t => advance t x) 0 = 3))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile two-way match"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && state.blocks.isEmpty do
    throwError "expected two small branches in the enclosing block"

inductive Path where
  | a | b | c | d | e | f | g | next (p : Path)

def cost (p : Path) : Nat :=
  match p with
  | .next _ => 1
  | _ => 0

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([Path.next .a, .b].foldl (fun x p => x + cost p) 0 = 1))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile a recursive type"
  unless (run p).answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "wrong result for a match on a recursive type"
  if p.decls.zipIdx.any (fun (d,i) => match d.op with
      | .pending _ original (some input) =>
        (input.prepare i original).any (fun b => b != original)
      | _ => false) then
    throwError "delayed rule selection for a recursive type"

def rotate (t : PairTag) (x : Nat) :=
  match t with
  | .left => x+1
  | .right => x + (3+4+5+6+7+8+9+10+11+12+13+14+15)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize
    (← `(decide ([PairTag.left, .right].foldl (fun x t => rotate t x) 0 = 118))) none)
  let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile application"
  let (r,state) := execute p defaultFuel false
  unless r.answer == .true && Spec.evalBool (.kernel env) e 30000 == .true do
    throwError "wrong result for two-way match"
  unless state.blocks.size > 0 do throwError "compiled both arms eagerly"
  unless p.decls.zipIdx.any (fun (d,i) => match d.op with
      | .pending _ original (some input) =>
        (input.prepare i original).any (· != original)
      | _ => false) do
    throwError "expected to defer rule selection for the large two-way match"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Refinement

run_cmd do
  let env := (← getEnv).toKernelEnv
  let slots : List Slot := [.value .nat, .knownType (Kernel.VM.Spec.term (mkConst ``Nat)), .ignored, .value .bool]
  let start := Deferred.start env #[]
  let some out := Deferred.suspend slots (.bvar 0) .nat start
    | throwError "could not suspend a block with a type parameter"
  let decls := out.decls.toArray
  let some (_, _, input) := Deferred.task decls 0 | throwError "missing block"
  unless slots = (show List Slot from input.slots 0) do throwError "changed a slot while suspending"
  let s : Lean.Kernel.VM.Table := {decls}
  let x := Deferred.piece (env := env) (lower {nums := none, dec := none} 100) s 0
  unless x.extra.isEmpty && (x.body matches .var 3) do
    throwError "changed the argument index while loading"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Refinement

run_cmd do
  let env := (← getEnv).toKernelEnv
  let start := Deferred.start env #[]
  for prepared in [some (mkRawNatLit 17), none] do
    let some out := Deferred.delay [] (mkRawNatLit 11) .nat start (fun _ => prepared)
      | throwError "could not suspend a branch"
    let s : Lean.Kernel.VM.Table := {decls := out.decls.toArray}
    let x := Deferred.piece (env := env) (lower {nums := none, dec := none} 100) s 0
    match prepared with
    | some _ =>
      unless x.extra.isEmpty && (x.body matches .lit (.natVal 17)) do
        throwError "loaded the original expression instead of the selected branch"
    | none =>
      unless x.extra.size == 1 && (x.extra[0]!.op matches .unknown) do
        throwError "accepted an unresolved branch"

end Lean.Kernel.VM.Core.DeferredTests

namespace Lean.Kernel.VM.Core.DeferredTests
open Lean Meta Elab Command

structure Note where
  text : String

structure Message (α : Type) where
  context : α
  text : String

def text (b : Bool) : String := if b then "a" else "b"

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term,expected) in [(← `(decide ((Note.mk (text true)).text = "a")),LBool.true),
      (← `(decide ((Note.mk (text false)).text = "a")),.false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile note"
    let (answer,_) := execute p defaultFuel false
    unless answer.answer == expected && Spec.evalBool (.kernel env) e 30000 == expected do
      throwError "wrong text result"
  let lib := { nums := numerals env, dec := decisions env : Library env }
  let field := mkApp (mkConst ``text) (mkConst ``Bool.true)
  let note := mkApp (mkConst ``Note.mk) field
  let msg := mkApp3 (mkConst ``Message.mk) (mkConst ``Bool) (mkConst ``Bool.false) field
  for arg in [note,msg] do
    let some out := lower lib 1024 [] arg .empty
      | throwError "could not compile note constructor"
    unless out.decls.toArray.any fun d => match d.op with
        | .pending _ e _ => e == field
        | _ => false do
      throwError "compiled string argument eagerly"

run_cmd do
  let env := (← getEnv).toKernelEnv
  let ds := Deferred.start env #[]
  let first := ds.boolean true
  let second := (Deferred.start env first.table.toArray first.table.published).boolean false
  let next := Deferred.start env second.table.toArray second.table.published
  let again := next.boolean true
  let other := again.table.boolean false
  unless first.id == again.id && second.id == other.id && first.id != second.id &&
      other.table.size == 2 do
    throwError "a deferred branch duplicated a Boolean constructor"

run_cmd do
  for frozen in [true, false] do
    let table : Lean.Kernel.VM.Table := { blocks := (∅ : Std.HashMap Nat Code) |>.insert 4 .erased |>.insert 6 (.var 12) }
    let p : Program := {
      decls := #[]
      main := .erased
      fields? := fun _ _ => none
      state := if frozen then { table with frozen := true } else {}
      load := fun _ _ _ _ s => s }
    let s : Store := { state := if frozen then {} else table, left := 7 }
    let (a, s) := readBlock p 4 s
    let (b, s) := readBlock p 6 s
    unless (a matches some .erased) && (b matches some (.var 12)) && s.left == 7 do
      throwError "incorrect cached block"
    let (miss, s) := readBlock p 5 s
    unless miss.isNone && s.left == (if frozen then 7 else 0) do
      throwError "incorrect missing block"

-- A dependent branch can be deferred before substituting the proof.
set_option maxHeartbeats 0 in
run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for i in [0,1] do
    let j := quote i
    let term ← `(if h : $j < (#[0] : Array Nat).size then
        Nat.beq (#[0][$j]'h + 1 + 2 + 3 + 4 + 5 + 6 + 7) 28
      else false)
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let some ⟨p,_⟩ := compile env e 1024 | throwError "could not compile {e}"
    unless p.decls.any (fun d => match d.op with
      | .pending _ (.app (.lam ..) x) _ => x.isAppOf ``Decidable.reflects_decide
      | _ => false) do throwError "substituted the proof before deferring the arm"
    let (r,state) := execute p defaultFuel false
    unless r.answer == (if i == 0 then LBool.true else .false) &&
        r.answer == (run (freeze p state)).answer &&
        r.answer == Spec.evalBool (.kernel env) e 30000 do
      throwError "wrong result of dependent conditional for {i}"

end Lean.Kernel.VM.Core.DeferredTests
