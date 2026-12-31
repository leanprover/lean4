module
meta import Lean
meta import all Lean.Kernel.VM.Core
meta import all Lean.Kernel.VM.Core.Join
meta import all Lean.Kernel.VM.Refinement.Nat
meta import all Lean.Kernel.VM.InputSlot

/-! Structural recursion over uniform and indexed inductives with varied field orders. -/

namespace Lean.Kernel.VM.Core.FamilyTests
open Lean Meta Elab Command

inductive VectorI (α : Type) : Nat → Type where
  | nil : VectorI α 0
  | cons {n : Nat} (x : α) (xs : VectorI α n) : VectorI α (n+1)

def total : {n : Nat} → VectorI Nat n → Nat
  | _, .nil => 0
  | _, .cons x xs => x + total xs

def weighted : {n : Nat} → VectorI Nat n → Nat
  | _, .nil => 0
  | _, .cons (n := i) x xs => x * (i+1) + weighted xs

def totalFrom : {n : Nat} → VectorI Nat n → Nat → Nat
  | _, .nil, a => a
  | _, .cons x xs, a => totalFrom xs (a+x)

inductive IndexedTree : Nat → Type where
  | leaf (n : Nat) : IndexedTree 0
  | fork {i j : Nat} (a : IndexedTree i) (b : IndexedTree j) : IndexedTree (i+j+1)

def treeTotal : {n : Nat} → IndexedTree n → Nat
  | _, .leaf n => n
  | _, .fork a b => treeTotal a + treeTotal b

inductive Flagged : Bool → Type where
  | empty : Flagged true
  | full {b : Bool} (k : Nat) (xs : Flagged b) : Flagged false

def value : {b : Bool} → Flagged b → Nat
  | _, .empty => 0
  | _, .full k xs => k + value xs

opaque opaqueNat : Nat := 7

def skipBase : {n : Nat} → VectorI Nat n → Nat
  | _, .nil => opaqueNat
  | _, .cons 0 _ => 41
  | _, .cons x xs => x + skipBase xs

inductive Trace (start : Nat) : Nat → Nat → Type where
  | done : Trace start start 0
  | step {value depth : Nat} (inc : Nat) (prev : Trace start value depth) :
      Trace start (value+inc) (depth+1)

def traceValue {start : Nat} : {v d : Nat} → Trace start v d → Nat
  | _, _, .done => start
  | _, _, .step n t => traceValue t + n

def advance (s a : Nat) :=
  traceValue (.step 3 (.step a (Trace.done (start := s))))

inductive Offset (base : Nat) : Nat → Type where
  | bottom : Offset base base
  | up {i} (x : Offset base i) : Offset base (i+1)

def offsetValue {base : Nat} : {v : Nat} → Offset base v → Nat
  | _, .bottom => base
  | _, .up x => offsetValue x + 1

inductive Ladder (step : Nat) : Nat → Bool → Nat → Type where
  | start : Ladder step 0 true step
  | extend {x b y} (p : Ladder step x b y) : Ladder step (x+1) (!b) (y+step)

def distance {step : Nat} : {x : Nat} → {b : Bool} → {y : Nat} → Ladder step x b y → Nat
  | _, _, _, .start => step
  | _, _, _, .extend x => distance x + step

def testParam (p q : Nat) :=
  distance (.extend (.extend (Ladder.start (step := p+q))))

inductive Bunch (base : Nat) : Nat → Nat → Type where
  | atom (n : Nat) : Bunch base base n
  | join {i j a b} (l : Bunch base i a) (r : Bunch base j b) : Bunch base (i+j) (a+b)

def tally {base : Nat} : {x y : Nat} → Bunch base x y → Nat
  | _, _, .atom a => a
  | _, _, .join l r => tally l + tally r

inductive Roles (step : Nat) : Nat → Type where
  | start : Roles step 0
  | advance {n} (x : Roles step n) : Roles step (let t := n+1; t+step)
  | fold {n} (x : Roles step n) : Roles step ([n].foldl (fun s i => s+i+step+n) 0)

def depth {step} : {n : Nat} → Roles step n → Nat
  | _, .start => 0
  | _, .advance t => depth t + 1
  | _, .fold t => depth t + 2

def roleScore (s : Nat) := depth (.fold (.advance (Roles.start (step := s))))

open Refinement in
run_cmd do
  let ok := ScalarType.choice .nat (.choice .int .bool)
  let collision := ScalarType.choice .nat (.wrap Wrapper.fin .nat)
  let b := ScalarType.choice .bool (.record ``Bool.true 1 .nil)
  let repeated := (List.range 90).foldl (fun x _ => .choice x x) ok
  unless (Widen.common .nat ok).isSome && (Widen.common ok .int).isSome &&
      (Widen.common .bytes ok).isNone && (Widen.common .nat collision).isNone &&
      (Widen.scalarChoice .nat collision).isNone && (Widen.scalarChoice .bool b).isNone &&
      (Widen.scalarChoice .nat repeated).isNone do
    throwError "incorrect runtime tag eligibility"

inductive Tag where | num | truth | integer | text | bytes

def Denote : Tag → Type
  | .num => Nat
  | .truth => Bool
  | .integer => Int
  | .text => String
  | .bytes => ByteArray

inductive SyntaxI : Tag → Type where
  | num (x : Nat) : SyntaxI .num
  | integer (x : Int) : SyntaxI .integer
  | text (s : String) : SyntaxI .text
  | encode (s : SyntaxI .text) : SyntaxI .bytes
  | size (s : SyntaxI .bytes) : SyntaxI .num
  | neg (x : SyntaxI .integer) : SyntaxI .integer
  | inc (x : SyntaxI .integer) : SyntaxI .integer
  | guarded (flag : SyntaxI .truth) (x : SyntaxI .num) : SyntaxI .num
  | truth (x : Bool) : SyntaxI .truth
  | plus (x y : SyntaxI .num) : SyntaxI .num
  | cond {t} (x : SyntaxI .truth) (a b : SyntaxI t) : SyntaxI t

def interp : {t : Tag} → SyntaxI t → Denote t
  | _, .num n => n
  | _, .integer z => z
  | _, .text s => s
  | _, .encode s => String.toUTF8 (interp s)
  | _, .size s => ByteArray.size (interp s)
  | _, .neg z => Int.neg (interp z)
  | _, .inc z => Int.add (interp z) 1
  | _, .guarded b x => cond (interp b) (0 : Nat) (interp x)
  | _, .truth b => b
  | _, .plus a b => Nat.add (interp a) (interp b)
  | _, .cond x a b => cond (interp x) (interp a) (interp b)

def sumExample : SyntaxI .num := SyntaxI.cond (.truth true) (.plus (.num 4) (.num 7)) (.num 6)
def testFlag := SyntaxI.cond (.truth true) (.truth false) (.truth true)

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  for (term, expected) in [
      (← `(Nat.beq (interp sumExample) 11), LBool.true),
      (← `(Nat.beq (interp (.guarded (.truth true) sumExample)) 0), .true),
      (← `(Nat.beq (interp (.guarded (.truth false) sumExample)) 0), .false),
      (← `(Nat.succ (interp sumExample) == 12), .true),
      (← `(decide ((show Int from interp (.inc (.neg (.integer 3)))) = -2)), .true),
      (← `(String.utf8ByteSize (interp (.text "α")) == 2), .true),
      (← `(Nat.beq (String.casesOn (motive := fun _ => Nat) (interp (.text "α"))
          (fun b _ => b.size)) 2), .true),
      (← `(Nat.beq (ByteArray.casesOn (motive := fun _ => Nat) (interp (.encode (.text "α")))
          (fun a => a.size)) 1), .false),
      (← `(Nat.beq (interp (.size (.encode (.text "α")))) 1), .false),
      (← `(decide ((String.toUTF8 (interp (.text "α"))).size = 2)), .true),
      (← `(interp testFlag), .false),
      (← `(Bool.not (interp testFlag)), .true),
      (← `(Bool.and (interp testFlag) true), .false)] do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    let ref := Spec.evalBool (.kernel env) e 10000
    for enabled in [true,false] do
      let session := Session.empty env {specializeLoops := enabled, specializeScalars := enabled}
      let (answer,_) := session.eval e 900
      unless answer == expected && ref == expected do
        logError m!"got {answer}, expected {ref} for {e}, specializations enabled = {enabled}"
  -- A malformed consumer must not reinterpret a value with a different tag.
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(interp testFlag)) none)
  let wrong := mkApp2 (mkConst ``Nat.beq) e (mkRawNatLit 0)
  unless (compile env wrong 900).isSome do logError "expected a runtime tag check"
  unless evaluate env wrong 900 == .undef do logError "a Boolean passed the Nat check"

inductive Cell where
  | none
  | atom (n : Nat)
  | link (a : Cell)
  deriving BEq

def sum : Cell → Nat
  | .none => 0
  | .atom n => n
  | .link c => sum c + 1

inductive Box where
  | done
  | left (x : Box) (a : Nat)
  | right (b : Nat) (x : Box)

def walk : Box → Nat → Nat
  | .done, n => n
  | .left x a, n => walk x (n+a)
  | .right b x, n => walk x (2*n+b)

inductive Branch where
  | tip
  | fork (left : Branch) (n : Nat) (right : Branch)

def fold : Branch → Nat
  | .tip => 0
  | .fork l n r => fold l + n + 2 * fold r

def push : Branch → Branch
  | .tip => .fork .tip 1 .tip
  | .fork l n r => .fork (push l) n r

run_cmd liftTermElabM do
  let env := (← getEnv).toKernelEnv
  let e ← instantiateMVars (← Term.elabTermAndSynthesize (← `(fold (push (push .tip)) == 2)) none)
  let some p := compile env e 512 | throwError "could not compile {e}"
  let count := (p.val.decls.filter (·.name == ``push)).size
  unless count == 1 do logError m!"compiled {count} bodies for the same recursive function"
  unless evaluate env e == .true && Spec.evalBool (.kernel env) e 10000 == .true do
    logError m!"incorrect result for {e}"

inductive Leaves where
  | leaf (n : Nat)
  | fork (left right : Leaves)

def gather : Leaves → List Nat → List Nat
  | .leaf n, acc => n :: acc
  | .fork l r, acc => gather l (gather r acc)

noncomputable def explicitGather (t : Leaves) : List Nat → List Nat :=
  Leaves.brecOn (motive := fun _ => List Nat → List Nat) t fun u h acc =>
    match u, h with
    | .leaf n, _ => n :: acc
    | .fork _ _, h => h.1.1 (h.2.1 acc)

inductive Mixed where
  | num (n : Nat)
  | unary (x : Mixed)
  | plus (x y : Mixed)
  | times (x : Mixed) (n : Nat) (y : Mixed)
  deriving BEq

def score : Mixed → Nat
  | .num n => n
  | .unary t => score t + 1
  | .plus x y => score x + score y
  | .times x n y => score x * n + score y

def sample : Mixed := .unary (.times (.plus (.num 1) (.num 2)) 3 (.unary (.num 1)))

inductive Form where
  | atom (n : Nat)
  | next (f : Form)
  | and (l r : Form)
  | branching (cond yes no : Form)
  deriving BEq

def pair : Form := .and (.atom 1) (.next (.atom 2))

inductive Payload where
  | plain (ns : List Nat)
  | link (a : Payload)
  | pair (a b : Payload)
  deriving BEq, ReflBEq, LawfulBEq

instance : DecidableEq Payload := instDecidableEqOfLawfulBEq

inductive Wrapped where
  | empty
  | node (p : Payload)
  deriving DecidableEq

def one : Payload := .pair (.plain [1]) (.link (.plain [2]))

-- The derived comparison uses a constructor index and casts the selected minor.
inductive Large where
  | num (k : Nat)
  | next (k : Nat) (e : Large)
  | a | b | c | d | e | f | g
  | plus (x y : Large)
  deriving BEq

def composite : Large := .plus (.next 3 .a) (.plus .b (.num 7))

-- The generated minor projects both the histories and the recursive
-- results with PProd.fst. A constructor fixes the boundary between them.
mutual
  def firstScore : Form → Nat
    | .atom n => n
    | .next x => secondScore x
    | .and x y => firstScore x + secondScore y
    | .branching x y z => firstScore x + 2 * firstScore y + 3 * firstScore z
  def secondScore : Form → Nat
    | .atom n => n+10
    | .next x => firstScore x
    | .and x y => secondScore x + firstScore y
    | .branching x y z => secondScore x + 2 * secondScore y + 3 * secondScore z
end

mutual
  def distantA : Cell → Nat
    | .link (.link r) => distantB r
    | .atom n => n
    | _ => 0
  def distantB : Cell → Nat
    | .link (.link r) => distantA r
    | .atom n => n+10
    | _ => 1
end

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `(total .nil == 0), LBool.true),
      (← `(advance 5 7 == 15), .true),
      (← `(advance 7 11 == 19), .false),
      (← `(offsetValue (.up (.up (Offset.bottom (base := 8)))) == 10), .true),
      (← `(testParam 5 7 == 36), .true),
      (← `(testParam 2 3 == 9), .false),
      (← `(roleScore 7 == 3), .true),
      (← `(roleScore 3 == 2), .false),
      (← `(tally (Bunch.join (base := 2) (.atom 1) (.join (.atom 2) (.atom 3))) == 6), .true),
      (← `(total (.cons 4 .nil) == 4), .true),
      (← `(total (.cons 4 (.cons 5 .nil)) == 4), .false),
      (← `(weighted (.cons 4 (.cons 5 .nil)) == 13), .true),
      (← `(totalFrom (.cons 4 (.cons 5 .nil)) 2 == 11), .true),
      (← `(treeTotal (.fork (.leaf 2) (.leaf 3)) == 5), .true),
      (← `(treeTotal (.fork (.leaf 2) (.fork (.leaf 4) (.leaf 5))) == 12), .false),
      (← `(value (.full 2 (.full 1 .empty)) == 3), .true),
      (← `(skipBase (.cons 2 (.cons 0 .nil)) == 43), .true),
      (← `(skipBase (.cons 2 .nil) == 9), .undef),
      (← `(distantB (.link (.link (.atom 3))) == 3), LBool.true),
      (← `(distantA (.link (.link (.atom 3))) == 3), .false),
      (← `(firstScore (.next (.atom 1)) == 11), .true),
      (← `(secondScore (.next (.atom 1)) == 1), .true),
      (← `(firstScore (.and (.atom 2) (.atom 3)) == 15), .true),
      (← `(secondScore (.and (.atom 2) (.atom 3)) == 5), .false),
      (← `(firstScore (.branching (.atom 1) (.atom 2) (.atom 3)) == 14), .true),
      (← `(secondScore (.branching (.atom 1) (.atom 2) (.atom 3)) == 74), .true),
      (← `(composite == composite), LBool.true),
      (← `(composite == Large.plus (.next 3 .a) (.plus .b (.num 8))), .false),
      (← `(composite == Large.plus (.next 3 .c) (.plus .b (.num 7))), .false),
      (← `(Large.next 1 .d == Large.next 2 .d), .false),
      (← `(decide (Wrapped.node one = Wrapped.node one)), LBool.true),
      (← `(decide (Wrapped.node one = Wrapped.node (.plain [1]))), .false),
      (← `(one == one), LBool.true),
      (← `(one == Payload.pair (.plain [2]) (.link (.plain [2]))), .false),
      (← `(pair == pair), LBool.true),
      (← `(pair == Form.and (.atom 1) (.next (.atom 3))), .false),
      (← `(pair == Form.and (.atom 0) (.next (.atom 2))), .false),
      (← `(score sample == 12), LBool.true),
      (← `(score sample == 11), .false),
      (← `(sample == sample), .true),
      (← `(sample == Mixed.unary (.times (.plus (.num 1) (.num 4)) 3 (.unary (.num 1)))), .false),
      (← `(sample == Mixed.unary (.times (.plus (.num 1) (.num 2)) 3 (.unary (.num 0)))), .false),
      (← `(sum (.link (.link (.atom 7))) == 9), LBool.true),
      (← `(fold (.fork (.fork .tip 3 .tip) 2 (.fork .tip 4 .tip)) == 13), .true),
      (← `(fold (.fork (.fork .tip 3 .tip) 2 (.fork .tip 4 .tip)) == 12), .false),
      (← `(gather (.fork (.leaf 3) (.leaf 4)) [] == [3,4]), .true),
      (← `(gather (.fork (.leaf 3) (.leaf 4)) [7] == [4,3,7]), .false),
      (← `(explicitGather (.fork (.leaf 3) (.leaf 4)) [] == [3,4]), .true),
      (← `(explicitGather (.fork (.leaf 3) (.leaf 4)) [7] == [4,3,7]), .false),
      (← `(sum (.link .none) == 0), .false),
      (← `(Cell.link (.atom 2) == .link (.atom 2)), .true),
      (← `(Cell.link (.atom 2) == .link .none), .false),
      (← `(walk (.left (.right 3 .done) 5) 1 == 15), .true),
      (← `(walk (.right 3 (.left .done 5)) 1 == 15), .false)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e} for {e}"

-- Recursive positions are nonadjacent, and a single family mixes arities.
inductive ExprTree where
  | num (n : Nat)
  | wrap (x : ExprTree)
  | fork (x : ExprTree) (a : Nat) (y : ExprTree)
  | triple (x : ExprTree) (a : Nat) (y : ExprTree) (b : Nat) (z : ExprTree)
  | quad (w x y z : ExprTree)

def weight : ExprTree → Nat
  | .num n => n
  | .wrap x => weight x + 1
  | .fork x a y => weight x * a + weight y
  | .triple x a y b z => a * weight x + b * weight y + weight z
  | .quad w x y z => weight w + 10 * weight x + 100 * weight y + 1000 * weight z

def three := ExprTree.triple (.num 2) 100 (.wrap (.num 3)) 10 (.fork (.num 1) 3 (.num 4))

def slow : Nat → Nat
  | 0 => 0
  | n+1 => slow n + 1

def middle : ExprTree → Nat
  | .num n => n
  | .triple _ _ y _ _ => middle y
  | _ => slow 5000

def deeper : ExprTree → Nat
  | .num n => n
  | .triple _ _ (.triple _ _ _ _ z) _ _ => deeper z
  | _ => slow 5000

-- Both branches ask for the same hypothesis with a different continuation.
def choose : ExprTree → Nat
  | .num n => n
  | .triple _ a y b _ => if a == 0 then choose y + b else a * choose y
  | _ => slow 5000

def branching := Form.branching (.next (.atom 1)) (.atom 2) (.atom 3)

def skipTwo : Cell → Nat
  | .link (.link y) => skipTwo y
  | .none => 42
  | _ => slow 5000

def skipUnary : Mixed → Nat
  | .unary (.unary x) => skipUnary x
  | .num x => x
  | _ => slow 5000

inductive Fan (α : Type) where
  | leaf (n : α)
  | branch (a : Fan α) (skip : Bool) (b c : Fan α)

noncomputable def accumulate (t : Fan Nat) : Nat → Nat :=
  Fan.brecOn (motive := fun _ => Nat → Nat) t fun u h acc =>
    match u, h with
    | .leaf n, _ => 10 * acc + n
    | .branch _ _ _ _, h =>
      let remaining := h.2
      h.1.1 (remaining.1.1 (remaining.2.1 acc))

-- The middle child of a branch can itself have a different arity.
def across : ExprTree → Nat
  | .triple _ _ (.fork _ _ r) _ _ => across r
  | .num n => n
  | _ => 0

def crossPair : ExprTree → PProd Nat Nat
  | .triple _ _ (.fork _ _ r) _ _ => ⟨(crossPair r).2,(crossPair r).1⟩
  | .triple _ _ (.triple _ _ r _ _) _ _ => crossPair r
  | .num n => ⟨n,n+2⟩
  | _ => ⟨0,0⟩

def crossInput := ExprTree.triple (.num 0) 2 (.fork (.num 1) 3 (.num 5)) 0 (.num 0)

def sameInput := ExprTree.triple (.num 0) 2 (.triple (.num 1) 3 (.num 5) 1 (.num 6)) 0 (.num 0)

def reverseCross : ExprTree → PProd Bool Nat
  | .fork (.triple x _ _ _ _) _ _ => ⟨!(reverseCross x).1,(reverseCross x).2+1⟩
  | .num n => ⟨n == 3,n⟩
  | _ => ⟨false,0⟩

def reverseInput := ExprTree.fork (.triple (.num 5) 1 (.num 2) 3 (.num 4)) 6 (.num 7)

-- The mutual helper uses raw projections, without the types on PProd.fst.
mutual
  def evenScore : ExprTree → Nat
    | .triple _ _ (.fork _ _ r) _ _ => oddScore r
    | .fork (.triple l _ _ _ _) _ _ => oddScore l
    | .num x => x
    | _ => 0
  def oddScore : ExprTree → Nat
    | .triple _ _ (.fork _ _ r) _ _ => evenScore r
    | .fork (.triple l _ _ _ _) _ _ => evenScore l
    | .num x => x+2
    | _ => 0
end

-- The first field of the history pair itself has the result type.
noncomputable def explicitPair (t : ExprTree) : PProd Nat Nat :=
  ExprTree.brecOn (motive := fun _ => PProd Nat Nat) t fun u h =>
    match u, h with
    | .num n, _ => ⟨n,n+2⟩
    | .triple _ _ (.fork _ _ _) _ _, h =>
      let p := @PProd.fst (PProd Nat Nat) _ h.2.1.2.2
      ⟨p.2,p.1⟩
    | .fork _ _ _, h =>
      let p := @PProd.fst (PProd Nat Nat) _ h.2
      ⟨p.2,p.1⟩
    | _, _ => ⟨0,0⟩

def deepPair : Fan Nat → PProd Nat Nat
  | .leaf n => ⟨n,n+2⟩
  | .branch _ _ (.branch _ _ x _) _ => ⟨(deepPair x).2,(deepPair x).1⟩
  | _ => ⟨0,0⟩

def deepFan : Fan Nat :=
  let x := Fan.leaf 3
  .branch x false (.branch x true x x) x

inductive Five where
  | num (n : Nat)
  | fork (u v w x y : Five)

def skip : Five → Nat
  | .num n => n
  | .fork _ _ _ _ (.fork _ _ (.fork _ y _ _ _) _ _) => skip y
  | _ => slow 5000

def five : Five :=
  let a := Five.num 1
  let b := Five.fork a (.num 19) a a a
  Five.fork a a a a (.fork a a b a a)

run_cmd liftTermElabM do
  for (term, expected) in [
      (← `((crossPair crossInput).1 == 7), LBool.true),
      (← `((crossPair crossInput).2 == 7), .false),
      (← `((crossPair sameInput).1 == 5), .true),
      (← `((crossPair sameInput).2 == 5), .false),
      (← `((reverseCross reverseInput).1), .true),
      (← `((reverseCross reverseInput).2 == 7), .false),
      (← `(evenScore crossInput == 7), .true),
      (← `(oddScore crossInput == 7), .false),
      (← `(evenScore reverseInput == 5), .false),
      (← `(oddScore reverseInput == 5), .true),
      (← `((explicitPair crossInput).1 == 7), .true),
      (← `((explicitPair crossInput).2 == 7), .false),
      (← `((explicitPair (.fork (.num 1) 3 (.num 5))).1 == 7), .true),
      (← `((explicitPair (.fork (.num 1) 3 (.num 5))).2 == 7), .false),
      (← `((deepPair deepFan).2 == 3), .true),
      (← `((deepPair deepFan).1 == 3), .false),
      (← `(across (.triple (.num 0) 2 (.fork (.num 1) 3 (.num 5)) 0 (.num 0)) == 5), .true),
      (← `(skip five == 19), .true),
      (← `(branching == branching), .true),
      (← `(branching == Form.branching (.next (.atom 1)) (.atom 2) (.atom 8)), .false),
      (← `(skipUnary (.unary (.unary (.num 5))) == 5), .true),
      (← `(skipTwo (.link (.link .none)) == 42), .true),
      (← `(accumulate (.branch (.leaf 1) false (.leaf 2) (.leaf 3)) 0 == 321), .true),
      (← `(choose (.triple (.num 1) 0 (.num 7) 5 (.num 2)) == 12), .true),
      (← `(choose (.triple (.num 1) 2 (.num 7) 5 (.num 2)) == 12), .false),
      (← `(weight three == 247), .true),
      (← `(weight three == 427), .false),
      (← `(weight (.quad (.num 1) (.num 2) (.num 3) (.num 4)) == 4321), .true),
      (← `(middle (.triple (.wrap (.num 1)) 5 (.num 7) 4 (.wrap (.num 2))) == 7), .true),
      (← `(deeper (.triple (.num 0) 0 (.triple (.num 0) 0 (.num 0) 0 (.num 7)) 0 (.num 0)) == 7), .true)] do
    let env := (← getEnv).toKernelEnv
    let e ← instantiateMVars (← Term.elabTermAndSynthesize term none)
    unless evaluate env e 900 == expected && Spec.evalBool (.kernel env) e 10000 == expected do
      logError m!"incorrect result {evaluate env e 900} for {e}"

  -- Each skipped minor would exceed the fuel available to the tests above.
  let env := (← getEnv).toKernelEnv
  let direct ← instantiateMVars (← Term.elabTermAndSynthesize (← `(slow 5000 == 5000)) none)
  unless evaluate env direct 900 == .undef && evaluate env direct 500000 == .true do
    logError "expected the forced computation to exhaust only the smaller fuel allowance"

end Lean.Kernel.VM.Core.FamilyTests
