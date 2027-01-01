/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Init.System.ST
import all Init.System.IO
public import Lean.Kernel.VM.Run
import all Lean.Kernel.VM.CompilerBase
public import Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.Core.Emit
import all Lean.Kernel.VM.Core.Variant
import all Lean.Kernel.VM.Core.Key
import all Lean.Kernel.VM.Core.Deferred
import all Lean.Kernel.VM.Refinement.Loader
import all Lean.Kernel.VM.Refinement.Freeze
import all Lean.Kernel.VM.Core.KnownCase
import all Lean.Kernel.VM.Core.Function
import all Lean.Kernel.VM.Core.Signature
import all Lean.Kernel.VM.Core.Unavailable
import all Lean.Kernel.VM.Core.Primitive
import all Lean.Kernel.VM.Core.Record
import all Lean.Kernel.VM.Core.TreeSelect
import all Lean.Kernel.VM.Core.Projection
import all Lean.Kernel.VM.Core.Quot
import all Lean.Kernel.VM.Core.NatMatch
import all Lean.Kernel.VM.Core.Transport
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Core.Bool
import all Lean.Kernel.VM.Core.Branch
import all Lean.Kernel.VM.Core.Int
import all Lean.Kernel.VM.Core.Fin
import all Lean.Kernel.VM.Core.FinCases
import all Lean.Kernel.VM.Core.FinFold
import all Lean.Kernel.VM.Core.BitVec
import all Lean.Kernel.VM.Core.Fixed
import all Lean.Kernel.VM.Core.Range
import all Lean.Kernel.VM.Core.Signed
import all Lean.Kernel.VM.Core.Bitwise
import all Lean.Kernel.VM.Core.Array
import all Lean.Kernel.VM.Core.Vector
import all Lean.Kernel.VM.Core.Literal
import all Lean.Kernel.VM.Core.Bytes
import all Lean.Kernel.VM.Core.Prefix
import all Lean.Kernel.VM.Core.List
import all Lean.Kernel.VM.Core.DropLiteral
import all Lean.Kernel.VM.Core.ListGet
import all Lean.Kernel.VM.Core.ListEq
import all Lean.Kernel.VM.Core.Lex
import all Lean.Kernel.VM.Core.Flatten
import all Lean.Kernel.VM.Core.Walk
import all Lean.Kernel.VM.Core.Fix
import all Lean.Kernel.VM.Core.Division
import all Lean.Kernel.VM.Core.ListRange
import all Lean.Kernel.VM.Core.Definition
import all Lean.Kernel.VM.Core.Search
import all Lean.Kernel.VM.Core.History
import all Lean.Kernel.VM.Core.HistoryMethod
import all Lean.Kernel.VM.Core.HistoryElim
import all Lean.Kernel.VM.Core.Mutual
import all Lean.Kernel.VM.Core.Fuse
import all Lean.Kernel.VM.Core.Scan
import all Lean.Kernel.VM.Core.Tree
import all Lean.Kernel.VM.Core.Accumulator
import all Lean.Kernel.VM.Core.EmptyLoop
import all Lean.Kernel.VM.Core.ExceptBind
import all Lean.Kernel.VM.Refinement.BRec
import all Lean.Kernel.VM.Core.Environment
import all Lean.Kernel.VM.Core.Extremum
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Decision
import all Lean.Kernel.VM.Refinement.Substitution
import all Lean.Kernel.VM.DeriveProofs
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.NatCtor
import all Lean.Kernel.VM.Refinement.Link
import all Lean.Kernel.VM.Refinement.CharacterCode
import all Lean.Kernel.VM.Refinement.ArrayInstruction
import all Lean.Kernel.VM.Refinement.Log2
import all Lean.Kernel.VM.Refinement.Log2Code
import all Lean.Kernel.VM.Refinement.PowCode
import all Lean.Kernel.VM.Refinement.PowRules
import all Lean.Kernel.VM.Refinement.Strict
import all Lean.Kernel.VM.Refinement.Run

/-! Compile closed Boolean computations. A successful compilation constructs the
proof for the emitted instructions. Lean erases this proof before execution. -/

namespace Lean.Kernel.VM.Core
open Lean Refinement

/-- Disable individual groups of rules to test ordinary compilation. -/
public structure Config where
  specializeLoops : Bool := true
  specializeScalars : Bool := true

structure Library (env : Decls) where
  nums : Option (PLift (Numerals env))
  dec : Option (PLift (Decisions env))
  config : Config := {}
  lists : ListChecks env := {}
  listRange : ListRange.Checks env := Thunk.mk fun _ => ListRange.check (context env).model
  emptyLoop : EmptyLoop.Test env := {}
  exceptBind : ExceptBind.Test env := Thunk.mk fun _ => inferInstance
  natRec : Accumulator.Checks env BRec.natural := {}
  listRec : Accumulator.Checks env BRec.list := {}
  access : Thunk (ListAccess env) := Thunk.mk fun _ => {}
  strings : StringChecks env := {}
  packed : PackedListCheck env := Thunk.mk fun _ => inferInstance
  andRule : BoolShortCheck env ``Bool.and false := Thunk.mk fun _ => inferInstance
  orRule : BoolShortCheck env ``Bool.or true := Thunk.mk fun _ => inferInstance
  eqBool : BoolEqCheck env ``instDecidableEqBool := Thunk.mk fun _ => inferInstance
  decEqBool : BoolEqCheck env ``Bool.decEq := Thunk.mk fun _ => inferInstance
  ranges : Thunk (RangeChecks env) := Thunk.mk fun _ => {}
  branches : BranchChecks env := {}
  ints : Thunk (IntRules env) := Thunk.mk fun _ => {}
  fin : Thunk (FinChecks env) := Thunk.mk fun _ => {}
  fixed : Thunk (FixedChecks env) := Thunk.mk fun _ => {}
  word : Thunk (WordChecks env) := Thunk.mk fun _ => {}
  bits : Thunk (BitwiseChecks env) := Thunk.mk fun _ => {}
  signed : Thunk (SignedChecks env) := Thunk.mk fun _ => { ints }
  char : Thunk (Option (PLift (Character.check (context env).model = true))) :=
    Thunk.mk fun _ =>
      if ok : Character.check (context env).model then some ⟨ok⟩ else none
  powMod : Thunk (Option (PLift (∃ s, Power.Laws (context env) s))) :=
    Thunk.mk fun _ => do
      let ⟨s,law⟩ ← Power.check (context env)
      return ⟨⟨s,law⟩⟩

variable {env : Decls} {Γ : List Slot} {ds : DeclBuffer env}

def binary (next : Lower env) (n : Name) (a b : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const n []) a) b) ds) := do
  if h : n = ``Nat.beq then
    if let some x := Key.comparison (Γ := Γ) next a b ds then return h.symm ▸ x
  let ⟨ty,op⟩ ← natOp n
  let x ← next.expect .nat Γ a ds
  let y ← next.expect .nat Γ b x.decls
  if ok : x.data? = some .nat ∧ y.data? = some .nat then
    match h : scalar? n with
    | some (.binary f) =>
      if let some limit := threshold? env n then
        return .boundedBinary n f ty op h limit x y ok.1 ok.2
      return .binary n f ty op h x y ok.1 ok.2
    | _ => none
  else none

def decision (lib : Library env) (next : Lower env) (prop : Expr)
    {inst : Expr} (n : Name) (a b : Expr) (dec : Decision inst n a b) (ds : DeclBuffer env) :
    Option (Output env Γ (.app (.app (.const ``Decidable.decide []) prop) inst) ds) := do
  let std ← lib.dec
  let x ← binary (Γ := Γ) next n a b ds
  return x.expand fun ρ => dec.read (c := context env) std.down ρ prop

-- Expose short-circuiting connectives and scalar equality before
-- compiling a decision record and projecting its Boolean field.
def decisionField (lib : Library env) (next : Lower env) (d : Expr) (ds : DeclBuffer env) :
    Option (Output env Γ (.proj ``Decidable 0 d) ds) := do
  let .const n _ := d.getAppFn | none
  if n == ``instDecidableEqBitVec && lib.config.specializeScalars then
    return ← wordEqField lib.nums lib.word.get next ds d
  guard (n == ``instDecidableAnd || n == ``instDecidableOr || n == ``instDecidableNot ||
    n == ``instDecidableEqFin || n == ``forall_prop_decidable)
  let (fields,f) ← projectField env ds.projections ``Decidable 0 d
  let x ← next Γ f.expr {ds with projections := fields}
  guard (x.data? == some .bool)
  let out : Output env Γ f.expr ds := ⟨x.decls,x.code,x.result,x.grows,x.sound⟩
  return out.expand f.valid

inductive Route where
  | int | fin | word | fixed | list | get | bytes | nat | extremum | collection
  | quot | except | numeric | decFin | branch | other
  deriving BEq

-- Route only the exact namespaces that can have specialized lowerings.
def routes : Std.HashMap Name Route := .ofList [
  (``Int,.int), (``OfNat,.int), (``Fin,.fin), (``BitVec,.word),
  (``Int8,.fixed), (``Int16,.fixed), (``Int32,.fixed), (``Int64,.fixed),
  (``UInt8,.fixed), (``UInt16,.fixed), (``UInt32,.fixed), (``UInt64,.fixed),
  (``List,.list), (``GetElem?,.get), (``String,.bytes), (``ByteArray,.bytes),
  (``Nat,.nat), (``Min,.extremum), (``Max,.extremum), (``Array,.collection),
  (``Vector,.collection), (``GetElem,.collection), (``HAppend,.collection),
  (``Quot,.quot), (``Except,.except)]

def routeOf (n : @& Name) : Route :=
  match n with
  | .anonymous | .str .anonymous _ | .num .anonymous _ =>
    if n == ``instDecidableEqFin || n == ``instDecidableEqBitVec then .decFin
    else if n == ``instDecidableEqString then .bytes
    else if n == ``ite || n == ``dite || n == ``cond then .branch
    else .other
  | .str ns _ | .num ns _ =>
    match ns with
    | .str .anonymous _ | .num .anonymous _ =>
      if n == ``Bool.rec then .branch else routes.getD ns .other
    | _ => if n == ``Fin.Internal.ofNat then .numeric else .other

def selectPrimitive (lib : Library env) (next : Lower env) (e : @& Expr)
    (n := e.getAppFn.constName?.getD .anonymous) (route := routeOf n) : Option (Emitter env e) :=
  match route with
  | .int => selectInt next e lib.ints.get
  | .fin => selectFin next e lib.fin.get <|> selectFixed next e lib.fixed
  | .word =>
    if n == ``BitVec.ofNat then do
      let .isTrue ok := lib.word.get.nat.get | none
      Prefix.literal lib.nums ok e <|> selectBitVec lib.word.get next e
    else
      selectFin next e lib.fin.get <|> selectBitVec lib.word.get next e <|>
        selectSigned next e lib.signed.get <|> selectBitwise next e lib.bits.get <|>
        selectFixed next e lib.fixed
  | .list | .get => selectListGet next e lib.access
  | .bytes =>
    if !lib.config.specializeScalars && (n == ``instDecidableEqString || n == ``String.decEq) then none
    else selectBytes next e lib.strings
  | .decFin => selectFin next e lib.fin.get
  | .nat =>
    if n == ``Nat.testBit then selectBitVec lib.word.get next e
    else if n == ``Nat.min || n == ``Nat.max then Extremum.select next e
    else none
  | .extremum => Extremum.select next e
  | .fixed => selectFixed next e lib.fixed
  | _ => none

-- A nested matcher can return a constant after discarding all its arguments.
-- Limit the inspection of unsuccessful chains before ordinary compilation.
def constantResult (fuel arity : Nat) (e : Expr) :
    Option {x : Expr // ∀ c (ρ σ : Locals) (ts : List Spec.Term),
      ts.length = arity → (∀ t ∈ ts, Soundness.Closed t) →
      Reduces c (apps (ρ.read e) ts) (σ.read x)} := do
  let fuel+1 := fuel | none
  match he : e with
  | .app f a =>
    if f.getAppFn.isLambda then
      let ⟨x,ok⟩ ← constantResult fuel (arity+1) f
      return ⟨x,by
        subst e
        intro c ρ σ ts len cl
        refine ok c ρ σ (ρ.read a :: ts) (by simp [len]) ?_
        intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact ρ.read_closed _
        · exact cl t h⟩
  | _ => pure ()
  match hk : arity with
  | k+1 => match he : e with
    | .lam n dom body bi => do
      let ⟨x,ok⟩ ← constantResult fuel k body
      return ⟨x,by
        subst arity e
        intro c ρ σ ts len cl
        cases ts with
        | nil => contradiction
        | cons t ts =>
          have ht := cl t (by simp)
          have red : Reduces c (.app (ρ.read (.lam n dom body bi)) t) ((ρ.push t ht).read body) := .beta ht
          exact (red.applyMany ts).trans (ok c (ρ.push t ht) σ ts (by simpa using len)
            (fun u hu => cl u (List.mem_cons_of_mem _ hu)))⟩
    | _ => none
  | 0 =>
    guard (!e.hasLooseBVars)
    if h : Inline.scan 0 32 e ≠ 0 then
      return ⟨e,by
        subst arity
        intro c ρ σ ts len _
        have eq : ρ.read e = σ.read e :=
          Inline.readAt (Inline.scan_closed h) ρ.subst σ.subst 0
        rw [List.eq_nil_of_length_eq_zero len,eq]
        exact .refl⟩
    else none

def wordPrefix : (@& Expr) → Bool
  | .app (.app _ a) xs => a.isAppOf ``BitVec.ofNat && xs.isAppOf ``List.cons &&
      (xs.approxDepth ≥ 64 || !endsInNil xs)
  | _ => false

def lowerListLiteral (lib : Library env) (next : Lower env) : Lower env := fun Γ e ds => do
  if wordPrefix e then
    if let some x := Prefix.direct lib.nums lib.word.get.nat lib.packed next Γ e ds then return x
  let row := literalRow (fun n => routeOf n == .other) next
  lowerLiteral lib.nums lib.packed row (callDefinition lib.nums next) Γ e ds

def namedApplication (lib : Library env) (next : Lower env) (n : @& Name) :
    Lower env := fun Γ e ds => do
  if n == ``PProd.rec || n == ``PProd.casesOn then
    if let some x := History.eliminate next Γ e ds then return x
  if let .str _ "brecOn" := n then
    if n == ``Nat.brecOn || n == ``List.brecOn then
      return ← show Option (Output env Γ e ds) from match e with
        | .app (.app (.app (.const ``Nat.brecOn [v]) m) a) f =>
          History.natural (Γ := Γ) lib.config.specializeLoops next v m a f ds
        | .app (.app (.app (.app (.const ``List.brecOn [v,u]) α) m) a) f =>
          History.list (Γ := Γ) lib.config.specializeLoops next v u α m a f ds
        | e =>
          (if lib.config.specializeLoops then Countdown.emit next Γ e ds <|> Walk.Map.lowerPMap Γ e ds else none) <|>
            Accumulator.emit lib.config.specializeLoops lib.natRec lib.listRec next Γ e ds
    if let some x := Tree.emit next Γ e ds then return x
  let route := routeOf n
  if !lib.config.specializeLoops && (route matches .list | .get | .collection) &&
      n != ``Array.mk && n != ``Vector.mk then
    return ← callDefinition lib.nums next Γ e ds
  if route == .branch then
    -- Unfolding a saturated conditional retries both arms on every failed join.
    let arity := if n == ``ite || n == ``dite then 5 else 4
    if e.getAppNumArgs == arity then
      -- A dependent recursor can have incompatible arm layouts. Iota
      -- reduction selects the live arm before compiling either branch.
      if n == ``Bool.rec && (e.appArg!.isConstOf ``Bool.true || e.appArg!.isConstOf ``Bool.false) then
        return ← callDefinition lib.nums next Γ e ds
      return ← conditional lib.branches lib.dec next Γ e ds
  if route == .other || route == .branch then
    if n == ``Eq.rec then return ← transportValue next Γ e ds
    if n == ``Eq.ndrec || n == ``Eq.ndrec_symm then
      if let some ⟨rules⟩ := lib.branches.transports.get then
        if let some x := NatMatch.asRec rules e then
          return (← transportValue next Γ x.expr ds).expand x.valid
    if n == ``WellFounded.Nat.fix then return ← FixedPoint.lower next Γ e ds
    if n == ``ForIn.forIn && lib.config.specializeLoops then
      if let some x := EmptyLoop.emit lib.emptyLoop next Γ e ds then return x
    return ← Fuse.natLet next Γ e ds <|> callDefinition lib.nums next Γ e ds
  -- Preserve the representations of constructors and literals in both modes.
  if lib.config.specializeScalars || (route matches .bytes | .list | .get) ||
      n == ``Int.ofNat || n == ``Int.negSucc || n == ``OfNat.ofNat then
    if let some emit := selectPrimitive lib next e n route then return ← emit Γ ds
  if (route matches .fin | .word | .fixed | .numeric) || n == ``OfNat.ofNat then
    if let some x := lowerWrapped next lib.nums Γ e ds then return x
  if route == .fin then
    if let some x := lowerFinCases next Γ e ds <|> lowerFinFold next Γ e ds then return x
  if route matches .collection | .list | .get then
    if n == ``List.toArray || n == ``Array.mk then
      let row := literalRow (fun n => routeOf n == .other) next
      if let some x := lowerLiteral lib.nums lib.packed row (fun _ _ _ => none) Γ e ds then return x
    if let some x := lowerVector next Γ e ds then return x
    if n == ``List.drop || n == ``List.take then
      if let some x := DropLiteral.lower lib.lists lib.packed next Γ e ds then return x
      if n == ``List.drop then return ← lowerDrop lib.lists next (callDefinition lib.nums next) Γ e ds
    if let some emit := selectArray next e lib.lists <|> selectList lib.lists next e <|> ListSet.select next e then
      return ← emit Γ ds
  if route == .list then
    let defn := callDefinition lib.nums next
    match n with
    | ``List.forIn' =>
      if let some x := EmptyLoop.emit lib.emptyLoop next Γ e ds then return x
    | ``List.foldl | ``List.foldr =>
      return ← Fuse.Scan.lowerFold lib.lists (fusibleNatOp env) next defn Γ e ds
    | ``List.reverseAux =>
      return ← lowerReverse lib.lists next defn Γ e ds
    | ``List.find? =>
      if let some x := Search.lowerFind lib.lists next Γ e ds then return x
    | ``List.map =>
      return ← Walk.Map.lower lib.lists next defn (Fuse.Scan.map (fusibleNatOp env) lib.nums lib.lists) Γ e ds
    | ``List.flatten | ``List.flatMap =>
      return ← Flatten.lower lib.lists next defn Γ e ds
    | ``List.filter =>
      if let some run := Search.KeyFilter.select lib.lists next defn Γ e ds <|>
          Fuse.Scan.selectTraversal (fusibleNatOp env) lib.nums lib.dec lib.branches lib.lists next defn Γ e ds then
        return ← run ()
    | ``List.filterMap =>
      if let some run := Fuse.Scan.selectTraversal (fusibleNatOp env) lib.nums lib.dec lib.branches lib.lists
          next defn Γ e ds then return ← run ()
    | ``List.any =>
      let pred : Lower env := fun Γ e ds => Walk.lowerPred lib.lists next Γ e ds <|> defn Γ e ds
      if let some run := Fuse.Scan.selectTraversal (fusibleNatOp env) lib.nums lib.dec lib.branches lib.lists
          next pred Γ e ds then return ← run ()
      if let some x := Walk.lowerPred lib.lists next Γ e ds then return x
    | ``List.all =>
      if let some x := Walk.lowerPred lib.lists next Γ e ds then return x
    | ``List.range =>
      if let some x := ListRange.lowerRange lib.listRange lib.packed next Γ e ds then return x
    | _ =>
      if let some x := ListRule.lower next Γ e ds <|> ListRule.Lex.lower next Γ e ds then return x
  if route matches .nat | .word then
    if let some x := lowerRange lib.ranges next Γ e ds then return x
  if route == .quot then
    if let some x := Quotients.lower next Γ e ds then return x
  if route == .except then
    if let some emit := ExceptBind.select lib.exceptBind next e then return ← emit Γ ds
  Fuse.natLet next Γ e ds <|> callDefinition lib.nums next Γ e ds

def application (lib : Library env) (next : Lower env) : Lower env :=
  fun Γ e ds => descend e Γ e ds
where
  descend (head : @& Expr) (Γ : List Slot) (e : @& Expr) (ds : DeclBuffer env) :
      Option (Output env Γ e ds) := do
    if let .app f _ := head then return ← descend f Γ e ds
    let .const n _ := head | do
      if e.isApp && head.isLambda then
        if let some ⟨x,red⟩ := constantResult 12 0 e then
          if let some out := next Γ x ds then
            return out.expand fun ρ => red _ ρ ρ [] rfl (by simp)
      callDefinition lib.nums next Γ e ds
    namedApplication lib next n Γ e ds

-- A constant motive exposes a matcher's result before opening any alternatives.
def callbackTarget (env : Decls) (e : Expr) : Option Expr := do
  guard (e.data.approxDepth ≥ 12)
  if e.isAppOfArity ``List.foldl 5 then return e.getAppArgs[0]!
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then return e.getAppArgs[0]!
  guard (e.isApp && e.appArg!.isLambda)
  let .const n _ := e.getAppFn | none
  let some d := env.find? n | none
  let args := e.getAppArgs
  let ret := d.type.getForallBodyMaxDepth args.size
  let .bvar i := ret.getAppFn | none
  guard (i < args.size && ret.isApp)
  let motive := args[args.size-1-i]!
  guard (motive.getNumHeadLambdas == ret.getAppNumArgs && !motive.getLambdaBody.hasLooseBVars)
  return motive.getLambdaBody

def conditionalBody (next : Lower env) : Lower env := fun Γ e ds => do
  if let some type := callbackTarget env e then
    let (layouts,ty) := cachedSignature env Γ type ds.layouts (complete := true)
    if let some (.data t) := ty then
      if let some out := Deferred.suspend Γ e t {ds with layouts} then
        return ⟨out.decls,out.code,out.result,out.grows,out.sound⟩
  next Γ e ds

-- The outer frame can supply record layouts for every parameter of a
-- curried function, even when its values are absent from the closure.
-- An open annotation may hide a representation that is available in
-- the enclosing frame. Recover it before using an erased placeholder.
def lambdaInput (env : Decls) (hints : List Slot) (dom : Expr)
    (layouts : Layouts env) : Layouts env × Option MethodResult :=
  let known := if dom.hasLooseBVars then localRecord? env hints dom else none
  let (layouts,sig) := cachedSignature env hints dom layouts (complete := known.isSome)
  let arg := match sig with
    | some (.data (.list elem)) => some (.data (.chunk elem))
    | some arg => some arg
    | none => (if dom.hasLooseBVars then known else localRecord? env hints dom).map .data
  (layouts,arg)

-- Infer the result from the body. Only the inputs must have fixed layouts
-- before we can compile a local function once for all its uses.
def uniformInputs (env : Decls) :
    List Slot → Layouts env → Expr → Bool
  | hints, layouts, .lam _ dom body _ =>
    let (layouts,sig) := lambdaInput env hints dom layouts
    match sig with
    | some arg => uniformInputs env (arg.slot :: hints) layouts body
    | none => false
  | _, _, _ => true

-- Forget a slot's layout inside a lambda without changing its calling convention.
def restoreInput {slot : Slot} {b : Expr}
    (body : Output env (.ignored :: Γ) b ds) : Output env (slot :: Γ) b ds :=
  ⟨body.decls,body.code,body.result,body.grows,fun p view h => by
    have sound := body.sound p view h
    refine ⟨sound.plain,?_⟩
    intro xs ρ cap slots
    apply sound.sound cap
    refine ⟨slots.size,?_,?_,?_⟩
    · intro i kind get s
      cases i with
      | zero => cases get; trivial
      | succ i => exact slots.valid (i+1) kind get s
    · intro i id moves ty get
      cases i with
      | zero => cases get
      | succ i => exact slots.recursive (i+1) id moves ty get
    · intro i id dst src acc children get
      cases i with
      | zero => cases get
      | succ i => exact slots.loop (i+1) id dst src acc children get⟩

def lambda (next : Lower env) (hints : List Slot) : Lower env
  | Γ, e@(.lam _ dom b _), ds => do
    let (layouts,sig) := lambdaInput env hints dom ds.layouts
    let arg := sig.getD (.data .erased)
    if !Γ.isEmpty && !e.hasLooseBVars then
      let body ← lambda next (arg.slot :: hints) [arg.slot] b {ds with layouts}
      return .closedLam arg ⟨body.decls,body.code,body.result,body.grows,body.sound⟩
    if e.hasLooseBVars && !binderUsed b 0 then
      let body ← lambda next (arg.slot :: hints) (.ignored :: Γ) b {ds with layouts}
      return .lam arg (restoreInput ⟨body.decls,body.code,body.result,body.grows,body.sound⟩)
    let body ← lambda next (arg.slot :: hints) (arg.slot :: Γ) b {ds with layouts}
    return .lam arg ⟨body.decls,body.code,body.result,body.grows,body.sound⟩
  | Γ, e, ds => conditionalBody next Γ e ds

def branchReceiver : Expr → Bool
  | .proj ``PProd _ x => branchReceiver x
  | .app f x =>
    let n := f.getAppFn.constName?.getD .anonymous
    if n == ``PProd.fst || n == ``PProd.snd then branchReceiver x
    else routeOf n == .branch
  | _ => false

def projectConditional (lib : Library env) (next : Lower env) (Γ : List Slot)
    (i : Nat) (e : Expr) (ds : DeclBuffer env) : Option (Output env Γ (.proj ``PProd i e) ds) :=
  go [i] e (e.approxDepth.toNat + 1)
where
  go (path : List Nat) (x : Expr) : Nat → Option (Output env Γ (fieldsAt path x) ds)
    | 0 => none
    | fuel+1 => do
      match (dependent := true) x with
      | .proj ``PProd j t => go (j::path) t fuel
      | t =>
        if t.isAppOf ``PProd.fst || t.isAppOf ``PProd.snd then
          let ⟨obj,red⟩ ← History.unfoldStep env t
          let out ← go path obj fuel
          return out.expand fun ρ => projectAt path (red ρ)
        conditional lib.branches lib.dec next Γ t ds path

-- A type or a function without a uniform calling convention must be
-- specialized at its uses. Expose a direct projection so we can skip
-- unused fields and recognize projected recursive calls.
def substituteLet (env : Decls) (Γ : List Slot) (layouts : Layouts env) (dom a b : Expr) : Bool := Id.run do
  if historyOperand env Γ a then return true
  if dom.isSort || (b matches .proj _ _ (.bvar 0)) then return true
  if let .app f (.bvar 0) := b then
    if projectionAlias env f && !f.hasLooseBVar 0 then return true
  if let .lam _ _ (.app (.proj _ _ (.bvar (i+1))) (.bvar 0)) _ := a then
    if Γ[i]? matches some (.projected ..) | some (.below ..) then return true
  if a.isLambda && uniformInputs env Γ layouts a then return false
  return dom.isForall && (signatureOf? env Γ dom true).isNone

def lowerOne (lib : Library env) (next : Lower env) : Lower env :=
  fun Γ e ds => do
    if !lib.config.specializeScalars && e.isApp then
      match e.getAppFn with
      | .const ``Bool.not _ | .const ``Bool.beq _ | .const ``Bool.and _ | .const ``Bool.or _ =>
        return ← callDefinition lib.nums next Γ e ds
      | _ => pure ()
    -- Retain the original application for the general rules. Rebuilding
    -- its matched prefix would allocate a fresh spine at every miss.
    match (dependent := true) shape : e with
    | .lit (.strVal s) => stringLiteral s
    | .lit (.byteArrayVal b) => byteLiteral b
    | .lit (.natVal n) =>
      if h : Scalar.bounded n then return .lit n h fun _ _ _ a => a else none
    | .bvar i =>
      match h : Γ[i]? with
      | some (.value (.natCase _)) => return KnownCase.read h
      | some (.value ty) => return .var i (.data ty) h
      | some (.typeHint _) => return .erased
      | some (.method args out _) =>
        return ⟨ds,.var (Γ.length-1-i),.more args out,.refl,fun _ _ _ => .methodVar h⟩
      | some (.treeDelayed out bs) =>
        return ⟨ds,treeRequest (Γ.length-1-i) bs,out,.refl,fun _ _ _ => requestTreeDelayed h⟩
      | some (.delayed out n) => return ⟨ds,request (Γ.length-1-i) n,out,.refl,fun _ _ _ => requestDelayed h⟩
      | _ => none
    | .proj ``PProd i e =>
      if e.hasLooseBVars && branchReceiver e && mentionsBelow e 0 Γ then
        if let some x := projectConditional lib next Γ i e ds then return x
      History.Mutual.project lib.config.specializeLoops next i e ds <|> project next ``PProd i e ds
    | .proj ind i e => project next ind i e ds
    | .mdata _ e =>
      let x ← next Γ e ds
      return x.expand fun _ _ _ a => a
    | .lam n dom b bi => lambda next Γ Γ (.lam n dom b bi) ds
    | .letE _ dom a b _ =>
      -- A closed let-block inside a function can build a large table on
      -- every invocation. Commit to the nullary call even on failure to
      -- avoid retrying every closed suffix in its enclosing frame.
      if !Γ.isEmpty && e.approxDepth ≥ 16 && !e.hasLooseBVars then
        let x ← literalBody next .anonymous Γ e ds
        return shape ▸ x
      let live := binderUsed b 0 && !dom.isProp && !isProofType env dom (keepEta := true)
      if live && substituteLet env Γ ds.layouts dom a b then
        let x ← Inline.instantiate b a
        let y ← lowerSubstituted next dom a Γ x.expr ds
        return y.expand fun ρ => by
          have h : ρ.read x.expr = (ρ.bind a).read b := x.valid ρ
          rw [h]
          exact Reduces.letE
      -- A use can discard a missing operand. Any demand for its value
      -- must fail. Never retry a failed body with a different binding.
      let x : Output env Γ a ds := if live then (item next Γ a ds).getD .erased else .erased
      let y ← next (x.result.slot :: Γ) b x.decls
      return .letE x y
    | .const ``Bool.true [] => return .bool true (← boolLayout env true).property
    | .const ``Bool.false [] => return .bool false (← boolLayout env false).property
    | .const ``Nat.zero [] => return .zero
    | .const ``Bool.not [] => primitive next ``Bool.not .bool ds
    | .const ``Bool.beq [] => primitive next ``Bool.beq .bool ds
    | .const ``Nat.log2 [] => primitive next ``Nat.log2 .nat ds
    | .const ``Nat.succ [] => primitive next ``Nat.succ .nat ds
    | .const n [] =>
      if (natOp n).isSome then primitive next n .nat ds
      else shape ▸ namedApplication lib next n Γ e ds
    | .app (.app (.app (.const ``List.cons [_]) _) _) _
    | .app (.const ``List.nil [_]) _ => shape ▸ lowerListLiteral lib next Γ e ds
    | .app (.app (.const ``False.rec _) motive) h => some (impossible Γ _ (motive.beta #[h]) ds)
    | .app (.app (.const ``False.elim _) ty) _ => some (impossible Γ _ ty ds)
    | .app (.const ``Bool.not []) a => boolNot next a ds
    | .app (.const ``Bool.beq []) a => capture next ``Bool.beq a .bool ds
    | .app (.app (.const ``Bool.beq []) a) b => boolBEq next a b ds
    | .app (.app (.const ``Bool.and []) a) b => boolShort next ``Bool.and a b false lib.andRule ds
    | .app (.app (.const ``Bool.or []) a) b => boolShort next ``Bool.or a b true lib.orRule ds
    | .app (.const ``Char.ofNat []) a =>
      let ok ← lib.char.get
      let x ← next.expect .nat Γ a ds
      if h : x.data? = some .nat then
        match impl : builtin? ``Char.ofNat with
        | some op =>
          return .call ``Char.ofNat op impl #[x.code] Character.ty x.decls x.grows
            fun p view keep link => Character.code (link.general (by intro h; cases h) (by decide) rfl)
              ok.down (x.data h p view keep)
        | none => none
      else none
    | .app (.const ``Nat.log2 []) a =>
      let x ← next.expect .nat Γ a ds
      if h : x.data? = some .nat ∧ Log2.check (context env) then
        return .call ``Nat.log2 (Scalar.unary fun n => .nat n.log2) rfl #[x.code] .nat x.decls x.grows
          fun p view keep link => .log2 h.2 link.bound (implements link) (x.data h.1 p view keep)
      else none
    | .app (.const ``Nat.succ []) a =>
      let x ← next.expect .nat Γ a ds
      if h : x.data? = some .nat then return .succ x h else none
    | .app (.const n []) a =>
      if (natOp n).isSome then capture next n a .nat ds
      else shape ▸ namedApplication lib next n Γ e ds
    | .app (.app (.const ``Decidable.decide []) prop) inst =>
      match (dependent := true) inst with
      | .app (.app (.const ``instDecidableEqBool []) a) b => boolDecide next ``instDecidableEqBool lib.eqBool prop a b ds
      | .app (.app (.const ``Bool.decEq []) a) b => boolDecide next ``Bool.decEq lib.decEqBool prop a b ds
      | .app (.app (.const ``Nat.decEq []) a) b => decision lib next prop ``Nat.beq a b .eq ds
      | .app (.app (.const ``instDecidableEqNat []) a) b => decision lib next prop ``Nat.beq a b .aliasEq ds
      | .app (.app (.const ``Nat.decLe []) a) b => decision lib next prop ``Nat.ble a b .le ds
      | .app (.app (.const ``Nat.decLt []) a) b =>
        decision lib next prop ``Nat.ble (.app (.const ``Nat.succ []) a) b .lt ds
      | inst => do
        let std ← lib.dec
        let x ← decisionField (Γ := Γ) lib next inst ds <|>
          projectTest (Γ := Γ) lib.branches std.down next inst ds <|>
          project (Γ := Γ) next ``Decidable 0 inst ds
        return x.expand fun ρ => by
          exact Reduces.pair (c := context env) (std.down.proj.reduces rfl)
    | .app (.app (.const n []) a) b =>
      if (natOp n).isSome then binary next n a b ds
      else shape ▸ namedApplication lib next n Γ e ds
    | .app (.app (.app (.const ``Nat.powMod []) a) b) m =>
      let checked ← lib.powMod.get
      let x ← next.expect .nat Γ a ds
      let y ← next.expect .nat Γ b x.decls
      let z ← next.expect .nat Γ m y.decls
      if ok : x.data? = some .nat ∧ y.data? = some .nat ∧ z.data? = some .nat then
        return .call ``Nat.powMod (.ternary 7 Power.prim) rfl #[x.code,y.code,z.code] .nat z.decls
          (x.grows.trans (y.grows.trans z.grows)) fun p view keep link => by
            obtain ⟨s,law⟩ := checked.down
            exact .powMod (law.withProgram p) ⟨link.bound,implements link⟩
              (x.data ok.1 p view (y.grows.trans (z.grows.trans keep)))
              (y.data ok.2.1 p view (z.grows.trans keep)) (z.data ok.2.2 p view keep)
      else none
    | .app (.app (.app (.const ``OfNat.ofNat [.zero]) t) (.lit (.natVal n)))
        (.app (.const ``instOfNatNat []) (.lit (.natVal m))) =>
      let std ← lib.nums
      if h : Scalar.bounded n ∧ n = m then
        return .lit n h.1 fun ρ => by
          rw [← h.2]
          exact Numerals.readOf (c := context env) std.down ρ n t
      else none
    | _ => shape ▸ application lib next Γ e ds

-- Only name branching computations. A linear spine may have one
-- deep argument at each node without doing duplicate work.
def fork (e : @& Expr) (seen := false) : Bool :=
  if e.approxDepth <= 8 then false else
  match e with
  | .letE _ _ value body _ => value.approxDepth >= 8 && body.approxDepth >= 8
  | .app f x =>
    if x.approxDepth >= 8 then seen || fork f true else fork f seen
  | _ => false

-- An open expression can occur in many specializations of the same
-- definition. Count uses together only for similar argument layouts.
def forkKey (Γ : List Slot) (e : Expr) : UInt64 :=
  if !e.hasLooseBVars then e.hash else
  Γ.foldl (init := e.hash) fun h slot =>
    match slot with
    | .value ty => mixHash h ty.layoutHash
    | _ => mixHash h 0

def lower (lib : Library env) : Nat → Lower env
  | 0, _, _, _ => none
  | k+1, Γ, e, ds => do
    let next := lower lib k
    unless fork e do return ← lowerOne lib next Γ e ds
    -- A closed term has a single value. An open term needs a cache key
    -- for its entire frame, even when two uses are in disjoint branches.
    -- Wait for a third use before paying that cost.
    let forks := ds.layouts.forks
    let key := forkKey Γ e
    let seen := forks.get? key
    if seen == some true then
      return ← sharedBody (lowerOne lib next) Γ e ds
    let ready := seen.isSome || !e.hasLooseBVars
    let x ← lowerOne lib next Γ e {ds with layouts.forks := forks.insert key ready}
    return ⟨x.decls,x.code,x.result,by exact x.grows,x.sound⟩

public def Session.Valid (env : Decls) (s : Lean.Kernel.VM.Table) : Prop := Deferred.Valid env s

@[expose] public def Session.State (env : Decls) :=
  {s : Lean.Kernel.VM.Table // Session.Valid env s}

public def Session.State.empty (env : Decls) : Session.State env :=
  ⟨{},by
    intro q _ _
    constructor
    · change IndexOk env q {}
      exact ⟨by intro i v h; simp at h,by intro i a j h; simp at h,
        by intro i v h; simp at h,by intro i t h; simp at h⟩
    · intro i d k e job body _ _ hit
      simp at hit⟩

def program {e : Expr} {ds : DeclBuffer env} (x : Output env [] e ds) (next : Lower env)
    (blocks : Std.HashMap Nat Code := {}) : Program :=
  -- Release the buffer before appending to its declaration array.
  let signatures := x.decls.layouts.signatures
  let bodies := x.decls.published
  ⟨x.decls, x.code, Lean.Kernel.VM.fields,
    {blocks, bodies, signatures}, Deferred.load next⟩

public def defaultCompileDepth := 4096

public def Correct (env : Decls) (e : Expr) (p : Program) :=
  ∀ fuel depth, Session.Valid env (executeLive p fuel depth).2 ∧
    ((e.hasLooseBVars || e.hasFVar || e.hasMVar) = false →
      (executeLive p fuel depth).1.answer ≠ .undef →
      ∃ n, Spec.evalBool env e n = (executeLive p fuel depth).1.answer)

theorem program_correct {e : Expr} (s : Session.State env)
    {x : Output env [] e (Deferred.resume env s.val)}
    (h : x.data? = some .bool) (next : Lower env) : Correct env e (program x next s.val.blocks) := by
  let p := program x next s.val.blocks
  intro fuel depth
  have loader : Linker.Loader p := Deferred.loader (next := next) rfl rfl
  obtain ⟨keep,valid⟩ := Deferred.finalLink (next := next) s.property x.grows rfl rfl rfl rfl rfl
    (Linker.executed loader fuel depth)
  refine ⟨valid,?_⟩
  intro closed defined
  let s := (executeLive p fuel depth).2
  have replay : (run (freeze p s) fuel false depth).answer = (executeLive p fuel depth).1.answer :=
    Linker.execute_freeze loader fuel defined
  change ∃ n, Spec.evalBool env e n = (executeLive p fuel depth).1.answer
  rw [← replay]
  exact run_nat_sound (c := contextAt env (freeze p s))
    (by change Scalar.maxBits * 8 ≤ 134217728; decide)
    (x.data h (freeze p s) rfl keep) closed (replay ▸ defined)

def compileOrKeep (lib : Thunk (Library env)) (e : Expr) (depth : Nat) (s : Session.State env) :
    Session.State env ⊕ { p : Program // Correct env e p } :=
  let next := lower (env := env) lib.get depth
  let ⟨table, valid⟩ := s
  let { decls, blocks, bodies, signatures, frozen } := table
  let init : DeclBuffer env := {
    Deferred.start env decls bodies (DeclBuffer.empty (env := env)).limit with
    layouts := { signatures } }
  match next.expect .bool [] e init with
  | none => .inl ⟨{ decls, blocks, bodies, signatures := {}, frozen }, valid⟩
  | some x =>
    if h : x.data? = some .bool then
      .inr ⟨program x next blocks,
        program_correct ⟨{ decls, blocks, bodies, signatures, frozen }, valid⟩ h next⟩
    else
      .inl ⟨{ decls, blocks, bodies, signatures := {}, frozen }, valid⟩

/-- The compiler closure shares primitive checks within one environment.
The VM allocates a fresh store and fuel counter for each decision. -/
public structure Session (env : Decls) where
  state : Session.State env
  build : (e : Expr) → Nat → Session.State env → Session.State env ⊕ { p : Program // Correct env e p }

public def Session.empty (env : Decls) (config : Config := {}) : Session env :=
  ⟨.empty env,compileOrKeep (Thunk.mk fun _ => {nums := numerals env, dec := decisions env, config})⟩

def compile (env : Decls) (e : Expr) (depth : Nat) (s : Session env := Session.empty env) :
    Option { p : Program // Correct env e p } :=
  match s.build e depth s.state with
  | .inl _ => none
  | .inr p => some p

public def Session.eval (s : Session env) (e : Expr) (fuel : Nat := defaultFuel)
    (maxDepth : Nat := defaultMaxDepth) (compileDepth : Nat := defaultCompileDepth) :
    LBool × Session env :=
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then (.undef,s) else
  let build := s.build
  match build e compileDepth s.state with
  | .inl keep => (.undef,⟨keep,build⟩)
  | .inr p =>
    let result := executeLive p.val fuel maxDepth
    (result.1.answer,⟨⟨result.2,(p.property fuel maxDepth).1⟩,build⟩)

public theorem Session.eval_sound {s : Session env} {e : Expr} {fuel : Nat}
    {maxDepth : Nat} {compileDepth : Nat}
    (defined : (s.eval e fuel maxDepth compileDepth).1 ≠ .undef) :
    ∃ n, Spec.evalBool env e n = (s.eval e fuel maxDepth compileDepth).1 := by
  unfold eval at defined ⊢
  split at defined
  · contradiction
  · rename_i h
    simp only [h]
    cases comp : s.build e compileDepth s.state with
    | inl _ => simp [comp] at defined
    | inr p =>
      simp only [comp] at defined
      exact (p.property fuel maxDepth).2 (by simpa using h) defined

public def fuelSlices (maxFuel : Nat) : List Nat :=
  ([524288, 4194304].filter (· < maxFuel)) ++ [maxFuel]

public def runProgramSlices {m : Type → Type} [Monad m]
    (p : { p : Program // Correct env e p })
    (build : (e : Expr) → Nat → Session.State env → Session.State env ⊕ { p : Program // Correct env e p })
    (maxDepth : Nat) (shouldStop : m Bool) (fallback : Session env) :
    List Nat → m (LBool × Session env)
  | [] => pure (.undef, fallback)
  | f :: fs => do
    if ← shouldStop then
      return (.undef, fallback)
    let res := executeLive p.val f maxDepth
    let next : Session env := ⟨⟨res.2, (p.property f maxDepth).1⟩, build⟩
    if res.1.answer != .undef || res.1.reason != `fuel || fs.isEmpty then
      return (res.1.answer, next)
    runProgramSlices p build maxDepth shouldStop next fs

public def Session.evalSliced {m : Type → Type} [Monad m]
    (s : Session env) (e : Expr) (shouldStop : m Bool)
    (maxFuel : Nat := defaultFuel) (maxDepth : Nat := defaultMaxDepth)
    (compileDepth : Nat := defaultCompileDepth) : m (LBool × Session env) := do
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then return (.undef, s)
  if ← shouldStop then return (.undef, s)
  let build := s.build
  match build e compileDepth s.state with
  | .inl keep => return (.undef, ⟨keep, build⟩)
  | .inr p =>
    let fallback : Session env := ⟨⟨(executeLive p.val 0 0).2, (p.property 0 0).1⟩, build⟩
    runProgramSlices p build maxDepth shouldStop fallback (fuelSlices maxFuel)

theorem baseIO_bind {α β : Type} (x : BaseIO α) (k : α → BaseIO β)
    (w : ST.Internal.Void IO.RealWorld) :
    (x >>= k) w = let r := x w; k r.val r.state := rfl

theorem runProgramSlices_sound
    {p : { p : Program // Correct env e p }}
    {build : (e : Expr) → Nat → Session.State env → Session.State env ⊕ { p : Program // Correct env e p }}
    {maxDepth : Nat} {shouldStop : BaseIO Bool} {fallback : Session env}
    {slices : List Nat} {w : ST.Internal.Void IO.RealWorld}
    (closed : (e.hasLooseBVars || e.hasFVar || e.hasMVar) = false)
    (defined : ((runProgramSlices p build maxDepth shouldStop fallback slices : BaseIO _) w).val.1 ≠ .undef) :
    ∃ n, Spec.evalBool env e n =
      ((runProgramSlices p build maxDepth shouldStop fallback slices : BaseIO _) w).val.1 := by
  induction slices generalizing fallback w with
  | nil =>
    exact False.elim (defined rfl)
  | cons f fs ih =>
    simp only [runProgramSlices, baseIO_bind] at defined ⊢
    cases hstop : (shouldStop w).val with
    | true =>
      simp only [hstop, ↓reduceIte] at defined
      exact False.elim (defined rfl)
    | false =>
      simp only [hstop, Bool.false_eq_true, ↓reduceIte] at defined ⊢
      cases hcond : ((executeLive p.val f maxDepth).1.answer != .undef ||
          (executeLive p.val f maxDepth).1.reason != `fuel || fs.isEmpty) with
      | true =>
        simp only [hcond, ↓reduceIte] at defined ⊢
        exact (p.property f maxDepth).2 closed defined
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at defined ⊢
        exact ih defined

public theorem Session.evalSliced_sound {s : Session env} {e : Expr}
    {shouldStop : BaseIO Bool} {maxFuel maxDepth compileDepth : Nat}
    {w : ST.Internal.Void IO.RealWorld}
    (defined : ((s.evalSliced e shouldStop maxFuel maxDepth compileDepth : BaseIO _) w).val.1 ≠ .undef) :
    ∃ n, Spec.evalBool env e n =
      ((s.evalSliced e shouldStop maxFuel maxDepth compileDepth : BaseIO _) w).val.1 := by
  unfold evalSliced at defined ⊢
  cases hopen : (e.hasLooseBVars || e.hasFVar || e.hasMVar) with
  | true =>
    simp only [hopen, ↓reduceIte] at defined
    exact False.elim (defined rfl)
  | false =>
    simp only [hopen, Bool.false_eq_true, ↓reduceIte, baseIO_bind] at defined ⊢
    cases hstop : (shouldStop w).val with
    | true =>
      simp only [hstop, ↓reduceIte] at defined
      exact False.elim (defined rfl)
    | false =>
      simp only [hstop, Bool.false_eq_true, ↓reduceIte] at defined ⊢
      cases comp : s.build e compileDepth s.state with
      | inl _ =>
        simp only [comp] at defined
        exact False.elim (defined rfl)
      | inr p =>
        simp only [comp] at defined ⊢
        exact runProgramSlices_sound hopen defined

public def evaluate (env : Decls) (e : Expr) (fuel : Nat := defaultFuel) : LBool :=
  ((Session.empty env).eval e fuel).1

public theorem evaluate_sound {env : Decls} {e : Expr} {fuel : Nat}
    (defined : evaluate env e fuel ≠ .undef) :
    ∃ n, Spec.evalBool env e n = evaluate env e fuel :=
  Session.eval_sound (s := Session.empty env) (e := e) (fuel := fuel) defined

end Lean.Kernel.VM.Core
