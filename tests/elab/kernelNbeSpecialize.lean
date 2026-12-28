module
import Lean
import all Lean.Kernel.Nbe.Basic
import all Lean.Kernel.Nbe.Derive
import all Lean.Kernel.Nbe.Builtin
import all Lean.Kernel.Nbe
import all Lean.Kernel.Nbe.Compiler
import all Lean.Kernel.Nbe.Machine
import all Lean.Kernel.Nbe.ByteEq
import all Lean.Kernel.Nbe.Numeric

/-!
Test specialization of nested matches, recursive calls, constructor fields and unused branches.
Check partial applications, wrong arities and reuse of compiled code between reductions.
-/

open Lean Lean.Kernel.Nbe
open Lean.Kernel.Nbe.Machine hiding evalBool

namespace SpecializeTest

inductive Label where
  | none
  | one (n : Nat)
  | two (x y : Nat)

def choose (x : Label) (k : Nat → Nat → Nat) (z : Nat) : Nat :=
  match x with
  | .none => z
  | .one n => k z n
  | .two a b => k b a

def nested (a b : Label) : Bool :=
  match a, b with
  | .two x y, .one z => x + z == y
  | .one _, .two .. => false
  | _, _ => true

def ignored : Nat := Nat.pow 3 4294967296

def pass := choose (.two 7 11) Nat.sub ignored == 4
def fail := choose (.one 7) Nat.sub 11 == 18
def partialCall := (fun f => f Nat.sub 11) (choose (.one 7)) == 4
def nestedTrue := nested (.two 7 11) (.one 4)
def nestedFalse := nested (.one 4) (.two 7 11)
def appendTrue := ([2,3,5] ++ [7,11]) == [2,3,5,7,11]
def appendFalse := ([2,3,5] ++ [7,11]) == [2,3,5,11,7]
def custom := @HAdd.hAdd Nat Nat Nat ⟨Nat.sub⟩ 11 7 == 4

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin .. := Fast.compile ctx ``Label.casesOn 1
    | throwError "expected a specialized eliminator"
  let .builtin .. := Fast.compile ctx ``choose 0
    | throwError "expected a specialized matcher"
  let .stuck := (Fast.compile ctx ``choose 1).run [] | throwError "wrong universe arity"
  let .stuck := (Fast.compile {ctx with env := (← mkEmptyEnvironment).toKernelEnv} ``choose 0).run []
    | throwError "used a definition from another environment"
  for (decl, answer) in [(``pass,true), (``fail,false), (``partialCall,true), (``nestedTrue,true),
      (``nestedFalse,false), (``appendTrue,true), (``appendFalse,false), (``custom,true)] do
    let e := mkConst decl
    let expected := if answer then LBool.true else .false
    for slots in [0,1,16,8192] do
      let r := evalBool ctx.env e 50000 (cacheSize := slots)
      unless r == expected && r == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "incorrect reduction of {decl} with {slots} slots"
    let actual ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
    unless actual == toExpr answer do throwError "unexpected WHNF for {decl}"

run_meta do
  let env := (← getEnv).toKernelEnv
  let limit : USize := 134217728
  let ctx : Context := ⟨env, limit.toNat⟩
  let cache : CodeCache env limit ← IO.mkRef #[]
  for (decl, answer) in [(``pass, LBool.true), (``fail, .false), (``pass, .true)] do
    let a ← evalBoolCached env (mkConst decl) limit cache
    unless a == answer do throwError "incorrect cached answer for {decl}"
    let table ← cache.get
    unless !table.isEmpty do throwError "empty code cache after {decl}"
    let (a, _) := Fast.resolve (ctx := ctx) table ``choose 0
    let (b, _) := Fast.resolve (ctx := ctx) table ``choose 0
    unless ptrEq a b do throwError "missing compiled switch after {decl}"
  let a ← evalBoolCached env (mkBVar 0) limit cache
  unless a == .undef do throwError "accepted an open expression"

end SpecializeTest

-- Both the original call and the continuation have to pass the rule checker.
run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for (name, arity) in [(``List.append,1), (``List.map,2), (``List.foldr,2)] do
    let .loop .. := Fast.compile ctx name arity | throwError "expected certified loop for {name}"
    let .stuck := (Fast.compile ctx name (arity+1)).run [] | throwError "wrong universe count"
  let empty := {ctx with env := (← mkEmptyEnvironment).toKernelEnv}
  let .stuck := (Fast.compile empty ``List.append 1).run [] | throwError "missing append"
  let .stuck := (Fast.compile empty ``List.map 2).run [] | throwError "missing map"

def overlap := ([2,5,7].map (· * 3) ++ [1,2]).foldr Nat.sub 1 == 6
def order := ([2,3].map (· * 2) ++ [1,2]).foldr (fun a b => 10*b+a) 0 == 2164

run_meta do
  for name in [``overlap, ``order] do
    let e := mkConst name
    let env ← getEnv
    let a ← ofExceptKernelException (Kernel.whnf env {} e)
    let expected := if a.isConstOf ``Bool.true then LBool.true else .false
    for slots in [0,1,16,8192] do
      let v := evalBool env.toKernelEnv e 50000 (cacheSize := slots)
      unless v == expected do throwError "disagreement for {name} with {slots} slots"

-- The accumulator is a delayed application and may be discarded by the next step.
def digits := [3,0,9].foldl (fun r x => r * 10 + x) 0 == 309
def lastDigit := [3,0,9].foldl (fun _ x => x) SpecializeTest.ignored == 9
def lengthCheck := [1,2,3,4,5].length == 5 && ([] : List Nat).length == 0
def lengthWrong := [1,2,3,4,5].length == 0

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for (name, arity) in [(``List.length,1), (``List.foldl,2)] do
    let .loop .. := Fast.compile ctx name arity | throwError "expected certified loop for {name}"
    let .stuck := (Fast.compile ctx name 0).run [] | throwError "wrong universe count"
  for (name, answer) in [(``digits,true), (``lastDigit,true), (``lengthCheck,true), (``lengthWrong,false)] do
    for slots in [0,1,16,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == (if answer then LBool.true else .false) do throwError "wrong value for {name}"

def oddValues := [0,1,2,3,4,5].filterMap fun n =>
  if n % 2 == 1 then some (n * 2) else none
def oddsOk := oddValues == [2,6,10]
def oddsWrong := oddValues == [2,6]
def skipAll := ([0,1,2,3].filterMap fun _ => (none : Option Nat)).isEmpty
def lazyPayload :=
  ([1,2].filterMap fun _ => some SpecializeTest.ignored).length == 2

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .loop .. := Fast.compile ctx ``List.filterMap 2 | throwError "expected filterMap loop"
  for (name, answer) in [(``oddsOk,true), (``oddsWrong,false), (``skipAll,true), (``lazyPayload,true)] do
    for slots in [0,1,32,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == (if answer then LBool.true else .false) do throwError "wrong value for {name}"

-- Even a standard heterogeneous wrapper may contain a nonstandard operation.
@[instance_reducible] def reverseAdd : Add Nat := ⟨fun x y => y - x⟩
def withInstance (i : Add Nat) (x y : Nat) := @HAdd.hAdd Nat Nat Nat (@instHAdd Nat i) x y
def regularAdd := withInstance instAddNat 4 9 == 13
def swappedAdd := withInstance reverseAdd 4 9 == 5
def nestedAdd := withInstance ⟨Nat.mul⟩ 4 9 == 36
def methodCheck := ((13 - 3) * 7 / 4) % 8 == 1

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``HAdd.hAdd,``HMul.hMul,``HSub.hSub,``HDiv.hDiv,``HMod.hMod] do
    let .method .. := Fast.compile ctx name 3 | throwError "expected specialized method for {name}"
    let .stuck := (Fast.compile ctx name 2).run [] | throwError "wrong universe count"
  for name in [``regularAdd,``swappedAdd,``nestedAdd,``methodCheck] do
    for slots in [0,1,16,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == .true do throwError "wrong implementation for {name}"

def cut := [3,5,7,9]
def sliceCheck := cut.take 2 == [3,5] && cut.drop 2 == [7,9]
def sliceEdge := cut.take 0 == [] && cut.drop 0 == cut &&
  cut.take 10 == cut && cut.drop 10 == []
def sliceLarge := cut.drop (2^128) == [] && cut.take (2^128) == cut
def lazyCut := (List.take 0 (List.replicate SpecializeTest.ignored 1)).isEmpty

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``List.take,``List.drop] do
    let .loop .. := Fast.compile ctx name 1 | throwError "expected specialized loop for {name}"
    let .stuck := (Fast.compile ctx name 2).run [] | throwError "wrong universe count"
  for name in [``sliceCheck,``sliceEdge,``sliceLarge,``lazyCut] do
    for slots in [0,1,16,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == .true do throwError "incorrect slice in {name}"

-- A match can scrutinize a computation on its inputs.
def selectCmp (x y : Nat) (a b : Nat) : Nat := if x ≤ y then a else b
def selectLazy := selectCmp 1 4 5 SpecializeTest.ignored == 5 &&
  selectCmp 4 1 SpecializeTest.ignored 7 == 7

open Lean Elab Command in
run_cmd do
  let id := mkIdent `NbeEnum
  let ctors ← (Array.range 240).mapM fun i =>
    `(Lean.Parser.Command.ctor| | $(mkIdent (Name.mkSimple s!"c{i}")):ident)
  elabCommand (← `(inductive $id where $ctors*))

def enumCheck := NbeEnum.c0.ctorIdx == 0 && NbeEnum.c127.ctorIdx == 127 &&
  NbeEnum.c239.ctorIdx == 239

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin .. := Fast.compileBase ctx ``ite 1 | throwError "expected switch for general ite"
  let .apply .. := Fast.compile ctx ``ite 1 | throwError "expected Boolean guard shortcut"
  for (name, arity) in [(``dite,1), (``selectCmp,0), (``NbeEnum.ctorIdx,0)] do
    let .builtin .. := Fast.compile ctx name arity | throwError "expected switch for {name}"
  for name in [``selectLazy, ``enumCheck] do
    for slots in [0,1,16,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == .true do throwError "incorrect switch for {name}"

-- Both the initial call and the recursive step must follow the checked equations.
def cutDown : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x < 6 then x else cutDown n (x - 5) + 1

def repeatedMul : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x ≤ 200 then repeatedMul n (x * 3) else x

noncomputable def descend (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun _ f x => Bool.rec (motive := fun _ => Nat) x (f (Nat.div x 3)).succ (Nat.ble 3 x)) n n

noncomputable def quotientLoop (fuel x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun y => y)
    (fun _ f y => Bool.rec (motive := fun _ => Nat) y (f (Nat.div y 5)) (Nat.ble 17 y)) fuel x

noncomputable def largeQuotients : Bool :=
  descend (3^4096) == 4097 && quotientLoop 2000 (5^3072) == 5^1072 &&
  quotientLoop 4096 (5^3072) == 5 && quotientLoop 3 16 == 16 &&
  quotientLoop 0 37 == 37

run_meta do
  let env := (← getEnv).toKernelEnv
  let e := mkConst ``largeQuotients
  unless evalBool env e 400 == .true do throwError "expected batched divisions"
  unless evalBool env e 400 (maxBytes := 16) == .undef do throwError "ignored numeral limit"
  let ctx : Context := ⟨env, 134217728⟩
  for name in [``quotientLoop, ``descend] do
    let some _ := Numeric.compile? ctx name 0 | throwError "expected a numeric program"

def wrongTail : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x ≤ 200 then wrongTail n (x + n) else x

noncomputable def numericTest := cutDown 50 39 == 11 && cutDown 1 11 == 7 &&
  cutDown 0 123 == 123 && repeatedMul 32 1 == 243 && repeatedMul 32 400 == 400 &&
  descend 81 == 5 && descend 0 == 0 && descend (2^128) == 82 && wrongTail 3 0 == 3

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``cutDown, ``repeatedMul, ``descend] do
    let .numeric .. := Fast.compile ctx name 0 | throwError "expected numeric loop for {name}"
    let .stuck := (Fast.compile ctx name 1).run [] | throwError "wrong universe count"
  if let .numeric .. := Fast.compile ctx ``wrongTail 0 then
    throwError "accepted a state update depending on the predecessor"
  for slots in [0,1,16,8192] do
    let e := mkConst ``numericTest
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "numeric loop disagreed"
  let actual ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkConst ``numericTest))
  unless actual == toExpr true do throwError "unexpected WHNF"

def byOrd (o : Ord Nat) (x y : Nat) := @Ord.compare Nat o x y
def repackOrd (o : Ord Nat) (x y : Nat) := byOrd ⟨@Ord.compare Nat o⟩ x y
def byKey (f : Nat → Nat) (x y : Nat) := compareOn f x y
def byReverseKey (f : Nat → Nat) (x y : Nat) :=
  @compareOn Nat Nat ⟨fun a b => compare b a⟩ f x y
def descendingKey (x : Nat) := 10 - x
@[instance_reducible] def descendingOrd : Ord Nat := ⟨compareOn descendingKey⟩
@[instance_reducible] def differentOrd : Ord Nat := ⟨byReverseKey descendingKey⟩
def ordOK := byOrd instOrdNat 0 1 == .lt && byOrd instOrdNat 3 3 == .eq &&
  byOrd instOrdNat (2^99+1) (2^99) == .gt &&
  repackOrd instOrdNat 1 4 == .lt && repackOrd ⟨fun _ _ => .gt⟩ 1 4 == .gt &&
  byKey (10 - ·) 2 4 == .gt && byKey (· % 7) 3 10 == .eq &&
  byReverseKey (· + 1) 3 4 == .gt &&
  repackOrd descendingOrd 2 4 == .gt && repackOrd differentOrd 2 4 == .lt &&
  byOrd ⟨fun _ _ => .eq⟩ 0 1 == .eq && byOrd ⟨fun _ _ => .gt⟩ 0 1 == .gt

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .order .. := Fast.compile ctx ``Ord.compare 1 | throwError "expected ordering shortcut"
  let .order .. := Fast.compile ctx ``compareOn 2 | throwError "expected key comparison"
  let lookup := fun n => if n == ``compareOn then none else ctx.env.find? n
  let partialEnv := { ctx with env := .custom lookup 1024 1024 }
  let .order .. := Fast.compile partialEnv ``Ord.compare 1
    | throwError "ordinary comparison depends on compareOn"
  if let .order .. := Fast.compile partialEnv ``compareOn 2 then
    throwError "specialized an unavailable compareOn"
  let some _ := Order.key? ctx (.mk (mkConst ``descendingOrd) #[])
    | throwError "missed key function"
  for name in [``differentOrd, ``instOrdNat] do
    if (Order.key? ctx (.mk (mkConst name) #[])).isSome then
      throwError "incorrect key function for {name}"
  let .stuck := (Fast.compile ctx ``compareOn 1).run [] | throwError "wrong universe count"
  let .stuck := (Fast.compile ctx ``Ord.compare 0).run [] | throwError "wrong universe count"
  for slots in [0,1,16,8192] do
    let e := mkConst ``ordOK
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "wrong comparison method"

namespace SpecializeTest

def fieldChain (arg : Option (Label × Option Label)) (d : Nat) : Nat :=
  match arg with
  | none => d
  | some (l,r) =>
    match l with
    | .two a b =>
      match r with
      | some (.one c) => 1000*d + 100*a + 10*b + c
      | _ => a + b
    | .one a => d + a
    | .none => 0

def chainOK := fieldChain (some (.two 3 2, some (.one 1))) 4 == 4321 &&
  fieldChain (some (.two 3 2, none)) 4 == 5 && fieldChain (some (.one 3, none)) 4 == 7 &&
  fieldChain (some (.none, some (.one ignored))) 4 == 0 && fieldChain none 4 == 4

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin .. := Fast.compile ctx ``fieldChain 0 | throwError "expected nested switch"
  for slots in [0,1,16,8192] do
    let e := mkConst ``chainOK
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect field index"

end SpecializeTest

def openCons (x : Nat) (t : List Nat) := ((x+1) :: (x+2) :: t).map (fun n => n+x)
def literalLoop := openCons 7 [1,2] == [15,16,8,9] &&
  (List.take 2 [3,5,SpecializeTest.ignored]).foldl Nat.add 0 == 8

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let h := mkRawNatLit 17
  let cons := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) h (mkConst ``cut)
  let .done (.ctor ``List.cons [.mk (.lit (.natVal 17)) _, _]) :=
    forceList (.thunk 1 cons #[]) .done | throwError "expected direct constructor"
  let bad := mkApp3 (mkConst ``List.cons) (mkConst ``Nat) h (mkConst ``cut)
  let .force .. := forceList (.mk bad #[]) .done | throwError "ignored universe arity"
  for slots in [0,1,16,8192] do
    let e := mkConst ``literalLoop
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect substitution in list"

def oddPredicate := [3,0,1,7,8].filter (fun n => n % 2 == 1) == [3,1,7]
def shortCircuit := [9,SpecializeTest.ignored].any (· == 9) &&
  ![0,SpecializeTest.ignored].all (· == 9) &&
  ([] : List Nat).all (fun _ => false) && !([] : List Nat).any (fun _ => true)
def nestedLists := [[1,2],[],[3],[4,5]].flatten == [1,2,3,4,5] &&
  (([] : List (List Nat)).flatten.isEmpty) && [[],[5],[]].flatten == [5]

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``List.all,``List.any,``List.filter,``List.flatten] do
    if name == ``List.all then
      let .reduce _ slow := (Fast.compile ctx name 1).run [.nil, .nil, .nil]
        | throwError "expected compiled traversal"
      let .loop .. := Fast.compileBase ctx name 1 | throwError "expected fallback loop"
      let .force .nil _ := slow () | throwError "failed to resume the fallback loop"
    else
      let .loop .. := Fast.compile ctx name 1 | throwError "expected loop for {name}"
    let .stuck := (Fast.compile ctx name 2).run [] | throwError "wrong universe count"
  for name in [``oddPredicate, ``shortCircuit, ``nestedLists] do
    for slots in [0,1,16,8192] do
      let v := evalBool ctx.env (mkConst name) 50000 (cacheSize := slots)
      unless v == .true do throwError "wrong result for {name}"

namespace SpecializeTest

def backwards := @List.beq Nat ⟨fun a b => a > b⟩ [3,5] [1,4]
def opposite := @List.beq Nat ⟨fun a b => a > b⟩ [1,4] [3,5]
def equalEmpty := ([] : List Nat) == [] && !([1] == []) && !([] == [1])
def unequal := [3,ignored] == [4,ignored]
def byteEq := "λ🦀".toUTF8.data.toList == "λ🦀".toUTF8.data.toList &&
  !("λ🦀".toUTF8.data.toList == "λ🦁".toUTF8.data.toList)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .equal .. := Fast.compile ctx ``List.beq 1 | throwError "expected list comparison"
  let .stuck := (Fast.compile ctx ``List.beq 0).run [] | throwError "wrong universe count"
  for (decl, answer) in [(``backwards,true), (``opposite,false), (``equalEmpty,true),
      (``unequal,false), (``byteEq,true)] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == (if answer then .true else .false) &&
          v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong result for {decl}"

end SpecializeTest

namespace SpecializeTest

def hashBytes (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun n b => n * 257 + b.toNat) 7

def hashList (bs : List UInt8) : Nat :=
  bs.foldl (fun n b => n * 13 + b.toNat) 3

def reversed (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun n b => b.toNat * 257 + n) 7

def checkBytes :=
  hashBytes "" == 7 && hashBytes "ABC" == ((7*257+65)*257+66)*257+67 &&
  hashBytes "λ" == (7*257+206)*257+187 &&
  hashList [1,2,3] == ((3*13+1)*13+2)*13+3 && reversed "AB" == 66*257+(65*257+7)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .byteFold .. := Fast.compile ctx ``hashBytes 0 | throwError "expected byte fold"
  if let .byteFold .. := Fast.compile ctx ``reversed 0 then throwError "reordered arguments"
  if let .byteFold .. := Fast.compile ctx ``hashBytes 1 then throwError "wrong universe count"
  if let .byteFold .. := Fast.compile {ctx with maxBytes := 8} ``hashBytes 0 then
    throwError "insufficient size limit for UInt8.ofNat"
  for slots in [0,1,16,8192] do
    let e := mkConst ``checkBytes
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "wrong fold result"

end SpecializeTest

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let bytes := "abc".toUTF8
  let tail := Closure.byteList bytes 1
  let packed := ByteData.check ctx
  unless packed do throwError "expected packed byte support"
  if ByteData.check {ctx with maxBytes := 63} then throwError "ignored numeral limit"
  if ByteData.check {ctx with env := (← mkEmptyEnvironment).toKernelEnv} then
    throwError "missing UInt8 definitions"
  let .done .. := checkData ctx packed (bool true) 11 [tail] [tail]
    | throwError "packed comparison unavailable"
  for (fuel,rhs) in [(10,tail), (11,Closure.byteList bytes 0),
      (11,Closure.byteList "abd".toUTF8 1)] do
    let .force .. := checkData ctx packed (bool true) fuel [tail] [rhs]
      | throwError "skipped necessary checks"
  let .force .. := checkData ctx packed (bool true) 11 [tail,tail] [tail,tail]
    | throwError "skipped remaining fields"

def lengthDelayed := (List.replicate 130 SpecializeTest.ignored).length == 130

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .stuck := lengthLoop ctx 0 0 (.byteList "x".toUTF8 0)
    | throwError "expected length fuel exhaustion"
  let e := mkConst ``lengthDelayed
  for slots in [0,1,16,8192] do
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "unexpected long-list length"

namespace SpecializeTest

def allLess := decide (∀ x ∈ [3,0,9,10], x < 11)
def notAllLess := @decide _ (@List.decidableBAll Nat (fun x => x < 11) (fun x => Nat.decLt x 11) [0,11,ignored])
def allEmpty := decide (∀ x ∈ ([] : List Nat), x < 0)
def dependent := decide (∀ x ∈ [1,2,3], x * x ≥ x)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .decideList .. := Fast.compile ctx ``List.decidableBAll 1
    | throwError "expected universal decision"
  let .stuck := (Fast.compile ctx ``List.decidableBAll 2).run []
    | throwError "wrong universe count"
  for (decl, answer) in [(``allLess,true), (``notAllLess,false), (``allEmpty,true), (``dependent,true)] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == (if answer then .true else .false) &&
          v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong result for {decl}"

end SpecializeTest

namespace SpecializeTest

def naturalSum := [1,2,3,4].sum == 10 && ([] : List Nat).sum == 0 &&
  (List.replicate 64 (2^80)).sum == 2^86
def differentSum := (@List.sum Nat ⟨Nat.sub⟩ ⟨2⟩ [10,5]) == 7 &&
  (@List.sum Nat instAddNat ⟨17⟩ [1,2]) == 20
def sumMap := ([1,2,3,4].map (· * 9)).sum == 90 && ([].map Nat.succ).sum == 0

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .sum .. := Fast.compile ctx ``List.sum 1 | throwError "expected sum loop"
  let .stuck := (Fast.compile ctx ``List.sum 0).run [] | throwError "wrong universe count"
  for decl in [``naturalSum,``differentSum,``sumMap] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong sum for {decl}"

end SpecializeTest

namespace SpecializeTest

def isPair (x : Label) := match x with
  | .two _ _ => true
  | _ => false

def pairHead (x : Label) := match x with
  | .two n _ => n
  | _ => 0

def literalPair := isPair (.two ignored ignored) && pairHead (.two 17 ignored) == 17

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin _ plan := Fast.compile ctx ``isPair 0 | throwError "expected switch"
  let head := mkConst ``Label.two
  let val := mkApp2 head (mkConst ``ignored) (mkConst ``ignored)
  let .done (.ctor ``Bool.true []) := plan.switch.run #[.thunk 1 val #[]] []
    | throwError "expected direct branch"
  for e in [head, mkApp head val, mkApp val val, mkApp2 (mkConst ``Label.two [.zero]) val val] do
    let .force .. := plan.switch.run #[.mk e #[]] []
      | throwError "direct branch for malformed constructor"
  for slots in [0,1,16,8192] do
    let v := evalBool ctx.env (mkConst ``literalPair) 50000 (cacheSize := slots)
    unless v == .true do throwError "wrong constructor field"

end SpecializeTest

namespace SpecializeTest

def mergeNumbers : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x ≤ y then x :: mergeNumbers n xs (y::ys) else y :: mergeNumbers n (x::xs) ys

abbrev Item := Nat × Bool

def mergePairs : Nat → List Item → List Item → List Item
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x :: mergePairs n xs (y::ys) else y :: mergePairs n (x::xs) ys

def decreasing : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if y ≤ x then x :: decreasing n xs (y::ys) else y :: decreasing n (x::xs) ys

def mergeCheck :=
  mergeNumbers 10 [1,3,4,8] [2,3,7] == [1,2,3,3,4,7,8] &&
  mergeNumbers 1 [1,6] [2,4] == [1,6,2,4] &&
  mergeNumbers 0 [9] [3] == [9,3] && mergeNumbers 1 [5] [] == [5] &&
  mergeNumbers 1 [] [6] == [6] &&
  mergePairs 4 [(1,true),(2,false)] [(1,false)] == [(1,true),(1,false),(2,false)] &&
  decreasing 4 [4,2] [3,1] == [4,3,2,1]

def mergeLazy := (mergeNumbers 4 [1,ignored] [3]).head? == some 1

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .merge false .. := Fast.compile ctx ``mergeNumbers 0 | throwError "expected numeric merge"
  let .merge true .. := Fast.compile ctx ``mergePairs 0 | throwError "expected pair merge"
  if let .merge .. := Fast.compile ctx ``decreasing 0 then throwError "ignored order"
  if let .merge .. := Fast.compile ctx ``mergePairs 1 then throwError "wrong universe count"
  for decl in [``mergeCheck,``mergeLazy] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong result for {decl}"

end SpecializeTest

namespace SpecializeTest

def bytesEqual := "abcλ".toByteArray.data.toList == "abcλ".toByteArray.data.toList
def bytesUnequal := "abcλ".toByteArray.data.toList == "abcμ".toByteArray.data.toList
def bytesCustom := @List.beq UInt8 ⟨fun _ _ => false⟩ "abc".toByteArray.data.toList "abc".toByteArray.data.toList

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .equal _ true .. := Fast.compile ctx ``List.beq 1 | throwError "expected packed comparison"
  let .equal _ false .. := Fast.compile {ctx with maxBytes := 8} ``List.beq 1
    | throwError "ignored numeral limit"
  let b := "xλ".toUTF8
  let self := Closure.mk (mkApp2 (mkConst ``instBEqOfDecidableEq [0])
    (mkConst ``UInt8) (mkConst ``instDecidableEqUInt8)) #[]
  unless sameBytes self (.byteList b 1) (.byteList b 1) do throwError "missed equal tails"
  if sameBytes self (.byteList b 0) (.byteList b 1) then throwError "ignored byte offset"
  if sameBytes self (.byteList b 0) (.byteList "xμ".toUTF8 0) then throwError "ignored byte values"
  if sameBytes Builtin.dead (.byteList b 0) (.byteList b 0) then throwError "ignored comparison"
  for (decl, answer) in [(``bytesEqual,true),(``bytesUnequal,false),(``bytesCustom,false)] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == (if answer then .true else .false) &&
          v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong comparison for {decl}"

end SpecializeTest

namespace SpecializeTest

def splitSort : Nat → List Item → List Item
  | 0, l => l
  | n+1, l => if l.length ≤ 1 then l else
      mergePairs l.length (splitSort n (l.take (l.length / 2))) (splitSort n (l.drop (l.length / 2)))

def splitNumbers : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l => if l.length ≤ 1 then l else
      mergeNumbers l.length (splitNumbers n (l.take (l.length / 2))) (splitNumbers n (l.drop (l.length / 2)))

def wrongSlice : Nat → List Nat → List Nat
  | 0, l => l
  | n+1, l => if l.length ≤ 1 then l else
      mergeNumbers l.length (wrongSlice n (l.take (l.length / 2))) (wrongSlice n (l.drop (l.length / 3)))

def splitCheck :=
  splitNumbers 5 [9,1,7,3,2,6,6] == [1,2,3,6,6,7,9] &&
  splitNumbers 0 [9,1,7] == [9,1,7] &&
  splitNumbers 1 [9,1,7,3] == [7,3,9,1] &&
  splitNumbers 4 [] == [] && splitNumbers 4 [9] == [9] &&
  splitSort 4 [(3,false),(2,true),(3,true),(0,false)] == [(0,false),(2,true),(3,false),(3,true)] &&
  wrongSlice 1 [1,2] == [1,1,2]

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .sortLoop false .. := Fast.compile ctx ``splitNumbers 0 | throwError "expected numeric sort"
  let .sortLoop true .. := Fast.compile ctx ``splitSort 0 | throwError "expected keyed sort"
  if let .sortLoop .. := Fast.compile ctx ``wrongSlice 0 then throwError "ignored divisor"
  if let .sortLoop .. := Fast.compile ctx ``splitNumbers 1 then throwError "wrong universe count"
  for slots in [0,1,16,8192] do
    let e := mkConst ``splitCheck
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "wrong result for recursive split"

end SpecializeTest

namespace SpecializeTest

def strictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def differentNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 1
  | m + 1 => k (m + 1)

def strictCheck :=
  strictNat 0 (· == 0) && strictNat 32 (· == 32) &&
  strictNat (2^350 >>> 70) (· == 2^280) &&
  differentNat 0 (· == 1) && strictNat 4 (fun n => (n + ·)) 5 == 9

def words :=
  (18446744073709551618 : Int64).toBitVec.toNat == 2 &&
  (18446744073709551618 : UInt64).toBitVec.toNat == 2 &&
  (65540 : Int16).toBitVec.toNat == 4 &&
  (4294967299 : UInt32).toBitVec.toNat == 3 &&
  (257 : UInt8).toBitVec.toNat == 1 &&
  (@OfNat.ofNat Int64 11 ⟨37⟩).toBitVec.toNat == 37 &&
  (BitVec.ofNat 80 65537).toNat == 65537

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .strictNat .. := Fast.compile ctx ``strictNat 0 | throwError "expected strict argument"
  if let .strictNat .. := Fast.compile ctx ``differentNat 0 then throwError "wrong continuation"
  let .word .. := Fast.compile ctx ``BitVec.toNat 0 | throwError "expected word conversion"
  for decl in [``strictCheck,``words] do
    for slots in [0,1,16,8192] do
      let e := mkConst decl
      let v := evalBool ctx.env e 50000 (cacheSize := slots)
      unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
        throwError "wrong result for {decl}"

end SpecializeTest

namespace SpecializeTest

def memberCheck :=
  List.elem 4 [1,2,3,4,ignored] && !(List.elem 4 [1,2,3]) &&
  !(List.elem 0 []) && @List.elem Nat ⟨fun a b => a < b⟩ 4 [3,5] &&
  !(@List.elem Nat ⟨fun a b => a < b⟩ 4 [3,4]) &&
  (["cat", "dog"].map String.toList).contains "dog".toList

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .elem .. := Fast.compile ctx ``List.elem 1 | throwError "expected membership loop"
  let .stuck := (Fast.compile ctx ``List.elem 0).run [] | throwError "ignored universe count"
  for slots in [0,1,16,8192] do
    let e := mkConst ``memberCheck
    let v := evalBool ctx.env e 50000 (cacheSize := slots)
    unless v == .true && v == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "wrong result for membership test"

end SpecializeTest

namespace SpecializeTest

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin _ plan := Fast.compile ctx ``isPair 0 | throwError "expected switch"
  let arg := byteHead 102
  let e := mkApp (mkConst ``ByteArray.Internal.parseFirstByte) (.bvar 0)
  let .delay .. := Builtin.choose plan.switch [] #[] [] (.mk e #[arg])
    | throwError "missing delay on repeated scrutinee"
  let .force .. := Builtin.choose plan.switch [] #[] [] (.mk e #[.thunk 1 e #[arg]])
    | throwError "unnecessary delay on open input"

end SpecializeTest

namespace SpecializeTest

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let some (.recInfo r) := ctx.env.find? ``Label.rec | throwError "expected recursor"
  let rule :: _ := r.rules | throwError "expected a rule"
  let inputs := (List.range r.getFirstIndexIdx).map Builtin.Slot.input
  let compile := Builtin.branchWith (fun _ _ _ _ => none) 0 0 ctx inputs.length inputs.reverse []
  let good := compile rule
  let bad := compile {rule with ctor := ``Label.one, rhs := .bvar 0}
  let idx := Builtin.index Builtin.Branch.name [bad,good]
  let .stuck := Builtin.fire [] idx #[] [] ``Label.one [] | throwError "accepted malformed rule"
  unless good.code.get.isSome do throwError "failed to bind shared parameters"
  if (compile { rule with rhs := .bvar 0 }).code.get.isSome then
    throwError "a rule with too few lambdas must not use a shared substitution"

end SpecializeTest

namespace SpecializeTest

def classify (defaultValue : Option Nat) : Label → Option Nat
  | .none => defaultValue
  | .one n => some n
  | .two .. => none

def selectLabels : Bool :=
  let xs := [Label.two 1 2, .one 5, .none, .two 6 7]
  xs.filterMap (classify (some 4)) == [5,4] &&
  (xs.filter (fun x => match x with | .none => true | _ => false)).length == 1

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let body := mkApp (mkConst ``classify) (.bvar 0)
  let fn := Closure.mk body #[Builtin.dead]
  let .selector _ test := specializeTest ctx fn | throwError "expected callback selector"
  let some ``Option.none := test (mkApp2 (mkConst ``Label.two) (.bvar 1) (.bvar 0))
    | throwError "did not recognize constant branch"
  if (test (mkConst ``Label.none)).isSome then throwError "ignored captured variable"
  if (test (mkApp (mkConst ``Label.two) (.bvar 0))).isSome then throwError "accepted partial constructor"
  unless evalBool ctx.env (mkConst ``selectLabels) 50000 == .true do throwError "wrong labels"

example : selectLabels = true := by decide +kernel

end SpecializeTest

open Lean.Kernel.Nbe.Derive in
run_meta do
  let p := Pattern.app (.hole 0) (.hole 1)
  let e := mkApp (.bvar 0) (.bvar 1)
  unless Pattern.fits 6 [p,p] && !Pattern.fits 5 [p,p] &&
      fits 6 [e,e] && !fits 5 [e,e] && p.measure 1 == 0 do
    throwError "incorrect size bound on a shared expression"

namespace SpecializeTest

def unusualNat := @OfNat.ofNat Nat 5 ⟨7⟩

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let ok := checkedNatLiteral ctx
  unless ok do throwError "could not validate the natural numeral instance"
  let literal := mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) (mkRawNatLit 17)
    (mkApp (mkConst ``instOfNatNat) (mkRawNatLit 17))
  let k := fun (x : Number) => Action.done (.nat x)
  let .done (.nat (.lit 17)) := operand ctx ok (.thunk 3 literal #[]) k
    | throwError "ordinary numeral took the long path"
  let .stuck := operand {ctx with maxBytes := 0} ok (.mk literal #[]) k
    | throwError "skipped the size check"
  let .force .. := operand ctx false (.mk literal #[]) k
    | throwError "used a shortcut without its certificate"
  let e := mkApp2 (mkConst ``Nat.beq) (mkConst ``unusualNat) (mkRawNatLit 7)
  unless evalBool ctx.env e 50000 == .true do throwError "ignored a custom numeral instance"

example : unusualNat = 7 := by decide +kernel

end SpecializeTest

namespace SpecializeTest

inductive Dictionary where
  | empty
  | bin (key value : Nat) (left right : Dictionary)

def search (needle : Nat) : Dictionary → Option Nat
  | .empty => none
  | .bin k v l r =>
    bif Nat.beq needle k then some v else bif Nat.ble needle k then search needle l else search needle r

def swapped (needle : Nat) : Dictionary → Option Nat
  | .empty => none
  | .bin k v l r =>
    bif Nat.beq needle k then some v else bif Nat.ble needle k then swapped needle r else swapped needle l

def dictionary := Dictionary.bin 9 2 (.bin 11 7 .empty .empty) (.bin 16 6 .empty .empty)
def dictionaryTest :=
  search 9 dictionary == some 2 && search 11 dictionary == none && search 16 dictionary == some 6 &&
    swapped 11 dictionary == some 7 && search 5 .empty == none

example : dictionaryTest = true := by decide +kernel

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .search .. := Fast.compile ctx ``search 0 | throwError "expected a numeric search"
  if let .search .. := Fast.compile ctx ``swapped 0 then throwError "accepted swapped branches"
  for slots in [0,1,4096] do
    let e := mkConst ``dictionaryTest
    let r := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless r == .true && r == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "wrong tree lookup"

end SpecializeTest

namespace SpecializeTest

def scalarCheck : Bool :=
  strictNat (Nat.shiftRight 18446744073709551622 (Nat.mul 8 8)) fun n =>
    Nat.beq (Nat.mod (Nat.add n 137) (Nat.pow 2 6)) (Int64.toBitVec 10).toNat &&
    !Nat.beq (Nat.succ n) (Int32.toBitVec 3).toNat &&
    Nat.beq (Nat.div 999 0) (Nat.sub 1 4)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .compareNat plans := Fast.compile ctx ``Nat.beq 0 | throwError "expected scalar comparison"
  let n := mkRawNatLit 8
  let mul := mkApp2 (mkConst ``Nat.mul) (mkBVar 0) n
  let pow := mkApp2 (mkConst ``Nat.pow) n n
  let ls := #[Closure.known (.lit 18)]
  let x := Scalar.eval ctx plans 5 mul ls
  let c := Closure.nat (.below 0 1)
  let .done (.nat v) := Scalar.demand ctx plans c fun a => .done (.nat a)
    | throwError "lost number on scalar fallback"
  unless v.val == 0 do throwError "incorrect scalar fallback"
  unless x.val == 144 do throwError "bad local scalar"
  for e in [mkBVar 2, mkApp2 (mkConst ``Nat.mul [0]) n n, mkApp (mkConst ``Nat.succ) (mkBVar 1),
      mkApp2 (mkConst ``Nat.pow) n (mkRawNatLit (2^53))] do
    unless Scalar.missing (Scalar.eval ctx plans 5 e ls) do throwError "accepted malformed or oversized input"
  unless Scalar.missing (Scalar.eval ctx plans 1 mul ls) &&
      Scalar.missing (Scalar.eval {ctx with maxBytes := 8} plans 5 pow ls) do
    throwError "ignored depth or size limit"
  for sz in [0,1,4096] do
    let e := mkConst ``scalarCheck
    let ok := evalBool ctx.env e 50000 ctx.maxBytes sz
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes sz do
      throwError "wrong scalar comparison"

end SpecializeTest

namespace SpecializeTest

def splitCons : List Nat → Option Nat
  | [] => none
  | h :: _ => some h

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .builtin _ plan := Fast.compile ctx ``splitCons 0 | throwError "expected list switch"
  let cons := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkBVar 1) (mkBVar 0)
  let ls := #[Closure.nat (.lit 19), Closure.nil]
  let .done (.ctor ``Option.some [.nat (.lit 19)]) := plan.switch.run #[.thunk 1 cons ls] []
    | throwError "did not forward open constructor fields"
  let .force .. := plan.switch.run #[.thunk 1 cons.appFn! ls] []
    | throwError "accepted partial open constructor"

end SpecializeTest

namespace SpecializeTest

noncomputable def previous (xs : List Nat) : Nat :=
  List.brecOn (motive := fun _ => Nat) xs fun ys h =>
    match ys, h with
    | [], _ => 1
    | [a], _ => a
    | _ :: _ :: _, r => r.1 + r.2.1

noncomputable def applyPrevious (xs : List Nat) : Nat → Nat :=
  List.brecOn (motive := fun _ => Nat → Nat) xs fun ys h =>
    match ys, h with
    | [], _ => id
    | a :: _, r => fun n => r.1 (n * 2 + a)

noncomputable def previousCheck :=
  previous [] == 1 && previous [7] == 7 && previous [1,2,3,4,5] == 28 &&
  applyPrevious [1,2,3,4] 5 == 106

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let .listRec .. := Fast.compile ctx ``List.brecOn.go 2 | throwError "expected list recursion"
  if let .listRec .. := Fast.compile ctx ``List.brecOn.go 1 then throwError "bad recursor universe arity"
  for slots in [0,1,16,8192] do
    let e := mkConst ``previousCheck
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "lost a recursive result"

end SpecializeTest

namespace SpecializeTest

def parity (xs : List (List Nat)) :=
  letI : BEq Nat := ⟨fun x y => Nat.beq (x % 2) (y % 2)⟩
  List.elem [1,2] xs

def prefixCheck :=
  parity [[2],[2,2],[3,4]] && !parity [[0,2],[2,2],[1,1]] &&
  !List.elem [3] ([] : List (List Nat)) && List.elem ([] : List Nat) [[1],[],[2]] &&
  List.elem [3,4] [[3,5],[3,4]] && !List.elem [3,4] [[],[3]] &&
  List.elem ['a'] (["f","fa","a"].map String.toList) &&
  !List.elem ['a'] (["f","fa",""].map String.toList) &&
  List.elem ['é'] (["è","é"].map String.toList) &&
  List.elem ['🐟'] (["🐠","🐟"].map String.toList)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  unless Miss.check ctx && (Miss.textHead? ctx).isSome do throwError "could not derive head comparison"
  for slots in [0,1,16,8192] do
    let e := mkConst ``prefixCheck
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect prefix rejection"

end SpecializeTest

namespace SpecializeTest
open Derive

run_meta do
  let lam := fun b => mkLambda `x .default (mkConst ``Nat) b
  let e := lam (lam (mkApp (mkBVar 1) (mkBVar 0)))
  let (.app (.hole 4) (.hole 5), [.hole 6]) := batch [] e [.hole 4, .hole 5, .hole 6]
    | throwError "incorrect order of batched arguments"
  let (.lam (.app (.hole 4) (.var 0)), []) := batch [] e [.hole 4]
    | throwError "lost binder in a partial application"
  let (.lam .., [.var 0, .hole 5]) := batch [] e [.var 0, .hole 5]
    | throwError "open argument crossed a substitution"

end SpecializeTest

namespace SpecializeTest

def textCheck :=
  decide ("" = "") && !decide ("" = "a") && !decide ("a" = "") &&
  !decide ("a" = "b") && decide ("be" = "be") && !decide ("bc" = "be") &&
  !decide ("🐉" = "🐍") && !decide ("é" = "e") && decide ("é" = "é") &&
  !List.elem "x" ["a","b","é"] && List.elem "x" ["a","b","x"]

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for name in [``instDecidableEqString, ``String.decEq] do
    let .text .. := Fast.compile ctx name 0 | throwError "expected string comparison"
    if let .text .. := Fast.compile ctx name 1 then throwError "incorrect universe arity"
  for (x,y) in [("","a"),("b",""),("π","π"),("a","ab"),("é","è")] do
    let expected := if x.isEmpty || y.isEmpty then none else some (x == y)
    unless ByteEq.compare? x y == expected do
      throwError "incorrect byte comparison of {x} and {y}"
  for slots in [0,1,16,8192] do
    let e := mkConst ``textCheck
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect string equality"

end SpecializeTest

namespace SpecializeTest

def nestedAppends (xs : List Nat) : List Nat :=
  List.append (List.append (List.append xs []) [4,5]) (List.append [6] [7,8])

opaque unknownTail : List Nat := []

def appendCheck :=
  let xs := nestedAppends [1,2,3]
  let ys := nestedAppends []
  xs == [1,2,3,4,5,6,7,8] && ys == [4,5,6,7,8] &&
    xs.length == 8 && ys.sum == 30 && xs.map (·+1) == [2,3,4,5,6,7,8,9] &&
    xs.foldl (fun s x => s*10+x) 0 == 12345678 &&
    List.elem 4 xs && xs.all (· < 9) && !(ys.any (· < 4)) &&
    (List.append (List.append [2,3] unknownTail) [9]).any (· == 3)

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let emptyList := Closure.nil
  let oneCell := Closure.cell (.nat (.lit 1)) emptyList
  let chain := (List.range 512).foldl (fun xs _ => Closure.loop 0 .append emptyList emptyList xs) oneCell
  let .force (.cursor _ _) _ := stream chain .done | throwError "expected suspended traversal"
  for slots in [0,1,16,4096] do
    let e := mkConst ``appendCheck
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect nested append"

end SpecializeTest

namespace SpecializeTest

def fieldOrConst : Label → Nat
  | .none => 42
  | .one x => x
  | .two _ y => y

def sumFields (xs : List Label) := (xs.map fieldOrConst).sum
def checkFields :=
  sumFields [.one 5, .two 2 7, .none] == 54 &&
    sumFields [.two 2 (5+4), .one (3+1), .none] == 55 && sumFields [] == 0

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let fn := Closure.mk (mkConst ``fieldOrConst) #[]
  let plan := Mapper.prepare ctx fn
  let input := mkApp2 (mkConst ``Label.two) (mkRawNatLit 2) (mkRawNatLit 7)
  let .known (.lit 7) := plan.map (.mk input #[]) | throwError "expected last field"
  let .known (.lit 42) := plan.map (.mk (mkConst ``Label.none) #[]) | throwError "expected literal"
  for e in [input.appFn!,mkApp input (mkRawNatLit 1),mkApp2 (mkConst ``Label.two [.zero])
      (mkRawNatLit 1) (mkRawNatLit 2),mkApp (mkConst ``Label.one) (mkBVar 0)] do
    if let .known _ := plan.map (.mk e #[]) then throwError "invalid field shortcut"
  for slots in [0,1,16,4096] do
    let e := mkConst ``checkFields
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect projection from mapped list"

end SpecializeTest

namespace SpecializeTest

inductive Fork (α : Type u) (β : Type v)
  | node (weight : Nat) (key : α) (value : β) (left right : Fork α β)
  | tip

inductive Unary (α : Type u) (β : Type v)
  | node (weight : Nat) (key : α) (value : β) (extra : Nat) (child : Unary α β)
  | tip

noncomputable def weigh (t : Fork Nat Nat) : Nat :=
  Fork.brecOn (motive := fun _ => Nat) t fun x h =>
    match x, h with
    | .tip, _ => 1
    | .node n k v _ _, r => n + k + v + r.1.1 * 2 + r.2.1

noncomputable def checkForks :=
  let a := Fork.node 2 3 4 .tip .tip
  let b := Fork.node 1 1 1 .tip a
  weigh .tip == 1 && weigh a == 12 && weigh b == 17 &&
    weigh (.node 11 7 3 a b) == 62 && weigh (.node 11 7 3 b a) == 67

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let detect := Derive.TreeRec.detect? ctx.env ctx.maxBytes
  let some _ := detect ``Fork.brecOn.go 3 | throwError "expected binary course-of-values recursion"
  if (detect ``Fork.brecOn.go 2).isSome || (detect ``Unary.brecOn.go 3).isSome then
    throwError "accepted an incompatible recursor"
  for slots in [0,1,16,4096] do
    let e := mkConst ``checkForks
    let ok := evalBool ctx.env e 50000 ctx.maxBytes slots
    unless ok == .true && ok == Machine.evalBool ctx.env e 50000 ctx.maxBytes slots do
      throwError "incorrect binary recursion"

end SpecializeTest

namespace SpecializeTest

@[instance_reducible] def alwaysEq : BEq Char := ⟨fun _ _ => true⟩

run_meta do
  let ctx : Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  let inst := Closure.mk (← Meta.synthInstance (mkApp (mkConst ``BEq [0]) (mkConst ``Char))) #[]
  let left := Closure.thunk 1 (mkApp (mkConst ``Char.ofNat) (mkRawNatLit 109)) #[]
  let right := fun s => Closure.mk (mkApp (mkConst ``String.toList) (mkStrLit s)) #[]
  for s in ["f","fff","z","a","A"] do
    unless Miss.direct? ctx inst left (right s) == s.toUTF8[0]? do
      throwError "missed literal mismatch for {s}"
  for s in ["","m","main","è","🐟"] do
    unless (Miss.direct? ctx inst left (right s)).isNone do throwError "spurious mismatch for {s}"
  let custom := Closure.mk (mkConst ``alwaysEq) #[]
  unless (Miss.direct? ctx custom left (right "f")).isNone do throwError "ignored local comparator"
  unless (Miss.direct? { ctx with maxBytes := 0 } inst left (right "f")).isNone do
    throwError "reused a folded constant under a smaller limit"
  let openArg := Closure.mk (mkApp (mkConst ``Char.ofNat) (mkBVar 0)) #[.nat (.lit 109)]
  unless (Miss.direct? ctx inst openArg (right "f")).isNone do throwError "forgot a captured variable"

end SpecializeTest

namespace SpecializeTest

def chooseNat (a b : Nat) := if a < b then b else a

def arithmetic (x y z : Nat) :=
  Nat.xor (Nat.land (Nat.add x y) (Nat.shiftLeft z 7))
    (Nat.add (chooseNat y z) (Nat.mod (Nat.shiftRight x 1) 23))

run_meta do
  let env ← getEnv
  let ctx : Context := ⟨env.toKernelEnv, 134217728⟩
  let .formula .. := Fast.compile ctx ``arithmetic 0 | throwError "expected arithmetic formula"
  for i in [0,1,7,2^63-1,2^64,2^128+17,2^512] do
    let x := mkApp3 (mkConst ``arithmetic) (mkRawNatLit i) (mkRawNatLit 203) (mkRawNatLit 73)
    let n := mkRawNatLit (arithmetic i 203 73)
    for (expected, z) in [(true,n), (false,mkApp (mkConst ``Nat.succ) n)] do
      let test := mkApp2 (mkConst ``Nat.beq) x z
      let ref ← ofExceptKernelException (Kernel.whnf env {} test)
      let r := evalBool ctx.env test 1000 ctx.maxBytes 64
      unless ref == toExpr expected && r == (if expected then .true else .false) &&
          r == Machine.evalBool ctx.env test 1000 ctx.maxBytes 64 do
        throwError "incorrect arithmetic on {i}"
  let code := Fast.compile ctx ``arithmetic 0
  for i in [0,1,2,4] do
    let .eval .. := code.run (List.replicate i (.nat (.lit 2))) | throwError "consumed the wrong arity"

end SpecializeTest

namespace SpecializeTest

run_meta do
  let env ← getEnv
  let ctx : Context := ⟨env.toKernelEnv, 134217728⟩
  unless Derive.Lookup.check ctx.env ctx.maxBytes ``List.get?Internal 1 do
    throwError "expected the list indexing equations"
  for arity in [0,2] do
    if Derive.Lookup.check ctx.env ctx.maxBytes ``List.get?Internal arity then
      throwError "accepted an invalid universe arity"
  for size in [0,1,2,31,32,33,65,257] do
    let xs := (List.range size).reverse
    for i in [0,1,31,32,64,size-1,size,size+1,2^80] do
      let x := mkApp3 (mkConst ``List.get?Internal [0]) (mkConst ``Nat) (toExpr xs) (mkRawNatLit i)
      let y := mkApp2 (mkConst ``Option.getD [0]) (mkConst ``Nat) x
      let z := mkApp y (mkRawNatLit 999)
      let test := mkApp2 (mkConst ``Nat.beq) z (mkRawNatLit (xs[i]?.getD 999))
      unless evalBool ctx.env test 500 ctx.maxBytes 64 == .true &&
          Machine.evalBool ctx.env test 500 ctx.maxBytes 64 == .true do
        throwError "index {i} of length {size}"

example : [7, ignored, 9][2]? = some 9 := by decide +kernel

end SpecializeTest

namespace SpecializeTest

def natLessTest (n m : Nat) : Bool := @decide (n < m) (Nat.decLt n m)
def weakNat (n m : Nat) : Bool := @decide (n ≤ m) (Nat.decLe n m)
def sameNat (n m : Nat) : Bool := @decide (n = m) (Nat.decEq n m)
def sameInstance (n m : Nat) : Bool := @decide (n = m) (instDecidableEqNat n m)
def unselected (x y : Nat) : Bool := decide (x+1 = y)

run_meta do
  let env ← getEnv
  let ctx : Context := ⟨env.toKernelEnv, 134217728⟩
  unless DecideNat.check ctx ``Decidable.decide 0 && !DecideNat.check ctx ``Decidable.decide 1 do
    throwError "expected verified natural decisions at universe arity zero only"
  for c in [``natLessTest, ``weakNat, ``sameNat, ``sameInstance, ``unselected] do
    for i in [0,1,2^63-1,2^64,2^200] do
      for j in [i-1,i,i+1] do
        let e := mkApp2 (mkConst c) (mkRawNatLit i) (mkRawNatLit j)
        let v ← ofExceptKernelException (Kernel.whnf env {} e)
        let r := evalBool ctx.env e 500 ctx.maxBytes 64
        unless r != .undef && v == toExpr (r == .true) &&
            Machine.evalBool ctx.env e 500 ctx.maxBytes 64 == r do
          throwError "bad comparison {c} {i} {j}"

end SpecializeTest

namespace UpdateTest

def write {α : Type} (f : Nat → Option α) (i : Nat) (x : α) (j : Nat) : Option α :=
  if j = i then some x else f j

def wrongKey {α : Type} (f : Nat → Option α) (i : Nat) (x : α) (j : Nat) : Option α :=
  if j = i then some x else f i

def check (i j : Nat) := write (write (fun _ => none) i true) j false i == some (i != j)

run_meta do
  let env ← getEnv
  let ctx : Context := ⟨env.toKernelEnv, 134217728⟩
  unless Update.detect ctx ``write 0 && !Update.detect ctx ``wrongKey 0 &&
      !Update.detect ctx ``write 1 do
    throwError "expected only the valid update equations"
  for i in [0, 1, 2^70] do
    for j in [i, i+1, 0] do
      let e := mkApp2 (mkConst ``check) (mkRawNatLit i) (mkRawNatLit j)
      unless evalBool ctx.env e 5000 == .true && Machine.evalBool ctx.env e 5000 == .true do
        throwError "bad update at {i} and {j}"

end UpdateTest

namespace SpecializeTest

def textEq (x y : String) := decide (x = y)
def repeated (n v : Nat) :=
  ((List.replicate n v).map fun x => x + 1).sum == n * (v + 1)

run_meta do
  let env := (← getEnv).toKernelEnv
  let check := fun e (b : Bool) => do
    let expected := if b then LBool.true else LBool.false
    unless evalBool env e 500 == expected && Machine.evalBool env e 500 == expected do
      throwError "unexpected result on {e}"
  let common := String.ofList (List.replicate 256 'α')
  for suffix in ["", "b", "β", "\x00"] do
    for other in ["", "b", "β", "\x00"] do
      check (mkApp2 (mkConst ``textEq) (toExpr (common ++ suffix)) (toExpr (common ++ other)))
        (suffix == other)
  for n in [0, 1, 2000] do
    check (mkApp2 (mkConst ``repeated) (toExpr n) (mkRawNatLit (2^80))) true

end SpecializeTest

namespace SpecializeTest

def mapCheck (xs : List (Nat × Nat)) (k v : Nat) :=
  (Std.TreeMap.ofList xs).get? k == some v

def setCheck (xs : List Nat) (k : Nat) :=
  (Std.TreeSet.ofList xs).contains k

run_meta do
  let env := (← getEnv).toKernelEnv
  let check := fun e (b : Bool) => do
    let expected := if b then LBool.true else LBool.false
    unless evalBool env e 4000 == expected && Machine.evalBool env e 4000 == expected do
      throwError "bad tree lookup on {e}"
  let up := List.range 24
  let mixed := up.map fun i => (i * 13 + 5) % 24
  for xs in [[], [2], up, up.reverse, mixed, mixed ++ mixed] do
    let pairs := xs.zipIdx
    for k in [0, 2, 9, 23, 24] do
      check (mkApp2 (mkConst ``setCheck) (toExpr xs) (toExpr k)) (xs.contains k)
      for v in [k, k+24] do
        check (mkApp3 (mkConst ``mapCheck) (toExpr pairs) (toExpr k) (toExpr v))
          (pairs.reverse.lookup k == some v)

end SpecializeTest

namespace NestedTest

inductive Tree where
  | leaf (n : Nat)
  | branch (xs : List Tree)
  deriving Lean.ToExpr

mutual
  def valid : Tree → Bool
    | .leaf n => n != 0
    | .branch xs => validAll xs
  def validAll : List Tree → Bool
    | [] => true
    | x :: xs => valid x && validAll xs
end

def lex (x y : String) : Ordering :=
  compare x.toByteArray.data.toList y.toByteArray.data.toList

def reverseLex (x y : String) : Ordering :=
  compare y.toByteArray.data.toList x.toByteArray.data.toList

def lookup (ord : String → String → Ordering) (x y : String) : Bool :=
  let m := (∅ : Std.TreeMap String Nat ord).insert x 1
  ((m.insert y 2).get? x) == some 1

run_meta do
  let env := (← getEnv).toKernelEnv
  let ctx : Context := ⟨env, 134217728⟩
  unless ByteLex.checkText ctx && ByteLex.textImpl ctx ``lex && !ByteLex.textImpl ctx ``reverseLex do
    throwError "bad recognition of byte-list order"
  let check := fun e (b : Bool) => do
    let expected := if b then LBool.true else LBool.false
    unless evalBool env e 10000 == expected && Machine.evalBool env e 10000 == expected do
      throwError "wrong result for {e}"
  for n in [0, 1, 2^80] do
    let t : Tree := .branch [.branch [], .branch [.leaf 1, .leaf n], .leaf 3]
    check (mkApp (mkConst ``valid) (toExpr t)) (n != 0)
  for ord in [``lex, ``reverseLex] do
    for (x,y) in [("", ""), ("", "b"), ("β", "β"), ("αβ", "αγ"), ("αγ", "αβ"), ("\x00", "")] do
      check (mkApp3 (mkConst ``lookup) (mkConst ord) (toExpr x) (toExpr y)) (x != y)

end NestedTest
