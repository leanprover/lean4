import Lean

/-!
Regression tests for `type_checker::lazy_delta_proj_reduction` when the projected
subexpression reduces to another projection (`Proj`) or asymmetrically to a constructor.
-/

namespace NestedProjOOM

structure S where
  a : Nat
  b : Nat → Nat

def myBind (x : Option α) (f : α → Option β) : Option β :=
  match x with
  | none => none
  | some a => f a

def stepBody (flag : Bool) (k1 k2 : Option Nat) : Option Nat :=
  myBind (if flag then some 1 else some 2) fun v1 =>
  myBind (if v1 == 1 then some 3 else some 4) fun v2 =>
  myBind (if v2 == 3 then k1 else k2) fun v3 =>
  myBind (if v3 == 0 then k1 else k2) fun v4 =>
  some v4

def recVisit (flag : Bool) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    stepBody flag (recVisit flag fuel) (recVisit flag fuel)

def mkPair (flag : Bool) (fuel : Nat) : S × Unit :=
  ({ a := 0, b := fun _ => match recVisit flag fuel with | some n => n | none => 0 }, ())

def getS (flag : Bool) (fuel : Nat) : S :=
  (mkPair flag fuel).1

theorem mre_proj (flag : Bool) (d : Nat) :
    (getS flag (d + 8)).a = (getS flag 8).a := rfl

end NestedProjOOM

namespace EdgeCases

structure Inner where
  a : Nat
  b : Nat → Nat

structure Outer where
  fst : Inner
  snd : Nat

def makeOuter1 (d : Nat) : Outer :=
  ⟨⟨1 + 1, fun x => Nat.rec x (fun _ acc => acc + 1) (d + 16)⟩, 99⟩

def makeOuter2 (d : Nat) : Outer :=
  ⟨⟨2, fun x => Nat.rec x (fun _ acc => acc + 2) d⟩, 100⟩

-- 1. Nested projection (`Outer.fst` -> `Inner.a`) with different slow second fields
theorem edge1_nested (d : Nat) : (makeOuter1 d).fst.a = (makeOuter2 d).fst.a := rfl

-- 2. Triple-nested projection through `Prod.1`
def makeDeep1 (d : Nat) : ((Inner × Unit) × Bool) :=
  ((⟨3, fun x => Nat.rec x (fun _ acc => acc + 1) (d + 16)⟩, ()), true)
def makeDeep2 (d : Nat) : ((Inner × Unit) × Bool) :=
  ((⟨1 + 2, fun x => Nat.rec x (fun _ acc => acc + 2) d⟩, ()), false)

theorem edge2_triple (d : Nat) : (makeDeep1 d).1.1.a = (makeDeep2 d).1.1.a := rfl

-- 3. Asymmetric: one side constructor, other side nested projection
def makeDirect : Inner := ⟨2, fun x => x⟩
theorem edge3_asym (d : Nat) : (makeOuter1 d).fst.a = makeDirect.a := rfl
theorem edge3_asym_rev (d : Nat) : makeDirect.a = (makeOuter1 d).fst.a := rfl

-- 4. Neutral fvar projection (must still succeed via structural fallback)
theorem edge4_neutral_fvar (f : Nat → Outer) : (f (1 + 1)).fst.a = (f 2).fst.a := rfl

-- 5. Neutral `App` of projected function
structure FnWrap where
  fn : Nat → Inner
  extra : Nat

def makeFnWrap1 (d : Nat) : FnWrap :=
  ⟨fun k => ⟨k + 1, fun x => Nat.rec x (fun _ acc => acc + 1) (d + 16)⟩, 1⟩
def makeFnWrap2 (d : Nat) : FnWrap :=
  ⟨fun k => ⟨(k + 0) + 1, fun x => Nat.rec x (fun _ acc => acc + 2) d⟩, 2⟩

theorem edge5_proj_app (d k : Nat) : ((makeFnWrap1 d).fn k).a = ((makeFnWrap2 d).fn (k + 0)).a := rfl

-- 6. Dependent structure projection
structure DepBox where
  n : Nat
  vec : Fin (n + 1)

def makeDep1 : DepBox × Unit := (⟨2, ⟨1, by decide⟩⟩, ())
def makeDep2 : DepBox × Unit := (⟨1 + 1, ⟨1, by decide⟩⟩, ())
theorem edge6_dep_fst : makeDep1.1.n = makeDep2.1.n := rfl
theorem edge6_dep_snd : makeDep1.1.vec.val = makeDep2.1.vec.val := rfl

-- 7. String literal inside projected constructor
structure StrBox where
  s : String
  extra : Nat

def makeStr1 : StrBox × Unit := (⟨"hello", 1⟩, ())
def makeStr2 : StrBox × Unit := (⟨String.ofList ['h', 'e', 'l', 'l', 'o'], 2⟩, ())
theorem edge7_string_data : makeStr1.1.s.toByteArray = makeStr2.1.s.toByteArray := rfl

-- 8. Unit-like field projection through opaque fvar
structure HasUnit where
  u : Unit
  v : Nat

def makeUnit1 (x : Nat) : HasUnit × Nat := (⟨(), x + 1⟩, 0)
theorem edge8_unit_like (x : Nat) (h : HasUnit) : (makeUnit1 x).1.u = h.u := rfl

-- 9. `Prop`-valued field inside nested `Type` structure
structure HasProp where
  p : 1 + 1 = 2
  n : Nat

def makeProp1 (n : Nat) : HasProp × Unit := (⟨rfl, n⟩, ())
def makeProp2 (n : Nat) : HasProp × Unit := (⟨by simp, n + 1⟩, ())
theorem edge9_prop_field (n : Nat) :
    (makeProp1 n).1.p = (makeProp2 n).1.p := rfl

-- 10. `decide +kernel` with nested projections
def boolPair1 : (Bool × Nat) × Unit := ((true, 1), ())
def boolPair2 : (Bool × Nat) × Unit := ((true, 2), ())
theorem edge10_decide_kernel : (boolPair1.1.1 == boolPair2.1.1) = true := by decide +kernel

-- 11. Eta-struct with nested projection
def makePairForEta (d : Nat) : (Nat × Nat) × Unit := ((1 + 1, d + 1), ())
theorem edge11_eta_struct (d : Nat) :
    ({ fst := (makePairForEta d).1.1, snd := d + 1 } : Nat × Nat) = (makePairForEta d).1 := rfl

end EdgeCases

namespace KernelChecks

open Lean Meta

structure Inner where
  a : Nat
  b : Nat → Nat

structure Outer where
  fst : Inner
  snd : Nat

def makeOuter1 (d : Nat) : Outer :=
  ⟨⟨2, fun x => Nat.rec x (fun _ acc => acc + 1) (d + 16)⟩, 99⟩

def makeDeep1 (d : Nat) : ((Inner × Unit) × Bool) :=
  ((⟨3, fun x => Nat.rec x (fun _ acc => acc + 1) (d + 16)⟩, ()), true)

def makeOuterSame (d : Nat) : Outer :=
  ⟨⟨2, fun x => Nat.rec x (fun _ acc => acc + 2) d⟩, 100⟩

def hugeSecond : Nat := Nat.pow 2 10000000
def badEta (h : Nat × Nat) : Nat × Nat := (h.1, hugeSecond)

/--
info: neg=false
pos=true
eta=true
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  withLocalDeclD `d (mkConst ``Nat) fun d => do
    let lctx ← getLCtx
    let lhs := mkProj ``Inner 0 (mkProj ``Outer 0 (mkApp (mkConst ``makeOuter1) d))
    let rhs := mkProj ``Inner 0 (mkProj ``Prod 0 (mkProj ``Prod 0 (mkApp (mkConst ``makeDeep1) d)))
    let neg ← ofExceptKernelException (Kernel.isDefEq env lctx lhs rhs)
    let rhs2 := mkProj ``Inner 0 (mkProj ``Outer 0 (mkApp (mkConst ``makeOuterSame) d))
    let pos ← ofExceptKernelException (Kernel.isDefEq env lctx lhs rhs2)
    withLocalDeclD `h (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``Nat)) fun h => do
      let lctx' ← getLCtx
      let etaLhs := mkProj ``Prod 0 (mkApp (mkConst ``badEta) h)
      let etaRhs := mkProj ``Prod 0 h
      let eta ← ofExceptKernelException (Kernel.isDefEq env lctx' etaLhs etaRhs)
      IO.println s!"neg={neg}\npos={pos}\neta={eta}"

end KernelChecks
