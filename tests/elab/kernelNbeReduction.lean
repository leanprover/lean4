module
import Lean
meta import all Lean.Kernel.Nbe
meta import Lean.Kernel.Nbe.Spec

/-!
Compare kernel reduction, the specification and NbE on polymorphic structures,
nested and indexed recursors, and compositions of closed Boolean computations.
-/

open Lean Meta Kernel.Nbe

meta def checkBool (e : Expr) (b : Bool) : MetaM Unit := do
  let env ← getEnv
  let ty ← ofExceptKernelException (Kernel.check env {} e)
  unless ← ofExceptKernelException (Kernel.isDefEq env {} ty (mkConst ``Bool)) do
    throwError "expected a Boolean, got {e} of type {ty}"
  let w ← ofExceptKernelException (Kernel.whnf env {} e)
  let expected := if b then LBool.true else .false
  let spec := Spec.evalBool env.toKernelEnv e 3000
  let fast := evalBool env.toKernelEnv e
  unless w == toExpr b && spec == expected && fast == expected do
    throwError "expected {b} for {e}, got kernel {w}, Spec {spec}, NbE {fast}"

noncomputable section

def polyPair.{u,v} (b : Bool) : Bool :=
  PProd.rec (motive := fun _ => Bool) (fun x y =>
    PUnit.rec (motive := fun _ => Bool) (PUnit.rec (motive := fun _ => Bool) b y) x)
    (PProd.mk PUnit.unit.{u} PUnit.unit.{v})

def mixedPair.{u,v} (b : Bool) : Bool :=
  PSigma.rec (motive := fun _ => Bool) (fun x y =>
    PUnit.rec (motive := fun _ => Bool) y.down x)
    (PSigma.mk (β := fun _ => ULift.{v} Bool) PUnit.unit.{u} (ULift.up b))

theorem proofPair.{u,v} (x : PUnit.{u}) (y : PUnit.{v}) : PSigma (fun h : x = x => h = h ∧ y = y) :=
  ⟨rfl, rfl, rfl⟩

-- The first projection of the theorem is used as the equality proof in Eq.rec.
def proofTransport.{u,v} (b : Bool) : Bool :=
  PSigma.rec (motive := fun _ => Bool) (fun h _ => Eq.rec (motive := fun _ _ => Bool) b h)
    (proofPair PUnit.unit.{u} PUnit.unit.{v})

run_meta do
  let u := Level.param `u
  let levels := [Level.zero, .succ .zero, u, .imax (.succ .zero) u]
  for f in [``polyPair, ``mixedPair, ``proofTransport] do
    for v in levels do
      for w in levels do
        for b in [true, false] do
          checkBool (mkApp (mkConst f [v, w]) (toExpr b)) b

inductive Rose (α : Type u) (β : Type v) where
  | leaf (a : α)
  | node (b : β) (children : List (Rose α β))

-- Rose.rec_1 has two parameters, but its major premise is a list with one parameter.
def nested (x y : Bool) : Bool :=
  @Rose.rec_1 (ULift.{2} Bool) Bool (fun _ => Bool) (fun _ => Bool)
    (fun p => p.down) (fun p _ f => xor p f) false (fun _ _ g h => xor g h)
    [.leaf ⟨x⟩, .node true [.leaf ⟨y⟩]]

mutual
  inductive Branch : Bool → Type where
    | next (n : Nat) (k : Limb n) : Branch (n == 0)
  inductive Limb : Nat → Type where
    | tip (x : Bool) : Limb 0
    | grow (n : Nat) (b : Bool) (x : Branch b) : Limb (n+1)
end

def indexed (x y : Bool) : Bool :=
  @Limb.rec (fun _ _ => Bool → Bool) (fun _ _ => Bool → Bool)
    (fun n _ f z => f (xor z (n == 0))) (fun p => xor p) (fun _ _ _ f => f)
    2 (.grow 1 false (.next 1 (.grow 0 true (.next 0 (.tip x))))) y

run_meta do
  for f in [``nested, ``indexed] do
    for x in [true, false] do
      for y in [true, false] do
        checkBool (mkApp2 (mkConst f) (toExpr x) (toExpr y)) (xor x (!y))

opaque hidden : Bool := true

def viaQuot (b : Bool) : Bool :=
  Quot.rec (motive := fun q : Quot (@Eq (Bool → Bool)) => {_b : Bool // q = q})
    (fun f => ⟨f false, rfl⟩) (by intro a b h; cases h; rfl)
    (Quot.mk _ (fun c => if c then hidden else b)) |>.val

def viaProjection (b : Bool) : Bool :=
  let p : (Σ T : Type, T × (T → Bool)) := ⟨Bool, b, Bool.not⟩
  p.snd.snd p.snd.fst

def viaBytes (b : Bool) : Bool :=
  let s := if b then "a\x00b" else "a\x00c"
  Nat.beq (s.toByteArray.getAsNat! 2) 98

def viaFin (b : Bool) : Bool := decide (∀ i : Fin 3, i.val < 2 ∨ b = false)

run_meta do
  let k := (← getEnv).toKernelEnv
  let cache : CodeCache k 134217728 ← IO.mkRef #[]
  -- The flag records whether the function negates its argument.
  let ops := [(``viaQuot, false), (``viaProjection, true), (``viaBytes, false), (``viaFin, true)]
  for (f, flipF) in ops do
    for (g, flipG) in ops do
      for b in [true, false] do
        let e := mkApp (mkConst f) (mkApp (mkConst g) (toExpr b))
        let d ← mkDecide (← mkEq e (toExpr true))
        let expected := xor b (xor flipF flipG)
        checkBool d expected
        let r ← evalDecisionCached k d 134217728 cache
        unless r == (if expected then .true else .false) do
          throwError "expected {expected} for {d}, got {r} with the shared cache"

end
