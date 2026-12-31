module
public meta import Lean.Elab.Command

/-!
Check TNLean's Markov path sums, Ising block letters, and SU(2)₄ pentagon
equations with `decide +kernel`. Use finite sums and pairs of integers for
arithmetic in ℤ[√2] and ℤ[√3]. Tests fix some of the outer indices.

Adapted from TNLean's MarkovMatrix, IsingTensors, IsingFusionAlgebra,
IsingFSymbol, RepS3SU24NIMRep, SU24FSymbols, SU24TYLSymbols and
SU24TYPentagonIntegerSpin.
Copyright (c) 2026 Sirui Lu and TNLean contributors. Apache-2.0.
https://github.com/LionSR/TNLean/tree/06238bbb0eb7381acc66709c5dd648b8936c9dd3/TNLean
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command in
local elab "#bench " name:ident " : " p:term " small " sample:term : command => do
  let full := (← IO.getEnv "TEST_BENCH") == some "1"
  let goal := if full then p else sample
  let start ← IO.monoNanosNow
  elabCommand (← `(theorem $name : $goal := by decide +kernel))
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"measurement: {name.getId} {elapsed.toFloat / 1e9} s"

def table {α : Type} {n : Nat} (rows : Vector (Vector α n) n) (i j : Fin n) : α :=
  (rows.get i).get j

namespace Markov

def scaledMatrix : Fin 4 → Fin 4 → Int :=
  table #v[#v[6, 2, 4, 4], #v[4, 4, 6, 2], #v[4, 4, 2, 6], #v[2, 6, 4, 4]]

def u : Fin 4 → Int := (#v[1, 1, -1, -1] : Vector Int 4).get
def w : Fin 4 → Int := (#v[1, -1, -1, 1] : Vector Int 4).get

def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

def path (a b c e f : Fin 4) : Int :=
  scaledMatrix a b * scaledMatrix b c * scaledMatrix c e * scaledMatrix e f

abbrev paths (a f : Fin 4) : Prop :=
  (sum4 fun b => sum4 fun c => sum4 fun e => path a b c e f) = 16384 ∧
  (sum4 fun b => sum4 fun c => sum4 fun e => u b * path a b c e f) = 0 ∧
  (sum4 fun b => sum4 fun c => sum4 fun e => u b * w e * path a b c e f) = 1024

#bench markovPaths : ∀ a f, paths a f
  small paths 0 0

end Markov

-- a + b√d
structure Quad (d : Nat) where
  a : Int
  b : Int
  deriving DecidableEq

instance {d n : Nat} : OfNat (Quad d) n := ⟨⟨n, 0⟩⟩
instance {d} : Neg (Quad d) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance {d} : Add (Quad d) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance {d} : Mul (Quad d) :=
  ⟨fun x y => ⟨x.a * y.a + d * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

namespace Ising

def sqrtd : Quad 2 := ⟨0, 1⟩

def single {n : Nat} (i j : Fin n) (v : Quad 2) (p q : Fin n) : Quad 2 :=
  if p = i ∧ q = j then v else 0

def isingRho : Fin 10 → Fin 3 := (#v[0, 1, 2, 0, 1, 2, 0, 1, 2, 2] : Vector (Fin 3) 10).get
def isingLeft : Fin 10 → Fin 3 := (#v[0, 0, 0, 1, 1, 1, 2, 2, 2, 2] : Vector (Fin 3) 10).get
def isingRight : Fin 10 → Fin 3 := (#v[0, 1, 2, 1, 0, 2, 2, 2, 0, 1] : Vector (Fin 3) 10).get

def isingOneZ : Fin 10 × Fin 10 → Fin 3 → Fin 3 → Quad 2
  | (0, 0) => single 0 0 1
  | (1, 1) => single 0 1 1
  | (2, 2) => single 0 2 1
  | (3, 3) => single 1 1 1
  | (4, 4) => single 1 0 1
  | (5, 5) => single 1 2 1
  | (6, 6) => single 2 2 1
  | (7, 7) => single 2 2 1
  | (8, 8) => single 2 0 1
  | (9, 9) => single 2 1 1
  | _ => fun _ _ => 0

def isingPsiZ : Fin 10 × Fin 10 → Fin 3 → Fin 3 → Quad 2
  | (0, 3) => single 1 1 1
  | (1, 4) => single 1 0 1
  | (2, 5) => single 1 2 1
  | (3, 0) => single 0 0 1
  | (4, 1) => single 0 1 1
  | (5, 2) => single 0 2 1
  | (6, 6) => single 2 2 1
  | (7, 7) => single 2 2 (-1)
  | (8, 9) => single 2 1 1
  | (9, 8) => single 2 0 1
  | _ => fun _ _ => 0

def isingSigmaZ : Fin 10 × Fin 10 → Fin 4 → Fin 4 → Quad 2
  | (0, 6) => single 2 2 sqrtd
  | (1, 7) => single 2 3 sqrtd
  | (2, 8) => single 2 0 1
  | (2, 9) => single 2 1 1
  | (3, 6) => single 3 3 sqrtd
  | (4, 7) => single 3 2 sqrtd
  | (5, 8) => single 3 0 1
  | (5, 9) => single 3 1 (-1)
  | (6, 0) => single 0 0 sqrtd
  | (6, 3) => single 1 1 sqrtd
  | (7, 1) => single 0 1 sqrtd
  | (7, 4) => single 1 0 sqrtd
  | (8, 2) => single 0 2 sqrtd
  | (8, 5) => single 1 2 sqrtd
  | (9, 2) => single 0 3 sqrtd
  | (9, 5) => single 1 3 (-sqrtd)
  | _ => fun _ _ => 0

def isingFusion : Fin 3 → Fin 3 → Fin 3 → Nat
  | 0, b, c => if b = c then 1 else 0
  | 1, 0, c => if c = 1 then 1 else 0
  | 1, 1, c => if c = 0 then 1 else 0
  | 2, 2, c => if c = 2 then 0 else 1
  | _, _, c => if c = 2 then 1 else 0

def isingFSymbolZ (a b c d e f : Fin 3) : Quad 2 :=
  if 0 < isingFusion a b e ∧ 0 < isingFusion c d e ∧ 0 < isingFusion a d f ∧
      0 < isingFusion b c f then
    if a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 2 then
      if e = 1 ∧ f = 1 then -1 else 1
    else if (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2 ∧ e = 2 ∧ f = 2) ∨
        (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1 ∧ e = 2 ∧ f = 2) then -sqrtd
    else sqrtd
  else 0

def isingDim : Fin 3 → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 4

def isingBondLetter : (f : Fin 3) → Fin (isingDim f) → Fin 3 × Fin 3
  | 0 => (#v[(0, 0), (1, 1), (2, 2)] : Vector (Fin 3 × Fin 3) 3).get
  | 1 => (#v[(1, 0), (0, 1), (2, 2)] : Vector (Fin 3 × Fin 3) 3).get
  | 2 => (#v[(2, 0), (2, 1), (0, 2), (1, 2)] : Vector (Fin 3 × Fin 3) 4).get

def isingBlockLetterZ : (f : Fin 3) → Fin 10 × Fin 10 → Fin (isingDim f) → Fin (isingDim f) → Quad 2
  | 0 => isingOneZ
  | 1 => isingPsiZ
  | 2 => isingSigmaZ

def isingBlockScaleZ : Fin 3 → Quad 2 := (#v[sqrtd, sqrtd, 1] : Vector (Quad 2) 3).get

abbrev letters (f : Fin 3) (h : Fin 10) : Prop :=
  ∀ (h' : Fin 10) (p q : Fin (isingDim f)),
    isingBlockScaleZ f * isingBlockLetterZ f (h, h') p q =
      if isingRho h = isingRho h' ∧ isingBondLetter f p = (isingLeft h, isingLeft h') ∧
          isingBondLetter f q = (isingRight h, isingRight h') then
        isingFSymbolZ f (isingLeft h') (isingRho h) (isingRight h) (isingLeft h) (isingRight h')
      else 0

#bench isingLetters : ∀ f h, letters f h
  small letters 2 9

end Ising

namespace SU24

def su24Fusion : Fin 5 → Fin 5 → Fin 5 → Nat
  | 0 => fun i j => if i = j then 1 else 0
  | 1 => table #v[#v[0, 1, 0, 0, 0],
                  #v[1, 0, 1, 0, 0],
                  #v[0, 1, 0, 1, 0],
                  #v[0, 0, 1, 0, 1],
                  #v[0, 0, 0, 1, 0]]
  | 2 => table #v[#v[0, 0, 1, 0, 0],
                  #v[0, 1, 0, 1, 0],
                  #v[1, 0, 1, 0, 1],
                  #v[0, 1, 0, 1, 0],
                  #v[0, 0, 1, 0, 0]]
  | 3 => table #v[#v[0, 0, 0, 1, 0],
                  #v[0, 0, 1, 0, 1],
                  #v[0, 1, 0, 1, 0],
                  #v[1, 0, 1, 0, 0],
                  #v[0, 1, 0, 0, 0]]
  | 4 => table #v[#v[0, 0, 0, 0, 1],
                  #v[0, 0, 0, 1, 0],
                  #v[0, 0, 1, 0, 0],
                  #v[0, 1, 0, 0, 0],
                  #v[1, 0, 0, 0, 0]]

def su24TY : Fin 5 → Fin 4 → Fin 4 → Nat
  | 0 => fun i j => if i = j then 1 else 0
  | 1 => table #v[#v[0, 0, 0, 1],
                  #v[0, 0, 0, 1],
                  #v[0, 0, 0, 1],
                  #v[1, 1, 1, 0]]
  | 2 => table #v[#v[0, 1, 1, 0],
                  #v[1, 0, 1, 0],
                  #v[1, 1, 0, 0],
                  #v[0, 0, 0, 2]]
  | 3 => table #v[#v[0, 0, 0, 1],
                  #v[0, 0, 0, 1],
                  #v[0, 0, 0, 1],
                  #v[1, 1, 1, 0]]
  | 4 => fun i j => if i = j then 1 else 0

-- The F- and L-symbol tables are scaled by 12 and 6 respectively.
def su24FInt : Nat → Nat → Nat → Nat → Nat → Nat → Quad 3
  | 1, 1, 2, 2, 0, 1 | 1, 1, 2, 2, 2, 1 | 1, 2, 1, 2, 3, 3 | 1, 2, 2, 1, 3, 0
  | 1, 2, 3, 2, 3, 1 | 1, 2, 4, 1, 3, 2 | 1, 3, 1, 1, 2, 2 | 1, 3, 2, 2, 2, 3
  | 1, 3, 2, 4, 2, 3 | 1, 4, 2, 1, 3, 2 | 2, 1, 1, 0, 1, 2 | 2, 1, 1, 2, 1, 0
  | 2, 1, 1, 2, 1, 2 | 2, 1, 1, 2, 3, 0 | 2, 1, 2, 1, 3, 3 | 2, 1, 2, 3, 1, 3
  | 2, 1, 2, 3, 3, 1 | 2, 1, 3, 2, 3, 4 | 2, 2, 2, 2, 0, 0 | 2, 2, 2, 2, 0, 4
  | 2, 2, 2, 2, 2, 0 | 2, 2, 2, 2, 4, 0 | 2, 2, 2, 2, 4, 4 | 2, 2, 3, 3, 2, 1
  | 2, 2, 4, 0, 4, 2 | 2, 3, 1, 2, 1, 4 | 2, 3, 1, 2, 3, 2 | 2, 3, 2, 1, 1, 3
  | 2, 3, 2, 1, 3, 1 | 2, 3, 2, 3, 1, 1 | 2, 3, 3, 0, 3, 2 | 2, 3, 3, 2, 1, 0
  | 2, 3, 3, 2, 1, 2 | 2, 3, 3, 2, 3, 0 | 3, 1, 1, 1, 2, 2 | 3, 1, 2, 2, 2, 3
  | 3, 1, 2, 4, 2, 1 | 3, 2, 1, 2, 1, 3 | 3, 2, 2, 3, 1, 0 | 3, 2, 2, 3, 1, 2
  | 3, 2, 3, 2, 1, 1 | 3, 2, 4, 3, 1, 2 | 3, 3, 2, 2, 0, 3 | 3, 4, 2, 3, 1, 2
  | 4, 1, 1, 2, 3, 2 | 4, 3, 3, 2, 1, 2 | 4, 4, 2, 2, 0, 2 => 6
  | 1, 1, 2, 2, 2, 3 | 1, 2, 1, 2, 1, 1 | 1, 2, 2, 3, 1, 2 | 1, 4, 1, 4, 3, 3
  | 1, 4, 3, 2, 3, 1 | 2, 1, 4, 3, 1, 3 | 2, 2, 1, 3, 2, 1 | 2, 2, 2, 2, 4, 2
  | 2, 2, 2, 4, 2, 2 | 2, 2, 3, 1, 2, 1 | 2, 2, 3, 3, 2, 3 | 2, 2, 4, 2, 2, 2
  | 2, 3, 1, 2, 1, 2 | 2, 3, 4, 1, 3, 1 | 2, 4, 2, 2, 2, 2 | 3, 2, 2, 1, 1, 2
  | 3, 2, 2, 3, 3, 2 | 3, 2, 3, 2, 3, 3 | 3, 3, 1, 3, 2, 2 | 3, 3, 3, 1, 2, 2
  | 3, 4, 1, 2, 1, 3 | 3, 4, 3, 4, 1, 1 | 4, 1, 2, 3, 3, 1 | 4, 1, 4, 1, 3, 3
  | 4, 2, 2, 2, 2, 2 | 4, 3, 2, 1, 1, 3 | 4, 3, 4, 3, 1, 1 => -12
  | 1, 1, 1, 1, 0, 0 | 1, 1, 1, 1, 0, 2 | 1, 1, 1, 1, 2, 0 | 1, 1, 3, 3, 0, 4
  | 1, 1, 3, 3, 2, 2 | 1, 3, 1, 3, 2, 2 | 1, 3, 1, 3, 2, 4 | 1, 3, 3, 1, 2, 0
  | 1, 3, 3, 1, 4, 0 | 3, 1, 1, 3, 2, 0 | 3, 1, 1, 3, 4, 0 | 3, 1, 3, 1, 2, 2
  | 3, 1, 3, 1, 2, 4 | 3, 3, 1, 1, 0, 4 | 3, 3, 1, 1, 2, 2 | 3, 3, 3, 3, 0, 0
  | 3, 3, 3, 3, 0, 2 | 3, 3, 3, 3, 2, 0 => ⟨0, 4⟩
  | 1, 2, 2, 1, 3, 2 | 1, 3, 2, 2, 2, 1 | 1, 3, 3, 3, 2, 2 | 2, 1, 1, 2, 3, 2
  | 2, 1, 2, 1, 1, 1 | 2, 1, 3, 2, 1, 2 | 2, 2, 1, 1, 2, 3 | 2, 2, 2, 2, 2, 4
  | 2, 3, 2, 3, 3, 3 | 2, 3, 3, 2, 3, 2 | 3, 1, 2, 2, 2, 1 | 3, 1, 3, 3, 2, 2
  | 3, 3, 2, 2, 2, 3 => -6
  | 1, 1, 4, 2, 2, 3 | 1, 2, 1, 0, 1, 1 | 2, 2, 1, 1, 0, 1 | 2, 2, 3, 3, 0, 3
  | 2, 4, 1, 3, 2, 3 | 2, 4, 3, 1, 2, 1 | 2, 4, 4, 2, 2, 0 | 3, 2, 3, 0, 3, 3
  | 3, 3, 4, 2, 2, 1 | 4, 2, 1, 3, 2, 1 | 4, 2, 2, 0, 2, 4 | 4, 2, 3, 1, 2, 3 => 24
  | 1, 1, 3, 3, 2, 4 | 1, 3, 1, 3, 4, 4 | 1, 3, 3, 1, 4, 2 | 3, 1, 1, 3, 4, 2
  | 3, 1, 3, 1, 4, 4 | 3, 3, 1, 1, 2, 4 => ⟨0, -4⟩
  | 2, 3, 2, 3, 1, 3 | 2, 3, 2, 3, 3, 1 | 3, 2, 1, 2, 3, 3 | 3, 2, 3, 2, 1, 3 => ⟨0, -6⟩
  | 1, 2, 1, 2, 3, 1 | 1, 2, 3, 2, 1, 1 | 2, 1, 2, 1, 1, 3 | 2, 1, 2, 1, 3, 1 => ⟨0, 6⟩
  | 1, 1, 3, 3, 0, 2 | 1, 3, 1, 3, 4, 2 | 3, 1, 3, 1, 4, 2 | 3, 3, 1, 1, 0, 2 => ⟨0, 8⟩
  | 1, 2, 3, 2, 3, 3 | 2, 1, 2, 3, 3, 3 | 3, 2, 3, 2, 3, 1 => ⟨0, -12⟩
  | 1, 2, 1, 2, 1, 3 | 2, 3, 2, 1, 1, 1 | 3, 2, 1, 2, 1, 1 => ⟨0, 12⟩
  | 1, 2, 3, 4, 1, 3 | 3, 2, 1, 4, 3, 1 => -24
  | 1, 1, 1, 1, 2, 2 | 3, 3, 3, 3, 2, 2 => ⟨0, -2⟩
  | 1, 3, 3, 1, 2, 2 | 3, 1, 1, 3, 2, 2 => ⟨0, 2⟩
  | 2, 1, 3, 2, 1, 4 | 2, 3, 1, 2, 3, 4 => 3
  | 2, 3, 2, 1, 3, 3 => ⟨0, -3⟩
  | 2, 2, 2, 2, 2, 2 => 0
  | 2, 1, 2, 3, 1, 1 => ⟨0, 3⟩
  | _, _, _, _, _, _ => 12

def su24TYInt : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Quad 3
  | 1, 2, 0, 3, 2, 0, 0, 3, 0 | 1, 2, 1, 3, 2, 0, 0, 3, 0 | 1, 2, 2, 3, 1, 0, 0, 3, 0
  | 1, 2, 3, 0, 3, 0, 0, 3, 0 | 1, 2, 3, 2, 3, 0, 1, 1, 0 | 1, 3, 0, 2, 3, 0, 0, 2, 0
  | 1, 3, 1, 2, 3, 0, 0, 2, 0 | 1, 3, 2, 1, 3, 0, 0, 2, 0 | 1, 4, 3, 1, 3, 0, 0, 3, 0
  | 2, 1, 0, 3, 3, 0, 0, 3, 0 | 2, 1, 3, 0, 2, 0, 0, 3, 0 | 2, 1, 3, 2, 1, 0, 0, 3, 0
  | 2, 2, 0, 0, 2, 0, 0, 4, 0 | 2, 2, 1, 1, 2, 0, 0, 4, 0 | 2, 2, 2, 2, 1, 0, 0, 4, 0
  | 2, 2, 3, 3, 3, 1, 0, 4, 0 | 2, 2, 3, 3, 3, 1, 1, 2, 1 | 2, 3, 0, 3, 3, 1, 0, 3, 0
  | 2, 3, 1, 3, 3, 1, 0, 3, 0 | 2, 3, 3, 1, 2, 0, 0, 1, 0 | 2, 3, 3, 2, 0, 0, 0, 1, 0
  | 2, 3, 3, 2, 0, 0, 0, 3, 0 | 2, 4, 0, 2, 0, 0, 0, 2, 0 | 2, 4, 1, 2, 1, 0, 0, 2, 0
  | 2, 4, 2, 1, 2, 0, 0, 2, 0 | 2, 4, 3, 3, 3, 1, 0, 2, 0 | 3, 1, 1, 2, 3, 0, 0, 2, 0
  | 3, 1, 2, 0, 3, 0, 0, 2, 0 | 3, 2, 1, 3, 2, 0, 0, 1, 0 | 3, 2, 2, 3, 0, 0, 0, 1, 0
  | 3, 2, 2, 3, 0, 0, 0, 3, 0 | 3, 2, 2, 3, 1, 0, 0, 1, 0 | 3, 3, 0, 2, 3, 0, 0, 2, 0
  | 3, 4, 3, 0, 3, 0, 0, 1, 0 | 4, 2, 1, 2, 2, 0, 0, 2, 0 | 4, 2, 2, 0, 0, 0, 0, 2, 0
  | 4, 2, 2, 1, 1, 0, 0, 2, 0 | 4, 2, 3, 3, 3, 0, 0, 2, 1 => -6
  | 0, 2, 3, 3, 3, 0, 0, 2, 1 | 0, 2, 3, 3, 3, 0, 1, 2, 0 | 1, 1, 3, 3, 2, 0, 0, 2, 0
  | 1, 2, 3, 2, 3, 0, 0, 1, 0 | 1, 2, 3, 2, 3, 0, 1, 3, 0 | 1, 3, 3, 3, 2, 0, 0, 2, 1
  | 2, 0, 3, 3, 3, 0, 0, 2, 1 | 2, 0, 3, 3, 3, 1, 0, 2, 0 | 2, 1, 2, 3, 3, 0, 0, 1, 0
  | 2, 1, 2, 3, 3, 1, 0, 3, 0 | 2, 2, 3, 3, 3, 0, 0, 2, 0 | 2, 2, 3, 3, 3, 0, 0, 4, 0
  | 2, 2, 3, 3, 3, 0, 1, 0, 0 | 2, 2, 3, 3, 3, 0, 1, 2, 1 | 2, 2, 3, 3, 3, 1, 0, 0, 0
  | 2, 2, 3, 3, 3, 1, 0, 2, 1 | 2, 2, 3, 3, 3, 1, 1, 2, 0 | 2, 2, 3, 3, 3, 1, 1, 4, 0
  | 2, 3, 2, 3, 3, 0, 0, 3, 0 | 2, 3, 2, 3, 3, 1, 0, 1, 0 | 2, 4, 3, 3, 3, 0, 0, 2, 0
  | 2, 4, 3, 3, 3, 1, 0, 2, 1 | 3, 1, 3, 3, 2, 0, 0, 2, 1 | 3, 2, 3, 2, 3, 0, 0, 3, 0
  | 3, 2, 3, 2, 3, 0, 1, 1, 0 | 3, 3, 3, 3, 2, 0, 0, 2, 0 | 4, 2, 3, 3, 3, 0, 0, 2, 0
  | 4, 2, 3, 3, 3, 0, 1, 2, 1 => 0
  | 1, 1, 0, 0, 3, 0, 0, 0, 0 | 1, 2, 2, 3, 0, 0, 0, 3, 0 | 1, 3, 1, 0, 3, 0, 0, 2, 0
  | 1, 4, 0, 3, 0, 0, 0, 3, 0 | 1, 4, 2, 3, 2, 0, 0, 3, 0 | 1, 4, 3, 0, 3, 0, 0, 3, 0
  | 2, 1, 2, 3, 3, 0, 0, 3, 0 | 2, 1, 3, 1, 0, 0, 0, 1, 0 | 2, 1, 3, 2, 0, 0, 0, 1, 0
  | 2, 1, 3, 2, 1, 0, 0, 1, 0 | 2, 2, 0, 2, 1, 0, 0, 2, 0 | 2, 2, 1, 0, 2, 0, 0, 2, 0
  | 2, 2, 2, 1, 0, 0, 0, 2, 0 | 2, 3, 2, 3, 3, 1, 0, 3, 0 | 2, 3, 3, 0, 1, 0, 0, 3, 0
  | 2, 3, 3, 2, 1, 0, 0, 3, 0 | 3, 1, 0, 1, 3, 0, 0, 2, 0 | 3, 1, 0, 2, 3, 0, 0, 2, 0
  | 3, 2, 3, 2, 3, 0, 0, 1, 0 | 3, 3, 1, 1, 3, 0, 0, 0, 0 | 3, 4, 1, 3, 1, 0, 0, 1, 0
  | 3, 4, 3, 1, 3, 0, 0, 1, 0 | 4, 1, 3, 0, 0, 0, 0, 3, 0 | 4, 3, 3, 1, 1, 0, 0, 1, 0
  | 4, 3, 3, 2, 2, 0, 0, 1, 0 | 4, 4, 0, 0, 0, 0, 0, 0, 0 | 4, 4, 1, 1, 1, 0, 0, 0, 0
  | 4, 4, 2, 2, 2, 0, 0, 0, 0 => 12
  | 1, 1, 3, 3, 0, 0, 0, 2, 1 | 1, 1, 3, 3, 1, 0, 0, 0, 0 | 1, 1, 3, 3, 2, 0, 0, 0, 0
  | 1, 3, 3, 3, 0, 0, 0, 4, 0 | 1, 3, 3, 3, 1, 0, 0, 2, 0 | 1, 3, 3, 3, 2, 0, 0, 4, 0
  | 3, 1, 3, 3, 1, 0, 0, 2, 0 | 3, 1, 3, 3, 1, 0, 0, 4, 0 | 3, 1, 3, 3, 2, 0, 0, 2, 0
  | 3, 3, 3, 3, 0, 0, 0, 0, 0 | 3, 3, 3, 3, 2, 0, 0, 0, 0 | 3, 3, 3, 3, 2, 0, 0, 2, 1 => ⟨0, 2⟩
  | 1, 1, 1, 2, 3, 0, 0, 2, 0 | 1, 2, 0, 3, 1, 0, 0, 1, 0 | 1, 2, 0, 3, 2, 0, 0, 1, 0
  | 1, 2, 2, 3, 1, 0, 0, 1, 0 | 1, 2, 3, 0, 3, 0, 1, 1, 0 | 1, 2, 3, 1, 3, 0, 0, 3, 0
  | 1, 2, 3, 1, 3, 0, 1, 1, 0 | 1, 3, 2, 2, 3, 0, 0, 4, 0 | 2, 1, 1, 3, 3, 0, 0, 3, 0
  | 3, 2, 0, 3, 2, 0, 0, 1, 0 | 3, 2, 1, 3, 0, 0, 0, 3, 0 | 3, 2, 1, 3, 2, 0, 0, 3, 0 => 3
  | 2, 1, 2, 3, 3, 1, 0, 1, 0 | 2, 3, 3, 0, 2, 0, 0, 3, 0 | 2, 3, 3, 2, 1, 0, 0, 1, 0
  | 3, 1, 2, 1, 3, 0, 0, 2, 0 | 3, 4, 3, 2, 3, 0, 0, 1, 0 | 4, 1, 0, 3, 3, 0, 0, 3, 0
  | 4, 1, 2, 3, 3, 0, 0, 3, 0 | 4, 3, 1, 3, 3, 0, 0, 1, 0 | 4, 4, 3, 3, 3, 0, 0, 0, 0 => -12
  | 1, 1, 3, 3, 1, 0, 0, 2, 0 | 2, 1, 3, 1, 2, 0, 0, 3, 0 | 2, 3, 0, 3, 3, 0, 0, 1, 0
  | 3, 2, 0, 3, 2, 0, 0, 3, 0 | 3, 2, 3, 0, 3, 0, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 1, 3, 0
  | 3, 2, 3, 1, 3, 0, 1, 3, 0 | 3, 3, 2, 0, 3, 0, 0, 2, 0 | 3, 3, 3, 3, 0, 0, 0, 2, 0 => -3
  | 1, 1, 3, 3, 2, 0, 0, 2, 1 | 1, 3, 3, 3, 0, 0, 0, 2, 0 | 1, 3, 3, 3, 1, 0, 0, 4, 0
  | 3, 1, 3, 3, 0, 0, 0, 2, 0 | 3, 1, 3, 3, 0, 0, 0, 4, 0 | 3, 3, 3, 3, 1, 0, 0, 2, 1 => ⟨0, -2⟩
  | 1, 2, 3, 0, 3, 0, 0, 1, 0 | 1, 2, 3, 1, 3, 0, 1, 3, 0 | 2, 1, 1, 3, 3, 1, 0, 3, 0
  | 2, 3, 0, 3, 3, 1, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 1, 1, 0 | 3, 2, 3, 1, 3, 0, 0, 3, 0 => ⟨0, 3⟩
  | 1, 2, 3, 0, 3, 0, 1, 3, 0 | 2, 1, 0, 3, 3, 0, 0, 1, 0 | 2, 1, 0, 3, 3, 1, 0, 3, 0
  | 2, 3, 1, 3, 3, 0, 0, 3, 0 | 2, 3, 1, 3, 3, 1, 0, 1, 0 | 3, 2, 3, 1, 3, 0, 1, 1, 0 => ⟨0, 6⟩
  | 1, 1, 3, 3, 0, 0, 0, 0, 0 | 1, 3, 3, 3, 2, 0, 0, 2, 0 | 3, 3, 3, 3, 1, 0, 0, 0, 0 => ⟨0, 4⟩
  | 2, 1, 1, 3, 3, 0, 0, 1, 0 | 2, 3, 0, 3, 3, 0, 0, 3, 0 => ⟨0, -6⟩
  | 1, 2, 3, 1, 3, 0, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 0, 3, 0 => ⟨0, -3⟩
  | 3, 1, 3, 3, 2, 0, 0, 4, 0 | 3, 3, 3, 3, 0, 0, 0, 2, 1 => ⟨0, -1⟩
  | 1, 1, 3, 3, 1, 0, 0, 2, 1 => ⟨0, 1⟩
  | _, _, _, _, _, _, _, _, _ => 6

def sum : (n : Nat) → (Fin n → Quad 3) → Quad 3
  | 0, _ => 0
  | n + 1, f => f 0 + sum n (fun i => f i.succ)

abbrev su24TYPentagonAt (a b c e f : Fin 5) (x y z w : Fin 4) (i j k l' : Nat) : Prop :=
  (sum 5 fun v => sum (su24TY v w y) fun n => sum (su24Fusion a b v) fun _ =>
    sum (su24Fusion v c e) fun _ =>
      su24TYInt a b w y z i j v n * su24TYInt v c x y w n k e l' * su24FInt a b c e v f) =
    12 * sum (su24TY f x z) fun l =>
      su24TYInt b c x z w j k f l * su24TYInt a f x y z i l e l'

def su24TYPentagonRow (a : Fin 5) (z : Fin 4) : Prop :=
  ∀ (y : Fin 4) (i : Fin (su24TY a z y)) (b : Fin 5) (w : Fin 4) (j : Fin (su24TY b w z))
    (c : Fin 5) (x : Fin 4) (k : Fin (su24TY c x w)) (e : Fin 5) (l' : Fin (su24TY e x y))
    (f : Fin 5) (_ : Fin (su24Fusion b c f)) (_ : Fin (su24Fusion a f e)),
    su24TYPentagonAt a b c e f x y z w i j k l'

instance (a : Fin 5) (z : Fin 4) : Decidable (su24TYPentagonRow a z) := by
  unfold su24TYPentagonRow; infer_instance

#bench su24IntegerSpin : ∀ (i : Fin 3) (z : Fin 4),
    su24TYPentagonRow ((#v[0, 2, 4] : Vector (Fin 5) 3).get i) z
  small su24TYPentagonRow 0 0

end SU24
