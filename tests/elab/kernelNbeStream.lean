module
import Lean
import all Lean.Kernel.Nbe.Stream

/-!
Test the checked reductions for guarded list traversals. Include inputs
where the recursive branch changes and the original definition must run.
-/

open Lean Kernel.Nbe

def smallBytes : List UInt8 → Bool
  | [] => true
  | b::bs => if b < 80 then smallBytes bs else false

def letters : List UInt8 → List Char
  | [] => []
  | b::bs => if b < 128 then Char.ofNat b.toNat :: letters bs else []

def containsQ : List Char → Bool
  | [] => false
  | 'q'::_ => true
  | _::cs => containsQ cs

def untilSpace : Nat → List Char → List Char
  | 0, cs => cs
  | _+1, ' '::_ => []
  | n+1, c::cs => c :: untilSpace n cs
  | _+1, [] => []

def clean : List (Char × Nat) → List (Char × Nat)
  | ('!',_)::xs => clean xs
  | x::xs => x :: clean xs
  | [] => []

def different : List Char → Bool
  | [] => true
  | 'q'::_ => false
  | _::cs => !different cs

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  for s in [``smallBytes, ``letters, ``containsQ, ``untilSpace, ``clean] do
    unless (Machine.Stream.compile? ctx s 0).isSome do throwError "expected traversal for {s}"
  if (Machine.Stream.compile? ctx ``different 0).isSome then throwError "unexpected traversal"

example : smallBytes [0,1,79] ∧ ¬ smallBytes [1,80] := by decide +kernel
example : letters [0,65,66,128,67] = [Char.ofNat 0,'A','B'] := by decide +kernel
example : letters [97,98] = ['a','b'] := by decide +kernel
example : ¬containsQ ['t','r'] ∧ containsQ ['a','q'] := by decide +kernel
example : untilSpace 2 ['t','r'] = ['t','r'] := by decide +kernel
example : untilSpace 3 ['t',' ','r'] = ['t'] := by decide +kernel
example : untilSpace 0 [' ','b'] = [' ','b'] := by decide +kernel
example : untilSpace 1 ['t','r'] = ['t','r'] := by decide +kernel
example : clean [('a',2),('b',3)] = [('a',2),('b',3)] := by decide +kernel
example : clean [('a',2),('!',4),('b',3)] = [('a',2),('b',3)] := by decide +kernel
example : ¬different ['r'] := by decide +kernel

def annotate (n : Nat) : List Char → List (Char × Nat)
  | [] => []
  | c :: cs => (c,n) :: annotate (if c = '!' then n+1 else n) cs

def reset (n : Nat) : List Char → List (Char × Nat)
  | [] => []
  | c :: cs => (c,n) :: reset (if c = '!' then n+1 else 0) cs

run_meta do
  let ctx : Machine.Context := ⟨(← getEnv).toKernelEnv, 134217728⟩
  unless (Machine.Stream.Index.compile? ctx ``annotate 0).isSome do throwError "expected annotation"
  if (Machine.Stream.Index.compile? ctx ``reset 0).isSome then throwError "unexpected annotation"

example : annotate 7 ['α','!','!','b'] = [('α',7),('!',7),('!',8),('b',9)] := by decide +kernel
example : annotate 8 [] = [] := by decide +kernel
example : reset 3 ['x','y'] = [('x',3),('y',0)] := by decide +kernel
