/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Init.Data.Array.OfFn
public import Lean.Kernel.VM.Basic
public import Lean.Kernel.VM.Spec
import Init.Omega

/-!
# Pure runtime `Array` / `ByteArray` primitives and compile-time literal builders

Provides `PArray`-backed evaluators for `ArrayOp` (matching `Init` `Array` and `Spec.primitive?`
`ByteArray` definitions) and compile-time builders that lower `ByteArray` and `String` literals into
canonical `PArray`-backed `Value` constants.
-/

namespace Lean.Kernel.VM.Arrays

@[expose] public section

def minArrayBytes : Nat := 512

@[inline] def stuckReason (v : Value) : Name :=
  match v with
  | .stuck r => r
  | .erased => `erased
  | _ => `typeMismatch

@[inline] def checkNatVal (limit : Nat) (n : Nat) : Option Value :=
  if Spec.numBytes n ≤ limit then some (.nat n) else none

def evalArrayOp (maxBytes : Nat) (op : ArrayOp) (args : Array Value) : Option Value :=
  if maxBytes < minArrayBytes then
    none
  else
  match op with
  | .mkEmpty =>
    if args.size == 1 then
      some (.array false .empty)
    else
      some (.stuck `arrayArity)
  | .replicate =>
    if h : args.size == 2 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0 with
      | .nat n =>
        if n ≤ maxItems then
          some (.array false (PArray.ofArray (Array.replicate n (args[1]'h1))))
        else
          none
      | v => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .size =>
    if h : args.size == 1 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0 with
      | .array false xs => checkNatVal maxBytes xs.size
      | v => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .getInternal =>
    if h : args.size == 2 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1 with
      | .array false xs, .nat i =>
        match xs.get? i with
        | some elem => some elem
        | none => some (.stuck `oobArrayGet)
      | .array false _, v => some (.stuck (stuckReason v))
      | v, _ => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .set =>
    if h : args.size == 3 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1 with
      | .array false xs, .nat i =>
        if Spec.numBytes (i + 1) ≤ maxBytes && Spec.numBytes xs.size ≤ maxBytes then
          some (.array false (xs.set i (args[2]'h2)))
        else
          none
      | .array false _, v => some (.stuck (stuckReason v))
      | v, _ => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .push =>
    if h : args.size == 2 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0 with
      | .array false xs =>
        if xs.size < maxItems then
          some (.array false (xs.push (args[1]'h1)))
        else
          none
      | v => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .pop =>
    if h : args.size == 1 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0 with
      | .array false xs => some (.array false xs.pop)
      | v => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .swap =>
    if h : args.size == 3 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1, args[2]'h2 with
      | .array false xs, .nat i, .nat j =>
        if Spec.numBytes (i + 1) ≤ maxBytes && Spec.numBytes (j + 1) ≤ maxBytes &&
            Spec.numBytes xs.size ≤ maxBytes then
          if i < xs.size && j < xs.size then
            some (.array false (xs.swap i j))
          else
            some (.stuck `oobArraySwap)
        else
          none
      | .array false _, .nat _, v => some (.stuck (stuckReason v))
      | .array false _, v, _ => some (.stuck (stuckReason v))
      | v, _, _ => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .swapIfInBounds =>
    if h : args.size == 3 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      have h2 : 2 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1, args[2]'h2 with
      | .array false xs, .nat i, .nat j =>
        if Spec.numBytes (i + 1) ≤ maxBytes && Spec.numBytes (j + 1) ≤ maxBytes &&
            Spec.numBytes xs.size ≤ maxBytes then
          some (.array false (xs.swap i j))
        else
          none
      | .array false _, .nat _, v => some (.stuck (stuckReason v))
      | .array false _, v, _ => some (.stuck (stuckReason v))
      | v, _, _ => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .byteArraySize =>
    if h : args.size == 1 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0 with
      | .ctor name _ fields =>
        if h1 : name == ``ByteArray.mk && fields.size == 1 then
          have hf0 : 0 < fields.size := by
            have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2; omega
          match fields[0]'hf0 with
          | .array false xs => checkNatVal maxBytes xs.size
          | v => some (.stuck (stuckReason v))
        else
          some (.stuck `typeMismatch)
      | v => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)
  | .byteArrayGetAsNat =>
    if h : args.size == 2 then
      have h0 : 0 < args.size := by have := beq_iff_eq.mp h; omega
      have h1 : 1 < args.size := by have := beq_iff_eq.mp h; omega
      match args[0]'h0, args[1]'h1 with
      | .ctor name _ fields, .nat j =>
        if h1 : name == ``ByteArray.mk && fields.size == 1 then
          have hf0 : 0 < fields.size := by
            have := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h1).2; omega
          match fields[0]'hf0 with
          | .array false xs =>
            if j < xs.size then
              match xs.get? j with
              | some (.word .u8 n) => checkNatVal maxBytes n
              | some v => some (.stuck (stuckReason v))
              | none => some (.stuck `oobByteArray)
            else
              checkNatVal maxBytes 0
          | v => some (.stuck (stuckReason v))
        else
          some (.stuck `typeMismatch)
      | .ctor _ _ _, v => some (.stuck (stuckReason v))
      | v, _ => some (.stuck (stuckReason v))
    else
      some (.stuck `arrayArity)

def mkByteValArray (b : ByteArray) : Array Value :=
  Array.ofFn fun (i : Fin b.size) => Value.word .u8 (b[i.1]'i.2).toNat

def mkByteArrayLitVal (b : ByteArray) : Option Value :=
  if b.size ≤ maxItems then
    some (.ctor ``ByteArray.mk 0 #[.array false (PArray.ofArray (mkByteValArray b))])
  else
    none

def mkStringLitVal (s : String) : Option Value :=
  match mkByteArrayLitVal s.toUTF8 with
  | some baVal => some (.ctor ``String.ofByteArray 0 #[baVal, .erased])
  | none => none

end

end Lean.Kernel.VM.Arrays
