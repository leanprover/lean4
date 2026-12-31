/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.Types

open Lean.Kernel.LAsm

@[expose] public section

namespace Lean.Kernel.LAsm.FloatFmt
open Float.Model (Format UnpackedFloat)

protected abbrev fmt (f : FloatFmt) : Format :=
  match f with
  | .Fp32 => .binary32
  | .Fp64 => .binary64

instance : Coe FloatFmt Format where coe := FloatFmt.fmt

protected def unpack (f : FloatFmt) : Ty.Interp f → UnpackedFloat :=
  match f with
  | .Fp32 => .unpack .binary32
  | .Fp64 => .unpack .binary64

protected def pack (f : FloatFmt) : UnpackedFloat → Ty.Interp f :=
  match f with
  | .Fp32 => UnpackedFloat.pack .binary32
  | .Fp64 => UnpackedFloat.pack .binary64

protected def isQNaN (f : FloatFmt) (a : Ty.Interp f) : Bool :=
  (f.unpack a).isNaN && a.getLsbD (f.fmt.mantissaBitsWithoutImplicit - 1)

protected def packOrQNaN (f : FloatFmt) (u : UnpackedFloat) (Q : Ty.Interp f → Prop) : Prop :=
  match u with
  | .notANumber => ∀ r, f.isQNaN r → Q r
  | u => Q (f.pack u)

protected def truncTo (f : FloatFmt) {n : Nat} (repr : BitVec n → Int)
    (a : Ty.Interp f) (Q : BitVec n → Prop) : Prop :=
  match f.unpack a with
  | .zero _ => Q 0
  | .finite s m e _ =>
    let t := UnpackedFloat.roundToInt s m e
    ∀ r, (repr (.ofInt _ t) = t → r = .ofInt _ t) → Q r
  | _ => ∀ r, Q r

end Lean.Kernel.LAsm.FloatFmt
