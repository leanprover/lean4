/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Nat
import all Lean.Kernel.VM.Refinement.NatCode
import all Lean.Kernel.VM.Refinement.Callback
import all Lean.Kernel.VM.Refinement.Uncurry
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-! List elements can be ordinary values or functions. -/

namespace Lean.Kernel.VM.Refinement.BRec
open Lean
open ArrayOps (Spine)

variable {c : Context} {p : Program} {t : Spec.Term} {s : Store}

-- A function can be stored in a list. A recursive step receives the
-- same signature as a field projected from a record.
def tailType : MethodResult → ScalarType
  | .data ty => .chunk ty
  | .more args out => .methods args out

def itemRep (c : Context) : MethodResult → ValueRep c
  | .data ty => ty.rep c
  | .more args out => FunctionRep c (args.reps c) (out.rep c)

theorem plainItem (a : MethodResult) : (MethodResult.slot a).plain := by
  cases a <;> rfl

theorem toSlot {a : MethodResult} {v : Value}
    (allow : ∀ args out, a = .more args out → c.program = some p)
    (value : (itemRep c a).holds (v,s) t) : ((MethodResult.slot a).rep c p).holds (v,s) t := by
  cases a with
  | data _ => exact value
  | more _ _ => exact Callback.ofField (allow _ _ rfl) value

theorem restateItem {item : MethodResult} {v : Value}
    (value : (itemRep c item).holds (v,s) t) (u : Store) :
    (itemRep c item).holds (v,u) t := by
  cases item with
  | data _ => exact ScalarType.restate value _
  | more _ _ => exact value

theorem restateList {item : MethodResult} {vs : List Value} {r : Option Value}
    (h : Spine c.model (fun x u => (itemRep c item).holds (x,s) u) vs r t)
    (u : Store) : Spine c.model (fun x a => (itemRep c item).holds (x,u) a) vs r t := by
  induction h with
  | more hx red => exact .more (restateItem hx u) red
  | nil hn => exact .nil hn
  | cons hx hc ht h _ ih => exact .cons (restateItem hx u) hc ht h ih

end Lean.Kernel.VM.Refinement.BRec
