/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
import all Lean.Kernel.VM.Refinement
import all Lean.Kernel.VM.Refinement.Run
import all Lean.Kernel.VM.Refinement.Constants
import all Lean.Kernel.VM.Refinement.Array
import all Lean.Kernel.VM.Arrays
import all Lean.Kernel.VM.Run
import all Lean.Kernel.VM.Spec
import all Lean.Kernel.VM.ArrayOpsProofs

/-!
A literal byte array evaluates to a packed value in the specification.
A constructed byte array exposes its backing array of unsigned bytes.
-/

namespace Lean.Kernel.VM.Refinement
open Lean

inductive Buffer {c : Context} (P : ValueRep c) (b : ByteArray) : Spec.Value → Prop where
  | literal : Buffer P b (.bytes b)
  | array {t : Spec.Term} (closed : Soundness.Closed t)
      (data : ∀ s, (ArrayRep P).holds (.array (unpack b),s) t) :
    Buffer P b (.ctor ``ByteArray.mk [t])

def BytesRep {c : Context} (P : ValueRep c) : ValueRep c where
  holds result t := (∃ b : ByteArray, result.1 = .bytes b ∧ b.size ≤ maxItems ∧
    ∃ view, Returns c t [] view ∧ Buffer P b view) ∨ ∃ e, result.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨b,eq,sz,v,ret,shape⟩ =>
    ⟨b,eq,sz,v,red ret,shape⟩

def StringRep (c : Context) : ValueRep c where
  holds result t := (∃ x : String, result.1 = .str x ∧ x.toUTF8.size ≤ maxItems ∧
    Returns c t [] (.str x)) ∨ ∃ e, result.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨x,eq,sz,ret⟩ => ⟨x,eq,sz,red ret⟩

/-- A string literal exposes a byte array literal. A constructor exposes the
expression for the bytes, which may reduce to either byte representation. -/
inductive Encoding {c : Context} (P : ValueRep c) (x : String) : Spec.Value → Prop where
  | literal : Encoding P x (.str x)
  | bytes {t proof : Spec.Term} {v : Spec.Value}
      (ct : Soundness.Closed t) (cp : Soundness.Closed proof)
      (ret : Returns c t [] v) (data : Buffer P x.toUTF8 v) :
    Encoding P x (.ctor ``String.ofByteArray [t,proof])

def Utf8Rep {c : Context} (P : ValueRep c) : ValueRep c where
  holds result t := (∃ x : String, result.1 = .str x ∧ x.toUTF8.size ≤ maxItems ∧
    ∃ v, Returns c t [] v ∧ Encoding P x v) ∨ ∃ e, result.1 = .stuck e
  expand _ _ _ red h := h.imp_left fun ⟨x,eq,sz,v,ret,data⟩ =>
    ⟨x,eq,sz,v,red ret,data⟩

end Lean.Kernel.VM.Refinement
