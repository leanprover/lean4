/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andres Erbsen, Sarah Fujimori
-/
module


prelude
public import Init
public import Lean.Kernel.LAsm.ToBytes

namespace Lean.Kernel.LAsm
open Lean.Kernel.LAsm

public section

abbrev Mem (w : Nat) : Type := BitVec w → Option UInt8

@[expose] def Mem.empty {w} : Mem w := fun _ => none

instance {w} : EmptyCollection (Mem w) := ⟨Mem.empty⟩

instance {w} : Membership (BitVec w) (Mem w) := ⟨fun m k => (m k).isSome⟩

@[expose] def Mem.get? {w} (m : Mem w) (k : BitVec w) : Option UInt8 := m k

@[expose] def Mem.union {w} (m₁ m₂ : Mem w) : Mem w :=
  fun k => m₂ k <|> m₁ k

@[expose] def Mem.inter {w} (m₁ m₂ : Mem w) : Mem w :=
  fun k => if (m₂ k).isSome then m₁ k else none

@[expose] def Mem.erase {w} (m : Mem w) (k : BitVec w) : Mem w :=
  fun a => if a = k then none else m a

@[expose] def Mem.Sub {w} (m m' : Mem w) : Prop :=
  ∀ k b, m k = some b → m' k = some b

@[expose] def Mem.sep {w} (p q : Mem w → Prop) (m : Mem w) : Prop :=
  ∃ a b, a.union b = m ∧ a.inter b = ∅ ∧ p a ∧ q b

-- type with: \st
scoped infixl:60 " ⋆ " => Mem.sep
scoped notation:70 m " =⋆ " P => P m

@[expose] def Mem.loadBytes {w} (m : Mem w) (a : BitVec w) (n : Nat) : Option (List UInt8) :=
  ((List.range n).map (fun i => m.get? (a + .ofNat _ i))).mapM id

@[expose] def List.At {w} (bs : List UInt8) (a : BitVec w) : Mem w :=
  fun x => bs[(x - a).toNat]?

@[expose] def Mem.storeBytes {w} (m : Mem w) (a : BitVec w) (bs : List UInt8) : Mem w :=
  m.union (bs.At a)

end

end Lean.Kernel.LAsm
