module

public import Simple.ToBytes

public section

/-!
# Kraken Memory Access

Pure `Init`-only byte-addressed partial memory (`Mem w := BitVec w → Option UInt8`).
All theorems live in `Simple.MemLemmas`.
-/

abbrev Mem (w : Nat) : Type := BitVec w → Option UInt8

@[expose] def Mem.empty {w} : Mem w := fun _ => none

instance {w} : EmptyCollection (Mem w) := ⟨Mem.empty⟩

instance {w} : Membership (BitVec w) (Mem w) := ⟨fun m k => (m k).isSome⟩

@[expose] def Mem.get? {w} (m : Mem w) (k : BitVec w) : Option UInt8 := m k

/-- Right-biased union (exact disjoint union when `m₁.inter m₂ = ∅`). -/
@[expose] def Mem.union {w} (m₁ m₂ : Mem w) : Mem w :=
  fun k => m₂ k <|> m₁ k

@[expose] def Mem.inter {w} (m₁ m₂ : Mem w) : Mem w :=
  fun k => if (m₂ k).isSome then m₁ k else none

@[expose] def Mem.erase {w} (m : Mem w) (k : BitVec w) : Mem w :=
  fun a => if a = k then none else m a

@[expose] def Mem.sep {w} (p q : Mem w → Prop) (m : Mem w) : Prop :=
  ∃ a b, a.union b = m ∧ a.inter b = ∅ ∧ p a ∧ q b

-- type with: \st
infixl:60 " ⋆ " => Mem.sep
notation:70 m " =⋆ " P => P m

@[expose] def Mem.loadBytes {w} (m : Mem w) (a : BitVec w) (n : Nat) : Option (List UInt8) :=
  ((List.range n).map (fun i => m.get? (a + .ofNat _ i))).mapM id

@[expose] def List.At {w} (bs : List UInt8) (a : BitVec w) : _root_.Mem w :=
  fun x => bs[(x - a).toNat]?

@[expose] def Mem.storeBytes {w} (m : Mem w) (a : BitVec w) (bs : List UInt8) : Mem w :=
  m.union (bs.At a)

end
