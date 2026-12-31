module

@[expose] public section

protected abbrev BitVec.unsigned {n : Nat} (x : BitVec n) : Int := x.toNat
