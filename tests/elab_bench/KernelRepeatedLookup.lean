module

/-! Run with `LEAN_KERNEL_NBE=off lean -j1 KernelRepeatedLookup.lean`, then with `on`.
Each lookup misses at the end of the list. The last two goals are definitionally equal. -/

set_option Elab.async false

def hits (k : Nat) : Bool := (List.range 256).contains k

def keys := List.replicate 256 256

#time example : hits 256 = false := by decide +kernel
#time example : keys.any (fun k => hits k) = false := by decide +kernel
#time example : keys.any (fun k => id (hits k)) = false := by decide +kernel
