module

/-! All four predicates search the same list for the same missing key. -/

set_option Elab.async false

def hits (k : Nat) : Bool := (List.range 256).contains k

def keys := List.replicate 256 256

#time example : keys.any (fun k => hits k) = false := by decide +kernel
#time example : keys.any (fun k => (List.range 256).contains k) = false := by decide +kernel
#time example : keys.any (fun k => id ((List.range 256).contains k)) = false := by decide +kernel
#time example : keys.any (List.range 256).contains = false := by decide +kernel
