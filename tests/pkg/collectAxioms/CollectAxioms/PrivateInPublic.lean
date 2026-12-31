module

/-! A private theorem used in an exposed definition under `privateInPublic` is exported as an axiom. -/

set_option backward.privateInPublic true in
private theorem pipThm : True := trivial

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
@[expose] public def pipDef : PLift True := ⟨pipThm⟩
