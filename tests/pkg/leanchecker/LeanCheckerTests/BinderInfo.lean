/-!
Types that differ only in binder information keep their own binder information in the export
(#16672). Checked by `run_test.sh`.
-/

def instanceArgument (p : Prop) [_d : Decidable p] : Bool := true
def explicitArgument {p : Prop} (_d : Decidable p) : Bool := true
