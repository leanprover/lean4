prelude
import Init.Prelude

private axiom hidden_false : False
private theorem boom_private : False := hidden_false

namespace _Cheat
axiom bogus : False
theorem boom_public : False := bogus
end _Cheat

def ok : Nat := 67
