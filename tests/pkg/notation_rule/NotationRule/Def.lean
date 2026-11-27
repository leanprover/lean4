module

/-!
Declares notations and syntax for use from `NotationRule.Use`.
-/

@[expose] public section

def myAdd (a b : Nat) : Nat := a + b

infixl:65 " +' " => myAdd

def apply (f : Nat → Nat) (x : Nat) := f x

notation "twice " e => apply (fun x => e + x) 1

namespace N
scoped notation "scoped!" => 4
end N

local notation "local!" => 5

def usesLocal := local!

syntax listItem := "item(" term ")"
syntax (name := itemList) "items[" listItem,* "]" : term
macro_rules | `(items[$[item($xs)],*]) => `([$xs,*])
