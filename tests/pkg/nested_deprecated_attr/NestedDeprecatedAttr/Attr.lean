import Lean
open Lean

syntax (name := wrapAttrs) "wrap_attrs" " (" &"attr" " := " Parser.Term.attrInstance,* ")" : attr

/-- The nested `attrInstance`s of `wrap_attrs (attr := ...)`. -/
def wrapAttrsForwarded (stx : Syntax) : Array Syntax :=
  match stx with
  | `(attr| wrap_attrs (attr := $attrs,*)) => attrs.getElems.map (·.raw)
  | _ => #[]

initialize registerBuiltinAttribute {
  name := `wrapAttrs
  descr := "apply the nested attributes"
  forwardedAttrs := wrapAttrsForwarded
  add := fun decl stx kind => do
    for attr in wrapAttrsForwarded stx do
      let inner := attr[1]
      -- simple attrs (e.g. `inline`) carry their name in the syntax; others (e.g. `deprecated`) use the syntax kind
      let name ← if inner.getKind == ``Parser.Attr.simple then pure inner[0].getId else
        let .str _ s := inner.getKind | throwError "unexpected attribute syntax"
        pure (.mkSimple s)
      let impl ← ofExcept <| getAttributeImpl (← getEnv) name
      impl.add decl inner kind
}
