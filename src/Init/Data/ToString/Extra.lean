/-
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura
-/
module

prelude
public import Init.Data.String.Defs
public import Init.Data.Int.Repr
import Init.Data.Char.Basic

public section

/--
Converts a list into a string, using `ToString.toString` to convert its elements.

The resulting string resembles list literal syntax, with the elements separated by `", "` and
enclosed in square brackets.

The resulting string may not be valid Lean syntax, because there's no such expectation for
`ToString` instances.

Examples:
* `[1, 2, 3].toString = "[1, 2, 3]"`
* `["cat", "dog"].toString = "[cat, dog]"`
* `["cat", "dog", ""].toString = "[cat, dog, ]"`
-/
protected def List.toString [ToString α] : List α → String
  | [] => "[]"
  | [x] => "[" ++ toString x ++ "]"
  | x::xs => String.push (xs.foldl (fun l r => l ++ ", " ++ toString r) ("[" ++ (toString x))) ']'

instance {α : Type u} [ToString α] : ToString (List α) :=
  ⟨List.toString⟩

instance [ToString α] : ToString (Array α) where
  toString xs := "#" ++ (toString xs.toList)

instance : ToString ByteArray := ⟨fun bs => bs.toList.toString⟩

/--
Renders a byte array as a byte string literal such as `b"ab\x00"`. Printable ASCII characters are
kept, all other bytes are escaped.
-/
def ByteArray.quote (bs : ByteArray) : String :=
  bs.foldl (init := "b\"") (fun s b => s ++ esc b.toNat) |>.push '"'
where
  esc (b : Nat) : String :=
    if b == '"'.toNat then "\\\"" else if b == '\\'.toNat then "\\\\"
    else if b == '\n'.toNat then "\\n" else if b == '\t'.toNat then "\\t"
    else if b == '\r'.toNat then "\\r"
    else if ' '.toNat ≤ b && b ≤ '~'.toNat then String.singleton (Char.ofNat b)
    else "\\x" |>.push (Nat.digitChar (b / 16)) |>.push (Nat.digitChar (b % 16))

instance : Repr ByteArray where
  reprPrec bs _ := ByteArray.quote bs

instance : Lean.Quote ByteArray Lean.byteStrLitKind where
  quote bs := ⟨Lean.Syntax.mkLit Lean.byteStrLitKind bs.quote⟩

instance : ToString Int where
  toString := Int.repr
