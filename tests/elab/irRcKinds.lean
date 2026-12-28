module
import Init

/-! Exercise decoded RC on unconditionally boxed fields, tagged fields and polymorphic values. -/

structure RcFields where
  data : Array Nat
  word : UInt64
  next : List String

@[noinline] def duplicate {α : Type} (v : α) : Array α := #[v, v, v, v]
@[noinline] def takeData (x : RcFields) := x.data
@[noinline] def takeNext (x : RcFields) := x.next
@[noinline] def doubleData (x : RcFields) := (x.data, x.data)
@[noinline] def takePoly (p : α × β) := p.2
@[noinline] def retain (v : @& Array Nat) := duplicate v

#eval show IO Unit from do
  for i in [:256] do
    let a := #[i, i + 1]
    let v : UInt64 := if i % 2 == 0 then i.toUInt64 else 0xffffffffffffffff
    let xs := if i < 22 then [] else [toString i]
    let x := RcFields.mk a v xs
    let ys := takeNext x
    let (a₁, a₂) := doubleData x
    let copies := retain (takeData x)
    let w := takePoly (xs, v)
    let s := takePoly (w, ys)
    unless w == v && s == xs && copies == #[a, a, a, a] && a₁.push i == #[i, i + 1, i]
        && a₂ == a && duplicate w == #[v,v,v,v] do
      throw <| IO.userError "incorrect reference transfer"
