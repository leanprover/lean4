/-!
Regression test for borrow annotations on non-object parameters on export functions.

We force export functions to maintain their borrow signature. However, in this case having `n` be
marked as borrowed doesn't make sense because it can never end up being borrowed to begin with.
Thus we do not want to throw an error on n becoming owned.

The main reason to allow a borrow annotation on `n` is that generic types with borrow annotations
on values of their generic parameter might end up introducing borrow annotations on scalar types
but we do not want to error in this case.
-/

set_option compiler.exportBorrowAnnotation true in
@[export verif_scalar_tail]
partial def scalarTail (n : @& UInt8) (acc : UInt8) : UInt8 :=
  if n == 0 then acc else scalarTail (n - 1) (acc + 1)
