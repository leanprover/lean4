module

/-!
Tests `compiler.exportBorrowAnnotation`, which makes borrow annotations on the parameters of an
`@[export]` declaration part of its exported ABI instead of rejecting them, and rejects the
declaration if borrow inference cannot honor such an annotation.
-/

/-! Without the option, borrow annotations on exports are still rejected. -/

/--
error:  Declaration exportLenDefault is marked as `export` but some of its parameters have borrow annotations.
 Consider using `set_option compiler.ignoreBorrowAnnotation true in` to suppress the borrow annotations in its type,
 or `set_option compiler.exportBorrowAnnotation true in` to make them part of its exported ABI.
 If the declaration is part of an `export`/`extern` pair make sure to mirror the annotations at the `extern` declaration.
-/
#guard_msgs in
@[export test_export_len_default]
public def exportLenDefault (x : @& String) : Nat := x.length

/-! With the option, annotated parameters are borrowed and all others stay owned. -/

/--
trace: [Compiler.result] size: 5
    def exportLen @&x l : tobj :=
      let _x.1 := String.length x;
      let _x.2 := List.lengthTR._redArg l;
      dec l;
      let _x.3 := Nat.add _x.1 _x.2;
      dec _x.2;
      return _x.3
[Compiler.result] size: 2
    def exportLen._boxed x l : tobj :=
      let res := exportLen x l;
      dec[ref] x;
      return res
-/
#guard_msgs in
set_option compiler.exportBorrowAnnotation true in
set_option trace.Compiler.result true in
@[export test_export_len]
public def exportLen (x : @& String) (l : List Nat) : Nat := x.length + l.length

/-! Callers pass annotated arguments without incrementing them. -/

/--
trace: [Compiler.result] size: 4
    def useExportLen @&s l : tobj :=
      let _x.1 := exportLen s l;
      let _x.2 := String.length s;
      let _x.3 := Nat.add _x.1 _x.2;
      dec _x.1;
      return _x.3
[Compiler.result] size: 2
    def useExportLen._boxed s l : tobj :=
      let res := useExportLen s l;
      dec[ref] s;
      return res
-/
#guard_msgs in
set_option trace.Compiler.result true in
public def useExportLen (s : String) (l : List Nat) : Nat := exportLen s l + s.length

/-! An annotation that borrow inference has to override is an error instead of a silent ABI change. -/

/--
error: Declaration exportLoop is marked as `export` and its parameter `x` is annotated as borrowed, but it must be owned: tail call preservation of exportLoop
-/
#guard_msgs in
set_option compiler.exportBorrowAnnotation true in
@[export test_export_loop]
public partial def exportLoop (x : @& List Nat) (acc : Nat) : Nat :=
  match x with
  | [] => acc
  | _ :: t => exportLoop (t.map (· + 1)) (acc + 1)
