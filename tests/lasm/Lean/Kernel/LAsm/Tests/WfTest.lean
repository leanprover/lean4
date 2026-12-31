module

public import Lean.Kernel.LAsm

/-!
# Smoke Tests for `@[lasm_wf]` and `lasm_wf` (`Lean.Kernel.LAsm.Tests.WfTest`)

Exercises `by lasm_wf` over plain `import LAsm` on `PBody.Wf`, `PFnDef.Wf`, and `PModule.Wf`
covering `letro`, `letmem`, `letfn`, `stackAlloc`, `letin`, `memop`, `ite`, `loop`, `letjoin`,
`goto`, `call`, `ret`, `unreach`, `varArgs`, and a `private @[lasm_wf]` helper lemma.
-/

namespace Lean.Kernel.LAsm.Tests.WfTest

open Lean.Kernel.LAsm

public section

def smokeBody : PBody [.u64] := fun _var =>
  .letin () (.const (t := .u64) 1#64) fun (one, ()) =>
  .letjoin (as := [.u64])
    (fun j =>
      .loop (t_c := [.u64]) (t_b := [.u64]) (.var one, ())
        (fun lc lb (i, ()) =>
          .letin (.var i, .imm 10#64, ()) .ult fun (c, ()) =>
          .ite (.var c)
            (.letin (.var i, .imm 1#64, ()) .add fun (i', ()) => .goto (varArgs (i', ())) lc)
            (.goto (varArgs (i, ())) lb))
        (fun (res, ()) =>
          .ite (.imm 1#1) (.goto (.var res, ()) j) .unreach))
    (fun (out, ()) => .ret (.var out, ()))

theorem smokeBody_wf : smokeBody.Wf := by lasm_wf

def smokeFn (w : AddrWidth) : PFnDef w [w, .u64] [.u64] := fun _var =>
  .stackAlloc 8 .a8 fun sp =>
  .body fun (p, x, ()) =>
  .memop (.var sp, .var x, ()) (.store .W64 .W64) fun () =>
  .memop (.var p, ()) (.load .W64 .W64 .zext) fun (y, ()) =>
  .letin (.var x, .var y, ()) .add fun (z, ()) =>
  .ret (.var z, ())

theorem smokeFn_wf (w : AddrWidth) : (smokeFn w).Wf := by lasm_wf

def smokeMod (w : AddrWidth) : PModule w [([.u64], [.u64])] := fun _var =>
  .letro .a8 (.literal "ABCDEFGH".toUTF8) fun ro =>
  .letmem .a8 (.uninit 8) fun rw =>
  .letfn (smokeFn w _var) fun helper =>
  .letfn
    (.stackAlloc 8 .a8 fun tmp =>
     .body (as := [.u64]) fun (x, ()) =>
     .memop (.var ro, ()) (.load .W64 .W64 .zext) fun (tag, ()) =>
     .memop (.var rw, .var tag, ()) (.store .W64 .W64) fun () =>
     .call helper (.var tmp, .var x, ()) fun (y, ()) =>
     .letjoin (as := [.u64])
       (fun j =>
         .loop (t_c := [.u64]) (t_b := [.u64]) (varArgs (y, ()))
           (fun lc lb (acc, ()) =>
             .letin (.var acc, .imm 0#64, ()) .eq fun (z, ()) =>
             .ite (.var z) (.goto (.var acc, ()) lb)
               (.letin (.var acc, .imm 1#64, ()) .sub fun (acc', ()) =>
                 .goto (varArgs (acc', ())) lc))
           (fun (done, ()) => .ite (.imm 1#1) (.goto (.var done, ()) j) .unreach))
       (fun (res, ()) => .ret (.var res, ())))
    fun entry =>
  .ret (entry, ())

theorem smokeMod_wf (w : AddrWidth) : (smokeMod w).Wf := by lasm_wf

end

def privIncBody {var : Var} (x : var.val .u64) : Body var [.u64] :=
  .letin (.var x, .imm 1#64, ()) .add fun (y, ()) => .ret (.var y, ())

@[lasm_wf] theorem privIncBody_rel {var₁ var₂ : Var}
    {Vrel : ∀ {t : Ty}, var₁.val t → var₂.val t → Prop}
    {Lrel : ∀ {ts : List Ty}, var₁.label ts → var₂.label ts → Prop}
    {Frel : ∀ {as rs : List Ty}, var₁.fn as rs → var₂.fn as rs → Prop}
    {x₁ x₂} (hx : Vrel x₁ x₂) :
    Body.Rel @Vrel @Lrel @Frel (privIncBody x₁) (privIncBody x₂) := by
  unfold privIncBody; lasm_wf

public section

def privHelperMod : PModule .W64 [([.u64], [.u64])] := fun _var =>
  .letfn (.body (as := [.u64]) fun (x, ()) => privIncBody x) fun f => .ret (f, ())

theorem privHelperMod_wf : privHelperMod.Wf := by lasm_wf

end

@[irreducible] def unregBody {var : Var} (x : var.val .u64) : Body var [.u64] :=
  .letin (.var x, .imm 1#64, ()) .add fun (y, ()) => .ret (.var y, ())

def unregHelperMod : PModule .W64 [([.u64], [.u64])] := fun _var =>
  .letfn (smokeFn .W64 _var) fun okFn =>
  .letfn (.body (as := [.u64]) fun (x, ()) => unregBody x) fun badFn =>
  .letfn
    (.stackAlloc 8 .a8 fun sp =>
     .body (as := [.u64]) fun (x, ()) =>
     .call okFn (.var sp, .var x, ()) fun (y, ()) =>
     .call badFn (.var y, ()) fun (z, ()) =>
     .ret (.var z, ()))
    fun entry =>
  .ret (entry, ())

/--
error: lasm_wf: unable to close goal:
unregHelperMod.Wf
deepest stuck subgoal:
Body.Rel (@Vrel) (@Lrel) (@Frel) (unregBody xs₁.1) (unregBody xs₂.1)
-/
#guard_msgs in
example : unregHelperMod.Wf := by lasm_wf

-- Unlike unregHelperMod (missing @[lasm_wf]), nonParamMod is genuinely non-parametric (not Wf).
open Classical in
noncomputable def nonParamMod : PModule .W64 [([], [])] := fun var =>
  .letfn (.body (as := []) fun () =>
    if Nonempty (var.val .u64) then .ret () else .unreach) fun f =>
  .ret (f, ())

/--
error: lasm_wf: unable to close goal:
nonParamMod.Wf
deepest stuck subgoal:
Body.Rel (@Vrel) (@Lrel) (@Frel) (if Nonempty (var₁.val Ty.u64) then Body.ret () else Body.unreach)
  (if Nonempty (var₂.val Ty.u64) then Body.ret () else Body.unreach)
-/
#guard_msgs in
example : nonParamMod.Wf := by lasm_wf

end Lean.Kernel.LAsm.Tests.WfTest
