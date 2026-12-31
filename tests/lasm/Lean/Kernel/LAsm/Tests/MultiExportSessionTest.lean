module

public import Lean.Kernel.LAsm
import Lean.Kernel.LAsm.SemanticsLemmas
import Lean.Kernel.LAsm.MemLemmas
import Lean.Kernel.LAsm.ByteInterp
meta import Lean.Kernel.LAsm
meta import Lean.Kernel.LAsm.ByteInterp

/-!
# Heterogeneous Multi-Export, Stateful Multi-Call Session, & 32-Bit Memory Showcase

100% public `import LAsm` plain-PHOAS showcase (zero `import all`) demonstrating:
1. A heterogeneous multi-export module (`multiExportMod`) verified at BOTH
   `CallWp ... 0` (`addTag`) AND `TopCallWp ... 1 rfl` (`sumTagged`), sharing a read-only
   `letro` constant (`"A"`), `Body.Env.Sub` chaining, internal `Body.Wp.call_ret`, and live
   `ByteInterp` `#guard` execution via both `CompiledMod.evalOfWp` and `topCallInterpOfWp`.
2. A stateful multi-call `Module.Wp` session (`counterMod w`, polymorphic over `w : AddrWidth`)
   combining mutable `letmem` global state, `FnDef.stackAlloc` + `Post.stackDealloc_sep`, and
   `Body.Env.Sub` chaining across `init` → `step` → `step` → `get`, plus a live `.W32`
   memory/stack/global `ByteInterp` `#guard`.
-/

namespace Lean.Kernel.LAsm.Tests.MultiExportSessionTest

open Lean.Kernel.LAsm

/-! ### Local byte helpers -/

theorem bv64_ofNat_ofBytes_toBytes (v : BitVec 64) :
    BitVec.ofNat 64 (Nat.ofBytes (Nat.toBytes 8 v.toNat)) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [Nat.ofBytes_toBytes, BitVec.toNat_ofNat]
  change (v.toNat % 2 ^ 64) % 2 ^ 64 = v.toNat
  rw [Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

theorem tagBytes_toList : "A".toUTF8.toList = [65] := by
  rw [ByteArray.toList_eq_data_toList]
  decide

theorem load64_sep {w : AddrWidth} {romem m : Mem w.bits} {ptr : BitVec w.bits}
    {v : BitVec 64} {Q : Mem w.bits → vars Ty.Interp [.u64] → Prop} {F : Mem w.bits → Prop}
    (hsep : m =⋆ (Eq ((Nat.toBytes 8 v.toNat).At ptr) ⋆ F)) (h : Q m (v, ())) :
    MemOp.Wp romem m (.load .W64 .W64 .zext)
      (evalArgs (L := Pre w) (F := Fn w) (.var ptr, ())) Q := by
  refine MemOp.Wp.load_mem_sep (by rw [MemWidth.bytes_W64]; exact Nat.toBytes_length 8 v.toNat)
    (by simpa only [evalArgs, Arg.eval_var] using hsep) ?_
  simp only [ExtMode.extend, DataWidth.bits, DataWidth.bytes, AluWidth.bytes]
  rw [MemWidth.bits_W64]
  change Q m (BitVec.zeroExtend 64 (BitVec.ofNat 64 (Nat.ofBytes (Nat.toBytes 8 v.toNat))), ())
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, bv64_ofNat_ofBytes_toBytes]
  exact h

theorem store64_sep {w : AddrWidth} {romem m : Mem w.bits} {ptr : BitVec w.bits}
    {v : BitVec 64} {oldBs : List UInt8}
    {Q : Mem w.bits → vars Ty.Interp [] → Prop} {F : Mem w.bits → Prop}
    (hlen : oldBs.length = 8) (hsep : m =⋆ (Eq (oldBs.At ptr) ⋆ F))
    (h : ∀ m', (m' =⋆ (Eq ((Nat.toBytes 8 v.toNat).At ptr) ⋆ F)) → Q m' ()) :
    MemOp.Wp romem m (.store .W64 .W64)
      (evalArgs (L := Pre w) (F := Fn w) (.var ptr, .var v, ())) Q :=
  MemOp.Wp.store_sep (hlen.trans MemWidth.bytes_W64.symm)
    (by simpa only [evalArgs, Arg.eval_var] using hsep)
    fun m' hm' =>
      h m' (by simpa only [evalArgs, Arg.eval_var, MemWidth.bytes_W64] using hm')

public section

/-! ### 1. Heterogeneous multi-export (`letro`, `CallWp` at `0` + `TopCallWp` at `1`) -/

abbrev multiExportSig : List FnTy := [([.u64], [.u64]), byteArrayFnSig .W64]

/-- Add read-only tag byte (`65`) to `x`. -/
def addTagFn (var : Var) (tag : var.val .u64) : FnDef .W64 var [.u64] [.u64] :=
  .body fun (x, ()) =>
  .memop (.var tag, ()) (.load .W8 .W64 .zext) fun (t, ()) =>
  .letin (.var x, .var t, ()) .add fun (y, ()) =>
  .ret (.var y, ())

def sumTaggedFn (var : Var) (addTag : var.fn [.u64] [.u64]) :
    FnDef .W64 var (byteArrayFnSig .W64).1 (byteArrayFnSig .W64).2 :=
  .body fun (_p1, len1, _p2, len2, _p3, len3, ()) =>
  .letin (.var len1, .var len2, ()) .add fun (s12, ()) =>
  .letin (.var s12, .var len3, ()) .add fun (tot, ()) =>
  .call addTag (.var tot, ()) fun (res, ()) =>
  .ret (.var res, ())

def multiExportMod : PModule .W64 multiExportSig := fun var =>
  .letro .a1 (.literal "A".toUTF8) fun tag =>
  .letfn (addTagFn var tag) fun fAdd =>
  .letfn (sumTaggedFn var fAdd) fun fSum =>
  .ret (fAdd, fSum, ())

theorem multiExportMod_wf : multiExportMod.Wf := by lasm_wf

private theorem addTagFn_wp {env : Body.Env .W64} {s : Body.State .W64} {tag x : BitVec 64}
    {Q : Post .W64 [.u64]} {F : Mem 64 → Prop}
    (htag : env.ro =⋆ (Eq ("A".toUTF8.toList.At tag) ⋆ F))
    (hQ : Q s (x + 65#64, ())) :
    FnDef.Wp env s (addTagFn (Var.sem .W64) tag) (x, ()) Q := by
  apply FnDef.Wp.body
  apply Body.Wp.memop
  refine MemOp.Wp.load_ro_sep (bs := [65]) (F := F) MemWidth.bytes_W8.symm
    (by simpa only [evalArgs, Arg.eval_var, tagBytes_toList] using htag) ?_
  apply Body.Wp.letin; apply Op.Wp.add
  apply Body.Wp.ret
  simp only [evalArgs, Arg.eval_var, ExtMode.extend, DataWidth.bits, DataWidth.bytes,
    AluWidth.bytes, Body.State.withMem_mem]
  rw [MemWidth.bits_W8,
    show BitVec.zeroExtend 64 (BitVec.ofNat 8 (Nat.ofBytes [65])) = 65#64 by decide]
  exact hQ

/-- Export 0 (`0 : Fin 2`): `addTag x = x + 65` via `Body.Env.Sub.ro_sep` chaining. -/
theorem multiExport_callWp (x : BitVec 64) :
    CallWp multiExportMod 0 (x, ()) (Eq (x + 65#64, ())) := by
  refine Module.Wp.letro_sep (R := Eq (∅ : Mem 64))
    (by simp only [Module.State.initEnv_empty, Body.Env.ro_empty]) ?_
  apply ByteArrayExpr.Wp.literal
  intro ms₁ tag _ _ _ hro₁ _ _
  apply Module.Wp.letfn; intro ms₂ fAdd hsub₁₂ _ hfAdd
  apply Module.Wp.letfn; intro ms₃ _ hsub₂₃ _ _
  apply Module.Wp.ret
  obtain ⟨_, htag₃⟩ := (hsub₁₂.trans hsub₂₃).ro_sep hro₁
  apply hfAdd _ _ _ _ hsub₂₃
  exact addTagFn_wp htag₃ (Post.ret.intro rfl)

/-- Export 1 (`1 : Fin 2`): `sumTagged` sums the 3 `ByteArray` lengths and adds the `ro` tag. -/
theorem multiExport_topCallWp (bs₁ bs₂ bs₃ : ByteArray) :
    TopCallWp multiExportMod 1 rfl bs₁ bs₂ bs₃
      (Eq (bs₁, bs₂, bs₃,
        BitVec.ofNat 64 bs₁.size + BitVec.ofNat 64 bs₂.size +
          BitVec.ofNat 64 bs₃.size + 65#64)) := by
  refine Module.Wp.letro_sep (R := Eq (∅ : Mem 64))
    (by simp only [Module.State.initEnv_empty, Body.Env.ro_empty]) ?_
  apply ByteArrayExpr.Wp.literal
  intro ms₁ tag _ _ _ hro₁ _ _
  apply Module.Wp.letfn; intro ms₂ fAdd hsub₁₂ _ hfAdd
  apply Module.Wp.letfn; intro ms₃ fSum hsub₂₃ _ hfSum
  apply Module.Wp.ret
  intro a₁ a₂ a₃ m₀ _ _ _ _ _ _ mb₁ mb₂ mb₃ hsep _ _ _
  obtain ⟨_, htag₃⟩ := (hsub₁₂.trans hsub₂₃).ro_sep hro₁
  apply hfSum _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  apply Body.Wp.letin; apply Op.Wp.add
  apply Body.Wp.letin; apply Op.Wp.add
  refine Body.Wp.call_ret (P := fun s' (r, ()) =>
      s' = ms₃.initState.withMem m₀ ∧
      r = BitVec.ofNat 64 bs₁.size + BitVec.ofNat 64 bs₂.size +
          BitVec.ofNat 64 bs₃.size + 65#64) ?_ ?_
  · apply hfAdd _ _ _ _ hsub₂₃
    exact addTagFn_wp htag₃ (Post.ret.intro ⟨rfl, by simp only [Arg.eval_var]; rfl⟩)
  · intro s' (res, ()) ⟨hs', hres⟩
    subst hs'; subst hres
    apply Body.Wp.ret
    apply Post.ret.intro
    simp only [evalArgs, Arg.eval_var]
    refine ⟨bs₁, bs₂, bs₃, rfl, rfl, rfl, ⟨Eq ms₃.initState.mem, ?_⟩, rfl⟩
    rw [Body.State.mem_withMem]
    rwa [show (Eq mb₁ ⋆ Eq mb₂ ⋆ Eq mb₃ ⋆ Eq ms₃.initState.mem) =
        (Eq ms₃.initState.mem ⋆ Eq mb₁ ⋆ Eq mb₂ ⋆ Eq mb₃) by ac_rfl]

/-! ### 2. `AddrWidth`-polymorphic stateful session (`letmem`, `stackAlloc`, `stackDealloc_sep`) -/

abbrev counterSig : List FnTy := [([.u64], []), ([.u64], []), ([], [.u64])]

def initFn {w : AddrWidth} (var : Var) (acc : var.val w) : FnDef w var [.u64] [] :=
  .body fun (v, ()) =>
  .memop (.var acc, .var v, ()) (.store .W64 .W64) fun () =>
  .ret ()

/-- `step` stages `cur + delta` through an 8-byte stack slot before storing into `acc`. -/
def stepFn {w : AddrWidth} (var : Var) (acc : var.val w) : FnDef w var [.u64] [] :=
  .stackAlloc 8 .a8 fun tmp =>
  .body fun (delta, ()) =>
  .memop (.var acc, ()) (.load .W64 .W64 .zext) fun (cur, ()) =>
  .letin (.var cur, .var delta, ()) .add fun (next, ()) =>
  .memop (.var tmp, .var next, ()) (.store .W64 .W64) fun () =>
  .memop (.var tmp, ()) (.load .W64 .W64 .zext) fun (staged, ()) =>
  .memop (.var acc, .var staged, ()) (.store .W64 .W64) fun () =>
  .ret ()

def getFn {w : AddrWidth} (var : Var) (acc : var.val w) : FnDef w var [] [.u64] :=
  .body fun () =>
  .memop (.var acc, ()) (.load .W64 .W64 .zext) fun (cur, ()) =>
  .ret (.var cur, ())

def withCounter {w : AddrWidth} {sig : List FnTy} (var : Var)
    (k : var.fn [.u64] [] → var.fn [.u64] [] → var.fn [] [.u64] → Module w var sig) :
    Module w var sig :=
  .letmem .a8 (.uninit 8) fun acc =>
  .letfn (initFn var acc) fun fInit =>
  .letfn (stepFn var acc) fun fStep =>
  .letfn (getFn var acc) fun fGet =>
  k fInit fStep fGet

def counterMod (w : AddrWidth := .W64) : PModule w counterSig := fun var =>
  withCounter var fun fInit fStep fGet => .ret (fInit, fStep, fGet, ())

theorem counterMod_wf (w : AddrWidth := .W64) : (counterMod w).Wf := by lasm_wf

private abbrev holdsAcc {w : AddrWidth} (acc : BitVec w.bits) (v : BitVec 64)
    (F : Mem w.bits → Prop) (s : Body.State w) : Prop :=
  s.mem =⋆ (Eq ((Nat.toBytes 8 v.toNat).At acc) ⋆ F)

private theorem initFn_wp {w : AddrWidth} {env : Body.Env w} {s : Body.State w}
    {acc : BitVec w.bits} {v : BitVec 64} {oldBs : List UInt8} {F : Mem w.bits → Prop}
    {Q : Post w []}
    (hlen : oldBs.length = 8) (hsep : s.mem =⋆ (Eq (oldBs.At acc) ⋆ F))
    (hQ : ∀ s', holdsAcc acc v F s' → Q s' ()) :
    FnDef.Wp env s (initFn (Var.sem w) acc) (v, ()) Q := by
  apply FnDef.Wp.body
  refine Body.Wp.memop (store64_sep hlen hsep fun m₁ hm₁ => Body.Wp.ret ?_)
  exact hQ _ (by simpa only [holdsAcc, Body.State.mem_withMem, Arg.eval_var] using hm₁)

private theorem stepFn_wp {w : AddrWidth} {env : Body.Env w} {s : Body.State w}
    {acc : BitVec w.bits} {cur delta : BitVec 64} {F : Mem w.bits → Prop} {Q : Post w []}
    (hcur : holdsAcc acc cur F s) (hQ : ∀ s', holdsAcc acc (cur + delta) F s' → Q s' ()) :
    FnDef.Wp env s (stepFn (Var.sem w) acc) (delta, ()) Q := by
  refine FnDef.Wp.stackAlloc_sep (R := Eq ((Nat.toBytes 8 cur.toNat).At acc) ⋆ F)
    hcur fun tmp bTmp s₀ _ hszTmp _ _ hsep0 => ?_
  apply FnDef.Wp.body
  refine Body.Wp.memop (load64_sep (Mem.sep_assoc.mp (Mem.sep_comm.mp hsep0)) ?_)
  simp only [Body.State.withMem_mem]
  apply Body.Wp.letin; apply Op.Wp.add
  refine Body.Wp.memop (store64_sep (by rw [ByteArray.length_toList]; exact hszTmp)
    hsep0 fun m₁ hsep1 => ?_)
  refine Body.Wp.memop (load64_sep (by simpa only [Body.State.mem_withMem] using hsep1) ?_)
  simp only [Body.State.withMem_mem]
  refine Body.Wp.memop (store64_sep (Nat.toBytes_length 8 cur.toNat)
    (by simpa only [Body.State.mem_withMem] using Mem.sep_assoc.mp (Mem.sep_comm.mp hsep1))
    fun m₂ hsep2 => ?_)
  exact Body.Wp.ret (Post.stackDealloc_sep (Nat.toBytes_length 8 _)
    (by simpa only [Body.State.mem_withMem] using Mem.sep_comm.mp (Mem.sep_assoc.mpr hsep2))
    fun s' hs' => hQ s' (by simpa only [holdsAcc, Arg.eval_var] using hs'))

private theorem getFn_wp {w : AddrWidth} {env : Body.Env w} {s : Body.State w}
    {acc : BitVec w.bits} {cur : BitVec 64} {F : Mem w.bits → Prop} {Q : Post w [.u64]}
    (hcur : holdsAcc acc cur F s) (hQ : Q s (cur, ())) :
    FnDef.Wp env s (getFn (Var.sem w) acc) () Q := by
  apply FnDef.Wp.body
  refine Body.Wp.memop (load64_sep hcur ?_)
  exact Body.Wp.ret (by simpa only [evalArgs, Arg.eval_var, Body.State.withMem_mem] using hQ)

private theorem withCounter_wp {w : AddrWidth} {sig : List FnTy}
    {k : Fn w [.u64] [] → Fn w [.u64] [] → Fn w [] [.u64] → Module w (Var.sem w) sig}
    {Q : Module.State w → ExportFns w sig → Prop}
    (hk : ∀ (ms : Module.State w) (acc : BitVec w.bits)
        (fInit fStep : Fn w [.u64] []) (fGet : Fn w [] [.u64]),
      (∀ env s v F Q', ms.initEnv.Sub env →
        (∃ oldBs : List UInt8, oldBs.length = 8 ∧ s.mem =⋆ (Eq (oldBs.At acc) ⋆ F)) →
        (∀ s', holdsAcc acc v F s' → Q' s' ()) → fInit.Wp env s (v, ()) Q') →
      (∀ env s cur delta F Q', ms.initEnv.Sub env → holdsAcc acc cur F s →
        (∀ s', holdsAcc acc (cur + delta) F s' → Q' s' ()) → fStep.Wp env s (delta, ()) Q') →
      (∀ env s cur F Q', ms.initEnv.Sub env → holdsAcc acc cur F s →
        Q' s (cur, ()) → fGet.Wp env s () Q') →
      (∃ oldBs : List UInt8, oldBs.length = 8 ∧
        ∃ F, ms.initState.mem =⋆ (Eq (oldBs.At acc) ⋆ F)) →
      Module.Wp ms (k fInit fStep fGet) Q) :
    Module.Wp Module.State.empty (withCounter (Var.sem w) k) Q := by
  refine Module.Wp.letmem_sep (R := Eq (∅ : Mem w.bits))
    (by simp only [Module.State.initState_empty, Body.State.mem_empty]) ?_
  apply ByteArrayExpr.Wp.uninit
  intro b hsz ms₁ acc _ _ _ _ hsep₁ _
  apply Module.Wp.letfn; intro ms₂ fInit _ hmem₁₂ hfInit
  apply Module.Wp.letfn; intro ms₃ fStep hsub₂₃ hmem₂₃ hfStep
  apply Module.Wp.letfn; intro ms₄ fGet hsub₃₄ hmem₃₄ hfGet
  obtain ⟨F, hsep₄⟩ := (hmem₁₂.trans (hmem₂₃.trans hmem₃₄)).sep hsep₁
  exact hk ms₄ acc fInit fStep fGet
    (fun _ _ _ _ _ hsub ⟨_, hlen, hs⟩ hq =>
      hfInit _ _ _ _ ((hsub₂₃.trans hsub₃₄).trans hsub) (initFn_wp hlen hs hq))
    (fun _ _ _ _ _ _ hsub hs hq =>
      hfStep _ _ _ _ (hsub₃₄.trans hsub) (stepFn_wp hs hq))
    (fun _ _ _ _ _ hsub hs hq =>
      hfGet _ _ _ _ hsub (getFn_wp hs hq))
    ⟨b.toList, by rw [ByteArray.length_toList]; exact hsz, F, hsep₄⟩

/-- Stateful multi-call session sharing mutable `letmem` global `acc` across four calls
(polymorphic in `w : AddrWidth`, exercising `FnDef.stackAlloc` + `Post.stackDealloc_sep`). -/
theorem counter_session_wp (w : AddrWidth := .W64) (v₀ d₁ d₂ : BitVec 64) :
    Module.Wp Module.State.empty (counterMod w (Var.sem w)) fun ms (fInit, fStep, fGet, ()) =>
      fInit.Wp ms.initEnv ms.initState (v₀, ()) (Post.ret fun s₁ () =>
        fStep.Wp ms.initEnv s₁ (d₁, ()) (Post.ret fun s₂ () =>
          fStep.Wp ms.initEnv s₂ (d₂, ()) (Post.ret fun s₃ () =>
            fGet.Wp ms.initEnv s₃ () (Post.ret fun _ (r, ()) =>
              r = v₀ + d₁ + d₂)))) := by
  refine withCounter_wp fun _ _ _ _ _ hfInit hfStep hfGet ⟨oldBs, hlen, F, hsep⟩ =>
    Module.Wp.ret ?_
  refine hfInit _ _ _ F _ (Body.Env.Sub.refl _) ⟨oldBs, hlen, hsep⟩ fun s₁ hs₁ => Post.ret.intro ?_
  refine hfStep _ _ _ _ F _ (Body.Env.Sub.refl _) hs₁ fun s₂ hs₂ => Post.ret.intro ?_
  refine hfStep _ _ _ _ F _ (Body.Env.Sub.refl _) hs₂ fun s₃ hs₃ => Post.ret.intro ?_
  exact hfGet _ _ _ F _ (Body.Env.Sub.refl _) hs₃ (Post.ret.intro rfl)

/-- Single-call wrapper running the entire `init → step → step → get` session inside LAsm,
demonstrating live `.W32` and `.W64` memory, stack, and global execution via `ByteInterp`. -/
def counterRunMod (w : AddrWidth) : PModule w [([.u64, .u64, .u64], [.u64])] := fun var =>
  withCounter var fun fInit fStep fGet =>
  .letfn (.body (as := [.u64, .u64, .u64]) fun (v₀, d₁, d₂, ()) =>
    .call fInit (.var v₀, ()) fun () =>
    .call fStep (.var d₁, ()) fun () =>
    .call fStep (.var d₂, ()) fun () =>
    .call fGet () fun (r, ()) =>
    .ret (.var r, ())) fun fRun =>
  .ret (fRun, ())

theorem counterRunMod_wf (w : AddrWidth) : (counterRunMod w).Wf := by lasm_wf

theorem counterRun_callWp (w : AddrWidth) (v₀ d₁ d₂ : BitVec 64) :
    CallWp (counterRunMod w) 0 (v₀, d₁, d₂, ()) (Eq (v₀ + d₁ + d₂, ())) := by
  refine withCounter_wp fun ms acc _ _ _ hfInit hfStep hfGet ⟨oldBs, hlen, F, hsep⟩ => ?_
  apply Module.Wp.letfn; intro ms₅ fRun hsub₄₅ hmem₄₅ hfRun
  apply Module.Wp.ret
  obtain ⟨F', hsep₅⟩ := hmem₄₅.sep hsep
  apply hfRun _ _ _ _ (Body.Env.Sub.refl _)
  apply FnDef.Wp.body
  refine Body.Wp.call_ret (P := fun s₁ () => holdsAcc acc v₀ F' s₁)
    (hfInit _ _ _ F' _ hsub₄₅ ⟨oldBs, hlen, hsep₅⟩ fun _ h => Post.ret.intro h)
    fun s₁ () hs₁ => ?_
  refine Body.Wp.call_ret (P := fun s₂ () => holdsAcc acc (v₀ + d₁) F' s₂)
    (hfStep _ _ _ _ F' _ hsub₄₅ hs₁ fun _ h => Post.ret.intro h) fun s₂ () hs₂ => ?_
  refine Body.Wp.call_ret (P := fun s₃ () => holdsAcc acc (v₀ + d₁ + d₂) F' s₃)
    (hfStep _ _ _ _ F' _ hsub₄₅ hs₂ fun _ h => Post.ret.intro h) fun s₃ () hs₃ => ?_
  refine Body.Wp.call_ret (P := fun _ (r, ()) => r = v₀ + d₁ + d₂)
    (hfGet _ _ _ F' _ hsub₄₅ hs₃ (Post.ret.intro rfl)) fun _ (r, ()) hr => ?_
  exact Body.Wp.ret (Post.ret.intro (by simp only [evalArgs, Arg.eval_var, hr]))

end

/-! ### 3. Live `ByteInterp` execution checks (`evalOfWp?`, `topCallInterpOfWp?`, and `.W32`) -/

def runAddTag (x : BitVec 64) : Option (BitVec 64) :=
  (ByteInterp.evalOfWp? multiExportMod multiExportMod_wf 0 (x, ())
    ⟨_, multiExport_callWp x⟩).map Prod.fst

def runSumTagged (bs₁ bs₂ bs₃ : ByteArray) : Option (BitVec 64) :=
  (ByteInterp.topCallInterpOfWp? multiExportMod multiExportMod_wf 1 rfl bs₁ bs₂ bs₃
    ⟨_, multiExport_topCallWp bs₁ bs₂ bs₃⟩).map (·.2.2.2)

def runCounter (w : AddrWidth) (v₀ d₁ d₂ : BitVec 64) : Option (BitVec 64) :=
  (ByteInterp.eval1OfWp? (counterRunMod w) (counterRunMod_wf w) (v₀, d₁, d₂, ())
    ⟨_, counterRun_callWp w v₀ d₁ d₂⟩).map Prod.fst

#guard runAddTag 10#64 == some 75#64
#guard runSumTagged "hi".toUTF8 "abc".toUTF8 "!".toUTF8 == some 71#64
#guard runCounter .W32 10#64 5#64 7#64 == some 22#64
#guard runCounter .W64 10#64 5#64 7#64 == some 22#64

end Lean.Kernel.LAsm.Tests.MultiExportSessionTest
