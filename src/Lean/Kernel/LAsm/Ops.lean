module

public import LAsm.Types
public import LAsm.Mem
import LAsm.Impl.Ops
import LAsm.MemCfg.Impl.Semantics

namespace LAsm.Ops

open LAsm

public structure Op (as ts : List Ty) : Type where
  private mk ::
  private impl : LAsm.Impl.Op as ts

public def Op.const {t : Ty} (c : t.Interp) : Op [] [t] := ⟨.const c⟩
public def Op.add {w : AluWidth} : Op [w, w] [w] := ⟨.add⟩
public def Op.mul {w : AluWidth} : Op [w, w] [w] := ⟨.mul⟩
public def Op.shl {w : AluWidth} : Op [w, w] [w] := ⟨.shl⟩
public def Op.eq {t : Ty} : Op [t, t] [.bool] := ⟨.eq⟩
public def Op.ne {t : Ty} : Op [t, t] [.bool] := ⟨.ne⟩

public def Op.Wp {as ts : List Ty} (op : Op as ts) (xs : vars Ty.Interp as)
    (Q : vars Ty.Interp ts → Prop) : Prop :=
  LAsm.Impl.Op.Wp as op.impl xs Q

public theorem Op.Wp.const {t : Ty} {c : t.Interp} {Q : vars Ty.Interp [t] → Prop}
    (h : Q (c, ())) : Op.Wp (.const c) () Q := h

public theorem Op.Wp.add {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a + b, ())) : Op.Wp .add (a, b, ()) Q := h

public theorem Op.Wp.mul {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : Q (a * b, ())) : Op.Wp .mul (a, b, ()) Q := h

public theorem Op.Wp.shl {w : AluWidth} {a b : BitVec w.bits} {Q : vars Ty.Interp [w] → Prop}
    (h : ∀ r : BitVec w.bits, (b.toNat < w.bits → r = a <<< b.toNat) → Q (r, ())) :
    Op.Wp .shl (a, b, ()) Q := h

public theorem Op.Wp.eq {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (if a = b then 1#1 else 0#1, ())) : Op.Wp (.eq (t := t)) (a, b, ()) Q := h

public theorem Op.Wp.ne {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (if a = b then 0#1 else 1#1, ())) : Op.Wp (.ne (t := t)) (a, b, ()) Q := h

public structure MemOp (as ts : List Ty) : Type where
  private mk ::
  private impl : LAsm.Impl.MemOp as ts

public def MemOp.load (aW : AluWidth) (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) :
    MemOp [aW] [dst] :=
  ⟨.load aW mW dst ext⟩

public def MemOp.store (aW : AluWidth) (mW : MemWidth) (src : DataWidth) :
    MemOp [aW, src] [] :=
  ⟨.store aW mW src⟩

public def MemOp.prefetch (hint : UInt8) (aW : AluWidth) : MemOp [aW] [] :=
  ⟨.prefetch hint aW⟩

public def MemOp.Wp (romem m : Mem 64) {as ts : List Ty} (op : MemOp as ts)
    (xs : vars Ty.Interp as) (Q : Mem 64 → vars Ty.Interp ts → Prop) : Prop :=
  LAsm.MemCfg.Impl.MemOp.Wp ⟨romem⟩ ⟨m⟩ as op.impl xs (fun s' r => Q s'.mem r)

public theorem MemOp.Wp.load_mem {romem m : Mem 64} {aW : AluWidth} {mW : MemWidth} {dst : DataWidth}
    {ext : ExtMode} {a : BitVec aW.bits} {Q : Mem 64 → vars Ty.Interp [dst] → Prop}
    {bs : List UInt8}
    (hload : m.loadBytes (BitVec.zeroExtend 64 a) mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load aW mW dst ext) (a, ()) Q :=
  ⟨bs, Or.inl hload, h⟩

public theorem MemOp.Wp.load_ro {romem m : Mem 64} {aW : AluWidth} {mW : MemWidth} {dst : DataWidth}
    {ext : ExtMode} {a : BitVec aW.bits} {Q : Mem 64 → vars Ty.Interp [dst] → Prop}
    {bs : List UInt8}
    (hload : romem.loadBytes (BitVec.zeroExtend 64 a) mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load aW mW dst ext) (a, ()) Q :=
  ⟨bs, Or.inr hload, h⟩

public theorem MemOp.Wp.store {romem m : Mem 64} {aW : AluWidth} {mW : MemWidth} {src : DataWidth}
    {a : BitVec aW.bits} {x : BitVec src.bits} {Q : Mem 64 → vars Ty.Interp [] → Prop}
    (hok : (m.loadBytes (BitVec.zeroExtend 64 a) mW.bytes).isSome)
    (h : Q (m.storeBytes (BitVec.zeroExtend 64 a) (Nat.toBytes mW.bytes x.toNat)) ()) :
    MemOp.Wp romem m (.store aW mW src) (a, x, ()) Q :=
  ⟨hok, h⟩

public theorem MemOp.Wp.prefetch {romem m : Mem 64} {hint : UInt8} {aW : AluWidth}
    {a : BitVec aW.bits} {Q : Mem 64 → vars Ty.Interp [] → Prop}
    (h : Q m ()) : MemOp.Wp romem m (.prefetch hint aW) (a, ()) Q :=
  h

end LAsm.Ops
