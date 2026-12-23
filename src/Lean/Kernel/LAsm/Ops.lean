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
    (h : Q (a <<< (b.toNat % w.bits), ())) : Op.Wp .shl (a, b, ()) Q := h

public theorem Op.Wp.eq {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (.ofBool (a = b), ())) : Op.Wp (.eq (t := t)) (a, b, ()) Q := h

public theorem Op.Wp.ne {t : Ty} {a b : t.Interp} {Q : vars Ty.Interp [.bool] → Prop}
    (h : Q (.ofBool (a ≠ b), ())) : Op.Wp (.ne (t := t)) (a, b, ()) Q := h

public structure MemOp (as ts : List Ty) : Type where
  private mk ::
  private impl : LAsm.Impl.MemOp as ts

public def MemOp.load {w : AddrWidth} (mW : MemWidth) (dst : DataWidth) (ext : ExtMode := .zext) :
    MemOp [w] [dst] :=
  ⟨.load mW dst ext⟩

public def MemOp.store {w : AddrWidth} (mW : MemWidth) (src : DataWidth) :
    MemOp [w, src] [] :=
  ⟨.store mW src⟩

public def MemOp.prefetch {w : AddrWidth} (hint : UInt8) : MemOp [w] [] :=
  ⟨.prefetch hint⟩

public def MemOp.Wp {w : AddrWidth} (romem m : Mem w.bits) {as ts : List Ty}
    (op : MemOp as ts) (xs : vars Ty.Interp as)
    (Q : Mem w.bits → vars Ty.Interp ts → Prop) : Prop :=
  LAsm.MemCfg.Impl.MemOp.Wp ⟨romem⟩ ⟨m⟩ as op.impl xs (fun s' r => Q s'.mem r)

public theorem MemOp.Wp.load_mem {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {dst : DataWidth} {ext : ExtMode} {a : BitVec w.bits}
    {Q : Mem w.bits → vars Ty.Interp [dst] → Prop} {bs : List UInt8}
    (hload : m.loadBytes a mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load mW dst ext) (a, ()) Q :=
  ⟨a.isLt, bs, Or.inl (by rwa [BitVec.setWidth_eq]), h⟩

public theorem MemOp.Wp.load_ro {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {dst : DataWidth} {ext : ExtMode} {a : BitVec w.bits}
    {Q : Mem w.bits → vars Ty.Interp [dst] → Prop} {bs : List UInt8}
    (hload : romem.loadBytes a mW.bytes = some bs)
    (h : Q m (ext.extend dst.bits (BitVec.ofNat mW.bits (Nat.ofBytes bs)), ())) :
    MemOp.Wp romem m (.load mW dst ext) (a, ()) Q :=
  ⟨a.isLt, bs, Or.inr (by rwa [BitVec.setWidth_eq]), h⟩

public theorem MemOp.Wp.store {w : AddrWidth} {romem m : Mem w.bits} {mW : MemWidth}
    {src : DataWidth} {a : BitVec w.bits} {x : BitVec src.bits}
    {Q : Mem w.bits → vars Ty.Interp [] → Prop}
    (hok : (m.loadBytes a mW.bytes).isSome)
    (h : Q (m.storeBytes a (Nat.toBytes mW.bytes x.toNat)) ()) :
    MemOp.Wp romem m (.store mW src) (a, x, ()) Q :=
  ⟨a.isLt, by rwa [BitVec.setWidth_eq], by rwa [BitVec.setWidth_eq]⟩

public theorem MemOp.Wp.prefetch {w : AddrWidth} {romem m : Mem w.bits} {hint : UInt8}
    {a : BitVec w.bits} {Q : Mem w.bits → vars Ty.Interp [] → Prop}
    (h : Q m ()) : MemOp.Wp romem m (.prefetch hint) (a, ()) Q :=
  h

end LAsm.Ops
