module

public import LAsm.Types
public import LAsm.Mem

namespace LAsm.MemCfg

open LAsm

public structure Body.State : Type where
  private mk ::
  private mem_ : Mem 64

public def Body.State.mem (s : Body.State) : Mem 64 := s.mem_

public def Body.State.withMem (_s : Body.State) (m : Mem 64) : Body.State := ⟨m⟩

public structure Post (rs : List Ty) : Type where
  private mk ::
  private onRet_ : Body.State → vars Ty.Interp rs → Prop

public def Post.apply {rs : List Ty} (Q : Post rs) (s : Body.State) (r : vars Ty.Interp rs) : Prop :=
  Q.onRet_ s r

public instance Post.instCoeFun {rs : List Ty} :
    CoeFun (Post rs) (fun _ => Body.State → vars Ty.Interp rs → Prop) where
  coe := Post.apply

public def Post.ret {rs : List Ty} (f : Body.State → vars Ty.Interp rs → Prop) : Post rs := ⟨f⟩

public def Post.withRet {rs bs : List Ty} (_Q : Post rs) (f : Body.State → vars Ty.Interp bs → Prop) :
    Post bs := ⟨f⟩

public def Post.reclaimSlab {rs : List Ty} (Q : Post rs) (p : BitVec 64) (sz : Nat) : Post rs :=
  ⟨fun s r => ∃ (m' : Mem 64) (bs : List UInt8), bs.length = sz ∧ (Eq m' ⋆ Eq (bs.At p)) s.mem ∧ Q.onRet_ (s.withMem m') r⟩

public abbrev Pre (ts : List Ty) : Type := Body.State → vars Ty.Interp ts → Prop

public structure FnHandle (as rs : List Ty) : Type where
  private mk ::
  private impl : Mem 64 → Body.State → vars Ty.Interp as → Post rs → Prop

public abbrev Var.sem : Var :=
  { val := Ty.Interp, label := Pre, fn := FnHandle }

end LAsm.MemCfg
