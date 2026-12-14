/-!
Compiled code frees a reset token that ends up unused (`del`) directly as a constructor object, or
skips it if it is `box(0)` because the original object was shared. This exercises both cases,
including a constructor larger than mimalloc's small-object limit (1024 bytes), alongside frees of
exclusive objects of a known constructor (`lean_dec_ref_known`).
-/

-- 8 header + 2 * 8 object fields + 127 * 8 scalar bytes = 1040 bytes
structure Big where
  l : List Nat
  r : List Nat
  (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47 s48 s49 s50 s51 s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 s63 s64 s65 s66 s67 s68 s69 s70 s71 s72 s73 s74 s75 s76 s77 s78 s79 s80 s81 s82 s83 s84 s85 s86 s87 s88 s89 s90 s91 s92 s93 s94 s95 s96 s97 s98 s99 s100 s101 s102 s103 s104 s105 s106 s107 s108 s109 s110 s111 s112 s113 s114 s115 s116 s117 s118 s119 s120 s121 s122 s123 s124 s125 s126 : UInt64 := 7)

inductive T where
  | leaf
  | node (l : T) (v : Nat) (r : T)
  | big (b : Big)

@[noinline] def mkBig (n : Nat) : Big :=
  { l := List.range n, r := List.range (n + 1), s126 := n.toUInt64 }

@[noinline] def swapBig (b : Big) (flag : Bool) : Big :=
  let n := b.l.length
  if n % 2 == 0 && flag then { b with l := b.r, r := b.l } else mkBig (n + 1)

@[noinline] def mirror (t : T) (flag : Bool) : T :=
  match t with
  | .node l v r =>
    let l := mirror l flag
    if v % 2 == 0 then .node (mirror r flag) v l else l
  | t => t

@[noinline] def drain : T → List Nat
  | .leaf => []
  | .node l v r => drain l ++ v :: drain r
  | .big b => b.l ++ b.r ++ [b.s126.toNat]

def mkTree : Nat → Nat → T
  | 0, v => .big (mkBig (v % 5))
  | d + 1, v => .node (mkTree d (2 * v)) v (mkTree d (2 * v + 1))

def main : IO Unit := do
  let mut acc := 0
  for i in [0:200] do
    let t := mkTree 8 i
    let t := mirror t (i % 2 == 0)
    acc := acc + (drain t).foldl (· + ·) 0
    -- `shared` is still used below, so `mirror` sees it shared and its reset tokens are `box(0)`
    let shared := mkTree 6 i
    let m := mirror shared (i % 2 == 1)
    acc := acc + (drain m).length + (drain shared).length
    let b := swapBig (mkBig (i % 7)) (i % 3 == 0)
    acc := acc + b.l.length + b.r.length + b.s126.toNat + b.s0.toNat
  IO.println acc
