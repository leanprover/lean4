/-!
`decide +kernel` on `BitVec 8`: shifts, masks and a recursive bit reversal of a `BitVec 32` against a sum of `if`s over `Nat`.

From arm64-semantics/VerifiedLibraries/RustStd/Proofs/Fmt/FormatInner.lean, `format_placeholder_skip_v4_bv`,
which uses `decide +kernel`.
-/

set_option autoImplicit false

inductive W where
  | w8
  | w16
  | w32
  | w64

@[reducible] def W.bits : W → Nat
  | .w8 => 8
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

inductive UnOp where
  | neg
  | not
  | clz
  | ctz
  | popcnt
  | bswap
  | rbit

def bvClz {n : Nat} (v : BitVec n) : Nat :=
  let rec go : Nat → Nat
    | 0 => n
    | k + 1 => if v.getLsbD k then n - 1 - k else go k
  go n

def bvCtz {n : Nat} (v : BitVec n) : Nat :=
  let rec go (i : Nat) : Nat → Nat
    | 0 => n
    | fuel + 1 => if v.getLsbD i then i else go (i + 1) fuel
  go 0 n

def bvPopcnt {n : Nat} (v : BitVec n) : Nat :=
  (List.range n).foldl (fun acc i => if v.getLsbD i then acc + 1 else acc) 0

def bvRbit {n : Nat} (v : BitVec n) : BitVec n :=
  let rec go (i : Nat) (acc : BitVec n) : BitVec n :=
    match i with
    | 0 => acc
    | k + 1 =>
        let acc' := if v.getLsbD k then acc ||| (BitVec.ofNat n 1 <<< (n - 1 - k)) else acc
        go k acc'
  go n (BitVec.ofNat n 0)

def bvBswap (w : W) (v : BitVec w.bits) : BitVec w.bits :=
  match w with
  | .w8 => v
  | .w16 => (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8)
  | .w32 =>
      (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8) ++
      (v.extractLsb' 16 8) ++ (v.extractLsb' 24 8)
  | .w64 =>
      (v.extractLsb' 0 8) ++ (v.extractLsb' 8 8) ++
      (v.extractLsb' 16 8) ++ (v.extractLsb' 24 8) ++
      (v.extractLsb' 32 8) ++ (v.extractLsb' 40 8) ++
      (v.extractLsb' 48 8) ++ (v.extractLsb' 56 8)

def evalUnOp (op : UnOp) (w : W) (a : BitVec w.bits) : BitVec w.bits :=
  match op with
  | .neg => -a
  | .not => ~~~a
  | .clz => BitVec.ofNat w.bits (bvClz a)
  | .ctz => BitVec.ofNat w.bits (bvCtz a)
  | .popcnt => BitVec.ofNat w.bits (bvPopcnt a)
  | .bswap => bvBswap w a
  | .rbit => bvRbit a

def formatPlaceholderSkip (b : BitVec 8) : Nat :=
  (if b.getLsbD 0 then 4 else 0) +
  (if b.getLsbD 1 then 2 else 0) +
  (if b.getLsbD 2 then 2 else 0) +
  (if b.getLsbD 3 then 2 else 0)

theorem format_placeholder_skip_v4_bv : ∀ (b : BitVec 8),
    BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> ((1#32 : BitVec 32).toNat % 32)) &&& 2#32) +
      BitVec.zeroExtend 64 (((BitVec.zeroExtend 64 b).truncate 32 >>> ((2#32 : BitVec 32).toNat % 32)) &&& 2#32) +
      BitVec.zeroExtend 64 (evalUnOp .rbit .w32 ((BitVec.zeroExtend 64 b).truncate 32 &&& 3#32) >>>
        ((0x1d#32 : BitVec 32).toNat % 32)) =
      BitVec.ofNat 64 (formatPlaceholderSkip b) := by
  decide +kernel
