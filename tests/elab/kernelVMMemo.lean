module

meta import Lean
meta import all Lean.Kernel.VM.Memo

/-! Test memo table lookups, argument comparisons and collision handling. -/

namespace Lean.Kernel.VM.Core.MemoTests

-- Large buffers with distinct ends also need distinct slots.
run_cmd do
  let pad := String.ofList (List.replicate 128 'x')
  for key in [fun i => Value.str (pad ++ s!"k{i+100}"),
      fun i => Value.bytes (s!"k{i+100}" ++ pad).toByteArray,
      fun i => Value.array ((Array.replicate 32 (.nat 0)).set! 31 (.nat i))] do
    let mut slots := #[]
    for i in [:32] do
      let j := Memo.index 17 #[key i]
      unless slots.contains j do slots := slots.push j
    unless slots.size > Memo.historySize do throwError "ignored buffer contents"

-- Varying the length of one row must not reserve a slot per large sibling.
run_cmd do
  let row := Value.array (Array.replicate 32768 (.nat 0))
  let mut slots := #[]
  for i in [:256] do
    let x := Value.array #[.array (Array.replicate i (.nat 0)),row]
    let j := Memo.index 17 #[x]
    unless slots.contains j do slots := slots.push j
  if slots.size > 4 then throwError "used {slots.size} slots for a nested 256 KiB array"

-- The middle of a large buffer can differ even when the samples agree.
run_cmd do
  let pad := String.ofList (List.replicate 64 'x')
  let a := pad ++ "a" ++ pad
  let b := pad ++ "b" ++ pad
  let row (n : Nat) := Value.array ((Array.replicate 17 (.nat 0)).set! 8 (.nat n))
  for (x,y) in [(Value.str a,.str b),(.bytes a.toByteArray,.bytes b.toByteArray),(row 1,row 2)] do
    let i := Memo.index 17 #[x]
    unless i == Memo.index 17 #[y] do throwError "expected a sample collision"
    let m := Memo.insert {} i 17 #[x] (.nat 7)
    if (Memo.get? m i 17 #[y]).isSome then throwError "reused a different buffer"

-- A sequence of short keys of equal length must not displace every earlier call.
run_cmd do
  let keys := (List.range 16).map fun i => #[Value.str s!"k_{100+i}"]
  let m := keys.foldl (fun m k => Memo.insert m (Memo.index 17 k) 17 k (.nat 1)) {}
  let hits := keys.countP fun k => (Memo.get? m (Memo.index 17 k) 17 k).isSome
  unless hits > Memo.historySize do throwError "all short keys competed for one slot"

-- The third character distinguishes all the keys in a table with a
-- two-character prefix.
run_cmd do
  let cons := fun n xs => Value.ctor ``List.cons 1 #[.nat n,xs]
  let mut seen := #[]
  for i in [:26] do
    let list := cons 102 (cons 110 (cons (97+i) (.ctor ``List.nil 0 #[])))
    let j := Memo.index 3 #[list]
    unless seen.contains j do seen := seen.push j
  unless seen.size > Memo.historySize do throwError "ignored the first differing character"

-- A hit requires equality of the whole frame.
run_cmd do
  for (x,y,z) in [
      (Value.str "ab", .str ("a" ++ "b"), .str "ac"),
      (.bytes "ab".toByteArray, .bytes ("a" ++ "b").toByteArray, .bytes "ac".toByteArray),
      (.array #[.nat 1], .array #[.nat 1], .array #[.nat 2]),
      (.stuck `a, .stuck `a, .stuck `b)] do
    let frame := fun (n : Nat) (v : Value) => #[Value.nat n,v,.nat n]
    let xs := frame 0 x
    let i := Memo.index 17 xs
    let m := Memo.insert {} i 17 xs (.nat 7)
    unless Memo.get? m i 17 (frame 0 y) matches some (.nat 7) do throwError "missed equal payload"
    for other in [frame 0 z, frame 1 x] do
      if (Memo.get? m i 17 other).isSome then throwError "reused a different frame"
    for wrap in [fun v => Value.fn 1 (.var 0) #[v], fun v => Value.type none #[v],
        fun v => Value.pap 1 #[v]] do
      let args := #[wrap x]
      let i := Memo.index 17 args
      unless (Memo.key 17 args).bytes == Memo.bufferBytes x do
        throwError "incorrect size for a captured buffer"
      let m := Memo.insert {} i 17 args (.nat 9)
      unless Memo.get? m i 17 #[wrap y] matches some (.nat 9) do throwError "missed deep frame"
      if (Memo.get? m i 17 #[wrap z]).isSome then throwError "ignored a different buffer"

-- Distinguish scalar arguments without retaining one large snapshot
-- per index. A frame holding 256 KiB may use at most four primary slots.
run_cmd do
  let slots (v : Value) := Id.run do
    let mut seen := #[]
    for i in [:128] do
      let j := Memo.index 19 #[v,.nat i]
      if !seen.contains j then seen := seen.push j
    return seen.size
  for v in [Value.str "", .bytes default, .array #[], .array #[.nat 1]] do
    unless slots v > 16 do throwError "lost scalar indices on a small buffer"
  let n := slots (.array (Array.replicate 32768 (.nat 0)))
  unless 1 < n && n ≤ 4 do throwError "used {n} slots for a large array"

-- The large result slot holds calls of different declarations.
run_cmd do
  let args := #[Value.nat 1]
  let text := String.ofList (List.replicate 16384 'x')
  let m := Memo.insert {} 0 3 args (.str text)
  let m := Memo.insert m 0 4 args (.bytes text.toByteArray)
  unless Memo.get? m 0 3 args matches some (.str _) do throwError "lost a large string"
  unless Memo.get? m 0 4 args matches some (.bytes _) do throwError "lost a large byte array"
  if (Memo.get? m 0 5 args).isSome || (Memo.get? m 0 3 #[.nat 0]).isSome then
    throwError "wrong large result"

-- Force collisions at the same slot to check eviction independently of hashing.
run_cmd do
  for (x,y) in [
      (Value.array (Array.replicate 512 (.nat 1)), .array (Array.replicate 512 (.nat 2))),
      (.str (String.ofList (List.replicate 512 'x')), .str (String.ofList (List.replicate 512 'y'))),
      (.bytes (ByteArray.mk (Array.replicate 512 0)), .bytes (ByteArray.mk (Array.replicate 512 1)))] do
    let a := #[x,Value.nat 0]
    let b := #[x,Value.nat 1]
    let c := #[y,Value.nat 1]
    let i := Memo.index 9 a
    let m := Memo.insert {} i 9 a (.nat 2)
    unless Memo.get? m i 9 a matches some (.nat 2) do throwError "missed shared payload"
    let m := Memo.insert m i 9 b (.nat 3)
    unless Memo.get? m i 9 b matches some (.nat 3) do throwError "retired on a different index"
    if (Memo.get? m i 9 c).isSome then throwError "confused similar buffers"
    let fresh := Memo.insert (Memo.touch m i) i 9 c (.nat 4)
    unless Memo.get? fresh i 9 c matches some (.nat 4) do throwError "retired a reused key"
    let m := Memo.insert m i 9 c (.nat 4)
    for (arg,v) in [(b,3),(c,4)] do
      let some (.nat w) := Memo.get? m i 9 arg | throwError "lost a recent buffer"
      unless w == v do throwError "wrong result for a recent buffer"
    if (Memo.get? m i 10 b).isSome then throwError "ignored the declaration on a buffer hit"
    let m := (List.range Memo.historySize).foldl (fun m j => Memo.insert m i 9 #[x,.nat (j+2)] (.nat j)) m
    if (Memo.get? m i 9 b).isSome then throwError "retained an old buffer"

run_cmd do
  let mut x := Value.nat 0
  let mut y := Value.nat 0
  let mut z := Value.nat 1
  for _ in [:24] do
    x := .array #[x,x]
    z := .array #[y,z]
    y := .array #[y,y]
  let payload := Array.replicate 1024 (Value.nat 7)
  let start ← IO.getNumHeartbeats
  for i in [:128] do
    unless Memo.same #[.array payload,.nat i] #[.array payload,.nat i] do
      throwError "missed a shared array"
  unless Memo.same #[x] #[y] && !Memo.same #[x] #[z] do
    throwError "incorrect equality on array DAGs"
  if (← IO.getNumHeartbeats) - start > 10000 then throwError "expanded a shared array"

-- Two functions use the same arguments and the same primary slot.
-- Splitting a bucket must preserve calls made before the first split.
run_cmd do
  let mut m : Memo.Table := {}
  for i in [:1024] do
    m := Memo.insert m 0 (i % 2) #[.nat (i / 2)] (.nat i)
  for i in [:1024] do
    let some (.nat n) := Memo.get? m 0 (i % 2) #[.nat (i / 2)]
      | throwError "lost call {i} after a collision"
    unless n == i do throwError "mixed calls to different functions"

-- An unrelated call may collide with a traversal over a fixed input.
-- Later calls must still be able to use the slot for the traversal.
run_cmd do
  let fixed := Value.array (Array.replicate 131072 (.nat 0))
  let xs (i : Nat) := #[fixed, Value.nat i]
  let mut m : Memo.Table := {}
  for i in [:16] do
    m := Memo.insert m 0 7 (xs i) (.nat i)
  m := Memo.insert m 0 8 #[.nat 0] (.nat 0)
  for i in [16:528] do
    m := Memo.insert m 0 7 (xs i) (.nat i)
  for i in [32:528] do
    unless Memo.get? m 0 7 (xs i) matches some (.nat _) do
      throwError "could not resume sharing a fixed input at {i}"
  unless m.allocated == m.slots.foldl (fun n e => n + e.rows.size) 0 do
    throwError "incorrect row count"

-- If one of two shared buffers shrinks, old rows must release it even
-- though the second buffer still matches.
run_cmd do
  let big := Value.array (Array.replicate 2048 (.nat 1))
  let fixed := Value.array (Array.replicate 2048 (.nat 0))
  let mut m : Memo.Table := {}
  for i in [:16] do
    m := Memo.insert m 0 7 #[big, fixed, .nat i] (.nat i)
  unless m.allocated > 0 do throwError "expected rows for two fixed buffers"
  m := Memo.insert m 0 7 #[.array #[], fixed, .nat 16] (.nat 16)
  unless m.allocated == 0 do throwError "retained a buffer after it shrank"

-- A full table should admit new calls by dropping older ones.
run_cmd do
  for limit in [0, 1, 3, 4, 8] do
    let mut rows := #[]
    for i in [:256] do
      let h := i.toUInt64 <<< Memo.indexBits.toUInt64
      rows := Memo.updateRows rows limit ⟨7, #[.nat i], .nat i, 512, h⟩
      if rows.size > limit then throwError "exceeded row limit {limit}"
      if limit == 0 then continue
      let some bucket := rows[Memo.rowIndex rows.size h]? | throwError "missing row"
      unless bucket.head?.any (·.hash == h) && bucket.length ≤ Memo.rowBytes / 512 do
        throwError "failed to replace an older call at {i}"

-- Each matrix reuses one row. The two rows were built independently.
run_cmd do
  for n in [128, 256] do
    let row := (Array.range n).map Value.nat
    let copy := ((List.range n).map Value.nat).toArray
    let xs := Array.replicate n (Value.array row)
    let ys := Array.replicate n (Value.array copy)
    let zs := ys.set! (n-1) (.array (copy.set! (n-1) (.nat n)))
    let start ← IO.getNumHeartbeats
    for wrap in [Value.array, fun a => Value.chunk a 0 (.ctor ``List.nil 0 #[])] do
      unless Memo.sameValue (wrap xs) (wrap ys) && !Memo.sameValue (wrap xs) (wrap zs) do
        throwError "incorrect equality on repeated rows"
    let cost := (← IO.getNumHeartbeats) - start
    if cost > 20000 then throwError "rescanned repeated rows of width {n}: {cost} heartbeats"

-- Repeated binary nodes form a DAG. Only list constructors may use the
-- linear spine traversal that gives every head a fresh comparison budget.
run_cmd do
  let mut x := Value.nat 0
  let mut y := Value.nat 0
  let mut z := Value.nat 1
  for _ in [:64] do
    x := .ctor `Pair 0 #[x,x]
    z := .ctor `Pair 0 #[y,z]
    y := .ctor `Pair 0 #[y,y]
  let start ← IO.getNumHeartbeats
  unless Memo.sameValue x y && !Memo.sameValue x z do throwError "incorrect binary DAG equality"
  let work := (← IO.getNumHeartbeats) - start
  if work > 40000 then throwError "expanded a shared binary tree ({work})"

-- Comparing compact lists of scalars should not copy their elements.
run_cmd do
  let left := (Array.range 256).map Value.nat
  let right := ((List.range 256).map Value.nat).toArray
  let arg (a : Array Value) := Value.chunk a 0 (.ctor ``List.nil 0 #[])
  let start ← IO.getNumHeartbeats
  for i in [:64] do
    unless Memo.same #[arg left, .nat i] #[arg right, .nat i] do
      throwError "missed an equal compact list"
  let cost := (← IO.getNumHeartbeats) - start
  if cost > 10000 then throwError "rebuilt the list during comparison"

-- Each level adds one case split. Traversing the two trees without
-- recognizing shared alternatives would require 2^28 comparisons.
run_cmd do
  let mut x := Code.var 0
  let mut y := Code.var 0
  let mut z := Code.var 1
  let split (a b : Code) := Code.cases ``Bool (.var 1) #[``Bool.false, ``Bool.true] #[a, b]
  for _ in [:28] do
    x := split x x
    z := split y z
    y := split y y
  let key (body : Code) := #[Value.fn 2 body #[]]
  unless Memo.same (key x) (key y) do
    throwError "expected equal closure bodies"
  if Memo.same (key x) (key z) then
    throwError "missed a different variable in the last alternative"

-- Memoized records can contain freshly allocated functions that all
-- share one decision tree. A hit should compare only the new captures.
run_cmd do
  let mut code := Code.var 0
  for i in [:64] do
    code := .cases ``Bool (.var i) #[``Bool.false, ``Bool.true] #[code,code]
  let key (i : Nat) (body : Code) (arity : Nat) :=
    let env := Array.replicate 8 Value.erased
    let child := Value.fn arity body (env.push (.nat i))
    Value.ctor ``Prod.mk 0 #[.nat 7,.fn 1 body (env.push child)]
  let rows := (Array.range 128).map fun i => key i code 1
  let start ← IO.getNumHeartbeats
  for i in [:rows.size] do
    unless Memo.sameValue rows[i]! (key i code 1) do throwError "expected equal closure field"
  if (← IO.getNumHeartbeats) - start > 10000 then
    throwError "rescanned code within a constructor key"
  for changed in [key 0 code 2, key 1 code 1, key 0 (.var 0) 1] do
    if Memo.sameValue rows[0]! changed then throwError "ignored a change to a closure field"

run_cmd do
  let boxed := fun v => Value.ctor ``OfNat.mk 0 #[v]
  let mut buckets := Array.replicate 8 false
  for i in [:64] do
    let j := Memo.index 7 #[boxed (.nat i)]
    buckets := buckets.set! (j % 8) true
  unless buckets.all id do throwError "boxed keys cluster in the low bits"
  for n in [0, 1, 2^32, 2^64-1, 2^100] do
    for args in [#[Value.nat n], #[.nat n, .nat (n+1)]] do
      let i := Memo.index 7 args
      let table := Memo.insert {} i 7 args (.nat n)
      let some (.nat m) := Memo.get? table i 7 args | throwError "lost a scalar call"
      unless n == m do throwError "wrong scalar result"
  for x in ([-(2^80),-1,0,1,2^80] : List Int) do
    let table := Memo.insert {} 0 3 #[boxed (.int x)] (.nat 7)
    let query := fun v => Memo.get? table 0 3 #[boxed v]
    unless query (.int (x+1-1)) matches some (.nat 7) do throwError "missed a boxed integer"
    for other in [Value.int (x+1),.int (-x-1),.nat x.natAbs] do
      unless (query other).isNone do throwError "confused integer payloads"

run_cmd do
  let closure := fun (n : Nat) (code : Code) (x : Value) => Value.fn n code #[x]
  let f := closure 1 (.var 0) (.nat 2)
  let i := Memo.index 3 #[f]
  let table := Memo.insert {} i 3 #[f] (.nat 7)
  let query := fun x => Memo.get? table i 3 #[x]
  unless query (closure 1 (.var 0) (.nat 2)) matches some (.nat 7) do
    throwError "missed a matching closure"
  for x in [closure 2 (.var 0) (.nat 2), closure 1 (.var 1) (.nat 2), closure 1 (.var 0) (.nat 3)] do
    unless (query x).isNone do throwError "different closures shared a result"
  let fn := fun i => Value.fn 1 (.lam 1 (.call i #[.var 0]) true) #[]
  let key := fun i => Memo.index 3 #[fn i]
  unless (List.range 8).any (fun i => key i != key 0) do
    throwError "all closed methods share one memo entry"
  let captured := Value.fn 1 (.lam 1 (.call 0 #[.var 0])) #[]
  if Memo.same #[captured] #[fn 0] then
    throwError "ignored a nested closure's environment mode"
  -- The changing variable can precede many equal captures.
  let early := fun i => Value.fn 1 (.var 0) (#[.nat i] ++ Array.replicate 28 (.nat 0))
  let mut seen := #[]
  for i in [:32] do
    let j := Memo.index 3 #[early i]
    unless seen.contains j do seen := seen.push j
  unless seen.size > Memo.historySize do throwError "ignored earlier captures"
  -- A frame larger than the sampling budget still requires exact equality.
  let saved := fun n => Value.fn 1 (.var 0) (#[.nat n] ++ Array.replicate 512 .erased)
  let i := Memo.index 3 #[saved 1]
  let j := Memo.index 3 #[saved 2]
  unless i == j do throwError "expected a collision on a large frame"
  let table := Memo.insert {} i 3 #[saved 1] (.nat 7)
  if (Memo.get? table j 3 #[saved 2]).isSome then
    throwError "reused a result with a different captured input"
  let deep := (List.range 128).foldl (fun x _ => closure 1 (.var 0) x) f
  unless Memo.same #[deep] #[deep] do throwError "missed a deep closure"
  let deeper := closure 1 (.var 0) deep
  unless Memo.index 3 #[deep] == Memo.index 3 #[deeper] do throwError "unbounded capture traversal"
  let capture (n : Nat) := Value.fn 1 (.var 0) (Array.replicate n .erased)
  unless (Memo.key 3 #[capture 191, capture 191]).left == 0 do
    throwError "expected 384 slots including the two functions"
  unless (Memo.key 3 #[capture 191, capture 192]).left == 191 do
    throwError "the hash budget must include earlier siblings"

-- Vary one field at a time in a record. In particular, keep the low
-- word of a wide integer fixed and vary its high word.
run_cmd do
  for field in [:3] do
    for value in [fun i => Value.nat (i <<< 64), fun i => Value.int (-Int.ofNat i),
        fun i => Value.array #[.nat i], fun i => Value.array #[.ctor `Cell 0 #[.nat i]]] do
      let mut seen := #[]
      for i in [:32] do
        let args := #[Value.ctor `Row 0 ((Array.replicate 3 (.nat 0)).set! field (value i))]
        let j := Memo.index 3 args
        unless seen.contains j do seen := seen.push j
      unless seen.size > Memo.historySize do throwError "ignored field {field}"

run_cmd do
  let mut tree := Value.nat 7
  for _ in [:24] do tree := .ctor `Node 1 #[tree, tree]
  let start ← IO.getNumHeartbeats
  for i in [:64] do
    unless Memo.index i #[tree] < Memo.capacity do throwError "invalid index"
  if (← IO.getNumHeartbeats) - start > 10000 then throwError "expanded shared fields"

run_cmd do
  let mut seen := Array.replicate Memo.capacity false
  for i in [:1024] do
    let args := (Array.range 5).map (fun j => Value.nat ((i >>> (2*j)) % 4))
    let index := Memo.index 7 args
    unless seen[index]? == some false do throwError "invalid or overlapping index {index}"
    seen := seen.set! index true
  for args in [#[Value.nat 0, .nat 8, .nat 4096], #[.nat 3, .nat 0, .nat 1, .nat (2^100), .nat 0],
      #[.nat 1, .erased, .nat 2], Array.replicate 7 (.nat 0)] do
    let i := Memo.index 7 args
    unless i < Memo.capacity && i == Memo.indexKey 7 (Memo.key 7 args) do
      throwError "lost sparse key"
    let table := Memo.insert {} i 7 args (.nat 42)
    unless Memo.get? table i 7 args matches some (.nat 42) do
      throwError "failed sparse lookup"

run_cmd do
  let row := fun n => Value.ctor ``Prod.mk 0 #[.nat n,.bool true]
  let cons := fun x xs => Value.ctor ``List.cons 1 #[x,xs]
  let nil := Value.ctor ``List.nil 0 #[]
  for size in [20,80] do
    let list := fun n => #[((List.range size).foldl (fun xs i => cons (row i) xs) (cons (row n) nil))]
    let i := Memo.index 3 (list 1)
    let j := Memo.index 3 (list 2)
    unless i == j do throwError "expected equal list prefix samples"
    let m := Memo.insert {} i 3 (list 1) (.nat 7)
    unless Memo.get? m i 3 (list 1) matches some (.nat 7) do throwError "lost a list hit"
    unless (Memo.get? m j 3 (list 2)).isNone do throwError "different list tails shared a result"

run_cmd do
  let cons := fun xs => Value.ctor ``List.cons 1 #[.nat 7,xs]
  let nil := Value.ctor ``List.nil 0 #[]
  let xs := (List.range 2048).foldl (fun xs _ => cons xs) nil
  for wrap in [id, fun xs => Value.ctor ``Prod.mk 0 #[.nat 1,xs],
      fun xs => Value.fn 1 (.var 0) #[xs]] do
    let a := #[wrap xs]
    let b := #[wrap (cons (cons xs))]
    let i := Memo.index 3 a
    unless Memo.index 3 b == i do throwError "expected a prefix collision"
    let m := Memo.insert {} i 3 a (.nat 7)
    unless Memo.get? m i 3 a matches some (.nat 7) do throwError "lost a large key"
    if (Memo.get? m i 3 b).isSome then throwError "confused overlapping suffixes"
    let mut m := m
    let mut ys := xs
    for _ in [:6] do
      ys := cons ys
      let k := #[wrap ys]
      if (Memo.get? m i 3 k).isSome then throwError "reused a shorter list"
      m := Memo.insert m i 3 k (.nat 8)
    if (Memo.get? m i 3 a).isSome then throwError "reused a retired slot"
    let fresh := #[Value.nat 19]
    m := Memo.insert m i 5 fresh (.nat 45)
    unless Memo.get? m i 5 fresh matches some (.nat 45) do
      throwError "a large suffix collision disabled an unrelated function"
    if (Memo.get? m i 3 fresh).isSome || (Memo.get? m i 5 #[.nat 18]).isSome then
      throwError "redirected lookup bypassed a key check"
    m := Memo.insert m i 3 b (.nat 8)
    if (Memo.get? m i 3 b).isSome then throwError "revived a retired suffix"
  let m := Memo.insert {} 0 3 #[cons nil] (.nat 7)
  let m := Memo.insert m 0 3 #[cons (cons nil)] (.nat 8)
  unless Memo.get? m 0 3 #[cons (cons nil)] matches some (.nat 8) do
    throwError "small colliding keys should still be replaceable"

-- An unchanged large argument should not retire a slot. Force collisions
-- independently of the hash distribution.
run_cmd do
  let shared := (List.range 300).foldl (fun xs i => Value.ctor ``List.cons 1 #[.nat i,xs])
    (.ctor ``List.nil 0 #[])
  let args (n : Nat) := #[shared,Value.ctor `Row 0 #[.int n]]
  let m := (List.range Memo.historySize).foldl (fun m i => Memo.insert m 0 7 (args i) (.nat i)) {}
  for i in [:Memo.historySize] do
    let some (.nat v) := Memo.get? m 0 7 (args i) | throwError "lost a colliding record"
    unless v == i do throwError "wrong result for a colliding record"

-- Keep calls that share a large input. A change outside the hash sample
-- must invalidate the rows even if the remaining arguments match.
run_cmd do
  let data := Array.replicate 4096 (Value.nat 7)
  let frame (data : Array Value) (n : Nat) := #[Value.ctor `Table 0 #[.array data], .nat n]
  let mut m : Memo.Table := {}
  for i in [:Memo.historySize - 1] do
    m := Memo.insert m 0 7 (frame data i) (.nat i)
  unless m.slots[0]?.any (·.rows.isEmpty) do throwError "expanded a slot before saturation"
  let mut scan := m
  for i in [Memo.historySize-1:32] do
    scan := Memo.insert scan 0 7 (frame (data.set! 2000 (.nat (i+1))) i) (.nat i)
    unless scan.slots[0]?.any (·.rows.isEmpty) do throwError "retained a changing array"
  let last := Memo.historySize - 1
  m := Memo.insert m 0 7 (frame data last) (.nat last)
  unless m.slots[0]?.any (!·.rows.isEmpty) do throwError "missed a fixed input"
  for i in [Memo.historySize:32] do
    m := Memo.insert m 0 7 (frame data i) (.nat i)
  let n := Memo.historySize
  let some (.nat v) := Memo.get? m 0 7 (frame data n) | throwError "lost an earlier row"
  unless v == n do throwError "wrong row"
  let other := frame (data.set! 2000 (.nat 8)) n
  if (Memo.get? m 0 7 other).isSome then throwError "reused a different array"
  m := Memo.insert m 0 7 other (.nat 42)
  unless m.slots[0]?.any (·.rows.isEmpty) do throwError "retained an old array"
  if (Memo.get? m 0 7 (frame data n)).isSome then throwError "returned a stale row"

-- Keys with the same sample can alternate before either result
-- is reused. Keep the recent results even if they share one slot.
run_cmd do
  let pad := String.ofList (List.replicate 2048 'x')
  let key (i : Nat) := #[Value.str (pad ++ toString i ++ pad)]
  let mut m : Memo.Table := {}
  for i in [:Memo.largeCapacity] do
    let args := key i
    let value := Value.array (Array.replicate 16385 (.nat i))
    m := Memo.insert m (Memo.index 7 args) 7 args value
  for i in [:Memo.largeCapacity] do
    let args := key i
    let some (.array xs) := Memo.get? m (Memo.index 7 args) 7 args
      | throwError "evicted recent result {i}"
    let some (Value.nat n) := xs[0]? | throwError "missing field"
    unless n == i do throwError "incorrect cached result"

-- Vary one unsampled cell. A second hash must not spread snapshots
-- over all 4096 slots.
run_cmd do
  let row := Array.replicate 4090 (Value.nat 0)
  let mut m : Memo.Table := {}
  for i in [:96] do
    let k := #[Value.array (row.set! 2000 (.nat i))]
    m := Memo.insert m (Memo.index 17 k) 17 k (.nat i)
  let used := m.slots.countP (!·.args.isEmpty)
  if used > 32 then throwError "spread large snapshots over {used} slots"

-- Charge each snapshot even when the result also contains a large buffer.
run_cmd do
  let row := Array.replicate 32768 (Value.nat 0)
  let value := Value.array (Array.replicate 2048 (.nat 1))
  let mut m : Memo.Table := {}
  for i in [:32] do
    let args := #[Value.array (row.set! 0 (.nat i)), .nat i]
    m := Memo.insert m (Memo.index 17 args) 17 args value
  let some e := m.slots[Memo.capacity]? | throwError "expected large results"
  unless e.recent.length + 1 == Memo.largeCapacity do
    throwError "retained {e.recent.length + 1} snapshots with large results"

-- A changing buffer need not prevent sharing a fixed input. Only the
-- middle element of the changing buffer differs between calls.
run_cmd do
  let fixed := Value.array (Array.replicate 131072 (.nat 0))
  let row := Array.replicate 16 (Value.nat 0)
  let args (i : Nat) := #[fixed, Value.array (row.set! 8 (.nat i))]
  let mut m : Memo.Table := {}
  for i in [:96] do
    let xs := args i
    m := Memo.insert m (Memo.index 17 xs) 17 xs (.nat i)
  let some e := m.slots[Memo.capacity]? | throwError "expected calls in the shared history"
  unless e.recent.all (·.bytes == 16 * 8) do throwError "incorrect charge for changing buffers"
  for i in [:96] do
    let xs := args i
    let some (.nat n) := Memo.get? m (Memo.index 17 xs) 17 xs | throwError "lost call {i}"
    unless n == i do throwError "wrong result for call {i}"

-- A different sampled field can rule out a hit before comparison
-- of the rest of the buffer, including when updating the history.
run_cmd do
  let row := (Array.range 16384).map fun i => Value.array #[.nat i]
  let old := { Memo.emptyEntry with args := #[.array row] }
  let xs := #[Value.array (row.set! 0 (.array #[.nat 1]))]
  let k := Memo.key 0 xs
  let start ← IO.getNumHeartbeats
  let (_, bytes) := old.historyArgs 0 xs k
  unless bytes == (Memo.key 0 old.args).bytes do throwError "ignored a changed buffer"
  if (← IO.getNumHeartbeats) - start > 5000 then throwError "scanned a distinct buffer"

-- A preceding argument can use the remaining budget for sampling fields.
-- The new call must account for a table before it can share the charge.
run_cmd do
  let table := Value.ctor `Table 0 #[.array (Array.replicate 131072 (.nat 0))]
  let wide := Value.ctor `Row 0 ((Array.replicate 381 (.nat 0)).set! 0 (.array #[.nat 0]))
  let old := { Memo.emptyEntry with args := #[.nat 0, table] }
  let xs := #[wide, table]
  let k := Memo.key 0 xs
  unless k.bytes == 8 do throwError "expected the table to be outside the sample"
  unless (old.historyArgs 0 xs k).2 == 2^20 do throwError "lost the previous table charge"

-- A different sampled field can rule out a hit before comparison
-- reaches the differing leaf of a shared tree.
run_cmd do
  let payload (k : Nat) :=
    (List.range 1024).foldl (fun x i => Value.ctor `Node 0 #[.nat i, x, x]) (.nat k)
  let row := fun a k => #[Value.ctor `Idx 0 #[.nat k], a]
  let a := payload 0
  let b := payload 1
  let mut m : Memo.Table := {}
  for i in [:3] do
    m := Memo.insert m 0 7 (row a i) (.nat i)
  let start ← IO.getNumHeartbeats
  for i in [8:16] do
    if (Memo.get? m 0 7 (row b i)).isSome then throwError "wrong result"
  let work := (← IO.getNumHeartbeats) - start
  if work > 5000 then throwError "compared keys with distinct sampled hashes ({work})"
  unless Memo.get? m 0 7 (row a 2) matches some (.nat 2) do throwError "lost a colliding key"

end Lean.Kernel.VM.Core.MemoTests
