module

import all Lean.Server.Ilean
import all Lean.Data.Lsp.Internal
import all Init.Data.Stream
import Std.Data.TreeMap.Lemmas
import Std.Data.HashMap.Lemmas
import Init.Data.Slice.Array.Lemmas
import Std.Tactic.BVDecide

/-!
Verifies that the decoder of the binary `.ilean` format (`Lean.Server.Ilean`) inverts the encoder.

* `decodeHeader_encode`: `decodeHeader (encode i)` returns the header with the format version, the
  hash and the size of the body, for every `i`. The stat scan of the language server reads only
  this header.
* `decode_encode`: if `Fits i`, then `decode (encode i)` returns the same header and an `Ilean` with
  the module name and the imports of `i`, and with the entries of `i.references` and `i.decls` in
  the same order. The theorem compares `toList` of the tree maps, because the decoder builds new
  tree maps by inserting the entries in key order, so the tree shapes can differ.

`Fits i` holds if every value that the encoder writes as a 32-bit word fits into it:
* `i.module.toString.toName = i.module`, because the module name is stored as a string;
* there are fewer than `2 ^ 32` distinct strings (module names, the strings of the `RefIdent`s,
  parent declarations and declaration names), so the string count fits and no string index is
  `0xFFFFFFFF`, the index that means "no parent declaration";
* the UTF-8 size of each of these strings is below `2 ^ 32`;
* the number of imports, of idents and of references (definitions and usages) is below `2 ^ 32`;
* all positions in the ranges of references and declarations are below `2 ^ 32` (`clampU32`
  changes larger values).

The number of declarations needs no assumption: the declaration names are distinct strings.

The proof restates the encoder and the decoder with named loop bodies (`encodeBody_eq`, `go_eq`,
both `rfl`). `encodeBody_spec` describes the body as the string table followed by a list of 32-bit
words, and the decoder lemmas read these bytes back.
-/

namespace IleanSpec
open Lean Lean.Server Lean.Server.Ilean Lean.Lsp

/-! ## The encoder and the decoder with named loop bodies -/

def impFlags (i : ImportInfo) : UInt32 :=
  (if i.isPrivate then 1 else 0) ||| (if i.isAll then 2 else 0) ||| (if i.isMeta then 4 else 0)

def impBody (i : ImportInfo) (s : Encoder × ByteArray) : Id (ForInStep (Encoder × ByteArray)) :=
  pure (.yield
    ((s.1.intern i.module).encoder, pushU32 (pushU32 s.2 (s.1.intern i.module).index) (impFlags i)))

def locBody (identCount : UInt32) (x : RefInfo.Location × Bool) (s : Encoder × ByteArray × UInt32)
    : Id (ForInStep (Encoder × ByteArray × UInt32)) := do
  let mut enc := s.1
  let mut refs := s.2.1
  let mut refCount := s.2.2
  let (loc, isDef) := x
  let mut parent := noString
  if let some p := loc.parentDecl? then
    let { index := pIdx, encoder := enc' } := enc.intern p
    enc := enc'
    parent := pIdx
  refs := pushU32 (pushU32 refs identCount) (if isDef then 1 else 0)
  refs := pushU32 (pushRange refs loc.range) parent
  refCount := refCount + 1
  return .yield (enc, refs, refCount)

/-- The locations of a reference with their definition flags, in the order of the encoder. -/
def locsOf (info : RefInfo) : Array (RefInfo.Location × Bool) :=
  match info.definition? with
  | some d => #[(d, true)] ++ info.usages.map (·, false)
  | none => info.usages.map (·, false)

def refBody (x : RefIdent × RefInfo) (s : Encoder × ByteArray × UInt32 × ByteArray × UInt32)
    : Id (ForInStep (Encoder × ByteArray × UInt32 × ByteArray × UInt32)) :=
  match x with
  | (ident, info) =>
    let (kind, m, n) :=
      match ident with
      | .const m n => ((0 : UInt32), m, n)
      | .fvar m n => (1, m, n)
    match s.1.intern m with
    | { index := mIdx, encoder := enc' } =>
      match enc'.intern n with
      | { index := nIdx, encoder := enc' } => do
        let idents := pushU32 (pushU32 (pushU32 s.2.1 kind) mIdx) nIdx
        let r ← forIn (locsOf info) (enc', s.2.2.2.1, s.2.2.2.2) (locBody s.2.2.1)
        return .yield (r.1, idents, s.2.2.1 + 1, r.2.1, r.2.2)

def declBody (x : String × DeclInfo) (s : Encoder × ByteArray × UInt32)
    : Id (ForInStep (Encoder × ByteArray × UInt32)) :=
  pure (.yield (
    (s.1.intern x.1).encoder,
    pushRange (pushRange (pushU32 s.2.1 (s.1.intern x.1).index) x.2.range) x.2.selectionRange,
    s.2.2 + 1
  ))

def tableBody (s : String) (out : ByteArray) : Id (ForInStep ByteArray) :=
  pure (.yield (pushU32 out s.toUTF8.size.toUInt32 ++ s.toUTF8))

/--
`encodeBody` with named loop bodies. It uses projections instead of matches on pairs, which is
still `rfl` by structure eta.
-/
def encSpec (ilean : Ilean) : ByteArray :=
  let r := ({} : Encoder).intern ilean.module.toString
  let s1 := Id.run (forIn ilean.directImports (r.encoder, ByteArray.empty) impBody)
  let s2 :=
    Id.run (forIn (m := Id) (ρ := Std.TreeMap RefIdent RefInfo compare) ilean.references
      (s1.1, ByteArray.empty, (0 : UInt32), ByteArray.empty, (0 : UInt32)) refBody)
  let s3 :=
    Id.run (forIn (m := Id) (ρ := Std.TreeMap String DeclInfo compare) ilean.decls
      (s2.1, ByteArray.empty, (0 : UInt32)) declBody)
  let out := Id.run (forIn s3.1.table (pushU32 .empty s3.1.table.size.toUInt32) tableBody)
  pushU32
      (pushU32
          (pushU32 (pushU32 (pushU32 out r.index) ilean.directImports.size.toUInt32 ++ s1.2)
            s2.2.2.1
            ++ s2.2.1)
          s2.2.2.2.2
        ++ s2.2.2.2.1)
      s3.2.2
    ++ s3.2.1

theorem encodeBody_eq (i : Ilean) : encodeBody i = encSpec i := rfl

def stringsBody (_ : Nat) (strings : Array String) : DecodeM (ForInStep (Array String)) := do
  let size := (← u32 "string").toNat
  need size "string"
  let d ← get
  match String.fromUTF8? (d.b.extract d.pos (d.pos + size)) with
  | some s => do
    set { d with pos := d.pos + size }
    pure (ForInStep.yield (strings.push s))
  | _ => do
    throw <| .malformed "string is not valid UTF-8"
    pure (ForInStep.yield strings)

def importsBody (strings : Array String) (_ : Nat) (directImports : Array ImportInfo)
    : DecodeM (ForInStep (Array ImportInfo)) := do
  let m ← decodeBody.lookupString strings (← u32 "import") "import"
  let flags ← u32 "import"
  pure (.yield (directImports.push {
    module := m
    isPrivate := flags &&& 1 != 0
    isAll := flags &&& 2 != 0
    isMeta := flags &&& 4 != 0
  }))

def identsBody (strings : Array String) (_ : Nat) (idents : Array RefIdent)
    : DecodeM (ForInStep (Array RefIdent)) := do
  let kind ← u32 "ident"
  let m ← decodeBody.lookupString strings (← u32 "ident") "ident"
  let n ← decodeBody.lookupString strings (← u32 "ident") "ident"
  match kind with
  | 0 => pure (.yield (idents.push (.const m n)))
  | 1 => pure (.yield (idents.push (.fvar m n)))
  | _ => do
    throw <| .malformed s!"ident has an invalid kind {kind}"
    pure (.yield idents)

def refsBody (strings : Array String) (identCount : Nat) (_ : Nat) (infos : Array RefInfo)
    : DecodeM (ForInStep (Array RefInfo)) := do
  let identIdx := (← u32 "reference").toNat
  let flags ← u32 "reference"
  let range ← decodeBody.readRange
  let parentIdx ← u32 "reference"
  let parent? ←
    if parentIdx == noString then
      pure none
    else
      some <$> decodeBody.lookupString strings parentIdx "parent"
  if identIdx ≥ identCount then
    throw <| .malformed s!"reference has an invalid ident index {identIdx}"
  let loc := RefInfo.Location.mk range parent?
  return .yield <| infos.modify identIdx fun info =>
    if flags &&& 1 != 0 then {
      info with
      definition? := some loc
    }
    else {
      info with
      usages := info.usages.push loc
    }

def zipBody (ident : RefIdent) (s : ModuleRefs × Subarray RefInfo)
    : DecodeM (ForInStep (ModuleRefs × Subarray RefInfo)) :=
  match Std.Stream.next? s.2 with
  | none => pure (.done (s.1, s.2))
  | some (info, s') =>
    pure (.yield (Std.TreeMap.insert (α := RefIdent) (β := RefInfo) s.1 ident info, s'))

def declsBody (strings : Array String) (_ : Nat) (decls : Decls) : DecodeM (ForInStep Decls) := do
  let name ← decodeBody.lookupString strings (← u32 "declaration") "declaration"
  let r ← decodeBody.readRange
  let s ← decodeBody.readRange
  pure (.yield (Std.TreeMap.insert (α := String) (β := DeclInfo) decls name {
    rangeStartPosLine := r.start.line
    rangeStartPosCharacter := r.start.character
    rangeEndPosLine := r.end.line
    rangeEndPosCharacter := r.end.character
    selectionRangeStartPosLine := s.start.line
    selectionRangeStartPosCharacter := s.start.character
    selectionRangeEndPosLine := s.end.line
    selectionRangeEndPosCharacter := s.end.character
  }))

def afterRefs
    (body : ByteArray) (strings : Array String) (module : Name) (directImports : Array ImportInfo)
    (references : ModuleRefs)
    : DecodeM Ilean := do
  let declCount ← count 36 "declarations"
  let decls ← forIn [:declCount] (∅ : Decls) (declsBody strings)
  if (← get).pos != body.size then
    throw <| .malformed "unexpected data after the declarations"
  return { module, directImports, references, decls }

def afterImports
    (body : ByteArray) (strings : Array String) (module : Name) (directImports : Array ImportInfo)
    : DecodeM Ilean := do
  let identCount ← count 12 "idents"
  let idents ← forIn [:identCount] (Array.mkEmpty identCount : Array RefIdent) (identsBody strings)
  let refCount ← count 28 "references"
  let infos ←
    forIn [:refCount]
      (Array.replicate identCount { definition? := none, usages := #[] } : Array RefInfo)
      (refsBody strings identCount)
  let r ← forIn idents ((∅ : ModuleRefs), (Std.toStream infos : Subarray RefInfo)) zipBody
  afterRefs body strings module directImports r.1

def afterStrings (body : ByteArray) (strings : Array String) : DecodeM Ilean := do
  let module := (← decodeBody.lookupString strings (← u32 "module name") "module name").toName
  let importCount ← count 8 "imports"
  let directImports ←
    forIn [:importCount] (Array.mkEmpty importCount : Array ImportInfo) (importsBody strings)
  afterImports body strings module directImports

/-- `decodeBody.go` with named loop bodies and with the code after each loop split off. -/
def decSpec (body : ByteArray) : DecodeM Ilean := do
  let stringCount ← count 4 "string table"
  let strings ← forIn [:stringCount] (Array.mkEmpty stringCount : Array String) stringsBody
  afterStrings body strings

theorem go_eq (body : ByteArray) : decodeBody.go body = decSpec body := rfl

/-! ## Bytes -/

/-- The bytes that `pushU32` appends. -/
def u32b (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def u32s (ws : List UInt32) : List UInt8 := ws.flatMap u32b

@[simp]
theorem length_u32b (v : UInt32) : (u32b v).length = 4 := rfl
@[simp]
theorem u32s_nil : u32s [] = [] := rfl
@[simp]
theorem u32s_cons (w : UInt32) (ws : List UInt32) : u32s (w :: ws) = u32b w ++ u32s ws := rfl
@[simp]
theorem u32s_append (a b : List UInt32) : u32s (a ++ b) = u32s a ++ u32s b := List.flatMap_append

@[simp]
theorem length_u32s (ws : List UInt32) : (u32s ws).length = 4 * ws.length := by
  induction ws <;> simp_all; omega

theorem u32s_flatMap {α : Type} (f : α → List UInt32) (l : List α)
    : u32s (l.flatMap f) = l.flatMap fun x => u32s (f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem pushU32_data (b : ByteArray) (v : UInt32)
    : (pushU32 b v).data.toList = b.data.toList ++ u32b v := by
  simp [pushU32, u32b]

def rangeW (r : Lsp.Range) : List UInt32 :=
  [clampU32 r.start.line, clampU32 r.start.character, clampU32 r.end.line, clampU32 r.end.character]

theorem pushRange_data (b : ByteArray) (r : Lsp.Range)
    : (pushRange b r).data.toList = b.data.toList ++ u32s (rangeW r) := by
  simp [pushRange, pushNat, pushU32_data, rangeW]

theorem readU32_bytes (v : UInt32)
    : v.toUInt8.toUInt32 ||| ((v >>> 8).toUInt8.toUInt32 <<< 8)
        ||| ((v >>> 16).toUInt8.toUInt32 <<< 16) ||| ((v >>> 24).toUInt8.toUInt32 <<< 24)
      = v := by
  bv_decide

theorem readU64_bytes (v : UInt64)
    : (v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32)) = v := by
  bv_decide

theorem getElem!_of_drop
    {b : ByteArray} {pos : Nat} {L : List UInt8} (h : b.data.toList.drop pos = L)
    (j : Nat) (hj : j < L.length)
    : b[pos + j]! = L[j] := by
  have hs : pos + j < b.size := by have := congrArg List.length h; simp at this; omega
  rw [getElem!_pos b _ hs, ByteArray.getElem_eq_getElem_data, ← Array.getElem_toList]
  simp [← h]

@[simp]
theorem drop_u32b_append (v : UInt32) (r : List UInt8) : (u32b v ++ r).drop 4 = r :=
  List.drop_left' rfl

theorem readU32_of_drop
    {b : ByteArray} {pos : Nat} {v : UInt32} {r : List UInt8}
    (h : b.data.toList.drop pos = u32b v ++ r)
    : readU32 b pos = v := by
  have h0 := getElem!_of_drop h 0 (by simp only [List.length_append, length_u32b]; omega)
  have h1 := getElem!_of_drop h 1 (by simp only [List.length_append, length_u32b]; omega)
  have h2 := getElem!_of_drop h 2 (by simp only [List.length_append, length_u32b]; omega)
  have h3 := getElem!_of_drop h 3 (by simp only [List.length_append, length_u32b]; omega)
  simp only [Nat.add_zero] at h0
  simp [u32b] at h0 h1 h2 h3
  simp only [readU32, h0, h1, h2, h3]
  exact readU32_bytes v

theorem readU64_of_drop
    {b : ByteArray} {pos : Nat} {v : UInt64} {r : List UInt8}
    (h : b.data.toList.drop pos = u32b v.toUInt32 ++ u32b (v >>> 32).toUInt32 ++ r)
    : readU64 b pos = v := by
  rw [List.append_assoc] at h
  have h' : b.data.toList.drop (pos + 4) = u32b (v >>> 32).toUInt32 ++ r := by
    rw [← List.drop_drop, h, drop_u32b_append]
  simp only [readU64, readU32_of_drop h, readU32_of_drop h']
  exact readU64_bytes v

theorem toList_data_extract (b : ByteArray) (i j : Nat)
    : (b.extract i j).data.toList = (b.data.toList.drop i).take (j - i) := by
  simp [Array.toList_extract, List.extract]

theorem toUInt32_toNat {n : Nat} (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by simp; omega

/-! ## The header -/

@[simp]
theorem size_magic : magic.size = 8 := by decide

theorem length_magic : magic.data.toList.length = 8 := by
  rw [Array.length_toList, ByteArray.size_data, size_magic]

theorem encodeHeader_data (body : ByteArray)
    : (encodeHeader body).data.toList
      = magic.data.toList
        ++ (u32b formatVersion
          ++ (u32b 0
            ++ (u32b body.hash.toUInt32
              ++ (u32b (body.hash >>> 32).toUInt32
                ++ (u32b body.size.toUInt64.toUInt32
                  ++ u32b (body.size.toUInt64 >>> 32).toUInt32))))) := by
  simp only [encodeHeader, pushU64, pushU32_data, List.append_assoc]

theorem decodeHeader_encodeHeader (body : ByteArray)
    : decodeHeader (encodeHeader body ++ body)
      = .ok {
        version := formatVersion
        contentHash := body.hash
        bodySize := body.size.toUInt64
      } := by
  have hd
      : (encodeHeader body ++ body).data.toList
        = magic.data.toList
          ++ (u32b formatVersion
            ++ (u32b 0
              ++ (u32b body.hash.toUInt32
                ++ (u32b (body.hash >>> 32).toUInt32
                  ++ (u32b body.size.toUInt64.toUInt32
                    ++ (u32b (body.size.toUInt64 >>> 32).toUInt32 ++ body.data.toList)))))) := by
    rw [ByteArray.toList_data_append, encodeHeader_data]; simp only [List.append_assoc]
  have hsize : (encodeHeader body ++ body).size = 32 + body.size := by
    rw [← ByteArray.size_data, ← Array.length_toList, hd]
    simp only [List.length_append, length_u32b, Array.length_toList, ByteArray.size_data,
      size_magic]
    omega
  have hmagic : (encodeHeader body ++ body).extract 0 8 = magic := by
    apply ByteArray.ext
    rw [← Array.toList_inj, toList_data_extract, hd, List.drop_zero, Nat.sub_zero,
      List.take_left' length_magic]
  have hv : readU32 (encodeHeader body ++ body) 8 = formatVersion :=
    readU32_of_drop (by rw [hd, List.drop_left' length_magic])
  have hh : readU64 (encodeHeader body ++ body) 16 = body.hash := by
    apply readU64_of_drop
    rw [hd, show 16 = 8 + 4 + 4 from rfl, ← List.drop_drop, ← List.drop_drop,
      List.drop_left' length_magic, drop_u32b_append, drop_u32b_append, List.append_assoc]
  have hs : readU64 (encodeHeader body ++ body) 24 = body.size.toUInt64 := by
    apply readU64_of_drop
    rw [hd, show 24 = 8 + 4 + 4 + 4 + 4 from rfl, ← List.drop_drop, ← List.drop_drop,
      ← List.drop_drop, ← List.drop_drop, List.drop_left' length_magic, drop_u32b_append,
      drop_u32b_append, drop_u32b_append, drop_u32b_append, List.append_assoc]
  have hlt : ¬ 32 + body.size < 32 := by omega
  simp [decodeHeader, hsize, headerSize, hmagic, hv, hh, hs, hlt]
  rfl

/-! ## The encoder state -/

/-- The index that `E` assigns to `s`. -/
def ix (E : Encoder) (s : String) : UInt32 := E.strings[s]?.getD 0

/-- `E` keeps the indices of all strings that `enc` has interned. -/
def Ext (enc E : Encoder) : Prop :=
  ∀ (s : String) (j : UInt32), enc.strings[s]? = some j → E.strings[s]? = some j

theorem Ext.refl (enc : Encoder) : Ext enc enc := fun _ _ h => h

theorem Ext.trans {a b c : Encoder} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := fun s j h =>
  h₂ s j (h₁ s j h)

def Interned (E : Encoder) (s : String) : Prop := ∃ j : UInt32, E.strings[s]? = some j

theorem Interned.mono {enc E : Encoder} {s : String} (h : Interned enc s) (he : Ext enc E)
    : Interned E s :=
  let ⟨j, hj⟩ := h; ⟨j, he s j hj⟩

theorem ix_eq {E : Encoder} {s : String} {j : UInt32} (h : E.strings[s]? = some j)
    : ix E s = j := by
  simp [ix, h]

/--
The encoder invariant: each interned string is in the table at its index, and the table has no
duplicates and holds only strings of `L`.
-/
structure EncInv (L : List String) (enc : Encoder) : Prop where
  get : ∀ (s : String) (j : UInt32), enc.strings[s]? = some j → enc.table[j.toNat]? = some s
  mem : ∀ s ∈ enc.table, s ∈ enc.strings
  nodup : enc.table.toList.Nodup
  sub : ∀ s ∈ enc.table, s ∈ L

theorem length_le_eraseDups {T L : List String} (hn : T.Nodup) (hs : ∀ s ∈ T, s ∈ L)
    : T.length ≤ L.eraseDups.length :=
  hn.length_le_of_subset fun s h => List.mem_eraseDups.2 (hs s h)

theorem EncInv.size_le {L : List String} {enc : Encoder} (inv : EncInv L enc)
    : enc.table.size ≤ L.eraseDups.length := by
  rw [← Array.length_toList]
  exact length_le_eraseDups inv.nodup fun s h => inv.sub s (Array.mem_toList_iff.1 h)

theorem EncInv.empty (L : List String) : EncInv L {} := by constructor <;> simp

theorem EncInv.lookup
    {L : List String} {E : Encoder} {s : String} (inv : EncInv L E) (h : Interned E s)
    : E.table[(ix E s).toNat]? = some s := by
  obtain ⟨j, hj⟩ := h
  rw [ix_eq hj]
  exact inv.get s j hj

theorem intern_spec
    {L : List String} {enc : Encoder} {s : String}
    (inv : EncInv L enc) (hs : s ∈ L) (hL : L.eraseDups.length < 2 ^ 32)
    : EncInv L (enc.intern s).encoder
      ∧ (enc.intern s).encoder.strings[s]? = some (enc.intern s).index
      ∧ Ext enc (enc.intern s).encoder := by
  unfold Encoder.intern
  split
  · rename_i i h; exact ⟨inv, h, Ext.refl _⟩
  · rename_i h
    have hnot : s ∉ enc.table := fun hm => by
      have := inv.mem s hm
      rw [Std.HashMap.mem_iff_isSome_getElem?, h] at this
      simp at this
    have hnd : (enc.table.push s).toList.Nodup := by
      simp only [Array.toList_push, List.nodup_append, inv.nodup, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, List.mem_cons, or_false, true_and]
      intro a ha e he hae
      subst he
      subst hae
      exact hnot (Array.mem_toList_iff.1 ha)
    have hsize : enc.table.size + 1 ≤ L.eraseDups.length := by
      have :=
        length_le_eraseDups hnd (fun x hx => by
          simp only [Array.toList_push, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            at hx
          rcases hx with hx | rfl
          · exact inv.sub x (Array.mem_toList_iff.1 hx)
          · exact hs)
      simpa using this
    have hidx : enc.table.size.toUInt32.toNat = enc.table.size := toUInt32_toNat (by omega)
    refine ⟨⟨?_, ?_, hnd, ?_⟩, ?_, ?_⟩
    · intro s' j hj
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hj
      split at hj
      · rename_i e
        subst e
        cases hj
        simp [hidx]
      · have := inv.get s' j hj
        have hlt : j.toNat < enc.table.size := by
          rw [Array.getElem?_eq_some_iff] at this; exact this.1
        simp [Array.getElem?_push, show j.toNat ≠ enc.table.size by omega, this]
    · intro x hx
      simp only [Array.mem_push] at hx
      rcases hx with hx | rfl
      · exact Std.HashMap.mem_insert.2 (.inr (inv.mem x hx))
      · exact Std.HashMap.mem_insert.2 (.inl (by simp))
    · intro x hx
      simp only [Array.mem_push] at hx
      rcases hx with hx | rfl
      · exact inv.sub x hx
      · exact hs
    · simp
    · intro s' j hj
      have : s ≠ s' := by rintro rfl; rw [h] at hj; cases hj
      simp [Std.HashMap.getElem?_insert, this, hj]

/-!
## The encoder loops

The loop invariants state the bytes written so far with the string indices of every encoder `E`
that extends the current one, so that they still hold for the final encoder.
-/

theorem foldl_inv
    {α β : Type} {l : List α} {g : β → α → β} {init : β} (P : List α → β → Prop) (h0 : P [] init)
    (step : ∀ pre a b, a ∈ l → P pre b → P (pre ++ [a]) (g b a))
    : P l (l.foldl g init) := by
  suffices ∀ (r pre : List α) (b : β), (∀ a ∈ r, a ∈ l) → P pre b → P (pre ++ r) (r.foldl g b) by
    simpa using this l [] init (fun a h => h) h0
  intro r
  induction r with
  | nil => intro pre b _ h; simpa using h
  | cons a r ih =>
    intro pre b hr h
    have :=
      ih (pre ++ [a]) (g b a) (fun x hx => hr x (by simp [hx])) (step pre a b (hr a (by simp)) h)
    simpa using this

theorem forIn_id_list
    {α β : Type} (xs : List α) (init : β) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (.yield (g b a)))
    : forIn xs init f = pure (xs.foldl g init) := by
  have : f = fun a b => pure (.yield (g b a)) := funext fun a => funext fun b => h a b
  subst this
  rw [List.forIn_pure_yield_eq_foldl]

theorem forIn_id_array
    {α β : Type} (xs : Array α) (init : β) (f : α → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a b, f a b = pure (.yield (g b a)))
    : forIn xs init f = pure (xs.toList.foldl g init) := by
  rw [← Array.forIn_toList, forIn_id_list _ _ _ g h]

theorem forIn_id_treeMap
    {α β γ : Type} {cmp : α → α → Ordering}
    (t : Std.TreeMap α β cmp) (init : γ) (f : α × β → γ → Id (ForInStep γ)) (g : γ → α × β → γ)
    (h : ∀ a b, f a b = pure (.yield (g b a)))
    : forIn t init f = pure (t.toList.foldl g init) := by
  rw [Std.TreeMap.forIn_eq_forIn_toList, forIn_id_list _ _ _ g h]

def impW (ix : String → UInt32) (imp : ImportInfo) : List UInt32 := [ix imp.module, impFlags imp]

def ImpInv (L : List String) (enc₀ : Encoder) (pre : List ImportInfo) (s : Encoder × ByteArray)
    : Prop :=
  EncInv L s.1 ∧ Ext enc₀ s.1 ∧ (∀ imp ∈ pre, Interned s.1 imp.module)
    ∧ ∀ E, Ext s.1 E → s.2.data.toList = u32s (pre.flatMap (impW (ix E)))

theorem imports_loop
    {L : List String} {enc₀ : Encoder}
    (imps : Array ImportInfo)
    (inv : EncInv L enc₀) (hL : L.eraseDups.length < 2 ^ 32) (hsub : ∀ imp ∈ imps, imp.module ∈ L)
    : ImpInv L enc₀ imps.toList (Id.run (forIn imps (enc₀, ByteArray.empty) impBody)) := by
  rw [forIn_id_array _ _ impBody
    (fun s a =>
      (
        (s.1.intern a.module).encoder,
        pushU32 (pushU32 s.2 (s.1.intern a.module).index) (impFlags a)
      ))
    (fun _ _ => rfl)]
  apply foldl_inv
  · exact ⟨inv, Ext.refl _, by simp, fun _ _ => by simp⟩
  · rintro pre imp ⟨enc, out⟩ hmem ⟨hinv, hext, hint, hout⟩
    dsimp only at hinv hext hint hout ⊢
    obtain ⟨inv', hget, hext'⟩ := intern_spec hinv (hsub imp (Array.mem_toList_iff.1 hmem)) hL
    refine ⟨inv', hext.trans hext', ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact (hint x hx).mono hext'
      · exact ⟨_, hget⟩
    · intro E hE
      simp only [pushU32_data, hout E (hext'.trans hE), List.flatMap_append, u32s_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, impW, ix_eq (hE _ _ hget)]
      simp [List.append_assoc]

def kindOf : RefIdent → UInt32
  | .const .. => 0
  | .fvar .. => 1

def modOf : RefIdent → String
  | .const m _ | .fvar m _ => m

def nameOf : RefIdent → String
  | .const _ n | .fvar _ n => n

def identW (ix : String → UInt32) (id : RefIdent) : List UInt32 :=
  [kindOf id, ix (modOf id), ix (nameOf id)]

def parentW (ix : String → UInt32) (loc : RefInfo.Location) : UInt32 :=
  match loc.parentDecl? with
  | some p => ix p
  | none => noString

def locW (ix : String → UInt32) (k : UInt32) (x : RefInfo.Location × Bool) : List UInt32 :=
  k :: (if x.2 then 1 else 0) :: (rangeW x.1.range ++ [parentW ix x.1])

def parents (locs : List (RefInfo.Location × Bool)) : List String :=
  locs.filterMap (·.1.parentDecl?)

def locStep (c : UInt32) (s : Encoder × ByteArray × UInt32) (x : RefInfo.Location × Bool)
    : Encoder × ByteArray × UInt32 :=
  match x.1.parentDecl? with
  | some p => (
    (s.1.intern p).encoder,
    pushU32 (pushRange (pushU32 (pushU32 s.2.1 c) (if x.2 then 1 else 0)) x.1.range)
      (s.1.intern p).index,
    s.2.2 + 1
  )
  | none => (
    s.1,
    pushU32 (pushRange (pushU32 (pushU32 s.2.1 c) (if x.2 then 1 else 0)) x.1.range) noString,
    s.2.2 + 1
  )

theorem locBody_eq (c : UInt32) (x : RefInfo.Location × Bool) (s : Encoder × ByteArray × UInt32)
    : locBody c x s = pure (.yield (locStep c s x)) := by
  obtain ⟨loc, isDef⟩ := x
  cases h : loc.parentDecl? <;> simp only [locBody, locStep, h] <;> rfl

def LocInv
    (L : List String) (enc₁ : Encoder) (c : UInt32) (refs₀ : ByteArray) (rc₀ : UInt32)
    (pre : List (RefInfo.Location × Bool)) (s : Encoder × ByteArray × UInt32)
    : Prop :=
  EncInv L s.1 ∧ Ext enc₁ s.1 ∧ (∀ p ∈ parents pre, Interned s.1 p)
    ∧ s.2.2 = rc₀ + pre.length.toUInt32
    ∧ ∀ E, Ext s.1 E → s.2.1.data.toList = refs₀.data.toList ++ u32s (pre.flatMap (locW (ix E) c))

theorem locs_loop
    {L : List String} {enc₁ : Encoder} {c : UInt32} {refs₀ : ByteArray} {rc₀ : UInt32}
    (locs : List (RefInfo.Location × Bool))
    (inv : EncInv L enc₁) (hL : L.eraseDups.length < 2 ^ 32) (hsub : ∀ p ∈ parents locs, p ∈ L)
    : LocInv L enc₁ c refs₀ rc₀ locs (locs.foldl (locStep c) (enc₁, refs₀, rc₀)) := by
  apply foldl_inv
  · exact ⟨inv, Ext.refl _, by simp [parents], by simp, fun _ _ => by simp⟩
  · rintro pre ⟨loc, isDef⟩ ⟨enc, out, rc⟩ hmem ⟨hinv, hext, hint, hrc, hout⟩
    dsimp only at hinv hext hint hrc hout
    unfold locStep
    dsimp only
    split
    · rename_i p hp
      have hpL : p ∈ L := hsub p (List.mem_filterMap.2 ⟨_, hmem, hp⟩)
      obtain ⟨inv', hget, hext'⟩ := intern_spec hinv hpL hL
      refine ⟨inv', hext.trans hext', ?_, ?_, ?_⟩
      · intro q hq
        simp only [parents, List.filterMap_append, List.filterMap_cons, hp, List.filterMap_nil,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          at hq
        rcases hq with hq | rfl
        · exact (hint q hq).mono hext'
        · exact ⟨_, hget⟩
      · simp [hrc, UInt32.add_assoc]
      · intro E hE
        simp only [pushU32_data, pushRange_data, hout E (hext'.trans hE), List.flatMap_append,
          u32s_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, locW, parentW, hp,
          ix_eq (hE _ _ hget), u32s_cons, u32s_nil]
        simp
    · rename_i hp
      refine ⟨hinv, hext, ?_, ?_, ?_⟩
      · intro q hq
        simp only [parents, List.filterMap_append, List.filterMap_cons, hp, List.filterMap_nil,
            List.append_nil]
          at hq
        exact hint q hq
      · simp [hrc, UInt32.add_assoc]
      · intro E hE
        simp only [pushU32_data, pushRange_data, hout E hE, List.flatMap_append, u32s_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, locW, parentW, hp, u32s_cons,
          u32s_nil]
        simp

def refStep (s : Encoder × ByteArray × UInt32 × ByteArray × UInt32) (x : RefIdent × RefInfo)
    : Encoder × ByteArray × UInt32 × ByteArray × UInt32 :=
  let r₁ := s.1.intern (modOf x.1)
  let r₂ := r₁.encoder.intern (nameOf x.1)
  let r := (locsOf x.2).toList.foldl (locStep s.2.2.1) (r₂.encoder, s.2.2.2.1, s.2.2.2.2)
  (
    r.1,
    pushU32 (pushU32 (pushU32 s.2.1 (kindOf x.1)) r₁.index) r₂.index,
    s.2.2.1 + 1,
    r.2.1,
    r.2.2
  )

theorem refBody_eq (x : RefIdent × RefInfo) (s : Encoder × ByteArray × UInt32 × ByteArray × UInt32)
    : refBody x s = pure (.yield (refStep s x)) := by
  have : refBody x s
      = (forIn (locsOf x.2)
            (((s.1.intern (modOf x.1)).encoder.intern (nameOf x.1)).encoder, s.2.2.2.1, s.2.2.2.2)
            (locBody s.2.2.1)
          >>= fun r =>
            pure (.yield (
              r.1,
              pushU32 (pushU32 (pushU32 s.2.1 (kindOf x.1)) (s.1.intern (modOf x.1)).index)
                ((s.1.intern (modOf x.1)).encoder.intern (nameOf x.1)).index,
              s.2.2.1 + 1,
              r.2.1,
              r.2.2
            ))
        : Id _) := by
    obtain ⟨ident, info⟩ := x
    cases ident <;> rfl
  rw [this, forIn_id_array _ _ (locBody _) (locStep _) (fun a b => locBody_eq _ a b)]
  rfl

/-- The reference records of the body: the ident index and the location of each reference. -/
def recsOf (l : List (RefIdent × RefInfo)) : List (Nat × (RefInfo.Location × Bool)) :=
  l.zipIdx.flatMap fun p => (locsOf p.1.2).toList.map fun x => (p.2, x)

def recW (ix : String → UInt32) (r : Nat × (RefInfo.Location × Bool)) : List UInt32 :=
  locW ix r.1.toUInt32 r.2

theorem recsOf_append_singleton (pre : List (RefIdent × RefInfo)) (a : RefIdent × RefInfo)
    : recsOf (pre ++ [a]) = recsOf pre ++ (locsOf a.2).toList.map fun x => (pre.length, x) := by
  simp [recsOf, List.zipIdx_append]

/-- The locations of a reference: its definition, then its usages. -/
def locations (info : RefInfo) : List RefInfo.Location :=
  info.definition?.toList ++ info.usages.toList

theorem map_fst_locsOf (info : RefInfo) : (locsOf info).toList.map (·.1) = locations info := by
  obtain ⟨d?, us⟩ := info
  cases d? <;> simp [locsOf, locations, Function.comp_def]

theorem parents_locsOf (info : RefInfo)
    : parents (locsOf info).toList = (locations info).filterMap (·.parentDecl?) := by
  rw [← map_fst_locsOf, List.filterMap_map]; rfl

/-- The strings of an entry of `references` that the encoder interns. -/
def identStrs (x : RefIdent × RefInfo) : List String :=
  modOf x.1 :: nameOf x.1 :: (locations x.2).filterMap (·.parentDecl?)

def RefInv
    (L : List String) (enc₀ : Encoder) (pre : List (RefIdent × RefInfo))
    (s : Encoder × ByteArray × UInt32 × ByteArray × UInt32)
    : Prop :=
  EncInv L s.1 ∧ Ext enc₀ s.1 ∧ (∀ x ∈ pre, ∀ str ∈ identStrs x, Interned s.1 str)
    ∧ s.2.2.1 = pre.length.toUInt32 ∧ s.2.2.2.2 = (recsOf pre).length.toUInt32
    ∧ ∀ E,
      Ext s.1 E
        → s.2.1.data.toList = u32s (pre.flatMap fun x => identW (ix E) x.1)
          ∧ s.2.2.2.1.data.toList = u32s ((recsOf pre).flatMap (recW (ix E)))

theorem refs_loop
    {L : List String} {enc₀ : Encoder}
    (t : Std.TreeMap RefIdent RefInfo compare)
    (inv : EncInv L enc₀) (hL : L.eraseDups.length < 2 ^ 32)
    (hsub : ∀ x ∈ t.toList, ∀ str ∈ identStrs x, str ∈ L)
    : RefInv L enc₀ t.toList
      (Id.run (forIn t (enc₀, ByteArray.empty, (0 : UInt32), ByteArray.empty, (0 : UInt32))
        refBody)) := by
  rw [forIn_id_treeMap _ _ refBody refStep (fun a b => refBody_eq a b)]
  apply foldl_inv
  · exact ⟨inv, Ext.refl _, by simp, by simp, by simp [recsOf], fun _ _ => by simp [recsOf]⟩
  · rintro pre ⟨ident, info⟩ ⟨enc, idents, ic, refs, rc⟩ hmem ⟨hinv, hext, hint, hic, hrc, hout⟩
    dsimp only at hinv hext hint hic hrc hout
    have hs := hsub _ hmem
    obtain ⟨inv₁, get₁, ext₁⟩ := intern_spec hinv (hs (modOf ident) (by simp [identStrs])) hL
    obtain ⟨inv₂, get₂, ext₂⟩ := intern_spec inv₁ (hs (nameOf ident) (by simp [identStrs])) hL
    have hl :=
      locs_loop (c := ic) (refs₀ := refs) (rc₀ := rc) (locsOf info).toList inv₂ hL
        (fun p hp => hs p (by simp only [identStrs, ← parents_locsOf]; exact .tail _ (.tail _ hp)))
    simp only [refStep]
    generalize (locsOf info).toList.foldl (locStep ic)
          (((enc.intern (modOf ident)).encoder.intern (nameOf ident)).encoder, refs, rc)
        = r
      at hl ⊢
    obtain ⟨linv, lext, lint, lrc, lout⟩ := hl
    refine ⟨linv, hext.trans (ext₁.trans (ext₂.trans lext)), ?_, ?_, ?_, ?_⟩
    · intro x hx str hstr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact (hint x hx str hstr).mono (ext₁.trans (ext₂.trans lext))
      · simp only [identStrs, List.mem_cons] at hstr
        rcases hstr with rfl | rfl | hstr
        · exact Interned.mono ⟨_, get₁⟩ (ext₂.trans lext)
        · exact Interned.mono ⟨_, get₂⟩ lext
        · exact lint str (by rwa [parents_locsOf])
    · simp [hic]
    · rw [lrc, hrc, recsOf_append_singleton]; simp
    · intro E hE
      have hE₁ := ext₂.trans (lext.trans hE)
      have hE₂ := lext.trans hE
      refine ⟨?_, ?_⟩
      · simp only [pushU32_data, (hout E (ext₁.trans hE₁)).1, List.flatMap_append, u32s_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, identW, ix_eq (hE₁ _ _ get₁),
          ix_eq (hE₂ _ _ get₂), u32s_cons, u32s_nil]
        simp
      · rw [lout E hE, (hout E (ext₁.trans hE₁)).2, recsOf_append_singleton, List.flatMap_append,
          u32s_append, hic]
        simp [recW, List.flatMap_map]

def declW (ix : String → UInt32) (x : String × DeclInfo) : List UInt32 :=
  ix x.1 :: (rangeW x.2.range ++ rangeW x.2.selectionRange)

def DeclInv
    (L : List String) (enc₀ : Encoder) (pre : List (String × DeclInfo))
    (s : Encoder × ByteArray × UInt32)
    : Prop :=
  EncInv L s.1 ∧ Ext enc₀ s.1 ∧ (∀ x ∈ pre, Interned s.1 x.1) ∧ s.2.2 = pre.length.toUInt32
    ∧ ∀ E, Ext s.1 E → s.2.1.data.toList = u32s (pre.flatMap (declW (ix E)))

theorem decls_loop
    {L : List String} {enc₀ : Encoder}
    (t : Std.TreeMap String DeclInfo compare)
    (inv : EncInv L enc₀) (hL : L.eraseDups.length < 2 ^ 32) (hsub : ∀ x ∈ t.toList, x.1 ∈ L)
    : DeclInv L enc₀ t.toList
      (Id.run (forIn t (enc₀, ByteArray.empty, (0 : UInt32)) declBody)) := by
  rw [forIn_id_treeMap _ _ declBody
    (fun s x => (
      (s.1.intern x.1).encoder,
      pushRange (pushRange (pushU32 s.2.1 (s.1.intern x.1).index) x.2.range) x.2.selectionRange,
      s.2.2 + 1
    ))
    (fun _ _ => rfl)]
  apply foldl_inv
  · exact ⟨inv, Ext.refl _, by simp, by simp, fun _ _ => by simp⟩
  · rintro pre x ⟨enc, out, dc⟩ hmem ⟨hinv, hext, hint, hdc, hout⟩
    dsimp only at hinv hext hint hdc hout ⊢
    obtain ⟨inv', hget, hext'⟩ := intern_spec hinv (hsub x hmem) hL
    refine ⟨inv', hext.trans hext', ?_, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | rfl
      · exact (hint y hy).mono hext'
      · exact ⟨_, hget⟩
    · simp [hdc]
    · intro E hE
      simp only [pushU32_data, pushRange_data, hout E (hext'.trans hE), List.flatMap_append,
        u32s_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, declW,
        ix_eq (hE _ _ hget), u32s_cons]
      simp

/-- An entry of the string table. -/
def strB (s : String) : List UInt8 := u32b s.toUTF8.size.toUInt32 ++ s.toUTF8.data.toList

theorem table_loop (T : Array String) (out : ByteArray)
    : (Id.run (forIn T out tableBody)).data.toList = out.data.toList ++ T.toList.flatMap strB := by
  rw [forIn_id_array _ _ tableBody
    (fun out s => pushU32 out s.toUTF8.size.toUInt32 ++ s.toUTF8)
    (fun _ _ => rfl)]
  show (T.toList.foldl _ out).data.toList = _
  generalize T.toList = l
  induction l generalizing out with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih]
    simp [pushU32_data, strB]

/-- All strings that the encoder interns for `i`, with repetitions. -/
def stringsOf (i : Ilean) : List String :=
  i.module.toString
    :: (i.directImports.toList.map (·.module)
      ++ (i.references.toList.flatMap identStrs ++ i.decls.toList.map (·.1)))

/-- The 32-bit words of the body after the string table, for the string indices `ix`. -/
def bodyW (ix : String → UInt32) (i : Ilean) : List UInt32 :=
  ix i.module.toString :: i.directImports.size.toUInt32
    :: (i.directImports.toList.flatMap (impW ix)
      ++ (i.references.toList.length.toUInt32
        :: ((i.references.toList.flatMap fun x => identW ix x.1)
          ++ ((recsOf i.references.toList).length.toUInt32
            :: ((recsOf i.references.toList).flatMap (recW ix)
              ++ (i.decls.toList.length.toUInt32 :: i.decls.toList.flatMap (declW ix)))))))

/-- The body is the string table of the final encoder `E` followed by `bodyW (ix E) i`. -/
theorem encodeBody_spec (i : Ilean) (hL : (stringsOf i).eraseDups.length < 2 ^ 32)
    : ∃ E : Encoder,
      EncInv (stringsOf i) E ∧ (∀ s ∈ stringsOf i, Interned E s)
        ∧ (encodeBody i).data.toList
          = u32b E.table.size.toUInt32
            ++ (E.table.toList.flatMap strB ++ u32s (bodyW (ix E) i)) := by
  rw [encodeBody_eq]
  simp only [encSpec]
  obtain ⟨inv₀, get₀, -⟩ :=
    intern_spec (EncInv.empty (stringsOf i)) (s := i.module.toString) (by simp [stringsOf]) hL
  generalize ({} : Encoder).intern i.module.toString = r at inv₀ get₀ ⊢
  obtain ⟨inv₁, ext₁, int₁, out₁⟩ :=
    imports_loop i.directImports inv₀ hL fun imp h =>
      List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.2 ⟨imp, Array.mem_toList_iff.2 h, rfl⟩))
  generalize Id.run (forIn i.directImports (r.encoder, ByteArray.empty) impBody) = s₁
    at inv₁ ext₁ int₁ out₁ ⊢
  obtain ⟨inv₂, ext₂, int₂, ic₂, rc₂, out₂⟩ :=
    refs_loop (i.references : Std.TreeMap RefIdent RefInfo compare) inv₁ hL fun x hx str hstr =>
      List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, hstr⟩)))
  generalize Id.run (forIn (m := Id) (ρ := Std.TreeMap RefIdent RefInfo compare) i.references
        (s₁.1, ByteArray.empty, (0 : UInt32), ByteArray.empty, (0 : UInt32)) refBody)
      = s₂
    at inv₂ ext₂ int₂ ic₂ rc₂ out₂ ⊢
  obtain ⟨inv₃, ext₃, int₃, dc₃, out₃⟩ :=
    decls_loop (i.decls : Std.TreeMap String DeclInfo compare) inv₂ hL fun x hx =>
      List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)))
  generalize Id.run (forIn (m := Id) (ρ := Std.TreeMap String DeclInfo compare) i.decls
        (s₂.1, ByteArray.empty, (0 : UInt32)) declBody)
      = s₃
    at inv₃ ext₃ int₃ dc₃ out₃ ⊢
  refine ⟨s₃.1, inv₃, ?_, ?_⟩
  · intro s hs
    simp only [stringsOf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨imp, himp, rfl⟩ | ⟨x, hx, hstr⟩ | ⟨x, hx, rfl⟩
    · exact Interned.mono ⟨_, get₀⟩ (ext₁.trans (ext₂.trans ext₃))
    · exact (int₁ imp himp).mono (ext₂.trans ext₃)
    · exact (int₂ x hx s hstr).mono ext₃
    · exact int₃ x hx
  · simp only [ByteArray.toList_data_append, pushU32_data, table_loop, ByteArray.data_empty,
      Array.toList_empty, List.nil_append, out₁ s₃.1 (ext₂.trans ext₃), (out₂ s₃.1 ext₃).1,
      (out₂ s₃.1 ext₃).2, out₃ s₃.1 (Ext.refl _), ic₂, rc₂, dc₃]
    have hm : ix s₃.1 i.module.toString = r.index := ix_eq ((ext₁.trans (ext₂.trans ext₃)) _ _ get₀)
    simp [bodyW, hm]

/-! ## Decoder primitives -/

theorem run_bind_ok
    {α β : Type} {x : DecodeM α} {f : α → DecodeM β} {d d' : Decoder} {a : α}
    (h : x.run d = .ok (a, d'))
    : (x >>= f).run d = (f a).run d' := by
  rw [StateT.run_bind, h]; rfl

@[simp]
theorem run_get_bind {α : Type} (g : Decoder → DecodeM α) (d : Decoder)
    : (get >>= g).run d = (g d).run d :=
  rfl

@[simp]
theorem run_set_bind {α : Type} (g : PUnit → DecodeM α) (d d' : Decoder)
    : (set d' >>= g).run d = (g ⟨⟩).run d' :=
  rfl

@[simp]
theorem run_pure {α : Type} (a : α) (d : Decoder) : (pure a : DecodeM α).run d = .ok (a, d) := rfl

/-- The bytes of `body` from the position of `d` on are `L`. -/
def Rem (body : ByteArray) (d : Decoder) (L : List UInt8) : Prop :=
  d.b = body ∧ d.pos + L.length = body.size ∧ body.data.toList.drop d.pos = L

theorem Rem.extract {body : ByteArray} {d : Decoder} {bs L : List UInt8} (h : Rem body d (bs ++ L))
    : body.extract d.pos (d.pos + bs.length) = ⟨bs.toArray⟩ := by
  apply ByteArray.ext
  rw [← Array.toList_inj, toList_data_extract, h.2.2]
  simp

theorem Rem.drop {body : ByteArray} {d : Decoder} {bs L : List UInt8} (h : Rem body d (bs ++ L))
    : Rem body { d with pos := d.pos + bs.length } L := by
  obtain ⟨hb, hl, hd⟩ := h
  refine ⟨hb, ?_, ?_⟩
  · simp at hl ⊢; omega
  · simp only; rw [← List.drop_drop, hd, List.drop_left' rfl]

theorem need_ok
    {body : ByteArray} {d : Decoder} {L : List UInt8}
    (n : Nat)
    (what : String) (h : Rem body d L) (hn : n ≤ L.length)
    : (need n what).run d = .ok ((), d) := by
  have : ¬ d.pos + n > d.b.size := by rw [h.1]; have := h.2.1; omega
  simp [need, this]
  rfl

theorem u32_ok
    {body : ByteArray} {d : Decoder} {v : UInt32} {L : List UInt8}
    (what : String) (h : Rem body d (u32b v ++ L))
    : (u32 what).run d = .ok (v, { d with pos := d.pos + 4 })
      ∧ Rem body { d with pos := d.pos + 4 } L := by
  obtain ⟨hb, hl, hd⟩ := h
  have hr : readU32 d.b d.pos = v := readU32_of_drop (by rw [hb]; exact hd)
  refine ⟨?_, hb, ?_, ?_⟩
  · simp only [u32]
    rw [run_bind_ok (need_ok 4 what ⟨hb, hl, hd⟩ (by simp)), ← hr]
    rfl
  · simp at hl ⊢; omega
  · simp only; rw [← List.drop_drop, hd, drop_u32b_append]

theorem count_ok
    {body : ByteArray} {d : Decoder} {v : UInt32} {L : List UInt8}
    (rs : Nat)
    (what : String) (h : Rem body d (u32b v ++ L)) (hn : v.toNat * rs ≤ L.length)
    : ∃ d', (count rs what).run d = .ok (v.toNat, d') ∧ Rem body d' L := by
  obtain ⟨h1, h2⟩ := u32_ok what h
  refine ⟨_, ?_, h2⟩
  simp only [count]
  rw [run_bind_ok h1, run_bind_ok (need_ok _ what h2 hn)]
  rfl

theorem lookupString_ok
    {T : Array String} {j : UInt32} {s : String} (h : T[j.toNat]? = some s)
    (what : String) (d : Decoder)
    : (decodeBody.lookupString T j what).run d = .ok (s, d) := by
  simp [decodeBody.lookupString, h]; rfl

/-- All positions of `r` fit into 32 bits. -/
def RangeFits (r : Lsp.Range) : Prop :=
  r.start.line < 2 ^ 32 ∧ r.start.character < 2 ^ 32 ∧ r.end.line < 2 ^ 32
    ∧ r.end.character < 2 ^ 32

theorem toNat_clampU32 {n : Nat} (h : n < 2 ^ 32) : (clampU32 n).toNat = n := by
  unfold clampU32
  split
  · simp; omega
  · simp; omega

theorem readRange_ok
    {body : ByteArray} {d : Decoder} {r : Lsp.Range} {L : List UInt8}
    (h : Rem body d (u32s (rangeW r) ++ L)) (hr : RangeFits r)
    : ∃ d', decodeBody.readRange.run d = .ok (r, d') ∧ Rem body d' L := by
  simp only [rangeW, u32s_cons, u32s_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "range" h
  obtain ⟨h2, r2⟩ := u32_ok "range" r1
  obtain ⟨h3, r3⟩ := u32_ok "range" r2
  obtain ⟨h4, r4⟩ := u32_ok "range" r3
  refine ⟨_, ?_, r4⟩
  simp only [decodeBody.readRange]
  rw [run_bind_ok h1, run_bind_ok h2, run_bind_ok h3, run_bind_ok h4]
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := r
  obtain ⟨ha, hb, hc, he⟩ := hr
  simp only at ha hb hc he
  simp only [toNat_clampU32 ha, toNat_clampU32 hb, toNat_clampU32 hc, toNat_clampU32 he]
  rfl

theorem forIn_range_ok
    {β : Type} (n : Nat) (f : Nat → β → DecodeM (ForInStep β)) (P : Nat → β → Decoder → Prop)
    (step
      : ∀ k b d, k < n → P k b d → ∃ b' d', (f k b).run d = .ok (.yield b', d') ∧ P (k + 1) b' d')
    {b : β} {d : Decoder} (h0 : P 0 b d)
    : ∃ b' d', (forIn [:n] b f).run d = .ok (b', d') ∧ P n b' d' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have : ∀ m k b d,
      k + m = n → P k b d
        → ∃ b' d', (forIn (List.range' k m 1) b f).run d = .ok (b', d') ∧ P n b' d' := by
    intro m
    induction m with
    | zero => intro k b d hk h; exact ⟨b, d, rfl, by simpa [← hk] using h⟩
    | succ m ih =>
      intro k b d hk h
      obtain ⟨b', d', h1, h2⟩ := step k b d (by omega) h
      rw [List.range'_succ, List.forIn_cons, run_bind_ok h1]
      exact ih (k + 1) b' d' (by omega) h2
  simpa [Std.Legacy.Range.size] using this n 0 b d (by omega) h0

theorem forIn_list_ok
    {α β : Type} (l : List α) (f : α → β → DecodeM (ForInStep β)) (P : Nat → β → Prop)
    (d : Decoder)
    (step : ∀ k (hk : k < l.length) b,
      P k b → ∃ b', (f l[k] b).run d = .ok (.yield b', d) ∧ P (k + 1) b')
    {b : β} (h0 : P 0 b)
    : ∃ b', (forIn l b f).run d = .ok (b', d) ∧ P l.length b' := by
  have : ∀ m b,
      m ≤ l.length → P (l.length - m) b
        → ∃ b', (forIn (l.drop (l.length - m)) b f).run d = .ok (b', d) ∧ P l.length b' := by
    intro m
    induction m with
    | zero => intro b _ h; exact ⟨b, by simp; rfl, by simpa using h⟩
    | succ m ih =>
      intro b hm h
      obtain ⟨b', h1, h2⟩ := step (l.length - (m + 1)) (by omega) b h
      rw [List.drop_eq_getElem_cons (by omega), List.forIn_cons, run_bind_ok h1,
        show l.length - (m + 1) + 1 = l.length - m by omega]
      exact ih b' (by omega) (by rwa [show l.length - (m + 1) + 1 = l.length - m by omega] at h2)
  simpa using this l.length b (by omega) (by simpa using h0)

/-- A decoding loop over `[:xs.length]` that reads the encoding `enc x` of each `x ∈ xs`. -/
theorem decode_loop
    {α γ : Type} {body : ByteArray}
    (xs : List α) (enc : α → List UInt8) (f : Nat → γ → DecodeM (ForInStep γ)) (upd : γ → α → γ)
    (step : ∀ k acc d x L,
      x ∈ xs → Rem body d (enc x ++ L)
        → ∃ d', (f k acc).run d = .ok (.yield (upd acc x), d') ∧ Rem body d' L)
    {init : γ} {d : Decoder} {L : List UInt8} (h : Rem body d (xs.flatMap enc ++ L))
    : ∃ d', (forIn [:xs.length] init f).run d = .ok (xs.foldl upd init, d') ∧ Rem body d' L := by
  obtain ⟨b', d', h1, h2, h3⟩ :=
    forIn_range_ok xs.length f
      (fun k acc d => acc = (xs.take k).foldl upd init ∧ Rem body d ((xs.drop k).flatMap enc ++ L))
      (by
        rintro k acc d hk ⟨rfl, hr⟩
        rw [List.drop_eq_getElem_cons hk, List.flatMap_cons, List.append_assoc] at hr
        obtain ⟨d', h1, h2⟩ := step k _ d _ _ (List.getElem_mem hk) hr
        refine ⟨_, d', h1, ?_, h2⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append,
          List.foldl_cons, List.foldl_nil])
      ⟨rfl, by simpa using h⟩
  simp only [List.drop_length, List.flatMap_nil, List.nil_append] at h3
  refine ⟨d', ?_, h3⟩
  rw [h2, List.take_length] at h1
  exact h1

theorem foldl_push {α β : Type} (g : α → β) (xs : List α) (arr : Array β)
    : xs.foldl (fun acc x => acc.push (g x)) arr = arr ++ (xs.map g).toArray := by
  induction xs generalizing arr with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem length_flatMap_const
    {α β : Type} (f : α → List β) (c : Nat) (hf : ∀ x, (f x).length = c) (xs : List α)
    : (xs.flatMap f).length = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, hf, Nat.mul_succ]; omega

/-! ## The decoder loops -/

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, s.isValidUTF8]

theorem stringsBody_ok
    {body : ByteArray} {d : Decoder} {s : String} {L : List UInt8}
    (k : Nat) (strs : Array String) (h : Rem body d (strB s ++ L)) (hs : s.utf8ByteSize < 2 ^ 32)
    : ∃ d', (stringsBody k strs).run d = .ok (.yield (strs.push s), d') ∧ Rem body d' L := by
  rw [strB, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "string" h
  have hsz : s.toUTF8.size.toUInt32.toNat = s.toUTF8.size := toUInt32_toNat hs
  have hlen : s.toUTF8.data.toList.length = s.toUTF8.size := by simp
  have hx := r1.extract
  have hb : d.b = body := r1.1
  have hutf : (⟨s.toUTF8.data.toList.toArray⟩ : ByteArray) = s.toUTF8 := by simp
  simp only [hlen, hutf] at hx
  refine ⟨_, ?_, hlen ▸ r1.drop⟩
  simp only [stringsBody, run_bind_ok h1, hsz,
    run_bind_ok (need_ok s.toUTF8.size "string" r1 (by simp)), run_get_bind]
  simp only [hb, hx, fromUTF8?_toUTF8, run_set_bind, run_pure]

theorem length_flatMap_strB (xs : List String) : 4 * xs.length ≤ (xs.flatMap strB).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, strB, length_u32b, List.length_cons]
    omega

theorem strings_dec
    {body : ByteArray} {d : Decoder} {T : Array String} {L : List UInt8}
    (h : Rem body d (T.toList.flatMap strB ++ L)) (hutf : ∀ s ∈ T, s.utf8ByteSize < 2 ^ 32)
    : ∃ d',
      (forIn [:T.size] (Array.mkEmpty T.size : Array String) stringsBody).run d = .ok (T, d')
        ∧ Rem body d' L := by
  have :=
    decode_loop (body := body) T.toList strB stringsBody
      (fun acc x => acc.push x)
      (fun k acc d x L hx hr => stringsBody_ok k acc hr (hutf x (Array.mem_toList_iff.1 hx)))
      (init := Array.mkEmpty T.size) h
  simpa [foldl_push (fun x => x)] using this

theorem decode_impFlags (imp : ImportInfo)
    : ({
         module := imp.module
         isPrivate := impFlags imp &&& 1 != 0
         isAll := impFlags imp &&& 2 != 0
         isMeta := impFlags imp &&& 4 != 0
       }
        : ImportInfo)
      = imp := by
  obtain ⟨m, a, b, c⟩ := imp
  cases a <;> cases b <;> cases c <;> simp [impFlags]

theorem importsBody_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32} {imp : ImportInfo}
    {L : List UInt8}
    (k : Nat) (arr : Array ImportInfo) (h : Rem body d (u32s (impW ix imp) ++ L))
    (hix : T[(ix imp.module).toNat]? = some imp.module)
    : ∃ d', (importsBody T k arr).run d = .ok (.yield (arr.push imp), d') ∧ Rem body d' L := by
  simp only [impW, u32s_cons, u32s_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "import" h
  obtain ⟨h2, r2⟩ := u32_ok "import" r1
  refine ⟨_, ?_, r2⟩
  simp only [importsBody, run_bind_ok h1, run_bind_ok (lookupString_ok hix "import" _),
    run_bind_ok h2, run_pure, decode_impFlags]

theorem identsBody_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32} {ident : RefIdent}
    {L : List UInt8}
    (k : Nat) (arr : Array RefIdent) (h : Rem body d (u32s (identW ix ident) ++ L))
    (hm : T[(ix (modOf ident)).toNat]? = some (modOf ident))
    (hn : T[(ix (nameOf ident)).toNat]? = some (nameOf ident))
    : ∃ d', (identsBody T k arr).run d = .ok (.yield (arr.push ident), d') ∧ Rem body d' L := by
  simp only [identW, u32s_cons, u32s_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "ident" h
  obtain ⟨h2, r2⟩ := u32_ok "ident" r1
  obtain ⟨h3, r3⟩ := u32_ok "ident" r2
  refine ⟨_, ?_, r3⟩
  simp only [identsBody, run_bind_ok h1, run_bind_ok h2, run_bind_ok (lookupString_ok hm "ident" _),
    run_bind_ok h3, run_bind_ok (lookupString_ok hn "ident" _)]
  cases ident <;> rfl

/-- The update of the decoder for one reference record. -/
def applyOne (info : RefInfo) (x : RefInfo.Location × Bool) : RefInfo :=
  if x.2 then {
    info with
    definition? := some x.1
  }
  else {
    info with
    usages := info.usages.push x.1
  }

def applyRec (infos : Array RefInfo) (r : Nat × (RefInfo.Location × Bool)) : Array RefInfo :=
  infos.modify r.1 fun info => applyOne info r.2

theorem mk_range_parentDecl? (loc : RefInfo.Location)
    : RefInfo.Location.mk loc.range loc.parentDecl? = loc := by
  obtain ⟨a, b, c, e, p⟩ := loc
  simp only [RefInfo.Location.mk, RefInfo.Location.range, RefInfo.Location.parentDecl?]
  split
  · rename_i h; simp only [String.isEmpty_iff] at h; simp [h]
  · rfl

theorem decode_flag (isDef : Bool) : ((if isDef then 1 else 0 : UInt32) &&& 1 != 0) = isDef := by
  cases isDef <;> simp

/-- The index of a string in the table is below `T.size ≤ 0xFFFFFFFF`. -/
theorem ne_noString
    {T : Array String} {j : UInt32} {p : String} (h : T[j.toNat]? = some p) (hT : T.size < 2 ^ 32)
    : (j == noString) = false := by
  have := (Array.getElem?_eq_some_iff.1 h).1
  simp only [beq_eq_false_iff_ne, ne_eq]
  rintro rfl
  simp [noString] at this
  omega

theorem refsBody_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32}
    {r : Nat × (RefInfo.Location × Bool)} {L : List UInt8}
    (n k : Nat)
    (infos : Array RefInfo) (h : Rem body d (u32s (recW ix r) ++ L)) (hr : r.1 < n)
    (hn : n < 2 ^ 32) (hrange : RangeFits r.2.1.range) (hT : T.size < 2 ^ 32)
    (hp : ∀ p, r.2.1.parentDecl? = some p → T[(ix p).toNat]? = some p)
    : ∃ d', (refsBody T n k infos).run d = .ok (.yield (applyRec infos r), d') ∧ Rem body d' L := by
  obtain ⟨j, loc, isDef⟩ := r
  dsimp only at hr hrange hp
  simp only [recW, locW, u32s_cons, u32s_append, u32s_nil, List.append_nil, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "reference" h
  obtain ⟨h2, r2⟩ := u32_ok "reference" r1
  obtain ⟨d₃, h3, r3⟩ := readRange_ok r2 hrange
  obtain ⟨h4, r4⟩ := u32_ok "reference" r3
  refine ⟨_, ?_, r4⟩
  have hj : j.toUInt32.toNat = j := toUInt32_toNat (by omega)
  have hr : ¬n ≤ j := by omega
  simp only [refsBody, run_bind_ok h1, hj, run_bind_ok h2, run_bind_ok h3, run_bind_ok h4]
  cases hpd : loc.parentDecl? with
  | none =>
    have hloc : RefInfo.Location.mk loc.range none = loc := hpd ▸ mk_range_parentDecl? loc
    simp [parentW, hpd, hr, hloc, decode_flag, applyRec, applyOne]
    rfl
  | some p =>
    have hloc : RefInfo.Location.mk loc.range (some p) = loc := hpd ▸ mk_range_parentDecl? loc
    have hs
        : (some <$> decodeBody.lookupString T (ix p) "parent").run { d₃ with pos := d₃.pos + 4 }
          = .ok (some p, { d₃ with pos := d₃.pos + 4 }) := by
      rw [StateT.run_map, lookupString_ok (hp p hpd)]; rfl
    simp only [parentW, hpd, ne_noString (hp p hpd) hT, Bool.false_eq_true, ↓ reduceIte,
      run_bind_ok hs]
    simp [hr, hloc, decode_flag, applyRec, applyOne]
    rfl

theorem foldl_applyRec_map (j : Nat) (xs : List (RefInfo.Location × Bool)) (A : Array RefInfo)
    : ((xs.map fun x => (j, x)).foldl applyRec A).toList
      = A.toList.modify j fun info => xs.foldl applyOne info := by
  induction xs generalizing A with
  | nil => exact (List.modify_id j _).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, ih, applyRec, Array.toList_modify,
      List.modify_modify_eq]
    rfl

theorem foldl_applyOne_map (us : List RefInfo.Location) (info : RefInfo)
    : (us.map fun u => (u, false)).foldl applyOne info
      = { info with usages := info.usages ++ us.toArray } := by
  induction us generalizing info with
  | nil => simp
  | cons u us ih => simp [applyOne, ih]

theorem foldl_applyOne_locsOf (info : RefInfo)
    : (locsOf info).toList.foldl applyOne { definition? := none, usages := #[] } = info := by
  obtain ⟨d?, us⟩ := info
  cases d? <;> simp [locsOf, foldl_applyOne_map, applyOne]

theorem modify_append_cons {α : Type} (f : α → α) (P R : List α) (x : α)
    : (P ++ x :: R).modify P.length f = P ++ f x :: R := by
  induction P with
  | nil => simp
  | cons y P ih => simp [ih]

/-- The reference records rebuild the `RefInfo`s, because the records of each ident are adjacent. -/
theorem foldl_applyRec_recsOf (refs : List (RefIdent × RefInfo)) (n : Nat) (hn : refs.length ≤ n)
    : ((recsOf refs).foldl applyRec
        (Array.replicate n { definition? := none, usages := #[] })).toList
      = refs.map (·.2)
        ++ List.replicate (n - refs.length) { definition? := none, usages := #[] } := by
  have : ∀ k,
      k ≤ refs.length
        → ((recsOf (refs.take k)).foldl applyRec
            (Array.replicate n { definition? := none, usages := #[] })).toList
          = (refs.take k).map (·.2)
            ++ List.replicate (n - k) { definition? := none, usages := #[] } := by
    intro k
    induction k with
    | zero => simp [recsOf]
    | succ k ih =>
      intro hk
      have hlt : k < refs.length := by omega
      have hrep
          : List.replicate (n - k) ({ definition? := none, usages := #[] } : RefInfo)
            = { definition? := none, usages := #[] }
              :: List.replicate (n - (k + 1)) { definition? := none, usages := #[] } := by
        rw [show n - k = n - (k + 1) + 1 by omega, List.replicate_succ]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        recsOf_append_singleton, List.foldl_append, foldl_applyRec_map, ih (by omega), hrep,
        show (refs.take k).length = ((refs.take k).map (·.2)).length by simp, modify_append_cons,
        foldl_applyOne_locsOf]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append]
  simpa using this refs.length (Nat.le_refl _)

theorem next?_subarray {α : Type} (s : Subarray α) (h : s.start < s.stop)
    : ∃ s',
      Std.Stream.next? s = some (s.array[s.start]'(Nat.lt_of_lt_of_le h s.stop_le_array_size), s')
        ∧ s'.array = s.array ∧ s'.start = s.start + 1 ∧ s'.stop = s.stop := by
  refine ⟨
    ⟨{ s.internalRepresentation with start := s.start + 1, start_le_stop := h }⟩,
    ?_,
    rfl,
    rfl,
    rfl
  ⟩
  simp only [Std.Stream.next?, h, ↓ reduceDIte]

theorem toStream_array {α : Type} (xs : Array α)
    : (Std.toStream xs : Subarray α).array = xs ∧ (Std.toStream xs : Subarray α).start = 0
      ∧ (Std.toStream xs : Subarray α).stop = xs.size := ⟨
  by show xs[*...*].array = xs; simp,
  by show xs[*...*].start = 0; simp,
  by show xs[*...*].stop = xs.size; simp
⟩

theorem zip_dec (refs : List (RefIdent × RefInfo)) (d : Decoder)
    : ∃ r,
      (forIn (refs.map (·.1)).toArray
            ((∅ : ModuleRefs), (Std.toStream (refs.map (·.2)).toArray : Subarray RefInfo))
            zipBody).run d
          = .ok (r, d)
        ∧ @Eq (Std.TreeMap RefIdent RefInfo compare) r.1
          (refs.foldl (fun acc p => acc.insert p.1 p.2) ∅) := by
  rw [← Array.forIn_toList, List.toList_toArray]
  obtain ⟨r, h1, h2, -⟩ :=
    forIn_list_ok (refs.map (·.1)) zipBody
      (fun k (r : ModuleRefs × Subarray RefInfo) =>
        @Eq (Std.TreeMap RefIdent RefInfo compare) r.1
            ((refs.take k).foldl (fun acc p => acc.insert p.1 p.2) ∅)
          ∧ r.2.array = (refs.map (·.2)).toArray ∧ r.2.start = k ∧ r.2.stop = refs.length)
      d (b := ((∅ : ModuleRefs), (Std.toStream (refs.map (·.2)).toArray : Subarray RefInfo)))
      (by
        rintro k hk ⟨m, s⟩ ⟨hm, ha, hs, ht⟩
        dsimp only at hm ha hs ht
        simp only [List.length_map] at hk
        obtain ⟨s', hn, ha', hs', ht'⟩ := next?_subarray s (by omega)
        have hz
            : (zipBody (refs.map (·.1))[k] (m, s)).run d
              = .ok (
                .yield (
                  Std.TreeMap.insert (α := RefIdent) (β := RefInfo) m (refs.map (·.1))[k]
                    (s.array[s.start]'(Nat.lt_of_lt_of_le (by omega) s.stop_le_array_size)),
                  s'
                ),
                d
              ) := by
          simp only [zipBody, hn]; rfl
        refine ⟨_, hz, ?_, ?_, ?_, ?_⟩
        · simp only [hm]
          rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [ha, hs]
        · simp [ha', ha]
        · simp [hs', hs]
        · simp [ht', ht])
      ⟨rfl, (toStream_array _).1, (toStream_array _).2.1, by simp [(toStream_array _).2.2]⟩
  refine ⟨r, h1, ?_⟩
  simpa using h2

theorem declsBody_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32}
    {x : String × DeclInfo} {L : List UInt8}
    (k : Nat) (m : Decls) (h : Rem body d (u32s (declW ix x) ++ L))
    (hix : T[(ix x.1).toNat]? = some x.1) (hr : RangeFits x.2.range)
    (hs : RangeFits x.2.selectionRange)
    : ∃ d',
      (declsBody T k m).run d
          = .ok (.yield (Std.TreeMap.insert (α := String) (β := DeclInfo) m x.1 x.2), d')
        ∧ Rem body d' L := by
  simp only [declW, u32s_cons, u32s_append, List.append_assoc] at h
  obtain ⟨h1, r1⟩ := u32_ok "declaration" h
  obtain ⟨d₂, h2, r2⟩ := readRange_ok r1 hr
  obtain ⟨d₃, h3, r3⟩ := readRange_ok r2 hs
  refine ⟨_, ?_, r3⟩
  simp only [declsBody, run_bind_ok h1, run_bind_ok (lookupString_ok hix "declaration" _),
    run_bind_ok h2, run_bind_ok h3]
  rfl

/-! ## Rebuilding the tree maps -/

theorem toList_foldl_insert
    {α β : Type} {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (t : Std.TreeMap α β cmp)
    : (t.toList.foldl (fun (acc : Std.TreeMap α β cmp) p => acc.insert p.1 p.2) ∅).toList
      = t.toList := by
  classical
  apply Std.TreeMap.equiv_iff_toList_eq.1
  refine Std.TreeMap.ofList_equiv_foldl.symm.trans (Std.TreeMap.Equiv.of_forall_constGet?_eq ?_)
  intro k
  cases hk : t[k]? with
  | some v =>
    exact Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self
      Std.TreeMap.distinct_keys_toList (Std.TreeMap.mem_toList_iff_getElem?_eq_some.2 hk)
  | none =>
    apply Std.TreeMap.getElem?_ofList_of_contains_eq_false
    simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, not_exists, not_and]
    intro p hp e
    subst e
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some.1 hp] at hk
    cases hk

def tagOf : RefIdent → Nat
  | .const .. => 0
  | .fvar .. => 1

/-- The derived `Ord RefIdent` is lexicographic in the constructor and the two strings. -/
theorem compare_refIdent (a b : RefIdent)
    : compare a b
      = compareLex (compareOn tagOf) (compareLex (compareOn modOf) (compareOn nameOf)) a b := by
  have h₀₀ : compare (0 : Nat) 0 = .eq := rfl
  have h₀₁ : compare (0 : Nat) 1 = .lt := rfl
  have h₁₀ : compare (1 : Nat) 0 = .gt := rfl
  have h₁₁ : compare (1 : Nat) 1 = .eq := rfl
  cases a <;> cases b
    <;> simp only [compareLex, compareOn, tagOf, modOf, nameOf, h₀₀, h₀₁, h₁₀, h₁₁,
      Ordering.eq_then, Ordering.lt_then, Ordering.gt_then]
    <;> show Lsp.instOrdRefIdent.ord _ _ = _
    <;> simp only [Lsp.instOrdRefIdent.ord, Ordering.then_eq]

instance : Std.TransCmp (compare : RefIdent → RefIdent → Ordering) := by
  have : (compare : RefIdent → RefIdent → Ordering)
      = compareLex (compareOn tagOf) (compareLex (compareOn modOf) (compareOn nameOf)) :=
    funext fun a => funext fun b => compare_refIdent a b
  rw [this]
  infer_instance

instance : Std.LawfulEqCmp (compare : RefIdent → RefIdent → Ordering) where
  compare_self := Std.ReflCmp.compare_self
  eq_of_compare {a b} h := by
    rw [compare_refIdent] at h
    cases a <;> cases b
      <;> simp_all [compareLex, compareOn, tagOf, modOf, nameOf, Ordering.then_eq_eq]

/-! ## Decoding the body -/

theorem afterRefs_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32}
    (decls : List (String × DeclInfo))
    (module : Name) (imps : Array ImportInfo) (references : ModuleRefs)
    (h : Rem body d (u32s (decls.length.toUInt32 :: decls.flatMap (declW ix))))
    (hlen : decls.length < 2 ^ 32) (hix : ∀ x ∈ decls, T[(ix x.1).toNat]? = some x.1)
    (hr : ∀ x ∈ decls, RangeFits x.2.range ∧ RangeFits x.2.selectionRange)
    : ∃ m d',
      (afterRefs body T module imps references).run d = .ok (⟨module, imps, references, m⟩, d')
        ∧ @Eq (Std.TreeMap String DeclInfo compare) m
          (decls.foldl (fun acc p => acc.insert p.1 p.2) ∅) := by
  rw [u32s_cons, u32s_flatMap] at h
  have hw : ∀ x, (declW ix x).length = 9 := fun x => by simp [declW, rangeW]
  obtain ⟨d₁, h1, r1⟩ :=
    count_ok 36 "declarations" h
      (by rw [toUInt32_toNat hlen, ← u32s_flatMap, length_u32s, length_flatMap_const _ 9 hw]; omega)
  rw [toUInt32_toNat hlen] at h1
  obtain ⟨d₂, h2, r2⟩ :=
    decode_loop decls
      (fun x => u32s (declW ix x))
      (declsBody T)
      (fun (acc : Decls) x => Std.TreeMap.insert (α := String) (β := DeclInfo) acc x.1 x.2)
      (fun k acc d x L hx hr' => declsBody_ok k acc hr' (hix x hx) (hr x hx).1 (hr x hx).2)
      (init := (∅ : Decls)) (L := []) (by simpa using r1)
  obtain ⟨hb, hl, -⟩ := r2
  simp only [List.length_nil, Nat.add_zero] at hl
  refine ⟨_, d₂, ?_, rfl⟩
  simp only [afterRefs, run_bind_ok h1, run_bind_ok h2, run_get_bind, hl, bne_self_eq_false,
    Bool.false_eq_true, ↓ reduceIte]
  rfl

theorem mem_recsOf
    {l : List (RefIdent × RefInfo)} {r : Nat × (RefInfo.Location × Bool)} (h : r ∈ recsOf l)
    : ∃ x ∈ l, r.1 < l.length ∧ r.2 ∈ (locsOf x.2).toList := by
  simp only [recsOf, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨x, j⟩, hxj, y, hy, rfl⟩ := h
  obtain ⟨hj, hx⟩ := List.mem_zipIdx' hxj
  refine ⟨x, ?_, hj, hy⟩
  rw [hx]
  exact List.getElem_mem hj

theorem afterImports_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32}
    (refs : List (RefIdent × RefInfo)) (decls : List (String × DeclInfo))
    (module : Name) (imps : Array ImportInfo)
    (h : Rem body d
      (u32s
        (refs.length.toUInt32
          :: ((refs.flatMap fun x => identW ix x.1)
            ++ ((recsOf refs).length.toUInt32
              :: ((recsOf refs).flatMap (recW ix)
                ++ (decls.length.toUInt32 :: decls.flatMap (declW ix))))))))
    (hT : T.size < 2 ^ 32) (hidents : refs.length < 2 ^ 32) (hrecs : (recsOf refs).length < 2 ^ 32)
    (hdecls : decls.length < 2 ^ 32)
    (hix : ∀ x ∈ refs, ∀ s ∈ identStrs x, T[(ix s).toNat]? = some s)
    (hixd : ∀ x ∈ decls, T[(ix x.1).toNat]? = some x.1)
    (hrr : ∀ x ∈ refs, ∀ l ∈ locations x.2, RangeFits l.range)
    (hdr : ∀ x ∈ decls, RangeFits x.2.range ∧ RangeFits x.2.selectionRange)
    : ∃ r m d',
      (afterImports body T module imps).run d = .ok (⟨module, imps, r, m⟩, d')
        ∧ @Eq (Std.TreeMap RefIdent RefInfo compare) r
          (refs.foldl (fun acc p => acc.insert p.1 p.2) ∅)
        ∧ @Eq (Std.TreeMap String DeclInfo compare) m
          (decls.foldl (fun acc p => acc.insert p.1 p.2) ∅) := by
  rw [u32s_cons, u32s_append, u32s_cons, u32s_append, u32s_flatMap, u32s_flatMap] at h
  have hiw : ∀ x : RefIdent × RefInfo, (u32s (identW ix x.1)).length = 12 := fun x => by
    simp [identW]
  have hrw : ∀ r, (u32s (recW ix r)).length = 28 := fun r => by simp [recW, locW, rangeW]
  obtain ⟨d₁, h1, r1⟩ :=
    count_ok 12 "idents" h
      (by rw [toUInt32_toNat hidents, List.length_append, length_flatMap_const _ 12 hiw]; omega)
  rw [toUInt32_toNat hidents] at h1
  obtain ⟨d₂, h2, r2⟩ :=
    decode_loop refs
      (fun x => u32s (identW ix x.1))
      (identsBody T)
      (fun (acc : Array RefIdent) x => acc.push x.1)
      (fun k acc d x L hx hr =>
        identsBody_ok k acc hr (hix x hx _ (by simp [identStrs]))
          (hix x hx _ (by simp [identStrs])))
      (init := Array.mkEmpty refs.length) r1
  obtain ⟨d₃, h3, r3⟩ :=
    count_ok 28 "references" r2
      (by rw [toUInt32_toNat hrecs, List.length_append, length_flatMap_const _ 28 hrw]; omega)
  rw [toUInt32_toNat hrecs] at h3
  obtain ⟨d₄, h4, r4⟩ :=
    decode_loop (recsOf refs)
      (fun r => u32s (recW ix r))
      (refsBody T refs.length) applyRec
      (fun k acc d r L hr hrem => by
        obtain ⟨x, hx, hj, hy⟩ := mem_recsOf hr
        have hl : r.2.1 ∈ locations x.2 := map_fst_locsOf x.2 ▸ List.mem_map_of_mem hy
        exact refsBody_ok refs.length k acc hrem hj hidents (hrr x hx _ hl) hT fun p hp =>
          hix x hx p (.tail _ (.tail _ (List.mem_filterMap.2 ⟨_, hl, hp⟩))))
      (init := Array.replicate refs.length { definition? := none, usages := #[] }) r3
  have hidArr
      : refs.foldl (fun (acc : Array RefIdent) x => acc.push x.1) (Array.mkEmpty refs.length)
        = (refs.map (·.1)).toArray := by
    rw [foldl_push]; simp
  have hinfArr
      : (recsOf refs).foldl applyRec
          (Array.replicate refs.length { definition? := none, usages := #[] })
        = (refs.map (·.2)).toArray := by
    apply Array.toList_inj.1
    rw [foldl_applyRec_recsOf refs refs.length (Nat.le_refl _)]
    simp
  rw [hidArr] at h2
  rw [hinfArr] at h4
  obtain ⟨z, h5, hz⟩ := zip_dec refs d₄
  obtain ⟨m, d₆, h6, hm⟩ := afterRefs_ok decls module imps z.1 r4 hdecls hixd hdr
  refine ⟨z.1, m, d₆, ?_, hz, hm⟩
  simp only [afterImports, run_bind_ok h1, run_bind_ok h2, run_bind_ok h3, run_bind_ok h4,
    run_bind_ok h5, h6]

theorem afterStrings_ok
    {body : ByteArray} {d : Decoder} {T : Array String} {ix : String → UInt32}
    (i : Ilean) (h : Rem body d (u32s (bodyW ix i)))
    (hT : T.size < 2 ^ 32) (hix : ∀ s ∈ stringsOf i, T[(ix s).toNat]? = some s)
    (hmod : i.module.toString.toName = i.module) (himps : i.directImports.size < 2 ^ 32)
    (hidents : i.references.toList.length < 2 ^ 32)
    (hrecs : (recsOf i.references.toList).length < 2 ^ 32) (hdecls : i.decls.toList.length < 2 ^ 32)
    (hrr : ∀ x ∈ i.references.toList, ∀ l ∈ locations x.2, RangeFits l.range)
    (hdr : ∀ x ∈ i.decls.toList, RangeFits x.2.range ∧ RangeFits x.2.selectionRange)
    : ∃ i' d',
      (afterStrings body T).run d = .ok (i', d') ∧ i'.module = i.module
        ∧ i'.directImports = i.directImports ∧ i'.references.toList = i.references.toList
        ∧ i'.decls.toList = i.decls.toList := by
  rw [bodyW, u32s_cons, u32s_cons, u32s_append, u32s_flatMap] at h
  have hiw : ∀ x : ImportInfo, (u32s (impW ix x)).length = 8 := fun x => by simp [impW]
  obtain ⟨h1, r1⟩ := u32_ok "module name" h
  obtain ⟨d₂, h2, r2⟩ :=
    count_ok 8 "imports" r1
      (by rw [toUInt32_toNat himps, List.length_append, length_flatMap_const _ 8 hiw]; simp; omega)
  rw [toUInt32_toNat himps] at h2
  obtain ⟨d₃, h3, r3⟩ :=
    decode_loop i.directImports.toList
      (fun imp => u32s (impW ix imp))
      (importsBody T)
      (fun (acc : Array ImportInfo) x => acc.push x)
      (fun k acc d x L hx hr =>
        importsBody_ok k acc hr
          (hix _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)))))
      (init := Array.mkEmpty i.directImports.size) r2
  have himpArr
      : i.directImports.toList.foldl
          (fun (acc : Array ImportInfo) x => acc.push x)
          (Array.mkEmpty i.directImports.size)
        = i.directImports := by
    rw [foldl_push (fun x => x)]; simp
  simp only [Array.length_toList, himpArr] at h3
  obtain ⟨r, m, d₄, h4, hr, hm⟩ :=
    afterImports_ok i.references.toList i.decls.toList i.module.toString.toName i.directImports r3
      hT hidents hrecs hdecls
      (fun x hx s hs =>
        hix s
          (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨x, hx, hs⟩)))))
      (fun x hx =>
        hix x.1
          (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hx)))))
      hrr hdr
  refine ⟨⟨i.module.toString.toName, i.directImports, r, m⟩, d₄, ?_, hmod, rfl, ?_, ?_⟩
  · simp only [afterStrings, run_bind_ok h1,
      run_bind_ok (lookupString_ok (hix _ (List.mem_cons_self ..)) "module name" _), run_bind_ok h2,
      run_bind_ok h3, h4]
  · show Std.TreeMap.toList r = _
    rw [hr]
    exact toList_foldl_insert _
  · show Std.TreeMap.toList m = _
    rw [hm]
    exact toList_foldl_insert _

/-! ## The round trip -/

/--
The assumptions of `decode_encode`: every value that the encoder writes as a 32-bit word fits into
it.
-/
structure Fits (i : Ilean) : Prop where
  /-- The module name survives `Name.toString` and `String.toName`. -/
  module : i.module.toString.toName = i.module
  /-- There are fewer than `2 ^ 32` distinct strings, so no string index is `noString`. -/
  strings : (stringsOf i).eraseDups.length < 2 ^ 32
  utf8 : ∀ s ∈ stringsOf i, s.utf8ByteSize < 2 ^ 32
  imports : i.directImports.size < 2 ^ 32
  idents : i.references.size < 2 ^ 32
  /-- The number of references, that is, of definitions and usages of all idents. -/
  refs : (i.references.toList.map fun x => (locations x.2).length).sum < 2 ^ 32
  refRanges : ∀ x ∈ i.references.toList, ∀ l ∈ locations x.2, RangeFits l.range
  declRanges : ∀ x ∈ i.decls.toList, RangeFits x.2.range ∧ RangeFits x.2.selectionRange

theorem length_recsOf (l : List (RefIdent × RefInfo))
    : (recsOf l).length = (l.map fun x => (locations x.2).length).sum := by
  have hl : ∀ info, (locsOf info).toList.length = (locations info).length := fun info => by
    rw [← map_fst_locsOf, List.length_map]
  have hz
      : l.zipIdx.map (fun a => (locations a.1.2).length)
        = l.map (fun x => (locations x.2).length) := by
    conv => rhs; rw [← List.zipIdx_map_fst 0 l]
    rw [List.map_map]
    rfl
  rw [recsOf, List.length_flatMap]
  simp only [List.length_map, hl, hz]

/-- The declaration names are distinct strings, so `Fits.strings` bounds their number. -/
theorem Fits.decls {i : Ilean} (h : Fits i) : i.decls.toList.length < 2 ^ 32 := by
  have hnd : (i.decls.toList.map (·.1)).Nodup := by
    have := Std.TreeMap.distinct_keys_toList (t := (i.decls : Std.TreeMap String DeclInfo compare))
    rw [List.Nodup, List.pairwise_map]
    exact this.imp fun {a b} h (e : a.1 = b.1) => h (by rw [e]; exact Std.ReflCmp.compare_self)
  have :=
    length_le_eraseDups (L := stringsOf i) hnd
      (fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hs)))
  simp only [List.length_map] at this
  exact Nat.lt_of_le_of_lt this h.strings

theorem decSpec_ok
    (T : Array String) (ix : String → UInt32) (i : Ilean) (body : ByteArray) (hF : Fits i)
    (hbody
      : body.data.toList = u32b T.size.toUInt32 ++ (T.toList.flatMap strB ++ u32s (bodyW ix i)))
    (hT : T.size < 2 ^ 32) (hsub : ∀ s ∈ T, s ∈ stringsOf i)
    (hix : ∀ s ∈ stringsOf i, T[(ix s).toNat]? = some s)
    : ∃ i' d,
      (decSpec body).run ⟨body, 0⟩ = .ok (i', d) ∧ i'.module = i.module
        ∧ i'.directImports = i.directImports ∧ i'.references.toList = i.references.toList
        ∧ i'.decls.toList = i.decls.toList := by
  have r0
      : Rem body ⟨body, 0⟩ (u32b T.size.toUInt32 ++ (T.toList.flatMap strB ++ u32s (bodyW ix i))) :=
    ⟨rfl, by rw [Nat.zero_add, ← hbody]; simp, by rw [List.drop_zero, hbody]⟩
  obtain ⟨d₁, h1, r1⟩ :=
    count_ok 4 "string table" r0 (by
      rw [toUInt32_toNat hT, List.length_append]
      have := length_flatMap_strB T.toList
      simp only [Array.length_toList] at this
      omega)
  rw [toUInt32_toNat hT] at h1
  obtain ⟨d₂, h2, r2⟩ := strings_dec r1 (fun s hs => hF.utf8 s (hsub s hs))
  obtain ⟨i', d₃, h3, hm, hi, hr, hd⟩ :=
    afterStrings_ok i r2 hT hix hF.module hF.imports
      (Nat.lt_of_le_of_lt (Nat.le_of_eq Std.TreeMap.length_toList) hF.idents)
      (by rw [length_recsOf]; exact hF.refs) hF.decls hF.refRanges hF.declRanges
  exact ⟨i', d₃, by simp only [decSpec, run_bind_ok h1, run_bind_ok h2, h3], hm, hi, hr, hd⟩

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a :=
  rfl

/-- The header of an encoded `Ilean` decodes without any assumptions. -/
theorem decodeHeader_encode (i : Ilean)
    : decodeHeader (encode i)
      = .ok {
        version := formatVersion
        contentHash := (encodeBody i).hash
        bodySize := (encodeBody i).size.toUInt64
      } :=
  decodeHeader_encodeHeader (encodeBody i)

/--
Decoding an encoded `Ilean` that satisfies `Fits` gives back its header and its content. The tree
maps are compared by their entries.
-/
theorem decode_encode (i : Ilean) (h : Fits i)
    : ∃ i',
      decode (encode i)
          = .ok {
            header := {
              version := formatVersion
              contentHash := (encodeBody i).hash
              bodySize := (encodeBody i).size.toUInt64
            }
            ilean := i'
          }
        ∧ i'.module = i.module ∧ i'.directImports = i.directImports
        ∧ i'.references.toList = i.references.toList ∧ i'.decls.toList = i.decls.toList := by
  obtain ⟨E, inv, hint, hdata⟩ := encodeBody_spec i h.strings
  have hT : E.table.size < 2 ^ 32 := Nat.lt_of_le_of_lt inv.size_le h.strings
  obtain ⟨i', d, hdec, h1, h2, h3, h4⟩ :=
    decSpec_ok E.table (ix E) i (encodeBody i) h hdata hT inv.sub
      (fun s hs => inv.lookup (hint s hs))
  refine ⟨i', ?_, h1, h2, h3, h4⟩
  have hsize : (encodeHeader (encodeBody i)).size = 32 := by
    rw [← ByteArray.size_data, ← Array.length_toList, encodeHeader_data]
    simp
  have hbody
      : (encodeHeader (encodeBody i) ++ encodeBody i).extract headerSize
          (encodeHeader (encodeBody i) ++ encodeBody i).size
        = encodeBody i :=
    ByteArray.extract_append_eq_right (by rw [hsize]; rfl) (by simp [hsize])
  have hdb : decodeBody (encodeBody i) = .ok i' := by simp only [decodeBody, go_eq, hdec]; rfl
  have hsz
      : (encodeHeader (encodeBody i) ++ encodeBody i).size.toUInt64
        = headerSize.toUInt64 + (encodeBody i).size.toUInt64 := by
    rw [ByteArray.size_append, hsize]; simp [headerSize]
  simp only [decode, encode, decodeHeader_encodeHeader, except_ok_bind, hsz, bne_self_eq_false,
    Bool.false_eq_true, ↓ reduceIte, hbody, hdb]
  rfl

end IleanSpec
