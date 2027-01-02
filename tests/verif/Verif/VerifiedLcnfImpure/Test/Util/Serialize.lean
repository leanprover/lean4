module

public import Lean.Compiler.LCNF.Basic
public import Lean.Data.Json

/-!
JSON encoding and decoding of impure LCNF declarations and compiler state for the test harness.
This module depends only on `Lean.Compiler.LCNF.Basic`, so it can be shared between drivers running
the real compiler and drivers running the verified pass translations.
-/

@[expose] public section

namespace Lean.Compiler.LCNF.Ser

abbrev DecodeM := Except String

def fail (what : String) (j : Json) : DecodeM α :=
  throw s!"cannot decode {what} from {j.compress}"

def getArr (what : String) (j : Json) : DecodeM (Array Json) :=
  match j with
  | .arr a => return a
  | _ => fail what j

def getTagged (what : String) (j : Json) : DecodeM (String × Array Json) := do
  let a ← getArr what j
  let some (Json.str tag) := a[0]? | fail what j
  return (tag, a.extract 1)

def getNat (j : Json) : DecodeM Nat := j.getNat?

def getBool (j : Json) : DecodeM Bool := j.getBool?

def getStr (j : Json) : DecodeM String := j.getStr?

def field (j : Json) (k : String) : DecodeM Json := j.getObjVal? k

def tagged (tag : String) (args : Array Json) : Json :=
  .arr (#[.str tag] ++ args)

def arg! (what : String) (args : Array Json) (i : Nat) : DecodeM Json :=
  match args[i]? with
  | some j => return j
  | none => throw s!"missing argument {i} of {what}"

def encName : Name → Json
  | n => .arr (go n #[]).reverse
where
  go : Name → Array Json → Array Json
    | .anonymous, acc => acc
    | .str p s, acc => go p (acc.push (.str s))
    | .num p n, acc => go p (acc.push (toJson n))

def decName (j : Json) : DecodeM Name := do
  let cs ← getArr "Name" j
  cs.foldlM (init := .anonymous) fun n c =>
    match c with
    | .str s => return .str n s
    | .num _ => return .num n (← getNat c)
    | _ => fail "Name component" c

def encFVarId (fvarId : FVarId) : Json := encName fvarId.name

def decFVarId (j : Json) : DecodeM FVarId := return { name := ← decName j }

def encLevel : Level → Except String Json
  | .zero => return tagged "zero" #[]
  | .succ l => return tagged "succ" #[← encLevel l]
  | .max l₁ l₂ => return tagged "max" #[← encLevel l₁, ← encLevel l₂]
  | .imax l₁ l₂ => return tagged "imax" #[← encLevel l₁, ← encLevel l₂]
  | .param n => return tagged "param" #[encName n]
  | .mvar _ => throw "unexpected level metavariable"

partial def decLevel (j : Json) : DecodeM Level := do
  let (tag, a) ← getTagged "Level" j
  match tag with
  | "zero" => return .zero
  | "succ" => return .succ (← decLevel (← arg! tag a 0))
  | "max" => return .max (← decLevel (← arg! tag a 0)) (← decLevel (← arg! tag a 1))
  | "imax" => return .imax (← decLevel (← arg! tag a 0)) (← decLevel (← arg! tag a 1))
  | "param" => return .param (← decName (← arg! tag a 0))
  | _ => fail "Level" j

/-- Impure types are constants; anything else is rejected. -/
def encType (e : Expr) : Except String Json :=
  match e with
  | .const n us => return tagged "const" #[encName n, .arr (← us.toArray.mapM encLevel)]
  | _ => throw s!"unexpected impure type {e}"

def decType (j : Json) : DecodeM Expr := do
  let (tag, a) ← getTagged "Expr" j
  match tag with
  | "const" => return .const (← decName (← arg! tag a 0)) (← (← getArr "levels" (← arg! tag a 1)).toList.mapM decLevel)
  | _ => fail "Expr" j

def encLitValue : LitValue → Json
  | .nat v => tagged "nat" #[toJson v]
  | .str v => tagged "str" #[.str v]
  | .uint8 v => tagged "uint8" #[toJson v.toNat]
  | .uint16 v => tagged "uint16" #[toJson v.toNat]
  | .uint32 v => tagged "uint32" #[toJson v.toNat]
  | .uint64 v => tagged "uint64" #[toJson v.toNat]
  | .usize v => tagged "usize" #[toJson v.toNat]
  | .byteArray v => tagged "byteArray" #[.arr (v.data.map (toJson ·.toNat))]
  | .float v => tagged "float" #[toJson v.toNat]
  | .float32 v => tagged "float32" #[toJson v.toNat]

def decLitValue (j : Json) : DecodeM LitValue := do
  let (tag, a) ← getTagged "LitValue" j
  let n : DecodeM Nat := do getNat (← arg! tag a 0)
  match tag with
  | "nat" => return .nat (← n)
  | "str" => return .str (← getStr (← arg! tag a 0))
  | "uint8" => return .uint8 (← n).toUInt8
  | "uint16" => return .uint16 (← n).toUInt16
  | "uint32" => return .uint32 (← n).toUInt32
  | "uint64" => return .uint64 (← n).toUInt64
  | "usize" => return .usize (← n).toUInt64
  | "byteArray" =>
    let bs ← (← getArr "bytes" (← arg! tag a 0)).mapM fun b => return (← getNat b).toUInt8
    return .byteArray ⟨bs⟩
  | "float" => return .float (← n).toUInt64
  | "float32" => return .float32 (← n).toUInt32
  | _ => fail "LitValue" j

def encCtorInfo (i : CtorInfo) : Json :=
  .arr #[encName i.name, toJson i.cidx, toJson i.size, toJson i.usize, toJson i.ssize]

def decCtorInfo (j : Json) : DecodeM CtorInfo := do
  let a ← getArr "CtorInfo" j
  let n (i : Nat) : DecodeM Nat := do getNat (← arg! "CtorInfo" a i)
  return { name := ← decName (← arg! "CtorInfo" a 0), cidx := ← n 1, size := ← n 2, usize := ← n 3,
           ssize := ← n 4 }

def encArg : Arg .impure → Json
  | .erased => tagged "erased" #[]
  | .fvar fvarId => tagged "fvar" #[encFVarId fvarId]

def decArg (j : Json) : DecodeM (Arg .impure) := do
  let (tag, a) ← getTagged "Arg" j
  match tag with
  | "erased" => return .erased
  | "fvar" => return .fvar (← decFVarId (← arg! tag a 0))
  | _ => fail "Arg" j

def encArgs (args : Array (Arg .impure)) : Json := .arr (args.map encArg)

def decArgs (j : Json) : DecodeM (Array (Arg .impure)) := do (← getArr "args" j).mapM decArg

def encLetValue : LetValue .impure → Except String Json
  | .lit v => return tagged "lit" #[encLitValue v]
  | .erased => return tagged "erased" #[]
  | .fvar f args => return tagged "fvar" #[encFVarId f, encArgs args]
  | .ctor i args => return tagged "ctor" #[encCtorInfo i, encArgs args]
  | .oproj i v => return tagged "oproj" #[toJson i, encFVarId v]
  | .uproj i v => return tagged "uproj" #[toJson i, encFVarId v]
  | .sproj n o v => return tagged "sproj" #[toJson n, toJson o, encFVarId v]
  | .fap f args => return tagged "fap" #[encName f, encArgs args]
  | .pap f args => return tagged "pap" #[encName f, encArgs args]
  | .reset n v => return tagged "reset" #[toJson n, encFVarId v]
  | .reuse v i u args => return tagged "reuse" #[encFVarId v, encCtorInfo i, toJson u, encArgs args]
  | .box ty v => return tagged "box" #[← encType ty, encFVarId v]
  | .unbox v => return tagged "unbox" #[encFVarId v]
  | .isShared v => return tagged "isShared" #[encFVarId v]

def decLetValue (j : Json) : DecodeM (LetValue .impure) := do
  let (tag, a) ← getTagged "LetValue" j
  let x (i : Nat) : DecodeM Json := arg! tag a i
  match tag with
  | "lit" => return .lit (← decLitValue (← x 0))
  | "erased" => return .erased
  | "fvar" => return .fvar (← decFVarId (← x 0)) (← decArgs (← x 1))
  | "ctor" => return .ctor (← decCtorInfo (← x 0)) (← decArgs (← x 1))
  | "oproj" => return .oproj (← getNat (← x 0)) (← decFVarId (← x 1))
  | "uproj" => return .uproj (← getNat (← x 0)) (← decFVarId (← x 1))
  | "sproj" => return .sproj (← getNat (← x 0)) (← getNat (← x 1)) (← decFVarId (← x 2))
  | "fap" => return .fap (← decName (← x 0)) (← decArgs (← x 1))
  | "pap" => return .pap (← decName (← x 0)) (← decArgs (← x 1))
  | "reset" => return .reset (← getNat (← x 0)) (← decFVarId (← x 1))
  | "reuse" => return .reuse (← decFVarId (← x 0)) (← decCtorInfo (← x 1)) (← getBool (← x 2)) (← decArgs (← x 3))
  | "box" => return .box (← decType (← x 0)) (← decFVarId (← x 1))
  | "unbox" => return .unbox (← decFVarId (← x 0))
  | "isShared" => return .isShared (← decFVarId (← x 0))
  | _ => fail "LetValue" j

def encParam (p : Param .impure) : Except String Json := do
  return .arr #[encFVarId p.fvarId, encName p.binderName, ← encType p.type, toJson p.borrow]

def decParam (j : Json) : DecodeM (Param .impure) := do
  let a ← getArr "Param" j
  let x (i : Nat) : DecodeM Json := arg! "Param" a i
  return { fvarId := ← decFVarId (← x 0), binderName := ← decName (← x 1), type := ← decType (← x 2),
           borrow := ← getBool (← x 3) }

def encParams (ps : Array (Param .impure)) : Except String Json := return .arr (← ps.mapM encParam)

def decParams (j : Json) : DecodeM (Array (Param .impure)) := do (← getArr "params" j).mapM decParam

def encLetDecl (d : LetDecl .impure) : Except String Json := do
  return .arr #[encFVarId d.fvarId, encName d.binderName, ← encType d.type, ← encLetValue d.value]

def decLetDecl (j : Json) : DecodeM (LetDecl .impure) := do
  let a ← getArr "LetDecl" j
  let x (i : Nat) : DecodeM Json := arg! "LetDecl" a i
  return { fvarId := ← decFVarId (← x 0), binderName := ← decName (← x 1), type := ← decType (← x 2),
           value := ← decLetValue (← x 3) }

def encOptNat : Option Nat → Json
  | none => .null
  | some n => toJson n

def decOptNat : Json → DecodeM (Option Nat)
  | .null => return none
  | j => return some (← getNat j)

mutual

partial def encCode : Code .impure → Except String Json
  | .let decl k => return tagged "let" #[← encLetDecl decl, ← encCode k]
  | .jp decl k => return tagged "jp" #[← encFunDecl decl, ← encCode k]
  | .jmp f args => return tagged "jmp" #[encFVarId f, encArgs args]
  | .cases c => return tagged "cases" #[encName c.typeName, ← encType c.resultType, encFVarId c.discr,
      .arr (← c.alts.mapM encAlt)]
  | .return f => return tagged "return" #[encFVarId f]
  | .unreach ty => return tagged "unreach" #[← encType ty]
  | .oset f i y k => return tagged "oset" #[encFVarId f, toJson i, encArg y, ← encCode k]
  | .uset f i y k => return tagged "uset" #[encFVarId f, toJson i, encFVarId y, ← encCode k]
  | .sset f i o y ty k => return tagged "sset" #[encFVarId f, toJson i, toJson o, encFVarId y, ← encType ty,
      ← encCode k]
  | .setTag f c k => return tagged "setTag" #[encFVarId f, toJson c, ← encCode k]
  | .inc f n c p k => return tagged "inc" #[encFVarId f, toJson n, toJson c, toJson p, ← encCode k]
  | .dec f n c p o k => return tagged "dec" #[encFVarId f, toJson n, toJson c, toJson p, encOptNat o,
      ← encCode k]
  | .del f k => return tagged "del" #[encFVarId f, ← encCode k]
  | .letValues ps f args k =>
    return tagged "letValues" #[← encParams ps, encName f, encArgs args, ← encCode k]
  | .returnValues args => return tagged "returnValues" #[encArgs args]

partial def encFunDecl (d : FunDecl .impure) : Except String Json := do
  return .arr #[encFVarId d.fvarId, encName d.binderName, ← encParams d.params, ← encType d.type,
    ← encCode d.value]

partial def encAlt : Alt .impure → Except String Json
  | .ctorAlt i k => return tagged "ctorAlt" #[encCtorInfo i, ← encCode k]
  | .default k => return tagged "default" #[← encCode k]

end

mutual

partial def decCode (j : Json) : DecodeM (Code .impure) := do
  let (tag, a) ← getTagged "Code" j
  let x (i : Nat) : DecodeM Json := arg! tag a i
  match tag with
  | "let" => return .let (← decLetDecl (← x 0)) (← decCode (← x 1))
  | "jp" => return .jp (← decFunDecl (← x 0)) (← decCode (← x 1))
  | "jmp" => return .jmp (← decFVarId (← x 0)) (← decArgs (← x 1))
  | "cases" =>
    return .cases ⟨← decName (← x 0), ← decType (← x 1), ← decFVarId (← x 2),
      ← (← getArr "alts" (← x 3)).mapM decAlt⟩
  | "return" => return .return (← decFVarId (← x 0))
  | "unreach" => return .unreach (← decType (← x 0))
  | "oset" => return .oset (← decFVarId (← x 0)) (← getNat (← x 1)) (← decArg (← x 2)) (← decCode (← x 3))
  | "uset" => return .uset (← decFVarId (← x 0)) (← getNat (← x 1)) (← decFVarId (← x 2)) (← decCode (← x 3))
  | "sset" =>
    return .sset (← decFVarId (← x 0)) (← getNat (← x 1)) (← getNat (← x 2)) (← decFVarId (← x 3))
      (← decType (← x 4)) (← decCode (← x 5))
  | "setTag" => return .setTag (← decFVarId (← x 0)) (← getNat (← x 1)) (← decCode (← x 2))
  | "inc" =>
    return .inc (← decFVarId (← x 0)) (← getNat (← x 1)) (← getBool (← x 2)) (← getBool (← x 3))
      (← decCode (← x 4))
  | "dec" =>
    return .dec (← decFVarId (← x 0)) (← getNat (← x 1)) (← getBool (← x 2)) (← getBool (← x 3))
      (← decOptNat (← x 4)) (← decCode (← x 5))
  | "del" => return .del (← decFVarId (← x 0)) (← decCode (← x 1))
  | "letValues" =>
    return .letValues (← decParams (← x 0)) (← decName (← x 1)) (← decArgs (← x 2)) (← decCode (← x 3))
  | "returnValues" => return .returnValues (← decArgs (← x 0))
  | _ => fail "Code" j

partial def decFunDecl (j : Json) : DecodeM (FunDecl .impure) := do
  let a ← getArr "FunDecl" j
  let x (i : Nat) : DecodeM Json := arg! "FunDecl" a i
  return ⟨← decFVarId (← x 0), ← decName (← x 1), ← decParams (← x 2), ← decType (← x 3), ← decCode (← x 4)⟩

partial def decAlt (j : Json) : DecodeM (Alt .impure) := do
  let (tag, a) ← getTagged "Alt" j
  match tag with
  | "ctorAlt" => return .ctorAlt (← decCtorInfo (← arg! tag a 0)) (← decCode (← arg! tag a 1))
  | "default" => return .default (← decCode (← arg! tag a 0))
  | _ => fail "Alt" j

end

def encExternEntry : ExternEntry → Json
  | .adhoc b => tagged "adhoc" #[encName b]
  | .inline b p => tagged "inline" #[encName b, .str p]
  | .standard b f => tagged "standard" #[encName b, .str f]
  | .opaque => tagged "opaque" #[]

def decExternEntry (j : Json) : DecodeM ExternEntry := do
  let (tag, a) ← getTagged "ExternEntry" j
  match tag with
  | "adhoc" => return .adhoc (← decName (← arg! tag a 0))
  | "inline" => return .inline (← decName (← arg! tag a 0)) (← getStr (← arg! tag a 1))
  | "standard" => return .standard (← decName (← arg! tag a 0)) (← getStr (← arg! tag a 1))
  | "opaque" => return .opaque
  | _ => fail "ExternEntry" j

def encDeclValue : DeclValue .impure → Except String Json
  | .code c => return tagged "code" #[← encCode c]
  | .extern d => return tagged "extern" #[.arr (d.entries.toArray.map encExternEntry)]

def decDeclValue (j : Json) : DecodeM (DeclValue .impure) := do
  let (tag, a) ← getTagged "DeclValue" j
  match tag with
  | "code" => return .code (← decCode (← arg! tag a 0))
  | "extern" =>
    return .extern { entries := (← (← getArr "entries" (← arg! tag a 0)).mapM decExternEntry).toList }
  | _ => fail "DeclValue" j

def encInlineAttr : Option InlineAttributeKind → Json
  | none => .null
  | some .inline => "inline"
  | some .noinline => "noinline"
  | some .macroInline => "macroInline"
  | some .inlineIfReduce => "inlineIfReduce"
  | some .alwaysInline => "alwaysInline"

def decInlineAttr (j : Json) : DecodeM (Option InlineAttributeKind) :=
  match j with
  | .null => return none
  | .str "inline" => return some .inline
  | .str "noinline" => return some .noinline
  | .str "macroInline" => return some .macroInline
  | .str "inlineIfReduce" => return some .inlineIfReduce
  | .str "alwaysInline" => return some .alwaysInline
  | _ => fail "InlineAttributeKind" j

def encSignature (s : Signature .impure) : Except String Json := do
  return json% {
    name: $(encName s.name),
    levelParams: $(Json.arr (s.levelParams.toArray.map encName)),
    type: $(← encType s.type),
    params: $(← encParams s.params),
    safe: $(s.safe)
  }

def decSignature (j : Json) : DecodeM (Signature .impure) := do
  return {
    name := ← decName (← field j "name")
    levelParams := (← (← getArr "levelParams" (← field j "levelParams")).mapM decName).toList
    type := ← decType (← field j "type")
    params := ← decParams (← field j "params")
    safe := ← getBool (← field j "safe")
  }

def encDecl (d : Decl .impure) : Except String Json := do
  let sig ← encSignature d.toSignature
  return sig.mergeObj <| json% {
    value: $(← encDeclValue d.value),
    recursive: $(d.recursive),
    inlineAttr: $(encInlineAttr d.inlineAttr?)
  }

def decDecl (j : Json) : DecodeM (Decl .impure) := do
  return {
    toSignature := ← decSignature j
    value := ← decDeclValue (← field j "value")
    recursive := ← getBool (← field j "recursive")
    inlineAttr? := ← decInlineAttr (← field j "inlineAttr")
  }

def encDecls (ds : Array (Decl .impure)) : Except String Json := return .arr (← ds.mapM encDecl)

def decDecls (j : Json) : DecodeM (Array (Decl .impure)) := do (← getArr "decls" j).mapM decDecl

def encNameGenerator (ngen : NameGenerator) : Json :=
  json% { namePrefix: $(encName ngen.namePrefix), idx: $(ngen.idx) }

def decNameGenerator (j : Json) : DecodeM NameGenerator := do
  return { namePrefix := ← decName (← field j "namePrefix"), idx := ← getNat (← field j "idx") }

structure ResultLayoutInfo where
  ctors : Array Name
  numObjs : Nat
  deriving Inhabited, BEq

def ResultLayoutInfo.types (layout : ResultLayoutInfo) : Array Expr :=
  (Array.replicate layout.numObjs ImpureType.tobject).push ImpureType.uint8

def encResultLayout (name : Name) (ctors : Array Name) (numObjs : Nat) : Json :=
  json% { name: $(encName name), ctors: $(Json.arr (ctors.map encName)), numObjs: $(numObjs) }

def decResultLayout (j : Json) : DecodeM (Name × ResultLayoutInfo) := do
  return (← decName (← field j "name"),
    { ctors := ← (← getArr "ctors" (← field j "ctors")).mapM decName
      numObjs := ← getNat (← field j "numObjs") })

/-!
The local context a pass invocation runs with consists of all binders of its input declarations.
Both drivers build it from `Binders.ofDecls`, using their respective `LCtx`.
-/

structure Binders (pu : Purity) where
  params : Array (Param pu) := #[]
  letDecls : Array (LetDecl pu) := #[]
  funDecls : Array (FunDecl pu) := #[]

namespace Binders

mutual

partial def addCode (b : Binders pu) : Code pu → Binders pu
  | .let decl k => { b with letDecls := b.letDecls.push decl }.addCode k
  | .letValues ps _ _ k _ => { b with params := b.params ++ ps }.addCode k
  | .fun decl k _ | .jp decl k => (b.addFunDecl decl).addCode k
  | .cases c => c.alts.foldl (init := b) fun b alt =>
    match alt with
    | .alt _ ps k _ => { b with params := b.params ++ ps }.addCode k
    | .ctorAlt _ k _ | .default k => b.addCode k
  | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) ..
  | .dec (k := k) .. | .del (k := k) .. => b.addCode k
  | .jmp .. | .return .. | .returnValues .. | .unreach .. => b

partial def addFunDecl (b : Binders pu) (decl : FunDecl pu) : Binders pu :=
  { b with params := b.params ++ decl.params, funDecls := b.funDecls.push decl }.addCode decl.value

end

def ofDecls (decls : Array (Decl pu)) : Binders pu :=
  decls.foldl (init := {}) fun b decl =>
    let b := { b with params := b.params ++ decl.params }
    match decl.value with
    | .code c => b.addCode c
    | .extern .. => b

def encode (b : Binders pu) : Json :=
  json% {
    params: $(Json.arr (b.params.map (encFVarId ·.fvarId))),
    letDecls: $(Json.arr (b.letDecls.map (encFVarId ·.fvarId))),
    funDecls: $(Json.arr (b.funDecls.map (encFVarId ·.fvarId)))
  }

end Binders

/-- Names of declarations referenced by `fap`, `pap`, `const` and `letValues` in `decls`. -/
partial def referencedDecls (decls : Array (Decl pu)) : Array Name :=
  let rec goCode (acc : Array Name) : Code pu → Array Name
    | .let decl k =>
      let acc := match decl.value with
        | .fap f .. | .pap f .. | .const f .. => if acc.contains f then acc else acc.push f
        | _ => acc
      goCode acc k
    | .letValues _ f _ k _ =>
      let acc := if acc.contains f then acc else acc.push f
      goCode acc k
    | .fun decl k _ | .jp decl k => goCode (goCode acc decl.value) k
    | .cases c => c.alts.foldl (init := acc) fun acc alt => goCode acc alt.getCode
    | .oset (k := k) .. | .uset (k := k) .. | .sset (k := k) .. | .setTag (k := k) .. | .inc (k := k) ..
    | .dec (k := k) .. | .del (k := k) .. => goCode acc k
    | .jmp .. | .return .. | .returnValues .. | .unreach .. => acc
  decls.foldl (init := decls.map (·.name)) fun acc decl =>
    match decl.value with
    | .code c => goCode acc c
    | .extern .. => acc

/--
Runs `f` on the dump path passed as a single CLI argument, or generates a fresh dump using
`Test/DiffTest/Dump.lean` into a temporary file when invoked with no arguments.
-/
def withDump (args : List String) (f : String → IO UInt32) : IO UInt32 := do
  match args with
  | [path] => f path
  | [] =>
    let (_, tmpPath) ← IO.FS.createTempFile
    let path := tmpPath.toString
    try
      let out ← IO.Process.output {
        cmd := "lake"
        args := #["env", "lean", "--run", "Verif/VerifiedLcnfImpure/Test/DiffTest/Dump.lean", path]
      }
      if out.exitCode != 0 then
        IO.eprint out.stderr
        return out.exitCode
      IO.print out.stdout
      f path
    finally
      try IO.FS.removeFile tmpPath catch _ => pure ()
  | _ =>
    IO.eprintln "usage: <entrypoint> [<dump.json>]"
    return 2

end Lean.Compiler.LCNF.Ser
