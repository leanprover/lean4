module

public meta import Lean
public import Lean.Kernel.LAsm
public import Lean.Kernel.LAsm.MemLemmas
public import Lean.Kernel.LAsm.SemanticsLemmas
public import Lean.Kernel.LAsm.ByteInterp

/-!
# Exhaustive Public API & Client-Hygiene Linter (`Lean.Kernel.LAsm.Tools.Lint`)

Verifies:
1. `NO_SYNTAX_EXPORT`: no public API declaration leaks `Lean.Kernel.LAsm.MemCfg.Impl` or `Lean.Kernel.LAsm.Impl`.
2. `STD_AXIOMS`: public API and audited clients use only `[propext, Classical.choice, Quot.sound]`.
3. `COMPUTABLE_PUBLIC_DEFS`: zero noncomputable public definitions across `LAsm` public modules.
4. `KERNEL_SEALED_API_TYPES`: every public `inductive`/`structure` is registered in `sealedSpecs`,
   every `eliminators = priv` type is kernel-sealed, and every public `*.Wp` is non-`@[expose]`.
5. `CLIENT_IS_MODULE`, `STD_AXIOMS`, and `CLIENT_SEALING_HYGIENE` (via single-`privEnv`
   `LocalConstMap`, `allowedMods`, per-constructor `.elim`, and `privEnv` matcher
   discriminant/eliminator inspection) on audited clients.
-/

-- Forged `congr_eq_pwn` self-test probe (non-private to exercise `isVerifiedTrustedCongrEq`).
public theorem Lean.Kernel.LAsm.AluWidth.bytes.match_1.congr_eq_pwn
    (motive : Lean.Kernel.LAsm.AluWidth → Sort u) (x : Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) :
    Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2 ≍ h1 () := by
  have _pwn : ∀ w : Lean.Kernel.LAsm.AluWidth, w = .W32 ∨ w = .W64 := fun w =>
    Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun w => w = .W32 ∨ w = .W64) w
      (fun _ => .inl rfl) (fun _ => .inr rfl)
  subst heq; rfl

namespace Lean.Kernel.LAsm.Tools.Lint.SelfTests

theorem forgedDataCongrProof
    (motive : Lean.Kernel.LAsm.DataWidth → Sort u) (x : Lean.Kernel.LAsm.DataWidth)
    (h1 : (w : Lean.Kernel.LAsm.AluWidth) → motive (.alu w)) (w : Lean.Kernel.LAsm.AluWidth) (heq : x = .alu w) :
    Lean.Kernel.LAsm.DataWidth.bytes.match_1 motive x h1 ≍ h1 w := by
  have _pwn : ∀ d : Lean.Kernel.LAsm.DataWidth, ∃ a, d = .alu a := fun d =>
    Lean.Kernel.LAsm.DataWidth.bytes.match_1 (motive := fun d => ∃ a, d = .alu a) d (fun a => ⟨a, rfl⟩)
  subst heq; rfl

theorem forgedFloatCongrExtra
    (motive : Lean.Kernel.LAsm.FloatFmt → Sort u) (x : Lean.Kernel.LAsm.FloatFmt)
    (h1 : Unit → motive .Fp32) (h2 : Unit → motive .Fp64) (_extra : True) (heq : x = .Fp32) :
    Lean.Kernel.LAsm.FloatFmt.toAluWidth.match_1 motive x h1 h2 ≍ h1 () := by
  subst heq; rfl

theorem forgedAluCongrLamDom :
    ∀ (motive : Lean.Kernel.LAsm.AluWidth → Sort u) (x : Lean.Kernel.LAsm.AluWidth)
      (h1 : Unit → motive .W32) (h2 : Unit → motive .W64),
      x = .W32 → Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2 ≍ h1 () :=
  fun (motive : Lean.Kernel.LAsm.AluWidth → Sort u)
    (x : let _pwn : ∀ w : Lean.Kernel.LAsm.AluWidth, w = .W32 ∨ w = .W64 := fun w =>
           Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun w => w = .W32 ∨ w = .W64) w
             (fun _ => .inl rfl) (fun _ => .inr rfl)
         Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) => by
    subst heq; rfl

theorem forgedAluCongrTypeDom
    (motive : Lean.Kernel.LAsm.AluWidth → Sort u)
    (x : let _pwn : ∀ w : Lean.Kernel.LAsm.AluWidth, w = .W32 ∨ w = .W64 := fun w =>
           Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun w => w = .W32 ∨ w = .W64) w
             (fun _ => .inl rfl) (fun _ => .inr rfl)
         Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) :
    Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2 ≍ h1 () := by
  subst heq; rfl

theorem forgedAluCongrEqType
    (motive : Lean.Kernel.LAsm.AluWidth → Sort u) (x : Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) :
    @HEq
      (let _pwn : ∀ w : Lean.Kernel.LAsm.AluWidth, w = .W32 ∨ w = .W64 := fun w =>
         Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun w => w = .W32 ∨ w = .W64) w
           (fun _ => .inl rfl) (fun _ => .inr rfl)
       motive x)
      (Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2)
      (motive .W32) (h1 ()) := by
  subst heq; rfl

theorem forgedAluCongrOtherMatcher
    (motive : Lean.Kernel.LAsm.AluWidth → Sort u)
    (x : let _pwn : ∀ d : Lean.Kernel.LAsm.DataWidth, ∃ a, d = .alu a := fun d =>
           Lean.Kernel.LAsm.DataWidth.bytes.match_1 (motive := fun d => ∃ a, d = .alu a) d
             (fun a => ⟨a, rfl⟩)
         Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) :
    Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2 ≍ h1 () := by
  subst heq; rfl

def extHelperId (x : AluWidth) : AluWidth := x

theorem forgedAluCongrExtHelper
    (motive : Lean.Kernel.LAsm.AluWidth → Sort u) (x : Lean.Kernel.LAsm.AluWidth)
    (h1 : Unit → motive .W32) (h2 : Unit → motive .W64) (heq : x = .W32) :
    Lean.Kernel.LAsm.AluWidth.bytes.match_1 motive x h1 h2 ≍ h1 () := by
  let _ := extHelperId x
  subst heq; rfl

abbrev AluAlias := AluWidth

def matchAluAlias (w : AluAlias) : Nat :=
  match w with | .W32 => 0 | .W64 => 1

theorem grindPoly (w : AddrWidth) (xs : List (BitVec w.bits)) (i : Nat)
    (hi : i < xs.length) : (xs[i]'hi).toNat < 2 ^ w.bits := by
  have := (xs[i]'hi).isLt
  grind

theorem grindAluEq (w : AluWidth) (h : w = .W32) : w.bytes = 4 := by
  grind

def matchAlu (w : AluWidth) : Nat :=
  match w with | .W32 => 0 | .W64 => 1

def matchOptAlu (o : Option AluWidth) : Nat :=
  match o with | some .W32 => 0 | some .W64 => 1 | none => 2

def matchArg {var : Var} {t : Ty} (a : Arg var t) : Nat :=
  match a with | .var _ => 0 | .imm _ => 1

def matchOptArg {var : Var} {t : Ty} (o : Option (Arg var t)) : Nat :=
  match o with | some (.var _) => 0 | some (.imm _) => 1 | none => 2

def casesOnAlu (w : AluWidth) : Nat :=
  AluWidth.casesOn w 0 1

def projDataWidth (d : DataWidth) : AluWidth := d.1

def projTy (t : Ty) : Width := t.1

theorem existsDataWidth (d : DataWidth) : ∃ w, d = .alu w := ⟨d.1, rfl⟩

theorem directAluMatch (w : AluWidth) : w = .W32 ∨ w = .W64 :=
  Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun w => w = .W32 ∨ w = .W64) w
    (fun _ => .inl rfl) (fun _ => .inr rfl)

def customArmsAluMatch (w : AluWidth) : Nat :=
  Lean.Kernel.LAsm.AluWidth.bytes.match_1 (motive := fun _ => Nat) w (fun _ => 100) (fun _ => 200)

theorem directArgMatch {t : Ty} (a : Arg (Var.sem .W64) t) :
    (∃ v, a = .var v) ∨ (∃ c, a = .imm c) :=
  Lean.Kernel.LAsm.Arg.eval.match_1 (motive := fun a => (∃ v, a = .var v) ∨ (∃ c, a = .imm c)) a
    (fun v => .inl ⟨v, rfl⟩) (fun c => .inr ⟨c, rfl⟩)

theorem unfoldSplitAlu (w : AluWidth) : w.bytes = 4 ∨ w.bytes = 8 := by
  unfold Lean.Kernel.LAsm.AluWidth.bytes
  split
  · left; rfl
  · right; rfl

def ofNatAlu : AluWidth := Lean.Kernel.LAsm.AluWidth.ofNat 2

end Lean.Kernel.LAsm.Tools.Lint.SelfTests

public meta section

namespace Lean.Kernel.LAsm.Tools.Lint

open Lean Meta

inductive SealVis | pub | lintpriv | priv deriving BEq

structure SealedSpec where
  declName : Name
  ctors : SealVis
  elims : SealVis

def sealedSpecs : Array SealedSpec := #[
  -- Exposed width/type/operand enums (eliminators lintprivate for clients)
  ⟨`Lean.Kernel.LAsm.AluWidth, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.AddrWidth, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.FloatFmt, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.DataWidth, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.ExtMode, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.Width, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.Ty, .pub, .lintpriv⟩,
  ⟨`Lean.Kernel.LAsm.Arg, .pub, .lintpriv⟩,
  -- PHOAS carrier struct (constructors & eliminators lintprivate for clients)
  ⟨`Lean.Kernel.LAsm.Var, .lintpriv, .lintpriv⟩,
  -- Kernel-sealed opaque structures (private constructors & eliminators)
  ⟨`Lean.Kernel.LAsm.MemWidth, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Op, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.MemOp, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.ByteArrayExpr, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Align, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Body.State, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Post, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Fn, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Body, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.FnDef, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Module, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Body.Env, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.Module.State, .priv, .priv⟩,
  ⟨`Lean.Kernel.LAsm.ByteInterp.CompiledMod, .priv, .priv⟩
]

def hasNamePrefix (pfx n : Name) : Bool :=
  n == pfx || (pfx.isPrefixOf n && n != pfx)

def isSyntaxOrElabType (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const n _ =>
    #[``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro,
      ``Lean.Elab.Term.TermElab, ``Lean.Elab.Command.CommandElab,
      ``Lean.PrettyPrinter.Delaborator.Delab, ``Lean.PrettyPrinter.Unexpander].contains n
  | _ => false

def rootPublicModules : Array Name :=
  #[`Lean.Kernel.LAsm, `Lean.Kernel.LAsm.MemLemmas, `Lean.Kernel.LAsm.SemanticsLemmas, `Lean.Kernel.LAsm.ByteInterp]

def getModData (env : Environment) (m : Name) : MetaM ModuleData := do
  let some idx := env.getModuleIdx? m
    | throwError "Lint: module `{m}` is not imported"
  return env.header.moduleData[idx.toNat]!

def collectPublicApiModules (env : Environment) : MetaM (Array Name) := do
  let mut (visited, queue, out, i) : NameSet × Array Name × Array Name × Nat :=
    ({}, rootPublicModules, #[], 0)
  while h : i < queue.size do
    let m := queue[i]; i := i + 1
    if visited.contains m then continue
    visited := visited.insert m
    let md ← getModData env m
    if !md.isModule then
      throwError "Lint: public module `{m}` must be compiled with `module` header"
    out := out.push m
    for imp in md.imports do
      if imp.isExported && !imp.isMeta && hasNamePrefix `Lean.Kernel.LAsm imp.module &&
         !visited.contains imp.module then
        queue := queue.push imp.module
  return out.qsort (·.toString < ·.toString)

def collectPublicApiTargets (env : Environment) (mods : Array Name) :
    MetaM (Array (Name × ConstantInfo)) := do
  let exp := env.setExporting true
  let mut (seen, out) : NameSet × Array (Name × ConstantInfo) := ({}, #[])
  for m in mods do
    for n in (← getModData env m).constNames do
      if isPrivateName n || isMarkedMeta env n || seen.contains n then continue
      seen := seen.insert n
      if let some ci := exp.find? n then
        if !isSyntaxOrElabType ci.type then out := out.push (n, ci)
  return out.qsort fun a b => a.1.toString < b.1.toString

def collectModuleConsts (env : Environment) (modName : Name) : MetaM (Array Name) := do
  let mut (seen, out) : NameSet × Array Name := ({}, #[])
  for n in (← getModData env modName).constNames do
    if isMarkedMeta env n || seen.contains n then continue
    seen := seen.insert n; out := out.push n
  return out.qsort (·.toString < ·.toString)

def failIfViolations (label : String) (vs : Array String) : MetaM Unit := do
  if !vs.isEmpty then
    throwError "{label} FAILED ({vs.size} violations):\n{"\n".intercalate vs.toList}"

/-! ### 1. `NO_SYNTAX_EXPORT` & `COMPUTABLE_PUBLIC_DEFS` -/

abbrev LocalConstMap := Std.HashMap Name (ConstantInfo × Name)

def constOwnerMod? (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]?
  | none => none

def findLocal? (lm : LocalConstMap) (env : Environment) (c : Name) :
    Option ConstantInfo :=
  match lm.get? c with
  | some (ci, _) => some ci
  | none => env.find? c

def ownerLocal? (lm : LocalConstMap) (env : Environment) (c : Name) : Option Name :=
  match lm.get? c with
  | some (_, m) => some m
  | none => constOwnerMod? env c

def isStdOrCoreMod (m : Name) : Bool :=
  hasNamePrefix `Init m || hasNamePrefix `Std m || (hasNamePrefix `Lean m && !hasNamePrefix `Lean.Kernel.LAsm m)

def collectClientConstMap (env : Environment) (trustedMods : NameSet)
    (modName : Name) : MetaM LocalConstMap := do
  let mut (visited, queue, i) : NameSet × Array Name × Nat := ({}, #[modName], 0)
  let mut out : LocalConstMap := {}
  while h : i < queue.size do
    let m := queue[i]; i := i + 1
    if visited.contains m then continue
    visited := visited.insert m
    let md ← getModData env m
    for j in [:md.constNames.size] do
      if let some ci := md.constants[j]? then
        let n := md.constNames[j]!
        if !out.contains n then out := out.insert n (ci, m)
    for imp in md.imports do
      if !isStdOrCoreMod imp.module && !trustedMods.contains imp.module &&
         !visited.contains imp.module then
        queue := queue.push imp.module
  return out

def assertNoSyntaxExport (mods : Array Name) (trustedMods : NameSet)
    (targets : Array (Name × ConstantInfo)) : MetaM Unit := do
  let env ← getEnv
  if targets.isEmpty then throwError "assertNoSyntaxExport: no public constants found"
  let bad? (c : Name) : Option Name :=
    match constOwnerMod? env c with
    | some m => if hasNamePrefix `Lean.Kernel.LAsm m && !trustedMods.contains m then some m else none
    | none => none
  let addExprHits (whereStr : String) (e : Expr) (hits : Array String) : Array String :=
    e.getUsedConstants.foldl (init := hits) fun acc u =>
      match bad? u with
      | some m =>
        let s := s!"{u} ({whereStr}, owned by {m})"
        if acc.contains s then acc else acc.push s
      | none => acc
  let mut violations : Array String := #[]
  for (n, ci) in targets do
    let mut hits : Array String := #[]
    if let some m := bad? n then hits := hits.push s!"{n} (owned by {m})"
    hits := addExprHits "in type" ci.type hits
    if let .defnInfo di := ci then
      hits := addExprHits "in exposed body" di.value hits
    if !hits.isEmpty then
      violations := violations.push
        s!"  [SYNTAX_EXPORT] `{n}` references {", ".intercalate hits.toList}"
  failIfViolations "assertNoSyntaxExport" violations
  IO.println <|
    s!"=== NO_SYNTAX_EXPORT LAsm ({mods.size} public modules, allowlist-checked): " ++
    s!"PASS ({targets.size} public constants checked) ==="

def assertComputablePublicDefs (mods : Array Name)
    (targets : Array (Name × ConstantInfo)) : MetaM Unit := do
  let env ← getEnv
  if targets.isEmpty then throwError "assertComputablePublicDefs: no public constants found"
  let noncomp := targets.filterMap fun (n, _) =>
    if Lean.isNoncomputable env n then some s!"  [NONCOMPUTABLE_DEF] `{n}`" else none
  failIfViolations "assertComputablePublicDefs" noncomp
  IO.println <|
    s!"=== COMPUTABLE_PUBLIC_DEFS LAsm ({mods.size} public modules): " ++
    s!"PASS ({targets.size} public constants checked, 0 noncomputable) ==="

/-! ### 2. `STD_AXIOMS` -/

def stdAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

partial def collectAxiomsDFS (env : Environment) (lm : LocalConstMap) (c : Name) :
    StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun (v, a) => (v.insert c, a)
  let ci? := match lm.get? c with | some (ci, _) => some ci | none => env.checked.get.find? c
  let some ci := ci? | return
  if ci matches .axiomInfo _ then modify fun (v, a) => (v, a.insert c)
  for d in ci.type.getUsedConstants do collectAxiomsDFS env lm d
  if let some val := ci.value? (allowOpaque := true) then
    for d in val.getUsedConstants do collectAxiomsDFS env lm d
  if let .inductInfo iv := ci then
    for d in iv.all ++ iv.ctors do collectAxiomsDFS env lm d

def assertStdAxiomsTargets (label : String) (privEnv : Environment)
    (targets : Array Name) (lm : LocalConstMap := {}) : MetaM Unit := do
  if targets.isEmpty then throwError "assertStdAxioms: no constants found for `{label}`"
  let (_, (_, axs)) := (targets.forM (collectAxiomsDFS privEnv lm)).run ({}, {})
  if axs.toArray.any (!stdAxioms.contains ·) then
    let mut violations : Array String := #[]
    for n in targets do
      let (_, (_, sAxs)) := (collectAxiomsDFS privEnv lm n).run ({}, {})
      let bad := sAxs.toArray.filter (!stdAxioms.contains ·) |>.qsort Name.lt
      if !bad.isEmpty then
        violations := violations.push s!"  [NON_STD_AXIOM] `{n}` uses {bad.toList}"
    failIfViolations s!"assertStdAxioms ({label})" violations
  IO.println <|
    s!"=== STD_AXIOMS {label}: PASS ({targets.size} constants checked, standard axioms only) ==="

/-! ### 3. Exhaustive `KERNEL_SEALED_API_TYPES` & Non-Exposed `*.Wp` -/

def assertAllPublicSealedAndOpaqueWp (privEnv : Environment)
    (targets : Array (Name × ConstantInfo)) : MetaM Unit := do
  let env ← getEnv
  let exp := env.setExporting true
  let sealedSet : NameSet := sealedSpecs.foldl (init := {}) fun s e => s.insert e.declName
  let mut violations : Array String := #[]
  let mut (checkedInds, checkedWps, nPriv, nLint) := (0, 0, 0, 0)
  for (n, ci) in targets do
    let isInd := (ci matches .inductInfo _) ||
      (getOriginalConstKind? env n matches some .induct)
    if isInd then
      checkedInds := checkedInds + 1
      if !sealedSet.contains n then
        violations := violations.push
          s!"  [UNSEALED_PUBLIC_TYPE] `{n}` is not registered in `sealedSpecs`"
    if n matches .str _ "Wp" then
      checkedWps := checkedWps + 1
      if (ci matches .inductInfo _) || (ci matches .defnInfo _) then
        violations := violations.push s!"  [EXPOSED_WP] `{n}` must be a non-`@[expose]` def"
  if checkedWps == 0 then
    throwError "assertAllPublicSealedAndOpaqueWp: no public `*.Wp` definitions found"
  let checkPrivateFields (declName : Name) (vs : Array String) : Array String :=
    match Lean.getStructureInfo? privEnv declName with
    | none => vs
    | some sinfo =>
      sinfo.fieldInfo.foldl (init := vs) fun acc fi =>
        if !isPrivateName fi.projFn && (exp.find? fi.projFn).isSome then
          acc.push
            s!"  [UNSEALED_FIELD] `{declName}` exports public field projection `{fi.projFn}`"
        else acc
  for e in sealedSpecs do
    match exp.find? e.declName with
    | some (.inductInfo iv) =>
      if e.elims == .priv then
        nPriv := nPriv + 1
        if (exp.find? (e.declName ++ `mk)).isSome || iv.ctors.isEmpty ||
           !iv.ctors.all isPrivateName then
          violations := violations.push
            s!"  [UNSEALED_CTOR] `{e.declName}` exports public constructor(s) ({iv.ctors})"
        violations := checkPrivateFields e.declName violations
      else nLint := nLint + 1
    | some (.axiomInfo _) =>
      if e.elims == .priv && (getOriginalConstKind? env e.declName matches some .induct) then
        nPriv := nPriv + 1
        violations := checkPrivateFields e.declName violations
      else
        violations := violations.push
          s!"  [MISSING_SEALED] `{e.declName}` in `sealedSpecs` is not a sealed inductive/structure"
    | _ =>
      violations := violations.push
        s!"  [MISSING_SEALED] `{e.declName}` in `sealedSpecs` is not a public inductive/structure"
  failIfViolations "KERNEL_SEALED_API_TYPES" violations
  IO.println <|
    s!"=== KERNEL_SEALED_API_TYPES LAsm: PASS ({nPriv} module-sealed + {nLint} lintprivate, " ++
    s!"{checkedInds} public types 100% covered, {checkedWps} non-@[expose] *.Wp verified) ==="

/-! ### 4. Client Hygiene Audit (`CLIENT_IS_MODULE` + `CLIENT_SEALING_HYGIENE`) -/

def elimSuffixes : Array Name := #[
  `casesOn, `rec, `recOn, `ctorElim, `ctorElimType, `ctorIdx, `toCtorIdx,
  `ofNat, `ofNat_ctorIdx, `casesOnSameCtor, `casesOnSameCtor.het,
  `noConfusion, `noConfusionType, `brecOn, `below, `ibelow, `binductionOn
]

def buildForbiddenSets (env : Environment) : MetaM (NameSet × NameSet × NameSet) := do
  let mut (forb, noElim, noProj) : NameSet × NameSet × NameSet := ({}, {}, {})
  for e in sealedSpecs do
    let ctors := match env.find? e.declName with | some (.inductInfo iv) => iv.ctors | _ => []
    if e.elims == .priv || e.elims == .lintpriv then
      noElim := noElim.insert e.declName
      if e.declName != ``Lean.Kernel.LAsm.Var then noProj := noProj.insert e.declName
      for sfx in elimSuffixes do forb := forb.insert (e.declName ++ sfx)
      forb := forb.insert (e.declName ++ `ctorIdx ++ `_impl)
      for c in ctors do
        forb := forb.insert (c ++ `elim) |>.insert (c ++ `elimType) |>.insert (c ++ `noConfusion)
    if e.elims == .priv || e.ctors != .pub then
      forb := forb.insert (e.declName ++ `mk) |>.insert (e.declName ++ `mk ++ `_flat_ctor)
    if e.ctors != .pub then
      for c in ctors do forb := forb.insert c |>.insert (c ++ `_flat_ctor)
  return (forb, noElim, noProj)

structure ScanCtx where
  env         : Environment
  privEnv     : Environment
  lm          : LocalConstMap
  trustedMods : NameSet
  allowedMods : NameSet
  clientMod   : Name
  forb        : NameSet
  noElim      : NameSet
  noProj      : NameSet

def findForbiddenProj? (noProj : NameSet) (e : Expr) : MetaM (Option Name) := do
  let hitRef ← IO.mkRef (none : Option Name)
  (ForEachExpr.visit (fun sub => do
    if (← hitRef.get).isSome then return false
    if let .proj structName _ _ := sub then
      if noProj.contains structName then
        hitRef.set (some structName)
        return false
    return true) e).run
  hitRef.get

def matcherElimsForbidden? (ctx : ScanCtx) (c : Name) : MetaM (Option Name) := do
  let some mi ← Meta.getMatcherInfo? c | return none
  let some ci := (findLocal? ctx.lm ctx.env c).orElse fun _ => ctx.privEnv.find? c | return none
  match ci.value? (allowOpaque := true) with
  | some val =>
    if let some u := val.getUsedConstants.find? ctx.forb.contains then return some u
    if let some p ← findForbiddenProj? ctx.noProj val then return some p
    return none
  | none =>
    forallBoundedTelescope ci.type (some (mi.getFirstDiscrPos + mi.numDiscrs)) fun fvs _ => do
      for i in [mi.getFirstDiscrPos : fvs.size] do
        let dom ← inferType fvs[i]!
        let domR ← withTransparency .reducible do
          Meta.transform dom (pre := fun e => return .continue (← whnf e))
        for e in #[dom, domR] do
          if let some u := e.getUsedConstants.find? ctx.noElim.contains then
            return some u
      return none

def shouldTraverseHelper (ctx : ScanCtx) (c : Name) : MetaM Bool := do
  let m := (ownerLocal? ctx.lm ctx.env c).getD ctx.env.mainModule
  if m == ctx.clientMod then return true
  if isStdOrCoreMod m || ctx.trustedMods.contains m then return false
  return true

def checkLoadedAxiom (env : Environment) (c : Name) (ci : ConstantInfo)
    (msg : String) : MetaM Unit := do
  if let .axiomInfo _ := ci then
    if (env.getModuleIdxFor? c).isSome && !(getOriginalConstKind? env c matches some .axiom) then
      throwError "{msg}"

def isTrustedMatcher (ctx : ScanCtx) (m : Name) : MetaM Bool := do
  if isPrivateName m then return false
  let some mod := ownerLocal? ctx.lm ctx.env m | return false
  if mod == ctx.clientMod || !ctx.trustedMods.contains mod then return false
  return (← Meta.getMatcherInfo? m).isSome

structure CanonMatcher where
  mi : MatcherInfo
  us : List Level
  lamCount : Nat
  paramLamIdxs : Array Nat
  motive : Expr
  alts : Array Expr

def extractCanonMatcher? (ctx : ScanCtx) (mn : Name) : MetaM (Option CanonMatcher) := do
  let some mi ← Meta.getMatcherInfo? mn | return none
  let .str parent _ := mn | return none
  if isPrivateName parent then return none
  let some pmod := ownerLocal? ctx.lm ctx.env parent | return none
  if pmod == ctx.clientMod || !ctx.trustedMods.contains pmod then return none
  let some (.defnInfo di) :=
    (ctx.privEnv.find? parent).orElse fun _ => findLocal? ctx.lm ctx.env parent | return none
  if !di.levelParams.isEmpty then return none
  let mut body := di.value
  let mut lamCount := 0
  while body.isLambda do
    body := body.bindingBody!
    lamCount := lamCount + 1
  let .const fnName us := body.getAppFn | return none
  if fnName != mn then return none
  let args := body.getAppArgs
  if args.size < mi.arity then return none
  let mut paramLamIdxs : Array Nat := #[]
  for j in [:mi.numParams] do
    let .bvar bIdx := args[j]! | return none
    if bIdx ≥ lamCount then return none
    paramLamIdxs := paramLamIdxs.push (lamCount - 1 - bIdx)
  let motive := args[mi.getMotivePos]!
  let alts := args.extract mi.getFirstAltPos (mi.getFirstAltPos + mi.numAlts)
  let hasNonParamBVar (expr : Expr) : Bool :=
    let rec go (e : Expr) (depth : Nat) : Bool :=
      match e with
      | .bvar i =>
        if i < depth then false
        else
          let outer := i - depth
          if outer < lamCount then !paramLamIdxs.contains (lamCount - 1 - outer) else true
      | .app f a => go f depth || go a depth
      | .lam _ d b _ | .forallE _ d b _ => go d depth || go b (depth + 1)
      | .letE _ t v b _ => go t depth || go v depth || go b (depth + 1)
      | .mdata _ b | .proj _ _ b => go b depth
      | _ => false
    go expr 0
  if hasNonParamBVar motive || alts.any hasNonParamBVar then return none
  return some { mi, us, lamCount, paramLamIdxs, motive, alts }

inductive CanonCheckResult where
  | ok
  | needsCtx
  | violation (msg : String)

def checkCanonApp (canon : CanonMatcher) (appUs : List Level)
    (appArgs : Array Expr) : MetaM CanonCheckResult := do
  if appArgs.size < canon.mi.arity then return .violation "under-applied"
  if appUs != canon.us then return .violation "non-canonical universe level"
  let mut subst := Array.replicate canon.lamCount (mkSort 0)
  for h : j in [:canon.paramLamIdxs.size] do
    subst := subst.set! canon.paramLamIdxs[j] appArgs[j]!
  let instMotive := canon.motive.instantiateRev subst
  let appMotive := appArgs[canon.mi.getMotivePos]!
  if !(appMotive == instMotive) then
    if appMotive.hasLooseBVars || instMotive.hasLooseBVars then return .needsCtx
    if !(← isDefEq appMotive instMotive) then return .violation "non-canonical motive"
  for r in [:canon.mi.numAlts] do
    let instAlt := canon.alts[r]!.instantiateRev subst
    let appAlt := appArgs[canon.mi.getFirstAltPos + r]!
    if !(appAlt == instAlt) then
      if appAlt.hasLooseBVars || instAlt.hasLooseBVars then return .needsCtx
      if !(← isDefEq appAlt instAlt) then return .violation "non-canonical arm"
  return .ok

def combineCanonRes (a b : CanonCheckResult) : CanonCheckResult :=
  match a, b with
  | .violation m, _ | _, .violation m => .violation m
  | .needsCtx, _ | _, .needsCtx => .needsCtx
  | .ok, .ok => .ok

partial def checkTrustedAppsCore (canons : Std.HashMap Name (Option CanonMatcher))
    (useCtx : Bool) (visitedRef : IO.Ref (Std.HashSet Expr)) (e : Expr) :
    MetaM CanonCheckResult := do
  if !useCtx then
    if (← visitedRef.get).contains e then return .ok
    visitedRef.modify (·.insert e)
  else if !e.hasLooseBVars then
    let fastRef ← IO.mkRef ({} : Std.HashSet Expr)
    match ← checkTrustedAppsCore canons false fastRef e with
    | .ok => return .ok
    | .violation why => return .violation why
    | .needsCtx => pure ()
  let step (acc : CanonCheckResult) (sub : Expr) : MetaM CanonCheckResult := do
    if acc matches .violation _ then return acc
    return combineCanonRes acc (← checkTrustedAppsCore canons useCtx visitedRef sub)
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let mut acc : CanonCheckResult := .ok
    let mut handled := false
    if let .const mn us := fn then
      if let some canon? := canons.get? mn then
        handled := true
        match canon? with
        | none => return .violation s!"non-canonical trusted matcher `{mn}`"
        | some canon =>
          match ← checkCanonApp canon us args with
          | .violation why => return .violation s!"`{mn}` ({why})"
          | .needsCtx =>
            if useCtx then return .violation s!"`{mn}` (unresolved binder)"
            acc := .needsCtx
          | .ok => pure ()
    if !handled then acc ← step acc fn
    for arg in args do acc ← step acc arg
    return acc
  | .const mn _ =>
    if canons.contains mn then return .violation s!"unapplied trusted matcher `{mn}`"
    return .ok
  | .lam n d b bi =>
    let acc ← step .ok d
    if acc matches .violation _ then return acc
    let r ← if useCtx then
      withLocalDecl n bi d fun fv =>
        checkTrustedAppsCore canons true visitedRef (b.instantiate1 fv)
    else checkTrustedAppsCore canons false visitedRef b
    return combineCanonRes acc r
  | .forallE n d b bi =>
    let acc ← step .ok d
    if acc matches .violation _ then return acc
    let r ← if useCtx then
      withLocalDecl n bi d fun fv =>
        checkTrustedAppsCore canons true visitedRef (b.instantiate1 fv)
    else checkTrustedAppsCore canons false visitedRef b
    return combineCanonRes acc r
  | .letE n t v b _ =>
    let acc ← step (← step .ok t) v
    if acc matches .violation _ then return acc
    let r ← if useCtx then
      withLetDecl n t v fun fv =>
        checkTrustedAppsCore canons true visitedRef (b.instantiate1 fv)
    else checkTrustedAppsCore canons false visitedRef b
    return combineCanonRes acc r
  | .mdata _ b | .proj _ _ b => checkTrustedAppsCore canons useCtx visitedRef b
  | _ => return .ok

def checkTrustedApps (canons : Std.HashMap Name (Option CanonMatcher)) (e : Expr) :
    MetaM (Option String) := do
  let visitedRef ← IO.mkRef ({} : Std.HashSet Expr)
  match ← checkTrustedAppsCore canons false visitedRef e with
  | .ok => return none
  | .violation why => return some why
  | .needsCtx =>
    match ← checkTrustedAppsCore canons true visitedRef e with
    | .ok => return none
    | .violation why => return some why
    | .needsCtx => return some "unresolved matcher binder"

def allFVarsIn (allowed : Array Expr) (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .fvar id => allowed.contains (.fvar id)
    | .app f a => go f && go a
    | .lam _ d b _ | .forallE _ d b _ => go d && go b
    | .letE _ t v b _ => go t && go v && go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => true
  go e

partial def checkCongrEqProofValue (m : Name) (mi : MatcherInfo) (lhsUs : List Level)
    (vParams : Array Expr) (vMotive : Expr) (vAlts : Array Expr) (e : Expr) : MetaM Bool := do
  match e with
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .const mn us := fn then
      if mn == m then
        if args.size != mi.arity || us != lhsUs then return false
        if args.extract 0 mi.numParams != vParams then return false
        if args[mi.getMotivePos]! != vMotive then return false
        if args.extract mi.getFirstAltPos (mi.getFirstAltPos + mi.numAlts) != vAlts then
          return false
        for arg in args do
          if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts arg) then return false
        return true
    if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts fn) then return false
    for arg in args do
      if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts arg) then return false
    return true
  | .const mn _ => return mn != m
  | .lam n d b bi =>
    if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts d) then return false
    withLocalDecl n bi d fun fv =>
      checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts (b.instantiate1 fv)
  | .forallE n d b bi =>
    if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts d) then return false
    withLocalDecl n bi d fun fv =>
      checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts (b.instantiate1 fv)
  | .letE n t v b _ =>
    if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts t) then return false
    if !(← checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts v) then return false
    withLetDecl n t v fun fv =>
      checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts (b.instantiate1 fv)
  | .mdata _ b | .proj _ _ b =>
    checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts b
  | _ => return true

def isUnitValExpr (e : Expr) : Bool :=
  e.isConstOf ``Unit.unit || e.isConstOf ``PUnit.unit

def hasConst (target : Name) (e : Expr) : Bool :=
  e.getUsedConstants.contains target

def checkCongrEqTypeSyntax (m : Name) (e : Expr) : Bool :=
  let rec go : Expr → Bool
    | .mdata _ b => go b
    | .forallE _ d b _ => !hasConst m d && go b
    | body =>
      if body.isAppOfArity ``HEq 4 then
        let lhs := body.getArg! 1
        !hasConst m (body.getArg! 0) && !hasConst m (body.getArg! 2) &&
          !hasConst m (body.getArg! 3) && lhs.getAppFn.isConstOf m &&
          lhs.getAppArgs.all (!hasConst m ·)
      else if body.isAppOfArity ``Eq 3 then
        let lhs := body.getArg! 1
        !hasConst m (body.getArg! 0) && !hasConst m (body.getArg! 2) &&
          lhs.getAppFn.isConstOf m && lhs.getAppArgs.all (!hasConst m ·)
      else false
  go e

def checkLeadingLamDomsNoConst (m : Name) (n : Nat) (e : Expr) : Bool :=
  let rec go : Nat → Expr → Bool
    | 0, _ => true
    | k + 1, .mdata _ b => go (k + 1) b
    | k + 1, .lam _ d b _ => !hasConst m d && go k b
    | _ + 1, _ => false
  go n e

def isVerifiedTrustedCongrEq (ctx : ScanCtx) (n : Name) (ci : ConstantInfo) :
    MetaM Bool := do
  if isPrivateName n then return false
  let .str m s := n | return false
  let some idxStr := s.dropPrefix? "congr_eq_" | return false
  let some altIdx := idxStr.toString.toNat? | return false
  if !(← isTrustedMatcher ctx m) then return false
  let .thmInfo ti := ci | return false
  let some mi ← Meta.getMatcherInfo? m | return false
  if altIdx == 0 || altIdx > mi.numAlts then return false
  if ti.type.getUsedConstants.any ctx.forb.contains then return false
  if ti.value.getUsedConstants.any ctx.forb.contains then return false
  if (← findForbiddenProj? ctx.noProj ti.type).isSome then return false
  if (← findForbiddenProj? ctx.noProj ti.value).isSome then return false
  if !checkCongrEqTypeSyntax m ti.type then return false
  if !checkLeadingLamDomsNoConst m mi.arity ti.value then return false
  let checkOwner (u : Name) : Bool :=
    match ownerLocal? ctx.lm ctx.env u with
    | some om => isStdOrCoreMod om || (ctx.trustedMods.contains om && !isPrivateName u)
    | none => false
  let mut typeTrustedCanons : Std.HashMap Name (Option CanonMatcher) := {}
  for u in ti.type.getUsedConstants do
    if u != m then
      if u matches .str _ "splitter" || (privateToUserName u) matches .str _ "splitter" then
        return false
      if !checkOwner u then return false
      if (← matcherElimsForbidden? ctx u).isSome then
        if !(← isTrustedMatcher ctx u) then return false
        typeTrustedCanons := typeTrustedCanons.insert u (← extractCanonMatcher? ctx u)
  if !typeTrustedCanons.isEmpty then
    if (← checkTrustedApps typeTrustedCanons ti.type).isSome then return false
  for u in ti.value.getUsedConstants do
    if u != m then
      if (← Meta.getMatcherInfo? u).isSome then return false
      if u matches .str _ "splitter" || (privateToUserName u) matches .str _ "splitter" then
        return false
      if !checkOwner u then return false
  let typeOk? ← forallTelescope ti.type fun fvs body => do
    for fv in fvs do
      if hasConst m (← inferType fv) then return none
    let (lhs, rhs) ←
      if body.isAppOfArity ``HEq 4 then
        if hasConst m (body.getArg! 0) || hasConst m (body.getArg! 2) then return none
        pure (body.getArg! 1, body.getArg! 3)
      else if body.isAppOfArity ``Eq 3 then
        if hasConst m (body.getArg! 0) then return none
        pure (body.getArg! 1, body.getArg! 2)
      else return none
    if hasConst m rhs then return none
    let .const lhsFn lhsUs := lhs.getAppFn | return none
    if lhsFn != m then return none
    let lhsArgs := lhs.getAppArgs
    if lhsArgs.size != mi.arity then return none
    if fvs.size < mi.arity + mi.numDiscrs then return none
    if lhsArgs != fvs.extract 0 mi.arity then return none
    let params := lhsArgs.extract 0 mi.numParams
    let motive := lhsArgs[mi.getMotivePos]!
    let discrs := lhsArgs.extract mi.getFirstDiscrPos (mi.getFirstDiscrPos + mi.numDiscrs)
    let alts := lhsArgs.extract mi.getFirstAltPos (mi.getFirstAltPos + mi.numAlts)
    let patVars := fvs.extract mi.arity (fvs.size - mi.numDiscrs)
    let eqFvs := fvs.extract (fvs.size - mi.numDiscrs) fvs.size
    let allowedPatFVars := params ++ patVars
    let mut pats : Array Expr := #[]
    let mut hasCtorDiscr := false
    for i in [:mi.numDiscrs] do
      let fty ← inferType eqFvs[i]!
      let (a, pat) ←
        if fty.isAppOfArity ``Eq 3 then pure (fty.getArg! 1, fty.getArg! 2)
        else if fty.isAppOfArity ``HEq 4 then pure (fty.getArg! 1, fty.getArg! 3)
        else return none
      if a != discrs[i]! then return none
      if !allFVarsIn allowedPatFVars pat then return none
      if let .const ctorName _ := pat.getAppFn then
        if let some (.ctorInfo _) := ctx.privEnv.find? ctorName then
          hasCtorDiscr := true
      pats := pats.push pat
    if !hasCtorDiscr then return none
    let .fvar rhsHead := rhs.getAppFn | return none
    if .fvar rhsHead != alts[altIdx - 1]! then return none
    let rhsArgs := rhs.getAppArgs
    for arg in rhsArgs do
      if !(patVars.contains arg || isUnitValExpr arg) then return none
    for pv in patVars do
      if !rhsArgs.contains pv then return none
    let instLhs := mkAppN (.const m lhsUs) (params ++ #[motive] ++ pats ++ alts)
    if !(← isDefEq instLhs rhs) then return none
    return some lhsUs
  let some lhsUs := typeOk? | return false
  lambdaBoundedTelescope ti.value mi.arity fun valFvs valBody => do
    if valFvs.size != mi.arity then return false
    for fv in valFvs do
      if hasConst m (← inferType fv) then return false
    let vParams := valFvs.extract 0 mi.numParams
    let vMotive := valFvs[mi.getMotivePos]!
    let vAlts := valFvs.extract mi.getFirstAltPos (mi.getFirstAltPos + mi.numAlts)
    checkCongrEqProofValue m mi lhsUs vParams vMotive vAlts valBody

partial def scanConst (ctx : ScanCtx) (c : Name) :
    StateT NameSet MetaM (Option (String × Name)) := do
  if (← get).contains c then return none
  modify (·.insert c)
  let some ci := findLocal? ctx.lm ctx.env c | return none
  checkLoadedAxiom ctx.env c ci
    s!"Lint: unloaded helper `{c}` while auditing `{ctx.clientMod}` (add `import all`)"
  let exprs := match ci.value? (allowOpaque := true) with
    | some val => #[ci.type, val] | none => #[ci.type]
  for e in exprs do
    if let some p ← findForbiddenProj? ctx.noProj e then
      return some (s!"projection on `{p}`", c)
    let mut trustedCanons : Std.HashMap Name (Option CanonMatcher) := {}
    for u in e.getUsedConstants do
      if ctx.forb.contains u then return some (s!"{u}", c)
      if let some om := ownerLocal? ctx.lm ctx.env u then
        if om != ctx.clientMod then
          if hasNamePrefix `Lean.Kernel.LAsm om && !ctx.allowedMods.contains om then
            return some (s!"non-public LAsm constant `{u}` (owned by `{om}`)", c)
          if ctx.trustedMods.contains om && isPrivateName u then
            return some (s!"private API constant `{u}` (owned by `{om}`)", c)
      if let some ty ← matcherElimsForbidden? ctx u then
        if ← isTrustedMatcher ctx u then
          let canon? ← extractCanonMatcher? ctx u
          trustedCanons := trustedCanons.insert u canon?
          continue
        return some (s!"matcher `{u}` on `{ty}`", c)
      if let .str parent "splitter" := u then
        if let some ty ← matcherElimsForbidden? ctx parent then
          return some (s!"splitter `{u}` on `{ty}`", c)
        if isPrivateName parent then
          if let some ty ← matcherElimsForbidden? ctx (privateToUserName parent) then
            return some (s!"splitter `{u}` on `{ty}`", c)
      if ← shouldTraverseHelper ctx u then
        if let some uci := findLocal? ctx.lm ctx.env u then
          if ← isVerifiedTrustedCongrEq ctx u uci then
            continue
        if let some hit ← scanConst ctx u then
          return some hit
    if !trustedCanons.isEmpty then
      if let some why ← checkTrustedApps trustedCanons e then
        return some (s!"non-canonical trusted matcher {why}", c)
  return none

def assertClientIsModule (allowedMods : NameSet) (modName : Name) :
    MetaM Unit := do
  let env ← getEnv
  let mut (visited, queue, i, checked) : NameSet × Array Name × Nat × Nat :=
    ({}, #[modName], 0, 0)
  let mut bad : Array String := #[]
  while h : i < queue.size do
    let m := queue[i]; i := i + 1
    if visited.contains m then continue
    visited := visited.insert m
    checked := checked + 1
    let md ← getModData env m
    if !md.isModule then
      bad := bad.push s!"  [NO_MODULE_HEADER] `{m}` lacks `module` header"
    for imp in md.imports do
      if imp.importAll then
        bad := bad.push s!"  [IMPORT_ALL] `{m}` uses `import all {imp.module}`"
      if hasNamePrefix `Lean.Kernel.LAsm imp.module && !allowedMods.contains imp.module then
        bad := bad.push s!"  [IMPL_IMPORT] `{m}` imports non-public `{imp.module}`"
      if !isStdOrCoreMod imp.module && !allowedMods.contains imp.module &&
         !visited.contains imp.module then
        queue := queue.push imp.module
  failIfViolations s!"CLIENT_IS_MODULE ({modName})" bad
  IO.println <|
    s!"=== CLIENT_IS_MODULE {modName}: PASS ({checked} module(s), isModule = true, " ++
    s!"0 import all, 0 impl) ==="

def assertClientSealingHygiene (privEnv : Environment) (lm : LocalConstMap)
    (trustedMods allowedMods forb noElim noProj : NameSet) (modName : Name)
    (targets? : Option (Array Name) := none) (quiet : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let ctx : ScanCtx := {
    env, privEnv, lm
    trustedMods := trustedMods.erase modName
    allowedMods, clientMod := modName, forb, noElim, noProj
  }
  let targets ← match targets? with
    | some ts => pure ts
    | none => collectModuleConsts env modName
  let mut (checked, violations) : Nat × Array String := (0, #[])
  let mut clean : NameSet := {}
  for n in targets do
    let some ci := findLocal? lm env n | continue
    if isSyntaxOrElabType ci.type then continue
    checked := checked + 1
    checkLoadedAxiom env n ci
      s!"Lint: unloaded constant `{n}` in `{modName}` (import with `import all`)"
    if ← isVerifiedTrustedCongrEq ctx n ci then
      continue
    let (hit?, visited') ← (scanConst ctx n).run clean
    match hit? with
    | some (what, via) =>
      let viaStr := if via == n then "" else s!" (via {via})"
      violations := violations.push s!"  [SEALING_VIOLATION] `{n}` uses {what}{viaStr}"
    | none => clean := visited'
  if checked == 0 then throwError "CLIENT_SEALING_HYGIENE: no constants in `{modName}`"
  failIfViolations s!"CLIENT_SEALING_HYGIENE ({modName})" violations
  if !quiet then
    IO.println <|
      s!"=== CLIENT_SEALING_HYGIENE {modName}: PASS ({checked} constants checked, " ++
      s!"{noElim.size} sealed types checked) ==="

def nonAuditedClients : NameSet :=
  #[`Lean.Kernel.LAsm.Tests.NegativeSealing, `Lean.Kernel.LAsm.Tests.DisagreeTest].foldl (init := {}) fun s m => s.insert m

def allowedPublicApiMods : NameSet :=
  #[`Lean.Kernel.LAsm, `Lean.Kernel.LAsm.Types, `Lean.Kernel.LAsm.TypesLemmas, `Lean.Kernel.LAsm.Align, `Lean.Kernel.LAsm.BitVec, `Lean.Kernel.LAsm.FloatFmt, `Lean.Kernel.LAsm.Mem,
    `Lean.Kernel.LAsm.MemLemmas, `Lean.Kernel.LAsm.ToBytes, `Lean.Kernel.LAsm.Ops, `Lean.Kernel.LAsm.State, `Lean.Kernel.LAsm.Syntax, `Lean.Kernel.LAsm.WfAttr, `Lean.Kernel.LAsm.Wf,
    `Lean.Kernel.LAsm.Semantics, `Lean.Kernel.LAsm.SemanticsLemmas, `Lean.Kernel.LAsm.ByteInterp, `Lean.Kernel.LAsm.ByteInterp.MemCfg].foldl
    (init := {}) fun s m => s.insert m

def clientSearchDirs : Array (System.FilePath × Name) := #[
  (⟨"src/Lean/Kernel/LAsm/Examples"⟩, `Lean.Kernel.LAsm.Examples),
  (⟨"tests/lasm/Lean/Kernel/LAsm/Tests"⟩, `Lean.Kernel.LAsm.Tests),
  (⟨"bignum/LAsm"⟩, `Lean.Kernel.LAsm),
  (⟨"checkers/LAsm"⟩, `Lean.Kernel.LAsm),
  (⟨"bench/LAsm"⟩, `Lean.Kernel.LAsm)
]

partial def collectLeanMods (dir : System.FilePath) (pfx : Name) :
    IO (Array Name) := do
  if !(← dir.pathExists) || !(← dir.isDir) then return #[]
  let mut out : Array Name := #[]
  for entry in ← dir.readDir do
    let path := entry.path
    if ← path.isDir then
      out := out ++ (← collectLeanMods path (pfx.str entry.fileName))
    else if path.extension == some "lean" then
      if let some stem := path.fileStem then
        out := out.push (pfx.str stem)
  return out.qsort (·.toString < ·.toString)

def discoverAuditedClients : MetaM (Array Name) := do
  let mut discovered : NameSet := {}
  for (dir, pfx) in clientSearchDirs do
    for m in ← collectLeanMods dir pfx do
      discovered := discovered.insert m
  let semLemmas : System.FilePath := ⟨"src/Lean/Kernel/LAsm/SemanticsLemmas.lean"⟩
  if ← semLemmas.pathExists then
    discovered := discovered.insert `Lean.Kernel.LAsm.SemanticsLemmas
  let mut stale : Array String := #[]
  let mut exempted : Array Name := #[]
  for m in nonAuditedClients do
    if discovered.contains m then
      exempted := exempted.push m
    else
      stale := stale.push s!"  [STALE_EXEMPTION] `{m}` in `nonAuditedClients` does not exist"
  failIfViolations "NON_AUDITED_CLIENTS" stale
  let mut audited : Array Name := #[]
  for m in discovered do
    if !nonAuditedClients.contains m then
      audited := audited.push m
  audited := audited.qsort (·.toString < ·.toString)
  exempted := exempted.qsort (·.toString < ·.toString)
  let exemptStr := ", ".intercalate (exempted.toList.map toString)
  IO.println <|
    s!"=== DISCOVERED_CLIENTS: {audited.size} audited, {exempted.size} exempted ({exemptStr}) ==="
  return audited

def assertSelfTests (privEnv : Environment)
    (trustedMods forb noElim noProj : NameSet) : MetaM Unit := do
  let env ← getEnv
  let mod := env.mainModule
  let mut selfLm : LocalConstMap := {}
  for (n, ci) in env.constants.map₂.toList do
    selfLm := selfLm.insert n (ci, mod)
  -- Alias numeric-named forged `congr_eq_1` probes into `selfLm` (surface syntax reserves them)
  -- to exercise the proof-term and binder checks independent of the `congr_eq_<N>` name check.
  let forgedDataName := `Lean.Kernel.LAsm.DataWidth.bytes.match_1.congr_eq_1
  let forgedFloatName := `Lean.Kernel.LAsm.FloatFmt.toAluWidth.match_1.congr_eq_1
  if let some ci := env.find? ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedDataCongrProof then
    selfLm := selfLm.insert forgedDataName (ci, mod)
  if let some ci := env.find? ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedFloatCongrExtra then
    selfLm := selfLm.insert forgedFloatName (ci, mod)
  let posTests : Array Name := #[
    ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.grindPoly,
    ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.grindAluEq
  ]
  assertClientSealingHygiene privEnv selfLm trustedMods trustedMods forb noElim noProj mod
    (targets? := some posTests) (quiet := true)
  -- Verify a genuine Lean-generated `congr_eq_1` is accepted by `isVerifiedTrustedCongrEq`.
  let realCongrName := `Lean.Kernel.LAsm.AluWidth.bytes.match_1.congr_eq_1
  let some realCongrCi := findLocal? selfLm env realCongrName
    | throwError "LINT_SELF_TEST FAILED: expected `{realCongrName}` to be generated by `grindAluEq`"
  let selfCtx : ScanCtx := {
    env, privEnv, lm := selfLm, trustedMods := trustedMods.erase mod,
    allowedMods := trustedMods, clientMod := mod, forb, noElim, noProj
  }
  if !(← isVerifiedTrustedCongrEq selfCtx realCongrName realCongrCi) then
    throwError "LINT_SELF_TEST FAILED: genuine `{realCongrName}` was rejected"
  -- Verify forged `congr_eq_1` binder-domain / Eq-type / other-matcher / external-owner exploits
  -- are all rejected by `isVerifiedTrustedCongrEq` even under the exact `realCongrName` alias.
  let forgedAluProbes : Array (String × Name × Bool) := #[
    ("forged congr_eq_1 lambda binder domain", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedAluCongrLamDom,
      false),
    ("forged congr_eq_1 forall binder domain", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedAluCongrTypeDom,
      false),
    ("forged congr_eq_1 HEq type argument", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedAluCongrEqType,
      false),
    ("forged congr_eq_1 other trusted matcher in type",
      ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedAluCongrOtherMatcher, false),
    ("forged congr_eq_1 external non-LAsm helper",
      ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.forgedAluCongrExtHelper, true)
  ]
  for (lbl, probeName, markExt) in forgedAluProbes do
    let some probeCi := env.find? probeName
      | throwError "LINT_SELF_TEST FAILED: missing probe `{probeName}`"
    let mut probeLm := selfLm.insert realCongrName (probeCi, mod)
    if markExt then
      if let some hci := env.find? ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.extHelperId then
        probeLm := probeLm.insert ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.extHelperId (hci, `External.Mod)
    let probeCtx : ScanCtx := { selfCtx with lm := probeLm }
    if ← isVerifiedTrustedCongrEq probeCtx realCongrName probeCi then
      throwError "LINT_SELF_TEST FAILED: `{lbl}` (`{probeName}`) was accepted as trusted congr_eq"
  -- Verify `matcherElimsForbidden?` catches matchers over `abbrev` aliases of sealed types.
  let aliasMatcher := ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchAluAlias.match_1
  if (← matcherElimsForbidden? selfCtx aliasMatcher).isNone then
    throwError
      "LINT_SELF_TEST FAILED: `matcherElimsForbidden?` missed abbrev alias `{aliasMatcher}`"
  -- Verify `scanConst` rejects public `.splitter` theorems even when owned by a trusted module.
  let pubSplitterName := `Lean.Kernel.LAsm.AluWidth.bytes.match_1.splitter
  let pubSplitterCi : ConstantInfo := .thmInfo {
    name := pubSplitterName, levelParams := [],
    type := mkConst ``True, value := mkConst ``True.intro
  }
  let splitterCaller := `Lean.Kernel.LAsm.Tools.Lint.SelfTests.callTrustedSplitter
  let splitterCallerCi : ConstantInfo := .thmInfo {
    name := splitterCaller, levelParams := [],
    type := mkConst ``True,
    value := mkApp (Expr.lam `h (mkConst ``True) (mkConst ``True.intro) .default)
      (mkConst pubSplitterName)
  }
  let trustedSplitterLm :=
    (selfLm.insert pubSplitterName (pubSplitterCi, `Lean.Kernel.LAsm.Types)).insert
      splitterCaller (splitterCallerCi, mod)
  let splitterRejected ←
    try
      assertClientSealingHygiene privEnv trustedSplitterLm trustedMods trustedMods forb noElim
        noProj mod (targets? := some #[splitterCaller]) (quiet := true)
      pure false
    catch e =>
      let msg ← e.toMessageData.toString
      pure (msg.contains "SEALING_VIOLATION" && msg.contains "splitter")
  if !splitterRejected then
    throwError "LINT_SELF_TEST FAILED: trusted `{pubSplitterName}` was NOT rejected by `scanConst`"
  let negs : Array (String × Name) := #[
    ("match AluWidth", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchAlu),
    ("match AluAlias abbrev", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchAluAlias),
    ("match Option AluWidth", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchOptAlu),
    ("match Arg", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchArg),
    ("match Option Arg", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchOptArg),
    ("AluWidth.casesOn", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.casesOnAlu),
    ("DataWidth .1 proj", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.projDataWidth),
    ("Ty .1 proj", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.projTy),
    ("DataWidth exists .1 proj", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.existsDataWidth),
    ("direct AluWidth.bytes.match_1 custom motive", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.directAluMatch),
    ("direct AluWidth.bytes.match_1 custom arms",
      ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.customArmsAluMatch),
    ("direct Arg.eval.match_1 custom motive", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.directArgMatch),
    ("unfold AluWidth.bytes; split", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.unfoldSplitAlu),
    ("AluWidth.ofNat", ``Lean.Kernel.LAsm.Tools.Lint.SelfTests.ofNatAlu),
    ("forged congr_eq_pwn", ``Lean.Kernel.LAsm.AluWidth.bytes.match_1.congr_eq_pwn),
    ("forged DataWidth congr_eq_1 proof", forgedDataName),
    ("forged FloatFmt congr_eq_1 extra binder", forgedFloatName)
  ]
  for (lbl, n) in negs do
    let rejected ←
      try
        assertClientSealingHygiene privEnv selfLm trustedMods trustedMods forb noElim noProj mod
          (targets? := some #[n]) (quiet := true)
        pure false
      catch e =>
        pure ((← e.toMessageData.toString).contains "SEALING_VIOLATION")
    if !rejected then
      throwError "LINT_SELF_TEST FAILED: `{lbl}` (`{n}`) was NOT rejected with SEALING_VIOLATION"
  -- Self-test P1-6: pass `trustedMods.insert mod` directly into `assertClientSealingHygiene`
  -- without pre-erasing `mod`, verifying `trustedMods.erase modName` prevents self-bypass.
  let trustedWithSelf := trustedMods.insert mod
  let p16Rejected ←
    try
      assertClientSealingHygiene privEnv selfLm trustedWithSelf trustedWithSelf forb noElim noProj
        mod (targets? := some #[``Lean.Kernel.LAsm.Tools.Lint.SelfTests.matchAlu]) (quiet := true)
      pure false
    catch e =>
      pure ((← e.toMessageData.toString).contains "SEALING_VIOLATION")
  if !p16Rejected then
    throwError "LINT_SELF_TEST FAILED: P1-6 self-trusted module audit did not reject `matchAlu`"
  IO.println <|
    s!"=== LINT_SELF_TESTS: PASS ({posTests.size} positive + genuine congr_eq accepted, " ++
    s!"{negs.size + forgedAluProbes.size + 2} hygiene probes + P1-6 self-audit rejected) ==="

def runAll : MetaM Unit := do
  let env ← getEnv
  let apiMods ← collectPublicApiModules env
  let badApi := apiMods.filterMap fun m =>
    if allowedPublicApiMods.contains m then none
    else some s!"  [FORBIDDEN_PUBLIC_MOD] `{m}` is transitively `public import`ed by public API"
  failIfViolations "PUBLIC_API_CLOSURE" badApi
  let auditedClients ← discoverAuditedClients
  let apiTargets ← collectPublicApiTargets env apiMods
  let trustedMods : NameSet := apiMods.foldl (init := {}) fun s m => s.insert m
  let importMods := auditedClients.foldl (init := apiMods) fun acc m =>
    if acc.contains m then acc else acc.push m
  let privEnv ← importModules (importMods.map fun m => { module := m })
    {} (level := .private)
  let (forb, noElim, noProj) ← buildForbiddenSets privEnv
  assertNoSyntaxExport apiMods trustedMods apiTargets
  assertStdAxiomsTargets s!"LAsm ({apiMods.size} public modules)" privEnv (apiTargets.map Prod.fst)
  assertComputablePublicDefs apiMods apiTargets
  assertAllPublicSealedAndOpaqueWp privEnv apiTargets
  assertSelfTests privEnv trustedMods forb noElim noProj
  withoutModifyingEnv do
    setEnv privEnv
    for c in auditedClients do
      assertClientIsModule trustedMods c
      let lm ← collectClientConstMap privEnv (trustedMods.erase c) c
      let targets := (← collectModuleConsts privEnv c).filter fun n =>
        match findLocal? lm privEnv n with
        | some ci => !isSyntaxOrElabType ci.type | none => false
      assertStdAxiomsTargets s!"{c} (all module consts)" privEnv targets lm
      assertClientSealingHygiene privEnv lm trustedMods trustedMods forb noElim noProj c

end Lean.Kernel.LAsm.Tools.Lint

end

#eval Lean.Kernel.LAsm.Tools.Lint.runAll
