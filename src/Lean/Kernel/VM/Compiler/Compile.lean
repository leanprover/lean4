/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Compiler.Recursor

/-!
# Verified `Expr` compiler and end-to-end `evaluate_sound`

Compiles closed Lean kernel `Expr`s to eager VM `Code`, populating `Kernel.VM.Cache`
monotonically with verified `Decl`s and negative `.unknown` markers, and proves
`evaluate_cache_valid` and `evaluate_sound`.
-/

namespace Lean.Kernel.VM

/-! ## Internal result carriers -/

structure ExprCompileRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (lex : List BindKind) (e : Expr) where
  cs   : CacheState env maxBytes cRoot
  ext  : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  code : Code
  ok   : Cache.Valid env maxBytes cRoot →
    CompiledOk env maxBytes cs.cache code numSlots lex e

structure SpineCompileRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) where
  cs   : CacheState env maxBytes cRoot
  ext  : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  code : Code
  ok   : Cache.Valid env maxBytes cRoot →
    SpineOk env maxBytes cs.cache code numSlots fn fnLex args

structure SingleArgCompileRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (arg : SpineArg) where
  cs   : CacheState env maxBytes cRoot
  ext  : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  code : Code
  ok   : Cache.Valid env maxBytes cRoot →
    ∀ termEnv t, termEnv.length = numSlots → ArgRel termEnv arg t →
      CodeValid env maxBytes cs.cache code termEnv t

structure ArgsListCompileRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (args : List SpineArg) where
  cs    : CacheState env maxBytes cRoot
  ext   : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  codes : List Code
  sz_eq : codes.length = args.length
  ok    : Cache.Valid env maxBytes cRoot →
    ∀ (termEnv argTerms : List Spec.Term),
      termEnv.length = numSlots →
      (hargs : ArgsRel termEnv args argTerms) →
      ∀ (i : Nat) (hi : i < codes.length),
        CodeValid env maxBytes cs.cache codes[i] termEnv
          (argTerms[i]'(Nat.lt_of_lt_of_eq hi (sz_eq.trans hargs.length_eq)))

structure ArgsCompileRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (args : List SpineArg) where
  cs    : CacheState env maxBytes cRoot
  ext   : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  codes : Array Code
  sz_eq : codes.size = args.length
  ok    : Cache.Valid env maxBytes cRoot →
    ∀ (termEnv argTerms : List Spec.Term),
      termEnv.length = numSlots →
      (hargs : ArgsRel termEnv args argTerms) →
      ∀ (i : Nat) (hi : i < codes.size),
        CodeValid env maxBytes cs.cache codes[i] termEnv
          (argTerms[i]'(Nat.lt_of_lt_of_eq hi (sz_eq.trans hargs.length_eq)))

structure SingleInlineBranchRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (rName : Name) (ulen : Nat) (r : RecursorVal) (ind : InductiveVal)
    (recArgs : List SpineArg) where
  cs  : CacheState env maxBytes cRoot
  ext : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  br  : Name × Nat × Code
  ok  : Cache.Valid env maxBytes cRoot →
    ∀ (termEnv recArgTerms : List Spec.Term),
      termEnv.length = numSlots →
      (hargs : ArgsRel termEnv recArgs recArgTerms) →
      (hRecLen : recArgs.length = r.getMajorIdx + 1) →
    ∀ (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = br.2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (recArgTerms[r.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (hargs.length_eq.symm.trans hRecLen).symm)) sv →
      Spec.unpack ind sv = some (br.1, fieldTerms) →
      CodeValid env maxBytes cs.cache br.2.2 (termEnv ++ fieldTerms)
        (Spec.Term.appList (.const rName ulen) recArgTerms)

structure InlineBranchesListRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (rName : Name) (ulen : Nat) (r : RecursorVal) (ind : InductiveVal)
    (recArgs : List SpineArg) where
  cs       : CacheState env maxBytes cRoot
  ext      : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  branches : List (Name × Nat × Code)
  ok       : Cache.Valid env maxBytes cRoot →
    ∀ (termEnv recArgTerms : List Spec.Term),
      termEnv.length = numSlots →
      (hargs : ArgsRel termEnv recArgs recArgTerms) →
      (hRecLen : recArgs.length = r.getMajorIdx + 1) →
    ∀ (i : Nat) (hi : i < branches.length)
      (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = branches[i].2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (recArgTerms[r.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (hargs.length_eq.symm.trans hRecLen).symm)) sv →
      Spec.unpack ind sv = some (branches[i].1, fieldTerms) →
      CodeValid env maxBytes cs.cache branches[i].2.2 (termEnv ++ fieldTerms)
        (Spec.Term.appList (.const rName ulen) recArgTerms)

structure InlineBranchesRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (numSlots : Nat) (rName : Name) (ulen : Nat) (r : RecursorVal) (ind : InductiveVal)
    (recArgs : List SpineArg) where
  cs       : CacheState env maxBytes cRoot
  ext      : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  branches : Array (Name × Nat × Code)
  ok       : Cache.Valid env maxBytes cRoot →
    ∀ (termEnv recArgTerms : List Spec.Term),
      termEnv.length = numSlots →
      (hargs : ArgsRel termEnv recArgs recArgTerms) →
      (hRecLen : recArgs.length = r.getMajorIdx + 1) →
    ∀ (i : Nat) (hi : i < branches.size)
      (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = branches[i].2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (recArgTerms[r.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (hargs.length_eq.symm.trans hRecLen).symm)) sv →
      Spec.unpack ind sv = some (branches[i].1, fieldTerms) →
      CodeValid env maxBytes cs.cache branches[i].2.2 (termEnv ++ fieldTerms)
        (Spec.Term.appList (.const rName ulen) recArgTerms)

structure CompileDeclRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (fnName : Name) (ulen : Nat) where
  declIdx : Nat
  decl    : Decl
  cs      : CacheState env maxBytes cRoot
  ext     : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  getDecl : Cache.Valid env maxBytes cRoot → cs.cache.getDecl? declIdx = some decl
  name_eq : decl.name = fnName
  lvls_eq : decl.numLevels = ulen

abbrev DeclCompiler (env : Decls) (maxBytes : Nat) :=
  ∀ {cRoot : Cache} (cs : CacheState env maxBytes cRoot)
    (fnName : Name) (ulen : Nat) (d : DefinitionVal),
    env.find? fnName = some (.defnInfo d) →
    (∀ fuel, Spec.primitive? env maxBytes fuel fnName ulen = none) →
    (ConstantInfo.defnInfo d).levelParams.length = ulen →
    (d.safety == .safe) = true →
    Option (CompileDeclRes env maxBytes cRoot cs.cache fnName ulen)

/-! ## Syntactic `Eq.rec` skip-checks & constructor proof-field erasure -/

def exprIsAppOfArity (target : Name) : Expr → List BindKind → Nat → Nat → Bool
  | _, _, _, 0 => false
  | .mdata _ e, lex, arity, fuel + 1 => exprIsAppOfArity target e lex arity fuel
  | .bvar i, lex, arity, fuel + 1 =>
    match lex[i]? with
    | some (.inline e' savedLex) => exprIsAppOfArity target e' savedLex arity fuel
    | _ => false
  | .const n _, _, 0, _ + 1 => n == target
  | .app f _, lex, k + 1, fuel + 1 => exprIsAppOfArity target f lex k fuel
  | _, _, _, _ + 1 => false

theorem exprIsAppOfArity_sound {target : Name} {e : Expr} {lex : List BindKind}
    {arity fuel : Nat} {termEnv bterms : List Spec.Term}
    (hrel : LexRel termEnv lex bterms)
    (hok : exprIsAppOfArity target e lex arity fuel = true) :
    (readTerms e bterms).isAppOfArity target arity = true := by
  induction fuel generalizing e lex arity bterms with
  | zero => simp [exprIsAppOfArity] at hok
  | succ fuel ih =>
    cases e with
    | mdata _ e' =>
      simp only [exprIsAppOfArity] at hok
      simpa [readTerms, Spec.read] using ih hrel hok
    | bvar i =>
      unfold exprIsAppOfArity at hok
      cases hget : lex[i]? with
      | none => simp [hget] at hok
      | some k =>
        cases k with
        | inline e' savedLex =>
          simp only [hget] at hok
          obtain ⟨_, hb⟩ := hrel.lookup hget
          cases hb with
          | inline hsaved heq =>
            rw [readTerms_bvar, heq]
            exact ih hsaved hok
        | _ => simp [hget] at hok
    | const n us =>
      cases arity with
      | zero =>
        simp only [exprIsAppOfArity] at hok
        simpa [readTerms, Spec.read, Spec.Term.isAppOfArity] using hok
      | succ _ => simp [exprIsAppOfArity] at hok
    | app f a =>
      cases arity with
      | zero => simp [exprIsAppOfArity] at hok
      | succ k =>
        simp only [exprIsAppOfArity] at hok
        simpa [readTerms, Spec.read, Spec.Term.isAppOfArity] using ih hrel hok
    | _ => simp [exprIsAppOfArity] at hok

def argIsAppOfArity (arg : SpineArg) (target : Name) (arity : Nat) : Bool :=
  exprIsAppOfArity target arg.1 arg.2 arity 16

theorem argIsAppOfArity_sound {termEnv : List Spec.Term} {arg : SpineArg} {t : Spec.Term}
    {target : Name} {arity : Nat}
    (harg : ArgRel termEnv arg t)
    (hok : argIsAppOfArity arg target arity = true) :
    t.isAppOfArity target arity = true := by
  obtain ⟨bterms, hrel, rfl⟩ := harg
  exact exprIsAppOfArity_sound hrel hok

def exprIsPropAt (env : Decls) : Expr → List BindKind → Nat → Nat → Bool
  | _, _, _, 0 => false
  | .mdata _ e, lex, k, fuel + 1 => exprIsPropAt env e lex k fuel
  | .bvar i, lex, k, fuel + 1 =>
    match lex[i]? with
    | some (.inline e' savedLex) => exprIsPropAt env e' savedLex k fuel
    | _ => false
  | .const n _, _, k, _ + 1 => Spec.propConst env n k
  | .app f _, lex, k, fuel + 1 => exprIsPropAt env f lex (k + 1) fuel
  | _, _, _, _ + 1 => false

theorem exprIsPropAt_sound {env : Decls} {e : Expr} {lex : List BindKind}
    {k fuel : Nat} {termEnv bterms : List Spec.Term}
    (hrel : LexRel termEnv lex bterms)
    (hok : exprIsPropAt env e lex k fuel = true) :
    (readTerms e bterms).isProp env k = true := by
  induction fuel generalizing e lex k bterms with
  | zero => simp [exprIsPropAt] at hok
  | succ fuel ih =>
    cases e with
    | mdata _ e' =>
      simp only [exprIsPropAt] at hok
      simpa [readTerms, Spec.read] using ih hrel hok
    | bvar i =>
      unfold exprIsPropAt at hok
      cases hget : lex[i]? with
      | none => simp [hget] at hok
      | some bk =>
        cases bk with
        | inline e' savedLex =>
          simp only [hget] at hok
          obtain ⟨_, hb⟩ := hrel.lookup hget
          cases hb with
          | inline hsaved heq =>
            rw [readTerms_bvar, heq]
            exact ih hsaved hok
        | _ => simp [hget] at hok
    | const n us =>
      simp only [exprIsPropAt] at hok
      simpa [readTerms, Spec.read, Spec.Term.isProp] using hok
    | app f a =>
      simp only [exprIsPropAt] at hok
      simpa [readTerms, Spec.read, Spec.Term.isProp] using ih hrel hok
    | _ => simp [exprIsPropAt] at hok

def argIsProp (env : Decls) (arg : SpineArg) : Bool :=
  exprIsPropAt env arg.1 arg.2 0 16

theorem argIsProp_sound {env : Decls} {termEnv : List Spec.Term} {arg : SpineArg} {t : Spec.Term}
    (harg : ArgRel termEnv arg t)
    (hok : argIsProp env arg = true) :
    t.isProp env 0 = true := by
  obtain ⟨bterms, hrel, rfl⟩ := harg
  exact exprIsPropAt_sound hrel hok

def canEraseProofField (env : Decls) (ctorType : Expr) (fieldPos : Nat) : Bool :=
  match ctorType.getForallBodyMaxDepth fieldPos with
  | .forallE _ dom _ _ =>
    match dom.getAppFn with
    | .const n _ =>
      Spec.propConst env n dom.getAppNumArgs &&
      match env.find? n with
      | some (.inductInfo ind) => !ind.hasEta
      | _ => true
    | _ => false
  | _ => false

def ctorFieldModes (env : Decls) (ctorName : Name) (ci : ConstructorVal) : List ArgMode :=
  let dataCount := Spec.dataFields env ctorName ci.numFields
  (List.range ci.numFields).map fun j =>
    if j ≥ dataCount && canEraseProofField env ci.type (ci.numParams + j) then .erased else .normal

def natOpOfName? (n : Name) : Option NatOp :=
  match n with
  | ``Nat.beq => some .beq
  | ``Nat.ble => some .ble
  | ``Nat.add => some .add
  | ``Nat.sub => some .sub
  | ``Nat.mul => some .mul
  | ``Nat.div => some .div
  | ``Nat.mod => some .mod
  | ``Nat.gcd => some .gcd
  | ``Nat.land => some .land
  | ``Nat.lor => some .lor
  | ``Nat.xor => some .xor
  | ``Nat.pow => some .pow
  | ``Nat.shiftLeft => some .shiftLeft
  | ``Nat.shiftRight => some .shiftRight
  | _ => none

theorem natOpOfName?_constName {n : Name} {op : NatOp}
    (h : natOpOfName? n = some op) : op.constName = n := by
  unfold natOpOfName? at h
  split at h <;> simp at h <;> subst h <;> rfl

def isShortCircuitDef (n : Name) : Bool :=
  match n with
  | ``ite | ``dite | ``cond | ``Bool.and | ``Bool.or
  | ``Ordering.then | ``Decidable.decide => true
  | .str _ "casesOn" | .str _ "recOn" => true
  | _ => false

def shouldInlineDef (n : Name) (d : DefinitionVal) (numArgs inlineBudget : Nat) : Option Bool :=
  if inlineBudget == 0 then
    none
  else if isShortCircuitDef n then
    let nlams := countHeadLams d.value
    if nlams > 0 && numArgs ≥ nlams && exprSize d.value ≤ 96 then some true else none
  else
    let nlams := countHeadLams d.value
    if nlams > 0 && numArgs ≥ nlams && exprSize d.value ≤ 36 then some false else none

def unwrapCtorSpine : Nat → Expr → List BindKind → List SpineArg →
    Option (Name × List Level × List SpineArg)
  | 0, _, _, _ => none
  | fuel + 1, .mdata _ e, lex, acc => unwrapCtorSpine fuel e lex acc
  | fuel + 1, .app f a, lex, acc => unwrapCtorSpine fuel f lex ((a, lex) :: acc)
  | fuel + 1, .bvar i, lex, acc =>
    match lex[i]? with
    | some (.inline e' savedLex) => unwrapCtorSpine fuel e' savedLex acc
    | _ => none
  | _ + 1, .const n us, _, acc => some (n, us, acc)
  | _ + 1, _, _, _ => none

theorem unwrapCtorSpine_rel {fuel : Nat} {e : Expr} {lex : List BindKind}
    {acc outArgs : List SpineArg} {n : Name} {us : List Level}
    {termEnv bterms accTerms : List Spec.Term}
    (hrel : LexRel termEnv lex bterms)
    (hacc : ArgsRel termEnv acc accTerms)
    (hunw : unwrapCtorSpine fuel e lex acc = some (n, us, outArgs)) :
    ∃ outTerms, ArgsRel termEnv outArgs outTerms ∧
      Spec.Term.appList (readTerms e bterms) accTerms =
        Spec.Term.appList (.const n us.length) outTerms := by
  induction fuel generalizing e lex acc bterms accTerms with
  | zero => simp [unwrapCtorSpine] at hunw
  | succ fuel ih =>
    cases e with
    | mdata _ e' =>
      simp only [unwrapCtorSpine] at hunw
      simpa [readTerms, Spec.read] using ih hrel hacc hunw
    | app f a =>
      simp only [unwrapCtorSpine] at hunw
      simpa [readTerms, Spec.read, Spec.Term.appList] using
        ih hrel (ArgsRel.cons ⟨bterms, hrel, rfl⟩ hacc) hunw
    | bvar i =>
      unfold unwrapCtorSpine at hunw
      cases hget : lex[i]? with
      | none => simp [hget] at hunw
      | some bk =>
        cases bk with
        | inline e' savedLex =>
          simp only [hget] at hunw
          obtain ⟨_, hb⟩ := hrel.lookup hget
          cases hb with
          | inline hsaved heq =>
            obtain ⟨outTerms, hout, heq_out⟩ := ih hsaved hacc hunw
            refine ⟨outTerms, hout, ?_⟩
            rw [readTerms_bvar, heq]
            exact heq_out
        | _ => simp [hget] at hunw
    | const cn cus =>
      simp only [unwrapCtorSpine, Option.some.injEq, Prod.mk.injEq] at hunw
      rcases hunw with ⟨rfl, rfl, rfl⟩
      exact ⟨accTerms, hacc, rfl⟩
    | _ => simp [unwrapCtorSpine] at hunw

/-! ## Core verified compiler (non-mutual `ExprCompilerStep` over structural `exprFuel` and `declFuel`) -/

def mkStuckExpr {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (reason : Name)
    (numSlots : Nat) (lex : List BindKind) (e : Expr) :
    ExprCompileRes env maxBytes cRoot cs.cache numSlots lex e :=
  { cs
    ext := fun _ => CacheExt.refl cs.cache
    code := .stuck reason
    ok := fun _ _ _ _ hrel =>
      ValRep.codeValid_stuck reason (fun _ => readTerms_closed e hrel) }

def mkErasedExpr {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot)
    (numSlots : Nat) (lex : List BindKind) (e : Expr) :
    ExprCompileRes env maxBytes cRoot cs.cache numSlots lex e :=
  { cs
    ext := fun _ => CacheExt.refl cs.cache
    code := .erased
    ok := fun _ _ _ _ hrel =>
      ValRep.codeValid_erased (fun _ => readTerms_closed e hrel) }

def mkStuckSpine {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (reason : Name)
    (numSlots : Nat) (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  { cs
    ext := fun _ => CacheExt.refl cs.cache
    code := .stuck reason
    ok := fun _ _ _ _ _ hfn hargs =>
      ValRep.codeValid_stuck reason fun _ =>
        Spec.Term.Closed.appList (readTerms_closed fn hfn) hargs.closed }

def mkErasedSpine {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot)
    (numSlots : Nat) (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  { cs
    ext := fun _ => CacheExt.refl cs.cache
    code := .erased
    ok := fun _ _ _ _ _ hfn hargs =>
      ValRep.codeValid_erased fun _ =>
        Spec.Term.Closed.appList (readTerms_closed fn hfn) hargs.closed }

def mkUnknownSpine {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (fnName : Name)
    (numSlots : Nat) (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  let upd := cs.addUnknown fnName
  { cs := upd.cs
    ext := upd.ext
    code := .stuck fnName
    ok := fun _ _ _ _ _ hfn hargs =>
      ValRep.codeValid_stuck fnName fun _ =>
        Spec.Term.Closed.appList (readTerms_closed fn hfn) hargs.closed }

structure ExprCompilerStep (env : Decls) (maxBytes : Nat) where
  compileExpr : (inlineBudget : Nat) → {cRoot : Cache} →
    (cs : CacheState env maxBytes cRoot) → (numSlots : Nat) → (lex : List BindKind) → (e : Expr) →
    ExprCompileRes env maxBytes cRoot cs.cache numSlots lex e
  compileSpine : (inlineBudget : Nat) → (forceInlineBeta : Bool) → {cRoot : Cache} →
    (cs : CacheState env maxBytes cRoot) → (numSlots : Nat) →
    (fn : Expr) → (fnLex : List BindKind) → (args : List SpineArg) →
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args

def compileSingleArg {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat) (arg : SpineArg) (mode : ArgMode) :
    SingleArgCompileRes env maxBytes cRoot cs.cache numSlots arg :=
  match mode with
  | .erased =>
    { cs
      ext := fun _ => CacheExt.refl cs.cache
      code := .erased
      ok := fun _ _ _ _ harg => ValRep.codeValid_erased (fun _ => harg.closed) }
  | .normal =>
    let r := prev.compileExpr inlineBudget cs numSlots arg.2 arg.1
    { cs := r.cs, ext := r.ext, code := r.code,
      ok := fun hR termEnv t hlen harg => by
        obtain ⟨bterms, hrel, rfl⟩ := harg
        exact r.ok hR termEnv bterms hlen hrel }
  | .delayNonLam =>
    if isLamOrSlotArg arg then
      let r := prev.compileExpr inlineBudget cs numSlots arg.2 arg.1
      { cs := r.cs, ext := r.ext, code := r.code,
        ok := fun hR termEnv t hlen harg => by
          obtain ⟨bterms, hrel, rfl⟩ := harg
          exact r.ok hR termEnv bterms hlen hrel }
    else
      let r := prev.compileExpr inlineBudget cs numSlots arg.2 arg.1
      { cs := r.cs, ext := r.ext, code := .delay r.code,
        ok := fun hR termEnv t hlen harg => by
          obtain ⟨bterms, hrel, rfl⟩ := harg
          exact ValRep.codeValid_delay (r.ok hR termEnv bterms hlen hrel) }

def compileArgListList {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) :
    {cRoot : Cache} → (cs : CacheState env maxBytes cRoot) → (numSlots : Nat) →
    (args : List SpineArg) → (modes : List ArgMode) →
    ArgsListCompileRes env maxBytes cRoot cs.cache numSlots args
  | _, cs, _, [], _ =>
    { cs
      ext := fun _ => CacheExt.refl cs.cache
      codes := []
      sz_eq := rfl
      ok := fun _ _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi) }
  | _, cs, numSlots, arg :: rest, modes =>
    let rHead := compileSingleArg prev inlineBudget cs numSlots arg (modes.headD .normal)
    let rTail := compileArgListList prev inlineBudget rHead.cs numSlots rest (modes.tailD [])
    { cs := rTail.cs
      ext := fun hR => (rHead.ext hR).trans (rTail.ext hR)
      codes := rHead.code :: rTail.codes
      sz_eq := congrArg Nat.succ rTail.sz_eq
      ok := fun hR termEnv argTerms hlen hargs i hi => by
        cases hargs with
        | cons ha hrest =>
          cases i with
          | zero =>
            exact ValRep.codeValid_mono_cache (rTail.ext hR) (rHead.ok hR termEnv _ hlen ha)
          | succ j =>
            exact rTail.ok hR termEnv _ hlen hrest j (Nat.lt_of_succ_lt_succ hi) }

def compileArgListAt {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (args : List SpineArg) (modes : List ArgMode) :
    ArgsCompileRes env maxBytes cRoot cs.cache numSlots args :=
  let r := compileArgListList prev inlineBudget cs numSlots args modes
  { cs := r.cs, ext := r.ext, codes := r.codes.toArray, sz_eq := r.sz_eq, ok := r.ok }

def compileSingleInlineBranch {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (rName : Name) (ulen : Nat) (r : RecursorVal) (ind : InductiveVal) (u : Level)
    (hFind : env.find? rName = some (.recInfo r))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel rName ulen = none)
    (hLvl : (ConstantInfo.recInfo r).levelParams.length = ulen)
    (hInd : env.find? r.getMajorInduct = some (.inductInfo ind))
    (hSort : ind.type.getForallBody = .sort u)
    (hCan : Spec.canReduceRec r ind u = true)
    (hFirstLe : r.getFirstIndexIdx ≤ r.getMajorIdx + 1)
    (recArgs : List SpineArg) (ctor : Name) :
    SingleInlineBranchRes env maxBytes cRoot cs.cache numSlots rName ulen r ind recArgs :=
  match hRule : r.rules.find? (·.ctor == ctor) with
  | none =>
    { cs
      ext := fun _ => CacheExt.refl cs.cache
      br := (ctor, 0, .stuck `missingRecRule)
      ok := fun _ _ _ _ hargs _ _ _ _ _ _ _ =>
        ValRep.codeValid_stuck `missingRecRule fun _ =>
          Spec.Term.Closed.appList trivial hargs.closed }
  | some rule =>
    let rhsArgs := recArgs.take r.getFirstIndexIdx ++ slotArgs numSlots rule.nfields
    let rBr := prev.compileSpine inlineBudget true cs
      (numSlots + rule.nfields) rule.rhs [] rhsArgs
    { cs := rBr.cs
      ext := rBr.ext
      br := (ctor, rule.nfields, rBr.code)
      ok := fun hR termEnv recArgTerms hlen hargs hRecArgsLen sv fieldTerms hlenFields hclosedFields hevalMaj hunpack => by
        dsimp only at hlenFields hunpack ⊢
        have hlenRec : recArgTerms.length = r.getMajorIdx + 1 :=
          hargs.length_eq.symm.trans hRecArgsLen
        have hmaj : recArgTerms[r.getMajorIdx]? =
            some (recArgTerms[r.getMajorIdx]'
              (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlenRec.symm)) :=
          List.getElem?_eq_getElem _
        have hRed := ValRep.reducesTo_recursor
          hFind hNotPrim hLvl hInd hSort hCan hFirstLe hlenRec hargs.closed
          hmaj hevalMaj hunpack hclosedFields hRule hlenFields.symm
        refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
        have hRelPrefix : ArgsRel (termEnv ++ fieldTerms)
            (recArgs.take r.getFirstIndexIdx)
            (recArgTerms.take r.getFirstIndexIdx) :=
          (hargs.take r.getFirstIndexIdx).mono_env fieldTerms
        have hRelFields : ArgsRel (termEnv ++ fieldTerms)
            (slotArgs numSlots rule.nfields) fieldTerms := by
          rw [← hlenFields]
          refine slotArgs_rel numSlots fieldTerms hclosedFields
            (by simp [hlen])
            (fun k hk => by
              have hge : termEnv.length ≤ numSlots + k := by omega
              rw [List.getElem_append_right hge]
              congr 1; omega)
        have hRelAll : ArgsRel (termEnv ++ fieldTerms) rhsArgs
            (recArgTerms.take r.getFirstIndexIdx ++ fieldTerms) :=
          hRelPrefix.append hRelFields
        have hcv := rBr.ok hR (termEnv ++ fieldTerms) []
          (recArgTerms.take r.getFirstIndexIdx ++ fieldTerms)
          (by simp [hlen, hlenFields]) LexRel.nil hRelAll
        simpa [readTerms_nil] using hcv }

def compileInlineCasesBranchesList {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) :
    {cRoot : Cache} → (cs : CacheState env maxBytes cRoot) → (numSlots : Nat) →
    (rName : Name) → (ulen : Nat) → (r : RecursorVal) → (ind : InductiveVal) → (u : Level) →
    (env.find? rName = some (.recInfo r)) →
    (∀ fuel, Spec.primitive? env maxBytes fuel rName ulen = none) →
    ((ConstantInfo.recInfo r).levelParams.length = ulen) →
    (env.find? r.getMajorInduct = some (.inductInfo ind)) →
    (ind.type.getForallBody = .sort u) →
    (Spec.canReduceRec r ind u = true) →
    (r.getFirstIndexIdx ≤ r.getMajorIdx + 1) →
    (recArgs : List SpineArg) →
    (ctors : List Name) →
    InlineBranchesListRes env maxBytes cRoot cs.cache numSlots rName ulen r ind recArgs
  | _, cs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, [] =>
    { cs
      ext := fun _ => CacheExt.refl cs.cache
      branches := []
      ok := fun _ _ _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi) }
  | _, cs, numSlots, rName, ulen, r, ind, u,
    hFind, hNotPrim, hLvl, hInd, hSort, hCan, hFirstLe, recArgs, ctor :: rest =>
    let rHead := compileSingleInlineBranch prev inlineBudget cs numSlots
      rName ulen r ind u hFind hNotPrim hLvl hInd hSort hCan hFirstLe recArgs ctor
    let rTail := compileInlineCasesBranchesList prev inlineBudget rHead.cs numSlots
      rName ulen r ind u hFind hNotPrim hLvl hInd hSort hCan hFirstLe recArgs rest
    { cs := rTail.cs
      ext := fun hR => (rHead.ext hR).trans (rTail.ext hR)
      branches := rHead.br :: rTail.branches
      ok := fun hR termEnv recArgTerms hlen hargs hRecLen i hi sv fieldTerms hlenF hclosedF hevalMaj hunp => by
        cases i with
        | zero =>
          exact ValRep.codeValid_mono_cache (rTail.ext hR)
            (rHead.ok hR termEnv recArgTerms hlen hargs hRecLen sv fieldTerms
              hlenF hclosedF hevalMaj hunp)
        | succ j =>
          exact rTail.ok hR termEnv recArgTerms hlen hargs hRecLen j
            (Nat.lt_of_succ_lt_succ hi) sv fieldTerms hlenF hclosedF hevalMaj hunp }

def compileInlineCasesBranchesAt {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (rName : Name) (ulen : Nat) (r : RecursorVal) (ind : InductiveVal) (u : Level)
    (hFind : env.find? rName = some (.recInfo r))
    (hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel rName ulen = none)
    (hLvl : (ConstantInfo.recInfo r).levelParams.length = ulen)
    (hInd : env.find? r.getMajorInduct = some (.inductInfo ind))
    (hSort : ind.type.getForallBody = .sort u)
    (hCan : Spec.canReduceRec r ind u = true)
    (hFirstLe : r.getFirstIndexIdx ≤ r.getMajorIdx + 1)
    (recArgs : List SpineArg) (ctors : List Name) :
    InlineBranchesRes env maxBytes cRoot cs.cache numSlots rName ulen r ind recArgs :=
  let res := compileInlineCasesBranchesList prev inlineBudget cs numSlots
    rName ulen r ind u hFind hNotPrim hLvl hInd hSort hCan hFirstLe recArgs ctors
  { cs := res.cs, ext := res.ext, branches := res.branches.toArray, ok := res.ok }

def etaExpandSpineAt {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg)
    (minArity : Nat) (hLt : args.length < minArity) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  let missing := minArity - args.length
  have hPos : 0 < missing := by omega
  let rBody := prev.compileSpine inlineBudget false cs
    (numSlots + missing) fn fnLex (args ++ slotArgs numSlots missing)
  { cs := rBody.cs
    ext := rBody.ext
    code := .closure missing rBody.code
    ok := fun hR termEnv fnTerms argTerms hlen hfn hargs => by
      refine ValRep.codeValid_closure hPos
        (fun _ => Spec.Term.Closed.appList (readTerms_closed fn hfn) hargs.closed)
        fun extraTerms hlenEx hclosedEx => ?_
      rw [appList_append]
      have hfn' : LexRel (termEnv ++ extraTerms) fnLex fnTerms := hfn.mono_env extraTerms
      have hargs' : ArgsRel (termEnv ++ extraTerms) args argTerms := hargs.mono_env extraTerms
      have hsynth : ArgsRel (termEnv ++ extraTerms) (slotArgs numSlots missing) extraTerms := by
        rw [← hlenEx]
        refine slotArgs_rel numSlots extraTerms hclosedEx
          (by simp [hlen])
          (fun k hk => by
            have hge : termEnv.length ≤ numSlots + k := by omega
            rw [List.getElem_append_right hge]
            congr 1; omega)
      exact rBody.ok hR (termEnv ++ extraTerms) fnTerms (argTerms ++ extraTerms)
        (by simp [hlen, hlenEx]) hfn' (hargs'.append hsynth) }

def peelExtraSpineAt {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes) (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg)
    (exactArity : Nat) (_ : exactArity < args.length) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  let headArgs := args.take exactArity
  let tailArgs := args.drop exactArity
  let rHead := prev.compileSpine inlineBudget false cs numSlots fn fnLex headArgs
  let rTail := compileArgListAt prev inlineBudget rHead.cs numSlots tailArgs
    (List.replicate tailArgs.length .normal)
  { cs := rTail.cs
    ext := fun hR => (rHead.ext hR).trans (rTail.ext hR)
    code := .app rHead.code rTail.codes
    ok := fun hR termEnv fnTerms argTerms hlen hfn hargs => by
      have hsplit : argTerms = argTerms.take exactArity ++ argTerms.drop exactArity :=
        (list_take_append_drop exactArity argTerms).symm
      rw [hsplit, ← appList_append]
      have hHeadCv := ValRep.codeValid_mono_cache (rTail.ext hR)
        (rHead.ok hR termEnv fnTerms (argTerms.take exactArity) hlen hfn (hargs.take exactArity))
      have hTailRel := hargs.drop exactArity
      exact ValRep.codeValid_app (hTailRel.length_eq.symm.trans rTail.sz_eq.symm)
        hHeadCv (rTail.ok hR termEnv (argTerms.drop exactArity) hlen hTailRel) }

def compileExprStep {env : Decls} {maxBytes : Nat}
    (prev : ExprCompilerStep env maxBytes)
    (inlineBudget : Nat) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat) (lex : List BindKind) (e : Expr) :
    ExprCompileRes env maxBytes cRoot cs.cache numSlots lex e :=
  match e with
  | .mdata _ b =>
    let r := prev.compileExpr inlineBudget cs numSlots lex b
    { cs := r.cs, ext := r.ext, code := r.code, ok := r.ok }
  | .sort u => mkErasedExpr cs numSlots lex (.sort u)
  | .forallE nm dom body bi =>
    if hDep : body.hasLooseBVar 0 then
      mkErasedExpr cs numSlots lex (.forallE nm dom body bi)
    else
      let rDom := prev.compileExpr inlineBudget cs numSlots lex dom
      let rCod := prev.compileExpr inlineBudget rDom.cs numSlots (.erased :: lex) body
      { cs := rCod.cs
        ext := fun hR => (rDom.ext hR).trans (rCod.ext hR)
        code := .type none #[rDom.code, rCod.code]
        ok := fun hR termEnv bterms hlen hrel => by
          have hDepF : body.hasLooseBVar 0 = false := Bool.eq_false_iff.mpr hDep
          change CodeValid env maxBytes rCod.cs.cache (.type none #[rDom.code, rCod.code])
            termEnv (.pi (body.hasLooseBVar 0) (readTerms dom bterms)
              (Spec.read body 1 (termAt bterms)))
          rw [hDepF]
          have hDom := ValRep.codeValid_mono_cache (rCod.ext hR) (rDom.ok hR termEnv bterms hlen hrel)
          have hrel' : LexRel termEnv (.erased :: lex) (.stuck :: bterms) :=
            LexRel.cons trivial BindRel.erased hrel
          have hCod := rCod.ok hR termEnv (.stuck :: bterms) hlen hrel'
          rw [← subst_readTerms body hrel .stuck] at hCod
          exact ValRep.codeValid_type_arrow (fun _ => read_depth1_closed body hrel) hDom hCod }
  | .lit (.natVal n) =>
    { cs
      ext := fun _ => CacheExt.refl cs.cache
      code := .val (.nat n)
      ok := fun _ _ _ _ _ => ValRep.codeValid_natLit n }
  | .lit lv => mkStuckExpr cs `unsupportedLit numSlots lex (.lit lv)
  | .fvar fv => mkStuckExpr cs `openExpr numSlots lex (.fvar fv)
  | .mvar mv => mkStuckExpr cs `openExpr numSlots lex (.mvar mv)
  | .bvar i =>
    match hget : lex[i]? with
    | none => mkStuckExpr cs `openBVar numSlots lex (.bvar i)
    | some (.slot idx) =>
      { cs
        ext := fun _ => CacheExt.refl cs.cache
        code := .var idx
        ok := fun _ termEnv bterms _ hrel => by
          obtain ⟨_, hb⟩ := hrel.lookup hget
          cases hb with
          | slot hlt heq =>
            rw [readTerms_bvar, heq]
            exact ValRep.codeValid_var idx hlt }
    | some .erased => mkErasedExpr cs numSlots lex (.bvar i)
    | some (.inline e' savedLex) =>
      let r := prev.compileExpr inlineBudget cs numSlots savedLex e'
      { cs := r.cs
        ext := r.ext
        code := r.code
        ok := fun hR termEnv bterms hlen hrel => by
          obtain ⟨_, hb⟩ := hrel.lookup hget
          cases hb with
          | inline hsaved heq =>
            rw [readTerms_bvar, heq]
            exact r.ok hR termEnv _ hlen hsaved }
  | .lam _ _ b _ =>
    let r := prev.compileExpr inlineBudget cs (numSlots + 1) (.slot numSlots :: lex) b
    { cs := r.cs
      ext := r.ext
      code := .closure 1 r.code
      ok := fun hR termEnv bterms hlen hrel => by
        change CodeValid env maxBytes r.cs.cache (.closure 1 r.code)
          termEnv (.lam (Spec.read b 1 (termAt bterms)))
        refine ValRep.codeValid_lam1 fun tArg hcArg => ?_
        have hlen' : (termEnv ++ [tArg]).length = numSlots + 1 := by simp [hlen]
        have hlt : numSlots < (termEnv ++ [tArg]).length := by omega
        have hval : (termEnv ++ [tArg])[numSlots]'hlt = tArg := by subst hlen; simp
        have hb0 : BindRel (termEnv ++ [tArg]) (.slot numSlots) tArg :=
          BindRel.slot hlt hval.symm
        have hrel' : LexRel (termEnv ++ [tArg]) (.slot numSlots :: lex) (tArg :: bterms) :=
          LexRel.cons hcArg hb0 (hrel.mono_env [tArg])
        have hcv := r.ok hR (termEnv ++ [tArg]) (tArg :: bterms) hlen' hrel'
        rw [← subst_readTerms b hrel tArg] at hcv
        exact hcv }
  | .letE _ _ v b _ =>
    let rv := prev.compileExpr inlineBudget cs numSlots lex v
    let rb := prev.compileExpr inlineBudget rv.cs (numSlots + 1) (.slot numSlots :: lex) b
    { cs := rb.cs
      ext := fun hR => (rv.ext hR).trans (rb.ext hR)
      code := .letE rv.code rb.code
      ok := fun hR termEnv bterms hlen hrel => by
        change CodeValid env maxBytes rb.cs.cache (.letE rv.code rb.code)
          termEnv (.letE (readTerms v bterms) (Spec.read b 1 (termAt bterms)))
        have hv := ValRep.codeValid_mono_cache (rb.ext hR) (rv.ok hR termEnv bterms hlen hrel)
        refine ValRep.codeValid_letE (fun _ => read_depth1_closed b hrel) hv ?_
        have hcVal : Spec.Term.Closed (readTerms v bterms) := readTerms_closed v hrel
        have hlen' : (termEnv ++ [readTerms v bterms]).length = numSlots + 1 := by simp [hlen]
        have hlt : numSlots < (termEnv ++ [readTerms v bterms]).length := by omega
        have hval : (termEnv ++ [readTerms v bterms])[numSlots]'hlt = readTerms v bterms := by
          subst hlen; simp
        have hb0 : BindRel (termEnv ++ [readTerms v bterms]) (.slot numSlots) (readTerms v bterms) :=
          BindRel.slot hlt hval.symm
        have hrel' : LexRel (termEnv ++ [readTerms v bterms]) (.slot numSlots :: lex)
            (readTerms v bterms :: bterms) :=
          LexRel.cons hcVal hb0 (hrel.mono_env [readTerms v bterms])
        have hcv := rb.ok hR (termEnv ++ [readTerms v bterms])
          (readTerms v bterms :: bterms) hlen' hrel'
        rw [← subst_readTerms b hrel (readTerms v bterms)] at hcv
        exact hcv }
  | .proj s idx struct =>
    match hunw : unwrapCtorSpine 16 struct lex [] with
    | some (ctorName, us, ctorArgs) =>
      let ulen := us.length
      if hPrim : isPrimitiveConst ctorName ulen == false then
        match hFind : env.find? ctorName with
        | some info =>
          if hLvl : info.levelParams.length == ulen then
            match hInfo : info with
            | .ctorInfo ci =>
              if hMatch : ci.induct == s && ctorArgs.length == ci.numParams + ci.numFields &&
                  idx < ci.numFields then
                have hm12 := (Bool.and_eq_true_iff.mp hMatch).1
                have hIdxLt := (Bool.and_eq_true_iff.mp hMatch).2
                have hIndEq := (Bool.and_eq_true_iff.mp hm12).1
                have hArEq := (Bool.and_eq_true_iff.mp hm12).2
                have hltArg : ci.numParams + idx < ctorArgs.length := by
                  have := beq_iff_eq.mp hArEq
                  have : idx < ci.numFields := by simpa using hIdxLt
                  omega
                let targetArg := ctorArgs[ci.numParams + idx]'hltArg
                let rf := prev.compileExpr inlineBudget cs numSlots targetArg.2 targetArg.1
                { cs := rf.cs
                  ext := rf.ext
                  code := rf.code
                  ok := fun hR termEnv bterms hlen hrel => by
                    obtain ⟨outTerms, hout, heq_unw⟩ := unwrapCtorSpine_rel hrel ArgsRel.nil hunw
                    change readTerms struct bterms =
                      Spec.Term.appList (.const ctorName us.length) outTerms at heq_unw
                    change CodeValid env maxBytes rf.cs.cache rf.code termEnv
                      (.proj s idx (readTerms struct bterms))
                    rw [heq_unw]
                    have hOutLen : outTerms.length = ci.numParams + ci.numFields :=
                      hout.length_eq.symm.trans (beq_iff_eq.mp hArEq)
                    let paramTerms := outTerms.take ci.numParams
                    let fieldTerms := outTerms.drop ci.numParams
                    have hsplit : outTerms = paramTerms ++ fieldTerms :=
                      (list_take_append_drop ci.numParams outTerms).symm
                    have hPLen : paramTerms.length = ci.numParams := by
                      simp [paramTerms, list_length_take]; omega
                    have hFLen : fieldTerms.length = ci.numFields := by
                      simp [fieldTerms, list_length_drop]; omega
                    have hIdxF : idx < fieldTerms.length := by
                      have : idx < ci.numFields := by simpa using hIdxLt
                      omega
                    have hRed : ReducesTo env maxBytes
                        (.proj s idx (Spec.Term.appList (.const ctorName ulen) (paramTerms ++ fieldTerms)))
                        (fieldTerms[idx]'hIdxF) :=
                      ValRep.reducesTo_proj_ctor (hInfo ▸ hFind)
                        (not_primitive? (by simpa using hPrim))
                        (beq_iff_eq.mp hLvl) (beq_iff_eq.mp hIndEq)
                        hPLen hFLen (hout.take ci.numParams).closed
                        (hout.drop ci.numParams).closed hIdxF
                    rw [hsplit]
                    refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
                    have hElemRel : ArgRel termEnv targetArg (outTerms[ci.numParams + idx]'(by omega)) :=
                      hout.getElem_rel (ci.numParams + idx) hltArg (by omega)
                    have hFieldEq : fieldTerms[idx]'hIdxF = outTerms[ci.numParams + idx]'(by omega) :=
                      list_getElem_drop ci.numParams outTerms idx hIdxF (by omega)
                    rw [hFieldEq]
                    obtain ⟨fTerms, hfRel, hfeq⟩ := hElemRel
                    rw [hfeq]
                    exact rf.ok hR termEnv fTerms hlen hfRel }
              else
                let rs := prev.compileExpr inlineBudget cs numSlots lex struct
                { cs := rs.cs, ext := rs.ext, code := .proj s idx rs.code,
                  ok := fun hR termEnv bterms hlen hrel =>
                    ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
            | _ =>
              let rs := prev.compileExpr inlineBudget cs numSlots lex struct
              { cs := rs.cs, ext := rs.ext, code := .proj s idx rs.code,
                ok := fun hR termEnv bterms hlen hrel =>
                  ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
          else
            let rs := prev.compileExpr inlineBudget cs numSlots lex struct
            { cs := rs.cs, ext := rs.ext, code := .proj s idx rs.code,
              ok := fun hR termEnv bterms hlen hrel =>
                ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
        | none =>
          let rs := prev.compileExpr inlineBudget cs numSlots lex struct
          { cs := rs.cs, ext := rs.ext, code := .proj s idx rs.code,
            ok := fun hR termEnv bterms hlen hrel =>
              ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
      else
        let rs := prev.compileExpr inlineBudget cs numSlots lex struct
        { cs := rs.cs, ext := rs.ext, code := .proj s idx rs.code,
          ok := fun hR termEnv bterms hlen hrel =>
            ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
    | none =>
      let rs := prev.compileExpr inlineBudget cs numSlots lex struct
      { cs := rs.cs
        ext := rs.ext
        code := .proj s idx rs.code
        ok := fun hR termEnv bterms hlen hrel =>
          ValRep.codeValid_proj (rs.ok hR termEnv bterms hlen hrel) }
  | .app f a =>
    let r := prev.compileSpine inlineBudget false cs numSlots (.app f a) lex []
    { cs := r.cs
      ext := r.ext
      code := r.code
      ok := fun hR termEnv bterms hlen hrel =>
        r.ok hR termEnv bterms [] hlen hrel ArgsRel.nil }
  | .const fnName us =>
    let r := prev.compileSpine inlineBudget false cs numSlots (.const fnName us) lex []
    { cs := r.cs
      ext := r.ext
      code := r.code
      ok := fun hR termEnv bterms hlen hrel =>
        r.ok hR termEnv bterms [] hlen hrel ArgsRel.nil }

def compileSpineStep {env : Decls} {maxBytes : Nat}
    (compileDeclFn : DeclCompiler env maxBytes)
    (prev : ExprCompilerStep env maxBytes)
    (inlineBudget : Nat) (forceInlineBeta : Bool) {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) :
    SpineCompileRes env maxBytes cRoot cs.cache numSlots fn fnLex args :=
  match _ : fn with
  | .mdata _ fn' =>
    let r := prev.compileSpine inlineBudget forceInlineBeta cs numSlots fn' fnLex args
    { cs := r.cs, ext := r.ext, code := r.code, ok := r.ok }
  | .app f a =>
    let r := prev.compileSpine inlineBudget forceInlineBeta cs numSlots f fnLex ((a, fnLex) :: args)
    { cs := r.cs
      ext := r.ext
      code := r.code
      ok := fun hR termEnv fnTerms argTerms hlen hfn hargs =>
        r.ok hR termEnv fnTerms (readTerms a fnTerms :: argTerms) hlen hfn
          (ArgsRel.cons ⟨fnTerms, hfn, rfl⟩ hargs) }
  | .bvar i =>
    match hget : fnLex[i]? with
    | some (.inline e' savedLex) =>
      let r := prev.compileSpine inlineBudget forceInlineBeta cs numSlots e' savedLex args
      { cs := r.cs
        ext := r.ext
        code := r.code
        ok := fun hR termEnv fnTerms argTerms hlen hfn hargs => by
          obtain ⟨_, hb⟩ := hfn.lookup hget
          cases hb with
          | inline hsaved heq =>
            rw [readTerms_bvar, heq]
            exact r.ok hR termEnv _ argTerms hlen hsaved hargs }
    | _ =>
      match args with
      | [] =>
        let rf := prev.compileExpr inlineBudget cs numSlots fnLex (.bvar i)
        { cs := rf.cs, ext := rf.ext, code := rf.code,
          ok := fun hR termEnv fnTerms _ hlen hfn hargs => by
            cases hargs; exact rf.ok hR termEnv fnTerms hlen hfn }
      | a0 :: as0 =>
        let rf := prev.compileExpr inlineBudget cs numSlots fnLex (.bvar i)
        let ra := compileArgListAt prev inlineBudget rf.cs numSlots (a0 :: as0)
          (List.replicate (a0 :: as0).length .normal)
        { cs := ra.cs
          ext := fun hR => (rf.ext hR).trans (ra.ext hR)
          code := .app rf.code ra.codes
          ok := fun hR termEnv fnTerms argTerms hlen hfn hargs =>
            ValRep.codeValid_app (hargs.length_eq.symm.trans ra.sz_eq.symm)
              (ValRep.codeValid_mono_cache (ra.ext hR) (rf.ok hR termEnv fnTerms hlen hfn))
              (ra.ok hR termEnv argTerms hlen hargs) }
  | .lam nm dom body bi =>
    match args with
    | [] =>
      let rf := prev.compileExpr inlineBudget cs numSlots fnLex (.lam nm dom body bi)
      { cs := rf.cs, ext := rf.ext, code := rf.code,
        ok := fun hR termEnv fnTerms _ hlen hfn hargs => by
          cases hargs; exact rf.ok hR termEnv fnTerms hlen hfn }
    | a :: rest =>
      let cnt := bvarCount body 0
      let doInline := forceInlineBeta || cnt == 0 || isCheapArg a ||
        (cnt == 1 && !bvarUnderLam body 0)
      if doInline then
        let rb := prev.compileSpine inlineBudget forceInlineBeta cs
          numSlots body (.inline a.1 a.2 :: fnLex) rest
        { cs := rb.cs
          ext := rb.ext
          code := rb.code
          ok := fun hR termEnv fnTerms argTerms hlen hfn hargs => by
            cases hargs with
            | cons ha hrest =>
              obtain ⟨aTerms, haRel, rfl⟩ := ha
              have hcA : Spec.Term.Closed (readTerms a.1 aTerms) := readTerms_closed a.1 haRel
              have hrel' : LexRel termEnv (.inline a.1 a.2 :: fnLex)
                  (readTerms a.1 aTerms :: fnTerms) :=
                LexRel.cons hcA (BindRel.inline haRel rfl) hfn
              have hcv := rb.ok hR termEnv (readTerms a.1 aTerms :: fnTerms) _ hlen hrel' hrest
              rw [← subst_readTerms body hfn (readTerms a.1 aTerms)] at hcv
              refine ValRep.codeValid_of_reducesTo (fun _ => ?_) hcv
              exact (ReducesTo.beta (read_depth1_closed body hfn) hcA).appList hrest.closed }
      else
        let rA := prev.compileExpr inlineBudget cs numSlots a.2 a.1
        let rB := prev.compileSpine inlineBudget false rA.cs
          (numSlots + 1) body (.slot numSlots :: fnLex) rest
        { cs := rB.cs
          ext := fun hR => (rA.ext hR).trans (rB.ext hR)
          code := .letE rA.code rB.code
          ok := fun hR termEnv fnTerms argTerms hlen hfn hargs => by
            cases hargs with
            | cons ha hrest =>
              obtain ⟨aTerms, haRel, rfl⟩ := ha
              let tA := readTerms a.1 aTerms
              have hcA : Spec.Term.Closed tA := readTerms_closed a.1 haRel
              have hcvA := ValRep.codeValid_mono_cache (rB.ext hR) (rA.ok hR termEnv aTerms hlen haRel)
              have hlen' : (termEnv ++ [tA]).length = numSlots + 1 := by simp [hlen]
              have hlt : numSlots < (termEnv ++ [tA]).length := by omega
              have hval : (termEnv ++ [tA])[numSlots]'hlt = tA := by subst hlen; simp
              have hb0 : BindRel (termEnv ++ [tA]) (.slot numSlots) tA :=
                BindRel.slot hlt hval.symm
              have hrel' : LexRel (termEnv ++ [tA]) (.slot numSlots :: fnLex) (tA :: fnTerms) :=
                LexRel.cons hcA hb0 (hfn.mono_env [tA])
              have hcvB := rB.ok hR (termEnv ++ [tA]) (tA :: fnTerms) _ hlen' hrel'
                (hrest.mono_env [tA])
              rw [← subst_readTerms body hfn tA] at hcvB
              have hLet := ValRep.codeValid_bind hcvA hcvB
              refine ValRep.codeValid_of_reducesTo (fun _ => ?_) hLet
              exact (ReducesTo.beta (read_depth1_closed body hfn) hcA).appList hrest.closed }
  | .const fnName us =>
    let cExpr := Expr.const fnName us
    let ulen := us.length
    -- 1. Builtin `Nat.zero`
    if hZero : fnName == ``Nat.zero && ulen == 0 then
      have hz1 := (Bool.and_eq_true_iff.mp hZero).1
      have hz2 := (Bool.and_eq_true_iff.mp hZero).2
      have hfnEq : fnName = ``Nat.zero := beq_iff_eq.mp hz1
      have huEq : ulen = 0 := beq_iff_eq.mp hz2
      match args with
      | [] =>
        have hRed0 : ReducesTo env maxBytes (.const ``Nat.zero 0) (.lit (.natVal 0)) :=
          ⟨trivial, trivial, fun fuel extra sv hev => by
            cases fuel with
            | zero => simp [Spec.eval] at hev
            | succ f =>
              cases extra with
              | nil =>
                simp [Spec.eval, Spec.step] at hev
                subst hev
                exact ⟨1, rfl⟩
              | cons _ _ => simp [Spec.eval, Spec.step] at hev⟩
        { cs
          ext := fun _ => CacheExt.refl cs.cache
          code := .val (.nat 0)
          ok := fun _ termEnv _ _ _ _ hargs => by
            cases hargs
            change CodeValid env maxBytes cs.cache (.val (.nat 0)) termEnv (.const fnName ulen)
            rw [hfnEq, huEq]
            exact ValRep.codeValid_of_reducesTo (fun _ => hRed0) (ValRep.codeValid_natLit 0) }
      | a0 :: as0 => mkStuckSpine cs `natZeroArity numSlots cExpr fnLex (a0 :: as0)
    -- 2. Builtin `Nat.succ`
    else if hSucc : fnName == ``Nat.succ && ulen == 0 then
      have hs1 := (Bool.and_eq_true_iff.mp hSucc).1
      have hs2 := (Bool.and_eq_true_iff.mp hSucc).2
      have hfnEq : fnName = ``Nat.succ := beq_iff_eq.mp hs1
      have huEq : ulen = 0 := beq_iff_eq.mp hs2
      if hLt : args.length < 1 then
        etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args 1 hLt
      else if hGt : 1 < args.length then
        peelExtraSpineAt prev inlineBudget cs numSlots cExpr fnLex args 1 hGt
      else
        let ra := compileArgListAt prev inlineBudget cs numSlots args [.normal]
        { cs := ra.cs
          ext := ra.ext
          code := .prim (.nat .succ) ra.codes
          ok := fun hR termEnv _ argTerms hlen _ hargs => by
            change CodeValid env maxBytes ra.cs.cache (.prim (.nat .succ) ra.codes)
              termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
            rw [hfnEq, huEq]
            exact ValRep.codeValid_natOp .succ (hargs.length_eq.symm.trans ra.sz_eq.symm)
              (ra.ok hR termEnv argTerms hlen hargs) }
    -- 3. Builtin binary `NatOp`
    else if hNatOp : ulen == 0 && (natOpOfName? fnName).isSome then
      match hOp : natOpOfName? fnName with
      | none => mkStuckSpine cs fnName numSlots cExpr fnLex args
      | some op =>
        have huEq : ulen = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hNatOp).1
        have hOpName : op.constName = fnName := natOpOfName?_constName hOp
        if hLt : args.length < 2 then
          etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args 2 hLt
        else if hGt : 2 < args.length then
          peelExtraSpineAt prev inlineBudget cs numSlots cExpr fnLex args 2 hGt
        else
          let ra := compileArgListAt prev inlineBudget cs numSlots args [.normal, .normal]
          { cs := ra.cs
            ext := ra.ext
            code := .prim (.nat op) ra.codes
            ok := fun hR termEnv _ argTerms hlen _ hargs => by
              change CodeValid env maxBytes ra.cs.cache (.prim (.nat op) ra.codes)
                termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
              rw [← hOpName, huEq]
              exact ValRep.codeValid_natOp op (hargs.length_eq.symm.trans ra.sz_eq.symm)
                (ra.ok hR termEnv argTerms hlen hargs) }
    -- 4. Builtin `Eq.rec` (at 2 universe levels when `Spec.hasEqRec env = true`)
    else if hEqRec : fnName == ``Eq.rec && ulen == 2 && Spec.hasEqRec env then
      have he12 := (Bool.and_eq_true_iff.mp hEqRec).1
      have hHasEq := (Bool.and_eq_true_iff.mp hEqRec).2
      have hfnEq : fnName = ``Eq.rec := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).1
      have huEq : ulen = 2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he12).2
      if hLt : args.length < 6 then
        etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args 6 hLt
      else
        have _ : 6 ≤ args.length := by omega
        let tyArg := args[0]'(by omega)
        let pfArg := args[5]'(by omega)
        let extraModes := List.replicate (args.length - 6) ArgMode.normal
        if hQTr : argIsAppOfArity pfArg ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport env then
          let modes := [.erased, .erased, .erased, .normal, .normal, .erased] ++ extraModes
          let ra := compileArgListAt prev inlineBudget cs numSlots args modes
          { cs := ra.cs
            ext := ra.ext
            code := .prim .quotRecCheck ra.codes
            ok := fun hR termEnv _ argTerms hlen _ hargs => by
              have hLenAT : 6 ≤ argTerms.length := by have := hargs.length_eq; omega
              match argTerms, hLenAT with
              | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: extraTerms, _ =>
                have ⟨hq1, hq2⟩ := Bool.and_eq_true_iff.mp hQTr
                have hPfRel : ArgRel termEnv pfArg t5 :=
                  hargs.getElem_rel 5 (by omega) (by simp)
                have hPfOk : (t5.isAppOfArity ``Quot.liftIndepPr1 6 && Spec.hasQuotTransport env) = true := by
                  simp [argIsAppOfArity_sound hPfRel hq1, hq2]
                change CodeValid env maxBytes ra.cs.cache (.prim .quotRecCheck ra.codes)
                  termEnv (Spec.Term.appList (.const fnName ulen)
                    ([t0, t1, t2, t3, t4, t5] ++ extraTerms))
                rw [hfnEq, huEq]
                exact ValRep.codeValid_quotRecCheck hHasEq hPfOk
                  (hargs.length_eq.symm.trans ra.sz_eq.symm)
                  (ra.ok hR termEnv ([t0, t1, t2, t3, t4, t5] ++ extraTerms) hlen hargs) }
        else if hSkip : argIsAppOfArity pfArg ``Eq.refl 2 || argIsProp env tyArg then
          let minArg := args[3]'(by omega)
          let extraArgs := args.drop 6
          let rMin := prev.compileSpine inlineBudget forceInlineBeta cs numSlots minArg.1 minArg.2 extraArgs
          { cs := rMin.cs
            ext := rMin.ext
            code := rMin.code
            ok := fun hR termEnv _ argTerms hlen _ hargs => by
              have hLenAT : 6 ≤ argTerms.length := by have := hargs.length_eq; omega
              match argTerms, hLenAT with
              | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: extraTerms, _ =>
                have hTyRel : ArgRel termEnv tyArg t0 := hargs.getElem_rel 0 (by omega) (by simp)
                have hMinRel : ArgRel termEnv minArg t3 := hargs.getElem_rel 3 (by omega) (by simp)
                have hPfRel : ArgRel termEnv pfArg t5 := hargs.getElem_rel 5 (by omega) (by simp)
                have hSkipSpec : (t5.isAppOfArity ``Eq.refl 2 || t0.isProp env 0) = true := by
                  rcases Bool.or_eq_true_iff.mp hSkip with h1 | h2
                  · simp [argIsAppOfArity_sound hPfRel h1]
                  · simp [argIsProp_sound hTyRel h2]
                have hRed := ValRep.reducesTo_eqRec_skip (maxBytes := maxBytes)
                  hHasEq hSkipSpec hargs.closed
                change CodeValid env maxBytes rMin.cs.cache rMin.code termEnv
                  (Spec.Term.appList (.const fnName ulen)
                    ([t0, t1, t2, t3, t4, t5] ++ extraTerms))
                rw [hfnEq, huEq]
                refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
                obtain ⟨mTerms, hmRel, hmeq⟩ := hMinRel
                rw [hmeq]
                have hExtraRel : ArgsRel termEnv extraArgs extraTerms := by
                  simpa [extraArgs] using hargs.drop 6
                exact rMin.ok hR termEnv mTerms extraTerms hlen hmRel hExtraRel }
        else
          let modes := [.erased, .normal, .erased, .normal, .normal, .erased] ++ extraModes
          let ra := compileArgListAt prev inlineBudget cs numSlots args modes
          { cs := ra.cs
            ext := ra.ext
            code := .prim .eqRec ra.codes
            ok := fun hR termEnv _ argTerms hlen _ hargs => by
              have hLenAT : 6 ≤ argTerms.length := by have := hargs.length_eq; omega
              match argTerms, hLenAT with
              | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: extraTerms, _ =>
                change CodeValid env maxBytes ra.cs.cache (.prim .eqRec ra.codes)
                  termEnv (Spec.Term.appList (.const fnName ulen)
                    ([t0, t1, t2, t3, t4, t5] ++ extraTerms))
                rw [hfnEq, huEq]
                exact ValRep.codeValid_eqRec hHasEq
                  (hargs.length_eq.symm.trans ra.sz_eq.symm)
                  (ra.ok hR termEnv ([t0, t1, t2, t3, t4, t5] ++ extraTerms) hlen hargs) }
    -- 5. Non-primitive environment declarations
    else if hNotPrimB : isPrimitiveConst fnName ulen == false then
      have hNotPrim : ∀ fuel, Spec.primitive? env maxBytes fuel fnName ulen = none :=
        not_primitive? (by simpa using hNotPrimB)
      match hFind : env.find? fnName with
      | none => mkStuckSpine cs fnName numSlots cExpr fnLex args
      | some info =>
        if hLvlB : info.levelParams.length == ulen then
          have hLvl : info.levelParams.length = ulen := beq_iff_eq.mp hLvlB
          match hInfo : info with
          | .thmInfo ti =>
            match hPC : Spec.proofConstructor? env ti.type args.length with
            | some ci =>
              if hNz : ci.name != ``Nat.zero && ci.name != ``Nat.succ then
                have hnz1 := (Bool.and_eq_true_iff.mp hNz).1
                have hnz2 := (Bool.and_eq_true_iff.mp hNz).2
                { cs
                  ext := fun _ => CacheExt.refl cs.cache
                  code := .ctor ci.name 0 (Array.replicate ci.numFields (.stuck `thmField))
                  ok := fun _ termEnv _ argTerms _ _ hargs => by
                    have hPC' : Spec.proofConstructor? env ti.type argTerms.length = some ci := by
                      rwa [← hargs.length_eq]
                    exact ValRep.codeValid_thmEta (hInfo ▸ hFind) hNotPrim
                      (by simpa using hnz1) (by simpa using hnz2)
                      hLvl hPC' (fun _ => hargs.closed) }
              else
                mkErasedSpine cs numSlots cExpr fnLex args
            | none => mkErasedSpine cs numSlots cExpr fnLex args
          | .inductInfo ind =>
            if hMono : ulen == 0 && args.length == ind.numParams + ind.numIndices then
              have hu0 := (Bool.and_eq_true_iff.mp hMono).1
              have hArB := (Bool.and_eq_true_iff.mp hMono).2
              have huEq0 : ulen = 0 := beq_iff_eq.mp hu0
              let ra := compileArgListAt prev inlineBudget cs numSlots args
                (List.replicate args.length .normal)
              { cs := ra.cs
                ext := ra.ext
                code := .type (some fnName) ra.codes
                ok := fun hR termEnv _ argTerms hlen _ hargs => by
                  change CodeValid env maxBytes ra.cs.cache (.type (some fnName) ra.codes)
                    termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
                  rw [huEq0]
                  exact ValRep.codeValid_type_induct (hInfo ▸ hFind)
                    (huEq0 ▸ hNotPrim) (huEq0 ▸ hLvl)
                    (hargs.length_eq.symm.trans (beq_iff_eq.mp hArB))
                    (hargs.length_eq.symm.trans ra.sz_eq.symm)
                    (ra.ok hR termEnv argTerms hlen hargs) }
            else
              mkErasedSpine cs numSlots cExpr fnLex args
          | .ctorInfo ci =>
            let arity := ci.numParams + ci.numFields
            if hLt : args.length < arity then
              etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args arity hLt
            else if hGt : arity < args.length then
              peelExtraSpineAt prev inlineBudget cs numSlots cExpr fnLex args arity hGt
            else if hNz : fnName != ``Nat.zero && fnName != ``Nat.succ then
              have hArEq : args.length = ci.numParams + ci.numFields := by omega
              have hnz1 := (Bool.and_eq_true_iff.mp hNz).1
              have hnz2 := (Bool.and_eq_true_iff.mp hNz).2
              let fieldArgs := args.drop ci.numParams
              let modes := ctorFieldModes env fnName ci
              let ra := compileArgListAt prev inlineBudget cs numSlots fieldArgs modes
              if hPP : fnName == ``PProd.mk && ra.codes.size == 2 then
                have hpp1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hPP).1
                have hpp2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hPP).2
                { cs := ra.cs
                  ext := ra.ext
                  code := .pprod (ra.codes[0]'(by omega)) (ra.codes[1]'(by omega))
                  ok := fun hR termEnv _ argTerms hlen _ hargs => by
                    have hTotLen : argTerms.length = ci.numParams + ci.numFields :=
                      hargs.length_eq.symm.trans hArEq
                    let paramTerms := argTerms.take ci.numParams
                    let fieldTerms := argTerms.drop ci.numParams
                    have hsplit : argTerms = paramTerms ++ fieldTerms :=
                      (list_take_append_drop ci.numParams argTerms).symm
                    have hPLen : paramTerms.length = ci.numParams := by
                      simp [paramTerms, list_length_take]; omega
                    have hFLen : fieldTerms.length = ci.numFields := by
                      simp [fieldTerms, list_length_drop]; omega
                    have hTwo : fieldTerms.length = 2 := by
                      have hdl := (hargs.drop ci.numParams).length_eq
                      have hrsz := ra.sz_eq
                      dsimp [fieldTerms, fieldArgs] at hrsz ⊢
                      omega
                    change CodeValid env maxBytes ra.cs.cache
                      (.pprod (ra.codes[0]'(by omega)) (ra.codes[1]'(by omega)))
                      termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
                    rw [hsplit]
                    subst hpp1
                    exact ValRep.codeValid_pprod (hInfo ▸ hFind) hNotPrim hLvl
                      hPLen hFLen hTwo (fun _ => (hargs.take ci.numParams).closed)
                      (ra.ok hR termEnv fieldTerms hlen (hargs.drop ci.numParams) 0 (by omega))
                      (ra.ok hR termEnv fieldTerms hlen (hargs.drop ci.numParams) 1 (by omega)) }
              else
                { cs := ra.cs
                  ext := ra.ext
                  code := .ctor fnName ci.cidx ra.codes
                  ok := fun hR termEnv _ argTerms hlen _ hargs => by
                    have hTotLen : argTerms.length = ci.numParams + ci.numFields :=
                      hargs.length_eq.symm.trans hArEq
                    let paramTerms := argTerms.take ci.numParams
                    let fieldTerms := argTerms.drop ci.numParams
                    have hsplit : argTerms = paramTerms ++ fieldTerms :=
                      (list_take_append_drop ci.numParams argTerms).symm
                    have hPLen : paramTerms.length = ci.numParams := by
                      simp [paramTerms, list_length_take]; omega
                    have hFLen : fieldTerms.length = ci.numFields := by
                      simp [fieldTerms, list_length_drop]; omega
                    have hCLen : fieldTerms.length = ra.codes.size := by
                      have hdl := (hargs.drop ci.numParams).length_eq
                      have hrsz := ra.sz_eq
                      dsimp [fieldTerms, fieldArgs] at hrsz ⊢
                      omega
                    change CodeValid env maxBytes ra.cs.cache
                      (.ctor fnName ci.cidx ra.codes)
                      termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
                    rw [hsplit]
                    exact ValRep.codeValid_ctor (hInfo ▸ hFind) hNotPrim
                      (by simpa using hnz1) (by simpa using hnz2) hLvl
                      hPLen hFLen hCLen (fun _ => (hargs.take ci.numParams).closed)
                      (ra.ok hR termEnv fieldTerms hlen (hargs.drop ci.numParams)) }
            else
              mkStuckSpine cs fnName numSlots cExpr fnLex args
          | .quotInfo qi =>
            match hKind : qi.kind with
            | .ctor =>
              if hLt : args.length < 3 then
                etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args 3 hLt
              else if hGt : 3 < args.length then
                peelExtraSpineAt prev inlineBudget cs numSlots cExpr fnLex args 3 hGt
              else
                have hEq3 : args.length = 3 := by omega
                let xArg := args[2]'(by omega)
                let rx := prev.compileExpr inlineBudget cs numSlots xArg.2 xArg.1
                { cs := rx.cs
                  ext := rx.ext
                  code := .prim .quotMk #[.erased, .erased, rx.code]
                  ok := fun hR termEnv _ argTerms hlen _ hargs => by
                    have hAT3 : argTerms.length = 3 := hargs.length_eq.symm.trans hEq3
                    match argTerms, hAT3 with
                    | [tA, tR, tX], _ =>
                      have hXRel : ArgRel termEnv xArg tX :=
                        hargs.getElem_rel 2 (by omega) (by simp)
                      obtain ⟨xTerms, hxLex, hxeq⟩ := hXRel
                      have hcvX : CodeValid env maxBytes rx.cs.cache rx.code termEnv tX := by
                        rw [hxeq]; exact rx.ok hR termEnv xTerms hlen hxLex
                      exact ValRep.codeValid_quotMk (hInfo ▸ hFind) hNotPrim hLvl hKind
                        (fun _ => hargs.closed tA (by simp))
                        (fun _ => hargs.closed tR (by simp)) hcvX }
            | .lift =>
              if hLt : args.length < 6 then
                etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args 6 hLt
              else
                let extraModes := List.replicate (args.length - 6) ArgMode.normal
                let modes := [.erased, .erased, .erased, .normal, .erased, .normal] ++ extraModes
                let ra := compileArgListAt prev inlineBudget cs numSlots args modes
                { cs := ra.cs
                  ext := ra.ext
                  code := .prim .quotLift ra.codes
                  ok := fun hR termEnv _ argTerms hlen _ hargs => by
                    have hGe6 : 6 ≤ argTerms.length := by have := hargs.length_eq; omega
                    match argTerms, hGe6 with
                    | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: extraTerms, _ =>
                      exact ValRep.codeValid_quotLift (hInfo ▸ hFind) hNotPrim hLvl hKind
                        (hargs.length_eq.symm.trans ra.sz_eq.symm)
                        (ra.ok hR termEnv ([t0, t1, t2, t3, t4, t5] ++ extraTerms) hlen hargs) }
            | _ => mkStuckSpine cs fnName numSlots cExpr fnLex args
          | .recInfo r =>
            match hInd : env.find? r.getMajorInduct with
            | some (.inductInfo ind) =>
              match hSort : ind.type.getForallBody with
              | .sort u =>
                if hCan : Spec.canReduceRec r ind u then
                  if hFirstLe : r.getFirstIndexIdx ≤ r.getMajorIdx + 1 then
                    let recArity := r.getMajorIdx + 1
                    if hLt : args.length < recArity then
                      etaExpandSpineAt prev inlineBudget cs numSlots cExpr fnLex args recArity hLt
                    else if hGt : recArity < args.length then
                      peelExtraSpineAt prev inlineBudget cs numSlots cExpr fnLex args recArity hGt
                    else
                      have hArEq : args.length = r.getMajorIdx + 1 := by omega
                      -- Path A: inline `Code.cases` when non-recursive or `casesOn` / `match`
                      if canInlineCases env r args then
                        let majArg := args[r.getMajorIdx]'(by omega)
                        let rMaj := prev.compileExpr inlineBudget cs numSlots majArg.2 majArg.1
                        let rBrs := compileInlineCasesBranchesAt prev inlineBudget
                          rMaj.cs numSlots fnName ulen r ind u (hInfo ▸ hFind) hNotPrim hLvl
                          hInd hSort hCan hFirstLe args ind.ctors
                        { cs := rBrs.cs
                          ext := fun hR => (rMaj.ext hR).trans (rBrs.ext hR)
                          code := .cases ind.name rMaj.code rBrs.branches
                          ok := fun hR termEnv _ argTerms hlen _ hargs => by
                            have hMajRel : ArgRel termEnv majArg
                                (argTerms[r.getMajorIdx]'(by have := hargs.length_eq; omega)) :=
                              hargs.getElem_rel r.getMajorIdx (by omega)
                                (by have := hargs.length_eq; omega)
                            obtain ⟨mTerms, hmLex, hmeq⟩ := hMajRel
                            have hMajCv : CodeValid env maxBytes rBrs.cs.cache rMaj.code termEnv
                                (argTerms[r.getMajorIdx]'(by have := hargs.length_eq; omega)) := by
                              rw [hmeq]
                              exact ValRep.codeValid_mono_cache (rBrs.ext hR)
                                (rMaj.ok hR termEnv mTerms hlen hmLex)
                            exact ValRep.codeValid_cases ind
                              (fun _ => Spec.Term.Closed.appList trivial hargs.closed)
                              hMajCv
                              (fun i hi sv fieldTerms hlenF hclosedF hevalMaj hunp =>
                                rBrs.ok hR termEnv argTerms hlen hargs hArEq i hi sv fieldTerms
                                  hlenF hclosedF hevalMaj hunp) }
                      -- Path B: cached mutual/nested recursor group with delayed `ih`s & 0-arg minors
                      else
                        match ensureRecCompiled cs fnName ulen with
                        | none => mkStuckSpine cs fnName numSlots cExpr fnLex args
                        | some recRes =>
                          let callIdx := recRes.declIdx
                          let modes := recArgModes r
                          let ra := compileArgListAt prev inlineBudget recRes.cs numSlots args modes
                          { cs := ra.cs
                            ext := fun hR => (recRes.ext hR).trans (ra.ext hR)
                            code := .call callIdx ra.codes
                            ok := fun hR termEnv _ argTerms hlen _ hargs => by
                              have hcv := ValRep.codeValid_call
                                ((ra.ext hR) callIdx recRes.decl (recRes.getDecl hR))
                                (hargs.length_eq.symm.trans ra.sz_eq.symm)
                                (ra.ok hR termEnv argTerms hlen hargs)
                              rwa [recRes.name_eq, recRes.lvls_eq] at hcv }
                  else mkStuckSpine cs fnName numSlots cExpr fnLex args
                else mkStuckSpine cs fnName numSlots cExpr fnLex args
              | _ => mkStuckSpine cs fnName numSlots cExpr fnLex args
            | _ => mkStuckSpine cs fnName numSlots cExpr fnLex args
          | .defnInfo d =>
            if hSafe : d.safety == .safe then
              match shouldInlineDef fnName d args.length inlineBudget with
              | some shortCircuit =>
                let rInl := prev.compileSpine (inlineBudget - 1) shortCircuit
                  cs numSlots d.value [] args
                { cs := rInl.cs
                  ext := rInl.ext
                  code := rInl.code
                  ok := fun hR termEnv _ argTerms hlen _ hargs => by
                    have hRed := (ValRep.reducesTo_defn (hInfo ▸ hFind) hNotPrim
                      hLvl hSafe).appList hargs.closed
                    refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
                    have hcv := rInl.ok hR termEnv [] argTerms hlen LexRel.nil hargs
                    simpa [readTerms_nil] using hcv }
              | none =>
                match cs.cache.findEntry? fnName with
                | some .unknown => mkStuckSpine cs fnName numSlots cExpr fnLex args
                | some (.compiled idx) =>
                  match hGet : cs.cache.getDecl? idx with
                  | some decl =>
                    if hMatch : decl.name == fnName && decl.numLevels == ulen then
                      have hm1 := (Bool.and_eq_true_iff.mp hMatch).1
                      have hm2 := (Bool.and_eq_true_iff.mp hMatch).2
                      let ra := compileArgListAt prev inlineBudget cs numSlots args
                        (List.replicate args.length .normal)
                      { cs := ra.cs
                        ext := ra.ext
                        code := .call idx ra.codes
                        ok := fun hR termEnv _ argTerms hlen _ hargs => by
                          have hcv := ValRep.codeValid_call ((ra.ext hR) idx decl hGet)
                            (hargs.length_eq.symm.trans ra.sz_eq.symm)
                            (ra.ok hR termEnv argTerms hlen hargs)
                          rwa [beq_iff_eq.mp hm1, beq_iff_eq.mp hm2] at hcv }
                    else
                      mkStuckSpine cs fnName numSlots cExpr fnLex args
                  | none => mkStuckSpine cs fnName numSlots cExpr fnLex args
                | none =>
                  match compileDeclFn cs fnName ulen d (hInfo ▸ hFind)
                      hNotPrim hLvl hSafe with
                  | none => mkStuckSpine cs `declFuel numSlots cExpr fnLex args
                  | some declRes =>
                    let callIdx := declRes.declIdx
                    let ra := compileArgListAt prev inlineBudget declRes.cs numSlots args
                      (List.replicate args.length .normal)
                    { cs := ra.cs
                      ext := fun hR => (declRes.ext hR).trans (ra.ext hR)
                      code := .call callIdx ra.codes
                      ok := fun hR termEnv _ argTerms hlen _ hargs => by
                        have hcv := ValRep.codeValid_call
                          ((ra.ext hR) callIdx declRes.decl (declRes.getDecl hR))
                          (hargs.length_eq.symm.trans ra.sz_eq.symm)
                          (ra.ok hR termEnv argTerms hlen hargs)
                        rwa [declRes.name_eq, declRes.lvls_eq] at hcv }
            else
              mkUnknownSpine cs fnName numSlots cExpr fnLex args
          | .axiomInfo _ | .opaqueInfo _ =>
            mkUnknownSpine cs fnName numSlots cExpr fnLex args
        else
          mkStuckSpine cs fnName numSlots cExpr fnLex args
    -- 6. Unsupported / unreduced primitives (`ByteArray.size`, `ByteArray.getAsNat!`, `Eq.rec` without `hasEqRec`)
    else
      mkStuckSpine cs fnName numSlots cExpr fnLex args
  | other =>
    match args with
    | [] =>
      let rf := prev.compileExpr inlineBudget cs numSlots fnLex other
      { cs := rf.cs, ext := rf.ext, code := rf.code,
        ok := fun hR termEnv fnTerms _ hlen hfn hargs => by
          cases hargs; exact rf.ok hR termEnv fnTerms hlen hfn }
    | a0 :: as0 =>
      let rf := prev.compileExpr inlineBudget cs numSlots fnLex other
      let ra := compileArgListAt prev inlineBudget rf.cs numSlots (a0 :: as0)
        (List.replicate (a0 :: as0).length .normal)
      { cs := ra.cs
        ext := fun hR => (rf.ext hR).trans (ra.ext hR)
        code := .app rf.code ra.codes
        ok := fun hR termEnv fnTerms argTerms hlen hfn hargs =>
          ValRep.codeValid_app (hargs.length_eq.symm.trans ra.sz_eq.symm)
            (ValRep.codeValid_mono_cache (ra.ext hR) (rf.ok hR termEnv fnTerms hlen hfn))
            (ra.ok hR termEnv argTerms hlen hargs) }

def mkExprCompiler {env : Decls} {maxBytes : Nat}
    (compileDeclFn : DeclCompiler env maxBytes) :
    Nat → ExprCompilerStep env maxBytes
  | 0 =>
    { compileExpr := fun _ _ cs numSlots lex e =>
        mkStuckExpr cs `compileFuel numSlots lex e
      compileSpine := fun _ _ _ cs numSlots fn fnLex args =>
        mkStuckSpine cs `compileFuel numSlots fn fnLex args }
  | fuel' + 1 =>
    let prev := mkExprCompiler compileDeclFn fuel'
    { compileExpr := compileExprStep prev
      compileSpine := compileSpineStep compileDeclFn prev }

def compileDefDecl {env : Decls} {maxBytes : Nat} (exprFuel inlineBudget : Nat) :
    Nat → DeclCompiler env maxBytes
  | 0, _, _, _, _, _, _, _, _, _ => none
  | declFuel' + 1, _, cs, fnName, ulen, d, hFind, hNotPrim, hLvl, hSafe =>
    let rawArity := countHeadLams d.value
    let arity := if rawArity ≤ 32 then rawArity else 32
    let comp := mkExprCompiler (compileDefDecl exprFuel inlineBudget declFuel') exprFuel
    let rBody := comp.compileSpine inlineBudget false cs arity
      d.value [] (slotArgs 0 arity)
    let decl : Decl := {
      name := fnName
      numLevels := ulen
      arity
      code := rBody.code
    }
    let added := rBody.cs.cache.addDecl fnName decl
    let idx := added.1
    let c' := added.2
    have hExtAdd : Cache.Valid env maxBytes _ → CacheExt rBody.cs.cache c' :=
      fun hR => CacheExt.addDecl (rBody.cs.valid hR).1 fnName decl
    have hComp : Cache.Valid env maxBytes _ → CompiledDecl env maxBytes c' decl := by
      intro hR
      refine (ValRep.compiledDecl_of_codeValid fun argTerms hlenArgs hclosedArgs => ?_).mono_cache (hExtAdd hR)
      have hRed := (ValRep.reducesTo_defn hFind hNotPrim hLvl hSafe).appList hclosedArgs
      refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
      have hSlots : ArgsRel argTerms (slotArgs 0 arity) argTerms := by
        have hlen' : arity = argTerms.length := hlenArgs.symm
        rw [hlen']
        refine slotArgs_rel 0 argTerms hclosedArgs (by simp) (fun k _ => by simp)
      have hcv := rBody.ok hR argTerms [] argTerms hlenArgs LexRel.nil hSlots
      simpa [readTerms_nil] using hcv
    have hValid' : Cache.Valid env maxBytes _ → Cache.Valid env maxBytes c' :=
      fun hR => Cache.valid_addDecl (rBody.cs.valid hR) fnName decl (hComp hR)
    have hGet : Cache.Valid env maxBytes _ → c'.getDecl? idx = some decl := by
      intro hR
      have hwf := (rBody.cs.valid hR).1
      unfold Cache.getDecl?
      dsimp [c', idx, added, Cache.addDecl]
      rw [PArray.get?_eq (PArray.wf_push hwf),
        PArray.toList_push hwf,
        PArray.size_eq hwf,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    some {
      declIdx := idx
      decl
      cs := ⟨c', hValid'⟩
      ext := fun hR => (rBody.ext hR).trans (hExtAdd hR)
      getDecl := hGet
      name_eq := rfl
      lvls_eq := rfl
    }

theorem ensureStdInit_valid {env : Decls} {maxBytes : Nat} {cache cStd : Cache}
    (hc : Cache.Valid env maxBytes cache)
    (hens : Run.ensureStdInit env cache = some cStd) :
    Cache.Valid env maxBytes cStd := by
  unfold Run.ensureStdInit at hens
  cases hsi : cache.stdInit with
  | true =>
    simp only [hsi, ite_true, Option.some.injEq] at hens
    subst hens; exact hc
  | false =>
    simp only [hsi, Bool.false_eq_true, ite_false] at hens
    split at hens <;> simp at hens
    next hchk =>
      subst hens
      exact Cache.valid_markStdInit hc hchk

/-! ## Top-level entry point `evaluate` and soundness theorems -/

public section

def defaultFuel : Nat := 16777216
def defaultMaxDepth : Nat := 4096
def defaultMaxBytes : Nat := 134217728
def defaultDeclFuel : Nat := 8192
def defaultExprFuel : Nat := 32768
def defaultInlineBudget : Nat := 8

/--
Compiles and evaluates a closed Boolean kernel `Expr` in the VM, returning the `RunResult`
and monotonically updated persistent `Cache`.
-/
def evaluate (env : Decls) (cache : Cache) (e : Expr)
    (fuel : Nat := defaultFuel)
    (maxDepth : Nat := defaultMaxDepth)
    (maxBytes : Nat := defaultMaxBytes) : Run.RunResult × Cache :=
  if e.hasLooseBVars || e.hasFVar || e.hasMVar then
    ({ answer := .undef, reason := `openExpr }, cache)
  else
    match Run.ensureStdInit env cache with
    | none => ({ answer := .undef, reason := `nonStdInit }, cache)
    | some cStd =>
      let comp := mkExprCompiler
        (compileDefDecl defaultExprFuel defaultInlineBudget defaultDeclFuel)
        defaultExprFuel
      let r := comp.compileExpr defaultInlineBudget
        (CacheState.init env maxBytes cStd) 0 [] e
      (Run.execute env r.cs.cache r.code fuel maxDepth maxBytes, r.cs.cache)

theorem evaluate_cache_valid {env : Decls} {cache : Cache} {e : Expr}
    {fuel maxDepth maxBytes : Nat}
    (hc : Cache.Valid env maxBytes cache) :
    Cache.Valid env maxBytes (evaluate env cache e fuel maxDepth maxBytes).2 := by
  unfold evaluate
  cases hOpen : (e.hasLooseBVars || e.hasFVar || e.hasMVar) with
  | true => simp [hc]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hens : Run.ensureStdInit env cache with
    | none => exact hc
    | some cStd =>
      dsimp only
      let comp := mkExprCompiler (env := env) (maxBytes := maxBytes)
        (compileDefDecl defaultExprFuel defaultInlineBudget defaultDeclFuel)
        defaultExprFuel
      exact (comp.compileExpr defaultInlineBudget
        (CacheState.init env maxBytes cStd) 0 [] e).cs.valid (ensureStdInit_valid hc hens)

theorem evaluate_sound {env : Decls} {cache : Cache} {e : Expr}
    {fuel maxDepth maxBytes : Nat} {b : Bool}
    (hc : Cache.Valid env maxBytes cache)
    (he : (evaluate env cache e fuel maxDepth maxBytes).1.answer =
      if b then .true else .false) :
    ∃ specFuel, Spec.evalBool env e specFuel maxBytes = if b then .true else .false := by
  unfold evaluate at he
  cases hOpen : (e.hasLooseBVars || e.hasFVar || e.hasMVar) with
  | true =>
    simp only [hOpen, ite_true] at he
    cases b <;> simp at he
  | false =>
    simp only [hOpen, Bool.false_eq_true, ite_false] at he
    cases hens : Run.ensureStdInit env cache with
    | none =>
      simp only [hens] at he
      cases b <;> simp at he
    | some cStd =>
      simp only [hens] at he
      have hcStd : Cache.Valid env maxBytes cStd := ensureStdInit_valid hc hens
      let comp := mkExprCompiler (env := env) (maxBytes := maxBytes)
        (compileDefDecl defaultExprFuel defaultInlineBudget defaultDeclFuel)
        defaultExprFuel
      let r := comp.compileExpr defaultInlineBudget
        (CacheState.init env maxBytes cStd) 0 [] e
      have hCache' : Cache.Valid env maxBytes r.cs.cache := r.cs.valid hcStd
      have hCode : CodeValid env maxBytes r.cs.cache r.code [] (Spec.term e) := by
        simpa [readTerms_nil] using r.ok hcStd [] [] rfl LexRel.nil
      exact ValRep.execute_evalBool_sound hCache' hOpen hCode he

end

end Lean.Kernel.VM
