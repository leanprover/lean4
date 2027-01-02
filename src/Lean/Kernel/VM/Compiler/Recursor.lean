/-
Copyright (c) 2027 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

prelude
public import Lean.Kernel.VM.Compiler.Arrays

/-!
# Universal `.recInfo` compiler

Provides:
1. Inline `casesOn` / `match` eligibility analysis (`canInlineCases`) and recursor argument
   modes (`recArgModes`).
2. Self-contained compilation of single, indexed, mutual, and nested `.recInfo` groups
   (including `brecOn` / `brecOn_1` auxiliary recursors such as `Nested.rec_1`) with
   erased parameters/motives/indices, lazy 0-arg minor premises, and memoized `Code.delay`
   inductive hypotheses.
-/

namespace Lean.Kernel.VM

/-! ## Recursor argument modes and inline `Code.cases` eligibility (`canInlineCases`) -/

@[expose] public section

def recArgModes (r : RecursorVal) : List ArgMode :=
  List.replicate (r.numParams + r.numMotives) .erased ++
  List.replicate r.numMinors .delayNonLam ++
  List.replicate r.numIndices .erased ++
  [.normal]

def exprHasRecConst (env : Decls) : Expr → Bool
  | .const n _ => ((env.find? n) matches some (.recInfo _))
  | .app f a => exprHasRecConst env f || exprHasRecConst env a
  | .lam _ _ b _ => exprHasRecConst env b
  | .letE _ _ v b _ => exprHasRecConst env v || exprHasRecConst env b
  | .proj _ _ s => exprHasRecConst env s
  | .mdata _ b => exprHasRecConst env b
  | _ => false

def getAppHeadAndCount : Expr → Nat → Expr × Nat
  | .app f _, acc => getAppHeadAndCount f (acc + 1)
  | .mdata _ b, acc => getAppHeadAndCount b acc
  | e, acc => (e, acc)

def bindersUnusedBelow : Nat → Expr → Bool
  | 0, _ => true
  | k + 1, e => !e.hasLooseBVar k && bindersUnusedBelow k e

def canInlineCases (env : Decls) (r : RecursorVal) (recArgs : List SpineArg) : Bool :=
  if r.rules.all fun rule => !exprHasRecConst env rule.rhs then
    true
  else
    r.rules.all fun rule => Id.run do
      let depth := r.getFirstIndexIdx + rule.nfields
      let some rhsBody := stripHeadLams depth rule.rhs | return false
      let (headExpr, totalApplied) := getAppHeadAndCount rhsBody 0
      let .bvar bidx := headExpr | return false
      if bidx < rule.nfields || bidx ≥ depth || totalApplied < rule.nfields then
        return false
      let recArgIdx := depth - 1 - bidx
      let nihs := totalApplied - rule.nfields
      if nihs == 0 then
        return true
      let some minorArg := recArgs[recArgIdx]? | return false
      let (minorExpr, _) := resolveArg 8 minorArg
      let some minorBody := stripHeadLams totalApplied minorExpr | return false
      return bindersUnusedBelow nihs minorBody

end

/-! ## Self-contained mutual/nested `.recInfo` group compiler -/

public structure EnsureRecRes (env : Decls) (maxBytes : Nat) (cRoot cIn : Cache)
    (rName : Name) (ulen : Nat) where
  declIdx : Nat
  decl    : Decl
  cs      : CacheState env maxBytes cRoot
  ext     : Cache.Valid env maxBytes cRoot → CacheExt cIn cs.cache
  getDecl : Cache.Valid env maxBytes cRoot → cs.cache.getDecl? declIdx = some decl
  name_eq : decl.name = rName
  lvls_eq : decl.numLevels = ulen

structure RecSpec (env : Decls) (maxBytes : Nat) where
  name      : Name
  numLevels : Nat
  info      : ConstantInfo
  recVal    : RecursorVal
  ind       : InductiveVal
  univ      : Level
  hFind     : env.find? name = some info
  hInfo     : info = .recInfo recVal
  hNotPrim  : ∀ fuel, Spec.primitive? env maxBytes fuel name numLevels = none
  hLvl      : info.levelParams.length = numLevels
  hInd      : env.find? recVal.getMajorInduct = some (.inductInfo ind)
  hIndName  : ind.name = recVal.getMajorInduct
  hSort     : ind.type.getForallBody = .sort univ
  hCan      : Spec.canReduceRec recVal ind univ = true
  hFirstLe  : recVal.getFirstIndexIdx ≤ recVal.getMajorIdx + 1

structure ValidatedRecSpec (env : Decls) (maxBytes : Nat) (rName : Name) where
  spec    : RecSpec env maxBytes
  name_eq : spec.name = rName

def validateRecSpec? (env : Decls) (maxBytes : Nat) (rName : Name) :
    Option (ValidatedRecSpec env maxBytes rName) :=
  match hFind : env.find? rName with
  | some info =>
    let ulen := info.levelParams.length
    if hPrim : isPrimitiveConst rName ulen == false then
      match hInfo : info with
      | .recInfo r =>
        match hInd : env.find? r.getMajorInduct with
        | some (.inductInfo ind) =>
          if hIndNm : ind.name == r.getMajorInduct then
            match hSort : ind.type.getForallBody with
            | .sort u =>
              if hCan : Spec.canReduceRec r ind u then
                if hFirstLe : r.getFirstIndexIdx ≤ r.getMajorIdx + 1 then
                  some {
                    spec := {
                      name := rName
                      numLevels := ulen
                      info := .recInfo r
                      recVal := r
                      ind
                      univ := u
                      hFind := hInfo ▸ hFind
                      hInfo := rfl
                      hNotPrim := not_primitive? (by simpa using hPrim)
                      hLvl := by simp [hInfo, ulen]
                      hInd
                      hIndName := beq_iff_eq.mp hIndNm
                      hSort
                      hCan
                      hFirstLe
                    }
                    name_eq := rfl
                  }
                else none
              else none
            | _ => none
          else none
        | _ => none
      | _ => none
    else none
  | none => none

def collectRecConsts : Expr → List Name → List Name
  | .const n _, acc => if acc.contains n then acc else acc ++ [n]
  | .app f a, acc => collectRecConsts a (collectRecConsts f acc)
  | .lam _ _ b _, acc => collectRecConsts b acc
  | .letE _ _ v b _, acc => collectRecConsts b (collectRecConsts v acc)
  | .proj _ _ s, acc => collectRecConsts s acc
  | .mdata _ b, acc => collectRecConsts b acc
  | _, acc => acc

def isCachedRec (c : Cache) (n : Name) (ulen : Nat) : Bool :=
  match c.findEntry? n with
  | some (.compiled idx) =>
    match c.getDecl? idx with
    | some d => d.name == n && d.numLevels == ulen
    | none => false
  | _ => false

def discoverRecGroup {env : Decls} {maxBytes : Nat} (c : Cache) :
    Nat → List Name → List Name → List (RecSpec env maxBytes) → List (RecSpec env maxBytes)
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, n :: todo, seen, acc =>
    if seen.contains n then
      discoverRecGroup c fuel todo seen acc
    else
      let seen' := n :: seen
      match validateRecSpec? env maxBytes n with
      | none => discoverRecGroup c fuel todo seen' acc
      | some vspec =>
        if isCachedRec c n vspec.spec.numLevels then
          discoverRecGroup c fuel todo seen' acc
        else
          let more := vspec.spec.recVal.rules.foldl (fun q rule => collectRecConsts rule.rhs q) []
          discoverRecGroup c fuel (todo ++ more) seen' (acc ++ [vspec.spec])

structure PendingRec where
  declIdx   : Nat
  name      : Name
  numLevels : Nat
  recVal    : RecursorVal

def PendingOk (pending : List PendingRec) (c : Cache) : Prop :=
  ∀ p ∈ pending, ∃ d, c.getDecl? p.declIdx = some d ∧ d.name = p.name ∧ d.numLevels = p.numLevels

def CompiledOkP (env : Decls) (maxBytes : Nat) (c₀ : Cache) (pending : List PendingRec)
    (code : Code) (numSlots : Nat) (lex : List BindKind) (e : Expr) : Prop :=
  ∀ c, CacheExt c₀ c → PendingOk pending c →
    CompiledOk env maxBytes c code numSlots lex e

def SpineOkP (env : Decls) (maxBytes : Nat) (c₀ : Cache) (pending : List PendingRec)
    (code : Code) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) : Prop :=
  ∀ c, CacheExt c₀ c → PendingOk pending c →
    SpineOk env maxBytes c code numSlots fn fnLex args

structure FoundPending (pending : List PendingRec) (n : Name) (ulen : Nat) where
  recEntry : PendingRec
  mem      : recEntry ∈ pending
  name_eq  : recEntry.name = n
  lvls_eq  : recEntry.numLevels = ulen

def findPending? (n : Name) (ulen : Nat) :
    (pending : List PendingRec) → Option (FoundPending pending n ulen)
  | [] => none
  | p :: ps =>
    if h : p.name == n && p.numLevels == ulen then
      have hp1 := (Bool.and_eq_true_iff.mp h).1
      have hp2 := (Bool.and_eq_true_iff.mp h).2
      some ⟨p, List.mem_cons_self, beq_iff_eq.mp hp1, beq_iff_eq.mp hp2⟩
    else
      match findPending? n ulen ps with
      | some f => some ⟨f.recEntry, List.mem_cons_of_mem p f.mem, f.name_eq, f.lvls_eq⟩
      | none => none

structure RecExprRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (numSlots : Nat) (lex : List BindKind) (e : Expr) where
  code : Code
  ok   : CompiledOkP env maxBytes c₀ pending code numSlots lex e

structure RecSpineRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (numSlots : Nat)
    (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) where
  code : Code
  ok   : SpineOkP env maxBytes c₀ pending code numSlots fn fnLex args

structure RecSingleArgRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (numSlots : Nat) (arg : SpineArg) where
  code : Code
  ok   : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ termEnv t, termEnv.length = numSlots → ArgRel termEnv arg t →
      CodeValid env maxBytes c code termEnv t

structure RecArgsListRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (numSlots : Nat) (args : List SpineArg) where
  codes : List Code
  sz_eq : codes.length = args.length
  ok    : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ termEnv argTerms, termEnv.length = numSlots → (hargs : ArgsRel termEnv args argTerms) →
    ∀ (i : Nat) (hi : i < codes.length),
      CodeValid env maxBytes c codes[i] termEnv
        (argTerms[i]'(Nat.lt_of_lt_of_eq hi (sz_eq.trans hargs.length_eq)))

structure RecArgsRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (numSlots : Nat) (args : List SpineArg) where
  codes : Array Code
  sz_eq : codes.size = args.length
  ok    : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ termEnv argTerms, termEnv.length = numSlots → (hargs : ArgsRel termEnv args argTerms) →
    ∀ (i : Nat) (hi : i < codes.size),
      CodeValid env maxBytes c codes[i] termEnv
        (argTerms[i]'(Nat.lt_of_lt_of_eq hi (sz_eq.trans hargs.length_eq)))

structure RecCompilerStep (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) where
  compileExpr : (numSlots : Nat) → (lex : List BindKind) → (e : Expr) →
    RecExprRes env maxBytes c₀ pending numSlots lex e
  compileSpine : (numSlots : Nat) → (fn : Expr) → (fnLex : List BindKind) →
    (args : List SpineArg) → RecSpineRes env maxBytes c₀ pending numSlots fn fnLex args

def compileSingleRecArg {env : Decls} {maxBytes : Nat} {c₀ : Cache} {pending : List PendingRec}
    (step : RecCompilerStep env maxBytes c₀ pending) (numSlots : Nat)
    (arg : SpineArg) (mode : ArgMode) :
    RecSingleArgRes env maxBytes c₀ pending numSlots arg :=
  match mode with
  | .erased =>
    ⟨.erased, fun _ _ _ _ _ _ harg =>
      ValRep.codeValid_erased (fun _ => harg.closed)⟩
  | .normal =>
    let re := step.compileExpr numSlots arg.2 arg.1
    ⟨re.code, fun c hext hp termEnv t hlen harg => by
      obtain ⟨bterms, hrel, rfl⟩ := harg
      exact re.ok c hext hp termEnv bterms hlen hrel⟩
  | .delayNonLam =>
    if isLamOrSlotArg arg then
      let re := step.compileExpr numSlots arg.2 arg.1
      ⟨re.code, fun c hext hp termEnv t hlen harg => by
        obtain ⟨bterms, hrel, rfl⟩ := harg
        exact re.ok c hext hp termEnv bterms hlen hrel⟩
    else
      let re := step.compileExpr numSlots arg.2 arg.1
      ⟨.delay re.code, fun c hext hp termEnv t hlen harg => by
        obtain ⟨bterms, hrel, rfl⟩ := harg
        exact ValRep.codeValid_delay (re.ok c hext hp termEnv bterms hlen hrel)⟩

def compileRecArgsList {env : Decls} {maxBytes : Nat} {c₀ : Cache} {pending : List PendingRec}
    (step : RecCompilerStep env maxBytes c₀ pending) (numSlots : Nat) :
    (args : List SpineArg) → (modes : List ArgMode) →
    RecArgsListRes env maxBytes c₀ pending numSlots args
  | [], _ =>
    ⟨[], rfl, fun _ _ _ _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | arg :: rest, modes =>
    let rHead := compileSingleRecArg step numSlots arg (modes.headD .normal)
    let rTail := compileRecArgsList step numSlots rest (modes.tailD [])
    ⟨rHead.code :: rTail.codes, congrArg Nat.succ rTail.sz_eq,
      fun c hext hp termEnv argTerms hlen hargs i hi => by
        cases hargs with
        | cons ha hrest =>
          cases i with
          | zero => exact rHead.ok c hext hp termEnv _ hlen ha
          | succ j =>
            exact rTail.ok c hext hp termEnv _ hlen hrest j (Nat.lt_of_succ_lt_succ hi)⟩

def compileRecArgsAt {env : Decls} {maxBytes : Nat} {c₀ : Cache} {pending : List PendingRec}
    (step : RecCompilerStep env maxBytes c₀ pending) (numSlots : Nat)
    (args : List SpineArg) (modes : List ArgMode) :
    RecArgsRes env maxBytes c₀ pending numSlots args :=
  let r := compileRecArgsList step numSlots args modes
  ⟨r.codes.toArray, r.sz_eq, r.ok⟩

def compileRecExprStep {env : Decls} {maxBytes : Nat} {c₀ : Cache} {pending : List PendingRec}
    (prev : RecCompilerStep env maxBytes c₀ pending)
    (numSlots : Nat) (lex : List BindKind) (e : Expr) :
    RecExprRes env maxBytes c₀ pending numSlots lex e :=
  match e with
  | .mdata _ b =>
    let rb := prev.compileExpr numSlots lex b
    ⟨rb.code, rb.ok⟩
  | .sort _ =>
    ⟨.erased, fun _ _ _ _ _ _ hrel =>
      ValRep.codeValid_erased (fun _ => readTerms_closed _ hrel)⟩
  | .forallE _ _ _ _ =>
    ⟨.erased, fun _ _ _ _ _ _ hrel =>
      ValRep.codeValid_erased (fun _ => readTerms_closed _ hrel)⟩
  | .lit (.natVal n) =>
    ⟨.val (.nat n), fun _ _ _ _ _ _ _ => ValRep.codeValid_natLit n⟩
  | .lit _ =>
    ⟨.stuck `recLit, fun _ _ _ _ _ _ hrel =>
      ValRep.codeValid_stuck `recLit (fun _ => readTerms_closed _ hrel)⟩
  | .fvar _ =>
    ⟨.stuck `recOpen, fun _ _ _ _ _ _ hrel =>
      ValRep.codeValid_stuck `recOpen (fun _ => readTerms_closed _ hrel)⟩
  | .mvar _ =>
    ⟨.stuck `recOpen, fun _ _ _ _ _ _ hrel =>
      ValRep.codeValid_stuck `recOpen (fun _ => readTerms_closed _ hrel)⟩
  | .bvar i =>
    match hget : lex[i]? with
    | none =>
      ⟨.stuck `recBVar, fun _ _ _ _ _ _ hrel =>
        ValRep.codeValid_stuck `recBVar (fun _ => readTerms_closed (.bvar i) hrel)⟩
    | some (.slot idx) =>
      ⟨.var idx, fun _ _ _ termEnv bterms _ hrel => by
        obtain ⟨_, hb⟩ := hrel.lookup hget
        cases hb with
        | slot hlt heq =>
          rw [readTerms_bvar, heq]
          exact ValRep.codeValid_var idx hlt⟩
    | some .erased =>
      ⟨.erased, fun _ _ _ _ _ _ hrel =>
        ValRep.codeValid_erased (fun _ => readTerms_closed (.bvar i) hrel)⟩
    | some (.inline e' savedLex) =>
      let re := prev.compileExpr numSlots savedLex e'
      ⟨re.code, fun c hext hp termEnv bterms hlen hrel => by
        obtain ⟨_, hb⟩ := hrel.lookup hget
        cases hb with
        | inline hsaved heq =>
          rw [readTerms_bvar, heq]
          exact re.ok c hext hp termEnv _ hlen hsaved⟩
  | .lam _ _ b _ =>
    let rb := prev.compileExpr (numSlots + 1) (.slot numSlots :: lex) b
    ⟨.closure 1 rb.code, fun c hext hp termEnv bterms hlen hrel => by
      change CodeValid env maxBytes c (.closure 1 rb.code) termEnv (.lam (Spec.read b 1 (termAt bterms)))
      refine ValRep.codeValid_lam1 fun tArg hcArg => ?_
      have hlen' : (termEnv ++ [tArg]).length = numSlots + 1 := by simp [hlen]
      have hlt : numSlots < (termEnv ++ [tArg]).length := by omega
      have hval : (termEnv ++ [tArg])[numSlots]'hlt = tArg := by subst hlen; simp
      have hb0 : BindRel (termEnv ++ [tArg]) (.slot numSlots) tArg :=
        BindRel.slot hlt hval.symm
      have hrel' : LexRel (termEnv ++ [tArg]) (.slot numSlots :: lex) (tArg :: bterms) :=
        LexRel.cons hcArg hb0 (hrel.mono_env [tArg])
      have hcv := rb.ok c hext hp (termEnv ++ [tArg]) (tArg :: bterms) hlen' hrel'
      rw [← subst_readTerms b hrel tArg] at hcv
      exact hcv⟩
  | .letE _ _ v b _ =>
    let rv := prev.compileExpr numSlots lex v
    let rb := prev.compileExpr (numSlots + 1) (.slot numSlots :: lex) b
    ⟨.letE rv.code rb.code, fun c hext hp termEnv bterms hlen hrel => by
      change CodeValid env maxBytes c (.letE rv.code rb.code) termEnv
        (.letE (readTerms v bterms) (Spec.read b 1 (termAt bterms)))
      refine ValRep.codeValid_letE (fun _ => read_depth1_closed b hrel)
        (rv.ok c hext hp termEnv bterms hlen hrel) ?_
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
      have hcv := rb.ok c hext hp (termEnv ++ [readTerms v bterms])
        (readTerms v bterms :: bterms) hlen' hrel'
      rw [← subst_readTerms b hrel (readTerms v bterms)] at hcv
      exact hcv⟩
  | .proj s idx struct =>
    let rs := prev.compileExpr numSlots lex struct
    ⟨.proj s idx rs.code, fun c hext hp termEnv bterms hlen hrel =>
      ValRep.codeValid_proj (rs.ok c hext hp termEnv bterms hlen hrel)⟩
  | .app f a =>
    let ra := prev.compileSpine numSlots (.app f a) lex []
    ⟨ra.code, fun c hext hp termEnv bterms hlen hrel =>
      ra.ok c hext hp termEnv bterms [] hlen hrel ArgsRel.nil⟩
  | .const fnName us =>
    let ra := prev.compileSpine numSlots (.const fnName us) lex []
    ⟨ra.code, fun c hext hp termEnv bterms hlen hrel =>
      ra.ok c hext hp termEnv bterms [] hlen hrel ArgsRel.nil⟩

def compileRecSpineStep {env : Decls} {maxBytes : Nat} {c₀ : Cache} {pending : List PendingRec}
    (prev : RecCompilerStep env maxBytes c₀ pending)
    (numSlots : Nat) (fn : Expr) (fnLex : List BindKind) (args : List SpineArg) :
    RecSpineRes env maxBytes c₀ pending numSlots fn fnLex args :=
  match _ : fn with
  | .mdata _ fn' =>
    let ra := prev.compileSpine numSlots fn' fnLex args
    ⟨ra.code, ra.ok⟩
  | .app f a =>
    let ra := prev.compileSpine numSlots f fnLex ((a, fnLex) :: args)
    ⟨ra.code, fun c hext hp termEnv fnTerms argTerms hlen hfn hargs =>
      ra.ok c hext hp termEnv fnTerms (readTerms a fnTerms :: argTerms) hlen hfn
        (ArgsRel.cons ⟨fnTerms, hfn, rfl⟩ hargs)⟩
  | .bvar i =>
    match hget : fnLex[i]? with
    | some (.inline e' savedLex) =>
      let ra := prev.compileSpine numSlots e' savedLex args
      ⟨ra.code, fun c hext hp termEnv fnTerms argTerms hlen hfn hargs => by
        obtain ⟨_, hb⟩ := hfn.lookup hget
        cases hb with
        | inline hsaved heq =>
          rw [readTerms_bvar, heq]
          exact ra.ok c hext hp termEnv _ argTerms hlen hsaved hargs⟩
    | _ =>
      match args with
      | [] =>
        let rf := prev.compileExpr numSlots fnLex (.bvar i)
        ⟨rf.code, fun c hext hp termEnv fnTerms _ hlen hfn hargs => by
          cases hargs
          exact rf.ok c hext hp termEnv fnTerms hlen hfn⟩
      | a0 :: as0 =>
        let rf := prev.compileExpr numSlots fnLex (.bvar i)
        let modes := List.replicate (a0 :: as0).length ArgMode.delayNonLam
        let rArgs := compileRecArgsAt prev numSlots (a0 :: as0) modes
        ⟨.app rf.code rArgs.codes, fun c hext hp termEnv fnTerms argTerms hlen hfn hargs =>
          ValRep.codeValid_app (hargs.length_eq.symm.trans rArgs.sz_eq.symm)
            (rf.ok c hext hp termEnv fnTerms hlen hfn)
            (rArgs.ok c hext hp termEnv argTerms hlen hargs)⟩
  | .lam nm dom body bi =>
    match args with
    | [] =>
      let rf := prev.compileExpr numSlots fnLex (.lam nm dom body bi)
      ⟨rf.code, fun c hext hp termEnv fnTerms _ hlen hfn hargs => by
        cases hargs
        exact rf.ok c hext hp termEnv fnTerms hlen hfn⟩
    | a :: rest =>
      let rb := prev.compileSpine numSlots body (.inline a.1 a.2 :: fnLex) rest
      ⟨rb.code, fun c hext hp termEnv fnTerms argTerms hlen hfn hargs => by
        cases hargs with
        | cons ha hrest =>
          obtain ⟨aTerms, haRel, rfl⟩ := ha
          have hcA : Spec.Term.Closed (readTerms a.1 aTerms) := readTerms_closed a.1 haRel
          have hrel' : LexRel termEnv (.inline a.1 a.2 :: fnLex) (readTerms a.1 aTerms :: fnTerms) :=
            LexRel.cons hcA (BindRel.inline haRel rfl) hfn
          have hcv := rb.ok c hext hp termEnv (readTerms a.1 aTerms :: fnTerms) _ hlen hrel' hrest
          rw [← subst_readTerms body hfn (readTerms a.1 aTerms)] at hcv
          refine ValRep.codeValid_of_reducesTo (fun _ => ?_) hcv
          exact (ReducesTo.beta (read_depth1_closed body hfn) hcA).appList hrest.closed⟩
  | .const fnName us =>
    let ulen := us.length
    match findPending? fnName ulen pending with
    | some fp =>
      let callIdx := fp.recEntry.declIdx
      let modes := recArgModes fp.recEntry.recVal ++
        List.replicate (args.length - (fp.recEntry.recVal.getMajorIdx + 1)) .delayNonLam
      let rArgs := compileRecArgsAt prev numSlots args modes
      ⟨.call callIdx rArgs.codes, fun c hext hp termEnv _ argTerms hlen _ hargs => by
        obtain ⟨d, hget, hdname, hdlvls⟩ := hp fp.recEntry fp.mem
        have hnm : d.name = fnName := hdname.trans fp.name_eq
        have hlv : d.numLevels = ulen := hdlvls.trans fp.lvls_eq
        have hcv := ValRep.codeValid_call hget (hargs.length_eq.symm.trans rArgs.sz_eq.symm)
          (rArgs.ok c hext hp termEnv argTerms hlen hargs)
        rwa [hnm, hlv] at hcv⟩
    | none =>
      match c₀.findEntry? fnName with
      | some (.compiled idx) =>
        match hget₀ : c₀.getDecl? idx with
        | some d =>
          if hmatch : d.name == fnName && d.numLevels == ulen then
            let modes := List.replicate args.length .normal
            let rArgs := compileRecArgsAt prev numSlots args modes
            ⟨.call idx rArgs.codes, fun c hext hp termEnv _ argTerms hlen _ hargs => by
              have h1 := (Bool.and_eq_true_iff.mp hmatch).1
              have h2 := (Bool.and_eq_true_iff.mp hmatch).2
              have hnm : d.name = fnName := beq_iff_eq.mp h1
              have hlv : d.numLevels = ulen := beq_iff_eq.mp h2
              have hcv := ValRep.codeValid_call (hext idx d hget₀)
                (hargs.length_eq.symm.trans rArgs.sz_eq.symm)
                (rArgs.ok c hext hp termEnv argTerms hlen hargs)
              rwa [hnm, hlv] at hcv⟩
          else
            ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
              ValRep.codeValid_stuck fnName fun _ =>
                Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
        | none =>
          ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
            ValRep.codeValid_stuck fnName fun _ =>
              Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
      | _ =>
        if hPrim : isPrimitiveConst fnName ulen == false then
          match hFind : env.find? fnName with
          | some info =>
            if hLvl : info.levelParams.length == ulen then
              match hInfo : info with
              | .ctorInfo ci =>
                if hAr : args.length == ci.numParams + ci.numFields then
                  if hNz : fnName != ``Nat.zero && fnName != ``Nat.succ then
                    let fieldArgs := args.drop ci.numParams
                    let modes := List.replicate fieldArgs.length .normal
                    let rFields := compileRecArgsAt prev numSlots fieldArgs modes
                    if hPP : fnName == ``PProd.mk && rFields.codes.size == 2 then
                      have hpp1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hPP).1
                      have hpp2 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hPP).2
                      ⟨.pprod (rFields.codes[0]'(by omega)) (rFields.codes[1]'(by omega)),
                        fun c hext hp termEnv _ argTerms hlen _ hargs => by
                          have hTotLen : argTerms.length = ci.numParams + ci.numFields :=
                            hargs.length_eq.symm.trans (beq_iff_eq.mp hAr)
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
                            have hfsz := rFields.sz_eq
                            dsimp [fieldTerms, fieldArgs] at hfsz ⊢
                            omega
                          change CodeValid env maxBytes c
                            (.pprod (rFields.codes[0]'(by omega)) (rFields.codes[1]'(by omega)))
                            termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
                          rw [hsplit]
                          subst hpp1
                          exact ValRep.codeValid_pprod (hInfo ▸ hFind)
                            (not_primitive? (by simpa using hPrim)) (beq_iff_eq.mp hLvl)
                            hPLen hFLen hTwo
                            (fun _ => (hargs.take ci.numParams).closed)
                            (rFields.ok c hext hp termEnv fieldTerms hlen (hargs.drop ci.numParams) 0 (by omega))
                            (rFields.ok c hext hp termEnv fieldTerms hlen (hargs.drop ci.numParams) 1 (by omega))⟩
                    else
                      ⟨.ctor fnName ci.cidx rFields.codes,
                        fun c hext hp termEnv _ argTerms hlen _ hargs => by
                          have hnz1 := (Bool.and_eq_true_iff.mp hNz).1
                          have hnz2 := (Bool.and_eq_true_iff.mp hNz).2
                          have hNotZero : fnName ≠ ``Nat.zero := by simpa using hnz1
                          have hNotSucc : fnName ≠ ``Nat.succ := by simpa using hnz2
                          have hTotLen : argTerms.length = ci.numParams + ci.numFields :=
                            hargs.length_eq.symm.trans (beq_iff_eq.mp hAr)
                          let paramTerms := argTerms.take ci.numParams
                          let fieldTerms := argTerms.drop ci.numParams
                          have hsplit : argTerms = paramTerms ++ fieldTerms :=
                            (list_take_append_drop ci.numParams argTerms).symm
                          have hPLen : paramTerms.length = ci.numParams := by
                            simp [paramTerms, list_length_take]; omega
                          have hFLen : fieldTerms.length = ci.numFields := by
                            simp [fieldTerms, list_length_drop]; omega
                          have hCLen : fieldTerms.length = rFields.codes.size := by
                            have hdl := (hargs.drop ci.numParams).length_eq
                            have hfsz := rFields.sz_eq
                            dsimp [fieldTerms, fieldArgs] at hfsz ⊢
                            omega
                          change CodeValid env maxBytes c (.ctor fnName ci.cidx rFields.codes)
                            termEnv (Spec.Term.appList (.const fnName ulen) argTerms)
                          rw [hsplit]
                          exact ValRep.codeValid_ctor (hInfo ▸ hFind)
                            (not_primitive? (by simpa using hPrim)) hNotZero hNotSucc
                            (beq_iff_eq.mp hLvl) hPLen hFLen hCLen
                            (fun _ => (hargs.take ci.numParams).closed)
                            (rFields.ok c hext hp termEnv fieldTerms hlen (hargs.drop ci.numParams))⟩
                  else
                    ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
                      ValRep.codeValid_stuck fnName fun _ =>
                        Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
                else
                  ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
                    ValRep.codeValid_stuck fnName fun _ =>
                      Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
              | _ =>
                ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
                  ValRep.codeValid_stuck fnName fun _ =>
                    Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
            else
              ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
                ValRep.codeValid_stuck fnName fun _ =>
                  Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
          | none =>
            ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
              ValRep.codeValid_stuck fnName fun _ =>
                Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
        else
          ⟨.stuck fnName, fun _ _ _ _ _ _ _ hfn hargs =>
            ValRep.codeValid_stuck fnName fun _ =>
              Spec.Term.Closed.appList (readTerms_closed (.const fnName us) hfn) hargs.closed⟩
  | other =>
    match args with
    | [] =>
      let rf := prev.compileExpr numSlots fnLex other
      ⟨rf.code, fun c hext hp termEnv fnTerms _ hlen hfn hargs => by
        cases hargs
        exact rf.ok c hext hp termEnv fnTerms hlen hfn⟩
    | a0 :: as0 =>
      let rf := prev.compileExpr numSlots fnLex other
      let modes := List.replicate (a0 :: as0).length .delayNonLam
      let rArgs := compileRecArgsAt prev numSlots (a0 :: as0) modes
      ⟨.app rf.code rArgs.codes, fun c hext hp termEnv fnTerms argTerms hlen hfn hargs =>
        ValRep.codeValid_app (hargs.length_eq.symm.trans rArgs.sz_eq.symm)
          (rf.ok c hext hp termEnv fnTerms hlen hfn)
          (rArgs.ok c hext hp termEnv argTerms hlen hargs)⟩

def mkRecCompiler (env : Decls) (maxBytes : Nat) (c₀ : Cache) (pending : List PendingRec) :
    Nat → RecCompilerStep env maxBytes c₀ pending
  | 0 =>
    { compileExpr := fun _ _ e =>
        ⟨.stuck `recCompileFuel, fun _ _ _ _ _ _ hrel =>
          ValRep.codeValid_stuck `recCompileFuel (fun _ => readTerms_closed e hrel)⟩
      compileSpine := fun _ fn _ _ =>
        ⟨.stuck `recCompileFuel, fun _ _ _ _ _ _ _ hfn hargs =>
          ValRep.codeValid_stuck `recCompileFuel fun _ =>
            Spec.Term.Closed.appList (readTerms_closed fn hfn) hargs.closed⟩ }
  | fuel' + 1 =>
    let prev := mkRecCompiler env maxBytes c₀ pending fuel'
    { compileExpr := compileRecExprStep prev
      compileSpine := compileRecSpineStep prev }

structure SingleRecBranchRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (spec : RecSpec env maxBytes) where
  br : Name × Nat × Code
  ok : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ (argTerms : List Spec.Term)
      (hlenArgs : argTerms.length = spec.recVal.getMajorIdx + 1),
      (∀ x ∈ argTerms, Spec.Term.Closed x) →
    ∀ (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = br.2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (argTerms[spec.recVal.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlenArgs.symm)) sv →
      Spec.unpack spec.ind sv = some (br.1, fieldTerms) →
      CodeValid env maxBytes c br.2.2 (argTerms ++ fieldTerms)
        (Spec.Term.appList (.const spec.name spec.numLevels) argTerms)

structure RecBranchesListRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (spec : RecSpec env maxBytes) where
  branches : List (Name × Nat × Code)
  ok       : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ (argTerms : List Spec.Term)
      (hlenArgs : argTerms.length = spec.recVal.getMajorIdx + 1),
      (∀ x ∈ argTerms, Spec.Term.Closed x) →
    ∀ (i : Nat) (hi : i < branches.length)
      (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = branches[i].2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (argTerms[spec.recVal.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlenArgs.symm)) sv →
      Spec.unpack spec.ind sv = some (branches[i].1, fieldTerms) →
      CodeValid env maxBytes c branches[i].2.2 (argTerms ++ fieldTerms)
        (Spec.Term.appList (.const spec.name spec.numLevels) argTerms)

structure RecBranchesRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (spec : RecSpec env maxBytes) where
  branches : Array (Name × Nat × Code)
  ok       : ∀ c, CacheExt c₀ c → PendingOk pending c →
    ∀ (argTerms : List Spec.Term)
      (hlenArgs : argTerms.length = spec.recVal.getMajorIdx + 1),
      (∀ x ∈ argTerms, Spec.Term.Closed x) →
    ∀ (i : Nat) (hi : i < branches.size)
      (sv : Spec.Value) (fieldTerms : List Spec.Term),
      fieldTerms.length = branches[i].2.1 →
      (∀ x ∈ fieldTerms, Spec.Term.Closed x) →
      EvalTo env maxBytes
        (argTerms[spec.recVal.getMajorIdx]'
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlenArgs.symm)) sv →
      Spec.unpack spec.ind sv = some (branches[i].1, fieldTerms) →
      CodeValid env maxBytes c branches[i].2.2 (argTerms ++ fieldTerms)
        (Spec.Term.appList (.const spec.name spec.numLevels) argTerms)

def compileSingleRecBranch {env : Decls} {maxBytes : Nat} (c₀ : Cache)
    (pending : List PendingRec) (comp : RecCompilerStep env maxBytes c₀ pending)
    (spec : RecSpec env maxBytes) (ctor : Name) :
    SingleRecBranchRes env maxBytes c₀ pending spec :=
  let arity := spec.recVal.getMajorIdx + 1
  match hRule : spec.recVal.rules.find? (·.ctor == ctor) with
  | none =>
    ⟨(ctor, 0, .stuck `missingRecRule),
      fun _ _ _ _ _ hclosed _ _ _ _ _ _ =>
        ValRep.codeValid_stuck `missingRecRule fun _ =>
          Spec.Term.Closed.appList trivial hclosed⟩
  | some rule =>
    let rhsArgs := slotArgs 0 spec.recVal.getFirstIndexIdx ++ slotArgs arity rule.nfields
    let rBr := comp.compileSpine (arity + rule.nfields) rule.rhs [] rhsArgs
    ⟨(ctor, rule.nfields, rBr.code),
      fun c hext hp argTerms hlenArgs hclosedArgs sv fieldTerms hlenFields hclosedFields hevalMaj hunpack => by
        dsimp only at hlenFields hunpack ⊢
        have hmaj : argTerms[spec.recVal.getMajorIdx]? =
            some (argTerms[spec.recVal.getMajorIdx]'
              (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlenArgs.symm)) :=
          List.getElem?_eq_getElem _
        have hRed := ValRep.reducesTo_recursor
          (spec.hInfo ▸ spec.hFind) spec.hNotPrim (spec.hInfo ▸ spec.hLvl)
          spec.hInd spec.hSort spec.hCan spec.hFirstLe hlenArgs hclosedArgs
          hmaj hevalMaj hunpack hclosedFields hRule hlenFields.symm
        refine ValRep.codeValid_of_reducesTo (fun _ => hRed) ?_
        have hRelArgs : ArgsRel (argTerms ++ fieldTerms) (slotArgs 0 arity) argTerms := by
          have hlen' : arity = argTerms.length := hlenArgs.symm
          rw [hlen']
          refine slotArgs_rel 0 argTerms hclosedArgs (by simp) (fun k hk => by
            simp [List.getElem_append_left hk])
        have hRelPrefix : ArgsRel (argTerms ++ fieldTerms)
            (slotArgs 0 spec.recVal.getFirstIndexIdx)
            (argTerms.take spec.recVal.getFirstIndexIdx) := by
          have htk := hRelArgs.take spec.recVal.getFirstIndexIdx
          rwa [slotArgs_take 0 spec.recVal.getFirstIndexIdx arity spec.hFirstLe] at htk
        have hRelFields : ArgsRel (argTerms ++ fieldTerms)
            (slotArgs arity rule.nfields) fieldTerms := by
          rw [← hlenFields]
          refine slotArgs_rel arity fieldTerms hclosedFields
            (by simp [arity, hlenArgs])
            (fun k hk => by
              have hge : argTerms.length ≤ arity + k := by omega
              rw [List.getElem_append_right hge]
              congr 1; omega)
        have hRelAll : ArgsRel (argTerms ++ fieldTerms) rhsArgs
            (argTerms.take spec.recVal.getFirstIndexIdx ++ fieldTerms) :=
          hRelPrefix.append hRelFields
        have hcv := rBr.ok c hext hp (argTerms ++ fieldTerms) []
          (argTerms.take spec.recVal.getFirstIndexIdx ++ fieldTerms)
          (by simp [arity, hlenArgs, hlenFields]) LexRel.nil hRelAll
        simpa [readTerms_nil] using hcv⟩

def compileRecBranchesList {env : Decls} {maxBytes : Nat} (c₀ : Cache)
    (pending : List PendingRec) (comp : RecCompilerStep env maxBytes c₀ pending)
    (spec : RecSpec env maxBytes) :
    List Name → RecBranchesListRes env maxBytes c₀ pending spec
  | [] =>
    ⟨[], fun _ _ _ _ _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | ctor :: rest =>
    let rHead := compileSingleRecBranch c₀ pending comp spec ctor
    let rTail := compileRecBranchesList c₀ pending comp spec rest
    ⟨rHead.br :: rTail.branches,
      fun c hext hp argTerms hlenArgs hclosedArgs i hi sv fieldTerms hlenF hclosedF hevalMaj hunp => by
        cases i with
        | zero =>
          exact rHead.ok c hext hp argTerms hlenArgs hclosedArgs sv fieldTerms
            hlenF hclosedF hevalMaj hunp
        | succ j =>
          exact rTail.ok c hext hp argTerms hlenArgs hclosedArgs j
            (Nat.lt_of_succ_lt_succ hi) sv fieldTerms hlenF hclosedF hevalMaj hunp⟩

def compileRecBranches {env : Decls} {maxBytes : Nat} (c₀ : Cache)
    (pending : List PendingRec) (comp : RecCompilerStep env maxBytes c₀ pending)
    (spec : RecSpec env maxBytes) (ctors : List Name) :
    RecBranchesRes env maxBytes c₀ pending spec :=
  let r := compileRecBranchesList c₀ pending comp spec ctors
  ⟨r.branches.toArray, r.ok⟩

structure SingleRecDeclRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (spec : RecSpec env maxBytes) where
  decl    : Decl
  name_eq : decl.name = spec.name
  lvls_eq : decl.numLevels = spec.numLevels
  validOk : ∀ c, CacheExt c₀ c → PendingOk pending c → CompiledDecl env maxBytes c decl

def compileSingleRecSpec {env : Decls} {maxBytes : Nat} (c₀ : Cache)
    (pending : List PendingRec) (comp : RecCompilerStep env maxBytes c₀ pending)
    (spec : RecSpec env maxBytes) :
    SingleRecDeclRes env maxBytes c₀ pending spec :=
  let arity := spec.recVal.getMajorIdx + 1
  let rBranches := compileRecBranches c₀ pending comp spec spec.ind.ctors
  let code : Code := .cases spec.ind.name (.var spec.recVal.getMajorIdx) rBranches.branches
  let decl : Decl := {
    name := spec.name
    numLevels := spec.numLevels
    arity
    code
  }
  { decl
    name_eq := rfl
    lvls_eq := rfl
    validOk := fun c hext hp => by
      refine ValRep.compiledDecl_of_codeValid fun argTerms hlenArgs hclosedArgs => ?_
      have hltMaj : spec.recVal.getMajorIdx < argTerms.length := by
        dsimp [decl, arity] at hlenArgs; omega
      refine ValRep.codeValid_cases spec.ind (spec.hIndName.symm ▸ spec.hInd) rfl
        (fun _ => Spec.Term.Closed.appList trivial hclosedArgs)
        (ValRep.codeValid_var spec.recVal.getMajorIdx hltMaj)
        (fun i hi sv fieldTerms hlenF hclosedF hevalMaj hunp =>
          rBranches.ok c hext hp argTerms hlenArgs hclosedArgs i hi sv fieldTerms
            hlenF hclosedF hevalMaj hunp) }

def buildPendingList {env : Decls} {maxBytes : Nat} (baseIdx : Nat) :
    List (RecSpec env maxBytes) → List PendingRec
  | [] => []
  | s :: ss =>
    { declIdx := baseIdx, name := s.name, numLevels := s.numLevels, recVal := s.recVal } ::
      buildPendingList (baseIdx + 1) ss

structure RecSpecsRes (env : Decls) (maxBytes : Nat) (c₀ : Cache)
    (pending : List PendingRec) (specs : List (RecSpec env maxBytes)) where
  ds      : List (Name × Decl)
  lenEq   : ds.length = specs.length
  metaOk  : ∀ (k : Nat) (hk : k < specs.length),
    (ds[k]'(by omega)).1 = specs[k].name ∧
    (ds[k]'(by omega)).2.name = specs[k].name ∧
    (ds[k]'(by omega)).2.numLevels = specs[k].numLevels
  validOk : ∀ p ∈ ds, ∀ c, CacheExt c₀ c → PendingOk pending c →
    CompiledDecl env maxBytes c p.2

def compileRecSpecList {env : Decls} {maxBytes : Nat} (c₀ : Cache)
    (pending : List PendingRec) (comp : RecCompilerStep env maxBytes c₀ pending) :
    (specs : List (RecSpec env maxBytes)) →
    RecSpecsRes env maxBytes c₀ pending specs
  | [] => ⟨[], rfl, fun k hk => by simp at hk, fun _ hp => by simp at hp⟩
  | spec :: rest =>
    let rHead := compileSingleRecSpec c₀ pending comp spec
    let rTail := compileRecSpecList c₀ pending comp rest
    ⟨(spec.name, rHead.decl) :: rTail.ds, by simp [rTail.lenEq],
      fun k hk => by
        cases k with
        | zero => exact ⟨rfl, rHead.name_eq, rHead.lvls_eq⟩
        | succ m => exact rTail.metaOk m (by simp at hk; omega),
      fun p hp c hext hpend => by
        rcases List.mem_cons.mp hp with rfl | htl
        · exact rHead.validOk c hext hpend
        · exact rTail.validOk p htl c hext hpend⟩

theorem pending_mem_index {env : Decls} {maxBytes : Nat}
    (baseIdx : Nat) (specs : List (RecSpec env maxBytes)) {p : PendingRec}
    (h : p ∈ buildPendingList baseIdx specs) :
    ∃ (k : Nat) (hk : k < specs.length),
      p.declIdx = baseIdx + k ∧ p.name = specs[k].name ∧ p.numLevels = specs[k].numLevels := by
  induction specs generalizing baseIdx with
  | nil => simp [buildPendingList] at h
  | cons s ss ih =>
    simp only [buildPendingList, List.mem_cons] at h
    rcases h with rfl | htl
    · exact ⟨0, by simp, by simp, rfl, rfl⟩
    · obtain ⟨k, hk, hidx, hnm, hlv⟩ := ih (baseIdx + 1) htl
      exact ⟨k + 1, by simp; omega, by omega, hnm, hlv⟩

/--
Ensures `rName` (and any mutually/nestedly reachable `.recInfo` declarations such as
`Nested.rec_1`) is compiled in `CacheState`, returning its declaration index, `Decl`,
and updated `CacheState`.
-/
public def ensureRecCompiled {env : Decls} {maxBytes : Nat} {cRoot : Cache}
    (cs : CacheState env maxBytes cRoot) (rName : Name) (ulen : Nat)
    (recFuel : Nat := 2048) :
    Option (EnsureRecRes env maxBytes cRoot cs.cache rName ulen) :=
  match cs.cache.findEntry? rName with
  | some (.compiled idx) =>
    match hget : cs.cache.getDecl? idx with
    | some d =>
      if hmatch : d.name == rName && d.numLevels == ulen then
        have h1 := (Bool.and_eq_true_iff.mp hmatch).1
        have h2 := (Bool.and_eq_true_iff.mp hmatch).2
        some {
          declIdx := idx
          decl := d
          cs
          ext := fun _ => CacheExt.refl cs.cache
          getDecl := fun _ => hget
          name_eq := beq_iff_eq.mp h1
          lvls_eq := beq_iff_eq.mp h2
        }
      else none
    | none => none
  | _ =>
    match validateRecSpec? env maxBytes rName with
    | none => none
    | some vspec0 =>
      let spec0 := vspec0.spec
      if hUlen : spec0.numLevels == ulen then
        let extraGroup := discoverRecGroup cs.cache 64
          (spec0.recVal.rules.foldl (fun q rule => collectRecConsts rule.rhs q) [])
          [rName] []
        let specs := spec0 :: extraGroup
        let baseIdx := cs.cache.decls.size
        let pending := buildPendingList baseIdx specs
        let comp := mkRecCompiler env maxBytes cs.cache pending recFuel
        let rSpecs := compileRecSpecList cs.cache pending comp specs
        let c' := cs.cache.addDecls rSpecs.ds
        have hext : Cache.Valid env maxBytes cRoot → CacheExt cs.cache c' :=
          fun hRoot => CacheExt.addDecls (cs.valid hRoot).1 rSpecs.ds
        have hPendOk : Cache.Valid env maxBytes cRoot → PendingOk pending c' := by
          intro hRoot p hp
          have hwf := (cs.valid hRoot).1
          obtain ⟨k, hk, hidx, hnm, hlv⟩ := pending_mem_index baseIdx specs hp
          have hk_ds : k < rSpecs.ds.length := by have := rSpecs.lenEq; omega
          have hget := Cache.addDecls_getDecl? hwf rSpecs.ds hk_ds
          obtain ⟨_, hdnm, hdlv⟩ := rSpecs.metaOk k hk
          refine ⟨rSpecs.ds[k].2, ?_, hdnm.trans hnm.symm, hdlv.trans hlv.symm⟩
          simpa [c', baseIdx, hidx] using hget
        have hValid' : Cache.Valid env maxBytes cRoot → Cache.Valid env maxBytes c' :=
          fun hRoot =>
            Cache.valid_addDecls (cs.valid hRoot) rSpecs.ds
              (fun p hp => rSpecs.validOk p hp c' (hext hRoot) (hPendOk hRoot))
        have hPos : 0 < rSpecs.ds.length := by simp [rSpecs.lenEq, specs]
        let d0 := (rSpecs.ds[0]'hPos).2
        have hGet0 : Cache.Valid env maxBytes cRoot → c'.getDecl? baseIdx = some d0 := by
          intro hRoot
          have := Cache.addDecls_getDecl? (cs.valid hRoot).1 rSpecs.ds hPos
          simpa [c', baseIdx, d0] using this
        have hd0Name : d0.name = rName :=
          (rSpecs.metaOk 0 (by simp [specs])).2.1.trans vspec0.name_eq
        have hd0Lvls : d0.numLevels = ulen :=
          (rSpecs.metaOk 0 (by simp [specs])).2.2.trans (beq_iff_eq.mp hUlen)
        some {
          declIdx := baseIdx
          decl := d0
          cs := ⟨c', hValid'⟩
          ext := hext
          getDecl := hGet0
          name_eq := hd0Name
          lvls_eq := hd0Lvls
        }
      else none

end Lean.Kernel.VM
