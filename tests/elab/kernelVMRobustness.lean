module
import Lean
meta import all Lean.Environment
meta import all Lean.Kernel.VM
meta import all Lean.Kernel.VM.Closed
meta import all Lean.Kernel.VM.ValueEq
meta import all Lean.Kernel.VM.Symbolic

/-!
Test Decision VM robustness: non-destructive session compile misses, cross-declaration
session persistence across theorem additions, stack-safe spine comparisons and recursion bounds,
cooperative cancellation / heartbeat limits, and multi-environment symbolic cache probing.
-/

open Lean Meta

opaque opaqueFlag : Bool := true

def computeSum : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => computeSum n (acc + n)

-- 1. A failed compilation in a session must not wipe previously compiled declarations.
run_meta do
  let env := (← getEnv).toKernelEnv
  let s₀ := Kernel.VM.Core.Session.empty (.kernel env)
  let good := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``computeSum) (mkRawNatLit 50) (mkRawNatLit 0))
    (mkRawNatLit 1225)
  let (r₁, s₁) := s₀.eval good
  unless r₁ == .true do
    throwError "expected .true for computeSum, got {r₁}"
  let savedCount := s₁.state.val.decls.size
  unless savedCount > 0 do
    throwError "expected session to retain compiled declarations"
  let (r₂, s₂) := s₁.eval (mkConst ``opaqueFlag)
  unless r₂ == .undef do
    throwError "expected .undef for opaqueFlag, got {r₂}"
  unless s₂.state.val.decls.size == savedCount do
    throwError "failed compile wiped session declarations ({s₂.state.val.decls.size} != {savedCount})"
  let (r₃, s₃) := s₂.eval good
  unless r₃ == .true && s₃.state.val.decls.size == savedCount do
    throwError "expected warm reuse after failed compile, got ({r₃}, {s₃.state.val.decls.size})"

-- 2. Cross-declaration session reuse across theorem additions, resetting on non-theorem additions.
run_meta do
  let env₀ := (← getEnv).toKernelEnv
  let cache ← Kernel.VM.mkCache env₀
  let e₁ := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``computeSum) (mkRawNatLit 100) (mkRawNatLit 0))
    (mkRawNatLit 4950)
  let a₁ ← Kernel.VM.evalDecisionCached env₀ e₁ 134217728 cache
  unless a₁ == .true do throwError "expected .true on env₀, got {a₁}"
  let countAfterFirst ← Kernel.VM.cachedDeclCount cache
  unless countAfterFirst > 0 do
    throwError "expected populated cached session after first evaluation"
  -- Add a theorem to env₀ -> env₁ (preserving map₁); session must be preserved across theorem addition.
  let thmInfo : TheoremVal := {
    name := `dummyThmForSnapshot
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro
  }
  let env₁ : Kernel.Environment := {
    env₀ with constants := { map₁ := env₀.constants.map₁, map₂ := env₀.constants.map₂.insert `dummyThmForSnapshot (.thmInfo thmInfo) }
  }
  let a₂ ← Kernel.VM.evalDecisionCached env₁ e₁ 134217728 cache
  unless a₂ == .true do throwError "expected .true on env₁, got {a₂}"
  let countAfterThm ← Kernel.VM.cachedDeclCount cache
  unless countAfterThm == countAfterFirst do
    throwError "expected cached session reuse across theorem addition ({countAfterThm} != {countAfterFirst})"
  -- Add a definition to env₁ -> env₂; session must rebase cleanly rather than using stale environment.
  let defInfo : DefinitionVal := {
    name := `dummyDefForSnapshot
    levelParams := []
    type := mkConst ``Nat
    value := mkRawNatLit 42
    hints := .abbrev
    safety := .safe
  }
  let env₂ : Kernel.Environment := {
    env₁ with constants := { map₁ := env₁.constants.map₁, map₂ := env₁.constants.map₂.insert `dummyDefForSnapshot (.defnInfo defInfo) }
  }
  let e₂ := mkApp2 (mkConst ``Nat.beq) (mkConst `dummyDefForSnapshot) (mkRawNatLit 42)
  let a₃ ← Kernel.VM.evalDecisionCached env₂ e₂ 134217728 cache
  unless a₃ == .true do
    throwError "expected session rebase on new definition to evaluate dummyDefForSnapshot, got {a₃}"
  -- Also exercise consecutive `addDeclCore` kernel checks end-to-end.
  let mut kenv := (env₀.enableDiag true).resetDiag
  for idx in [50, 100] do
    let expected := idx * (idx - 1) / 2
    let p ← mkEq (mkApp2 (mkConst ``computeSum) (mkRawNatLit idx) (mkRawNatLit 0)) (mkRawNatLit expected)
    let d ← mkDecide p
    let eq ← mkEq d (mkConst ``Bool.true)
    let h := mkApp2 (mkConst ``vmReduce [0]) eq reflBoolTrue
    let val := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! h
    let decl := Declaration.thmDecl { name := .num `seqThm idx, levelParams := [], type := p, value := val }
    kenv ← ofExceptKernelException (kenv.addDeclCore 0 0 decl none)
  let enabled := (← IO.getEnv "LEAN_KERNEL_VM").getD "on" == "on"
  if kenv.getDiagnostics.unfoldCounter.contains ``Decidable.decide == enabled then
    throwError "expected consecutive addDeclCore hints to evaluate in kernel VM"

-- 3. Stack-safe spine comparisons (`Closed.same` & `Memo.sameValue`) and dynamic stack depth bounds.
def nonTailParity : Nat → Bool
  | 0 => false
  | n+1 => !(nonTailParity n)

run_meta do
  -- 100k left-leaning and right-leaning Expr.app spines
  let mut leftA := mkConst ``Nat.add
  let mut leftB := mkConst ``Nat.add
  let mut rightA := mkRawNatLit 0
  let mut rightB := mkRawNatLit 0
  for i in [:100000] do
    leftA := mkApp leftA (mkRawNatLit i)
    leftB := mkApp leftB (mkRawNatLit i)
    rightA := mkApp (mkConst ``Nat.succ) rightA
    rightB := mkApp (mkConst ``Nat.succ) rightB
  unless Kernel.VM.Closed.same leftA leftB do
    throwError "Closed.same failed on 100k left-leaning app spine"
  unless Kernel.VM.Closed.same rightA rightB do
    throwError "Closed.same failed on 100k right-leaning app spine"
  -- 50k Value constructor spine
  let mut vA := Kernel.VM.Value.ctor ``List.nil 0 #[]
  let mut vB := Kernel.VM.Value.ctor ``List.nil 0 #[]
  for i in [:50000] do
    vA := .ctor ``List.cons 1 #[.nat i, vA]
    vB := .ctor ``List.cons 1 #[.nat i, vB]
  unless Kernel.VM.Memo.sameValue vA vB do
    throwError "Memo.sameValue failed on 50k constructor spine"
  -- Deep compile expression (10k nested lets) and deep runtime stack (30k non-tail frames)
  -- must either evaluate or cleanly return .undef under constrained C stacks (e.g. 8 MiB).
  let env := (← getEnv).toKernelEnv
  let cache ← Kernel.VM.mkCache env
  let mut deepLet := mkApp2 (mkConst ``Nat.beq) (mkBVar 0) (mkRawNatLit 0)
  for _ in [:10000] do
    deepLet := mkLet `x (mkConst ``Nat) (mkRawNatLit 0) deepLet false
  let rLet ← Kernel.VM.evalDecisionCached env deepLet 134217728 cache
  unless rLet == .undef do
    throwError "expected 10k nested lets to hit compileDepth bound (.undef), got {rLet}"
  let deepCall := mkApp (mkConst ``nonTailParity) (mkRawNatLit 30000)
  let rCall ← Kernel.VM.evalDecisionCached env deepCall 134217728 cache
  unless rCall == .false || rCall == .undef do
    throwError "unexpected result for nonTailParity 30000: {rCall}"

-- 4. Cooperative cancellation during a long-running kernel VM check.
def slowLoop : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => slowLoop n ((acc * 1664525 + 1013904223) % 4294967296)

run_meta do
  if (← IO.getEnv "LEAN_KERNEL_VM").getD "on" != "off" then
    let env := (← getEnv).toKernelEnv
    let p ← mkEq (mkApp2 (mkConst ``slowLoop) (mkRawNatLit 40000000) (mkRawNatLit 1)) (mkRawNatLit 0)
    let d ← mkDecide p
    let eq ← mkEq d (mkConst ``Bool.true)
    let h := mkApp2 (mkConst ``vmReduce [0]) eq reflBoolTrue
    let val := mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! h
    let decl := Declaration.thmDecl { name := `cancelledSlowVM, levelParams := [], type := p, value := val }
    let tk ← IO.CancelToken.new
    tk.set
    match env.addDeclCore 0 0 decl (some tk) with
    | .error .interrupted => pure ()
    | .error err => throwError "expected .interrupted, got kernel error"
    | .ok _ => throwError "expected cancelled VM check to abort"

-- 5. Elaborator maxHeartbeats enforcement during a long-running VM decision.
/-- maximum number of heartbeats (50) has been reached -/
#guard_msgs (substring := true) in
set_option debug.moduleNameAtTimeout true in
set_option maxHeartbeats 50 in
example : slowLoop 40000000 1 = 0 := by decide

-- 6. Symbolic reduction query cache across >8 distinct environments & patterns sharing prefix depth 6.
run_meta do
  let env ← getEnv
  -- Two distinct patterns identical up to depth 6 that previously collided in `Request.hash`.
  let wrap6 (leaf : Kernel.VM.Derive.Pattern) : Kernel.VM.Derive.Pattern :=
    .app (.const ``Nat.succ 0)
      (.app (.const ``Nat.succ 0)
        (.app (.const ``Nat.succ 0)
          (.app (.const ``Nat.succ 0)
            (.app (.const ``Nat.succ 0)
              (.app (.const ``Nat.succ 0) leaf)))))
  let patA := wrap6 (.lit (.natVal 1))
  let patB := wrap6 (.lit (.natVal 2))
  if (⟨64, [], patA⟩ : Kernel.VM.Derive.Cache.Request).hash ==
      (⟨64, [], patB⟩ : Kernel.VM.Derive.Cache.Request).hash then
    throwError "expected distinct Request.hash for patterns differing past depth 6"
  if (⟨64, [], patA⟩ : Kernel.VM.Derive.Cache.Request).hash ==
      (⟨128, [], patA⟩ : Kernel.VM.Derive.Cache.Request).hash then
    throwError "expected distinct Request.hash for requests differing in limit"
  let kenv := env.toKernelEnv
  let rA := Kernel.VM.Derive.run (.kernel kenv) 64 [] patA
  let rB := Kernel.VM.Derive.run (.kernel kenv) 64 [] patB
  unless rA.isSome && rB.isSome && rA != rB do
    throwError "unexpected symbolic reduction results"
  -- Create 16 live permanent-import environments with distinct `map₁` trees plus transient ones,
  -- querying identical and >32 distinct patterns to exercise multi-tree probing and table growth.
  let mut envs : Array Kernel.Environment := #[]
  for i in [:16] do
    let cname := Name.num `symCacheConst i
    let dInfo : DefinitionVal := {
      name := cname
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit (100 + i)
      hints := .abbrev
      safety := .safe
    }
    let map₁ ← kenv.constants.map₁.withCache
    let map₂ := kenv.constants.map₂.insert cname (.defnInfo dInfo)
    let ePerm : Kernel.Environment := {
      kenv with
      constants := { map₁, map₂ }
      header := { kenv.header with importsPermanent := true }
    }
    envs := envs.push ePerm
  for (i, ePerm) in envs.mapIdx Prod.mk do
    let cname := Name.num `symCacheConst i
    let resCommon := Kernel.VM.Derive.run (.kernel ePerm) 64 [] patA
    unless resCommon == rA do
      throwError "multi-env symbolic cache mismatch on common pattern at {i}"
    let resLocal := Kernel.VM.Derive.run (.kernel ePerm) 64 [] (.const cname 0)
    unless resLocal == some (.num (100 + i)) do
      throwError "multi-env symbolic cache mismatch on local constant at {i}"
  let eTrans : Kernel.Environment := {
    kenv with header := { kenv.header with importsPermanent := false }
  }
  let mut prevHead : Option Kernel.VM.Derive.Head := none
  for k in [:40] do
    let patK := wrap6 (.lit (.natVal k))
    let resPerm := Kernel.VM.Derive.run (.kernel kenv) 64 [] patK
    let resTrans := Kernel.VM.Derive.run (.kernel eTrans) 64 [] patK
    unless resPerm.isSome && resTrans == resPerm && resPerm != prevHead do
      throwError "symbolic cache growth mismatch at {k}"
    prevHead := resPerm

-- 7. Tier-A regressions: warm-session mutual `brecOn` (`DeclBuffer.get?`), multi-field projections,
--    same-length `ByteArray` fingerprints, local-shadow probe non-flooding, transient TLS isolation,
--    HAMT `.collision -> .entries` snapshot preservation, and >13 KB string decisions/transports.
def pprodWarmup (n : Nat) : Nat :=
  (PProd.mk n (n + 1)).1 + (PProd.mk n (n + 2)).2

mutual
  def warmEven : Nat → Bool
    | 0 => true
    | n+1 => warmOdd n
  def warmOdd : Nat → Bool
    | 0 => false
    | n+1 => warmEven n
end

structure MultiProj where
  a : Nat
  b : Nat
  c : Bool

def checkMultiProj (n : Nat) : Bool :=
  let s : MultiProj := ⟨n, n + 1, true⟩
  s.c && Nat.beq (s.a + 1) s.b

run_meta do
  let env := (← getEnv).toKernelEnv
  -- 7a. Warm session already containing `PProd.mk` in `ds.base` followed by mutual `brecOn`.
  let s₀ := Kernel.VM.Core.Session.empty (.kernel env)
  let warmExpr := mkApp2 (mkConst ``Nat.beq)
    (mkApp (mkConst ``pprodWarmup) (mkRawNatLit 10))
    (mkRawNatLit 22)
  let (rw, s₁) := s₀.eval warmExpr
  unless rw == .true do
    throwError "expected .true for pprodWarmup, got {rw}"
  let (rm₁, s₂) := s₁.eval (mkApp (mkConst ``warmEven) (mkRawNatLit 25))
  let (rm₂, s₃) := s₂.eval (mkApp (mkConst ``warmEven) (mkRawNatLit 24))
  let (rm₃, _) := s₃.eval (mkApp (mkConst ``checkMultiProj) (mkRawNatLit 9))
  unless rm₁ == .false && rm₂ == .true && rm₃ == .true do
    throwError "warm-session mutual/projection evaluation failed: ({rm₁}, {rm₂}, {rm₃})"

  -- 7b. Same-length ByteArray literal fingerprints and local-shadow query non-flooding.
  let ba₁ := ByteArray.mk ((Array.replicate 63 0).push 1)
  let ba₂ := ByteArray.mk ((Array.replicate 63 0).push 2)
  if (⟨64, [], .lit (.byteArrayVal ba₁)⟩ : Kernel.VM.Derive.Cache.Request).hash ==
      (⟨64, [], .lit (.byteArrayVal ba₂)⟩ : Kernel.VM.Derive.Cache.Request).hash then
    throwError "expected distinct Request.hash for same-length ByteArrays differing in tail bytes"
  let shadowDef : DefinitionVal := {
    name := ``Bool.not
    levelParams := []
    type := mkApp (mkConst ``Bool) (mkConst ``Bool) -- unused dummy type for map₂ shadow lookup
    value := mkLambda `b .default (mkConst ``Bool) (mkBVar 0)
    hints := .abbrev
    safety := .safe
  }
  let map₁Shadow ← env.constants.map₁.withCache
  let eBasePerm : Kernel.Environment := {
    env with
    constants := { map₁ := map₁Shadow, map₂ := {} }
    header := { env.header with importsPermanent := true }
  }
  let eShadowPerm : Kernel.Environment := {
    eBasePerm with
    constants := { map₁ := map₁Shadow, map₂ := ({} : PersistentHashMap Name ConstantInfo).insert ``Bool.not (.defnInfo shadowDef) }
  }
  let patNot : Kernel.VM.Derive.Pattern := .app (.const ``Bool.not 0) (.const ``Bool.true 0)
  let baseNot := Kernel.VM.Derive.run (.kernel eBasePerm) 64 [] patNot
  for _ in [:32] do
    let shadowNot := Kernel.VM.Derive.run (.kernel eShadowPerm) 64 [] patNot
    unless shadowNot != baseNot do
      throwError "expected shadowed Bool.not to differ from base Bool.not"
  unless Kernel.VM.Derive.run (.kernel eBasePerm) 64 [] patNot == baseNot do
    throwError "expected base permanent symbolic query to survive repeated local-shadow misses"

  -- 7c. Transient (`importsPermanent = false`) kernel evaluation must not clobber TLS persistent cache.
  let e₁ := mkApp2 (mkConst ``Nat.beq)
    (mkApp2 (mkConst ``computeSum) (mkRawNatLit 40) (mkRawNatLit 0))
    (mkRawNatLit 780)
  let map₁Perm ← env.constants.map₁.withCache
  let envPerm : Kernel.Environment := {
    env with
    constants := { map₁ := map₁Perm, map₂ := env.constants.map₂ }
    header := { env.header with importsPermanent := true }
  }
  let localPerm ← Kernel.VM.mkCache envPerm
  let rp : LBool ← Kernel.VM.evalDecisionKernel envPerm e₁ 134217728 localPerm
  unless rp == .true do
    throwError "expected .true on permanent kernel env, got {rp}"
  let tlsCache₁ ← Kernel.VM.getPersistentCache envPerm.constants.map₁
  let permDecls ← Kernel.VM.cachedDeclCount tlsCache₁
  unless permDecls > 0 do
    throwError "expected non-empty TLS persistent cache after permanent evaluation"
  let map₁Trans ← env.constants.map₁.withCache
  let envTrans : Kernel.Environment := {
    env with
    constants := { map₁ := map₁Trans, map₂ := env.constants.map₂ }
    header := { env.header with importsPermanent := false }
  }
  let localTrans ← Kernel.VM.mkCache envTrans
  let rt : LBool ← Kernel.VM.evalDecisionKernel envTrans e₁ 134217728 localTrans
  unless rt == .true do
    throwError "expected .true on transient kernel env, got {rt}"
  let tlsCache₂ ← Kernel.VM.getPersistentCache envPerm.constants.map₁
  let permDeclsAfter ← Kernel.VM.cachedDeclCount tlsCache₂
  unless permDeclsAfter == permDecls do
    throwError "transient kernel env clobbered TLS persistent cache ({permDeclsAfter} != {permDecls})"

  -- 7d. HAMT `.collision -> .entries` expansion in `Snapshot.checkStep` and cached session persistence.
  -- First deterministically force 4 keys colliding in root bucket 0 (`hash &&& 31 == 0`) from empty `map₂`.
  let mut colliding : Array Name := #[]
  let mut probeIdx := 0
  while colliding.size < 4 do
    let cand := Name.num `hamtBucketZero probeIdx
    if ((hash cand).toUSize &&& 31) == 0 then
      colliding := colliding.push cand
    probeIdx := probeIdx + 1
  let mut curColEnv : Kernel.Environment := {
    env with constants := { map₁ := env.constants.map₁, map₂ := {} }
  }
  for nm in colliding do
    let tInfo : TheoremVal := {
      name := nm, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro
    }
    let nextEnv : Kernel.Environment := {
      curColEnv with constants := { map₁ := curColEnv.constants.map₁, map₂ := curColEnv.constants.map₂.insert nm (.thmInfo tInfo) }
    }
    unless (Kernel.VM.Core.Snapshot.checkStep curColEnv nextEnv rfl).isSome do
      throwError "Snapshot.checkStep failed across deterministic HAMT bucket-0 collision/expansion on {nm}"
    curColEnv := nextEnv
  -- Also insert 300 sequential theorems onto the real environment and verify `cachedDeclCount` never resets.
  let snapCache ← Kernel.VM.mkCache env
  let rs₀ ← Kernel.VM.evalDecisionCached env e₁ 134217728 snapCache
  unless rs₀ == .true do throwError "expected .true before 300 theorem additions"
  let snapBaseCount ← Kernel.VM.cachedDeclCount snapCache
  let mut curMap₂ := env.constants.map₂
  for i in [:300] do
    let nm := Name.num `seqHamtThm i
    let tInfo : TheoremVal := {
      name := nm, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro
    }
    let nextMap₂ := curMap₂.insert nm (.thmInfo tInfo)
    let prevEnv : Kernel.Environment := { env with constants := { map₁ := env.constants.map₁, map₂ := curMap₂ } }
    let nextEnv : Kernel.Environment := { env with constants := { map₁ := env.constants.map₁, map₂ := nextMap₂ } }
    unless (Kernel.VM.Core.Snapshot.checkStep prevEnv nextEnv rfl).isSome do
      throwError "Snapshot.checkStep failed at sequential theorem {i}"
    curMap₂ := nextMap₂
  let finalEnv : Kernel.Environment := { env with constants := { map₁ := env.constants.map₁, map₂ := curMap₂ } }
  let rs₁ ← Kernel.VM.evalDecisionCached finalEnv e₁ 134217728 snapCache
  let snapEndCount ← Kernel.VM.cachedDeclCount snapCache
  unless rs₁ == .true && snapEndCount == snapBaseCount do
    throwError "cached session reset across 300 theorem additions ({snapEndCount} != {snapBaseCount})"

  -- 7e. >13 KB String decisions, `Eq.rec` string transport, and `ValueEq.fastEq` fast paths.
  let bigStrA := String.ofList (List.replicate 20000 'a')
  let bigStrB := bigStrA.push 'b'
  let eqSame ← mkDecide (← mkEq (mkStrLit bigStrA) (mkStrLit bigStrA))
  let eqDiff ← mkDecide (← mkEq (mkStrLit bigStrA) (mkStrLit bigStrB))
  let strTy := mkConst ``String
  let strRefl := mkApp2 (mkConst ``Eq.refl [1]) strTy (mkStrLit bigStrA)
  let strMotive := mkLambda `y .default strTy
    (mkLambda `h .default (mkApp3 (mkConst ``Eq [1]) strTy (mkStrLit bigStrA) (mkBVar 0)) (mkConst ``Bool))
  let strTrans := mkApp6 (mkConst ``Eq.rec [0, 1]) strTy (mkStrLit bigStrA) strMotive
    (mkConst ``Bool.true) (mkStrLit bigStrA) strRefl
  let sBig := Kernel.VM.Core.Session.empty (.kernel env)
  unless (sBig.eval eqSame).1 == .true do
    throwError "expected 20 KB equal String decision to evaluate to .true"
  unless (sBig.eval eqDiff).1 == .false do
    throwError "expected 20 KB distinct String decision to evaluate to .false"
  unless (sBig.eval strTrans).1 == .true do
    throwError "expected 20 KB String Eq.rec transport to evaluate to .true"
  if Kernel.VM.Memo.sameValue (.str bigStrA) (.str bigStrB) then
    throwError "expected Memo.sameValue to distinguish 20 KB strings"
  if Kernel.VM.Memo.sameValue
      (.ctor ``Prod.mk 0 (Array.replicate 80 (.nat 1)))
      (.ctor ``Prod.mk 1 (Array.replicate 80 (.nat 1))) then
    throwError "expected Memo.sameValue to reject mismatched constructor tags above budget"



