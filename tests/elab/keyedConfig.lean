module

import all Lean.Meta.Basic
import all Lean.Meta.TransparencyMode

/-!
This file proves that optimized bit-fiddling operations on WHNF config keys are correct.
-/

open Lean Meta

/-!
# Preparations
-/

/--
A term shifted left by `k` (with `3 ≤ k < 64`) is unchanged by `>>> 3 <<< 3`
(its bits all sit at position ≥ 3, so clearing the low 3 bits is a no-op).
-/
theorem shiftLeft_shiftRight_shiftLeft_of_three_le (x k : UInt64) (hk3 : 3 ≤ k.toNat) (hk64 : k.toNat < 64) :
    (x <<< k) >>> (3:UInt64) <<< 3 = x <<< k := by
  apply UInt64.toBitVec_inj.1
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  have hkn : (k.toBitVec % 64).toNat = k.toNat := by
    rw [BitVec.toNat_umod]; exact Nat.mod_eq_of_lt hk64
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
             BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
             show (UInt64.toBitVec 3 % 64).toNat = 3 from by decide, hkn]
  rw [show 3 + (i - 3) - k.toNat = i - k.toNat from by omega]
  rcases Nat.lt_or_ge i 3 with h|h <;> rcases Nat.lt_or_ge i k.toNat with h'|h' <;>
    simp_all <;> omega

/-!
# Proofs
-/

example (c : ConfigWithKey) (h : c.config.toKey = c.key) :
    let c' := c.withCanUnfoldAtMatcherPred
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.withCanUnfoldAtMatcherPred] at h ⊢
  subst h
  simp only [Config.toKey, CanUnfoldPredicateConfig.atMatcher]
  cases cfg.canUnfoldPredicateConfig.toBool <;>
    simp [Bool.toUInt64, UInt64.or_assoc, UInt64.or_self, UInt64.or_zero]

example (c : ConfigWithKey) (t : TransparencyMode) (h : c.config.toKey = c.key) :
    let c' := c.setTransparency t
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.setTransparency] at h ⊢
  subst h
  simp only [Config.toKey, UInt64.shiftRight_or, UInt64.shiftLeft_or,
             show cfg.transparency.toUInt64 >>> (3:UInt64) = 0 from by cases cfg.transparency <;> rfl,
             UInt64.zero_or]
  repeat rw [shiftLeft_shiftRight_shiftLeft_of_three_le _ _ (by decide) (by decide)]
  -- Without generalizing these away, the proof is too slow.
  -- We could use `bv_decide` at the cost of heavier imports.
  generalize (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a, (_ : UInt64) <<< _ = a,
    (_ : UInt64) <<< _ = a
  simp only [UInt64.or_assoc, UInt64.or_comm]

theorem or_and_distrib (a b c : UInt64) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply UInt64.toBitVec_inj.1
  rw [BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  simp [Bool.and_or_distrib_right]

theorem boolShift_and (b : Bool) (k m : UInt64) (h : ((1 : UInt64) <<< k) &&& m = (1 : UInt64) <<< k) :
    (b.toUInt64 <<< k) &&& m = b.toUInt64 <<< k := by
  cases b <;> simp_all [Bool.toUInt64]

theorem boolShift_and_zero (b : Bool) (k m : UInt64) (h : ((1 : UInt64) <<< k) &&& m = 0) :
    (b.toUInt64 <<< k) &&& m = 0 := by
  cases b <;> simp_all [Bool.toUInt64]

theorem toKey_and_transparencyMask (cfg : Config) :
    cfg.toKey &&& configTransparencyMask = cfg.transparency.toUInt64 := by
  simp only [Config.toKey, or_and_distrib,
    show (cfg.etaStruct.toUInt64 <<< configEtaStructShift) &&& configTransparencyMask = 0 from by
      cases cfg.etaStruct <;> rfl,
    show (cfg.proj.toUInt64 <<< configProjShift) &&& configTransparencyMask = 0 from by
      cases cfg.proj <;> rfl,
    show cfg.transparency.toUInt64 &&& configTransparencyMask = cfg.transparency.toUInt64 from by
      cases cfg.transparency <;> rfl]
  repeat rw [boolShift_and_zero _ _ _ (by decide)]
  simp only [UInt64.or_zero]

example (c : ConfigWithKey) (h : c.config.toKey = c.key) :
    let c' := c.toInferType
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.toInferType] at h ⊢
  subst h
  split
  · rfl
  · have hmask : inferTypeConfigMask = 0x3ef007 := by decide
    have hbits : inferTypeConfigBits =
        ((true.toUInt64 <<< configIotaShift) |||
         (true.toUInt64 <<< configBetaShift) |||
         (true.toUInt64 <<< configZetaShift) |||
         (true.toUInt64 <<< configZetaDeltaShift) |||
         (EtaStructMode.all.toUInt64 <<< configEtaStructShift) |||
         (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) |||
         (true.toUInt64 <<< configZetaHaveShift)) := by decide
    dsimp only [inferTypeConfigKey]
    rw [toKey_and_transparencyMask, hmask, hbits]
    simp only [Config.toKey, or_and_distrib,
      show cfg.transparency.toUInt64 &&& ~~~(0x3ef007 : UInt64) = 0 from by
        cases cfg.transparency <;> decide,
      show (cfg.etaStruct.toUInt64 <<< configEtaStructShift) &&& ~~~(0x3ef007 : UInt64) = 0 from by
        cases cfg.etaStruct <;> decide,
      show (cfg.proj.toUInt64 <<< configProjShift) &&& ~~~(0x3ef007 : UInt64) = 0 from by
        cases cfg.proj <;> decide]
    repeat first
      | rw [boolShift_and _ _ _ (by decide)]
      | rw [boolShift_and_zero _ _ _ (by decide)]
    simp only [UInt64.zero_or, UInt64.or_zero]
    have ht :
        (if cfg.transparency.lt .default then TransparencyMode.default else cfg.transparency).toUInt64 =
        (if cfg.transparency.toUInt64 <= TransparencyMode.default.toUInt64 then
          cfg.transparency.toUInt64 else TransparencyMode.default.toUInt64) := by
      cases cfg.transparency <;> decide
    rw [ht]
    generalize
      (cfg.foApprox.toUInt64 <<< configFoApproxShift) = a1,
      (cfg.ctxApprox.toUInt64 <<< configCtxApproxShift) = a2,
      (cfg.quasiPatternApprox.toUInt64 <<< configQuasiPatternShift) = a3,
      (cfg.constApprox.toUInt64 <<< configConstApproxShift) = a4,
      (cfg.isDefEqStuckEx.toUInt64 <<< configIsDefEqStuckExShift) = a5,
      (cfg.unificationHints.toUInt64 <<< configUnificationHintsShift) = a6,
      (cfg.proofIrrelevance.toUInt64 <<< configProofIrrelevanceShift) = a7,
      (cfg.assignSyntheticOpaque.toUInt64 <<< configAssignSynthOpaqueShift) = a8,
      (cfg.offsetCnstrs.toUInt64 <<< configOffsetCnstrsShift) = a9,
      (cfg.univApprox.toUInt64 <<< configUnivApproxShift) = a10,
      (cfg.zetaUnused.toUInt64 <<< configZetaUnusedShift) = a11,
      (cfg.stringLitToCtor.toUInt64 <<< configStringLitToCtorShift) = a12,
      (cfg.canUnfoldPredicateConfig.toBool.toUInt64 <<< configCanUnfoldPredShift) = a13,
      (if cfg.transparency.toUInt64 <= TransparencyMode.default.toUInt64 then
        cfg.transparency.toUInt64 else TransparencyMode.default.toUInt64) = tr,
      (true.toUInt64 <<< configIotaShift) = b1,
      (true.toUInt64 <<< configBetaShift) = b2,
      (true.toUInt64 <<< configZetaShift) = b3,
      (true.toUInt64 <<< configZetaDeltaShift) = b4,
      (EtaStructMode.all.toUInt64 <<< configEtaStructShift) = b5,
      (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) = b6,
      (true.toUInt64 <<< configZetaHaveShift) = b7
    have or_left_comm (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
      rw [← UInt64.or_assoc, UInt64.or_comm a b, UInt64.or_assoc]
    simp only [UInt64.or_assoc, UInt64.or_comm, or_left_comm]

example (c : ConfigWithKey) (h : c.config.toKey = c.key) :
    let c' := c.withProjYesWithDeltaI
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.withProjYesWithDeltaI] at h ⊢
  subst h
  have hproj :
      (cfg.proj.toUInt64 <<< configProjShift) ||| configProjMask =
      (ProjReductionKind.yesWithDeltaI.toUInt64 <<< configProjShift) := by
    cases cfg.proj <;> decide
  simp only [Config.toKey]
  rw [← hproj]
  generalize
    (cfg.transparency.toUInt64 |||
      (cfg.foApprox.toUInt64 <<< configFoApproxShift) |||
      (cfg.ctxApprox.toUInt64 <<< configCtxApproxShift) |||
      (cfg.quasiPatternApprox.toUInt64 <<< configQuasiPatternShift) |||
      (cfg.constApprox.toUInt64 <<< configConstApproxShift) |||
      (cfg.isDefEqStuckEx.toUInt64 <<< configIsDefEqStuckExShift) |||
      (cfg.unificationHints.toUInt64 <<< configUnificationHintsShift) |||
      (cfg.proofIrrelevance.toUInt64 <<< configProofIrrelevanceShift) |||
      (cfg.assignSyntheticOpaque.toUInt64 <<< configAssignSynthOpaqueShift) |||
      (cfg.offsetCnstrs.toUInt64 <<< configOffsetCnstrsShift) |||
      (cfg.iota.toUInt64 <<< configIotaShift) |||
      (cfg.beta.toUInt64 <<< configBetaShift) |||
      (cfg.zeta.toUInt64 <<< configZetaShift) |||
      (cfg.zetaDelta.toUInt64 <<< configZetaDeltaShift) |||
      (cfg.univApprox.toUInt64 <<< configUnivApproxShift) |||
      (cfg.etaStruct.toUInt64 <<< configEtaStructShift)) = pre,
    (cfg.proj.toUInt64 <<< configProjShift) = p,
    configProjMask = m,
    (cfg.zetaHave.toUInt64 <<< configZetaHaveShift) = z1,
    (cfg.zetaUnused.toUInt64 <<< configZetaUnusedShift) = z2,
    (cfg.stringLitToCtor.toUInt64 <<< configStringLitToCtorShift) = s1,
    (cfg.canUnfoldPredicateConfig.toBool.toUInt64 <<< configCanUnfoldPredShift) = u1
  have or_left_comm (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
    rw [← UInt64.or_assoc, UInt64.or_comm a b, UInt64.or_assoc]
  simp only [UInt64.or_assoc, UInt64.or_comm, or_left_comm]

example (c : ConfigWithKey) (h : c.config.toKey = c.key) :
    let c' := c.toImplicit
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.toImplicit] at h ⊢
  subst h
  split
  · rfl
  · have hmask : implicitConfigMask = 0x38f007 := by decide
    have hbits : implicitConfigBits =
        ((true.toUInt64 <<< configIotaShift) |||
         (true.toUInt64 <<< configBetaShift) |||
         (true.toUInt64 <<< configZetaShift) |||
         (true.toUInt64 <<< configZetaDeltaShift) |||
         (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) |||
         (true.toUInt64 <<< configZetaHaveShift)) := by decide
    dsimp only [implicitConfigKey]
    rw [toKey_and_transparencyMask, hmask, hbits]
    simp only [Config.toKey, or_and_distrib,
      show cfg.transparency.toUInt64 &&& ~~~(0x38f007 : UInt64) = 0 from by
        cases cfg.transparency <;> decide,
      show (cfg.etaStruct.toUInt64 <<< configEtaStructShift) &&& ~~~(0x38f007 : UInt64) =
          cfg.etaStruct.toUInt64 <<< configEtaStructShift from by
        cases cfg.etaStruct <;> decide,
      show (cfg.proj.toUInt64 <<< configProjShift) &&& ~~~(0x38f007 : UInt64) = 0 from by
        cases cfg.proj <;> decide]
    repeat first
      | rw [boolShift_and _ _ _ (by decide)]
      | rw [boolShift_and_zero _ _ _ (by decide)]
    simp only [UInt64.zero_or, UInt64.or_zero]
    have ht :
        (if cfg.transparency.lt .implicit then TransparencyMode.implicit else cfg.transparency).toUInt64 =
        (if cfg.transparency.toUInt64 <= TransparencyMode.default.toUInt64 then
          cfg.transparency.toUInt64 else TransparencyMode.implicit.toUInt64) := by
      cases cfg.transparency <;> decide
    rw [ht]
    generalize
      (cfg.foApprox.toUInt64 <<< configFoApproxShift) = a1,
      (cfg.ctxApprox.toUInt64 <<< configCtxApproxShift) = a2,
      (cfg.quasiPatternApprox.toUInt64 <<< configQuasiPatternShift) = a3,
      (cfg.constApprox.toUInt64 <<< configConstApproxShift) = a4,
      (cfg.isDefEqStuckEx.toUInt64 <<< configIsDefEqStuckExShift) = a5,
      (cfg.unificationHints.toUInt64 <<< configUnificationHintsShift) = a6,
      (cfg.proofIrrelevance.toUInt64 <<< configProofIrrelevanceShift) = a7,
      (cfg.assignSyntheticOpaque.toUInt64 <<< configAssignSynthOpaqueShift) = a8,
      (cfg.offsetCnstrs.toUInt64 <<< configOffsetCnstrsShift) = a9,
      (cfg.etaStruct.toUInt64 <<< configEtaStructShift) = a10,
      (cfg.univApprox.toUInt64 <<< configUnivApproxShift) = a11,
      (cfg.zetaUnused.toUInt64 <<< configZetaUnusedShift) = a12,
      (cfg.stringLitToCtor.toUInt64 <<< configStringLitToCtorShift) = a13,
      (cfg.canUnfoldPredicateConfig.toBool.toUInt64 <<< configCanUnfoldPredShift) = a14,
      (if cfg.transparency.toUInt64 <= TransparencyMode.default.toUInt64 then
        cfg.transparency.toUInt64 else TransparencyMode.implicit.toUInt64) = tr,
      (true.toUInt64 <<< configIotaShift) = b1,
      (true.toUInt64 <<< configBetaShift) = b2,
      (true.toUInt64 <<< configZetaShift) = b3,
      (true.toUInt64 <<< configZetaDeltaShift) = b4,
      (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) = b5,
      (true.toUInt64 <<< configZetaHaveShift) = b6
    have or_left_comm (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
      rw [← UInt64.or_assoc, UInt64.or_comm a b, UInt64.or_assoc]
    simp only [UInt64.or_assoc, UInt64.or_comm, or_left_comm]

example (c : ConfigWithKey) (h : c.config.toKey = c.key) :
    let c' := c.toExactInstances
    c'.config.toKey = c'.key := by
  obtain ⟨cfg, k⟩ := c
  simp only [ConfigWithKey.toExactInstances] at h ⊢
  subst h
  split
  · rfl
  · have hmask : implicitConfigMask = 0x38f007 := by decide
    have hbits : (implicitConfigBits ||| TransparencyMode.instances.toUInt64) =
        ((true.toUInt64 <<< configIotaShift) |||
         (true.toUInt64 <<< configBetaShift) |||
         (true.toUInt64 <<< configZetaShift) |||
         (true.toUInt64 <<< configZetaDeltaShift) |||
         (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) |||
         (true.toUInt64 <<< configZetaHaveShift) |||
         TransparencyMode.instances.toUInt64) := by decide
    dsimp only [exactInstancesConfigKey]
    rw [hmask, hbits]
    simp only [Config.toKey, or_and_distrib,
      show cfg.transparency.toUInt64 &&& ~~~(0x38f007 : UInt64) = 0 from by
        cases cfg.transparency <;> decide,
      show (cfg.etaStruct.toUInt64 <<< configEtaStructShift) &&& ~~~(0x38f007 : UInt64) =
          cfg.etaStruct.toUInt64 <<< configEtaStructShift from by
        cases cfg.etaStruct <;> decide,
      show (cfg.proj.toUInt64 <<< configProjShift) &&& ~~~(0x38f007 : UInt64) = 0 from by
        cases cfg.proj <;> decide]
    repeat first
      | rw [boolShift_and _ _ _ (by decide)]
      | rw [boolShift_and_zero _ _ _ (by decide)]
    simp only [UInt64.zero_or, UInt64.or_zero]
    generalize
      (cfg.foApprox.toUInt64 <<< configFoApproxShift) = a1,
      (cfg.ctxApprox.toUInt64 <<< configCtxApproxShift) = a2,
      (cfg.quasiPatternApprox.toUInt64 <<< configQuasiPatternShift) = a3,
      (cfg.constApprox.toUInt64 <<< configConstApproxShift) = a4,
      (cfg.isDefEqStuckEx.toUInt64 <<< configIsDefEqStuckExShift) = a5,
      (cfg.unificationHints.toUInt64 <<< configUnificationHintsShift) = a6,
      (cfg.proofIrrelevance.toUInt64 <<< configProofIrrelevanceShift) = a7,
      (cfg.assignSyntheticOpaque.toUInt64 <<< configAssignSynthOpaqueShift) = a8,
      (cfg.offsetCnstrs.toUInt64 <<< configOffsetCnstrsShift) = a9,
      (cfg.etaStruct.toUInt64 <<< configEtaStructShift) = a10,
      (cfg.univApprox.toUInt64 <<< configUnivApproxShift) = a11,
      (cfg.zetaUnused.toUInt64 <<< configZetaUnusedShift) = a12,
      (cfg.stringLitToCtor.toUInt64 <<< configStringLitToCtorShift) = a13,
      (cfg.canUnfoldPredicateConfig.toBool.toUInt64 <<< configCanUnfoldPredShift) = a14,
      TransparencyMode.instances.toUInt64 = tr,
      (true.toUInt64 <<< configIotaShift) = b1,
      (true.toUInt64 <<< configBetaShift) = b2,
      (true.toUInt64 <<< configZetaShift) = b3,
      (true.toUInt64 <<< configZetaDeltaShift) = b4,
      (ProjReductionKind.yesWithDelta.toUInt64 <<< configProjShift) = b5,
      (true.toUInt64 <<< configZetaHaveShift) = b6
    have or_left_comm (a b c : UInt64) : a ||| (b ||| c) = b ||| (a ||| c) := by
      rw [← UInt64.or_assoc, UInt64.or_comm a b, UInt64.or_assoc]
    simp only [UInt64.or_assoc, UInt64.or_comm, or_left_comm]
