module

public import RieszChaos.ProofsB.ExactCoulombIdentityTrace
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.ECM1OperatorsWeak
public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.ProofsB.ECM1KernelBounds

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Uniform operator bound on the regularised propagator `Ud N`, uniform in `N ≥ 1`. -/
theorem sfn_U_norm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ‖D.ops.Ud N t s‖ ≤ C := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := ec_frameFields D
  obtain ⟨C, hC0, TR, hrep, _hcont, hnorm⟩ := ecm1_regTR_uniform hf hΦ hT0 hχ
  refine ⟨Real.exp (C * T0), Real.exp_nonneg _, fun N hN s hs t ht => ?_⟩
  have hNpos : 0 < N := by omega
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  -- the generator agrees with the uniform Schur operator
  have hTdeq : ∀ r ∈ softTimeInterval T0, ‖D.ops.Td N r‖ ≤ C := by
    intro r hr
    have heq : D.ops.Td N r = TR (softCutoffScale σ N) r :=
      RieszChaos.ProofsB.M6.m4_represents_unique (D.ops.Td_rep N r hr) (hrep _ hd r hr)
    rw [heq]
    exact hnorm _ hd r hr
  have hTc : ContinuousOn (D.ops.Td N) (softTimeInterval T0) :=
    ec_Td_continuousOn D hNpos
  have hTcont : Continuous (kpExt (D.ops.Td N) 0 T0) :=
    hTc.comp_continuous (kpProj_continuous 0 T0) (fun x => kpProj_mem hT0.le x)
  have hM : ∀ r : ℝ, ‖kpExt (D.ops.Td N) 0 T0 r‖ ≤ C := fun r => by
    simpa [kpExt, kpProj_of_mem (kpProj_mem hT0.le r)] using
      hTdeq _ (kpProj_mem hT0.le r)
  have hV : IsLinearisedPropagator (Set.Icc (0 : ℝ) T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ) (D.ops.Td N)
      (fun u v => pr_U (kpExt (D.ops.Td N) 0 T0) u v) :=
    kp_isProp (a := (0 : ℝ)) (b := T0) (K := regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ)
      (T := D.ops.Td N)
      (fun r hr => D.ops.Td_rep N r ⟨hr.1, hr.2⟩)
      (by simpa only [softTimeInterval] using hTc) hT0.le
  have hid := IsLinearisedPropagator.unique (D.ops.Ud_prop N) hV
    (by simpa only [softTimeInterval] using hTc)
  have hUd : D.ops.Ud N t s = pr_U (kpExt (D.ops.Td N) 0 T0) t s := hid s hs t ht
  rw [hUd]
  have h := pr_U_norm_le (T := kpExt (D.ops.Td N) 0 T0) hTcont hM s t
  have h1 : ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hle : |t - s| ≤ T0 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
  have hC : 0 ≤ C := hC0
  calc ‖pr_U (kpExt (D.ops.Td N) 0 T0) t s‖
      ≤ ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ *
          Real.exp (C * |t - s|) := h
    _ ≤ 1 * Real.exp (C * |t - s|) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = Real.exp (C * |t - s|) := one_mul _
    _ ≤ Real.exp (C * T0) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hC)

end RieszChaos.ProofsB
