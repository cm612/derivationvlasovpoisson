module

public import RieszChaos.ProofsB.SoftReverse.SdoT
public import RieszChaos.Proofs.KernelP2
public import RieszChaos.Proofs.Propagator
public import RieszChaos.ProofsB.InterfaceAudit

/-! # The propagator `U = pr_U Tt` of the clamped generator family (prefix `sdo_`, step S2) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase}

/-- The clamped Dyson propagator is a linearised propagator for the kernel `W` on `[0,T]`. -/
theorem sdo_prop_of {W : ℝ → Phase → Phase → ℝ} {T : ℝ} [IsProbabilityMeasure μ]
    {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hT0 : 0 ≤ T) (hTc : Continuous Tt)
    (hfix : ∀ r, Tt (kpProj 0 T r) = Tt r)
    (hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r)) :
    IsLinearisedPropagator (softTimeInterval T) W Tt (pr_U Tt) := by
  have hr' : ∀ t ∈ softTimeInterval T, RepresentsIntegralOperator (W t) (Tt t) := by
    intro t ht
    have h := hrep t
    simp only [kpProj_of_mem ht] at h
    exact h
  have hp := kp_isProp (μ := μ) (a := 0) (b := T) (K := W) (T := Tt) hr' hTc.continuousOn hT0
  have hE : kpExt Tt 0 T = Tt := funext fun r => hfix r
  simp only [hE] at hp
  exact hp

/-- Norm bound `‖U_{t,s}‖ ≤ exp M` on `[0,T]`, for `T ≤ 1`. -/
theorem sdo_U_norm {M T : ℝ} {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ M) (hM0 : 0 ≤ M) (hT1 : T ≤ 1) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖pr_U Tt t s‖ ≤ Real.exp M := by
  have h1 := pr_U_norm_le hTc hM s t
  have h2 : ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h3 : |t - s| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ht.1, ht.2, hs.1, hs.2],
    by linarith [ht.1, ht.2, hs.1, hs.2]⟩
  have h4 : M * |t - s| ≤ M := by nlinarith
  calc ‖pr_U Tt t s‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |t - s|) := h1
    _ ≤ 1 * Real.exp M := mul_le_mul h2 (Real.exp_le_exp.mpr h4) (by positivity) zero_le_one
    _ = Real.exp M := one_mul _

/-- Lipschitz bound `‖U_{t,s} - 1‖ ≤ M exp M |t-s|` on `[0,T]`, for `T ≤ 1`. -/
theorem sdo_U_sub {M T : ℝ} {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ M) (hM0 : 0 ≤ M) (hT1 : T ≤ 1) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖pr_U Tt t s - 1‖ ≤ M * Real.exp M * |t - s| := by
  rw [pr_U_integral_eq hTc hM s t, sub_sub_cancel_left, norm_neg]
  have hsub : uIcc s t ⊆ Icc 0 T := uIcc_subset_Icc hs ht
  have hbd : ∀ r ∈ Set.uIoc s t, ‖Tt r * pr_U Tt r s‖ ≤ M * Real.exp M := by
    intro r hr
    have hr' : r ∈ Icc 0 T := hsub (uIoc_subset_uIcc hr)
    have hU := sdo_U_norm (μ := μ) hTc hM hM0 hT1 hr' hs
    calc ‖Tt r * pr_U Tt r s‖ ≤ ‖Tt r‖ * ‖pr_U Tt r s‖ := norm_mul_le _ _
      _ ≤ M * Real.exp M := mul_le_mul (hM r) hU (norm_nonneg _) hM0
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc ‖∫ r in s..t, Tt r * pr_U Tt r s‖ ≤ M * Real.exp M * |t - s| := by
        simpa [mul_comm] using this
    _ = M * Real.exp M * |t - s| := rfl

/-- Joint norm continuity of `(t,s) ↦ U_{t,s}`. -/
theorem sdo_U_cont {M : ℝ} {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ => pr_U Tt p.1 p.2) :=
  kp_pr_U_cont hTc hM

end RieszChaos.ProofsB
