module

public import RieszChaos.ProofsB.SoftReverse.SdkDiff2

/-! # `sdk_W_diff`: `C¹` regularity and the phase derivative bound of `sdyW` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- Pointwise phase derivative bound of the pair function `sdyW`. -/
lemma sdk_W_diff_pt {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (a : Phase × Phase) :
    ‖fderiv ℝ (fun q : Phase × Phase => ⟪sdkPsi g Φ s q, sdkQ χ d g Φ s q⟫_ℝ) a‖ ≤
      3 * C ^ 3 * (sdyE 3 d (sdkX Φ s a) + 1) := by
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hd := hD.d_pos
  obtain ⟨hΨc, hXc, hEc, hQc⟩ := sdk_pieces hD hs
  obtain ⟨hΨlip, hXlip, hElip⟩ := sdk_lip_pieces hD hs
  have hKX : ContDiff ℝ 1 (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) :=
    (rk_regKernel_contDiff (by norm_num) hD.cutoff hd).comp hXc
  have hΨd : DifferentiableAt ℝ (sdkPsi g Φ s) a := hΨc.differentiable (by norm_num) a
  have hXd : DifferentiableAt ℝ (sdkX Φ s) a := hXc.differentiable (by norm_num) a
  have hEd : DifferentiableAt ℝ (sdkE χ d g Φ s) a := hEc.differentiable (by norm_num) a
  have hKd : DifferentiableAt ℝ (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) a :=
    hKX.differentiable (by norm_num) a
  have hQd : DifferentiableAt ℝ (sdkQ χ d g Φ s) a := hQc.differentiable (by norm_num) a
  have hΨbd : ‖fderiv ℝ (sdkPsi g Φ s) a‖ ≤ C * C :=
    sdk_fderiv_le_of_lip _ (mul_self_nonneg C) hΨlip a
  have hXbd : ‖fderiv ℝ (sdkX Φ s) a‖ ≤ 2 * C :=
    sdk_fderiv_le_of_lip _ (by linarith) hXlip a
  have hEbd : ‖fderiv ℝ (sdkE χ d g Φ s) a‖ ≤ C * C :=
    sdk_fderiv_le_of_lip _ (mul_self_nonneg C) hElip a
  have hKdiff : HasFDerivAt (regularisedKernel 2 χ d) (fderiv ℝ (regularisedKernel 2 χ d) (sdkX Φ s a))
      (sdkX Φ s a) :=
    ((rk_regKernel_contDiff (by norm_num) hD.cutoff hd).differentiable (by norm_num) _).hasFDerivAt
  have hcomp : fderiv ℝ (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) a =
      (fderiv ℝ (regularisedKernel 2 χ d) (sdkX Φ s a)).comp (fderiv ℝ (sdkX Φ s) a) :=
    (HasFDerivAt.comp (g := regularisedKernel 2 χ d) a hKdiff hXd.hasFDerivAt).fderiv
  have hKbd : ‖fderiv ℝ (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) a‖ ≤
      (C * sdyE 3 d (sdkX Φ s a)) * (2 * C) := by
    rw [hcomp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD.ker_deriv _) hXbd (norm_nonneg _)
        (mul_nonneg hC (Real.rpow_nonneg (le_max_of_le_right hd.le) _)))
  have hQbd : ‖fderiv ℝ (sdkQ χ d g Φ s) a‖ ≤ (C * sdyE 3 d (sdkX Φ s a)) * (2 * C) + C * C := by
    have e : sdkQ χ d g Φ s = fun q => regularisedKernel 2 χ d (sdkX Φ s q) - sdkE χ d g Φ s q :=
      rfl
    have hsub : HasFDerivAt (fun q => regularisedKernel 2 χ d (sdkX Φ s q) - sdkE χ d g Φ s q)
        (fderiv ℝ (fun q => regularisedKernel 2 χ d (sdkX Φ s q)) a - fderiv ℝ (sdkE χ d g Φ s) a) a :=
      hKd.hasFDerivAt.sub hEd.hasFDerivAt
    rw [e, hsub.fderiv]
    exact (norm_sub_le _ _).trans (add_le_add hKbd hEbd)
  have hΨval : ‖sdkPsi g Φ s a‖ ≤ C := hD.score s hs (Φ s 0 a.1)
  have hE2 := hD.ker (sdkX Φ s a)
  have hEv := hD.field s hs (position (Φ s 0 a.1))
  have hQval : ‖sdkQ χ d g Φ s a‖ ≤ C * sdyE 2 d (sdkX Φ s a) + C :=
    (norm_sub_le _ _).trans (add_le_add hE2 hEv)
  have hmain := sdk_inner_fderiv_le hΨd.hasFDerivAt hQd.hasFDerivAt
  have he2 := sdk_E2_le_E3 hd (sdkX Φ s a)
  have he3 : 0 ≤ sdyE 3 d (sdkX Φ s a) := Real.rpow_nonneg (le_max_of_le_right hd.le) _
  have hA0 : 0 ≤ ‖fderiv ℝ (sdkPsi g Φ s) a‖ := norm_nonneg _
  have hB0 : 0 ≤ ‖fderiv ℝ (sdkQ χ d g Φ s) a‖ := norm_nonneg _
  have hE2n : 0 ≤ sdyE 2 d (sdkX Φ s a) := sdk_E_nonneg hd _
  have hQ0 : 0 ≤ C * sdyE 2 d (sdkX Φ s a) + C := by positivity
  have t1 : ‖sdkQ χ d g Φ s a‖ * ‖fderiv ℝ (sdkPsi g Φ s) a‖ ≤
      (C * sdyE 2 d (sdkX Φ s a) + C) * (C * C) :=
    mul_le_mul hQval hΨbd hA0 hQ0
  have t2 : ‖sdkPsi g Φ s a‖ * ‖fderiv ℝ (sdkQ χ d g Φ s) a‖ ≤
      C * ((C * sdyE 3 d (sdkX Φ s a)) * (2 * C) + C * C) :=
    mul_le_mul hΨval hQbd hB0 (by nlinarith [mul_nonneg hC he3])
  have hC3 : 0 ≤ C * C * C := by positivity
  have hfin : (C * sdyE 2 d (sdkX Φ s a) + C) * (C * C) +
      C * ((C * sdyE 3 d (sdkX Φ s a)) * (2 * C) + C * C) ≤
      3 * C ^ 3 * (sdyE 3 d (sdkX Φ s a) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left he2 hC3]
  exact hmain.trans ((add_le_add t1 t2).trans hfin)

/-- Derivative of `sdyW` in the pair of marks: `C¹`, and bounded by the envelope `E₃ + 1`. -/

theorem sdk_W_diff (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T,
        ContDiff ℝ 1 (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) ∧
          ∀ z z' : Phase,
            ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ s q.1 q.2) (z, z')‖ ≤
              C' * (sdyE 3 d (sdyX Φ s z z') + 1) := by
  refine ⟨3 * (max C 0) ^ 3, by positivity, ?_⟩
  intro d T χ g Φ hD s hs
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  rw [max_eq_left hC, sdk_sdyW_eq]
  obtain ⟨hΨc, hXc, hEc, hQc⟩ := sdk_pieces hD hs
  refine ⟨ContDiff.inner ℝ hΨc hQc, fun z z' => ?_⟩
  exact sdk_W_diff_pt hD hs (z, z')

end RieszChaos.ProofsB
