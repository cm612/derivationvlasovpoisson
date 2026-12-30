module

public import RieszChaos.ProofsB.Lead.HsjB4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.SoftGrad

namespace RieszChaos.ProofsB.HsjB

lemma hsj_amgm (a b : ℝ) : |a * b| ≤ (a * a + b * b) / 2 :=
  abs_le.mpr ⟨by nlinarith [sq_nonneg (a + b)], by nlinarith [sq_nonneg (a - b)]⟩

lemma hsj_int_pair {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0) :
    Integrable (fun p : Phase × Phase => bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  haveI := hsj_B_finite hb
  obtain ⟨M, hM0, hM⟩ := hsj_B_kernel_bound hb hΦ hT0 hχ hd hd1
  refine Integrable.mono' (integrable_const (M * M))
    ((hsj_B_kernel_p_cont hb hΦ hT0 hχ hd hr).mul (hsj_B_kernel_p_cont hb hΦ hT0 hχ hd hr')).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM r hr p) (hM r' hr' p) (abs_nonneg _) hM0

lemma hsj_gbound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) {C : ℝ} {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hDr : ∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d)
    (hDr' : ∫ p : Phase × Phase, bSourceKernel χ d f Φ r' p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d) :
    |∫ p : Phase × Phase, bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / d := by
  haveI := hsj_B_finite hb
  have hi1 := hsj_int_pair hb hΦ hT0 hχ hd hd1 hr hr
  have hi2 := hsj_int_pair hb hΦ hT0 hχ hd hd1 hr' hr'
  have hint : Integrable (fun p : Phase × Phase =>
      (bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r p.1 p.2
        + bSourceKernel χ d f Φ r' p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2) / 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (hi1.add hi2).div_const 2
  have hae : ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      ‖bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2‖ ≤
        (bSourceKernel χ d f Φ r p.1 p.2 * bSourceKernel χ d f Φ r p.1 p.2
          + bSourceKernel χ d f Φ r' p.1 p.2 * bSourceKernel χ d f Φ r' p.1 p.2) / 2 := by
    refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hsj_amgm _ _
  have hle := norm_integral_le_of_norm_le hint hae
  rw [integral_div, integral_add hi1 hi2] at hle
  rw [Real.norm_eq_abs] at hle
  refine le_trans hle ?_
  linarith

lemma hsj_diag_all {T : ℝ} {g : ℝ → ℝ} {C d : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn g (Icc 0 T)) (hdiag : ∀ r ∈ Ico (0:ℝ) T, g r ≤ C / d) :
    ∀ r ∈ Icc (0:ℝ) T, g r ≤ C / d := by
  have hcl : IsClosed (Icc (0:ℝ) T ∩ g ⁻¹' Iic (C / d)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico (0:ℝ) T ⊆ Icc (0:ℝ) T ∩ g ⁻¹' Iic (C / d) := fun r hr =>
    ⟨Ico_subset_Icc_self hr, hdiag r hr⟩
  have hcls := closure_minimal hsub hcl
  rw [closure_Ico (ne_of_lt hT)] at hcls
  intro r hr
  exact (hcls hr).2

end RieszChaos.ProofsB.HsjB
