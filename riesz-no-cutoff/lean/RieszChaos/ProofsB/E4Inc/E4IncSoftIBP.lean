module

public import RieszChaos.Proofs.BeApplyIBP
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.ProofsB.SoftFlowTransport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- **Integration by parts in velocity for a soft Coulomb profile.**  Under
`SoftProfileCoulomb T0 f`, for a `C¹` phase function `q` with bounded value
and bounded velocity gradient, and a measurable position field `a` which is
integrable against `vlasovMeasure f s`,
`∫ ⟨∇_v q, a⟩ dμ_s = -∫ q ⟨ψ_s, a⟩ dμ_s`. -/
theorem soft_be_ibp {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {C : ℝ}
    (hqb : ∀ z : Phase, |q z| ≤ C)
    (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ C)
    {a : Pos → Pos} (ha : Measurable a)
    (haI : Integrable (fun w : Phase => ‖a w.1‖) (vlasovMeasure f s)) :
    ∫ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
        ∂(vlasovMeasure f s)
      = -∫ w : Phase, q w * inner ℝ (velocityScore f s w) (a w.1)
        ∂(vlasovMeasure f s) := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hqb 0)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (f s) := hf.regularity.slice_contDiff s hs
  have hfc : Continuous (f s) := hcd.continuous
  have hfd : Continuous (fderiv ℝ (f s)) := hcd.continuous_fderiv (by simp)
  have hfdiff : Differentiable ℝ (f s) := hcd.differentiable (by simp)
  have hqdiff : Differentiable ℝ q := hq.differentiable (by simp)
  have hqc : Continuous q := hq.continuous
  have hfpos : ∀ w, 0 < f s w := fun w => SoftProfileCoulomb.positive_at hf hs w
  have hDq : ∀ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      = fderiv ℝ q w (0, a w.1) := by
    intro w
    rw [be_inner_gradient, be_fderiv_slice hqdiff]
  have hψ : ∀ w : Phase, f s w * inner ℝ (velocityScore f s w) (a w.1)
      = fderiv ℝ (f s) w (0, a w.1) := fun w => ecm1_score_inner hf hs w (a w.1)
  have hqa : ∀ w : Phase, ‖fderiv ℝ q w (0, a w.1)‖ ≤ C * ‖a w.1‖ := by
    intro w
    rw [← hDq w]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hqg w) (norm_nonneg _))
  have hψa : ∀ w : Phase, ‖inner ℝ (velocityScore f s w) (a w.1)‖ ≤ B * ‖a w.1‖ := fun w =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB s hs w) (norm_nonneg _))
  have hDf : ∀ w : Phase, ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ f s w * (B * ‖a w.1‖) := by
    intro w
    rw [← hψ w, norm_mul, Real.norm_of_nonneg (hfpos w).le]
    exact mul_le_mul_of_nonneg_left (hψa w) (hfpos w).le
  have hm1 : Measurable (fun w : Phase => fderiv ℝ q w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hm2 : Measurable (fun w : Phase => fderiv ℝ (f s) w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hfa : Integrable (fun w : Phase => f s w * ‖a w.1‖) (volume : Measure Phase) := by
    have := (ecm1_vlasov_integrable hf hs (fun w : Phase => ‖a w.1‖)).1 haI
    simpa [smul_eq_mul] using this
  have hG1 : Integrable (fun w : Phase => f s w * fderiv ℝ q w (0, a w.1))
      (volume : Measure Phase) := by
    refine (hfa.const_mul C).mono' (hfc.measurable.mul hm1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos w).le]
    calc f s w * ‖fderiv ℝ q w (0, a w.1)‖ ≤ f s w * (C * ‖a w.1‖) :=
          mul_le_mul_of_nonneg_left (hqa w) (hfpos w).le
      _ = C * (f s w * ‖a w.1‖) := by ring
  have hG2 : Integrable (fun w : Phase => q w * fderiv ℝ (f s) w (0, a w.1))
      (volume : Measure Phase) := by
    refine ((hfa.const_mul (C * B))).mono' (hqc.measurable.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |q w| * ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ C * (f s w * (B * ‖a w.1‖)) :=
          mul_le_mul (hqb w) (hDf w) (norm_nonneg _) hC0
      _ = C * B * (f s w * ‖a w.1‖) := by ring
  have hslice : ∀ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    intro x
    have hpr : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => ((x, u) : Phase)) v :=
      fun v => (differentiableAt_const x).prodMk differentiableAt_id
    have hφd : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => f s (x, u)) v :=
      fun v => (hfdiff (x, v)).comp v (hpr v)
    have hud : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
      fun v => (hqdiff (x, v)).comp v (hpr v)
    have eq_q : ∀ v : Pos, fderiv ℝ q (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => q (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hqdiff x v (a x)).symm
    have eq_f : ∀ v : Pos, fderiv ℝ (f s) (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => f s (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hfdiff x v (a x)).symm
    have hφcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => f s (x, u)) :=
      hcd.comp (contDiff_const.prodMk contDiff_id)
    have hucd : ContDiff ℝ 1 (fun u : Pos => q (x, u)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hφI : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
      hf.classical.spatialDensity_integrable s hs x
    have hφc : Continuous (fun v : Pos => f s (x, v)) :=
      hfc.comp (continuous_const.prodMk continuous_id)
    have huc : Continuous (fun v : Pos => q (x, v)) :=
      hqc.comp (continuous_const.prodMk continuous_id)
    have hdφ_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)) :=
      (hφcd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdu_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) :=
      (hucd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖
        ≤ f s (x, v) * (B * ‖a x‖) := by
      intro v
      rw [← eq_f v]
      exact hDf (x, v)
    have hdu_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖ ≤ C * ‖a x‖ := by
      intro v
      rw [← eq_q v]
      exact hqa (x, v)
    have h1 : Integrable (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)
        * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C * (B * ‖a x‖)) hφI
        (hdφ_c.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖ * ‖q (x, v)‖
          ≤ (f s (x, v) * (B * ‖a x‖)) * C := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul (hdφ_bd v) (hqb (x, v)) (norm_nonneg _)
              (mul_nonneg (hfpos _).le (mul_nonneg hB0 (norm_nonneg _)))
        _ = C * (B * ‖a x‖) * f s (x, v) := by ring
    have h2 : Integrable (fun v : Pos => f s (x, v)
        * fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C * ‖a x‖) hφI
        (hφc.mul hdu_c).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖
          ≤ f s (x, v) * (C * ‖a x‖) := mul_le_mul_of_nonneg_left (hdu_bd v) (hfpos _).le
        _ = C * ‖a x‖ * f s (x, v) := by ring
    have h3 : Integrable (fun v : Pos => f s (x, v) * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := C) hφI (hφc.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖q (x, v)‖ ≤ f s (x, v) * C := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb _) (hfpos _).le
        _ = C * f s (x, v) := by ring
    have key := be_slice_ibp (a x) hφd hud h1 h2 h3
    simp only [eq_q, eq_f]
    rw [key]
    congr 1
    congr 1
    funext v
    ring
  have hLHS : ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG1)
  have hRHS : ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG2)
  have hL : ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      ∂(vlasovMeasure f s) = ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1) := by
    simp only [hDq]
    rw [ecm1_vlasov_integral hf hs (fun w : Phase => fderiv ℝ q w (0, a w.1))]
    simp only [smul_eq_mul]
  have hR : ∫ w, q w * inner ℝ (velocityScore f s w) (a w.1) ∂(vlasovMeasure f s)
      = ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1) := by
    rw [ecm1_vlasov_integral hf hs (fun w : Phase => q w * inner ℝ (velocityScore f s w) (a w.1))]
    congr 1
    funext w
    simp only [smul_eq_mul]
    rw [← hψ w]
    ring
  rw [hL, hR, hLHS, hRHS]
  calc ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = ∫ x : Pos, -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = -∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := integral_neg _

end RieszChaos.ProofsB.E4Inc
