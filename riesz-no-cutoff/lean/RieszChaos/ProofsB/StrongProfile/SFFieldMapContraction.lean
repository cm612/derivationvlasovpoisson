module

public import RieszChaos.ProofsB.StrongProfile.SFFieldMapBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Contraction estimates for the Riesz field map

For two bounded Lipschitz fields `E₁, E₂` with the same bounds `M, L`, we bound
the difference of the transported densities and of the field maps in terms of
`‖E₁ - E₂‖_∞`.  On a sufficiently short time interval the field map is a
contraction in the sup norm.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

/-- Chosen constant in the Gaussian gradient estimate. -/
noncomputable def spDatumDerivC : ℝ := Classical.choose spDatum_fderiv_bound

lemma spDatumDerivC_spec :
    0 ≤ spDatumDerivC ∧ ∀ z : Phase,
      ‖fderiv ℝ spDatum z‖ ≤ spDatumDerivC * Real.exp (-(1 / 2 : ℝ) * phaseNormSq z) :=
  Classical.choose_spec spDatum_fderiv_bound

/-- Weighted Lipschitz estimate for `spDatum` on a ball around `z`. -/
lemma spDatum_sub_le {z a b : Phase}
    (ha : ‖a - z‖ ≤ ‖z‖ / 2 + 1 / 16) (hb : ‖b - z‖ ≤ ‖z‖ / 2 + 1 / 16) :
    ‖spDatum a - spDatum b‖ ≤
      (spDatumDerivC * Real.exp (1 / 16)) *
        Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ := by
  obtain ⟨hC0, hC⟩ := spDatumDerivC_spec
  set r : ℝ := ‖z‖ / 2 + 1 / 16 with hr
  have hr0 : 0 ≤ r := by positivity
  have hconv : Convex ℝ (Metric.closedBall z r) := convex_closedBall z r
  by_cases hz : 1 ≤ ‖z‖
  · have hzpos : 0 < ‖z‖ := by linarith
    -- On the ball, the gradient has the announced Gaussian bound.
    have hfderiv : ∀ w ∈ Metric.closedBall z r,
        ‖fderiv ℝ spDatum w‖ ≤ spDatumDerivC *
          Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
      intro w hw
      have hw_dist : ‖w - z‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hw_norm : 7 / 16 * ‖z‖ ≤ ‖w‖ := by
        have htri : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
          have hEq : ‖z‖ = ‖(z - w) + w‖ := by congr 1; abel
          rw [hEq]
          calc ‖(z - w) + w‖ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
            _ = ‖w - z‖ + ‖w‖ := by rw [norm_sub_rev]
        have hrle : r ≤ 9 / 16 * ‖z‖ := by
          have h16 : (1 / 16 : ℝ) ≤ (1 / 16) * ‖z‖ := by nlinarith [hz]
          rw [hr]; linarith
        linarith
      have hQw : (49 / 512 : ℝ) * phaseNormSq z ≤ phaseNormSq w := by
        have hsq1 : ‖w‖ ^ 2 ≤ phaseNormSq w := norm_sq_le_phaseNormSq w
        have hsq2 : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := phaseNormSq_le_two_norm_sq z
        have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
        have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
        nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖, sq_nonneg (‖z‖ - ‖w‖)]
      have hQw2 : (1 / 32 : ℝ) * phaseNormSq z ≤ (1 / 2 : ℝ) * phaseNormSq w := by
        have hQz0 : 0 ≤ phaseNormSq z := phaseNormSq_nonneg z
        linarith
      calc ‖fderiv ℝ spDatum w‖
          ≤ spDatumDerivC * Real.exp (-(1 / 2 : ℝ) * phaseNormSq w) := hC w
        _ ≤ spDatumDerivC * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            apply Real.exp_le_exp.mpr
            linarith
    have hmem_a : a ∈ Metric.closedBall z r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    have hmem_b : b ∈ Metric.closedBall z r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hb
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (f := spDatum) (s := Metric.closedBall z r)
      (C := spDatumDerivC * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z))
      (fun w hw => (spDatum_contDiff_one.differentiable one_ne_zero) w) hfderiv
      hmem_b hmem_a
    have hmv' : ‖spDatum a - spDatum b‖ ≤
        (spDatumDerivC * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z)) * ‖a - b‖ := by
      simpa [norm_sub_rev] using hmv
    have hexp1 : (1 : ℝ) ≤ Real.exp (1 / 16) := Real.one_le_exp (by norm_num)
    have hexp2 : 0 ≤ Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := (Real.exp_pos _).le
    calc ‖spDatum a - spDatum b‖
        ≤ (spDatumDerivC * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z)) * ‖a - b‖ := hmv'
      _ ≤ (spDatumDerivC * Real.exp (1 / 16)) *
            Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ := by
          have hCnn : 0 ≤ spDatumDerivC := hC0
          have hcmp : spDatumDerivC ≤ spDatumDerivC * Real.exp (1 / 16) := by
            nlinarith [mul_le_mul_of_nonneg_left hexp1 hCnn]
          have hnn : 0 ≤ Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ :=
            mul_nonneg hexp2 (norm_nonneg _)
          nlinarith
  · -- `‖z‖ < 1`: use the global bound `‖D spDatum‖ ≤ spDatumDerivC`.
    have hzlt : ‖z‖ < 1 := lt_of_not_ge hz
    have hQle : phaseNormSq z ≤ 2 := by
      have := phaseNormSq_le_two_norm_sq z
      nlinarith [sq_nonneg ‖z‖, norm_nonneg z, hzlt]
    have hfderiv : ∀ w ∈ Metric.closedBall z r,
        ‖fderiv ℝ spDatum w‖ ≤ spDatumDerivC := by
      intro w hw
      have h := hC w
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * phaseNormSq w) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [phaseNormSq_nonneg w])
      calc ‖fderiv ℝ spDatum w‖
          ≤ spDatumDerivC * Real.exp (-(1 / 2 : ℝ) * phaseNormSq w) := h
        _ ≤ spDatumDerivC * 1 := mul_le_mul_of_nonneg_left hexp_le hC0
        _ = spDatumDerivC := mul_one _
    have hmem_a : a ∈ Metric.closedBall z r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha
    have hmem_b : b ∈ Metric.closedBall z r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hb
    have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
      (f := spDatum) (s := Metric.closedBall z r) (C := spDatumDerivC)
      (fun w hw => (spDatum_contDiff_one.differentiable one_ne_zero) w) hfderiv
      hmem_b hmem_a
    have hmv' : ‖spDatum a - spDatum b‖ ≤ spDatumDerivC * ‖a - b‖ := by
      simpa [norm_sub_rev] using hmv
    have hexp_ge : Real.exp (-(1 / 16 : ℝ)) ≤ Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hscale : (1 : ℝ) ≤ Real.exp (1 / 16) * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
      have h1 : Real.exp (1 / 16) * Real.exp (-(1 / 16 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      calc (1 : ℝ) = Real.exp (1 / 16) * Real.exp (-(1 / 16 : ℝ)) := h1.symm
        _ ≤ Real.exp (1 / 16) * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
            exact mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos _).le
    calc ‖spDatum a - spDatum b‖ ≤ spDatumDerivC * ‖a - b‖ := hmv'
      _ ≤ (spDatumDerivC * Real.exp (1 / 16)) *
            Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ := by
          have hcoef : spDatumDerivC ≤
              spDatumDerivC * Real.exp (1 / 16) * Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by
            calc spDatumDerivC = spDatumDerivC * 1 := (mul_one _).symm
              _ ≤ spDatumDerivC * (Real.exp (1 / 16) *
                    Real.exp (-(1 / 32 : ℝ) * phaseNormSq z)) :=
                  mul_le_mul_of_nonneg_left hscale hC0
              _ = spDatumDerivC * Real.exp (1 / 16) *
                    Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) := by ring
          calc spDatumDerivC * ‖a - b‖
              ≤ (spDatumDerivC * Real.exp (1 / 16) *
                    Real.exp (-(1 / 32 : ℝ) * phaseNormSq z)) * ‖a - b‖ := by gcongr
            _ = (spDatumDerivC * Real.exp (1 / 16)) *
                    Real.exp (-(1 / 32 : ℝ) * phaseNormSq z) * ‖a - b‖ := by ring

end RieszChaos.I1
