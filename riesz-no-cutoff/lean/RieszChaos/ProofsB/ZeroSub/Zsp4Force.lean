module

public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring

/-! # zsp_4, step 2: row bounds of the regularised Riesz kernel

Uniform in `R ∈ (0,1]` and `x`: `∫ |K^R(x-y)| A(y) dy ≤ C` with `A(y) = (1+|y|)^{-4}`, and
`∫ |K^R(x-y)|² A(y) dy ≤ R^{-2} C`. These do not depend on any profile. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- The regularised kernel is dominated by the Riesz kernel. -/
theorem zsp4_regKernel_le_riesz {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (y : Pos) : ‖regularisedKernel α χ R y‖ ≤ ‖rieszKernel α y‖ := by
  have harg : 0 ≤ ‖y‖ / R := by positivity
  rw [regularisedKernel_of_pos hR, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hχ.le_one harg))]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ.nonneg harg))

/-- Riesz row bound: `∫⁻ |K(x-y)| A(y) dy` is bounded uniformly in `x`. -/
theorem zsp4_riesz_row {α : ℝ} (hα : IsRieszExponent α) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : Pos,
      ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) ≤ C := by
  refine ⟨ENNReal.ofReal 1 * ((∫⁻ y, ENNReal.ofReal (pr_q α y) ∂(volume : Measure Pos)) +
      ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)), ?_, fun x => ?_⟩
  · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact pr_weight_lintegral_lt_top (pr_q_integrable hα) (pr_q_nonneg α)
    · exact pr_weight_lintegral_lt_top pr_ipow4_integrable
        (fun y => Real.rpow_nonneg (by positivity) _)
  · calc ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
        ≤ ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
            ENNReal.ofReal (1 * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
          lintegral_mono fun y => by rw [one_mul]
      _ ≤ _ := pr_row_yintegral hα zero_le_one x

/-- Regularised row bound, uniform in `R ∈ (0,1]`. -/
theorem zsp4_force_row {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℝ, 0 < R → ∀ x : Pos,
      ∫⁻ y, ENNReal.ofReal ‖regularisedKernel α χ R (x - y)‖ *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) ≤ C := by
  obtain ⟨C, hC, hrow⟩ := zsp4_riesz_row hα
  refine ⟨C, hC, fun R hR x => ?_⟩
  refine le_trans (lintegral_mono fun y => ?_) (hrow x)
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (zsp4_regKernel_le_riesz hχ hR (x - y))) zero_le

/-- Second-moment row bound: `∫⁻ |K^R(x-y)|² A(y) dy ≤ R^{-2} C`, uniformly in `x`. -/
theorem zsp4_force_sq {α : ℝ} (hα : IsRieszExponent α) (h2 : α ≤ 2) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ x : Pos,
      ∫⁻ y, ENNReal.ofReal (‖regularisedKernel α χ R (x - y)‖ ^ 2) *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos)
        ≤ ENNReal.ofReal (R ^ (-(2 : ℝ))) * C := by
  obtain ⟨C, hC, hrow⟩ := zsp4_riesz_row hα
  refine ⟨C, hC, fun R hR hR1 x => ?_⟩
  have hpt : ∀ y : Pos, ENNReal.ofReal (‖regularisedKernel α χ R (x - y)‖ ^ 2) *
      ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) ≤
      ENNReal.ofReal (R ^ (-(2 : ℝ))) * (ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
        ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := by
    intro y
    have hbk : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hb : ‖regularisedKernel α χ R (x - y)‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR (x - y)
    have hRα : R ^ (-α) ≤ R ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
    have hn0 : 0 ≤ ‖regularisedKernel α χ R (x - y)‖ := norm_nonneg _
    have hsq : ‖regularisedKernel α χ R (x - y)‖ ^ 2 ≤
        R ^ (-(2 : ℝ)) * ‖rieszKernel α (x - y)‖ := by
      calc ‖regularisedKernel α χ R (x - y)‖ ^ 2
          = ‖regularisedKernel α χ R (x - y)‖ * ‖regularisedKernel α χ R (x - y)‖ := by ring
        _ ≤ R ^ (-α) * ‖regularisedKernel α χ R (x - y)‖ :=
            mul_le_mul_of_nonneg_right hb hn0
        _ ≤ R ^ (-α) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_left (zsp4_regKernel_le_riesz hχ hR (x - y))
              (Real.rpow_nonneg hR.le _)
        _ ≤ R ^ (-(2 : ℝ)) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right hRα (norm_nonneg _)
    calc ENNReal.ofReal (‖regularisedKernel α χ R (x - y)‖ ^ 2) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
        = ENNReal.ofReal (‖regularisedKernel α χ R (x - y)‖ ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
          (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (R ^ (-(2 : ℝ)) * (‖rieszKernel α (x - y)‖ *
            (1 + ‖y‖) ^ (-(4 : ℝ)))) :=
          ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_right hsq hbk
            linarith [this])
      _ = ENNReal.ofReal (R ^ (-(2 : ℝ))) * (ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
            ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
            ENNReal.ofReal_mul (norm_nonneg _)]
  calc ∫⁻ y, ENNReal.ofReal (‖regularisedKernel α χ R (x - y)‖ ^ 2) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
      ≤ ∫⁻ y, ENNReal.ofReal (R ^ (-(2 : ℝ))) * (ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := lintegral_mono hpt
    _ = ENNReal.ofReal (R ^ (-(2 : ℝ))) * ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (R ^ (-(2 : ℝ))) * C := mul_le_mul_of_nonneg_left (hrow x) zero_le

end RieszChaos.ProofsB
