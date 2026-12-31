module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Force

/-! # zsp_4, step 3b: uniform bound of the regularised Riesz field in terms of the density

If the spatial density `ρ(y) = ∫ f t (y,v) dv` satisfies `∫⁻ f t (y,·) ≤ Cρ A(y)`, with
`A(y) = (1+|y|)^{-4}`, then `‖E^R_t(x)‖ ≤ Cρ C_row` uniformly in `R > 0` and `x`. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsp4_field_enorm {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {f : ℝ → Phase → ℝ} {t : ℝ} {Cρ : ℝ≥0∞} (hCρ : Cρ < ⊤) (hf0 : ∀ z, 0 ≤ f t z)
    (hρ : ∀ y : Pos, ∫⁻ v, ENNReal.ofReal (f t (y, v)) ∂(volume : Measure Pos) ≤
      Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) :
    ∃ CE : ℝ≥0∞, CE < ⊤ ∧ ∀ R : ℝ, 0 < R → ∀ x : Pos,
      ‖regularisedRieszField α χ R f t x‖ₑ ≤ CE := by
  obtain ⟨C, hC, hrow⟩ := zsp4_riesz_row hα
  refine ⟨Cρ * C, ENNReal.mul_lt_top hCρ hC, fun R hR x => ?_⟩
  -- density in enorm form
  have hdens : ∀ y : Pos, ‖spatialDensity f t y‖ₑ ≤ Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := by
    intro y
    refine le_trans (eNorm_integral_le_lintegral_eNorm _) (le_trans (le_of_eq ?_) (hρ y))
    refine lintegral_congr fun v => ?_
    rw [Real.eNorm_eq_ofReal (hf0 _)]
  -- kernel in enorm form
  have hker : ∀ y : Pos, ‖regularisedKernel α χ R (x - y)‖ₑ ≤
      ENNReal.ofReal ‖rieszKernel α (x - y)‖ := by
    intro y
    rw [← ofReal_norm (regularisedKernel α χ R (x - y))]
    exact ENNReal.ofReal_le_ofReal (zsp4_regKernel_le_riesz hχ hR (x - y))
  calc ‖regularisedRieszField α χ R f t x‖ₑ
      = ‖∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (x - y)‖ₑ := rfl
    _ ≤ ∫⁻ y : Pos, ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y : Pos, ‖spatialDensity f t y‖ₑ * ‖regularisedKernel α χ R (x - y)‖ₑ :=
        lintegral_congr fun y => eNorm_smul _ _
    _ ≤ ∫⁻ y : Pos, (Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ‖rieszKernel α (x - y)‖ :=
        lintegral_mono fun y => mul_le_mul (hdens y) (hker y) zero_le zero_le
    _ = Cρ * ∫⁻ y : Pos, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := by
        rw [← lintegral_const_mul' _ _ hCρ.ne]
        exact lintegral_congr fun y => by ring
    _ ≤ Cρ * C := mul_le_mul_of_nonneg_left (hrow x) zero_le

end RieszChaos.ProofsB
