module

public import RieszChaos.Proofs.KernelAdjoint

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A measurable kernel with a common finite bound for every row and column. -/
structure VarSupUniform (μ : Measure Phase) (K : Phase → Phase → ℝ) (R : ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry K)
  fin : R < ⊤
  row : ∀ x, (∫⁻ y, ‖K x y‖ₑ ∂μ) ≤ R
  col : ∀ y, (∫⁻ x, ‖K x y‖ₑ ∂μ) ≤ R

namespace VarSupUniform

variable {μ : Measure Phase} {K L : Phase → Phase → ℝ} {R S : ℝ≥0∞}

/-- Uniform row and column estimates give the Schur kernel hypotheses. -/
theorem schur (h : VarSupUniform μ K R) : IsSchurKernel μ K := by
  refine ⟨h.meas, ⟨R.toNNReal, ?_⟩, ⟨R.toNNReal, ?_⟩⟩
  · rw [ENNReal.coe_toNNReal h.fin.ne]
    exact ae_of_all _ h.row
  · rw [ENNReal.coe_toNNReal h.fin.ne]
    exact ae_of_all _ h.col

theorem flip (h : VarSupUniform μ K R) : VarSupUniform μ (fun x y => K y x) R :=
  ⟨h.meas.comp measurable_swap, h.fin, h.col, h.row⟩

private theorem add_row (h : VarSupUniform μ K R) (g : VarSupUniform μ L S) (x : Phase) :
    (∫⁻ y, ‖K x y + L x y‖ₑ ∂μ) ≤ R + S := by
  calc
    (∫⁻ y, ‖K x y + L x y‖ₑ ∂μ) ≤ ∫⁻ y, ‖K x y‖ₑ + ‖L x y‖ₑ ∂μ :=
      lintegral_mono fun y => eNorm_add_le _ _
    _ = (∫⁻ y, ‖K x y‖ₑ ∂μ) + ∫⁻ y, ‖L x y‖ₑ ∂μ :=
      lintegral_add_left h.meas.of_uncurry_left.eNorm _
    _ ≤ R + S := add_le_add (h.row x) (g.row x)

theorem add (h : VarSupUniform μ K R) (g : VarSupUniform μ L S) :
    VarSupUniform μ (fun x y => K x y + L x y) (R + S) :=
  ⟨h.meas.add g.meas, ENNReal.add_lt_top.mpr ⟨h.fin, g.fin⟩,
    add_row h g, add_row h.flip g.flip⟩

private theorem comp_row [IsProbabilityMeasure μ]
    (h : VarSupUniform μ K R) (g : VarSupUniform μ L S) (x : Phase) :
    (∫⁻ z, ‖∫ y, K x y * L y z ∂μ‖ₑ ∂μ) ≤ R * S := by
  have hm : Measurable (fun p : Phase × Phase => ‖K x p.2‖ₑ * ‖L p.2 p.1‖ₑ) :=
    (h.meas.of_uncurry_left.eNorm.comp measurable_snd).mul
      (g.meas.eNorm.comp measurable_swap)
  calc
    (∫⁻ z, ‖∫ y, K x y * L y z ∂μ‖ₑ ∂μ) ≤
        ∫⁻ z, ∫⁻ y, ‖K x y‖ₑ * ‖L y z‖ₑ ∂μ ∂μ := by
      refine lintegral_mono fun z => ?_
      simpa only [eNorm_mul] using
        (eNorm_integral_le_lintegral_eNorm (μ := μ) (fun y => K x y * L y z))
    _ = ∫⁻ y, ∫⁻ z, ‖K x y‖ₑ * ‖L y z‖ₑ ∂μ ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, ‖K x y‖ₑ * S ∂μ := by
      refine lintegral_mono fun y => ?_
      rw [lintegral_const_mul _ g.meas.of_uncurry_left.eNorm]
      exact mul_le_mul' le_rfl (g.row y)
    _ = (∫⁻ y, ‖K x y‖ₑ ∂μ) * S := lintegral_mul_const _ h.meas.of_uncurry_left.eNorm
    _ ≤ R * S := mul_le_mul' (h.row x) le_rfl

/-- Kernel composition multiplies the uniform Schur bounds. -/
theorem comp [IsProbabilityMeasure μ] (h : VarSupUniform μ K R) (g : VarSupUniform μ L S) :
    VarSupUniform μ (fun x z => ∫ y, K x y * L y z ∂μ) (R * S) := by
  have hm : Measurable (fun p : (Phase × Phase) × Phase => K p.1.1 p.2 * L p.2 p.1.2) :=
    (h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.meas.comp (measurable_snd.prodMk measurable_fst.snd))
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    ENNReal.mul_lt_top h.fin g.fin, comp_row h g, fun z => ?_⟩
  simpa only [mul_comm] using comp_row g.flip h.flip z

end VarSupUniform

end RieszChaos.ProofsB
