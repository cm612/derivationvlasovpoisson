module

public import RieszChaos.ProofsB.Cut.DefectResidual

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The ordinary first rows of the two velocity derivatives of (A)
control the extra pair weight in the mixture field-defect estimate. -/
theorem cut_defect_shift_weight_rows {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (A : Phase → Phase → Pos) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let A₁ (z u : Phase) := fderiv ℝ (fun v : Pos => A (z.1,v) u) z.2
    let A₂ (z u : Phase) := fderiv ℝ (fun v : Pos => A z (u.1,v)) u.2
    Measurable (Function.uncurry A₁) →
    (∀ z, (∫⁻ u, ENNReal.ofReal ‖A₁ z u‖ ∂μ) ≤ ENNReal.ofReal R₁) →
    (∀ z, (∫⁻ u, ENNReal.ofReal ‖A₂ z u‖ ∂μ) ≤ ENNReal.ofReal R₂) →
    (∫⁻ z, ∫⁻ u, ENNReal.ofReal (cut_defect_shift_weight N A z u) ∂μ ∂μ) ≤
      ENNReal.ofReal ((N:ℝ)⁻¹*(R₁+R₂)) := by
  intro A₁ A₂ hA₁ h₁ h₂
  let a := (N:ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hrow (z) : (∫⁻ u, ENNReal.ofReal (cut_defect_shift_weight N A z u) ∂μ) ≤
      ENNReal.ofReal (a*(R₁+R₂)) := by
    have h₁m : Measurable (fun u => ENNReal.ofReal ‖A₁ z u‖) :=
      (hA₁.comp (measurable_const.prodMk measurable_id : Measurable (fun u => (z,u)))).norm.ennreal_ofReal
    simp_rw [show ∀ u, cut_defect_shift_weight N A z u = a*(‖A₁ z u‖+‖A₂ z u‖) from fun _ => rfl,
      ENNReal.ofReal_mul ha,ENNReal.ofReal_add (norm_nonneg (A₁ z _)) (norm_nonneg (A₂ z _))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left h₁m]
    calc
      _ ≤ ENNReal.ofReal a * (ENNReal.ofReal R₁ + ENNReal.ofReal R₂) :=
        mul_le_mul' le_rfl (add_le_add (h₁ z) (h₂ z))
      _ = _ := by rw [← ENNReal.ofReal_add hR₁ hR₂,← ENNReal.ofReal_mul ha]
  exact (lintegral_mono hrow).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

end RieszChaos.ProofsB
