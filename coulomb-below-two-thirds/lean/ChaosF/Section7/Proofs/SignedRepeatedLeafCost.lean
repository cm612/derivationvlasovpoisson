module

public import ChaosF.Section7.Proofs.SignedMixedOccupation

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- Charge a repeated source to a fast visit edge. The edge is paid by
forward dwell (a factor speed over radius), while the force is paid by
a near occupation. This leaves the squared radius of the visit. -/
theorem signed_repeated_visit_leaf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → ℝ≥0∞) (G J : Ω → ℝ≥0∞) (q U C y R : ℝ)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (hC : 0 ≤ C) (hy : 0 < y) (hR : 0 < R)
    (hAB : ∫⁻ z, A z*B z ∂μ ≤ ENNReal.ofReal (C*(min y R)^3*(max y R)^2))
    (hG : ∀ z, G z ≤ ENNReal.ofReal (q/y^2)*A z)
    (hJ : ∀ z, J z ≤ ENNReal.ofReal (U/R)*B z)
    (hm : Measurable (fun z => A z*B z)) :
    ∫⁻ z, G z*J z ∂μ ≤ ENNReal.ofReal (q*U*C*R^2) := by
  have hq' : 0 ≤ q/y^2 := by positivity
  have hU' : 0 ≤ U/R := by positivity
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal (q/y^2)*ENNReal.ofReal (U/R))*(A z*B z) ∂μ := by
      apply lintegral_mono
      intro z
      exact (mul_le_mul_of_nonneg' (hG z) (hJ z) bot_le bot_le).trans_eq (by ac_rfl)
    _ = ENNReal.ofReal (q/y^2*(U/R)) * ∫⁻ z, A z*B z ∂μ := by
      rw [←ENNReal.ofReal_mul hq',lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (q/y^2*(U/R)) * ENNReal.ofReal (C*(min y R)^3*(max y R)^2) :=
      mul_le_mul_of_nonneg_left hAB bot_le
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (mul_nonneg hq' hU')]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (signed_mixed_shell_cost y R hy hR).2 (by positivity))
      field_simp [hy.ne',hR.ne']
      <;> ring

/-- Charge a repeated source to a suffix inverse-cube edge. Unlike the
visit edge, this pair does not pay a remaining power of the suffix
radius after summing one shell. -/
theorem signed_repeated_suffix_leaf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → ℝ≥0∞) (G H : Ω → ℝ≥0∞) (q b C y R : ℝ)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hC : 0 ≤ C) (hy : 0 < y) (hR : 0 < R)
    (hAB : ∫⁻ z, A z*B z ∂μ ≤ ENNReal.ofReal (C*(min y R)^3*(max y R)^2))
    (hG : ∀ z, G z ≤ ENNReal.ofReal (q/y^2)*A z)
    (hH : ∀ z, H z ≤ ENNReal.ofReal (b/R^3)*B z)
    (hm : Measurable (fun z => A z*B z)) :
    ∫⁻ z, G z*H z ∂μ ≤ ENNReal.ofReal (q*b*C) := by
  have hq' : 0 ≤ q/y^2 := by positivity
  have hb' : 0 ≤ b/R^3 := by positivity
  calc
    _ ≤ ∫⁻ z, (ENNReal.ofReal (q/y^2)*ENNReal.ofReal (b/R^3))*(A z*B z) ∂μ := by
      apply lintegral_mono
      intro z
      exact (mul_le_mul_of_nonneg' (hG z) (hH z) bot_le bot_le).trans_eq (by ac_rfl)
    _ = ENNReal.ofReal (q/y^2*(b/R^3)) * ∫⁻ z, A z*B z ∂μ := by
      rw [←ENNReal.ofReal_mul hq',lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (q/y^2*(b/R^3)) * ENNReal.ofReal (C*(min y R)^3*(max y R)^2) :=
      mul_le_mul_of_nonneg_left hAB bot_le
    _ ≤ _ := by
      rw [←ENNReal.ofReal_mul (mul_nonneg hq' hb')]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = (q*b*C)*((min y R)^3*(max y R)^2/(y^2*R^3)) := by
          field_simp [hy.ne',hR.ne']
          <;> ring
        _ ≤ (q*b*C)*1 := mul_le_mul_of_nonneg_left (signed_mixed_shell_cost y R hy hR).1 (by positivity)
        _ = _ := by ring

end ChaosF.S7
