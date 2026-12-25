module

public import ChaosF.Section7.Proofs.TwoVisitOverlapKernel

/-! # Inverse-cube time weights on an interval -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S7
open scoped ENNReal

theorem arr_repeat_interval (L K a b t : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (_ht : t ∈ Icc a b) (f : ℝ → ℝ≥0∞)
    (h : ∀ u ∈ Icc a b, f u ≤ ENNReal.ofReal (K * (L + |u-t|)^(-3:ℝ))) :
    (∫⁻ u in Icc a b, f u) ≤ ENNReal.ofReal (K / L^2) := by
  calc
    _ ≤ ∫⁻ u in Icc a b, ENNReal.ofReal (K * (L + |t-u|)^(-3:ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      simpa only [abs_sub_comm u t] using h u hu
    _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (K * (L + |t-u|)^(-3:ℝ)) := by
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hK]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        visit_lintegral_inverse_cube_shift L t hL, ← ENNReal.ofReal_mul hK]
      congr 1
      ring

end ChaosF.Proofs
