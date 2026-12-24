module

public import ChaosF.Section7.Proofs.TwoVisitOccupation
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open scoped ENNReal

/-- The same-side time kernel integrates in the difference variable over
the full real line. The remaining factor is the length of the step. -/
theorem visit_lintegral_inverse_cube_shift (L q : ℝ) (hL : 0 < L) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((L+|q-t|)^(-3:ℝ))) = ENNReal.ofReal (1/L^2) := by
  let F (t : ℝ) := ENNReal.ofReal ((L+|t|)^(-3:ℝ))
  have hp : MeasurePreserving (fun x : ℝ => q+x) volume volume :=
    measurePreserving_add_left volume q
  have hshift : (∫⁻ t : ℝ, ENNReal.ofReal ((L+|q-t|)^(-3:ℝ))) = ∫⁻ t : ℝ, F t := by
    rw [← hp.lintegral_comp_emb (MeasurableEquiv.addLeft q).measurableEmbedding
      (fun t => ENNReal.ofReal ((L+|q-t|)^(-3:ℝ)))]
    apply lintegral_congr
    intro t
    dsimp [F]
    rw [show q-(q+t) = -t by ring, abs_neg]
  rw [hshift, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
    ← Iio_union_Ici (a := (0:ℝ)),
    lintegral_union measurableSet_Ici (disjoint_left.mpr (fun x hx hy => (lt_of_lt_of_le hx hy).false))]
  have hplus : (∫⁻ t in Ici (0:ℝ), F t) = ENNReal.ofReal (1/(2*L^2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici, ← visit_lintegral_inverse_cube_halfline L hL]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    simp [F, abs_of_nonneg (le_of_lt ht)]
  have hminus : (∫⁻ t in Iio (0:ℝ), F t) = ENNReal.ofReal (1/(2*L^2)) := by
    have he : MeasurableEmbedding (fun t : ℝ => -t) := (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpres := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb he (Iio 0)
    rw [← hpres.lintegral_comp_emb he F]
    have hpre : (fun t : ℝ => -t) ⁻¹' Iio 0 = Ioi 0 := by ext t; simp
    rw [hpre, ← visit_lintegral_inverse_cube_halfline L hL]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
    simp [F, abs_of_nonneg (le_of_lt ht)]
  rw [hplus, hminus, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem visit_overlap_weighted (a b L K : ℝ) (_hab : a ≤ b) (hL : 0 < L) (hK : 0 ≤ K)
    (g : ℝ → ℝ → ℝ≥0∞)
    (hg : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, g t s ≤ ENNReal.ofReal (K*(L+|t-s|)^(-3:ℝ))) :
    (∫⁻ t in Icc a b, ∫⁻ s in Icc a b, g t s) ≤ ENNReal.ofReal ((b-a)*K/L^2) := by
  calc
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ s in Icc a b, ENNReal.ofReal (K*(L+|t-s|)^(-3:ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hg t ht s hs
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ s : ℝ, ENNReal.ofReal (K*(L+|t-s|)^(-3:ℝ)) :=
      lintegral_mono fun _ => lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        visit_lintegral_inverse_cube_shift L _ hL]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end ChaosF.S7
