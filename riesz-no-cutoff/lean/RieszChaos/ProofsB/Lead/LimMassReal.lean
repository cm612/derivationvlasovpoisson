module
public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.Soft.Coefficient

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

lemma lim_tlog_bound {T0 t : ℝ} (ht : 0 < t) (htT : t ≤ T0) :
    t * (1 + |Real.log t|) ≤ T0 + 1 + T0 ^ 2 := by
  rcases le_total t 1 with h1 | h1
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le h1
    rw [abs_of_nonpos hlog]
    have hinv : Real.log (1 / t) ≤ 1 / t - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv] at hinv
    have h2 : t * (-Real.log t) ≤ t * (t⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    have h3 : t * (t⁻¹ - 1) = 1 - t := by
      field_simp
    nlinarith
  · have hlog : 0 ≤ Real.log t := Real.log_nonneg h1
    rw [abs_of_nonneg hlog]
    have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have h2 : t * Real.log t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hle ht.le
    nlinarith

lemma lim_small_right {g : ℝ → ℝ} {T0 : ℝ} (hT0 : 0 < T0)
    (hg : ContinuousOn g (Icc 0 T0)) {η : ℝ} (hη : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T0 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ τ → |g r - g 0| ≤ η := by
  have h0mem : (0:ℝ) ∈ Icc 0 T0 := ⟨le_rfl, hT0.le⟩
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.mp (hg 0 h0mem) η hη
  refine ⟨min (δ / 2) T0, lt_min (half_pos hδ) hT0, min_le_right _ _, fun r hr0 hrτ => ?_⟩
  have hrT : r ∈ Icc 0 T0 := ⟨hr0, hrτ.trans (min_le_right _ _)⟩
  have hdist : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    have := hrτ.trans (min_le_left (δ / 2) T0)
    linarith
  have := hδg hrT hdist
  rw [Real.dist_eq] at this
  exact this.le

lemma lim_landau_bridge (f : ℝ → Phase → ℝ) (s : ℝ) :
    landauCoefficient f s = ProofsB.landauCoefficientAux f s := by
  simp [landauCoefficient, ProofsB.landauCoefficientAux, landauIntegrand,
    ProofsB.landauIntegrandAux, softPerpProjection, ProofsB.softPerpProjectionAux]

end RieszChaos.ProofsB
