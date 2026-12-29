module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import RieszChaos.Proofs.PulledBackContinuity2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Proofs
open scoped ENNReal

private noncomputable def spatialWeight (H : ℝ) (v : Pos) : ℝ :=
  max H 0 * 2^8 * (1 + ‖v‖) ^ (-(4 : ℝ))

private lemma spatialWeight_nonneg (H : ℝ) (v : Pos) : 0 ≤ spatialWeight H v := by
  exact mul_nonneg (mul_nonneg (le_max_right H 0) (by norm_num))
    (Real.rpow_nonneg (by positivity) _)

private lemma spatialWeight_measurable (H : ℝ) : Measurable (spatialWeight H) := by
  unfold spatialWeight
  exact measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)

private lemma spatialWeight_integrable (H : ℝ) :
    Integrable (spatialWeight H) (volume : Measure Pos) :=
  pr_ipow4_integrable.const_mul (max H 0 * 2^8)

private lemma local_le_spatialWeight {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (w : Phase) : ‖f t w‖ ≤ spatialWeight H w.2 := by
  have hBracket := japaneseBracket_pos w
  have hdecay : ‖f t w‖ ≤ max H 0 * japaneseBracket w ^ (-(8 : ℝ)) := by
    rw [Real.rpow_neg hBracket.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hBracket _)).mpr (by
      rw [mul_comm]
      exact (hbase.decay t ht w).trans (le_max_left H 0))
  have hA : (1 + ‖w.1‖) ^ (-(4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg w.1]) (by norm_num)
  have hV : 0 ≤ (1 + ‖w.2‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
  calc
    ‖f t w‖ ≤ max H 0 * japaneseBracket w ^ (-(8 : ℝ)) := hdecay
    _ ≤ max H 0 * (2 ^ 8 * ((1 + ‖w.1‖) ^ (-(4 : ℝ)) * (1 + ‖w.2‖) ^ (-(4 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (pr_jb_pow_bound w) (le_max_right H 0)
    _ ≤ spatialWeight H w.2 := by
      unfold spatialWeight
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right hA hV) (by positivity)

set_option maxHeartbeats 150000 in
/-- Local phase-space decay bounds the spatial marginal against any
nonnegative measurable test. -/
theorem varSup_phase_spatial {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f)
    (hmeas : ∀ t ∈ profileTimeInterval T, Measurable (f t)) :
    ∃ c : ENNReal, c < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ G : Pos → ENNReal, Measurable G →
      ∫⁻ w, G w.1 ∂(vlasovMeasure f t) ≤ c * ∫⁻ y, G y ∂(volume : Measure Pos) := by
  let A (v : Pos) := ENNReal.ofReal (spatialWeight H v)
  refine ⟨∫⁻ v, A v ∂(volume : Measure Pos),
    pr_weight_lintegral_lt_top (spatialWeight_integrable H) (spatialWeight_nonneg H), ?_⟩
  intro t ht G hG
  have hGm : Measurable (fun w : Phase => G w.1) := hG.comp measurable_fst
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ (hmeas t ht).ennreal_ofReal hGm]
  calc
    (∫⁻ w, ENNReal.ofReal (f t w) * G w.1 ∂(volume : Measure Phase)) ≤
        ∫⁻ w, G w.1 * A w.2 ∂(volume : Measure Phase) := by
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (f t w) * G w.1 ≤ G w.1 * A w.2
      rw [mul_comm (ENNReal.ofReal (f t w))]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans
          (local_le_spatialWeight hbase ht w))) zero_le
    _ = _ := by
      rw [Measure.volume_eq_prod, lintegral_prod_mul (f := G) (g := A) hG.aemeasurable
        (spatialWeight_measurable H).ennreal_ofReal.aemeasurable, mul_comm]

/-- At every time in the profile interval, the density at a fixed position is
integrable over velocity space. -/
theorem varSup_spatialDensity_integrable {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f)
    (hmeas : ∀ t ∈ profileTimeInterval T, Measurable (f t))
    (t : ℝ) (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) := by
  refine (spatialWeight_integrable H).mono'
    ((hmeas t ht).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun v => local_le_spatialWeight hbase ht (x, v)

/-- Local decay supplies a spatial density bound uniform in position and time. -/
theorem varSup_spatialDensity_bound {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f)
    (hmeas : ∀ t ∈ profileTimeInterval T, Measurable (f t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x, spatialDensity f t x ≤ C := by
  refine ⟨∫ v : Pos, spatialWeight H v, integral_nonneg (spatialWeight_nonneg H), ?_⟩
  intro t ht x
  exact integral_mono (varSup_spatialDensity_integrable hbase hmeas t ht x)
    (spatialWeight_integrable H) fun v =>
      (Real.le_norm_self _).trans (local_le_spatialWeight hbase ht (x, v))

end RieszChaos.ProofsB
