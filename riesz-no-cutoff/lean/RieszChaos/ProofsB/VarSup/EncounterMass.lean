module

public import RieszChaos.ProofsB.VarSup.EncounterBump

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set
open scoped ENNReal

variable {f : ℝ → Phase → ℝ}

lemma varSup_bump_integrable (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ) (a : Phase) :
    Integrable (varSupBumpAt m a) μ := by
  refine Integrable.of_bound (varSup_bump_contDiff m a).continuous.aestronglyMeasurable
    ((m : ℝ)^3) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (varSup_bump_nonneg m a z)]
  exact varSup_bump_le m a z

private lemma mass_closedBall_subset {R₀ ρ : ℝ} {a : Phase}
    (ha : a ∈ closedBall (0 : Phase) (2 * R₀ + 4)) (hρ : ρ ≤ 1) :
    closedBall a ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
  intro q hq
  rw [mem_closedBall_zero_iff] at ha ⊢
  have hdist := mem_closedBall.mp hq
  have hn := norm_le_insert' q a
  linarith [dist_eq_norm q a]

set_option maxHeartbeats 150000 in
/-- Lower bound for the mass of a bump whose centre lies in the fixed ball. -/
lemma varSup_mass_ge [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (_hR₀ : 0 ≤ R₀) {μlow : ℝ} (hμ0 : 0 ≤ μlow)
    (hlow : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), μlow ≤ f 0 q)
    {m : ℕ} (hm : 1 ≤ m) {a : Phase} (ha : a ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    μlow * varSupW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 ≤
      ∫ z, varSupBumpAt m a z ∂(vlasovMeasure f 0) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  let ρ : ℝ := 1 / (4 * (m : ℝ))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one (show 0 < 4 * (m : ℝ) by positivity)).mpr (by linarith)
  let B := closedBall a ρ
  have hpt (z : Phase) : B.indicator (fun _ => (m : ℝ) ^ 3) z ≤ varSupBumpAt m a z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, varSup_bump_eq hm (mem_closedBall.mp hz)]
    · rw [indicator_of_notMem hz]
      exact varSup_bump_nonneg m a z
  have hint := integral_mono (μ := vlasovMeasure f 0)
    ((integrable_const _).indicator measurableSet_closedBall)
    (varSup_bump_integrable _ m a) hpt
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real] at hint
  have hmass : μlow * varSupW ^ 2 * ρ ^ 6 ≤ (vlasovMeasure f 0 B).toReal := by
    have hlb := varSup_mu_ge hlow measurableSet_closedBall (mass_closedBall_subset ha hρ1)
    rw [varSup_volume_phase_ball a hρ0, ← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg hρ0 3) varSupW_pos.le), ← ENNReal.ofReal_mul hμ0] at hlb
    rw [show μlow * (ρ ^ 3 * varSupW * (ρ ^ 3 * varSupW)) =
      μlow * varSupW ^ 2 * ρ ^ 6 by ring] at hlb
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlb
  calc
    μlow * varSupW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 =
        μlow * varSupW ^ 2 * ρ ^ 6 * (m : ℝ) ^ 3 := by
      dsimp [ρ]
      field_simp
    _ ≤ (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ ≤ _ := hint

set_option maxHeartbeats 150000 in
/-- Upper bound for the mass of a bump whose centre lies in the fixed ball. -/
lemma varSup_mass_le [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (_hR₀ : 0 ≤ R₀) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ F)
    {m : ℕ} (hm : 1 ≤ m) {a : Phase} (ha : a ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    (∫ z, varSupBumpAt m a z ∂(vlasovMeasure f 0)) ≤
      F * varSupW ^ 2 * (1 / (m : ℝ)) ^ 3 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  let ρ : ℝ := 1 / (m : ℝ)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one hm0).mpr hm1
  let B := closedBall a ρ
  have hpt (z : Phase) : varSupBumpAt m a z ≤ B.indicator (fun _ => (m : ℝ)^3) z := by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      exact varSup_bump_le m a z
    · have hz0 : varSupBumpAt m a z = 0 := by
        by_contra hn
        exact hz (mem_closedBall.mpr
          ((varSup_bump_dist hm hn).le.trans (by
            dsimp [ρ]
            exact div_le_div_of_nonneg_left zero_le_one hm0 (by linarith))))
      rw [indicator_of_notMem hz, hz0]
  have hint := integral_mono (μ := vlasovMeasure f 0)
    (varSup_bump_integrable _ m a)
    ((integrable_const _).indicator measurableSet_closedBall) hpt
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real] at hint
  have hmass : (vlasovMeasure f 0 B).toReal ≤ F * (ρ ^ 3 * varSupW) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hF0 (sq_nonneg _))
      (varSup_cube_mass_le hF0 hF a hρ0 (mass_closedBall_subset ha hρ1))
  calc
    (∫ z, varSupBumpAt m a z ∂(vlasovMeasure f 0)) ≤
        (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := hint
    _ ≤ F * (ρ ^ 3 * varSupW) ^ 2 * (m : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = F * varSupW ^ 2 * (1 / (m : ℝ)) ^ 3 := by
      dsimp [ρ]
      field_simp

end RieszChaos.ProofsB
