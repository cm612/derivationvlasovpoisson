module

public import RieszChaos.ProofsB.VarSup.EncounterMass
public import RieszChaos.ProofsB.VarSup.EncounterIndex

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Metric Set
open scoped ENNReal

set_option maxHeartbeats 150000 in
/-- The squared bump masses have uniform lower and upper bounds on the lattice. -/
theorem varSup_grid_square {f : ℝ → Phase → ℝ} [IsFiniteMeasure (vlasovMeasure f 0)]
    {m : ℕ} (hm : 1 ≤ m) {c F : ℝ} (hc : 0 < c) (hF : 0 < F)
    (hlow : ∀ z ∈ closedBall (0 : Phase) (2*10+5), c ≤ f 0 z) (hu : ∀ z, f 0 z ≤ F)
    (i : Fin (varSupDim m)) :
    c * varSupW^2 / 4096 ≤ (∫ z, (varSupBumpAt m (varSupSite m i) z)^2 ∂(vlasovMeasure f 0)) ∧
      (∫ z, (varSupBumpAt m (varSupSite m i) z)^2 ∂(vlasovMeasure f 0)) ≤ F * varSupW^2 := by
  let a := varSupSite m i
  let μ := vlasovMeasure f 0
  let B := varSupBumpAt m a
  let ρ := 1 / (4 * (m : ℝ))
  have ha : a ∈ closedBall (0 : Phase) (2*10+4) :=
    (varSup_sites_spec hm).1 a (varSup_site_mem m i)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := (div_le_one (show 0 < 4 * (m : ℝ) by positivity)).mpr (by linarith)
  have hB := varSup_bump_integrable μ m a
  have hBsq : Integrable (fun z => B z ^ 2) μ := by
    simp only [pow_two]
    refine hB.mul_bdd hB.aestronglyMeasurable (c := (m : ℝ)^3)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (varSup_bump_nonneg m a z)]
    exact varSup_bump_le m a z
  constructor
  · have hsub : closedBall a ρ ⊆ closedBall (0 : Phase) (2*10+5) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at ha ⊢
      have hdist := mem_closedBall.mp hz
      have hn := norm_le_insert' z a
      linarith [dist_eq_norm z a]
    have hball : c * (ρ ^ 3 * varSupW)^2 ≤ (μ (closedBall a ρ)).toReal := by
      have hmass := varSup_mu_ge hlow measurableSet_closedBall hsub
      rw [varSup_volume_phase_ball a hρ0, ← ENNReal.ofReal_mul
        (mul_nonneg (pow_nonneg hρ0 3) varSupW_pos.le), ← ENNReal.ofReal_mul hc.le,
        ← pow_two] at hmass
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmass
    have hpt (z : Phase) : (closedBall a ρ).indicator (fun _ => (m : ℝ)^6) z ≤ B z ^ 2 := by
      by_cases hz : z ∈ closedBall a ρ
      · rw [indicator_of_mem hz]
        change (m : ℝ)^6 ≤ varSupBumpAt m a z ^ 2
        rw [varSup_bump_eq hm (mem_closedBall.mp hz)]
        exact le_of_eq (by ring)
      · rw [indicator_of_notMem hz]
        exact sq_nonneg _
    have hmono := integral_mono (μ := μ)
      ((integrable_const _).indicator measurableSet_closedBall) hBsq hpt
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real] at hmono
    calc
      c * varSupW^2 / 4096 = c * (ρ ^ 3 * varSupW)^2 * (m : ℝ)^6 := by
        dsimp [ρ]
        field_simp
        norm_num
      _ ≤ (μ (closedBall a ρ)).toReal * (m : ℝ)^6 :=
        mul_le_mul_of_nonneg_right hball (by positivity)
      _ ≤ _ := hmono
  · have hpt (z : Phase) : B z ^ 2 ≤ (m : ℝ)^3 * B z := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (varSup_bump_le m a z) (varSup_bump_nonneg m a z)
    have hmono := integral_mono hBsq (hB.const_mul ((m : ℝ)^3)) hpt
    rw [integral_const_mul] at hmono
    have hmass := varSup_mass_le (show (0 : ℝ) ≤ 10 by norm_num) hF.le (fun z _ => hu z) hm ha
    calc
      (∫ z, B z ^ 2 ∂μ) ≤ (m : ℝ)^3 * ∫ z, B z ∂μ := hmono
      _ ≤ (m : ℝ)^3 * (F * varSupW^2 * (1 / (m : ℝ))^3) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = F * varSupW^2 := by field_simp

end RieszChaos.ProofsB
