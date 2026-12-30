module

public import RieszChaos.Proofs.TbGrid2

/-! # Initial grid count and bump mass are independent of the observation horizon -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory Metric
open scoped ENNReal

variable {f : ℝ → Phase → ℝ}

/-- Mass lower bound for the bumps centred in the fixed ball. -/
theorem infoGram_initial_bump_mass [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {μlow : ℝ} (hμ0 : 0 ≤ μlow)
    (hlow : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), μlow ≤ f 0 q)
    {m : ℕ} (hm : 1 ≤ m) {a : Phase} (ha : a ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 ≤
      ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (4 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set B : Set Phase := closedBall a ρ with hB
  have hBK : B ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := ha
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [hB, mem_closedBall] at hq
    have hm1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q a
    linarith [dist_eq_norm q a]
  -- pointwise lower bound by an indicator
  have hpt : ∀ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ≤ bumpAt m a z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have hzb : z ∈ closedBall a ρ := hz
      rw [mem_closedBall, dist_eq_norm] at hzb
      have hn : ‖(m : ℝ) • (z - a)‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have : (m : ℝ) * ‖z - a‖ ≤ (m : ℝ) * ρ := mul_le_mul_of_nonneg_left hzb hm0.le
        have e : (m : ℝ) * ρ = 1 / 4 := by rw [hρdef]; field_simp
        linarith
      unfold bumpAt
      have hb1 : baseBump ((m : ℝ) • (z - a)) = 1 := by
        show baseBumpData ((m : ℝ) • (z - a)) = 1
        exact baseBumpData.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hn)
      rw [hb1, mul_one]
    · rw [indicator_of_notMem hz]
      exact bumpAt_nonneg m a z
  have hint1 : ∫ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ∂(vlasovMeasure f 0) ≤
      ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) :=
    integral_mono ((integrable_const _).indicator measurableSet_closedBall) (bumpAt_integrable m a)
      hpt
  have hind : ∫ z, B.indicator (fun _ => (m : ℝ) ^ 3) z ∂(vlasovMeasure f 0) =
      (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := by
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real]
  -- the mass of the small ball
  have hmass : μlow * tbW ^ 2 * ρ ^ 6 ≤ (vlasovMeasure f 0 B).toReal := by
    have hlb := tb_mu_ge (m0 := μlow) (fun q hq => hlow q (hBK hq)) measurableSet_closedBall
      (subset_refl B)
    rw [tb_volume_phase_ball a hρ0] at hlb
    have hX : 0 ≤ ρ ^ 3 * tbW := mul_nonneg (pow_nonneg hρ0 3) tbW_pos.le
    have e : ENNReal.ofReal μlow * (ENNReal.ofReal (ρ ^ 3 * tbW) * ENNReal.ofReal (ρ ^ 3 * tbW))
        = ENNReal.ofReal (μlow * tbW ^ 2 * ρ ^ 6) := by
      rw [← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul hμ0]
      congr 1; ring
    rw [e] at hlb
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlb
  rw [hind] at hint1
  calc μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3
      ≤ (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := by
        have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
        have key : μlow * tbW ^ 2 / 4 ^ 6 * (1 / (m : ℝ)) ^ 3 = μlow * tbW ^ 2 * ρ ^ 6 * (m : ℝ) ^ 3 := by
          rw [hρdef]; field_simp <;> ring
        rw [key]
        exact mul_le_mul_of_nonneg_right hmass hm3
    _ = (vlasovMeasure f 0 B).toReal * (m : ℝ) ^ 3 := rfl
    _ ≤ ∫ z, bumpAt m a z ∂(vlasovMeasure f 0) := hint1

end RieszChaos
