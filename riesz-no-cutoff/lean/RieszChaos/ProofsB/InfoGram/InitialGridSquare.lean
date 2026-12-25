module

public import RieszChaos.Proofs.TbGram

/-! # Initial lattice bump denominators use only density bounds -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped ENNReal

variable {f : ℝ → Phase → ℝ}

/-- Upper bound for the second moment `d_c = ∫ bumpAt² dμ`. -/
theorem infoGram_initial_bump_sq_upper [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {hi : ℝ} (hhi : 0 ≤ hi)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), f 0 q ≤ hi)
    {m : ℕ} (hm : 1 ≤ m) {c : Phase} (hc : c ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) ≤ hi * tbW ^ 2 / 64 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (2 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsub : closedBall c ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := hc
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q c
    linarith [dist_eq_norm q c]
  have hcube := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hhi (sq_nonneg _)) (tb_cube_mass_le hhi hdens c hρ0 hsub)
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have hint : ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) ≤
      (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := by
    refine tb_int_le_indicator measurableSet_closedBall (tb_bump_sq_integrable _ m c) ?_
    intro z
    by_cases hz : z ∈ closedBall c ρ
    · rw [indicator_of_mem hz]
      have h0 := bumpAt_nonneg m c z
      have h1 := bumpAt_le m c z
      have : bumpAt m c z ^ 2 ≤ ((m : ℝ) ^ 3) ^ 2 := by nlinarith
      nlinarith
    · rw [indicator_of_notMem hz]
      have : z ∉ ball c ρ := fun h' => hz (ball_subset_closedBall h')
      rw [tb_bump_zero_off (by omega) this]; simp
  calc ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0)
      ≤ (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := hint
    _ ≤ (hi * (ρ ^ 3 * tbW) ^ 2) * (m : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hcube hm6
    _ = hi * tbW ^ 2 / 64 := by rw [hρdef]; field_simp; ring

/-- Lower bound for the second moment `d_c = ∫ bumpAt² dμ`. -/
theorem infoGram_initial_bump_sq_lower [IsFiniteMeasure (vlasovMeasure f 0)]
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {lo : ℝ} (hlo : 0 < lo)
    (hdens : ∀ q ∈ closedBall (0 : Phase) (2 * R₀ + 5), lo ≤ f 0 q)
    {m : ℕ} (hm : 1 ≤ m) {c : Phase} (hc : c ∈ closedBall (0 : Phase) (2 * R₀ + 4)) :
    lo * tbW ^ 2 / 4096 ≤ ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := 1 / (4 * (m : ℝ)) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hsub : closedBall c ρ ⊆ closedBall (0 : Phase) (2 * R₀ + 5) := by
    intro q hq
    have h1 := hc
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [mem_closedBall] at hq
    have hρ1 : ρ ≤ 1 := by
      rw [hρdef, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have := norm_le_insert' q c
    linarith [dist_eq_norm q c]
  have hreal := tb_real_cube_ge hlo.le hdens hρ0 hsub
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have hint : (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 ≤
      ∫ z, bumpAt m c z ^ 2 ∂(vlasovMeasure f 0) := by
    have hI : ∫ z, (closedBall c ρ).indicator (fun _ => (m : ℝ) ^ 6) z ∂(vlasovMeasure f 0)
        = (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 := by
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    rw [← hI]
    refine integral_mono ((integrable_const _).indicator measurableSet_closedBall)
      (tb_bump_sq_integrable _ m c) ?_
    intro z
    by_cases hz : z ∈ closedBall c ρ
    · rw [indicator_of_mem hz]
      show (m : ℝ) ^ 6 ≤ bumpAt m c z ^ 2
      rw [tb_bump_one hm hz]; exact le_of_eq (by ring)
    · rw [indicator_of_notMem hz]
      show (0 : ℝ) ≤ bumpAt m c z ^ 2
      positivity
  calc lo * tbW ^ 2 / 4096 = lo * (ρ ^ 3 * tbW) ^ 2 * (m : ℝ) ^ 6 := by
        rw [hρdef]; field_simp; ring
    _ ≤ (vlasovMeasure f 0).real (closedBall c ρ) * (m : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right hreal hm6
    _ ≤ _ := hint


end RieszChaos
