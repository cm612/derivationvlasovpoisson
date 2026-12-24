module
public import RepulsiveChaos.Restart.Shell.Base
public import RepulsiveChaos.Likelihood.Outer.GradBounds

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- `spacingD N → 0`: eventually below any positive level. -/
lemma spacingD_eventually {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N ≥ N₀, spacingD N ≤ η := by
  have hlim : Tendsto (fun N : ℕ => spacingD N) atTop (𝓝 0) := by
    unfold spacingD
    have hpos : 0 < (1/3:ℝ) := by norm_num
    have he : (-1/3 : ℝ) = -(1/3) := by norm_num
    rw [he]
    exact (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hη))
  exact ⟨N₀, fun N hN => (hN₀ N hN).le⟩

lemma spacingD_le_one_rs {N : ℕ} (hN : 1 ≤ N) : spacingD N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)

lemma spacingD_nonneg (N : ℕ) : 0 ≤ spacingD N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

lemma radiusR_pos (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) : 0 < radiusR δ N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N from hN)) _

lemma avgTau_pos (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) : 0 < avgTau δ N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N from hN)) _

/-- `radiusR ≤ avgTau` for `δ > 0`, `N ≥ 1`. -/
lemma radiusR_le_avgTau {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    radiusR δ N ≤ avgTau δ N := by
  unfold radiusR avgTau
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

/-- Power-of-`N` form of `N^{-5}`. -/
lemma pow_neg_five_eq (N : ℕ) : (N:ℝ)^(-5:ℝ) = (((N:ℝ))^5)⁻¹ := by
  rw [show (-5:ℝ) = -((5:ℕ):ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]

/-- The early logarithmic factor: `log(1 + D/(ball r)) ≤ (5 + log(1+1/ball)) logScale N`. -/
lemma log_early_le {N : ℕ} (hN : 2 ≤ N) {ball D r : ℝ} (hball : 0 < ball)
    (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hr : (N:ℝ)^(-5:ℝ) ≤ r) (hr0 : 0 < r) :
    Real.log (1 + D/(ball*r)) ≤ (5 + Real.log (1 + 1/ball)) * logScale N := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h5 : (0:ℝ) < (N:ℝ)^5 := by positivity
  have hN5 : (1:ℝ) ≤ (N:ℝ)^5 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  rw [pow_neg_five_eq] at hr
  have hprod : 1 ≤ (N:ℝ)^5 * r := by
    have := mul_le_mul_of_nonneg_left hr h5.le
    rwa [mul_inv_cancel₀ h5.ne'] at this
  have hib : 0 < 1 + 1/ball := by linarith [one_div_pos.mpr hball]
  have hDb : D/(ball*r) ≤ (N:ℝ)^5/ball := by
    rw [div_le_div_iff₀ (by positivity) hball]
    nlinarith
  have hbound : 1 + D/(ball*r) ≤ (1 + 1/ball) * (N:ℝ)^5 := by
    have : (1 + 1/ball) * (N:ℝ)^5 = (N:ℝ)^5 + (N:ℝ)^5/ball := by ring
    linarith
  have hlog1 : Real.log (1 + D/(ball*r)) ≤ Real.log ((1 + 1/ball) * (N:ℝ)^5) :=
    Real.log_le_log (by have : 0 ≤ D/(ball*r) := by positivity
                        linarith) hbound
  rw [Real.log_mul hib.ne' h5.ne', Real.log_pow] at hlog1
  have hlN : Real.log (N:ℝ) ≤ logScale N := by
    unfold logScale
    exact Real.log_le_log hNpos (by linarith)
  have hS : 1 ≤ logScale N := outer_logScale_one_le hN
  have hℓ : 0 ≤ Real.log (1 + 1/ball) := Real.log_nonneg (by linarith [one_div_pos.mpr hball])
  have hℓS : Real.log (1 + 1/ball) ≤ Real.log (1 + 1/ball) * logScale N := by
    nlinarith
  push_cast at hlog1
  nlinarith

/-- Combined lag bound: `L · log(1 + D/(ball r + ls)) ≤ κ logScale N · X` in both branches. -/
lemma lag_log_bound {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N) (late : Bool)
    {ball D r : ℝ} (hball : 0 < ball) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hDs : D ≤ spacingD N)
    (hr : (N:ℝ)^(-5:ℝ) ≤ r) (hr0 : 0 < r) :
    lagEnd δ N late * Real.log (1 + D/(ball*r + lagStart δ N late)) ≤
      (5 + Real.log (1 + 1/ball)) * logScale N *
        (spacingD N * (lagEnd δ N late)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N) := by
  have hN1 : 1 ≤ N := by omega
  have hRpos : 0 < radiusR δ N := radiusR_pos δ N hN1
  have hTpos : 0 < avgTau δ N := avgTau_pos δ N hN1
  have hS : 1 ≤ logScale N := outer_logScale_one_le hN
  have hℓ : 0 ≤ Real.log (1 + 1/ball) := Real.log_nonneg (by linarith [one_div_pos.mpr hball])
  have hκ : 1 ≤ (5 + Real.log (1 + 1/ball)) * logScale N := by nlinarith
  have hXnn : 0 ≤ spacingD N * (radiusR δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N := by
    have := spacingD_nonneg N
    positivity
  cases late
  · show radiusR δ N * Real.log (1 + D/(ball*r + 0)) ≤ _
    have hΛ := log_early_le hN hball hD0 hD1 hr hr0
    rw [add_zero]
    have hR0 : 0 ≤ radiusR δ N := hRpos.le
    calc radiusR δ N * Real.log (1 + D/(ball*r))
        ≤ radiusR δ N * ((5 + Real.log (1 + 1/ball)) * logScale N) :=
          mul_le_mul_of_nonneg_left hΛ hR0
      _ = (5 + Real.log (1 + 1/ball)) * logScale N * radiusR δ N := by ring
      _ ≤ (5 + Real.log (1 + 1/ball)) * logScale N *
          (spacingD N * (radiusR δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : 0 ≤ spacingD N * (radiusR δ N)^2 := mul_nonneg (spacingD_nonneg N) (sq_nonneg _)
          have : 0 ≤ avgTau δ N * spacingD N / radiusR δ N := by
            apply div_nonneg (mul_nonneg hTpos.le (spacingD_nonneg N)) hRpos.le
          linarith
  · show avgTau δ N * Real.log (1 + D/(ball*r + radiusR δ N)) ≤ _
    have hpos : 0 < 1 + D/(ball*r + radiusR δ N) := by
      have : 0 ≤ D/(ball*r + radiusR δ N) := by
        apply div_nonneg hD0; nlinarith
      linarith
    have h1 := Real.log_le_sub_one_of_pos hpos
    have hfrac : D/(ball*r + radiusR δ N) ≤ D/radiusR δ N :=
      div_le_div_of_nonneg_left hD0 hRpos (by nlinarith)
    have hfrac2 : D/radiusR δ N ≤ spacingD N/radiusR δ N :=
      div_le_div_of_nonneg_right hDs hRpos.le
    have hlog : Real.log (1 + D/(ball*r + radiusR δ N)) ≤ spacingD N/radiusR δ N := by
      linarith
    have hT : avgTau δ N * Real.log (1 + D/(ball*r + radiusR δ N)) ≤
        avgTau δ N * spacingD N / radiusR δ N := by
      calc avgTau δ N * Real.log (1 + D/(ball*r + radiusR δ N))
          ≤ avgTau δ N * (spacingD N/radiusR δ N) :=
            mul_le_mul_of_nonneg_left hlog hTpos.le
        _ = avgTau δ N * spacingD N / radiusR δ N := by ring
    have hX2 : avgTau δ N * spacingD N / radiusR δ N ≤
        spacingD N * (avgTau δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N := by
      have : 0 ≤ spacingD N * (avgTau δ N)^2 := mul_nonneg (spacingD_nonneg N) (sq_nonneg _)
      linarith
    have hXnn' : 0 ≤ spacingD N * (avgTau δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N := by
      have : 0 ≤ spacingD N * (avgTau δ N)^2 := mul_nonneg (spacingD_nonneg N) (sq_nonneg _)
      have : 0 ≤ avgTau δ N * spacingD N / radiusR δ N := by
        apply div_nonneg (mul_nonneg hTpos.le (spacingD_nonneg N)) hRpos.le
      linarith [hRpos]
    calc avgTau δ N * Real.log (1 + D/(ball*r + radiusR δ N))
        ≤ avgTau δ N * spacingD N / radiusR δ N := hT
      _ ≤ spacingD N * (avgTau δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N := hX2
      _ = 1 * (spacingD N * (avgTau δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N) :=
          (one_mul _).symm
      _ ≤ (5 + Real.log (1 + 1/ball)) * logScale N *
          (spacingD N * (avgTau δ N)^2 + radiusR δ N + avgTau δ N * spacingD N / radiusR δ N) :=
          mul_le_mul_of_nonneg_right hκ hXnn'

end RepulsiveChaos
