module

public import ChaosF.Section9.Proofs.LngCTargetSlab

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block sc)
open S9

private theorem lngC_target_mass_lower {N : ℕ} (hN : 2 ≤ N) (D : Block N)
    (hβ : BetaRange D.β) (hk : likelihoodScale N ≤ D.k) {D' : ℝ}
    (hD' : 0 < D') (hle : D' ≤ sc xD N) : 1 ≤ D.k * (charge N / D.ε) * sc lngC_M N / D' := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hp _
  have hq : 0 ≤ charge N := by rw [charge]; positivity
  have hs : 0 ≤ sc lngC_M N := Real.rpow_nonneg hp.le _
  apply (one_le_div hD').mpr
  calc
    _ ≤ sc xD N := hle
    _ ≤ likelihoodScale N * (charge N / D.ε) * sc lngC_M N := by
      unfold sc likelihoodScale charge S3.Block.ε coreRadius
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      have hβ₀ := hβ.1
      norm_num [lngC_M, eta]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (div_nonneg hq hε.le)) hs

/-- The sampling cardinality bound fits in the final target-list allowance. -/
theorem lngC_target_sample_cost {N : ℕ} (hN : 2 ≤ N) (D : Block N) (hβ : BetaRange D.β)
    (hk : likelihoodScale N ≤ D.k) {C κ D' : ℝ} (hc : 0 < C)
    (hκ : 0 < κ ∧ κ ≤ 1 / 1000000000) (hD' : 0 < D') (hle : D' ≤ sc xD N)
    (hlog : (C + 1) * (logScale N + 1) ≤ sc (κ / 1000) N) :
    let A := D' / sc (κ / 1000) N
    let Ω := sc (κ / 1000) N * (D.k * (charge N / D.ε) * sc lngC_M N)
    C * (logScale N * Ω / A + 1) ≤
      sc (κ / 100) N * (D.k * (charge N / D.ε) * sc lngC_M N / D') := by
  intro A Ω
  let g := sc (κ / 1000) N
  let B := D.k * (charge N / D.ε) * sc lngC_M N / D'
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hg : 1 ≤ g := Real.one_le_rpow hn (by linarith [hκ.1])
  have hg₀ : 0 < g := zero_lt_one.trans_le hg
  have hB : 1 ≤ B := lngC_target_mass_lower hN D hβ hk hD' hle
  have hG : 1 ≤ g ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) hB
  have hG₀ : 0 ≤ g ^ 2 * B := zero_le_one.trans hG
  have hL : 0 ≤ logScale N := Real.log_nonneg (by linarith : 1 ≤ 2 * (N : ℝ))
  have he : logScale N * Ω / A = logScale N * (g ^ 2 * B) := by
    change logScale N * (g * (D.k * (charge N / D.ε) * sc lngC_M N)) / (D' / g) =
      logScale N * (g ^ 2 * (D.k * (charge N / D.ε) * sc lngC_M N / D'))
    field_simp [hg₀.ne', hD'.ne']
  have hpow : g ^ 3 ≤ sc (κ / 100) N := by
    unfold g sc
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num
    linarith [hκ.1]
  rw [he]
  calc
    _ ≤ C * (logScale N * (g ^ 2 * B) + g ^ 2 * B) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) hc.le
    _ = (C * (logScale N + 1)) * (g ^ 2 * B) := by ring
    _ ≤ g * (g ^ 2 * B) := by
      apply mul_le_mul_of_nonneg_right _ hG₀
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hlog
    _ = g ^ 3 * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hB)

end ChaosF.Proofs
