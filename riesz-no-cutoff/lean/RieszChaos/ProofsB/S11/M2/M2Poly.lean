module

public import RieszChaos.ProofsB.S11.M2.M2FiberNoIJ

/-!
# m2: polynomial crude bounds for the bare error and its row sums
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2CJ_le_poly {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : IsS2Radius row N lval) :
    m2CJ row N lval ≤ 130 * (N : ℝ) ^ 2 := by
  unfold m2CJ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < lval := by
    rcases hl with rfl | rfl
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlpow_nn : 0 ≤ lval ^ (-3 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
  have hdiv' : signH row N / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact le_trans hH1 hN1
  have hpow2 : lval ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ) ^ 2 := by
    have h := RieszChaos.ProofsB.S10.R1.lval_rpow_le_sq hrow hN hl
    rwa [Real.rpow_two] at h
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hinner : signH row N * (1 + lval ^ (-3 + (row.d : ℝ))) ≤ 2 * (N : ℝ) ^ 2 := by
    have hsum : 1 + lval ^ (-3 + (row.d : ℝ)) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
    calc signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))
        ≤ 1 * (2 * (N : ℝ) ^ 2) :=
          mul_le_mul hH1 hsum (by linarith) zero_le_one
      _ = 2 * (N : ℝ) ^ 2 := by ring
  have hpre : 0 ≤ signH row N / (N : ℝ) := div_nonneg hH0 hNpos.le
  calc 65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + lval ^ (-3 + (row.d : ℝ))))
      ≤ 65 * 1 * (2 * (N : ℝ) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdiv' (by norm_num)) hinner
          (mul_nonneg hH0 (by linarith)) (by norm_num)
    _ = 130 * (N : ℝ) ^ 2 := by ring

lemma m2BareConst_le_poly {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) {C0 : ℝ} (hC0 : 0 ≤ C0) :
    m2BareConst row N n C0 ≤
      (1 + 260 * ((n : ℝ) + C0)) * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCJ0 := m2CJ_le_poly hrow hN (Or.inl rfl : IsS2Radius row N (signB row N))
  have hCJ1 := m2CJ_le_poly hrow hN (Or.inr rfl : IsS2Radius row N (signBPrime row N))
  have hCJ00 : 0 ≤ m2CJ row N (signB row N) := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCJ10 : 0 ≤ m2CJ row N (signBPrime row N) :=
    m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN1 3
  have hD0 : max 1 (2 * (N : ℝ) * m2CJ row N (signB row N)) ≤ 260 * (N : ℝ) ^ 3 := by
    refine max_le ?_ ?_
    · nlinarith
    · have : 2 * (N : ℝ) * m2CJ row N (signB row N) ≤
          2 * (N : ℝ) * (130 * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hCJ0 (by positivity)
      nlinarith
  have hD0nn : 0 ≤ max 1 (2 * (N : ℝ) * m2CJ row N (signB row N)) :=
    le_trans zero_le_one (le_max_left _ _)
  have hD0pow : (max 1 (2 * (N : ℝ) * m2CJ row N (signB row N))) ^ n ≤
      (260 * (N : ℝ) ^ 3) ^ n := pow_le_pow_left₀ hD0nn hD0 n
  have hpow_eq : (260 * (N : ℝ) ^ 3) ^ n = (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n) := by
    rw [mul_pow]
    congr 1
    rw [← pow_mul]
  have hnC0 : (0 : ℝ) ≤ (n : ℝ) + C0 := by positivity
  have hterm : 2 * (N : ℝ) * m2CJ row N (signBPrime row N) * ((n : ℝ) + C0) *
        (max 1 (2 * (N : ℝ) * m2CJ row N (signB row N))) ^ n
      ≤ 260 * ((n : ℝ) + C0) * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
    have h1 : 2 * (N : ℝ) * m2CJ row N (signBPrime row N) * ((n : ℝ) + C0) *
        (max 1 (2 * (N : ℝ) * m2CJ row N (signB row N))) ^ n
        ≤ 2 * (N : ℝ) * (130 * (N : ℝ) ^ 2) * ((n : ℝ) + C0) *
          (260 * (N : ℝ) ^ 3) ^ n := by
      gcongr
    refine h1.trans (le_of_eq ?_)
    rw [hpow_eq]
    have hpow3 : (N : ℝ) ^ (3 * n) * (N : ℝ) ^ 3 = (N : ℝ) ^ (3 * n + 3) := by
      rw [← pow_add]
    calc 2 * (N : ℝ) * (130 * (N : ℝ) ^ 2) * ((n : ℝ) + C0) *
          ((260 : ℝ) ^ n * (N : ℝ) ^ (3 * n))
        = 260 * ((n : ℝ) + C0) * (260 : ℝ) ^ n *
            ((N : ℝ) ^ (3 * n) * (N : ℝ) ^ 3) := by ring
      _ = 260 * ((n : ℝ) + C0) * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
          rw [hpow3]
  have hP1 : (1 : ℝ) ≤ (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
    have h1 : (1 : ℝ) ≤ (260 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (3 * n + 3) := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN1 (3 * n + 3)
    nlinarith
  dsimp [m2BareConst]
  have hmain : 1 + 2 * (N : ℝ) * m2CJ row N (signBPrime row N) * ((n : ℝ) + C0) *
        (max 1 (2 * (N : ℝ) * m2CJ row N (signB row N))) ^ n
      ≤ 1 + 260 * ((n : ℝ) + C0) * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
    linarith [hterm]
  refine hmain.trans ?_
  have hfac : 0 ≤ 260 * ((n : ℝ) + C0) := by positivity
  nlinarith [hP1, hfac]

end RieszChaos.ProofsB.S11.M2
