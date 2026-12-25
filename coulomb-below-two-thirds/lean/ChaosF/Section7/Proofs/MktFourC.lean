module

public import ChaosF.Section7.Proofs.MktFourB

/-! # Job MKt, step (2') of `mkt_fourth`: the index set of the dyadic classes

The classes of a near pair are `ι = Fin (K+1) × Fin (K+1) × Bool` (scales `ε 2^a`, `ε 2^b / h`, and the bit
`c ∈ {0, 2}`).  Here `K` is chosen with `4 L² + 2 d₊ ≤ ε 2^K` (`2^K ≥ (4L²+2)N`, since `ε ≥ 1/N`, `d₊ ≤ 1`),
so `K ≤ 5 log N + 1`, and the cardinality of `ι` is at most `N³` and at most `98 (log N)²`. -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

/-- `log N ≤ 2 √N`. -/
theorem mkt_log_le_sqrt (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 2 * Real.sqrt N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h := Real.log_le_rpow_div (ε := 1 / 2) hN0 (by norm_num)
  have e : (N : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]; ring
  linarith

/-- `L² ≤ 16 N` when `0 ≤ L ≤ 2 log N`. -/
theorem mkt_sq_le_sixteen (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (h1 : 0 ≤ L) (h2 : L ≤ 2 * Real.log N) :
    L ^ 2 ≤ 16 * N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hl := mkt_log_le_sqrt N hN
  have h4 : L ≤ 4 * Real.sqrt N := by linarith
  calc L ^ 2 ≤ (4 * Real.sqrt N) ^ 2 := pow_le_pow_left₀ h1 h4 2
    _ = 16 * N := by rw [mul_pow, Real.sq_sqrt hN0]; norm_num

/-- **Choice of the dyadic height**: `2^K ≥ (4L²+2)N` gives `4 L² + 2 d₊ ≤ ε 2^K` and `K ≤ 5 log N + 1`. -/
theorem mkt_K_choice (N : ℕ) (hN : 200 ≤ N) (ε dp L2 : ℝ) (hε : 1 / (N : ℝ) ≤ ε) (hε1 : ε ≤ 1)
    (hdp0 : 0 ≤ dp) (hdp1 : dp ≤ 1) (hL0 : 0 ≤ L2) (hL2 : L2 ≤ 16 * N) :
    ∃ K : ℕ, 4 * L2 + 2 * dp ≤ ε * 2 ^ K ∧ (K : ℝ) ≤ 5 * Real.log N + 1 := by
  have hN' : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (4 * L2 + 2) * (N : ℝ) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  obtain ⟨K, hK1, hK2⟩ := mkt_log_count M hM1
  refine ⟨K, ?_, ?_⟩
  · have h1 : (1 / (N : ℝ)) * M = 4 * L2 + 2 := by rw [hM]; field_simp
    have h2 : (1 / (N : ℝ)) * M ≤ ε * M := mul_le_mul_of_nonneg_right hε (by linarith)
    have h3 : ε * M ≤ ε * 2 ^ K := mul_le_mul_of_nonneg_left hK1 hε0
    linarith
  · have hMN : M ≤ (N : ℝ) ^ 3 := by
      rw [hM]
      have : 64 * (N : ℝ) + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have hlogM : Real.log M ≤ 3 * Real.log N := by
      calc Real.log M ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by linarith) hMN
        _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
    have hlogb : Real.logb 2 M ≤ 5 * Real.log N := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      have := Real.log_two_gt_d9
      nlinarith
    linarith

/-- The cardinality of the class index `Fin (K+1) × Fin (K+1) × Bool`: at most `N³` and `98 (log N)²`. -/
theorem mkt_iota_card (K N : ℕ) (hN : 200 ≤ N) (hK : (K : ℝ) ≤ 5 * Real.log N + 1)
    (hlog : 1 ≤ Real.log N) :
    (((K + 1) * (K + 1) * 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 ∧
      (((K + 1) * (K + 1) * 2 : ℕ) : ℝ) ≤ 98 * (Real.log N) ^ 2 := by
  have hN' : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hs := mkt_log_le_sqrt N (by omega)
  have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hs10 : 10 ≤ Real.sqrt N := by nlinarith
  have hK1 : (K : ℝ) + 1 ≤ 7 * Real.log N := by linarith
  have hKN : (K : ℝ) + 1 ≤ N := by nlinarith
  have hK0 : (0 : ℝ) ≤ K + 1 := by positivity
  have e : (((K + 1) * (K + 1) * 2 : ℕ) : ℝ) = 2 * ((K : ℝ) + 1) ^ 2 := by push_cast; ring
  rw [e]
  constructor
  · have : ((K : ℝ) + 1) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hK0 hKN 2
    nlinarith [sq_nonneg (N : ℝ)]
  · have : ((K : ℝ) + 1) ^ 2 ≤ (7 * Real.log N) ^ 2 := pow_le_pow_left₀ hK0 hK1 2
    nlinarith

end ChaosF.Proofs
